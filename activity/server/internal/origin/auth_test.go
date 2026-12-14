package origin

import (
	"bytes"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"net/http"
	"os"
	"strconv"
	"strings"
	"testing"
)

const fixtureNow = 1700000000

func fixturePrivateKey() ed25519.PrivateKey {
	return ed25519.NewKeyFromSeed(make([]byte, ed25519.SeedSize))
}

func fixturePublicKey() string {
	return hex.EncodeToString(fixturePrivateKey()[ed25519.SeedSize:])
}

func signedHeaders() http.Header {
	payload := []byte(`{"created_at":1700000000,"expires_at":1700000060}`)
	return makeProof(hex.EncodeToString(ed25519.Sign(fixturePrivateKey(), payload)),
		base64.StdEncoding.EncodeToString(payload), "1700000000")
}

func makeProof(signature, payload, timestamp string) http.Header {
	headers := make(http.Header)
	headers.Set("X-Signature-Ed25519", signature)
	headers.Set("X-Discord-Proxy-Payload", payload)
	headers.Set("X-Signature-Timestamp", timestamp)
	return headers
}

func TestProxySignatureVectors(t *testing.T) {
	t.Parallel()
	bytes, err := os.ReadFile("testdata/proxy-authentication.json")
	if err != nil {
		t.Fatal(err)
	}
	var fixture struct {
		PublicKey string `json:"publicKey"`
		Now       int64  `json:"now"`
		Vectors   []struct {
			Name      string `json:"name"`
			Signature string `json:"signature"`
			Payload   string `json:"payload"`
			Timestamp string `json:"timestamp"`
			Accepted  bool   `json:"accepted"`
		} `json:"vectors"`
	}
	if err := json.Unmarshal(bytes, &fixture); err != nil {
		t.Fatal(err)
	}
	key, err := parsePublicKey(fixture.PublicKey)
	if err != nil {
		t.Fatal(err)
	}
	for _, vector := range fixture.Vectors {
		t.Run(vector.Name, func(t *testing.T) {
			t.Parallel()
			proof := makeProof(vector.Signature, vector.Payload, vector.Timestamp)
			if got := authenticated(key, proof, fixture.Now); got != vector.Accepted {
				t.Errorf("authenticated returned %t, want %t", got, vector.Accepted)
			}
		})
	}
}

func TestRejectAmbiguousProof(t *testing.T) {
	t.Parallel()
	key, err := parsePublicKey(fixturePublicKey())
	if err != nil {
		t.Fatal(err)
	}
	for name, values := range signedHeaders() {
		duplicate := signedHeaders()
		duplicate.Add(name, values[0])
		if authenticated(key, duplicate, fixtureNow) {
			t.Errorf("accepted multiple %s headers", name)
		}
		missing := signedHeaders()
		missing.Del(name)
		if authenticated(key, missing, fixtureNow) {
			t.Errorf("accepted missing %s", name)
		}
	}
	for _, signature := range []string{
		strings.Repeat("g", 128), strings.Repeat("0", 128), "invalid!", "YW\nJj",
	} {
		proof := signedHeaders()
		proof.Set("X-Signature-Ed25519", signature)
		if authenticated(key, proof, fixtureNow) {
			t.Errorf("accepted invalid signature %q", signature)
		}
	}
}

func TestPublicKey(t *testing.T) {
	t.Parallel()
	for _, value := range []string{"", "aa", strings.Repeat("x", 64)} {
		if _, err := parsePublicKey(value); err == nil {
			t.Errorf("accepted invalid key %q", value)
		}
	}
}

func signRawPayload(privateKey ed25519.PrivateKey, payload []byte, stamp string) http.Header {
	return makeProof(
		hex.EncodeToString(ed25519.Sign(privateKey, payload)),
		base64.StdEncoding.EncodeToString(payload),
		stamp,
	)
}

func TestBoundaryClaimsWrongKeyAndBase64Signatures(t *testing.T) {
	t.Parallel()
	key, err := parsePublicKey(fixturePublicKey())
	if err != nil {
		t.Fatal(err)
	}
	privateKey := fixturePrivateKey()
	otherKey := ed25519.NewKeyFromSeed(bytes.Repeat([]byte{1}, ed25519.SeedSize))
	payload := []byte(`{"created_at":1700000000,"expires_at":1700000060}`)
	if authenticated(key, signRawPayload(otherKey, payload, "1700000000"), fixtureNow) {
		t.Error("accepted signature from wrong private key")
	}

	for _, row := range []struct {
		name     string
		payload  []byte
		stamp    string
		accepted bool
	}{
		{
			"exact clock skew boundary accepted",
			[]byte(fmt.Sprintf(`{"created_at":%d,"expires_at":%d}`, fixtureNow+30, fixtureNow+60)),
			strconv.FormatInt(fixtureNow+30, 10),
			true,
		},
		{
			"clock skew plus one rejected",
			[]byte(fmt.Sprintf(`{"created_at":%d,"expires_at":%d}`, fixtureNow+31, fixtureNow+60)),
			strconv.FormatInt(fixtureNow+31, 10),
			false,
		},
		{
			"expires equal to created rejected",
			[]byte(fmt.Sprintf(`{"created_at":%d,"expires_at":%d}`, fixtureNow, fixtureNow)),
			strconv.FormatInt(fixtureNow, 10),
			false,
		},
		{
			"expires equal to now rejected",
			[]byte(fmt.Sprintf(`{"created_at":%d,"expires_at":%d}`, fixtureNow-10, fixtureNow)),
			strconv.FormatInt(fixtureNow-10, 10),
			false,
		},
		{
			"created_at above maxSafeInteger rejected",
			[]byte(`{"created_at":9007199254740992,"expires_at":9007199254740993}`),
			"9007199254740992",
			false,
		},
		{
			"non-integer float created_at rejected",
			[]byte(`{"created_at":1700000000.5,"expires_at":1700000060}`),
			"1700000000",
			false,
		},
		{
			"non-JSON payload rejected",
			[]byte(`not json`),
			"1700000000",
			false,
		},
		{
			"null created_at rejected",
			[]byte(`{"created_at":null,"expires_at":1700000060}`),
			"0",
			false,
		},
	} {
		t.Run(row.name, func(t *testing.T) {
			t.Parallel()
			proof := signRawPayload(privateKey, row.payload, row.stamp)
			if got := authenticated(key, proof, fixtureNow); got != row.accepted {
				t.Errorf("authenticated returned %t, want %t", got, row.accepted)
			}
		})
	}

	rawSig := ed25519.Sign(privateKey, payload)
	for _, enc := range []*base64.Encoding{
		base64.StdEncoding,
		base64.RawStdEncoding,
		base64.URLEncoding,
		base64.RawURLEncoding,
	} {
		proof := makeProof(
			enc.EncodeToString(rawSig),
			enc.EncodeToString(payload),
			"1700000000",
		)
		if !authenticated(key, proof, fixtureNow) {
			t.Error("rejected valid base64-encoded signature/payload")
		}
	}
}
