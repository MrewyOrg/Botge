package origin

import (
	"strings"
	"testing"
)

func TestEncodings(t *testing.T) {
	t.Parallel()
	all := map[encoding]representation{identity: {}, gzip: {}, brotli: {}}
	for _, row := range []struct {
		headers []string
		want    encoding
	}{
		{[]string{""}, identity},
		{[]string{"foo"}, identity},
		{[]string{"gzip"}, gzip},
		{[]string{"Br, gzip"}, brotli},
		{[]string{"gzip;q=0.75, br;q=0.5, identity;q=0.25"}, gzip},
		{[]string{"gzip;q=0.9"}, identity},
		{[]string{"gzip; Q = 1.000"}, gzip},
		{[]string{"*;q=1, br;q=0"}, gzip},
		{[]string{"*;q=0, identity;q=0.1"}, identity},
		{[]string{"identity;q=0, *;q=0"}, ""},
		{[]string{"*;q=0"}, ""},
		{[]string{"br,br;q=0, gzip;q=0.9, identity;q=0"}, gzip},
		{[]string{"gzip;q=0.25, gzip;q=1, identity;q=0.75"}, identity},
		{[]string{"br;q=2.0, br;q=0.0000, br;q=0./, br;q=0.x, br;q=1.01"}, identity},
		{[]string{"gzip;x=1, gzip;q, identity;q=0"}, ""},
		{[]string{"gzip;q=0., identity;q=0"}, ""},
		{[]string{"gzip;q=0.5", "br;q=0.8"}, identity},
		{[]string{"gzip;q=0.5, identity;q=0.2", "br;q=0.8"}, brotli},
		{[]string{"br", "br;q=0", "gzip"}, gzip},
		{[]string{"identity;q=0", "gzip;q=0", "br;q=0"}, ""},
	} {
		if got := chooseEncoding(row.headers, all); got != row.want {
			t.Errorf("%q selected %q, want %q", row.headers, got, row.want)
		}
	}
	onlyGzip := map[encoding]representation{gzip: {}}
	if got := chooseEncoding([]string{"br", "gzip"}, onlyGzip); got != gzip {
		t.Errorf("fallback selected %q", got)
	}
}

func FuzzEncodingNegotiation(f *testing.F) {
	for _, value := range []string{
		"", "br, gzip", "*;q=0", "br;q=0, *;q=1", "gzip;q=0.75, identity;q=0.1",
	} {
		f.Add(value, uint8(7))
	}
	f.Fuzz(func(t *testing.T, header string, mask uint8) {
		available := make(map[encoding]representation)
		for bit, coding := range []encoding{identity, gzip, brotli} {
			if mask&(1<<bit) != 0 {
				available[coding] = representation{}
			}
		}
		chosen := chooseEncoding([]string{header}, available)
		again := chooseEncoding([]string{header}, available)
		if chosen != again {
			t.Fatalf("nondeterministic selection: %q vs %q", chosen, again)
		}
		if len(available) == 0 && chosen != "" {
			t.Fatalf("selected %q from empty available encodings", chosen)
		}
		if chosen != "" {
			if _, ok := available[chosen]; !ok {
				t.Fatalf("selected unavailable coding %q", chosen)
			}
			return
		}
		_, hasIdentity := available[identity]
		if hasIdentity && !strings.ContainsAny(header, ";0") {
			t.Fatalf("rejected identity coding without zero weight or parameter in %q", header)
		}
	})
}
