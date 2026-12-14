package main

import (
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFieldComments(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	path := filepath.Join(dir, "fixture.go")
	const source = `package fixture

type embedded struct{}

type record struct {
	// count keeps the number of entries.
	count int
	label string // label is shown in the report.
	private bool
	Exported int
	embedded
	// nested holds the secondary settings.
	nested struct {
		//go:generate echo ignored
		missing string
	}
}`
	if err := os.WriteFile(path, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	err := check(strings.NewReader(path + "\n"))
	if err == nil {
		t.Fatal("accepted undocumented struct fields")
	}
	want := []string{":9:2:", ":10:2:", ":11:2:", ":15:3:"}
	got := strings.Split(err.Error(), "\n")
	if len(got) != len(want) {
		t.Fatalf("got %d diagnostics, want %d: %v", len(got), len(want), err)
	}
	for i, offset := range want {
		if !strings.Contains(got[i], offset) {
			t.Errorf("got %q, want position %q", got[i], offset)
		}
	}

	documented := filepath.Join(dir, "clean.go")
	const cleanSource = `package fixture

type clean struct {
	// value is documented.
	value int
}`
	if err := os.WriteFile(documented, []byte(cleanSource), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := check(strings.NewReader(documented + "\n")); err != nil {
		t.Errorf("rejected documented struct: %v", err)
	}

	invalid := filepath.Join(dir, "invalid.go")
	broken := []byte("package fixture\ntype broken struct {")
	if err := os.WriteFile(invalid, broken, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := check(strings.NewReader(invalid + "\n")); err == nil {
		t.Error("accepted invalid Go syntax")
	}

	missing := filepath.Join(dir, "missing.go")
	if err := check(strings.NewReader(missing + "\n")); !errors.Is(err, fs.ErrNotExist) {
		t.Errorf("check missing file returned %v, want fs.ErrNotExist", err)
	}
}
