#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 3 || ( $1 != core && $1 != geometry && $1 != proof && $1 != proof-pinned ) ]]; then
  printf '%s\n' 'Usage: bash replay.sh {core|geometry|proof|proof-pinned} OPENAI_MATH_CHECKOUT NEW_BUILD_DIRECTORY' >&2
  exit 2
fi

profile=$1
openai_checkout=$(cd -- "$2" && pwd)
formalization=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
mkdir -p -- "$3"
build_dir=$(cd -- "$3" && pwd)

if [[ -n $(find "$build_dir" -mindepth 1 -maxdepth 1 -print -quit) ]]; then
  printf 'Use an empty build directory: %s\n' "$build_dir" >&2
  exit 2
fi

openai_revision=3344da59991ed94f9ba711217b29c1d760badfa6
git -C "$openai_checkout" cat-file -e "$openai_revision^{commit}"
mkdir -- "$build_dir/openai" "$build_dir/MumfordUpstream"
git -C "$openai_checkout" archive "$openai_revision" lean/OAI lean/lean-toolchain |
  tar -xf - -C "$build_dir/openai"
ln -s -- "$build_dir/openai/lean/OAI" "$build_dir/OAI"
ln -s -- "$formalization/Mumford" "$build_dir/Mumford"
cp -- "$formalization/upstream/"*.lean "$build_dir/MumfordUpstream/"

case "$profile" in
  core) target=Mumford1969V1CoreAudit ;;
  geometry) target=Mumford1969V1GeometryAudit ;;
  proof|proof-pinned) target=Mumford1969ClassicalEndpoint ;;
esac

if [[ $profile == core || $profile == proof-pinned ]]; then
  cp -- "$build_dir/openai/lean/lean-toolchain" "$build_dir/lean-toolchain"
  sed -e 's/"name": "mumford"/"name": "OAI"/' -e 's/"fixedToolchain": false/"fixedToolchain": true/' \
    "$formalization/upstream/lake-manifest-4.34.json" > "$build_dir/lake-manifest.json"
  cat > "$build_dir/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package OAI where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI
lean_lib Mumford
lean_lib MumfordUpstream
LEAN
else
  git -C "$build_dir/openai" apply --check "$formalization/upstream/mathlib-4.36-openai.patch"
  git -C "$build_dir/openai" apply "$formalization/upstream/mathlib-4.36-openai.patch"
  cp -- "$formalization/"{lean-toolchain,lakefile.toml,lake-manifest.json,Mumford.lean} "$build_dir/"
  ln -s -- "$formalization/hodgecomputer" "$build_dir/hodgecomputer"
  cat >> "$build_dir/lakefile.toml" <<'TOML'

[[lean_lib]]
name = "OAI"
leanOptions = { autoImplicit = false }

[[lean_lib]]
name = "MumfordUpstream"
leanOptions = { autoImplicit = false }
TOML
fi

cd -- "$build_dir"
if [[ -n ${MUMFORD_LAKE_PACKAGES:-} ]]; then
  package_cache=$(cd -- "$MUMFORD_LAKE_PACKAGES" && pwd)
  mkdir -- .lake
  ln -s -- "$package_cache" .lake/packages
else
  lake exe cache get
fi

lean --version
lake build "+MumfordUpstream.$target:olean"
lake env lean -DautoImplicit=false "MumfordUpstream/$target.lean" | tee "$target.log"

expected=$(grep -c '^#print axioms ' "MumfordUpstream/$target.lean")
awk -v expected="$expected" '
  /depends on axioms: \[/ {
    sub(/^.*depends on axioms: \[/, "")
    reading = 1
    axioms = ""
    seen++
  }
  /does not depend on any axioms/ { seen++ }
  reading {
    axioms = axioms $0
    if ($0 ~ /\]/) {
      gsub(/[[:space:]\]]/, "", axioms)
      n = split(axioms, names, ",")
      for (i = 1; i <= n; i++)
        if (names[i] != "propext" && names[i] != "Classical.choice" && names[i] != "Quot.sound") {
          print "Unexpected axiom: " names[i] > "/dev/stderr"
          failed = 1
        }
      reading = 0
    }
  }
  END {
    if (seen != expected) {
      print "Expected " expected " theorem audits, read " seen > "/dev/stderr"
      failed = 1
    }
    exit failed
  }
' "$target.log"
