#!/usr/bin/env bash
# Smoke a packaged release archive the way a user meets it: verify the
# checksum, unpack outside the checkout, and run the binaries with an empty
# PATH and environment. Checks a small model, then validates the
# counterexample of a violated invariant with the independent validator.
set -euo pipefail

if [[ $# != 1 ]]; then
  echo "usage: $0 ARCHIVE.tar.gz" >&2
  exit 2
fi

archive=$(realpath "$1")
name=$(basename "$archive" .tar.gz)
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
python=$(command -v python3)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

(
  cd "$(dirname "$archive")"
  if [[ "$name" == *-apple-darwin ]]; then
    shasum -a 256 -c "$name.tar.gz.sha256"
  else
    sha256sum --check "$name.tar.gz.sha256"
  fi
)
if tar -tzf "$archive" | grep -Ev "^$name(/|\$)"; then
  echo "smoke: the archive holds entries outside $name/" >&2
  exit 1
fi
tar -xzf "$archive" -C "$work"
package="$work/$name"
for file in dive tlc LICENSE README.md share/dive/tla/FramedFunctions.tla \
  licenses/README.md licenses/stdlib/LICENSE licenses/pluscal/LICENSE \
  licenses/community-modules/LICENSE licenses/tlaps/LICENSE; do
  if [[ ! -f "$package/$file" ]]; then
    echo "smoke: the archive lacks $file" >&2
    exit 1
  fi
done

if [[ "$name" == *-apple-darwin ]]; then
  expected_minimum=${MACOSX_DEPLOYMENT_TARGET:-11.0}
  for binary in dive tlc; do
    codesign --verify --strict "$package/$binary"
    if [[ "$(lipo -archs "$package/$binary")" != arm64 ]]; then
      echo "smoke: $binary is not an arm64-only binary" >&2
      exit 1
    fi
    minimum=$(vtool -show-build "$package/$binary" | awk '$1 == "minos" { print $2 }')
    if [[ "$minimum" != "$expected_minimum" ]]; then
      echo "smoke: $binary needs macOS $minimum, expected $expected_minimum" >&2
      exit 1
    fi
    # Only libraries every macOS install has.
    if otool -L "$package/$binary" | tail -n +2 | grep -Ev '^[[:space:]]+(/usr/lib/|/System/Library/)'; then
      echo "smoke: $binary links a library outside the system" >&2
      exit 1
    fi
  done
fi

run() {
  env -i PATH= "$@"
}

models="$work/models"
mkdir "$models"
cp "$repo_root"/docs/user/examples/Counter.tla "$repo_root"/docs/user/examples/Counter.cfg \
  "$repo_root"/docs/user/examples/CounterViolation.cfg "$models/"
cd "$models"

version=$(run "$package/dive" --version)
echo "$version"
[[ "$version" == "dive "* ]]

run "$package/dive" check Counter.tla --workers 4 --seed 7 --fp 0 --output json > success.json
status=0
run "$package/dive" check Counter.tla --config CounterViolation.cfg --seed 7 --fp 0 --output json \
  > violation.json || status=$?
if [[ "$status" != 12 ]]; then
  echo "smoke: the violated invariant exited $status, expected 12" >&2
  exit 1
fi
"$python" -I "$repo_root/scripts/smoke-release-reports.py" success.json violation.json trace.json
run "$package/dive" validate-trace Counter.tla --config CounterViolation.cfg --trace trace.json \
  --seed 7 --fp 0 --output json > validation.json
if ! grep -Eq '"result": *"valid"' validation.json; then
  echo "smoke: the counterexample did not validate" >&2
  cat validation.json >&2
  exit 1
fi

status=0
run "$package/tlc" -config CounterViolation.cfg Counter.tla > tlc.out 2>&1 || status=$?
if [[ "$status" != 12 ]] || ! grep -q "Invariant StrictBound is violated" tlc.out; then
  echo "smoke: tlc exited $status without reporting the violated invariant" >&2
  cat tlc.out >&2
  exit 1
fi
"$python" -I "$repo_root/scripts/symbolic/installed-smoke.py" "$package/dive"
"$python" -I "$repo_root/scripts/bare-use-smoke.py" "$package/dive" --archive
echo "smoke: $name passed"
