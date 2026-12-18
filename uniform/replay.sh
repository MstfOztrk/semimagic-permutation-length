#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
modules="CoreSM Round Pairs Signed Weights Carry Digit Radix UniformSM AllEven Multiples LowerSM MovingSM AuditSM"
for name in $modules; do
  printf '\n--- %s.lean ---\n' "$name"
  lean --root="$PWD" -DwarningAsError=true -o "$name.olean" "$name.lean"
  echo 'exit 0'
done
printf '\nAll modules passed.\n'
sha256sum *.lean lean-toolchain lakefile.toml replay.sh
