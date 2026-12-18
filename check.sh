#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${PREPARED_LEAN:-0}" != 1 ]]; then
  libpath="$(lake env printenv LEAN_PATH)"
  binpath="$(lake env printenv PATH)"
  export LEAN_PATH="$libpath"
  export PATH="$binpath"
fi
: "${LEAN_PATH:?Please prepare mathlib first}"
mkdir -p build
export LEAN_PATH="$PWD/build:$LEAN_PATH"
export LEAN_NUM_THREADS=1
lean --version
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)([^[:alnum:]_]|$)' Erdos827.lean; then
  echo 'Unexpected placeholder, axiom or external dependency.' >&2
  exit 1
fi
echo 'Compiling Erdos827.lean with --trust=0'
lean --trust=0 -j1 -o build/Erdos827.olean Erdos827.lean 2>&1 | tee build/axioms.log
for t in Erdos827.rainbow58 Erdos827.Plane.plane58; do
  grep -Fqx "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" build/axioms.log
done
echo 'Axiom reports checked for both main declarations.'
leanchecker -v Erdos827
echo 'PASS: Lean verification of the 58-point bound.'
