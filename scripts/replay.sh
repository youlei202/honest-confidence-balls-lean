#!/usr/bin/env bash
# Run from the repository root with: lake env bash scripts/replay.sh
set -euo pipefail

cd -- "$(dirname -- "$0")/.."
shopt -s globstar nullglob
sources=(ConfidenceBalls/**/*.lean)
(("${#sources[@]}" > 0))

for path in "${sources[@]}" ProofAudit.lean; do
  module=${path%.lean}
  leanchecker -v "${module//\//.}"
done
