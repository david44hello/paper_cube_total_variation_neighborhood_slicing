#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

if [[ -f FROZEN_STATEMENTS_SHA256SUMS ]]; then
  (cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
fi

python3 - <<'PY'
import json
import re
from pathlib import Path

config = json.loads(Path("comparator.json").read_text())
names = config["theorem_names"]
if len(names) != 8 or len(set(names)) != 8:
    raise SystemExit("Expected eight distinct comparison targets")
if set(config["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("Unexpected axiom list in comparator.json")
probe = Path("PrintAxioms.lean").read_text()
for command in ("#check @", "#print axioms "):
    if re.findall("^" + command + r"(\S+)", probe, re.M) != names:
        raise SystemExit("PrintAxioms.lean and comparator.json disagree")
challenge = Path("RegistryChallenge.lean")
if config["challenge_module"] != challenge.stem or config["solution_module"] != "RegistrySolution":
    raise SystemExit("Unexpected comparison modules")
if len(re.findall(r"\bsorry\b", challenge.read_text())) != len(names):
    raise SystemExit("Expected eight open proofs in the challenge")
for path in Path(".").rglob("*.lean"):
    if ".lake" in path.parts or ".git" in path.parts:
        continue
    source = path.read_text()
    if re.search(r"\b(axiom|admit|native_decide|implemented_by|extern|unsafe|csimp)\b", source):
        raise SystemExit(f"Check the declaration or tactic in {path}")
    if path != challenge and re.search(r"\bsorry\b", source):
        raise SystemExit(f"Open proof in {path}")
PY

if [[ ${1:-} == --test ]]; then
  echo "Source checks passed."
  exit 0
fi

lake exe cache get
lake build CubeTV RegistryChallenge RegistrySolution
report=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$report"
python3 - "$report" <<'PY'
import json
import re
import sys
from pathlib import Path

config = json.loads(Path("comparator.json").read_text())
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", sys.argv[1])
if sorted(name for name, _ in reports) != sorted(config["theorem_names"]):
    raise SystemExit("Missing or unexpected axiom reports")
for name, text in reports:
    extra = {entry.strip() for entry in text.split(",")} - set(config["permitted_axioms"])
    if extra:
        raise SystemExit(f"Unexpected axioms in {name} — {sorted(extra)}")
PY

PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config=comparator.json
