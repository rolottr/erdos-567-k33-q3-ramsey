"""Match definitions and elaborate each catalogue type without importing open problems."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
PINS = {
    "reductions/Reduction567.lean": "01fdb69ae97b3672491f085c4d5196f2cfd5047f",
    "blocks/Core567.lean": "f8e3d4595c56064d4e66dba2b7cffcbd6ae5ddee",
}
FILES = json.loads(Path(__file__).with_name("upstream.json").read_text())


def fetch(pin, stem, record):
    folder = ("FormalConjectures/ErdosProblems" if stem == "567" else
              "FormalConjecturesForMathlib/Combinatorics/SimpleGraph")
    url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{pin}/{folder}/{stem}.lean"
    with urllib.request.urlopen(url, timeout=30) as response:
        data = response.read()
    if hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise SystemExit(f"Unexpected digest for {url}")
    for name, decl in record["declarations"].items():
        suffix = " := by" if name.startswith("erdos_") else ""
        if "\n" + decl + suffix + "\n" not in data.decode():
            raise SystemExit(f"Missing upstream declaration {name}")


for filename, pin in PINS.items():
    path = ROOT / filename
    source = path.read_text()
    commands = [f"import {path.stem}", "open SimpleGraph Erdos567"]
    for stem, record in FILES.items():
        if "--fetch" in sys.argv:
            fetch(pin, stem, record)
        for name, decl in record["declarations"].items():
            if path.stem == "Core567" and name in ("hypercube", "Q3", "erdos_567.parts.i"):
                continue
            if not name.startswith("erdos_"):
                if "\n" + decl + "\n" not in source:
                    raise SystemExit(f"{filename} differs from upstream for {name}")
                continue
            goal = decl.split(" : ")[1]
            graph = {"erdos_567.parts.i": "Q3", "erdos_567.parts.ii": "K33"}[name]
            commands.append(f"""example : ({goal}) =
              (∃ c > (0 : ℝ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
                (∀ v, 0 < H.degree v) →
                (graphRamsey {graph} H : ℝ) ≤ c * H.edgeSet.ncard) := rfl""")
            print(f"{filename} checking {decl}", flush=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=path.parent, check=True,
                   text=True, input="\n".join(commands) + "\n")
print("Upstream definition and type checks passed")
