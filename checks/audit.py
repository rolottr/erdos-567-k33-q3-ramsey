"""Reproduce the README catalogue and enforce the axiom allowlist."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
HEADER = "<!-- Lean catalogue -->"
PROJECTS = {"reductions": ["Reduction567"], "blocks": ["Core567", "Blocks", "Fiber"]}


def declarations(path):
    namespace = ""
    for line_no, line in enumerate(path.read_text().splitlines(), 1):
        if line.startswith("namespace "):
            namespace = line.split()[1]
        match = re.match(r"^(?:@\[simp\] )?(private )?(theorem|lemma) (\S+)", line)
        if match:
            name = namespace + "." + match[3]
            yield name, line_no, bool(match[1])


def audit(project, module):
    path = ROOT / project / (module + ".lean")
    names = list(declarations(path))
    commands = ["module", f"import all {module}", "set_option pp.piBinderTypes true",
                "set_option pp.deepTerms true", "set_option pp.proofs true"]
    for name, _, _ in names:
        commands.extend([f"#check {name}", f"#print axioms {name}"])
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=path.parent, text=True,
                         input="\n".join(commands) + "\n", stdout=subprocess.PIPE)
    if run.returncode:
        print(run.stdout)
        raise SystemExit(f"Could not inspect {module}")
    reports = list(re.finditer(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
        run.stdout, re.MULTILINE))
    if len(reports) != len(names):
        print(run.stdout)
        raise SystemExit(f"Expected {len(names)} axiom reports, received {len(reports)}")
    output = [f"### [{module}]({project}/{module}.lean) · {len(names)} declarations\n"]
    start = 0
    for (name, line, private), report in zip(names, reports):
        signature = run.stdout[start:report.start()].strip()
        axioms = set(re.findall(r"[\w.]+", report[2] or ""))
        expected = f"_private.{module}.0.{name}" if private else name
        if report[1] != expected or not signature.startswith(name) or not axioms <= ALLOW:
            raise SystemExit(f"Unexpected result for {name}\n{signature}\n{report[0]}")
        print(report[0].strip())
        label = "private" if private else "public"
        output.extend([
            "<details>",
            f"<summary><code>{name}</code> · {label}</summary>\n",
            f"[Source]({project}/{module}.lean#L{line})\n",
            "~~~lean", signature, "~~~\n",
            "Axioms " + (", ".join(f"<code>{a}</code>" for a in sorted(axioms)) or "none"),
            "\n</details>\n",
        ])
        start = report.end()
    return "\n".join(output)


catalogue = "\n".join(audit(project, module) for project, modules in PROJECTS.items()
                      for module in modules)
readme = ROOT / "README.md"
intro, marker, old = readme.read_text().partition(HEADER)
if not marker:
    raise SystemExit("Missing catalogue marker")
new = "\n\n" + catalogue
if "--write" in sys.argv:
    readme.write_text(intro + marker + new)
elif old != new:
    raise SystemExit("Signature or axiom drift in README.md")
print("Signature and axiom checks passed")
