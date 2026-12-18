"""Rebuild the local library and inspect all its theorem dependencies."""
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
lib = "MidstreamGeopolitics"
allowed = {"Classical.choice", "propext", "Quot.sound"}
banned = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")
declaration = re.compile(r"(?m)^\s*theorem\s+([A-Za-z_]\w*)\b")


def require(ok, detail):
    if not ok:
        raise SystemExit(detail)


def run(log, *args):
    log.write("$ " + " ".join(args) + "\n")
    proc = subprocess.run(args, cwd=root, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    log.write(proc.stdout)
    log.flush()
    require(proc.returncode == 0 and not re.search(r"(?i)\b(?:warning|error):", proc.stdout),
            "Command failed or emitted diagnostics. Inspect lean_check.log")
    return proc.stdout


def audit(log):
    names = []
    for file in sorted(root.rglob("*.lean")):
        path = file.relative_to(root)
        if ".lake" in path.parts:
            continue
        src = file.read_text()
        require(not banned.search(src), f"Disallowed construct in {path}")
        found = declaration.findall(src)
        require(len(found) == len(re.findall(r"\b(?:theorem|lemma)\b", src)),
                f"Unexpected declaration syntax in {path}")
        names.extend(lib + "." + n for n in found)
        log.write(f"{path} {len(found)}\n")
    require(names and len(set(names)) == len(names), "Invalid declarations")
    require("version 4.33.1," in run(log, "lean", "--version"), "Unexpected Lean version")
    run(log, "nice", "-n", "15", "lake", "build")
    with tempfile.TemporaryDirectory(dir=root / ".lake") as tmp:
        driver = Path(tmp) / "Check.lean"
        driver.write_text("import " + lib + "\n" +
                          "".join("#print axioms " + n + "\n" for n in names))
        out = run(log, "nice", "-n", "15", "lake", "env", "lean", str(driver.relative_to(root)))
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out)
    require([n for n, _ in rows] == names, "Incomplete dependency report")
    union = set()
    for n, deps in rows:
        actual = {a.strip() for a in deps.split(",") if a.strip()}
        require(actual <= allowed, f"Unapproved dependency of {n}: {actual - allowed}")
        union.update(actual)
    result = f"PASS {len(names)} theorems, zero warnings, dependencies {sorted(union)}"
    log.write(result + "\n")
    print(result)


if __name__ == "__main__":
    with (root / "lean_check.log").open("w") as stream:
        audit(stream)
