from pathlib import Path
import hashlib
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MODULES = ("Pile", "Clock", "Tail", "Energy", "AgeDeck")
EXPECTED = {
    "Age.valid", "Age.reads", "Age.time_iff", "Age.compose",
    "Age.tail", "Age.Lid", "Age.transfer",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, env):
    proc = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf8")
    if proc.returncode:
        raise RuntimeError(proc.stdout or f"exit code {proc.returncode}: {args}")
    return proc.stdout.strip()


def verify():
    env = os.environ.copy()
    git = Path(os.environ.get("ProgramFiles", r"C:\Program Files"), "Git", "cmd")
    if (git / "git.exe").is_file():
        env["PATH"] = str(git) + os.pathsep + env.get("PATH", "")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text("utf8"))
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != "c44e0c8ee63ca166450922a373c7409c5d26b00b":
        raise RuntimeError("Mathlib revision does not match the audited source")
    version = run(["lake", "env", "lean", "--version"], env)
    if "version 4.19.0" not in version:
        raise RuntimeError(version)
    out = [version, "Mathlib commit " + mathlib["rev"]]
    for name in (*MODULES, "Replay"):
        digest = hashlib.sha256((ROOT / (name + ".lean")).read_bytes()).hexdigest()
        out.append(f"{name}.lean SHA256 {digest}")
    out.append(run(["lake", "build", "AgeDeck"], env))
    lib = ROOT / ".lake" / "build" / "lib" / "lean"
    for name in MODULES:
        out.append(run(["lake", "env", "lean", "-DwarningAsError=true",
                        "-o", str(lib / (name + ".olean")), name + ".lean"], env))
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out[-1])
    if {name for name, _ in reports} != EXPECTED or len(reports) != len(EXPECTED):
        raise RuntimeError("Missing or unexpected axiom reports\n" + out[-1])
    for name, axioms in reports:
        if set(axioms.split(", ")) - ALLOWED:
            raise RuntimeError(f"Unexpected axiom for {name}: {axioms}")
    replay = run(["lake", "env", "lean", "--run", "Replay.lean"], env)
    match = re.search(r"Kernel replay passed for (\d+) declarations", replay)
    if not match or int(match.group(1)) < 350:
        raise RuntimeError(replay)
    out.append(replay)
    for name in MODULES[:-1]:
        text = (ROOT / (name + ".lean")).read_text("utf8")
        if re.search(r"^\s*(?:sorry|admit|axiom)\b", text, re.M):
            raise RuntimeError(f"Found an unchecked declaration in {name}.lean")
    record = "\n".join(out) + "\n"
    (ROOT / "verification.txt").write_text(record, encoding="utf8")
    print(record, end="")


if __name__ == "__main__":
    verify()
