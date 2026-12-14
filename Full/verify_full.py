from pathlib import Path
import argparse
import hashlib
import tempfile
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MODULES = ("Pile", "Clock", "Tail", "Energy", "Profile", "Threshold",
           "Asymptotic", "Rigidity", "Scaling", "Convergence", "AgeDeck")
EXPECTED = {
    "Age.valid", "Age.reads", "Age.time_iff",
    "Age.compose", "Age.tail", "Age.Lid",
    "Age.transfer", "Age.mass_limit", "Age.b_hasSum",
    "Age.normalized_unique", "Age.somos_step", "Age.somos_below",
    "Age.somos_critical", "Age.somos_above", "Age.somos_unique",
    "Age.Curves.identify", "Age.scale_curves", "Age.frequency_limit",
    "Age.distinct_eq", "Age.A402125", "Age.empirical_sum",
    "Age.error_sum", "Age.distribution_limit", "Age.reading_time_limit",
    "Age.rest_asymptotic", "Age.weight_asymptotic",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, env):
    proc = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf8")
    if proc.returncode:
        raise RuntimeError(proc.stdout or f"exit code {proc.returncode}: {args}")
    return proc.stdout.strip()


def verify(cached=False):
    env = os.environ.copy()
    git = Path(os.environ.get("ProgramFiles", r"C:\Program Files"), "Git", "cmd")
    if (git / "git.exe").is_file():
        env["PATH"] = str(git) + os.pathsep + env.get("PATH", "")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text("utf8"))
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != "c44e0c8ee63ca166450922a373c7409c5d26b00b":
        raise RuntimeError("Mathlib revision does not match the audited source")
    if not cached:
        run(["lake", "build", "AgeDeck"], env)
    prefix = [] if cached else ["lake", "env"]
    sysroot = Path(run([*prefix, "lean", "--print-prefix"], env).splitlines()[-1])
    lean = str(sysroot / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    version = run([lean, "--version"], env)
    if "version 4.19.0" not in version:
        raise RuntimeError(version)
    packages = ROOT / manifest["packagesDir"]
    checkout = (packages / "mathlib").resolve()
    if (checkout / ".git").exists():
        rev = run(["git", "-c", f"safe.directory={checkout.as_posix()}",
                   "-C", str(checkout), "rev-parse", "HEAD"], env)
        if rev != mathlib["rev"]:
            raise RuntimeError("Mathlib checkout differs from the manifest")
    out = [version, "Mathlib manifest revision " + mathlib["rev"]]
    for name in (*MODULES, "Replay"):
        source = (ROOT / (name + ".lean")).read_bytes()
        digest = hashlib.sha256(source).hexdigest()
        out.append(f"{name}.lean SHA256 {digest}")
        if re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b", source) and name != "Replay":
            raise RuntimeError(f"Found an unchecked declaration or tactic in {name}.lean")
    deps = [packages / p["name"] / ".lake" / "build" / "lib" / "lean"
            for p in manifest["packages"]]
    with tempfile.TemporaryDirectory(dir=ROOT, prefix=".recheck-") as tmp:
        # Only freshly compiled local modules and external dependencies are visible.
        env["LEAN_PATH"] = os.pathsep.join([tmp, *(str(d) for d in deps if d.is_dir())])
        for name in MODULES:
            print(f"Checking {name}.lean", flush=True)
            report = run([lean, "-DwarningAsError=true", "-o",
                          str(Path(tmp) / (name + ".olean")), name + ".lean"], env)
            if report:
                out.append(report)
        print("Replaying local declarations", flush=True)
        replay = run([lean, "-DwarningAsError=true", "--run", "Replay.lean"], env)
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out[-1])
    if {name for name, _ in reports} != EXPECTED or len(reports) != len(EXPECTED):
        raise RuntimeError("Missing or unexpected axiom reports\n" + out[-1])
    for name, axioms in reports:
        if set(axioms.split(", ")) - ALLOWED:
            raise RuntimeError(f"Unexpected axiom for {name}: {axioms}")
    match = re.search(r"Kernel replay passed for (\d+) declarations", replay)
    if not match or int(match.group(1)) < 450:
        raise RuntimeError(replay)
    out.append(replay)
    out.append(f"Verified {len(reports)} axiom reports from {len(MODULES)} clean builds.")
    record = "\n".join(out) + "\n"
    (ROOT / "verification.txt").write_text(record, encoding="utf8", newline="\n")
    print(record, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cached", action="store_true",
                        help="use lean on PATH and existing compiled dependencies without Lake")
    verify(parser.parse_args().cached)
