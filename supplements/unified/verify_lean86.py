"""Cold audit of every theorem in Unified86.lean. Python 3.10+, Lean 4.33.1."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess


def main():
    path = Path(__file__).resolve().with_name("Unified86.lean")
    body = path.read_bytes()
    text = body.decode("utf-8")
    if re.search(r"\b(sorry|admit|axiom|sorryAx|unsafe|native_decide|ofReduceBool|ofReduceNat)\b", text):
        raise ValueError("unexpected proof escape")
    if re.findall(r"^import (\S+)", text, re.M) != ["Std"]:
        raise ValueError("unexpected import")
    found = re.findall(r"^theorem (\S+)", text, re.M)
    listed = re.findall(r"^#print axioms (\S+)", text, re.M)
    if len(found) != 30 or listed != ["Unified86." + k for k in found]:
        raise ValueError("incomplete theorem inventory")
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise RuntimeError("Point LEAN at Lean 4.33.1")
    lean = os.path.abspath(lean)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("expected Lean 4.33.1")
    print(version, flush=True)
    print(sha256(body).hexdigest(), path.name, flush=True)
    with TemporaryDirectory(prefix="unified86-") as root:
        Path(root, path.name).write_bytes(body)
        result = subprocess.run(
            [lean, "-j1", "-DwarningAsError=true", "-o", "Unified86.olean", path.name],
            env=dict(os.environ, LEAN_PATH=root), cwd=root, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    reports = re.findall(pattern, result.stdout)
    names = listed
    if len(set(names)) != len(names) or [k for k, _ in reports] != names:
        raise ValueError("missing or duplicated axiom report")
    for name, axes in reports:
        extra = {k.strip() for k in axes.split(",") if k.strip()} - {
            "propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise ValueError((name, extra))
    print("PASS Unified86, 30 theorem reports including auxiliary lemmas.")


if __name__ == "__main__":
    main()
