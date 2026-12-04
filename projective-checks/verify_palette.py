"""Compile and independently kernel-replay the four finite palette theorems."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

def main():
    lean=shutil.which("lean")
    if lean is None:
        raise SystemExit("Place the Lean 4.35.0 bin directory on PATH.")
    lean=Path(lean).resolve()
    binary=Path(subprocess.check_output([lean,"--print-prefix"],text=True).strip())/"bin"
    env={**os.environ,"PATH":str(binary)+os.pathsep+os.environ["PATH"]}
    version=subprocess.check_output([binary/"lean","--version"],text=True,env=env).strip()
    assert "version 4.35.0," in version
    here=Path(__file__).resolve().parent
    source=here/"Palette.lean"
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",source.read_text())
    print(version)
    with tempfile.TemporaryDirectory(prefix="projective-palette-") as temp:
        temp=Path(temp)
        env["LEAN_PATH"]=str(temp)
        out=subprocess.check_output([binary/"lean","-o",temp/"Palette.olean",source.name],cwd=here,env=env,text=True)
        recorded=set()
        for line in out.strip().splitlines():
            m=re.fullmatch(r"'ProjectivePalette\.([A-Za-z]+)' depends on axioms: \[(.+)\]",line)
            assert m and set(m.group(2).split(", ")) <= {"propext","Classical.choice","Quot.sound"},line
            recorded.add(m.group(1))
        assert recorded=={"complement","chooseEndpoint","distinctOldEdges","reciprocalOffers"}
        print(out.strip())
        replay=subprocess.run([binary/"leanchecker","--verbose","Palette"],cwd=temp,env=env,text=True,capture_output=True,check=True)
        result=(replay.stdout+replay.stderr).strip()
        assert "replaying Palette" in result.splitlines()
        print(result)

if __name__=="__main__":
    main()
