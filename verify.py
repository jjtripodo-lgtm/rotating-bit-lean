"""Run under lake env after lake build."""
from pathlib import Path
import re,subprocess,tempfile,hashlib,os
root=Path(__file__).resolve().parent
def inspect(report):
    names=(root/'theorems.txt').read_text().splitlines()
    assert len(names)==len(set(names))==819
    found=set()
    for line in report.splitlines():
        match=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",line)
        if not match or match[1] in found or (match[2] and not set(match[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
            raise ValueError(line)
        found.add(match[1])
    if found!=set(names): raise ValueError(found.symmetric_difference(names))
    print(len(found),'declarations, standard axioms only')
def sources():
    for row in (root/'SHA256SUMS').read_text().splitlines():
        h,name=row.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h: raise ValueError(name)
    inspect((root/'audit.txt').read_text())
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    if (root/'SHA256SUMS').exists(): sources()
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'Review.lean'
        f.write_text('import Solution\n'+''.join('#print axioms '+n+'\n' for n in (root/'theorems.txt').read_text().splitlines()))
        out=subprocess.check_output(['lean','-t0','-j1',str(f)],text=True)
        inspect(out)
        if (root/'audit.txt').exists() and (root/'audit.txt').read_text()!=out: raise ValueError('report mismatch')
        if not (root/'audit.txt').exists(): (root/'audit.txt').write_text(out)
