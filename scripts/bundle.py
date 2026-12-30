"""Package a checked source tree and validate the extracted file set."""
from pathlib import Path
import os, subprocess, zipfile, tempfile
from check import tracked,clean,require,dig,manifest

require(manifest()==Path('SHA256SUMS').read_text(),'source digests')
entries={'source/'+str(p):p.read_bytes() for p in tracked()}
logs=Path('verification-logs')
ver=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
require((logs/'revision.log').read_text().strip()==ver,'revision')
for key in ('revision','authors','manifest','metadata','toolchain','sandbox','build',
            'axioms','leanchecker','comparator','imports'):
    path=logs/(key+'.log')
    require(path.is_file() and path.stat().st_size and not path.is_symlink(),key)
    entries['logs/'+path.name]=path.read_bytes()
require('leanchecker PASS modules=7' in (logs/'leanchecker.log').read_text(),'replay')
require('Build completed successfully' in (logs/'build.log').read_text(),'build')
for key in ('axioms','comparator'):
    subprocess.run(['python3','scripts/check.py',key,str(logs/(key+'.log'))],check=True)
run=os.environ.get('GITHUB_RUN_ID')
where=('GitHub Actions run https://github.com/nakanoh/szymanski-l5-shared-orders/actions/runs/'+run+
       '\nJob '+os.environ['GITHUB_JOB']+' through the archive step. See the run page for its final conclusion.') if run else (
       'GitHub Codespaces. GitHub Actions and the Ubuntu AppArmor profile step are UNVERIFIED in this copy.')
header=f"""# Verification record

Revision {ver}

{where}

Twelve checked declarations. SELF-CONTAINED / EXPLICIT within the scope of source/README.md.
No external theorem parameter. No claim of a solution of the upstream conjecture.
Source archive hashes and manuscript fidelity UNVERIFIED. No tamper count certified.
The W4 extremal estimates, H4 coefficient computation and D5/D6 lower bounds are excluded.

The duplicate searches preceded development. No same-result match was identified.
Raw empty responses and related PR identifiers follow. Nonempty PR rows list selected fields.
This record does not establish novelty.

"""
report=header+Path('evidence/pr.jsonl').read_text()+Path('evidence/palomar.json').read_text()
for path,data in entries.items():
    if path.startswith('logs/'):
        report+='\n----- '+path+' -----\n'+data.decode()
entries['AUDIT.txt']=report.encode()
clean(entries)
entries['SHA256SUMS']=''.join(f'{dig(b)}  {p}\n' for p,b in sorted(entries.items())).encode()
dest=Path('szymanski-l5-verification.zip')
with zipfile.ZipFile(dest,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for fn,b in sorted(entries.items()):
        z.writestr(fn,b)
with tempfile.TemporaryDirectory() as td,zipfile.ZipFile(dest) as z:
    require(z.testzip() is None and sorted(z.namelist())==sorted(entries),'ZIP CRC and inventory')
    z.extractall(td)
    for folder in (Path(td),Path(td)/'source'):
        check=subprocess.check_output(['sha256sum','-c','SHA256SUMS'],cwd=folder,text=True)
        print(check,end='')
        print('SHA256SUMS PASS',len(check.splitlines()))
    clean({fn:(Path(td)/fn).read_bytes() for fn in entries})
print('ZIP',dest,'files',len(entries),'bytes',dest.stat().st_size,'sha256',dig(dest.read_bytes()))
