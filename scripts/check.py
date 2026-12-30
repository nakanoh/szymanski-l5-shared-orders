"""Metadata, source and replay checks. All failures are fatal."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys

def require(ok, label):
    if not ok:
        raise SystemExit('FAIL ' + label)

def tracked():
    return sorted(Path(p) for p in subprocess.check_output(
        ['git','ls-files','-z'], text=True).split('\0') if p)

def dig(b):
    return hashlib.sha256(b).hexdigest()

def manifest():
    paths = [p for p in tracked() if p.name != 'SHA256SUMS']
    require(all(p.is_file() and not p.is_symlink() for p in paths),'regular files')
    return ''.join(f'{dig(p.read_bytes())}  {p}\n' for p in paths)

def clean(entries):
    bad = re.compile(r'/(?:work' + r'ing_dir|home|root|private|mnt|tmp|Users|workspace[s]?|var/folders)/'
        r'|[a-zA-Z]:\\(?:Users|Temp)\\|(?:gh[pours]_|github_pat_)[A-Za-z0-9_]{15,}|'
        r'[\w.+-]+@gmail[.]com|submit[.]palomar|PALOMAR-[0-9]|BEGIN [A-Z ]*PRIVATE KEY')
    for fn, data in entries.items():
        require(not bad.search(fn+'\n'+data.decode()),'privacy '+fn)
    print('privacy_files='+str(len(entries))+' path_secret_private_id_hits=0')

def config():
    return json.loads(Path('comparator.json').read_text())

def sources():
    return [p for p in tracked() if p.suffix == '.lean']

def metadata():
    import yaml
    req = ['Hirofumi Nakano']
    url = 'https://github.com/nakanoh/szymanski-l5-shared-orders'
    m = Path('formalization.yaml')
    require(m.is_file() and not m.is_symlink(), 'metadata file')
    doc = yaml.safe_load(m.read_text())
    p = doc['project']
    require(doc['version']=='v0.4' and p['authors']==req and p['responsible_maintainers']==req,'v0.4')
    require(p['repository']==doc['repository']['url']==url,'repository')
    src=doc['sources'][0]
    require(src['commit']=='d3dbc6f0a6e87ee69238d653b045db30ca5a6c63' and
            src['blob']=='176716384bb4e39c9c809cb4e26ac746493feb47' and
            src['path']=='FormalConjectures/Wikipedia/SzymanskiConjecture.lean','upstream')
    name = '\u306a\u304b\u306e'
    lic = Path('LICENSE').read_text()
    require(name not in Path('README.md').read_text() and 'Copyright 2026 Hirofumi Nakano' in lic and
            all(s not in lic for s in ['[yyyy]',name,'nakanoh','[name of copyright owner]']),'attribution')
    print('version',doc['version'],'authors',p['authors'],'responsible_maintainers',p['responsible_maintainers'])
    print('repository',url)
    print('source',src['commit'],src['blob'],src['path'])
    print('README and LICENSE PASS')
    cfg=config()
    require(set(cfg)=={'challenge_module','solution_module','theorem_names','permitted_axioms'} and
        cfg['challenge_module']=='Challenge' and cfg['solution_module']=='Solution' and
        cfg['permitted_axioms']==['propext','Quot.sound','Classical.choice'] and
        len(set(cfg['theorem_names']))==len(cfg['theorem_names'])==12,'comparator')
    print('comparator_keys=4 targets=12 permitted_axioms='+str(cfg['permitted_axioms']))
    require(set(['Challenge.lean','Solution.lean','Audit.lean'])<=set(map(str,sources())),'source set')
    require(all(p.is_file() and not p.is_symlink() for p in tracked()),'regular files')
    for path in sources():
        b=path.read_bytes()
        s=b.decode()
        lines=s.splitlines()
        print(dig(b),len(lines),len(b),path)
        require(lines[0]=='module' and len(lines)<=10000,'module or lines')
        require(path.name!='Challenge.lean' or len(lines)<=1000 and len(b)<=102400,'Challenge size')
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',s),'proof token')
    print(f'lean_files={len(sources())} symlinks=0 missing_module_headers=0 prohibited_tokens=0')
    clean({str(p):p.read_bytes() for p in tracked()})
    print('metadata PASS')

def replay():
    for p in sources():
        m = p.stem
        print('$ leanchecker -v',m,flush=True)
        r = subprocess.run(['leanchecker','-v',m],text=True,stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,env=dict(os.environ,LEAN_NUM_THREADS='1'))
        print(r.stdout,end='',flush=True)
        require(r.returncode==0 and 'replaying '+m in r.stdout.splitlines(),m)
        print('leanchecker',m,'PASS exit=0',flush=True)
    print('leanchecker PASS modules='+str(len(sources())))

if __name__=='__main__':
    command=sys.argv[1]
    if command=='metadata':
        metadata()
    elif command=='imports':
        print(*sorted({x for p in sources() for x in re.findall(
          r'^(?:public )?import (Mathlib[\w.]+)',p.read_text(),re.M)}),sep='\n')
    elif command=='manifest':
        path=Path('SHA256SUMS')
        if '--write' in sys.argv:
            path.write_text(manifest())
        require(manifest()==path.read_text(),'source manifest')
        print('manifest PASS',len(manifest().splitlines()))
    elif command=='leanchecker':
        replay()
    elif command=='axioms':
        raw=Path(sys.argv[2]).read_text()
        lines=re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]", raw,re.M)
        require(sorted(n for n,_ in lines)==sorted(config()['theorem_names']),'audit coverage')
        for n,aks in lines:
            require(set(aks.split(', '))<=set(config()['permitted_axioms']),n)
        print('axioms PASS targets='+str(len(lines)))
    elif command=='comparator':
        out=Path(sys.argv[2]).read_text().splitlines()
        for verdict in ['Lean default kernel accepts the solution','Your solution is okay!']:
            require(verdict in out,'comparator')
        print('comparator PASS')
    else:
        raise SystemExit('unknown command')
