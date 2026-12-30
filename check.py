"""Check the deposit offline. Use --extract or --build explicitly for further work."""
import argparse, csv, hashlib, io, json, os, subprocess, sys
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'Andante-vAlpha-Belege.zip'
PINS = {
 'Dirichlet': ('4.35.0','56a005855ea17e0b0958f73ec801ae140b0a1679','Replay.log',207891),
 'Zahlkoerper': ('4.34.1','d13f23b723b8a846827a245b89c10fc7d3f11612','ReplayDedekind.log',129202)
}
def require(test, note):
    if not test:
        raise SystemExit('FAIL ' + str(note))
def sha(b):
    return hashlib.sha256(b).hexdigest()
def check_zip(z):
    names=z.namelist()
    require(z.testzip() is None and len(set(names))==len(names),'ZIP integrity')
    for p in names:
        path=PurePosixPath(p)
        require(not path.is_absolute() and '..' not in path.parts and '\\' not in p,p)
        require((z.getinfo(p).external_attr >> 16) & 0o170000 != 0o120000,p)
def check_pin(load, key):
    version,commit,_,_=PINS[key]
    require(load('lean-toolchain').decode().strip()=='leanprover/lean4:v'+version,key)
    xs=json.loads(load('lake-manifest.json'))['packages']
    require([p['rev'] for p in xs if p['name']=='mathlib']==[commit],key)
def check():
    require(sha(DATA.read_bytes())=='1598f85fa2aab333144244d62bd4f259ba8d58f587e29c186c3ba433f2379cd7','archive')
    check_pin(lambda n:(ROOT/n).read_bytes(),'Dirichlet')
    with ZipFile(DATA) as src, ZipFile(ROOT/'Kernel-Replay.zip') as checks:
        check_zip(src)
        check_zip(checks)
        for key,(_,_,log,count) in PINS.items():
            load=lambda p:src.read('Lean/'+key+'/'+p)
            check_pin(load,key)
            out=checks.read(key+'/'+log)
            require(out==load(log) and ('CLOSURE '+str(count)+'\n').encode() in out,key+' replay')
            rows=csv.DictReader(io.StringIO(checks.read(key+'/Ursprung.tsv').decode()),delimiter='\t')
            require(sum(int(r['Deklarationen']) for r in rows)==count,key+' origin')
            print(key, count, 'declarations, matching replay logs')
        for line in checks.read('SHA256SUMS').decode().splitlines():
            h,n=line.split('  ',1)
            require(sha(checks.read(n))==h,n)
    out=subprocess.check_output([sys.executable,'-IB',str(ROOT/'Eintritt.py')])
    require(out==(ROOT/'Eintritt.log').read_bytes(),'entry calculations')
    print('Archives, dependency pins, replay transcripts and finite examples OK.')
def run(args,cwd):
    subprocess.run(args,cwd=cwd,check=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extract',type=Path,help='expand to a new directory')
    parser.add_argument('--build',action='store_true',help='build and replay with Lake, may fetch dependencies')
    opts=parser.parse_args()
    check()
    if opts.extract:
        opts.extract.mkdir(parents=True,exist_ok=False)
        with ZipFile(DATA) as z:
            z.extractall(opts.extract)
    if opts.build:
        if not opts.extract:
            parser.error('--build requires --extract NEW_DIRECTORY')
        run(['lake','build','AndanteFenster'],ROOT)
        for k,targets,replay in [('Dirichlet',['Corollary','Knoten'],['Replay.lean','LFunction_eq_zero_re','riemannHypothesis','product_line']),('Zahlkoerper',['Dedekind'],['ReplayDedekind.lean'])]:
            wd=opts.extract/'Lean'/k
            run(['lake','build',*targets],wd)
            require(subprocess.check_output(['git','-C',str(wd/'.lake/packages/mathlib'),'rev-parse','HEAD']).decode().strip()==PINS[k][1],k+' checkout')
            run(['lake','env','lean','--run',*replay],wd)
if __name__=='__main__':
    main()
