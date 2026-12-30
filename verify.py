"""Check these proofs in an empty build folder with Lean 4.19.0.\nThe real, post, beyond, quartic, critical and all groups require a compiled Mathlib 4.19 checkout."""
from pathlib import Path
import sys,argparse,hashlib,os,re,shutil,subprocess,tempfile
root=Path(__file__).resolve().parent
def sha(p):
    return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def mods(which):
    boundary=['Boundary/'+m for m in 'Core Stairs Blocks Tail Probe Envelope Growth Dips Anchor Capture Dichotomy Offsets Realize Recognition Ranks Signal SignalBound SignalRule SignalSeed SignalStart SignalRead SignalTail'.split()]
    cross=['Cross/'+m for m in 'Potential Shift Budget Propagate Early Shadow Crossover Arithmetic Rungs Trap Anchor'.split()]
    real=['Limit/'+m for m in 'Floor Pieces Approx Uniform Profile Scale Audit Correction Clocks Allowance Sample Induction Cubic Means Joint Euler EulerLimit Velocity Transfer Product Counterexample Sharp Post Switch Fraction Counting Density Proportion Window BandStep Beyond RungSize RungStrip Reserve AdvanceChain Quartic QuarticLog QuarticProfile QuarticEuler QuarticUnified QuarticRatio QuarticMain QuarticPath QuarticSharp'.split()]
    pulse=['Pulse/'+m for m in 'Core Repeats Counts Tail Clean Down Unit Close'.split()]
    after=['After/'+m for m in 'Pattern Sums Advance Tests Costs Plans Start Opening Full Teeth Count'.split()]
    unit=['UnitCase/'+m for m in 'Word Start Negative Head Positive Profile Advance Base Lift Rows Mass Census Counts Law'.split()]
    if which=='unit':return boundary[:5]+cross[:8]+pulse[:1]+unit
    if which=='after':return boundary+cross+after
    if which=='beyond':return boundary+cross+real[:14]+real[28:31]
    if which=='quartic':return boundary+cross+real[:17]+real[21:22]+real[28:]
    if which=='post':return boundary+cross+after+real[:7]+real[22:28]
    if which=='pulse':return pulse
    if which=='all':return boundary+cross+pulse+after+real+unit
    if which=='real':return boundary+cross+after+real
    if which=='boundary':return boundary
    if which=='critical':return boundary+cross+real[:5]+real[17:21]
    if which=='crossover':return boundary[:4]+cross
    return boundary+cross+pulse+after+unit
def main():
    if hasattr(sys.stdout, 'reconfigure'): sys.stdout.reconfigure(errors='backslashreplace')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group',choices=['all','core','real','boundary','critical','crossover','pulse','after','post','beyond','quartic','unit'],nargs='?',default='core')
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--mathlib',type=Path,help='Path to a local mathlib4 checkout at v4.19.0 with compiled dependencies')
    args=parser.parse_args()
    exe=shutil.which(args.lean)
    if not exe:raise RuntimeError('Specify the path to Lean 4.19.0 with --lean')
    exe=os.path.abspath(exe)
    version=subprocess.check_output([exe,'--version']).decode().strip()
    if not re.search(r'version 4\.19\.0\b',version):raise RuntimeError('Expected Lean 4.19.0')
    print(version)
    inputs={s.split('  ')[1]:s.split('  ')[0] for s in (root/'evidence'/'lean-inputs.sha256').read_text(encoding='utf-8').splitlines()}
    files=mods(args.group)
    if args.group=='all' and set(inputs)!={m+'.lean' for m in files}:raise RuntimeError('Incomplete module list')
    search=[]
    if args.group in ['all','real','critical','post','beyond','quartic']:
        m=(args.mathlib or root/'.lake/packages/mathlib').resolve()
        sha_math='c44e0c8ee63ca166450922a373c7409c5d26b00b'
        if not (m/'.lake/build/lib/lean/Mathlib/Data/Real/Sqrt.olean').exists():
            raise RuntimeError('Get the Mathlib v4.19.0 cache first, see README.md')
        rev=subprocess.check_output(['git','-C',str(m),'rev-parse','HEAD']).decode().strip()
        if rev!=sha_math:raise RuntimeError('Wrong Mathlib revision: '+rev)
        print('Mathlib',rev)
        packages=m/'.lake/packages'
        if not packages.is_dir():packages=m.parent
        paths=[m]+sorted(p for p in packages.iterdir() if p!=m and p.is_dir())
        search=[str(p/'.lake/build/lib/lean') for p in paths if (p/'.lake/build/lib/lean').is_dir()]
    (root/'_build').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root/'_build') as temp:
        new=Path(temp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(new)]+search),LEAN_NUM_THREADS='1')
        env.pop('LEAN_SRC_PATH',None)
        for mod in files:
            src=mod+'.lean'
            dst=new/src
            if sha(root/src)!=inputs[src]:raise RuntimeError('Source file changed: '+src)
            dst.parent.mkdir(exist_ok=True)
            shutil.copyfile(root/src,dst)
            cmd=[exe,'-j1','-t0','-s','16384','-DElab.async=false','-o',mod+'.olean',src]
            p=subprocess.run(cmd,cwd=new,env=env,capture_output=True)
            text=(p.stdout+p.stderr).decode('utf-8',errors='replace')
            print(mod)
            print(text.strip(),flush=True)
            if p.returncode!=0 or 'warning:' in text or 'sorry' in text or 'depends on axioms' not in text and 'does not depend on any axioms' not in text:
                raise RuntimeError('Check failed: '+mod)
            for s in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text):
                if {v.strip() for v in s.split(',') if v.strip()}-{'propext','Quot.sound','Classical.choice'}:
                    raise RuntimeError('Unexpected axioms: '+s)
        print('Lean checked all selected modules:',len(files))
if __name__=='__main__':main()
