from pathlib import Path
import sys,subprocess,os,re,shutil,math
U=Path('.').resolve()
F=Path(os.environ['f']).resolve()
n=int(sys.argv[1])
sys.path[:0]=[str(F),str(F.parent)]
from cut_transfer import rooted
p=n//2
types=len(list(rooted(p+1)))
W=n*p
G=n-6+3*(p-2)
out=U/f'n{n}'
out.mkdir(exist_ok=True)
root=out/'src'
root.mkdir(exist_ok=True)
print(n,types,W,G)
for a in ('verify','distinct_socket_pairs','cycle_socket_moment','verify_hamiltonian','socket_price_transfer','socket_cell_average'):
 pt=(F if (F/f'{a}.py').exists()else F.parent)/f'{a}.py'
 s=pt.read_text()
 # only edits in scratch
 if a=='verify':
  s=s.replace('n != 51',f'n != {n}').replace('Path(__file__).resolve().parent',f'Path("{F}")')
 elif a=='verify_hamiltonian':
  s=s.replace('51*756,pairings(52)',f'{n}*756,pairings({n+1})').replace('(2,1,1,5),14,1',f'(2,1,1,5),{n//3-3},1').replace('sys.path.insert(0','sys.path.append(0') if False else s.replace('51*756,pairings(52)',f'{n}*756,pairings({n+1})').replace('(2,1,1,5),14,1',f'(2,1,1,5),{n//3-3},1')
  s=s.replace('sys.path.insert(0,str(HERE.parent))','')
 else:
  rep={26:p+1,51:n,42:n-9,45:n-6,50:n-1,46:n-5,1275:W,3825:3*W,2550:2*W,1575:types,47:n-4,44:n-7,41:n-10,75:p*3,216:9*p-9,25:p}
  s=re.sub(r'\b\d+\b',lambda m:str(rep.get(int(m[0]),int(m[0]))),s)
 (root/f'{a}.py').write_text(s)
for a,name in (('accumulate_cycle_prices','transfer'),('rooted_socket_bounds','caps'),('joint_hub_bounds','mass')):
 s=(F/(a+'.cpp')).read_text()
 s=s.replace('nt!=1575',f'nt!={types}').replace('114*i-22*1275',f'{G}*i-{(p-3)*W}')
 s=re.sub(r'\b51\b',str(n),s)
 s=s.replace('return max(150*p,84*p+126*p6);','cerr<<"frame "<<m<<" "<<p<<" "<<p6<<"\\n";return max(150*p,84*p+126*p6);')
 cc=root/(a+'.cpp');cc.write_text(s)
 subprocess.run(['g++','-std=c++20','-O3','-DWILD_NUMBER_GROUPED_REGIONS','-I',str(F),str(cc),'-o',str(out/name)],check=True)
 print(name)

