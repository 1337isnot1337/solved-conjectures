from pathlib import Path
import sys,os,subprocess,math,json,gzip,pickle,time
from math import ceil,comb
from fractions import Fraction
from functools import cache
n=int(sys.argv[1]);U=Path('.').resolve()
p=n//2;W=n*p;G=n-6+3*(p-2)
F=Path(os.environ["f"]).resolve()
root=U/f'n{n}';sys.path[:0]=[str(root/'src'),str(F),str(F.parent)]
import verify
from verify import table,upper,coefficients
from verify_hubs import fit_plane
from verify_hamiltonian import elementary
from socket_cell_average import conditional_outside_prices
from socket_price_transfer import support_bank,different_prices,overlap_credit
from cycle_socket_moment import joint_cost,rooted_prices
START=time.time()
def log(*a):print(int(time.time()-START),*a,flush=True)
def call(cmd,cwd=None):
 return subprocess.check_output(list(map(str,cmd)),text=True,cwd=cwd)
UNIT=10**12
@cache
def supp():
 f=root/'masks'
 if not f.exists():
  masks=support_bank(root/'supports')
  pickle.dump(masks,f.open('wb'))
 return pickle.load(f.open('rb'))
def getdir(lo,hi,opts=None,tag=''):
 work=root/f'w{lo}_{hi}{tag}'
 if (work/'done').exists():return work
 work.mkdir(exist_ok=True)
 avoid=U/'../order/avoid'
 for h in (0,1,2,5,6,9):
  folder=work/str(h)
  folder.mkdir(exist_ok=True)
  (folder/'region-prices.txt').write_text((F/'region-prices.txt').read_text().strip()+'\n'+(F/'socket-region-prices.txt').read_text())
  for q in range(3 if h%3==0 else h,n+1,3):
   with open(folder/f'root-{q}.txt','w')as target:
    subprocess.run(list(map(str,[avoid,n,1,q,'--design',lo,hi,min(q,h)])),stdout=target,check=True)
 prices=json.load(gzip.open(F/'near-component-prices.json.gz'))
 bank=prices[str(n)]
 if opts is None:
  opts=[v['rules']for v in bank if v['lo']<=(lo+hi)//2<=v['hi']]
  src=json.load(gzip.open(F/'short-spectra-prices.json.gz'))['1275-1275']['nine']['rule']
  opts.append({str(i):src[str(i)] for i in range(3,n//6+1)})
 log('tables',lo,hi)
 for h,marks,name,dest in [(9,3,'long-bounds',9),(0,3,'reverse-bounds',9),(6,2,'p6-forward',6),(0,2,'p6-reverse',6)]:
  os.chdir(work/str(h));table.cache_clear();upper.cache_clear()
  with (work/str(dest)/(name+'.txt')).open('w')as f:
   for rule in opts:
    dual={mode:fit_plane for mode in bank[0]['dual']}
    values=coefficients(n,lo,hi,rule,dual,hub='forward' if h else 'reverse',marks=marks)
    print(lo,hi,*values,file=f)
  log(name)
 os.chdir(U)
 (work/'done').touch()
 return work
def check(work,m,d,x,info=1):
 box=(m,m,d,d,x,x)
 cfile=work/f'c_{m}_{d}_{x}'
 if not cfile.exists():
  def callcap(op,h):return call([root/'caps',op,h,*box,0],work/str(h))
  capdata={};by={}
  for h in (0,1,2,5):
   for row in callcap('caps',h).splitlines():
    q,v=map(int,row.split());capdata[h,q]=Fraction(v,UNIT)
  for row in callcap('caps-by-count',5).splitlines():
   q,v,c=map(int,row.split());by.setdefault(q,[]).append((v,Fraction(c,UNIT)))
  pickle.dump((capdata,by),cfile.open('wb'))
 else:capdata,by=pickle.load(cfile.open('rb'))
 def cap(h,q):return min(capdata[h,q],capdata[0,q-h])
 avg=conditional_outside_prices(m,cap,by)
 pr=different_prices(cap,root/'transfer',root/'supports',supp(),expected_outside=avg)
 joint=joint_cost(m,m,d,d,cap,pr,overlap_credit(cap),avg)
 elem=elementary(cap)
 charge=ceil(UNIT*joint)+ceil(UNIT*elem)
 res=subprocess.run([root/'mass','joint','9',*map(str,box),str(-500*UNIT)],cwd=work/'9',capture_output=True,text=True)
 if res.returncode:raise ArithmeticError(res.stderr)
 mass=int(res.stdout.split()[0])
 if info:log('point',m,d,x,'frames',res.stderr.strip(),'single',float(elem),'two',float(joint),'up',charge/UNIT,'mass',mass/UNIT,'gap',(mass-charge)/UNIT)
 if info>1:log('details',list(map(float,rooted_prices(cap,avg))),list(map(float,pr.values())))
 return (mass-charge)/UNIT
def run(m):
 work=getdir(m,m)
 H=G*m-W*(p-3)
 for d,x in [(0,(H+1)//2),(0,H),(W,H+5*W),(W*(n//6-1),H+(n//6-1)*W*10)]:
  check(work,m,d,x,2 if not d and x<H else 1)
if __name__=='__main__':
 for arg in sys.argv[2:]:run(int(arg))

