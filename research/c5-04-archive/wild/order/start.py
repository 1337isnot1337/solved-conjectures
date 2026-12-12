import sys,math,time,json,os,pickle,subprocess,gzip
from pathlib import Path
from fractions import Fraction
from verify_short_spectra import HERE,UNIT,ABSORPTION,prepare
from verify_hamiltonian import elementary
from socket_cell_average import conditional_outside_prices
from socket_price_transfer import support_bank,different_prices,overlap_credit
from cycle_socket_moment import joint_cost,rooted_prices
W=Path(__file__).resolve().parent
st=time.time()
def log(*s):print(int(time.time()-st),*s,flush=True)
def call(cmd,cwd=None):
 return subprocess.check_output(list(map(str,cmd)),cwd=cwd,text=True)
def prep(lo,hi):
 work=W/f't{lo}_{hi}'
 if not (work/'done').exists():
  bank=json.load(gzip.open(HERE/'short-spectra-prices.json.gz'))['1275-1275']
  bank['nine']['planes']={k.replace('1275-1275',f'{lo}-{hi}'):v for k,v in bank['nine']['planes'].items()}
  work.mkdir(exist_ok=True)
  dirs=prepare(work,W/'avoid',lo,hi,bank)
  log("prepared",lo,hi)
  (work/'done').touch()
 os.chdir(W)
 return work
def supp():
 if not (W/'sm').exists():
  masks=support_bank(W/'supports')
  pickle.dump(masks,open(W/'sm','wb'))
 return pickle.load(open(W/'sm','rb'))
def prices(work,box,show=0):
 lo,hi,d,e,x,y=box
 def get(op,h):return call([W/'caps',op,h,*box,0],work/str(h))
 data={}
 for h in (0,1,2,5):
  for row in get('caps',h).splitlines():
   q,v=map(int,row.split());data[h,q]=Fraction(v,UNIT)
 def cap(h,q):return min(data[h,q],data[0,q-h])
 if show:log('caps',[(q,round(float(cap(5,q)),4)) for h,q in data if h==5 and q>20])
 by={}
 for row in get('caps-by-count',5).splitlines():
  q,v,c=map(int,row.split());by.setdefault(q,[]).append((v,Fraction(c,UNIT)))
 avg=conditional_outside_prices(lo,cap,by)
 pickle.dump((data,by),open(work/f"caps{d}_{e}_{x}_{y}","wb"))
 log('caps',tuple(round(float(i)*lo,4)for i in rooted_prices(cap,avg)),float(elementary(cap)),float(overlap_credit(cap)*3825),float(cap(5,47)*3825*Fraction(126,math.comb(51,4))))
 masks=supp()
 pr=different_prices(cap,W/'transfer',W/'supports',masks,expected_outside=avg)
 val=joint_cost(lo,hi,d,e,cap,pr,overlap_credit(cap),avg)
 v=elementary(cap)+val
 log('prices',list(map(lambda z:round(float(z),5),pr.values())),float(val),float(v))
 return v
def mass(work,box,g=1):
 log('mass',box,call([W/'mass','joint',9,*box,g],work/'9').strip())
if __name__=='__main__':
 lo,hi=map(int,sys.argv[1:3]);a=prep(lo,hi)
 d,e,x,y=map(int,sys.argv[3:])
 box=(lo,hi,d,e,x,y)
 for m in sorted({lo,hi,(lo+hi)//2}):
  H=114*m-22*1275
  for z in (0,1500):
   mass(a,[m,m,z,z,10*z+(H-9*z+1)//2,10*z+(H-9*z+1)//2])
 mass(a,box)
 prices(a,box,1)
