from new import *
import verify_hubs
from verify import table,upper,coefficients
from verify_distinct_sockets import make_tables
from verify_joint_socket_bands import six_tables
from functools import cache
from copy import deepcopy

def fitdir(lo,hi,dir=None,train=True):
 work=dir or W/f'fit-{lo}-{hi}'
 work=work.resolve();work.mkdir(exist_ok=True)
 if (work/"done").exists():return work
 dirs=make_tables(work,W/'avoid',lo,hi)
 six_tables(dirs,W/'avoid',lo,hi)
 old=json.load(gzip.open(HERE/'near-component-prices.json.gz'))['51']
 src=json.load(gzip.open(HERE/'short-spectra-prices.json.gz'))['1275-1275']['nine']['rule']
 proposals=[src]+[v["rules"] for j,v in enumerate(old)if j in (2,5) or v["lo"]<=(lo+hi)//2<=v["hi"]]
 outplane={}
 log('tables',lo,hi,len(proposals))
 for h,marks,name,dest in [(9,3,'long-bounds',9),(0,3,'reverse-bounds',9),(6,2,'p6-forward',6),(0,2,'p6-reverse',6)]:
  direction='forward' if h else 'reverse'
  os.chdir(dirs[h])
  table.cache_clear();upper.cache_clear()
  lines=[]
  for i,rule in enumerate(proposals):
   key=f'{name}-{i}'
   outplane[key]={}
   def callfit(mode):
    def fit(target,rows,closures,costs):
     prices=verify_hubs.fit_plane(target,rows,closures,costs)
     outplane[key][mode]=list(map(str,prices))
     return prices
    return fit
   dual={mode:callfit(mode)for mode in old[0]['dual']}
   values=coefficients(51,lo,hi,rule,dual,hub=direction,marks=marks)
   lines.append(" ".join(map(str,[lo,hi,*values]))+"\n")
  (dirs[dest]/(name+'.txt')).write_text(''.join(lines))
  log(name)
 with gzip.open(work/'planes.json.gz','wt')as f:json.dump(outplane,f)
 os.chdir(W);(work/'done').touch()
 return work
if __name__=='__main__':
 for s in sys.argv[1:]:
  lo,hi=map(int,s.split('-'))
  work=fitdir(lo,hi)
  for m in (lo,(lo+hi)//2,hi):
   x=limits(m,m,0,0)[0]
   box=(m,m,0,0,x,x)
   k=score(*box,work,save=1)
   p=call([W/'mass','joint',9,*box,1],work/'9').split()
   log('margin',box,round((int(p[0])-k)/UNIT,6))

