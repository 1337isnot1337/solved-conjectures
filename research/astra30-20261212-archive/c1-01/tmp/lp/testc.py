from scan_H import *
for v in [q for q in sample(220) if cond(*q[:3])]:
 l,m,f,a,c=v;pr=case(l,m,f,flags='xcDF')
 with redirect_stdout(StringIO()):res=run(pr)
 if not res.status:
  print('sample',np.round(v,5),flush=True)
  run(pr,detail=True)
  X=res.x; rec=pr[2]
  print('t',{t:round(sum(z for (i,to,*x),z in zip(rec,X) if to==t),5) for t in set(t0 for v0,t0,*_ in rec)},flush=True)
