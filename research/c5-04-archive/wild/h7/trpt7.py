import ast,pathlib,sys
p=pathlib.Path
pr=ast.literal_eval(p('prcs.dat').read_text())
if p('prcs2.dat').exists():
 for m,g in ast.literal_eval(p('prcs2.dat').read_text()).items():pr[m].update(g)
ub={int(i):int(v)for i,v in [l.split()for l in p('upper.log').read_text().splitlines()[1:]]}
sh={int(i):(int(v),int(x),int(k))for i,v,x,k in [l.split()for l in p('tight.log').read_text().splitlines()]}
ks=list(map(int,sys.argv[1:])) or list(pr[222])
margin={m:(a-ub[m]-min(pr[m][z]for z in ks), m, x)for m,(a,x,k)in sh.items()}
print('rows',len(sh),sum(k for a,x,k in sh.values()),'min',min(margin.values()),'neg',sum(t[0]<=0 for t in margin.values()))
print('worst',sorted(margin.values())[:4])
for z in ks:
 b=[m for m,(a,x,k)in sh.items() if a-ub[m]-pr[m][z]>0]
 if not b:print(z,'none');continue
 print(z,min(b),max(b),len(b))
for i in range(660,220,-40):
 l=[v for m,v in margin.items() if i-39<=m<=i]
 if l:print(i,min(l))

