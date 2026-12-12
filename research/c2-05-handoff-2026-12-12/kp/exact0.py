import ast,json
line=open('mr').read().splitlines()[2].split('BAD ')[1]
f,w=ast.literal_eval(line.replace('] [[','], [['))
D=[]
for (e,val),weights in zip(f,w):
 t=''.join(str(i) for i in range(5) if e>>i&1)
 m={str(i):int(z) for i,z in weights};assert set(m)==set(t) and sum(m.values())==1
 D.append((int(val!=0),t,m))
print('; '.join(f"{s}/{t}:" +','.join(str(m[k]) for k in t) for s,t,m in D))
print('colors')
u=[]
for b in range(32):
 fit=[i+1 for i,(s,t,m) in enumerate(D) if all(b>>int(x)&1==s for x in t)]
 assert fit,(b,fit)
 u.append(fit[0])
print(u)
checks=[]
for i,(s,t,m) in enumerate(D):
 for j,(c,h,p) in enumerate(D):
  if s>c and len(set(t)&set(h))==1:
   k=next(iter(set(t)&set(h)));assert m[k]+p[k]<=0
   checks.append((i+1,j+1,k,m[k]+p[k]))
print('single',len(checks), 'max',max(z[-1] for z in checks))
json.dump(D,open('w5','w'))
