s=open('real.py').read().split('for sizes,costs in [')[0]
s=s.replace('  if r==1:', '  if tot==sizes[0]:')
s=s.replace('  if k!=len(A):raise ValueError()', '')
s=s.replace(' for i in V:at([e(i,j) for j in V if i!=j],2)','')
s=s[:s.index(' # 2-connected')] + '''
 for i in V:
  j=(i+1)%n
  if j in A:
   terms=[e(i,j)]
   for t in set(V)-A-{i}:
    a=var(('via',i,t))
    add([-a,z(i,t)])
    add([-a,e(j,t)])
    terms.append(a)
   add(terms)
''' + s[s.index(' it=0;'):]
s=s[:s.index('  bad=False')]+'  bad=False\n'+s[s.index('  mask='):]
s=s[:s.index('  W=ok[0]')] + '''
  for removed in A:
   t=walk(mask^1^(1<<removed),0)
   if t is not None:
    seq=(0,)+t
    add([(-z(i,j) if j not in A else c(i,j)[1]) for i,j in zip(seq,seq[1:]+seq[:1]) if (j not in A or i not in A)])
    bad=True
''' + s[s.index('  walk.cache_clear()'):]
exec(s)
for m in range(5,20,2):
 r=(m+1)//2
 cnt=[0]*3
 for p in choose(m,r):
  if any(i in p and (i+1)%m in p and (i+2)%m in p for i in p):continue
  marks=tuple((i-(min(set(range(m))-set(p))))%m for i in p)
  res=find((m,),(r,),8,marks); cnt[res]+=1
  if res==1:
   print(marks,flush=True)
   break
 print(m,cnt,flush=True)
