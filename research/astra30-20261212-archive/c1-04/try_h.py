s=open('real.py').read().split('for sizes,costs in [')[0]
s=s.replace('  if r==1:', '  if r==1 or tot==sizes[0]:')
s=s.replace('  if k!=len(A):raise ValueError()', '')
s=s.replace(' for i in V:at([e(i,j) for j in V if i!=j],2)','')
s=s[:s.index(' # 2-connected')] + s[s.index(' it=0;'):]
s=s[:s.index('  bad=False')]+'  bad=False\n'+s[s.index('  mask='):]
s=s.replace('  if process_time()>start+limit:return 2','  if process_time()>start+limit:return 2')
exec(s)
for t in [(3,1),(4,1),(5,2)]:
 for m in range(5,14,2):
  r=(m+1)//2;g,h=t
  if r*g+h*m>m*g:continue
  import itertools
  cnt=[0]*3
  for p,f in itertools.product(choose(m,r),choose(g,h)):
   if any(i in p and (i+1)%m in p and (i+2)%m in p for i in p):continue
   marks=p+tuple(i+m for i in f)
   res=find((m,g),(r,h),2,marks); cnt[res]+=1
   if res==1:
    print(marks,flush=True)
    break
  print(m,g,cnt,flush=True)
