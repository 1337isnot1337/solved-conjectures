exec(open('poly.py').read().split('for F,n in')[0])
for n,F in [(7,G),(7,G[1:]),(7,M),(5,[7,11,19,29,30])]:
 print(n,len(F),[info([u&~(1<<i) for u in F],n) for i in range(n)])
