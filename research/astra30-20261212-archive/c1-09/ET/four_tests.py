from four import *
w=orbits(4)
A,H=mat(w,4)
A=np.vstack([np.ones(len(w)),A]);rhs=np.eye(len(A))[0]
C=Counter()
def test(z):
 data=Counter()
 G=graph(4,z)
 for p in combinations(range(4),3):
  a,b,c=sorted(G[i][j] for i,j in combinations(p,2))
  if len({a,b,c})==3:
   data['rain']+=1
   if c<3:data['HHH']+=1
   elif b>=3:data['HLL']+=1
   else:data['HHL']+=1
  elif a==c:data['mono'+str(a>=3)]+=1
  elif c<3:data['HHer']+=1
  if a%3==c%3==b%3:data['mid']+=1
 data['proper4']=int(data['rain']==4)
 return data
for k in ['rain','HHH','HLL','HHL','monoFalse','monoTrue','HHer','mid','proper4']:
 c=np.array([test(z)[k]for z in w])/4
 print(k,*[sign*linprog(sign*c,A_eq=A,b_eq=rhs,options={'threads':1}).fun for sign in [1,-1]],flush=True)
