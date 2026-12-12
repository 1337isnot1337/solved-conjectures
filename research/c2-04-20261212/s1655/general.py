from five import *
P=list(I.combinations_with_replacement(range(9),2))
M=np.array([[p.count(i) for p in P] for i in range(9)],int)
R=[(k,a,b) for k,(i,j) in enumerate(P) for a in E[i] for b in E[j]]
D=np.array([[k==l for k,a,b in R] for l in range(len(P))],int)
S=np.array([[int(P[k][0]==i and a==u)+int(P[k][1]==i and b==u) for k,a,b in R] for i,(u,v) in enumerate(E)])
cuts=[{i} for i in H]+list(map(set,I.combinations(H,2)))
C=np.array([[int((a in c)!=(b in c)) for k,a,b in R] for c in cuts],int)
F=np.array([[int((a in c)!=(b in c)) for a,b in E] for c in cuts],int)
K=np.array([[0 if a==b else 1+int((a in c)==(b in c)) for _,a,b in R] for c in cuts[5:]])
G=np.array([[1+int((a in c)==(b in c)) for a,b in E] for c in cuts[5:]])
U=np.vstack([C,K]); V=np.vstack([F,G])
def check(d,prt=False):
 w=M@d
 r=linprog(np.r_[np.zeros(len(R)),1], A_ub=np.c_[U,-np.ones(len(U))],b_ub=V@w/2,A_eq=np.c_[np.vstack([D,S]),np.zeros(len(D)+len(S))],b_eq=np.r_[d,w/2],bounds=[(0,None)]*len(R)+[(None,None)],method='highs')
 if prt:print('gap',r.fun,'d',[(E[i],E[j],x) for (i,j),x in zip(P,d) if x>0])
 return r.fun
def randd(w):
 labels=np.random.permutation(np.repeat(range(9),w));d=np.zeros(len(P))
 for i,j in labels.reshape(-1,2):d[P.index(tuple(sorted((i,j))))]+=1
 return d
if __name__=='__main__':
 for w in ([4]*6+[2]*3,[3,3,2,3,3,2,0,2,2]):
  for j in range(180):
   d=randd(w)
   if check(d)>1e-5:check(d,True);break
  else:print('no violation',w)
