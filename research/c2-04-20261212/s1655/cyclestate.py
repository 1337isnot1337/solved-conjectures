from five import *
def ent(cycle):
 for x in I.product(range(2),repeat=len(cycle)):
  yield tuple(tuple(sorted((E[cycle[j-1]][1-x[j-1]], E[i][x[j]]))) for j,i in enumerate(cycle))
def vw(cycles):
 return np.array([np.bincount(c,minlength=len(E)) for c in cycles]).T
def testdual(costs,cycles,w,prt=True):
 # costs 5x5 matrix
 score=np.array([min(sum(costs[a,b] for a,b in demand) for demand in ent(c)) for c in cycles])
 z=linprog(-score,A_eq=vw(cycles),b_eq=w)
 val=-z.fun-sum(x*costs[a,b] for x,(a,b) in zip(w,E))
 if prt: print('gap',round(val,4),'; cycles',[(c,round(x,4)) for c,x in zip(cycles,z.x) if x>1e-6],'prices',-z.eqlin.marginals)
 return val
def dist(lens):
 d=np.full((5,5),9999.);np.fill_diagonal(d,0)
 for (a,b),l in zip(E,lens): d[a,b]=d[b,a]=l
 for k in H:d=np.minimum(d,d[:,k,None]+d[None,k,:])
 return d
cyc=list(I.combinations_with_replacement(range(9),2))+list(I.combinations_with_replacement(range(9),3))
if __name__=='__main__':
 for w in ([4]*6+[2]*3,[3,3,2,3,3,2,0,2,2],[4]*6+[0,0,0]):
  for lens in ([2,2,1,1,1,2,2,3,3],[1,1,0,0,0,1,0,1,1],[3,3,2,2,2,3,3,3,3],[3,3,1,1,1,3,2,3,3]):
   testdual(dist(lens),cyc,w)
