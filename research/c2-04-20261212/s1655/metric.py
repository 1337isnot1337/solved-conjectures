from general import *
def balanced(d,U=U,V=V,prt=True):
 w=M@d
 # For each support-pair, split 1/2 direct vs swapped
 def q1(i,j):return R.index((k,E[P[k][0]][i],E[P[k][1]][j]))
 X=[];Y=[]
 for k in range(len(P)):
  X.append(U[:,q1(0,0)]+U[:,q1(1,1)])
  Y.append(U[:,q1(0,1)]+U[:,q1(1,0)])
 X,Y=np.array(X).T,np.array(Y).T
 r=linprog(np.r_[np.zeros(len(P)),1],A_ub=np.c_[X-Y,-np.ones(len(U))],b_ub=V@w-Y@d,bounds=[(0,m) for m in d]+[(None,None)],method='highs')
 if prt and r.fun>0.00001: print('fail',r.fun,[(E[i],E[j],x) for (i,j),x in zip(P,d) if x>0],flush=True)
 return r.fun
if __name__=='__main__':
 for w in ([4]*6+[2]*3,[3,3,2,3,3,2,0,2,2],[4]*6+[0,0,0]):
  for j in range(450):
   d=randd(w)
   if balanced(d)>1e-5:break
  else:print('no violation',w)
