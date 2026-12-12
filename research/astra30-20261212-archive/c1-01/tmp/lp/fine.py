from redpr import *
def glitch(h,eps):
 return sorted(set(round(x,13) for x in list(grid(h))+[-1+eps,-eps,eps,1-eps,1+eps,h-eps,h/3+eps,h/3-eps]))
if __name__=='__main__':
 for eps in [.05,.005,.0001,.00001]:
  for al,t in [(.3,T),(.3,.9*T),(1/3,.9*T)]:
   prob=setup(glitch(H,eps),T=t,alpha=al,strong=True)
   print(eps,al,t,flush=True);X=primal(prob,False);print(0 if X is None else 1,flush=True)
