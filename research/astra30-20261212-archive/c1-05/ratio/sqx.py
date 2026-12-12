from sqrob import *
std=np.eye(8)
P=std[4:]
H=-std[:4]
M=np.array([sum((P[k] for k,e in enumerate(B) if i in e),-H[i]) for i in S])
sorts=[(M[1]-M[0],0),(M[3]-M[2],0),(M[2]-M[0],0)]
summary=[('a',M[0]),('b',M[2]),('s',M[0]+M[2]),('x',M[0]-M[1]),('y',M[2]-M[3]),('d',M[0]-M[2]),('e',H[0]),('f',H[2]),('q',sum(P)),('r',P[0]),('t',P[3])]
def boundsA(f,cuts):
 if not hasattr(f,'mv'):f.mv=f.h.getNumRow()
 if f.h.getNumRow()>f.mv:f.h.deleteRows(f.h.getNumRow()-f.mv,np.arange(f.mv,f.h.getNumRow()))
 for a,b in cuts:
  f.h.addRow(-hp.kHighsInf,b,len(a),np.arange(len(a)),a)
class Test(STrial):
 def __init__(self):
  super().__init__(slopes([0,.4,.55,.7,.8,.89,.95,.98,1.]))
  for i,j in B:self.fam.append(Sq(T,None,(i,j),None))
  self.box=[10.,0.]*4+[-.527,1.]*4
 def go(self,cuts,init=np.array([.04,.04,.04,.04,.84]),v=False):
  for f in self.fam:boundsA(f,cuts+sorts)
  yes,w,it,use=self.run(self.box,v,init)
  print('res',yes,w.round(5),it,flush=True)
  for z,x in use:
   y=np.array(z[4]);print(' ',round(x,2),z[2][:3],np.round(M@y,3),np.round(y,3),flush=True)
  return yes,w,it,use
if __name__=='__main__':
 s=Test()
 for z in [2.,1.14,1.,.96,.9]:
  print('maxsum',z,flush=True);s.go([(M[0]+M[2],z)])
 for z in [1.,1.15,1.3,1.4]:
  print('minsum',z,flush=True);s.go([(-M[0]-M[2],-z)])
