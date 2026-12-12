from palette import *
# polynomials for three-colour maximum-shore test in first 4 positions
def three(mm=.08):
 b=mm/2
 v=np.zeros(len(G))
 # a int_A (dB-dC)^2 summed over A
 v-=(Z(0)==Z(3))*E(0,1)*E(0,2)*(2*(Z(1)==Z(2))-1)
 # sum {a b (x−b0)+2(x−b0)^2}
 diff=Z(0)!=Z(1)
 same=((Z(0)==Z(2))&(Z(1)==Z(3)))
 v+=.5*diff*same*E(0,1) - (.5*b)*diff
 v+=E(0,1)*E(2,3)*same -2*b*E(0,1)+6*b*b
 # last term sum x_ij^2 = .5 * P(edge01,edge23,same)
 # multiply by any disjoint unlabelled coloured event
 return list(locally(2,[np.where(hcode(2)>=0,v,0)])) if False else [mat((Z(4)==Z(5)).astype(int)+E(4,5)*2,v=v,n=3)]
if __name__=='__main__':
 import sys
 a=three()[0]
 for fname in sys.argv[1:]:
  X=np.load(fname)
  print(fname,p@X,a@X,(a@X).sum(),flush=True)


def sharpen(mm=.08):
 b=mm/2
 f=(2*(Z(1)==Z(2))-1)*E(0,1)*E(0,2)
 V=lin(f)
 Q=lin(f*(2*(Z(3)==Z(4))-1)*E(0,3)*E(0,4))
 H=p/2-3*b
 J=.5*lin(E(0,1)*E(2,3)*(Z(0)==Z(2))*(Z(1)==Z(3))) -b*p+3*b*b
 out=[]
 for v in np.arange(0,1.01,0.1):
  l=v**3
  for z in np.arange(.20,.501,.02):
   t=z*(2/3)*(1+v+v*v)/(1+v)
   out.append((1+l)*H+2*(1-l)*J/t**2-1.5*V/z+.5*Q/z**3)
 return [sp.csr_matrix(np.vstack(out))]
