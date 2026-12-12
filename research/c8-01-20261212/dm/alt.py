from cost import *
def alt(v,p):
 alpha=exp(1j*pi*p/2)
 a=v*alpha
 s=(1+abs(a*a-1))**0.5
 z=(a+1)**2
 zz=(a-1)**2
 c=a*a+1
 # adding z=1 to [z-,z+] with slit to 0
 t=(v+sqrt(v*v-4/alpha**2))/2
 if abs(t)<1:t=v-t
 xi=(2+t+1/t)/(2+v+1/v)
 H1=H(xi)
 H3=H(.5-1/(4*a))
 allowance=(s+1)**2/(1+v)**2-1
 return (H1-1)/allowance, (H3-1)/allowance,(H1*H3-1)/allowance
if __name__=='__main__':
 for v in [1,1.1,1.5,1.9,2,2.1,2.25,2.5,3,4,6,10,20,50,100]:
  print(v,*[' '.join(str(round(t,3)) for t in alt(v,j)) for j in [.01,.25,.5,.75,1]])
