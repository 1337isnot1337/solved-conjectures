from sttest import *
def ev(a,s,m=.527):
 for h in [.2,.22,.25,.3,.4,.5,.6,.7,.8,.9,1,1.1,1.2,1.3,1.4,1.5,2,3]:
  p=np.linspace(m,min(1.,min((1+h*i*(i-1)/2)/i for i in range(1,9))),301)
  if p[-1]<m-1e-6:continue
  d=ming(p,h)
  b=(a*p-s)/d
  S=3*p[-1]+(1+a)*p-d-a*h-2*(a+4)/7
  ix=S.argmax()
  print('h %.2f p %.2f-%.2f b %.2f %.2f p* %.3f b* %.2f max %.5f'%(h,p[0],p[-1],min(b),max(b),p[ix],b[ix],S[ix]))
if __name__=='__main__':ev(3,1);ev(4,1);ev(2,1)
