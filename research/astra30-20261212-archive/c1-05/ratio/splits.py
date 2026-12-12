exec(open("de5.py").read().split("for a in range")[0])
H=1-x-y
L=l/H[:,None]
def R(a,b,d,p):
 return su(a,b,d,p)/np.sqrt(L[a-1,b-1]*L[b-1,a-1])
def A(a,b,d):
 return (1-gain(a,b,d))/sqrt(H[a-1]*H[b-1])
def analyze():
 print('L',np.round(L,4))
 for a in range(1,6):
  for b in range(a,6):
   d=max(1,a+b-5)
   if a==b==d:continue
   p=np.array([.45,.5,.55,.585786,.75,.90,1])
   r=R(a,b,d,p)
   print(a,b,d,'R',np.round(r,4),'g',round(gain(a,b,d),4),'A',round(A(a,b,min(a,b)-(a==b)),4))
if __name__=='__main__':analyze()
