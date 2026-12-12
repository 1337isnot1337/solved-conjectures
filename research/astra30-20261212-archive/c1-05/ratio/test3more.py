exec(open("lt3.py").read().split("p=prog3(120)")[0])
for n in [6,8,10,12,18,24,32,50]:
 prog=prog3(n)
 best=-5
 for a in [1,2,4,6,8,14,20,40,100]:
  for r in [.5,.6,.67,.75,.8,1.]:
   v,M=test3(a,r,math.sqrt(2)-1,prog)
   if v>best: best=v;out=a,r,M
 print(n,best,out[0:2],np.round(out[2],4))
