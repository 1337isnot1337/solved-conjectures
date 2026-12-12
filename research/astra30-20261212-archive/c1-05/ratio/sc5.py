src=open('strob.py').read()
src=src[:src.index('t=1/7')]+"""t=5/28;c0=.5858
L=[1,2,4,8,16];C=31
pairs=[];glist=[]
import math
X=[0.,1.,.60,.615,.84,1.]
for a in range(1,6):
 for b in range(a,6):
  for d in range(max(1,a+b-5),min(a,b)+1):
   if a==b==d:continue
   i=(1<<a)-1;j=(1<<d)-1+(((1<<(b-d))-1)<<a)
   pairs.append((i,j))
   den=math.comb(a,2)*math.comb(b,2)*(5-a)*(5-b)
   g=d*math.sqrt(X[a]*X[b]/(a*b))
   if den:g+=(math.comb(d,2)*(5-a-b+d)+d*(a-d)*(b-d))*math.sqrt((1-X[a])*(1-X[b])/den)
   glist.append(float(int(g*1e6))/1e6)
""" + src[src.index('def slopes'):]
src=src[:src.index("if __name__")].replace("-.527","-.65").replace('4*t','5*t').replace('(1,15)','(1,31)').replace('1.,4.,1.','1.,5.,1.').replace('-1.,-4.,-1.','-1.,-5.,-1.').replace("if mode=='one' and (f.i,f.j) not in [(1,31),(3,5),(7,11)]:continue","if mode=='one' and (f.i,f.j) not in [(1,31),(3,5),(7,11),(15,23)]:continue")
exec(src)
if __name__=='__main__':
 print(list(zip(pairs,glist)),flush=True)
 tr=Trial(slopes([0,.45,.68,.8,.9,.96,1]))
 for box in [(.5,10,4.5,5),(.5,1.2,4.5,5),(1.2,10,4.5,5),(1.4,10,4.5,5),(1.7,10,4.5,5),(1.,1.,4.5,5),(1.,1.,5.,5.),(1.2,1.2,4.5,5),(1.5,1.5,4.5,5),(2,2,4.5,5)]:
  print('box',box,tr.run(box,False),flush=True)
