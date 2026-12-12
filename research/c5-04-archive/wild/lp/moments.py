import math
def moments(m,b):
 c=math.comb
 p2={3:5940};p1={3:11880,4:220*3*36}
 pB={8+j:462*c(6,k)**2/(2 if k==3 else 1)*(k*(k-1)+(6-k)*(5-k)) for j,k in enumerate((1,2,3))}
 return [(p1,3*m-9*m*m/12),(p2,3*m-9*m*m/66),(pB,30*b-(30*b)**2/66),({6:220*84},0),({34:220*42},0),({10:462*200},0)]
def impose(ie,m,b,V):
 momentsV=moments(m,b)
 for k,v in enumerate(V):
  if v is None:continue
  p,c=momentsV[k];s=-1 if k==3 else 1
  if k==2:v*=66
  if k in (3,4):v*=b
  ie.append(({i:s*d for i,d in p.items()},s*(v-c)))
def readmom(x):
 m=round(x[1]*220);b=round(x[2]*462)
 mo=[sum(x[i]*w for i,w in p.items())+v for p,v in moments(m,b)]
 return [round(float(z),4)for z in (mo[0],mo[1],mo[2]/66,mo[3]/b,mo[4]/b,mo[5])]
