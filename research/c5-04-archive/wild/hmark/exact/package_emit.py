from package_prep import *
from receipt import evaluate
import pairs

def receipt(model,den=10**14):
 z=model.z
 a=len(model.equal);b=a+len(model.upper)
 scale=lambda t: round(float(t)*den)
 doc={"scale":den,"eq":list(map(scale,z[:a])),"ge":[max(0,scale(u))for u in z[a:b]],"sq":[]}
 for name,sc,x in model.cones:
  n=len(sc);P=np.zeros((n,n))
  for i in range(n):
   for j in range(i+1):
    P[i,j]=P[j,i]=z[b+x]*sc[i]*sc[j]/(1 if i==j else sqrt(2)); x+=1
  d,U=np.linalg.eigh(P)
  Y=U.T*np.sqrt(np.maximum(d,0.))[:,None]
  doc["sq"].append([str(name),[list(map(scale,row))for row in Y if abs(row).max()>.49/den]])
 return doc
def save(model,path):
 doc=receipt(model)
 with open(path,'wb')as f:f.write(gzip.compress(json.dumps(doc,separators=(',',':')).encode(),mtime=0))
 return doc
def test(args):
 path=args[0];args=args[1:]
 md,status,z=run(args)
 if str(status.status) not in ('AlmostSolved','Solved'):return
 data=save(md,path)
 options=[*map(F,args[:2]),*map(int,args[4:8])]
 residual,c,r,fixed=evaluate(data,lower_bounds("../../exact/covers"))
 print('rational',float(residual),len(fixed),'time',process_time(),flush=True)
 num,groups=pairs.cycle_prices(fixed,39)
 for k,(value,tp)in sorted(groups.items()):print('price',k,tp,float(value))
 print('slopes',float(c),float(r+groups[True][0]-groups[False][0]),'time',process_time(),flush=True)
if __name__=='__main__':test(sys.argv[1:])

