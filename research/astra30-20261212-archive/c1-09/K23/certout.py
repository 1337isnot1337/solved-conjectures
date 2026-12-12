import json,sys
from bridge import *
def serialize(Q,alpha,S,out):
 Q=integer(Q,S)
 a=np.rint(alpha*S*S).astype(np.int64)
 print('scale',S)
 N=summary(Q,a/(S*S))
 if N is None:return
 def key(t):return ''.join(map(str,t))
 def weights(t,u):return {key(k):int(a[i])for i,k in enumerate(t,u)if a[i]}
 doc={'balance':weights(gamma,0),'transfer':weights(maps,len(gamma)),'flags':{},'pairs':{}}
 for (name,h),_ in trip.items():doc['pairs'][name+str(h)]={'balance':[],'flags':{}}
 for i,(name,h,s,t,j,c) in enumerate(lab,len(gamma)+len(maps)):
  if a[i]:doc['pairs'][name+str(h)]['balance'].append([key(s),key(t),j,c,int(a[i])])
 for b,l,V in Q:
  G=V.astype(np.int64).tolist()
  if type(b)==str:doc['flags'][b]=G
  else:
   name,h,s=b
   doc['pairs'][name+str(h)]['flags'][key(s)]=G
 with open(out,'w')as f:
  f.write(json.dumps(doc,separators=(',',':')).replace('],[','],\n[').replace('},"','},\n"')+'\n')
 print('wrote',out,'threshold',N)
if __name__=='__main__':
 Q,a=pickle.load(open(sys.argv[1],'rb'));S=int(sys.argv[2])
 serialize(Q,a[:B.shape[1]],S,sys.argv[3])

