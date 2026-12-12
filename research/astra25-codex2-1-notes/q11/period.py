def run(K,r,limit=40000):
 mask=(1<<(r+1))-1; W=2*K+3
 hist=[];past=[0]*(K+1);seen={};marks=[[]for _ in range(K+1)];trace=[]
 for i in range(1,limit+1):
  if len(hist)==W:
   retire=hist.pop(0)
   for k in range(K+1):past[k]|=retire[k][-1]
  if i>max(W,r,1):
   st=tuple(past)+tuple(hist)
   if st in seen:
    return i,seen[st],marks,trace
   seen[st]=i
  row=[]
  for k0 in range(K+1):
   k=min(i,k0)
   if k<k0:row.append(row[k]);continue
   ban=past[k]|(2 if i==1 else 4)|(1<<i if i<=r else 0)
   for d in range(1,len(hist)+1,2):
    old=hist[-d][k];ban|=old[min(d//2,len(old)-1)]
   arr=[]
   for a in range(k+2):
    blocked=ban
    for d in range(2,len(hist)+1,2):
     old=hist[-d][k];blocked|=old[min(a+d//2,len(old)-1)]
    for t in range(k):blocked|=row[t][min(a,t+1)]
    b=(~blocked)&(blocked+1)&mask
    ban|=b
    arr.append(b)
   row.append(tuple(arr))
  hist.append(tuple(row))
  for k in range(K+1):
   t=row[k][-1]
   if t:marks[k].append((i,t.bit_length()-1))
  if len(trace)<100:trace.append(row)
 return limit,0,marks,trace
if __name__=='__main__':
 for k in range(25):
  z,s,m,t=run(k,2*k+2,5000)
  print(k,z,s,'period',z-s,'last',m[-1][-1:]or None,flush=True)
  if not s:break
