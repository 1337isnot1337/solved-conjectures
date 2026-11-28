import math, sys
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]
PR=primes_upto(5000)
path=sys.argv[1]
a={}
for line in open(path):
    line=line.strip()
    if not line or line.startswith('#'): continue
    i,v=line.split()[:2]; a[int(i)]=int(v)
print(" n   p_n   theta    ln a    delta  ln2/lnp  pi*ln2/theta  q(a-1,2)  q/ln(a)   (theta-pi ln2)")
for n in sorted(a):
    if n<5: continue
    ps=PR[:n]; P=math.prod(ps)
    v=a[n]; assert (v*(v+1))%P==0
    th=math.log(P); la=math.log(v)
    j=0
    while (v*(v+1))%PR[j]==0: j+=1
    q=PR[j]
    delta=1-la/th
    print(f"{n:2d} {ps[-1]:5d} {th:8.2f} {la:8.2f} {delta:7.4f} {math.log(2)/math.log(ps[-1]):7.4f} {n*math.log(2)/th:9.4f} {q:8d} {q/la:8.4f}  {th-n*math.log(2):8.2f}")
