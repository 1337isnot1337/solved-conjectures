import struct,itertools,collections,json
def b(a,b): return b*(b-1)//2+a if a<b else a*(a-1)//2+b
V=range(5)
C=range(6)
A=[(tuple(b(p[i],p[j])for j in V for i in range(j)),q+tuple(t+3 for t in q)) for p in itertools.permutations(V)for q in itertools.permutations(range(3))]
W=struct.unpack('<6222q',open('rich.npy','rb').read()[128:])
Z=open('O5.dat','rb').read()
F={}
for i,x in enumerate(W):
 if x==0:continue
 z=Z[10*i:10*i+10]
 for e,a in A:F[bytes(a[z[j]]for j in e)]=i
for k,G in json.load(open('samples18.json')).items():
 T=collections.Counter(F.get(bytes(G[u[i]][u[j]] for j in V for i in range(j)),None)for u in itertools.combinations_with_replacement(range(len(G)),5))
 print(k,len(T),T[None], 'of',sum(T.values()))
