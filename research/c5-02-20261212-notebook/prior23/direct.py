import collections,itertools,json,math,hashlib,pickle
from fractions import Fraction
from pathlib import Path
class Integers(pickle.Unpickler):
    def find_class(self,mod,name):
        raise ValueError('Only plain data allowed')
raw=Path('numeric/u8_decomp_all.pkl')
assert hashlib.sha256(raw.read_bytes()).hexdigest()=='4e6ed6b1a07db2c9f1b540e20d953b2afc3f979847de967d613962090fd757a6'
with raw.open('rb') as f: data=Integers(f).load()
z=json.load(open('cert.json'))
i=1722
d=z['descriptors'][i]
assert d['kind']=='horn' and d['root']==1 and z['descriptor_numerators'][i]>0
R=d['root']; cycle=list(map(tuple,d['cycle']))
print('row',i,d,z['descriptor_numerators'][i])
def alt(a,b):
    a,b=tuple(a),tuple(b)
    if a not in cycle or b not in cycle:return 0
    return 1-4*((cycle.index(b)-cycle.index(a))%5==1)
def degreekey(pairs):
    # Among the 9 partners of each vertex, k are adjacent. Its profile
    # has size k-1 with such partners, and k otherwise.
    freq=collections.Counter(len(x) for _,x,_ in pairs)
    out=[]
    for n in range(11):
        v=[n]
        for j in range(9):
            c,r=divmod(freq[j]-(9-j)*v[-1],j+1)
            if r or c<0:break
            v.append(c)
        if len(v)==10 and sum(v)==10:out.append(tuple(v))
    assert len(out)==1,(out,freq)
    return out[0]
g=collections.defaultdict(list)
for j,pairs in enumerate(data['decomp']):
    assert len(pairs)==90
    g[degreekey(pairs)].append(j)
m=collections.Counter();first={}
for a in range(11):
 for b in range(11-a):
    h=10-a-b
    sig=[0]*10
    if a*b:
        sig[a]+=b;sig[b]+=a;sig[0]=h
    else:sig[0]=10
    j,=g[tuple(sig)]
    m[j]+=math.comb(10,a)*math.comb(10-a,b)*3**(a+b)*2**h
    first.setdefault(j,(a,b,h))
print('support',len(m))
assert sum(m.values())==8**10
total=0
for j,v in sorted(m.items()):
    pair=[(tuple(x),tuple(y))for r,x,y in data['decomp'][j] if r==R]
    val=sum(alt(x,y)for x,y in pair)
    if val or pair:print(j,first[j],v,val,collections.Counter(pair))
    total+=v*val
print(total,Fraction(total,90*8**10))
assert Fraction(total,90*8**10)==Fraction(-63,1048576)

