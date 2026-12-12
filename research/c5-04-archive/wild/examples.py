import re, pathlib,itertools as it
ij=list(it.combinations(range(16),2))
print('f2',*[i^j for i,j in ij])
print('cyclic',*[j if i==0 else 1+((i+j-2)*8)%15 for i,j in ij])
for fn in pathlib.Path('ext/cases/k15').glob('**/*.lean'):
 s=fn.read_text()
 if 'def pairs : List Pairing' not in s:continue
 l=re.findall(r'\((\d+), *(\d+)\)',s[s.index('def pairs : List Pairing'):])[:120]
 f={tuple(sorted((int(x),int(y)))):c//8+1 for c,(x,y) in enumerate(l)}
 if set(f)==set(ij):print(fn.stem,*[f[p]for p in ij])
