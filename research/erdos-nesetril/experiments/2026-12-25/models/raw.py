import re,itertools,collections
def readfile():
 it=iter(open("st931"))
 for line in it:
  if not line.startswith('Witness'):continue
  a=[int(x,16) for x in next(it).split()]
  red={(int(i),int(j)):int(l) for i,j,l in re.findall(r'\((\d+),(\d+),(\d+)\)',line)}
  d=collections.Counter(itertools.chain.from_iterable(red))
  yield float(line.split()[2]),a,red,d
if __name__=='__main__':
 classes={}
 for w,a,red,d in readfile():
  typ=tuple(sorted((sorted([d[i],d[j]]) for i,j in red)))
  k=(len(red),tuple(sorted([i for i in d.values() if i>=3])),sum(1 for u,v in typ if u==5),sum(u>=4 for u,v in typ))
  classes[k]=max(w,classes.get(k,0))
 for k,w in sorted(classes.items(),key=lambda t:-t[1]):print(w,*k)
