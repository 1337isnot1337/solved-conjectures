from functools import cache
graph=[[] for _ in range(8)]
for p in '03 04 34 05 15 25 35 45 06 36 56 17 27 47 57 67'.split():
 u,v=map(int,p)
 graph[u].append(v);graph[v].append(u)
lists=['02','03','012','01','03','0123','03','012']
for extra in ['','4']:
 @cache
 def result(hist):
  return not hist.count('_') or bool(outcome(hist))
 def outcome(hist):
  a=bool(hist.count('_')%2)
  plays={}
  for i,l in enumerate(lists):
   if hist[i]!='_':continue
   plays[i]=set(l+extra)-{hist[v] for v in graph[i]}
   if not plays[i]:return False
  if a:
   return [str(i)+c for i in plays for c in sorted(plays[i]) if result(hist[:i]+c+hist[i+1:])]
  return all(result(hist[:i]+c+hist[i+1:]) for i in plays for c in plays[i])
 print(extra or 'old',result('_'*8),outcome('_'*7+'0'),result.cache_info())
