import datetime,json,subprocess,re
from inventory import query
from collections import Counter
d=json.load(open('inventory.json'))
prev=json.load(open('../recon-1446/inventory.json'))
nums=sorted(int(i) for i in prev.keys()-d.keys())
result={}
for k in range(0,len(nums),18):
 q=' '.join('i'+str(i)+':'+('pullRequest(number:'+str(i)+'){number title state closedAt mergedAt mergeCommit{oid} ' if 'headRefOid' in prev[str(i)] else 'issue(number:'+str(i)+'){number title state stateReason closedAt ')+'comments(last:1){nodes{body createdAt}}}' for i in nums[k:k+18])
 ans=query(q);result.update({str(v['number']):v for v in ans.values() if v})
 print(k,len(result),len(nums),flush=True)
 json.dump(result,open("closed.json","w"))
assert len(result)==len(nums)
print(Counter(v.get('stateReason',v['state']) for v in result.values()))
for i,s in result.items():
 if s.get("stateReason",s["state"]) in ('COMPLETED','MERGED'):continue
 m=' '.join(z['body'] for z in s['comments']['nodes'][-1:])
 print(i,s['title'][:54],re.sub(r'\s+',' ',m)[:82])
