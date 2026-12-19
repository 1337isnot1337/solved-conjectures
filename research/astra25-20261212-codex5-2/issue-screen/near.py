import json,os,sys,re,grab
from pathlib import Path
d=Path(__file__).parent
ids=sorted(set([int(l.split()[0]) for l in open(d/'scope')]+[796,56,334,1471,736,73,1894,195,1873,1636,1666,1500,1764,1509,1373,1379,1351,1907,1895,1871,1101,997,1232,45,1911,1336,1865,1383,1767,1387,1452,1422,1533,1700,913,1470,69,820,320,1345,1124,1149,1148]))
s={}
for i in range(0,len(ids),25):
 q=' '.join('i%d:issue(number:%s){number state stateReason title comments(last:2){nodes{body url}}}'%(n,n) for n in ids[i:i+25])
 s.update(grab.query(q));(d/'near.json').write_text(json.dumps(s))
with open(d/'unresolved','w') as f:
 for z in filter(None,s.values()):
  if z['state']!='OPEN':continue
  a=(z['comments']['nodes']or[{'body':''}])[-1]['body']
  body=re.sub(r'\s+',' ',re.sub(r'\]\(https?.*?\)',']',a))
  print(z['number'],z['title'][:28],body[:96],body[-94:],file=f)
print(len(s),len((d/'unresolved').read_text().splitlines()))
grab.prstate()
