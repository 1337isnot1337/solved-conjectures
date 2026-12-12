import json,re,glob
from pathlib import Path
D={}
def enter(key,t,v):
 if not t:return
 n=re.sub('[^a-z0-9]','',t.lower());N=D.get(n,(set(),'', '')); a,b,c=N[0]|{key},t or N[1],max([v or '',N[2]],key=len)
 D[n]=a,b,c
for k in glob.glob('ss?'):
 for f in json.load(open(k))['data']:
  d=f['citingPaper'];enter(k,d.get('title'),d.get('abstract'))
for k in glob.glob('DataCite?'):
 for d in json.load(open(k))['data']:
  a=d['attributes'];enter(k,a['titles'][0]['title'],' '.join(x.get('description','') for x in a.get('descriptions',[]) if x))
for d in json.load(open('mix'))['message']['items']:
 enter('mix',(d.get('title') or [''])[0],d.get('abstract'))
p=re.compile(r'representation (?:number|of graphs)|\bupper bound\b|\bconjecture\b|\bextremal\b|\buniformly\b|multipl[i]cit|\bn/2\b|\bn/4\b',re.I)
q=re.compile(r'word.{0,2}represent|[Ss]emi.?transitiv|crown graph|representation number',re.I)
relevant=[]
with open('all','w') as out:
 for i,(a,b,c) in enumerate(D.values()):
  print(i,','.join(a),b,c.replace('\n',' '),file=out)
  if p.search(b+' '+c) and q.search(b+' '+c):
   relevant.append((i,b[:105]))
print('distinct',len(D),'ss',sum(any(k.startswith('ss') for k in a) for a,b,c in D.values()),'with abstracts',sum(bool(c) for a,b,c in D.values()),'relevant',len(relevant))
for z in relevant: print(*z)
for k in ['wiki','openai','aix','index']+glob.glob('pal?')+glob.glob('hex?'):
 a=Path(k).read_text();x=q.findall(a);print(k,len(x),x[:4]) if x else None
