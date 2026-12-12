from pathlib import Path
import json,re
from bs4 import BeautifulSoup
def read(k):return Path(k).read_text()
def data(k):return json.loads(read(k))
r=re.compile(r'[\w ]{0,8}(?:schnirel|shnirel|essential.component|digit.{0,12}(?:power|exponen|change)|(?:power|multiplicat|expansion).{0,22}(?:digit|coprime)|3.smooth|erd.s.?(?:problem)?.{0,7}1146)',re.I)
for f in ('s2','s4'):
 citations=[d['citingPaper'] for d in data(f)['data']]
 print(f,len(citations),sum(bool(x.get('abstract')) for x in citations))
 for d in citations:
    title=d.get('title') or ''
    print(title[:105],(d.get('abstract') or '')[:100] if r.search(str(d.get('abstract'))) else '')
for k in ('ep','forum','disco','openai','epday','marshall','trure'):
 txt=BeautifulSoup(read(k),'html.parser').get_text(' ',strip=True) if k not in ['openai','marshall'] else read(k)
 m=[v.span() for v in r.finditer(txt)]
 print(k,len(m),[txt[max(0,a-55):a+105] for a,b in m[:3]])
 if k=='forum':print(txt[-1300:])
title=set()
for f in list(Path('.').glob('dc*'))+list(Path('.').glob('cross*')):
 d=data(f)
 if 'data' in d: records=[(i['attributes']['titles'][0]['title'],i['id']) for i in d['data']]
 else: records=[((i.get('title') or [''])[0],i.get('DOI')) for i in d['message']['items']]
 for t,h in records:
  if r.search(t) and t not in title:
   title.add(t)
   print(h,t[:119])
for f in list(Path('.').glob('hex*'))+list(Path('.').glob('pal*')):
 print(f, [t[:95] for t in re.findall(r'"title"\s*:\s*"([^"]*)"',read(f))][:8])
print('arxiv',[t.strip()[:98] for t in re.findall('<title>(.*?)</title>',read('arxiv'),re.S) if r.search(t)][:13])
