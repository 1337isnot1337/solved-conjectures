import re, json,glob,html
r=re.compile(r'(?:1192\b|square.mean|mean.square|additive bas[ie]|additive representations?|[Aa] just basis|representations? function|[Rr]uzsa number|power of two thin)',re.I)
m={}
for f in glob.glob('dc*')+glob.glob('ex[0-9]*'):
 try:d=json.load(open(f))
 except: continue
 for a in d['data']:
  at=a['attributes'];title=at['titles'][0]['title']
  if r.search(title) and ('1192' not in title or re.search('basis|erd[oő]s|representation',title,re.I)):m[title]=(a['id'],at['created'])
for t,(u,c) in m.items():
 if c[:4]>='2025':print(c[:10],u,t[:110])
seen=set()
for f in glob.glob('hex*')+glob.glob('pal*')+['s2ref']:
 d=json.load(open(f));d=d.get('entries',d.get('works',d.get('data',[])))
 for a in d:
  z=a.get('citingPaper',a);t=str(z.get('title') or '')[:170];b=str(z.get('abstract') or '')
  if t not in seen and r.search(t+' '+b):
   seen.add(t);print(f,t[:100],(z.get('identifier') or ''),b[:98] if f!='s2ref' else '')
for f in ['statement','forum','proofs','ad','epi','gcl','cio','wilder']:
 s=open(f).read();s=html.unescape(re.sub('<[^>]*>',' ',re.sub(r'<(script|style).*?</\1>',' ',s,flags=re.DOTALL)))
 s=' '.join(s.split());open(f+'.txt','w').write(s)
 print(f,' '.join(i.group() for i in re.finditer(r'.{0,50}(?:pilatte|solved|niu|\bopen\b|pending|weak quadratic|disproof|proof claims|log log).{0,90}',s,re.I))[:380])
