import re,json,glob,html
for f in ['aix','pw']:
 try:
  t=open(f).read();print(html.unescape(re.sub(r'<[^>]*>',' ',re.sub(r'<(script|style).*?</\1>','',t,flags=re.S)))[:1570])
 except:pass
for f in glob.glob('datacite?')+['openalex','s2','crossref','hexagon2','palomar2']:
 try:
  meta=json.load(open(f));data=meta.get('data',meta.get('results',meta.get('message',{}).get('items',[])));print(f,len(data))
  for a in data:
   if isinstance(a,dict):
    title=str(a['attributes']['titles'][0]['title'] if 'attributes' in a else a.get('title',''))
    if re.search(r'ladder|m.bius|K_?\{?5.5|Green.{1,12}12\b|Cayley|abelian|^.*(proof of|solution to|disproof of|counterexample to|solving) (the )?Sidorenko',title,re.I) and (not f=='datacite5' or 'Sidorenko' in title): print(title[:150])
 except Exception as e: print(f,str(e)[:25])
