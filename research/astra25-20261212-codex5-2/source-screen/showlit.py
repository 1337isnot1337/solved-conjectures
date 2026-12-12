import json,sys,pathlib as P,re
out=P.Path(sys.argv[1]);seen=set()
for f in sorted(out.iterdir()):
 try:x=json.load(open(f))
 except:continue
 if f.name=='sources.json':continue
 if not isinstance(x,dict):print(f.name,len(x));continue
 if 'items'in x:
  print(f.name,x['total_count'],[str(v.get('number',''))+v.get('title',v.get('full_name',''))[:50] for v in x['items']][:15]);continue
 data=x.get('results',x.get('data',x.get('works',[])));print(f.name,len(data),list(x)[:4])
 if isinstance(data,dict):data=data.get('items',[])
 for v in data:
  if type(v)!=dict:continue
  v=v.get('citingPaper',v.get('attributes',v))
  title=v.get('title',v.get('titles',[{'title':''}])[0]['title']).strip()
  if not title or title in seen:continue
  seen.add(title)
  abst=v.get('abstract') or ''
  if v.get('abstract_inverted_index'):
   abst=' '.join(w for i,w in sorted((i,w) for w,l in v['abstract_inverted_index'].items() for i in l))
  info=' '+(' '.join(abst.split())[:240] if abst else '')
  if not f.name.startswith('oa') or re.search('Steiner|[Rr]amsey|[Ll]inear triple|[Ss]ail',title):print(' ',title[:150],info if re.search('cit|ss',f.name) else '')
