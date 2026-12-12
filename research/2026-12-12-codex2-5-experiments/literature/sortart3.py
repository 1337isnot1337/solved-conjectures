from pathlib import Path
import json,re,os,collections,html
p=Path(os.environ["WK"])/os.environ['OUT']
rx=re.compile(os.environ['DES'])
read=lambda f:re.sub(' +',' ',re.sub(r'<[^>]+>', '', html.unescape(str(f))).replace('\n',' ').replace('\t',' ')).strip()
titles=collections.defaultdict(list)
articles={}
for f in sorted(p.iterdir()):
 try:x=json.loads(f.read_text())
 except:continue
 raw=[]
 if re.match("dc[0-9]+",f.name):
  for o in x.get('data',[]):
   a=o['attributes']
   raw.append((a['titles'][0]['title'],a['doi'],read(' '.join(w.get("description")or"" for w in a.get('descriptions',[])))))
 elif f.name.startswith('ss'):
  for o in x.get('data',[]):
   a=o['citingPaper']
   raw.append((a['title'],str(a.get('externalIds')),read(a.get('abstract'))))
 elif f.name.startswith('cr') or f.name=='pc':
  for o in x.get('message',{}).get('items',[]):
   raw.append(((o.get('title') or [''])[0],o['DOI'],read(o.get('abstract'))))
 elif 'results' in x:
  for o in x['results']:
   if not isinstance(o,dict) or not o.get('title'): continue
   abstract=' '.join(t[1] for t in sorted([(j,z) for z,seq in (o.get('abstract_inverted_index')or{}).items() for j in seq]))
   raw.append((o['title'],o.get('doi'),abstract))
 if raw:
  for a,b,c in raw:
   k=read(a)
   titles[k].append(f.name)
   if len(c)>len(articles.get(k,('',''))[1]):articles[k]=b,c
for k,where in titles.items():
 if re.search(r'\b(?:ss|cite|dc)\d+',' '.join(where)) or rx.search(k):
  print(','.join(where),k[:150])
(p/"abstracts").write_text('\n\n'.join(('%s\t%s\t%s\n%s'%(' '.join(v),k,*articles.get(k,('','')))) for k,v in titles.items()))
print('Total unique',len(titles))
