import json,pathlib, re
from urllib.request import urlopen
p=pathlib.Path('binsrc')
for k in range(2):
 id=json.loads((p/f'oa{k}').read_text())['id'].split('/')[-1]
 try:(p/id).write_bytes(urlopen('https://api.openalex.org/works?filter=cites:'+id+'&per_page=100&select=doi,title,abstract_inverted_index',timeout=20).read())
 except Exception as e:print(id,e)
for f in sorted(p.iterdir()):
 k=f.name
 if k[:2] in ['ss','he','da','va','pa'] or k.startswith('W'):
  try:a=json.loads(f.read_text())
  except:continue
  print(k, [entry.get('citingPaper',entry).get('title') or (entry.get('attributes',{}).get('titles',[{}])[0].get('title')) for entry in a.get('data',a.get('works',a.get('results',a.get('entries',[]))))][:24])
for k in ['omega','lee','../sailsrc/openai','../sailsrc/mathdisc','../sailsrc/wiki']:
 s=(p/k).read_text().lower()
 print(k,[(w,s.count(w)) for w in ('sidon sets for linear','weighted sidon','2307.06914','tidor','binomial equation')])
s=(p/'primary.html').read_text(); a=re.sub(r'\s+',' ',re.sub('<.*?>',' ',s));print('journal', [a[k.start()-110:k.end()+130] for k in re.finditer('binomial equation|Definition 3.4',a)][:5])
print('mth',[a['path'] for a in json.loads((p/'mth').read_text())['tree'] if 'Sidon' in a['path']])
