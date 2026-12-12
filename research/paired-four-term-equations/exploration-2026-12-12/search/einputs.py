from pathlib import Path
import re,json,glob
p=Path('peven');pat=r'common(ness)?([ -]|$)|linear equations?|2410.13758|Ramsey multiplicity|Dong.*Mani|Costello|Elvin|36537\d'
seen=set()
for t in p.glob('dc[0-9]*'):
 for x in json.load(t.open())['data']:
  z=x['attributes'];title=z['titles'][0]['title']
  if re.search(pat,title,re.I)and z['doi'] not in seen:print(z['doi'],title[:120]);seen.add(z['doi'])
for t in p.glob('cross*'):
 for x in json.load(t.open())['message']['items']:
  title=' '.join(x.get('title',[]))
  if re.search(r'uncommon|commonness|monochromatic|additive energy',title,re.I)and x.get('DOI')not in seen: print(x.get('DOI'),title[:80]);seen.add(x.get('DOI'))
for t in p.glob('arx*'):
 print(t.name,re.findall(r'<title>(.*?)</title>',t.read_text())[:14])
for t in list(p.glob('pm*'))+list(p.glob('hx*')):
 a=json.load(t.open()); print(t.name,len(a.get('results',a.get('data',[]))))
