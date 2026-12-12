import json, re, xml.etree.ElementTree as E
from pathlib import Path as P
d=P('wr_venues')
seen={}
for f in sorted(d.glob('ss*')):
 for e in json.load(open(f))['data']:
  v=e['citingPaper'];seen[v['title']]=v['abstract'] or ''
print('Semantic citations',len(seen))
for f in d.glob('dc*'):
 for rec in json.load(open(f))['data']:
  v=rec['attributes'];seen[v['titles'][0]['title']]=' '.join(t['description'] for t in v['descriptions'])
for e in E.parse(d/'ar').getroot().findall('{*}entry'):seen[e.find('{*}title').text]=e.find('{*}summary').text
with open('citation-abstracts','w') as a:
 for title,b in sorted(seen.items()):
  print(' '.join((title+' :: '+b).split()),file=a)
  if re.search(r'n/2|half (of )?(the )?order|representation.number|representability.number|representant|maximum multiplicity|number of copies|universal vertex|apex|letter.*occurs at most|each letter|bottlenecks and bounds',title+' '+b,re.I): print(' '.join(title.split()))
print('unique',len(seen))
