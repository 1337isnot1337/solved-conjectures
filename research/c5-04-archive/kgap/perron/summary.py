import json,glob,re
from pathlib import Path
from xml.etree import ElementTree
p=re.compile('Perron|Pisot|Sidorov|Komornik|[Bb]eta.{0,2}expan|β.expansion|universal.{0,6}(cod|expan)|expansion.{0,8}(non.integer|conjug)|spectrum of a real number|upper gaps|finite orbits|dense orbit|[Bb]ernoulli convolution',re.I)
def read(f):return json.load(open(f))
dd={}
for f in glob.glob('d*.raw'):
 for r in read(f)['data']:dd[r['id']]=r['attributes']['titles'][0]['title']
print('DataCite',len(dd));print([(k,t[:86])for k,t in dd.items()if p.search(t)][:12])
for pat in ['h*','p*']:
 for f in sorted(glob.glob(pat+'.raw')):
  s=open(f).read()
  print(f,len(s),s[:57],len(p.findall(s)))
ab={}
for f in glob.glob('arx*.raw'):
 for r in ElementTree.parse(f).iterfind('{*}entry'):ab[r.findtext('{*}id').split('/')[-1]]=(r.findtext('{*}title'),r.findtext('{*}summary'))
for f in glob.glob("ss*.raw"):
 for r in read(f).get('data',[]):
  u=r.get('citingPaper')or {}
  ab[str((u.get("externalIds")or{}).get('ArXiv')or u.get('paperId'))[:14]]=(u.get('title')or'',u.get('abstract')or'')
print('papers',len(ab))
with open('relevant','w') as o:
 for k,(t,s) in ab.items():
  if p.search(t+' '+s):print(k,' '.join(t.split())[:115],file=o)
print('relevant',len(open('relevant').readlines()))
