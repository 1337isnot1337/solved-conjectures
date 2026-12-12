import glob,json,re,xml.etree.ElementTree as ET,pathlib
def j(k):return json.load(open(k+'.raw'))
pat=re.compile('komornik|1103[.]4508|1109[.]1407|non[- ]?pisot|univers[a-z]+.{1,10}expansions?|pisot.{0,35}gaps|gaps.{0,35}pisot|1212[.]1349|10[.]4171/JEMS/587|pisot|salem.{1,10}number|spectra.{0,10}real|expansions?.{0,10}real|non[- ]?integer bas|[ββ]-expan|self[- ]similar.{0,20}coding|littlewood polynom|universal β',re.I)
dd={}
for i in range(9):
 m=j('dc'+str(i));print(i,m['meta'].get('total'));dd.update({r['id']:r['attributes'] for r in m['data']})
for d,r in dd.items():
 t=r['titles'][0]['title']
 if pat.search(t) and 'quantum' not in t.lower():print(d,t[:94])
print('arxiv titles')
for e in ET.parse('arxivexp.raw').iterfind('{*}entry'):
 t=' '.join(e.findtext('{*}title').split());a=e.findtext('{*}summary')
 if pat.search(t) and re.search('gaps|spectrum|spectra|non[- ]?pisot|expansion|convolution|self-similar|littlewood|polynomial',t+' '+a,re.I):print(e.findtext('{*}id').split('/')[-1],t[:115])
ss=json.load(open('ss.json'))
for f in glob.glob("ss*.raw"):
 for r in json.load(open(f)).get('data',[]):
  d=r['citingPaper'];ss[d['title']]=d
print(len(ss),'citing papers',sum(not r['abstract'] for r in ss.values()),'missing abstracts')
json.dump(ss,open('ss2.json','w'))
for i,(t,r) in enumerate(ss.items()):
 if i>=61: print(i,str(r['publicationDate'] or '-')[:4],t[:100])
with open('ab','w') as o:
 for i,(t,r) in enumerate(ss.items()):
  a=str(r['abstract'])
  print(i,t[:40],a if a!='None' else str(r['externalIds']),file=o)

