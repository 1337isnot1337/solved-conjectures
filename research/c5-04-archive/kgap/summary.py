import re,sys,glob,json,pathlib,collections
def j(k):return json.load(open(k+'.raw'))
pat=re.compile('komornik|1103[.]4508|1109[.]1407|non[- ]?pisot|univers[a-z]+.{1,10}expansions?|pisot.{0,35}gaps|gaps.{0,35}pisot|1212[.]1349|10[.]4171/JEMS/587|pisot|salem.{1,10}number|spectra.{0,10}real|expansions?.{0,10}real',re.I)
for i in range(9):
 m=j('tree'+str(i));print(i,m.get('truncated'),[r['path'] for r in m['tree']if pat.search(r['path'])][:16])
for s in 'hex1 pal1'.split():
 m=j(s);print(s,[r.get('title') for r in m.get('works',m.get('entries'))][:35])
dd={}
for i in range(8):
 m=j('d'+str(i));print(i,m['meta'].get('total'));dd.update({r['id']:r['attributes'] for r in m['data']})
for d,r in dd.items():
 t=r['titles'][0]['title']
 if pat.search(t) or 'expansion' in t.lower():print(d,t[:100])
for m in 'cr akj'.split():
 for r in j(m)['message']['items']:
  t=r.get('title',[''])[0]
  if pat.search(t) and ('pisot' not in t.lower() or 'expans' in t.lower() or 'spectrum' in t.lower() or 'komornik' in t.lower()):print(r['DOI'],t[:85])
ss={}
for f in glob.glob("ss*.raw"):
 for r in json.load(open(f)).get('data',[]):
  d=r['citingPaper'];ss[d['title']]=d
print(len(ss),'citing papers',sum(not r['abstract'] for r in ss.values()),'missing abstracts')
json.dump(ss,open('ss.json','w'))
for i,(t,r) in enumerate(ss.items()):
 print(i,str(r['publicationDate'] or '-')[:4],t[:100])

