import re,json,requests,concurrent.futures,pathlib,subprocess
from pathlib import Path
hits={}
for f in Path().glob("dc*"):
 try:r=json.loads(f.read_bytes())['data']
 except:continue
 for x in r:
  a=x['attributes'];s=a['titles'][0]['title']
  if ('pack' in s.lower() and re.search('permut|patterns?|Kammoun',s,re.I) or re.search("packing cutoff|packing equivalence|Blitvi|regular (permutation )?packing|prescribed (permutation )?packing",s,re.I)):
   hits[x['id']]=a
Path('related').write_text('\n'.join(str(k)+' '+v['titles'][0]['title'] for k,v in hits.items()))
Path('reldata').write_text(json.dumps(hits))
def zen(num):
 try:
  f=Path("z"+num)
  r=requests.get('https://zenodo.org/api/records/'+num,timeout=24)
  if r.ok:
   f.write_bytes(r.content)
   for i,j in enumerate(r.json()['files']):
    if j['key'].lower().endswith('.pdf'):
     g=requests.get(j['links']['self'],timeout=26);print(num,'pdf',g.status_code,len(g.content),flush=True);p=f.name+'-'+str(i);Path(p+'.pdf').write_bytes(g.content);subprocess.run(['pdftotext','-layout',p+'.pdf',p+'.txt'])
  else:print(num,r.status_code,flush=True)
 except Exception as e:print(num,str(e)[:84])
def aux(key):
 try:
  r=requests.get('https://api.semanticscholar.org/graph/v1/paper/arXiv:'+key+'/citations?fields=title,abstract&limit=300',timeout=24);print(key,r.status_code,len(r.content));Path('cite'+key).write_bytes(r.content)
 except:pass
with concurrent.futures.ThreadPoolExecutor(3) as ex:
 list(ex.map(zen,'24793270 24799303 24799315 24725546 24705994 24799353'.split()))
 list(ex.map(aux,['2610.29846','2611.12829','2611.06937']))
