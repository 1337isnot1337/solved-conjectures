from pathlib import Path
import json,re,html
p=Path("s176")
for f in ['gh0','gh1','gh2','gh3','gh4','gh5','wg0','wg1','wg2','wg3','wg4','wg5']:
 a=json.loads((p/f if (p/f).exists() else Path('p176',f)).read_text())if ((p/f).exists()or Path('p176',f).exists()) else None
 if a:print(f,a['total_count'],[(z.get('number'),(z.get('title')or z.get('full_name'))[:87])for z in a['items']][:12])
def clean(x):return re.sub(r'\s+',' ',html.unescape(re.sub('<[^>]+>',' ',x)))
pat='Erd[oő]s[. #/-]*(?:Problem ?)?[# /-]*176\\b|[Ww]aerden|proportional discrepancy|almost.monochrom|\\bA398541'
d={}
for f in sorted(p.glob('dc[0-9]*')):
 a=json.loads(f.read_text())
 for x in a['data']:
  t=x['attributes'];y=t['titles'][0]['title']
  if re.search(pat,y,re.I)and (t['created'][:4]>='2026' or re.search('discrep|almost.monochr',y,re.I)):d[x['id']]=(t['created'][:10],y[:155])
print('DataCite',len(d),sorted(d.items(),key=lambda x:x[1],reverse=True)[:25])
for f in ['pm5','hx5','wiki','openai','gcl','proofclaims','aixiv','forum138','teorth','disco','erdos','arxiv']:
 x=clean((p/f).read_text());print(f, [x[max(0,m.start()-42):m.end()+65]for m in re.finditer(pat,x,re.I)][:4])
print('arxiv', [clean(t) for t in re.findall(r'<title>(.*?)</title>',(p/'arxiv').read_text(),re.S) if re.search(pat,t,re.I)])
print('crossref',[(x.get('title')or[''])[0][:75]for x in json.load(open(p/'cross'))['message']['items']][:15])
print('rohan',[(x['sha'][:9],x['commit']['message'][:55])for x in json.load(open(p/'rohan'))[:4]])
for name in ['omega','lee']:
 f=p/name
 if f.exists():
  b=json.load(open(f));print(name,[x['path'] for x in b['tree'] if re.search(pat,x['path'],re.I)][:12],b['truncated']) if 'tree'in b else print(name,'releases',len(b))
