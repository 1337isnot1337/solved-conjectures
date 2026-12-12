from pathlib import Path
from html import unescape
import json,re
p=Path('podd')
pat=r'costello.{0,15}elvin|[Mm]onochrom.{0,50}(solution|equation)|2103.03350|2410.13758|[Uu]ncommon.{0,35}(linear|equation)|arithmetic ramsey multiplicity|commonness|common linear equation|ramsey multiplicity of linear|minimum proportion|uncommon over'
for f in list(p.glob('ss?'))+list(p.glob('oa?cited')):
 a=json.loads(f.read_text());ct=[x['citingPaper'] for x in a.get('data',[])]+a.get('results',[]);print(f,len(ct))
 for y in ct:
  print(y.get('year') or y.get('publication_year'),y.get('externalIds',{}).get('ArXiv'),(y.get('title') or y.get('display_name'))[:100])
  typ=y.get('abstract') or ' '.join(y.get('abstract_inverted_index') or {})
  if re.search(pat,typ+' '+y.get('title',''),re.I):print('>>',typ[:510])
d={}
for f in sorted(p.glob('dc[0-9]*')):
 for x in json.loads(f.read_text())['data']:
  t=x['attributes'];y=t['titles'][0]['title']
  if re.search(pat,y,re.I) or ('limit' in y.lower() and re.search(pat,str(t.get('descriptions','')),re.I)):d[x['id']]=(t['created'][:10],y[:132])
for k,t in sorted(d.items(),key=lambda x:x[1],reverse=True):print(k,*t)
for f in list(p.glob('hx[0-9]*'))+list(p.glob('pm[0-9]*')):
 z=json.load(open(f));b=z.get('entries',z.get('works',[]));print(f.name,len(b),[((a.get('title','')or a.get('abstract',''))[:110]) for a in b if re.search(pat,str(a),re.I)][:5])
d={}
for f in p.glob('cross?'):
 for x in json.loads(f.read_text())['message']['items']:
  t=(x.get('title')or [''])[0]
  if re.search(pat,t,re.I):d[t]=x.get('DOI')
for f in p.glob('arx?'):
 for t in re.findall('<title>(.*?)</title>',f.read_text(),re.S):
  if re.search(pat,t,re.I):d[re.sub(r'\s+',' ',unescape(t))]='arxiv'
for t,k in d.items():print(k,t[:100])
for f in [Path('p1186',z)for z in ['omega.txt','proofclaims.txt','disco.txt','openai']]+[Path('s176/lee-r')]:
 x=f.read_text();print(f,[x[max(0,m.start()-14):m.end()+31]for m in re.finditer(pat,x,re.I)][:5])
