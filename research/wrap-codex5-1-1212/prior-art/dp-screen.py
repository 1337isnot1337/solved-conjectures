import re,json,pathlib,os,subprocess
D=pathlib.Path(os.environ['d'])
rx=r'(?:double[-_ ]?partition.{0,80}(?:Borg|Ko.Rado))|unanchored double|Borg.{0,8}Holroyd|2008\.05\.052|disjoint union.{0,25}complete multipartite|Holroyd.{0,8}Talbot|Ko.Rado.{0,45}multipartite'
pattern=re.compile(rx,re.I)
for f in list((D/'gate1').glob('*'))+list((D/'gateHT').glob('*')):
 if not f.is_file():continue
 if f.name in ['aixiv','ep','epday','graph','mathdisc','openai','omega','releases','wiki'] or f.name.startswith('tree'):
  s=f.read_text()
  print(f.name,len(s),len(pattern.findall(s)),[s[m.start()-20:m.end()+22].replace('\n',' ') for m in list(pattern.finditer(s))[:3]])
j=json.loads((D/'gateDP/sem').read_text())
for a in j['citations']:print(a['year'],a['title'],a.get('externalIds',{}).get('DOI'),[s[:150] for s in (a.get('abstract') or '').split('.') if re.search('double partition|multipartite|unanchored',s,re.I)])
for f in (D/'gateDP').glob('dc*'):
 try: j=json.loads(f.read_text())['data']
 except:continue
 for a in j:
  att=a['attributes']
  title=att['titles'][0]['title']; new=att['created'][:10]
  if re.search('unanchored double|Borg.{0,6}Holroyd|double partitions?.{0,14}EKR|complete multipartite|Talbot',str(att.get('descriptions',[]))+title,re.I):
   if new>='2026-12-11' or 'Holroyd' not in str(att.get('descriptions',[]))+title:print(new,a['id'],title[:100])
for f in sorted((D/'gateDP').glob('gh*')):
 j=json.loads(f.read_text());print(f.name,[(x.get('html_url'),x.get('title','')) for x in j['items'][:4]])
for f in [D/'rev1045/docs.json',D/'rev1045/recout']:
 if f.exists():
  s=f.read_text()
  for m in pattern.finditer(s):print(f.name,s[m.start()-14:m.end()+42])
print('done')
