import pathlib,json,re
D={}
for p in sorted(pathlib.Path('sources').glob('dc*')):
 try:r=json.load(open(p))['data']
 except:continue
 for x in r:
  a=x['attributes']
  t=''.join(y['title']for y in a['titles'])
  if re.search('runner|zonotope|kravitz|torus|apparition',t,re.I):D[x['id']]=t
print(len(D),'matches')
for k,t in D.items():
 if re.search('shifted|cosimple|spectrum|spectra|checking|Kravitz|subtor|Zhang|starting positions|effective|dimensions|structure',t,re.I):print(k,t[:133])
for p in sorted(pathlib.Path('sources').glob('ar[0-9]')):
 s=p.read_text()
 print(p,re.findall('<title>(.*?)</title>',s,flags=re.S)[:1],re.findall(r'abs/([0-9.]+v[0-9]+)',s)[-3:])
for p in sorted(pathlib.Path('sources').glob('cross[0-9]')):
 try:r=json.load(open(p))['message']['items']
 except:continue
 for x in r:
  t=x.get('title',[''])[0]
  if re.search('shifted lonely|cosimple zonotopes|lonely runner spectrum|relative lonely|lonely runner spectra',t,re.I):print(x.get('DOI'),t[:75])
