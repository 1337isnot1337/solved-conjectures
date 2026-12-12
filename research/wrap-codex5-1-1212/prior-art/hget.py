import requests, re, json, html, os, glob,sys,concurrent.futures,hashlib, pathlib
from pathlib import Path
from pypdf import PdfReader
d=Path(os.environ['d'])
os.chdir(d)
out=Path("papersht");out.mkdir(exist_ok=True)
allp={}
for p in sorted(glob.glob("gateHT/dc*")):
 try:
  for x in json.load(open(p))['data']:
   y=x['attributes'];title=y['titles'][0]['title']; year=y['created'][:10]
   if year>='2026-12' and 'zenodo' in y['doi'] and re.search('Borg|Holroyd|intersecting independent|Ko.?Rado|pendent sets|hereditary',str(y['titles'])+str(y['descriptions']),re.I):
    doi=y['doi'].split('.')[-1]
    (out/(doi+".json")).write_text(json.dumps(y))
    if title not in allp or "IsVersionOf" in str(y['relatedIdentifiers']):allp[title]=doi
 except: pass
def fetch(o):
 try:
  path=out/(o+".pdf")
  if not path.exists():
   res=requests.get("https://zenodo.org/records/"+o,timeout=43)
   (out/(o+".html")).write_text(res.text)
   files=re.findall('href="([^"]+?/files/[^"]+?[.]pdf)(?:[^"]*?)"',res.text,re.I)
   if not files:print(o,"no files",res.status_code,len(res.text),flush=True);return
   link=html.unescape(files[0])
   if link.startswith("/"):link="https://zenodo.org"+link
   file=requests.get(link,timeout=60)
   if not file.content.startswith(b'%PDF'):print(o,"bad",file.status_code,flush=True);return
   path.write_bytes(file.content)
  sha=hashlib.sha256(path.read_bytes()).hexdigest()
  stream=PdfReader(str(path)); pp=out/(o+".txt")
  if not pp.exists():pp.write_text('\n'.join(pg.extract_text() for pg in stream.pages))
  print(o,len(stream.pages),sha,flush=True)
 except Exception as ex:print(o,str(ex)[:90],flush=True)
def printall():
 for t,o in sorted(allp.items(),key=lambda v:v[1],reverse=True):
  item=json.load(open(out/(o+".json")))
  text=re.sub(r'\s+',' ',re.sub(r'<[^>]*>','',item['descriptions'][0]['description']))
  print(o,item['creators'][0]['name'],t,':',text[:640 if re.search('hereditary|pendant g|corona|Exterior|strict Erd|rank-four|spectral',t,re.I) else 70])
if __name__=='__main__':
 printall()
 if 'get' in sys.argv:
  with concurrent.futures.ThreadPoolExecutor(2) as pool:list(pool.map(fetch,[v for t,v in allp.items() if re.search('hereditary|pendant g|corona|Exterior|strict Erd|rank-four|spectral',t,re.I)]))
