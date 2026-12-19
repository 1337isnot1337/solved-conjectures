import concurrent.futures,requests,os,sys,logging
from pathlib import Path
from pypdf import PdfReader
logging.disable(logging.WARNING)
def get(n):
 base=Path("papersht")/n
 txt=Path(str(base)+".txt")
 if txt.exists():return
 for api in ["https://zenodo.org/api/records/","https://zenodo.org/api/records/"]:
  try:
   s=requests.Session()
   r=s.get(api+n,timeout=100)
   if r.status_code!=200:print(n,r.status_code,flush=True);continue
   d=r.json()
   files=[i for i in d['files'] if i['key'].endswith(".pdf")]
   print(n,[i['key'] for i in files],flush=True)
   if not files:continue
   r=s.get(files[0]['links']['self'],timeout=120)
   if r.content.startswith(b"%PDF"):
    pdf=Path(str(base)+'.pdf');pdf.write_bytes(r.content)
    p=PdfReader(pdf)
    txt.write_text("\n".join(el.extract_text() for el in p.pages))
    print(n,len(p.pages),"pages",flush=True)
    return
  except Exception as e:print(n,str(e)[:180],flush=True)
with concurrent.futures.ThreadPoolExecutor(3) as t:list(t.map(get,["25068121","25019793","25036498","25021477","25064788","25075310"]))
