from concurrent.futures import ThreadPoolExecutor
from pypdf import PdfReader
from pathlib import Path
import requests,sys
def get(id):
 try:
  f=Path(id+'.pdf')
  if not f.exists():
   r=requests.get('https://arxiv.org/pdf/'+id,timeout=40)
   if r.status_code!=200:print(id,r.status_code);return
   f.write_bytes(r.content)
  d=PdfReader(f)
  f.with_suffix('.txt').write_text('\n'.join(p.extract_text() for p in d.pages));print(id,len(d.pages),flush=True)
 except Exception as e:print(id,str(e)[:100])
with ThreadPoolExecutor(2) as e:list(e.map(get,sys.argv[1:]))
