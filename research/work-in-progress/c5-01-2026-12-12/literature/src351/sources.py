import requests,re,concurrent.futures,json
from pathlib import Path
from pypdf import PdfReader
def worker(k):
 try:
  if k!='source':
   site=Path('zen'+k)
   if not site.exists():site.write_bytes(requests.get('https://zenodo.org/records/'+k,timeout=28).content)
   urls=list(set(re.findall(r'https://zenodo.org/records/\d+/files/[^"\s<>]*?\.pdf',site.read_text())))
   print(k,urls[:4],flush=True)
   if not urls:return
   url=sorted(urls,key=len)[0]
   path=Path(k+'.pdf')
   res=requests.get(url,timeout=55);print(k,res.status_code,len(res.content),flush=True);path.write_bytes(res.content)
  else:path=Path(k)
  rd=PdfReader(path)
  with open(k+'.txt','w') as f:
   for i,page in enumerate(rd.pages):
    f.write('\n\nPAGE '+str(i+1)+'\n'+page.extract_text()+'\n');f.flush()
  print(k,len(rd.pages),'pages',flush=True)
 except Exception as e: print(str(e)[:110])
with concurrent.futures.ThreadPoolExecutor(2) as ex: list(ex.map(worker,['source','25112484','25080256','25080811','25080715','25091733']))
