from pathlib import Path
import urllib.request as u,concurrent.futures
import pymupdf as fitz
def get(k):
 url,fn=k
 try:
  with u.urlopen(url,timeout=22) as req: r=req.read()
  Path(fn+'.pdf').write_bytes(r)
  f=fitz.open(fn+'.pdf'); s=''.join(p.get_text() for p in f)
  Path(fn+'.txt').write_text(s)
  print(fn,len(s))
 except Exception as e:print(fn,str(e)[:80])
with concurrent.futures.ThreadPoolExecutor(3) as t:list(t.map(get,[('https://www.ulam.ai/research/erdos655-overview.pdf','u655'),('https://arxiv.org/pdf/2601.22401v3','feng'),('https://arxiv.org/pdf/2612.00264','pwu')]))
