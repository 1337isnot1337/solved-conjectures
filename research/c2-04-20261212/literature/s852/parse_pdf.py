from pypdf import PdfReader
from pathlib import Path
for s in ['paper','paper2','paper3']:
 a=PdfReader('audit/'+s)
 print(s,a.metadata,len(a.pages))
 tx='\n'.join(p.extract_text() for p in a.pages)
 Path(s+'.txt').write_text(tx)
 print(tx[:300])
