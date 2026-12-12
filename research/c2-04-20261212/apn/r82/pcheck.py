from prior import *
from pypdf import PdfReader
run({'mtv3':'https://arxiv.org/pdf/2509.02280v3','nas':'https://arxiv.org/pdf/1701.04475'})
for x in ['mtv3','nas']:
 e=b/x
 if not e.exists():continue
 p.Path(x+'.txt').write_text('\n'.join(i.extract_text()for i in PdfReader(e).pages))
