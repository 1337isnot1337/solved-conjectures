from prior import *
from pypdf import PdfReader
run({'nb'+k:'https://arxiv.org/pdf/'+k for k in ['2301.02843','2010.03801','1801.06542']})
for f in b.glob("nb*"):
 if f.suffix=='.err':continue
 out=p.Path(f.name+'.txt')
 if not out.exists():out.write_text('\n'.join(t.extract_text()for t in PdfReader(f).pages))
 print(out,flush=True)
