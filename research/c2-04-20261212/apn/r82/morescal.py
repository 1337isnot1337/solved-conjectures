from prior import *
from pypdf import PdfReader
urls={'affinv':'https://people.csail.mit.edu/madhu/papers/2012/sparse-affine-full.pdf','succinct':'https://arxiv.org/pdf/0905.2919','sparse':'https://arxiv.org/pdf/2007.14551','hermitian':'https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.35/LIPIcs.CCC.2026.35.html'}
run(urls)
for x in ('affinv','succinct','sparse'):
 e=b/x
 if not e.exists():continue
 p.Path(x+'.txt').write_text('\n'.join(i.extract_text()for i in PdfReader(e).pages))
