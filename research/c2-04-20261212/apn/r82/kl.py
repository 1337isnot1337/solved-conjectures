from prior import *
from pypdf import PdfReader
run({'kl10':'https://eccc.weizmann.ac.il/report/2010/065/download/','kl11':'https://eccc.weizmann.ac.il/report/2010/065/revision/1/download/'})
for x in ['kl10','kl11']:
 e=b/x
 if e.exists() and e.read_bytes()[:4]==b'%PDF':p.Path(x+'.txt').write_text('\n'.join(i.extract_text()for i in PdfReader(e).pages))
