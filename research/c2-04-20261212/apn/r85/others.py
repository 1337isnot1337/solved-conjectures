from prior import *
from pypdf import PdfReader
import logging
logging.disable(logging.WARNING)
run({'carmon':'https://arxiv.org/pdf/1409.3694','change':'https://eprint.iacr.org/2018/1217.pdf','two':'https://eprint.iacr.org/2015/1244.pdf','small':'https://hvlopen.brage.unit.no/hvlopen-xmlui/bitstream/handle/11250/2978892/Budaghyan.pdf?sequence=4'})
for x in ('carmon','change','two','small'):
 e=b/x
 if e.exists() and e.read_bytes()[:4]==b'%PDF':p.Path(x+'.txt').write_text('\n'.join(i.extract_text()for i in PdfReader(e).pages))
