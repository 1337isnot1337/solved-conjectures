from prior import *
run({'ct':'https://arxiv.org/pdf/2608.23888','bg':'https://arxiv.org/pdf/2510.12008','gx':'https://arxiv.org/pdf/2612.15617','gu':'https://arxiv.org/pdf/2407.11783','wi':'https://arxiv.org/pdf/2108.13280'})
from pypdf import PdfReader
for f in ('ct','bg','gx','gu','wi'):
 if (b/f).exists():
  with open(f+'.txt','w') as out:
   for page in PdfReader(b/f).pages:print(page.extract_text(),file=out)
