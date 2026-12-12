from pypdf import PdfReader
x=PdfReader('agkp')
open('agkp.txt','w').write('\n'.join(p.extract_text() for p in x.pages))
