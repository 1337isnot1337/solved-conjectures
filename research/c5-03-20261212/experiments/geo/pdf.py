from pypdf import PdfReader
import sys
for f in sys.argv[1:]:
 try:
  b=PdfReader(f)
  open(f+'.txt','w').write('\n'.join(x.extract_text() for x in (b.pages if f!='source' else b.pages[45:59])))
  print(f,len(b.pages))
 except Exception as e:print(f,str(e))
