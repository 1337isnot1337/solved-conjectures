from prior import *
from html import unescape
import re,pypdf
base='https://www.erdosproblems.com/forum/'
z={'proof'+n:base+'thread/'+n+'/proof-claims' for n in ['837','1075']}
z.update({'disc'+n:base+'discuss/'+n for n in ['837','1075']})
z.update({'gupdf':json.load(open('audit/gu'))['files'][0]['links']['self'],'leeindex':'gh repos/LeeMarshall1113/ai-math-results/contents/results','mub':'https://homepages.math.uic.edu/~mubayi/','liuweb':'https://xizhiliu.github.io/','oaB':'https://api.semanticscholar.org/graph/v1/paper/arXiv:1004.3733/citations?fields=title,externalIds&limit=500','claimom':'gh repos/the-omega-institute/trureturing/contents/Problems?ref=dev','day':'https://www.erdosproblemaday.com/','qedh':'https://qedmarket.com/'})
run(z)
for file in b.glob("*"):
 if not file.is_file():continue
 if file.read_bytes().startswith(b'%PDF'):
  x=pypdf.PdfReader(file)
  if len(x.pages)>50:continue
  out=p.Path('txt-'+file.name)
  if not out.exists():out.write_text('\n'.join(pp.extract_text() for pp in x.pages))
 elif file.name.startswith(('ep','disc','proof','aix','mub','liu')):
  s=file.read_text(errors='replace')
  s=re.sub(r'<(script|style).*?</\1>', '',s,flags=re.S|re.I)
  p.Path('txt-'+file.name).write_text('\n'.join(t.strip() for t in unescape(re.sub('<[^>]*>',' ',s)).splitlines() if t.strip()))
