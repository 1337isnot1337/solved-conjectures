from prior import *
from pypdf import PdfReader
run({'villav':'https://arxiv.org/pdf/1703.09080','villa20':'https://old.fruct.org/publications/acm20/files/Vil.pdf','villaim':'https://link.springer.com/content/pdf/10.1007/s10623-022-01094-4.pdf','vzac':'https://api.crossref.org/works?query.bibliographic=Villa%20On%20APN%20functions%20L1%20L2&rows=8&select=title,DOI','villaimweb':'https://link.springer.com/article/10.1007/s10623-022-01094-4','vss17':'https://api.semanticscholar.org/graph/v1/paper/arXiv:1703.09080/citations?fields=title,externalIds,publicationDate,abstract&limit=1000'})
for x in ('villav','villa20','villaim'):
 e=b/x
 if e.exists() and e.read_bytes()[:4]==b'%PDF':p.Path(x+'.txt').write_text('\n'.join(i.extract_text()for i in PdfReader(e).pages))
if (b/'vzac').exists(): print([(a['title'][0],a['DOI'])for a in json.load(open(b/'vzac'))['message']['items'][:4]])
