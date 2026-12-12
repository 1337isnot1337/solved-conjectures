import sys
sys.path.insert(0,'../prior56')
from web import get,q,concurrent
terms=['"nonzero digits" AND "powers"','"digit changes" AND "powers"','"digit sum" AND "exponential"','"expansions of powers"','"reciprocal" AND "sum of digits"','"power saving" AND "digit changes"','"Furstenberg" AND "Kazhdan"','"number of digits" AND "powers"','"digits of powers"','"3^n" AND "binary digits"','"powers of 3" AND "binary"','"powers of 2" AND "decimal expansion"']
U={'dcx'+str(i):'https://api.datacite.org/dois?query='+q(v)+'&page%5Bsize%5D=100' for i,v in enumerate(terms)}
U['rdf']='https://aixiv.online/pdf/2612.02954'
U['s5']='https://api.semanticscholar.org/graph/v1/paper/arXiv:2608.23017/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'
U['s6']='https://api.semanticscholar.org/graph/v1/paper/arXiv:1804.01369/citations?fields=title,abstract,externalIds,publicationDate&limit=1000'
U['hex73']='https://hexagonmath.org/api/v1/works?q='+q('binary digits')+'&per_page=100'
U['hex74']='https://hexagonmath.org/api/v1/works?q='+q('powers of three')+'&per_page=100'
U['hex75']='https://hexagonmath.org/api/v1/works?q='+q('nonzero digits')+'&per_page=100'
U['ar2']='https://export.arxiv.org/api/query?search_query='+q('(all:"digit changes" OR all:"nonzero digits" OR all:"binary digits") AND (all:"powers" OR all:"exponential")')+'&max_results=90'
with concurrent.futures.ThreadPoolExecutor(2) as ex:list(ex.map(get,U.items()))

