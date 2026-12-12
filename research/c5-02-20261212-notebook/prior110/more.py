import sys
sys.path.insert(0,'..')
from web import get,q,urls,concurrent
U={'aiwiki':'https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics?lang=en&format=html','epfind':'https://www.erdosproblems.com/','aixivprob':'https://aixiv.online/problems/shifted-lonely-runner-conjecture','erdfull':'https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml','cr':'https://arxiv.org/pdf/2609.06259','wikiapi':'https://api.wikimedia.org/core/v1/wikipedia/en/page/List_of_unsolved_problems_in_mathematics/html'}
for i,(x,n) in enumerate(zip(['2608.13599','2609.23952','2603.24784'],['W7203651984','W7214009968','W7141710479'])):
 U['ca'+str(i)]='https://api.openalex.org/works?filter=cites:'+n
 U['cb'+str(i)]='https://api.openalex.org/works?filter=cites:'+n+'&per_page=50'
 U['cc'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+x+'?fields=citations.title,citations.abstract'
 U['cd'+str(i)]='https://api.semanticscholar.org/graph/v1/paper/arXiv:'+x+'/citations?fields=title,abstract&limit=100'
with concurrent.futures.ThreadPoolExecutor(2) as ex:list(ex.map(get,U.items()))
