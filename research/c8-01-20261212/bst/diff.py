import sys
from pathlib import Path
sys.path.insert(0,'scripts')
from check_github_math import *
source=Path(sys.argv[1]).read_text()
expect=[('display' if n['c'][0]['t']=='DisplayMath' else 'inline',' '.join(n['c'][1].split())) for n in nodes(read_markdown([],text=source)['blocks']) if n.get('t')=='Math']
html=github_markdown(source)
Path('../bst/rendered').write_text(html)
import check_github_math
actual=list(check_github_math.rendered_formulas(html))
print(len(expect),len(actual))
for op,i,j,u,v in SequenceMatcher(None,expect,actual,autojunk=False).get_opcodes():
 if op!='equal':print(i,j,u,v,expect[i:j][:5],actual[u:v][:3])
