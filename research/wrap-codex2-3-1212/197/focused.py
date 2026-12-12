import os,sys
from pathlib import Path
sys.path.insert(0,'scripts')
from check_lean_docs import check_document,ROOT
paths=sorted((ROOT/os.environ.get('PROFILE','research/erdos-197-two-set-permutations/phase')).rglob('*.md'))
if not paths:raise ValueError('No docs')
diags=[]
for p in paths:diags.extend(list(check_document(ROOT,p,p.read_text())))
print(len(paths),'files,',len(diags),'diagnostics')
print(*diags[:24],sep='\n')
sys.exit(bool(diags))
