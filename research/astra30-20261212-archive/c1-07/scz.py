import sys
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from scripts.check_lean_docs import check_document, ROOT
for p in sys.argv[1:]:
 f=Path(p); errors=list(check_document(ROOT,f,f.read_text()))
 print(f, len(errors),*errors[:4])
 assert not errors
