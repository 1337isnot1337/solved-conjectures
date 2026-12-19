#!/bin/bash
python3 -u fast.py >fast.out
python3 - <<'PY'
import pymupdf,pprint,re
s='\n'.join(p.get_text() for p in pymupdf.open('yu.pdf'))
open('yu.txt','w').write(s)
PY
