from pypdf import PdfReader
import sys, pathlib, re
for f in sys.argv[1:]:
 if not pathlib.Path(f).exists():continue
 try:
  s='\n'.join(page.extract_text() for page in PdfReader(f).pages)
  pathlib.Path(f+'.txt').write_text(s)
  print(f,len(s),s[:180], re.findall(r'.{0,46}(?:Kominers|k\s*σ\s*\(k\)|B11|σ\(k\)|1060|Theorem 12).{0,42}',s)[:12])
 except Exception as e: print(e)
