import pypdf,logging,sys,pathlib
logging.disable(logging.CRITICAL)
for x in sys.argv[1:]:
 try:
  r=pypdf.PdfReader(x+'.pdf')
  pathlib.Path(x+'.txt').write_text('\n'.join(p.extract_text() for p in r.pages))
  print(x,len(r.pages))
 except Exception as e:print(x,str(e)[:70])
