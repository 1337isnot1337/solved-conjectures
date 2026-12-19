import glob,fitz
for f in [p for p in glob.glob('*.pdf') if not glob.glob(p+'.txt')]:
 try:
  d=fitz.open(f);open(f+'.txt','w').write('\n'.join('\nPAGE '+str(i+1)+'\n'+p.get_text() for i,p in enumerate(d)))
  print(f,len(d),flush=True)
 except Exception as e:print(str(e)[:80])
