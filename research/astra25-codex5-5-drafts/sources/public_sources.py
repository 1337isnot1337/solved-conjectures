import requests, subprocess

def fetch(args, root, retry=False):
 name,url=args
 path=root/name
 if path.exists() and path.stat().st_size>500: return
 try:
  if not url.startswith('http'):
   z=subprocess.run(['gh','api',url],capture_output=True,timeout=100 if retry else 55)
   path.write_bytes(z.stdout)
   print(name,z.returncode,len(z.stdout),z.stderr[:110],flush=True)
  else:
   z=requests.get(url,timeout=45 if retry else 22)
   path.write_bytes(z.content)
   print(name,z.status_code,len(z.content),flush=True)
 except Exception as e: print(name,str(e)[:130],flush=True)
