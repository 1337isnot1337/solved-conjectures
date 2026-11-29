import re, sys, html
def clean(s):
    s = s.replace('<br>', '\n')
    s = re.sub(r'<a [^>]*href="([^"]+)"[^>]*>(.*?)</a>', r'\2 [\1]', s, flags=re.S)
    s = re.sub(r'<[^>]+>', ' ', s)
    s = html.unescape(s)
    return ' '.join(s.split())
path = sys.argv[1]
t = open(path, encoding='utf-8', errors='replace').read()
posts = []
for m in re.finditer(r'<div class="post-body" id="post-(\d+)">(.*?)<div class="post-meta">(.*?)<div class="reaction-bar"', t, re.S):
    pid, body, meta = m.group(1), m.group(2), m.group(3)
    a = re.search(r'<strong>(.*?)</strong>', meta, re.S)
    author = clean(a.group(1)) if a else '?'
    dm = re.search(r'#post-\d+">([^<]+)</a>', meta)
    date = dm.group(1) if dm else '?'
    posts.append((pid, author, date, clean(body)))
# sort by post id
posts.sort(key=lambda x: int(x[0]))
maxlen = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
for pid, author, date, body in posts:
    print(f'--- post {pid} | {author} | {date}')
    print(body[:maxlen])
print(f'TOTAL {len(posts)} posts')
