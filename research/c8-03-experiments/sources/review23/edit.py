from pathlib import Path
root=Path("research/erdos-1011")
for name in ("README","COVERS","SUPPORT","SEVEN"):
 path=root/(name+".md")
 s=path.read_text()
 if name=="README":
  s=s.replace("At seven colors a single shifted quadratic applies for $`n\\ge197783`$, with additive correction between $`-191`$ and $`385`$", "At seven colors the [order-23 deletion bound](DELETIONS.md) gives a single shifted quadratic for $`n\\ge12675`$, with additive correction between $`-191`$ and $`276`$").replace("at most 600 labels", "at most 491 labels")
  s=s.replace("This is a written and computational result.", "The seven-color bounds use [order-22 coloring certificates](SEVEN.md), an [explicit construction](SMALL-LIFT.md) and [an order-23 census check](DELETIONS.md#3-reproduction).\n\nThis is a written and computational result.")
 if name=="COVERS":
  s=s.replace("the [independence estimate](SUPPORT.md#5-seven-colors) gives $`c_0\\le385`$","the [order-23 estimate](DELETIONS.md#2-applying-both-bounds) gives $`c_0\\le276`$").replace("24+385+191=600","24+276+191=491")
 if name=="SEVEN":
  s=s.replace("The [support bound](SUPPORT.md#5-seven-colors) improves the upper bound to $385$ and the sufficient order to $197783$.", "The [order-23 computation](DELETIONS.md) improves the upper bound to $276$ and the sufficient order to $12675$. The [general support argument](SUPPORT.md#5-seven-colors) gives $385$ and $197783$ without the order-23 census.")
 if name=="SUPPORT":
  s=s.replace("without determining the additive constant.", "without determining the additive constant. The [order-23 check](DELETIONS.md) cuts this to $`12675`$ with an additional census input.")
 assert s!=path.read_text(),name
 path.write_text(s)
