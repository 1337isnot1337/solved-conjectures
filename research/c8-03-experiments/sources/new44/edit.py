from pathlib import Path
root=Path("research/erdos-1011")
for name in ("COVERS","SEVEN","SUPPORT","README"):
 path=root/(name+".md")
 before=path.read_text()
 text=before.replace("668 labels","640 labels").replace("259=668","231=640").replace("98948","98920").replace("197919","197863").replace("259","231")
 text=text.replace("[89-vertex construction](LIFT.md)","[44-vertex base](SMALL-LIFT.md)").replace("from order 107","from order 110")
 assert text!=before
 path.write_text(text)
