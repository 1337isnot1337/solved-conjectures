import HookSevenSign
import HookSevenTables

/-!
# The fifteen certificates for tails of size seven

The three checks for each tail cover 2r−1 to 4r, 4r to 6r and
6r to 7r−1, respectively. The short rows use the packed sign test.
-/

namespace HookAudit.Seven

def p7 : Case := ⟨[7],b7,49,[7,9,11]⟩

private theorem low7 : p7.region 1 := by decide +kernel
private theorem mid7 : p7.region 2 := by decide +kernel
private theorem high7 : p7.region 3 := by decide +kernel

theorem ready7 : Ready p7 :=
  ⟨certified7,by decide +kernel,by decide +kernel,by decide +kernel,low7,mid7,high7⟩

def p61 : Case := ⟨[6,1],b61,21,[]⟩

private theorem low61 : p61.region 1 := by decide +kernel
private theorem mid61 : p61.region 2 := by decide +kernel
private theorem high61 : p61.region 3 := by decide +kernel

theorem ready61 : Ready p61 :=
  ⟨certified61,by decide +kernel,by decide +kernel,by decide +kernel,low61,mid61,high61⟩

def p52 : Case := ⟨[5,2],b52,26,[5]⟩

private theorem low52 : p52.region 1 := by decide +kernel
private theorem mid52 : p52.region 2 := by decide +kernel
private theorem high52 : p52.region 3 := by decide +kernel

theorem ready52 : Ready p52 :=
  ⟨certified52,by decide +kernel,by decide +kernel,by decide +kernel,low52,mid52,high52⟩

def p511 : Case := ⟨[5,1,1],b511,27,[5]⟩

private theorem low511 : p511.region 1 := by decide +kernel
private theorem mid511 : p511.region 2 := by decide +kernel
private theorem high511 : p511.region 3 := by decide +kernel

theorem ready511 : Ready p511 :=
  ⟨certified511,by decide +kernel,by decide +kernel,by decide +kernel,low511,mid511,high511⟩

def p43 : Case := ⟨[4,3],b43,23,[]⟩

private theorem low43 : p43.region 1 := by decide +kernel
private theorem mid43 : p43.region 2 := by decide +kernel
private theorem high43 : p43.region 3 := by decide +kernel

theorem ready43 : Ready p43 :=
  ⟨certified43,by decide +kernel,by decide +kernel,by decide +kernel,low43,mid43,high43⟩

def p421 : Case := ⟨[4,2,1],b421,23,[]⟩

private theorem low421 : p421.region 1 := by decide +kernel
private theorem mid421 : p421.region 2 := by decide +kernel
private theorem high421 : p421.region 3 := by decide +kernel

theorem ready421 : Ready p421 :=
  ⟨certified421,by decide +kernel,by decide +kernel,by decide +kernel,low421,mid421,high421⟩

def p4111 : Case := ⟨[4,1,1,1],b4111,22,[]⟩

private theorem low4111 : p4111.region 1 := by decide +kernel
private theorem mid4111 : p4111.region 2 := by decide +kernel
private theorem high4111 : p4111.region 3 := by decide +kernel

theorem ready4111 : Ready p4111 :=
  ⟨certified4111,by decide +kernel,by decide +kernel,by decide +kernel,low4111,mid4111,high4111⟩

def p331 : Case := ⟨[3,3,1],b331,26,[]⟩

private theorem low331 : p331.region 1 := by decide +kernel
private theorem mid331 : p331.region 2 := by decide +kernel
private theorem high331 : p331.region 3 := by decide +kernel

theorem ready331 : Ready p331 :=
  ⟨certified331,by decide +kernel,by decide +kernel,by decide +kernel,low331,mid331,high331⟩

def p322 : Case := ⟨[3,2,2],b331,26,[3,5]⟩

private theorem low322 : p322.region 1 := by decide +kernel
private theorem mid322 : p322.region 2 := by decide +kernel
private theorem high322 : p322.region 3 := by decide +kernel

theorem ready322 : Ready p322 :=
  ⟨certified331,by decide +kernel,by decide +kernel,by decide +kernel,low322,mid322,high322⟩

def p3211 : Case := ⟨[3,2,1,1],b421,23,[]⟩

private theorem low3211 : p3211.region 1 := by decide +kernel
private theorem mid3211 : p3211.region 2 := by decide +kernel
private theorem high3211 : p3211.region 3 := by decide +kernel

theorem ready3211 : Ready p3211 :=
  ⟨certified421,by decide +kernel,by decide +kernel,by decide +kernel,low3211,mid3211,high3211⟩

def p31111 : Case := ⟨[3,1,1,1,1],b511,27,[3]⟩

private theorem low31111 : p31111.region 1 := by decide +kernel
private theorem mid31111 : p31111.region 2 := by decide +kernel
private theorem high31111 : p31111.region 3 := by decide +kernel

theorem ready31111 : Ready p31111 :=
  ⟨certified511,by decide +kernel,by decide +kernel,by decide +kernel,low31111,mid31111,high31111⟩

def p2221 : Case := ⟨[2,2,2,1],b43,22,[]⟩

private theorem low2221 : p2221.region 1 := by decide +kernel
private theorem mid2221 : p2221.region 2 := by decide +kernel
private theorem high2221 : p2221.region 3 := by decide +kernel

theorem ready2221 : Ready p2221 :=
  ⟨certified43,by decide +kernel,by decide +kernel,by decide +kernel,low2221,mid2221,high2221⟩

def p22111 : Case := ⟨[2,2,1,1,1],b52,25,[]⟩

private theorem low22111 : p22111.region 1 := by decide +kernel
private theorem mid22111 : p22111.region 2 := by decide +kernel
private theorem high22111 : p22111.region 3 := by decide +kernel

theorem ready22111 : Ready p22111 :=
  ⟨certified52,by decide +kernel,by decide +kernel,by decide +kernel,low22111,mid22111,high22111⟩

def p211111 : Case := ⟨[2,1,1,1,1,1],b61,20,[]⟩

private theorem low211111 : p211111.region 1 := by decide +kernel
private theorem mid211111 : p211111.region 2 := by decide +kernel
private theorem high211111 : p211111.region 3 := by decide +kernel

theorem ready211111 : Ready p211111 :=
  ⟨certified61,by decide +kernel,by decide +kernel,by decide +kernel,low211111,mid211111,high211111⟩

def p1111111 : Case := ⟨[1,1,1,1,1,1,1],b7,48,[]⟩

private theorem low1111111 : p1111111.region 1 := by decide +kernel
private theorem mid1111111 : p1111111.region 2 := by decide +kernel
private theorem high1111111 : p1111111.region 3 := by decide +kernel

theorem ready1111111 : Ready p1111111 :=
  ⟨certified7,by decide +kernel,by decide +kernel,by decide +kernel,low1111111,mid1111111,high1111111⟩

end HookAudit.Seven
