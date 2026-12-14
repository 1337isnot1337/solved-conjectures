# The ordinary continuation of the five-port stem has at most two doubles

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Scoped reduction only, self-audited. No independent review or priority claim.

In the [five-port stem](TWO-ONE-ONE-ONE-ONE-ORDINARY-DOUBLE-MODULES.md) the only secondary ordinary doubles are AW and BT, and they cannot coexist. If the next contracted neighbor remains ordinary, write X for it. The old sites left after AW are B,T,W, with two X ports. Physical return sets (ordinary length) are BT 4/6/8, BW 4/6, BX 4/6/8, TW 2/4/8, TX 4/8, WX 2/6/10. Thus only TX can double again to an ordinary vertex. After BT the old sites are A,W with two X ports; AW and AX have 4/6/8 and WX has 4/8, so only WX can double again. A length-two or length-six return would close a physical square or eight with two literal tags; the same-site pair cannot duplicate a literal edge.

If the next contracted neighbor is again ordinary, write Y for it. After AW then TX the distinct sites B,W,X,Y have return lengths BW 4/6/8/10, BX 4/6/8/10, BY 6/8/10, WX 2/4/6/10, WY 4/6/8/10/12, XY 2/6/10. After BT then WX the sites A,W,X,Y have AW and AX 4/6/8/10, AY 6/8/10, WX 2/4/8, WY and XY 2/6/10. Every distinct-site pair now offers length two or six, so no further ordinary double is possible.

The accompanying [exact module replay](verify_21111_nonordinary_paths.py) enumerates simple paths on the fixed hexagon and the added stems, also indicating which lengths have a matchable module complement. These are internal module calculations independent of the whole graph's order. The terminal frames still need a brace and tight-cut analysis; a continuation which meets another remaining short leaf is not covered.
