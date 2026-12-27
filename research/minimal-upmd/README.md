# Minimal actions with uniformly positive mean dimension

**Question.** F. García-Ramos and H. Li, [Local entropy theory and applications](https://arxiv.org/abs/2401.10012), Question 4.48. Given $`\Gamma`$ amenable, does there exist a non-trivial minimal action $`\Gamma\curvearrowright X`$ with uniform positive mean dimension? This means that every open cover of $`X`$ by two non-dense sets has positive mean dimension.

**Answer.** Yes, for every countably infinite amenable group. There is a minimal closed invariant set $`X\subset[0,1]^\Gamma`$ with more than one point and uniformly positive mean dimension. (For finite groups there is no such action, since a minimal action of a finite group lives on a finite set.)

**Also shown.** For every countably infinite group, amenable or not, there is a minimal closed invariant $`X\subset[0,1]^\Gamma`$ with more than one point and the following property. For any two different points with neighbourhoods $`O_0,O_1`$ there is $`q>0`$ such that every finite $`F\subset\Gamma`$ contains a set $`J`$ with at least $`q|F|`$ elements and a continuous map $`\Phi:[0,1]^J\to X`$ with $`h^{-1}\Phi(t)\in O_i`$ whenever $`t_h=i`$.

**Idea.** The set $`X`$ is the intersection of a decreasing sequence of closed invariant sets with marker sets. Every step keeps three properties: membership is decided on finite windows, two points can be glued across a finite collar, and two points that agree off a set can be joined by a path that moves only near this set. The paths are the new ingredient. To move from one marker set to another, one first writes a third marker set that is far from both. The markers carry a pattern that approximates everything in the previous set, which gives minimality. The paths give the cubes, and Lebesgue’s covering theorem gives the mean dimension.

**Files.** [PROOF.md](PROOF.md) has the complete proof.

**Status.** Written proof, independent review pending. Discovery issue: https://github.com/1337isnot1337/solved-conjectures/issues/3563.
