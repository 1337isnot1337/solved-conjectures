# Unavoidable polynomial equations in J-sets

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Every J-set contains arithmetic progressions of arbitrary finite length. Must it also contain $`b,b+t,b+t^2`$ for some positive $`t`$? **No.** This pattern can be absent even from a C-set that is combinatorially rich. A general criterion explains which equations are unavoidable.

## A test using curves

Take a polynomial $`R`$ with integer coefficients. Look for elements $`x_0,\ldots,x_s`$ of a set of positive integers, with at least two different values, such that
```math
 R(x_1-x_0,\ldots,x_s-x_0)=0.
```
Repetitions are allowed. This also covers finite systems, by adding the squares of the equations.

| Class of sets | Necessary and sufficient condition for every member to contain a solution |
| --- | --- |
| J-sets | The zero set of $`R`$ contains a rational line through the origin. |
| Polynomial J-sets with tests up to degree $`d`$ | There are rational polynomials $`p_i`$ of degree at most $`d`$, all vanishing at zero and at least one nonzero, with $`R(p_1,\ldots,p_s)`$ identically zero. |
| Polynomial J-sets, or PP-rich sets | The same polynomial criterion holds without a degree bound. |

For example, $`Y_2-Y_1^2`$ vanishes on the parabola $`(X,X^2)`$ and on no line through the origin. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unavoidable-equations-j-sets/PROOF.md) shows how to construct a set avoiding an equation whenever the criterion fails. The argument starts by extracting a polynomial curve from any persistent obstruction to adding a finite pattern.

## Three comparison questions

A J-set passes the linear test for every finite list of sequences. A polynomial J-set passes the corresponding polynomial tests. A PP-rich set contains each prescribed finite polynomial progression for some positive argument, without the sequence requirement.

The answers to Goswami, Luperi Baglini and Patra are as follows.

* [Question 20](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=11). Yes, a J-set can fail the polynomial J-set test.
* [Question 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=11). No, J-sets need not be PP-rich. The set avoiding the parabola gives both answers.
* [Question 22](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=12). No, a PP-rich set can fail even the ordinary J-set test. A second example has positive differences avoiding all the nonempty finite subsums of a single infinite sequence.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3770) with Claude Opus 5.6.

The [source comparison and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unavoidable-equations-j-sets/AUDIT.md) explain the effect on a stated inclusion for C-sets, the earlier linear example and the independent readings.

**Lean status:** full. The criterion and the answers to the three questions are [formalized in Lean](FORMALIZATION.md).
