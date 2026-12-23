# Lean formalization

The unimodality statement of Dukes, Conjecture 4.1(iv) and (v), is checked in Lean for every
$`n\ge 4`$.

Source: [DukesSignedInvolutions.lean](../../lean/Conjectures/DukesSignedInvolutions.lean) and the
modules it imports, starting from
[Recurrence.lean](../../lean/Conjectures/DukesSignedInvolutions/Recurrence.lean).

## Checked statement

**Lean excerpt**

```lean
theorem both_parities (n p q : ℕ) (hn : 4 ≤ n) (hp : p < 2) (hq : q < 2) :
    oneMode (fun j => freq n p (2*j+q))
```

In words: for $`n\ge 4`$ and $`p,q\in\{0,1\}`$, the number of signed involutions of rank $`n`$ with
number of negative entries congruent to $`p`$ modulo two and length $`2j+q`$ is weakly unimodal in
$`j`$. The definitions `Window`, `invol`, `entry`, `negatives`, `lenD`, `oneMode` and `freq` repeat
those of the mission goal.

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Method

`gf_rec` proves the two-step recurrence from the definitions, and `centered_step` carries the signs
of the differences in steps of two from two consecutive ranks to the next rank, given the
inequalities in a central window.

For $`4\le n\le 160`$ the kernel evaluates the generating polynomials, with each row packed into a
single natural number.

For $`n\ge 161`$, `windowIneq_of_errorBound` expresses the differences in the window as Fourier
integrals and reduces them to an analytic inequality, which `errorBound` proves. The constants and
several of the estimates differ from those of the written proof, so this is not a line-by-line check
of that text.

## Not covered

The statements about ordinary type B length in the landing page.
