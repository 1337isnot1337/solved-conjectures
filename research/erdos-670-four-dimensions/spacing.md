# Losses in a constant-step assignment

In the [five-dimensional construction](sources.md) there is a short arithmetic progression of integer labels for each mark of one of the two arcs. The step grows slowly. A tempting modification in four dimensions is to keep the step bounded, so each required displacement is bounded too. Here are two quantitative obstructions to that approach. Neither is an impossibility theorem for general four-dimensional configurations.

## A lower bound on the range of the starts

Let $`k`$ tend to infinity and suppose the following hold.

* There are $`(b+o(1))k`$ integer marks $`t_j`$ with $`b\gt0`$, in an interval of length $`(L+o(1))k^2`$. All their positive differences are distinct.
* Each has an integer start $`z_j=\lambda t_j+c_k+o(k)`$ with a uniform error and $`\lambda\gt0`$ fixed.
* The progressions $`z_j+m\{0,\ldots,K-1\}`$ are pairwise disjoint, where $`m`$ is a fixed positive integer and $`K=(a+o(1))k`$, $`a\gt0`$.

Then

```math
 mL\ge \frac{mab}{\lambda}+\frac{b^2}{2}.
```

Indeed, group the marks by the residue of their starts modulo $`m`$. In each group order the marks by size. The summed gaps of consecutive marks in the same group are at most the interval length by telescoping. There are $`(b+o(1))k`$ gaps across all groups because $`m`$ stays fixed. Two starts in the same group differ in absolute value by at least $`mK`$. Thus all these gaps are at least $`(ma/\lambda-o(1))k`$. They are distinct positive integers, so their sum is bounded below by the number of gaps times this lower bound plus the binomial coefficient of the number of gaps taken two at a time. Division by $`k^2`$ gives the claim.

At $`a=b=L=1/2`$ one needs $`\lambda\ge 2m/(4m-1)`$. The first three necessary slopes are $`2/3`$, $`4/7`$ and $`6/11`$. Counting only the total number of labels would give $`1/2`$. The stronger bound uses the original distinct differences, including gaps contributed by different residues.

## Why a translation cannot supply arbitrary flat corrections

On a circle of radius $`R`$ with angles $`-\theta\le x\le\theta`$, where $`0\lt\theta\lt\pi/2`$, the best uniform approximation of the constant one by a linear functional of the circle position has error

```math
 \inf_{A,B}\ \max_{|x|\le\theta}|1-A\cos x-B\sin x|
 =\frac{1-\cos\theta}{1+\cos\theta}.
```

Averaging the two signs of $`x`$ removes the sine term without increasing the error. The endpoint errors at $`0,\theta`$ are balanced at $`A=2/(1+\cos\theta)`$, which is optimal by monotonicity. The same limiting bound holds if the angles tend to a dense net, by testing nearby points at the center and both endpoints. Bounded errors at the endpoints bound both coefficients, so passage to the limit is legitimate.

In the orthogonal two-plane model, moving one point of the second arc in the plane of the first changes the mixed half-squared distances by a linear functional of the first point plus half the squared length of the shift. For displacements of order $`m=o(R)`$ this last term is $`o(mR)`$. A desired nonzero constant change on the scale $`mR`$ therefore leaves an error of that same order for some angle, if the correction is attempted by this translation alone. When all distances are comparable to $`R`$, this means an error of order $`m`$ in length. Taking the step large makes the first obstruction weaker, but makes a direct approximation of the independent fifth-coordinate correction inaccurate.

The [tilted-plane alternative](tilt.md) allows a different dependence on angle. The slope bound above concerns affine starts with one fixed integer step. It does not apply automatically to the logarithmic labels.
