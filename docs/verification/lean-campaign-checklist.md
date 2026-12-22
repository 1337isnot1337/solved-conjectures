# Campaign checklist

This [historical checklist](https://github.com/1337isnot1337/solved-conjectures/blob/be524bb660d73ef6c18b13a78cb392cec68fd715/docs/formalization.md#campaign-checklist) records the state of these proofs when the list was written. See the [Lean status table](../lean-status.md) for current coverage and the [formalization guide](../formalization.md) for the verification procedure.

1. CUT is complete: the general finite test, exhaustive candidate enumeration,
   both actual game identifications, and exact arithmetic parameters are proved.
2. Pham is complete: actual orbit limits, both rational identities, and exact
   reduced-denominator minimality are proved.
3. Distance graphs are complete: all density and character formulas, small
   exceptions, periodic attainments, and the infinite discrepancy branch.
4. Two-difference Motzkin is complete: the general compact equality,
   exhaustive relation-basis classification, cyclic criteria, literal
   attaining witnesses, exact evaluator, and explicit complexity bounds
   are proved and registered.
5. Haralambis is complete: its exact density equality and optimal pair-sum
   periodic attainment were published in `22f3a5a`.
6. Five-speed spectrum: complete the modular lifting/enumeration outside the
   checked critical families. The four-speed gap is proved; the rational-plane
   certificate and coordinate-cutoff reductions are checked.
7. Tight six speeds and critical planes: the uniform reduction, complete
   equality classification, plane enumeration and large-norm consequence.
8. Six-speed spectrum: the remaining family branch, norm reduction, modular
   lifting, and exhaustive classification; the consecutive family is checked.
9. Eight-runner equality cases: the norm reduction, complete modular
   certificates and lifting to the three listed directions.
10. Nine-runner equality case: the norm reduction, modular certificates and
    uniqueness of the consecutive direction.
11. Ten-runner equality case: discharge the lower-runner assumptions of the
    checked norm reduction, then prove exhaustive modular classification and uniqueness.
12. Seven-speed spectrum: norm reduction and complete lifting/enumeration;
    the infinite family and all 27 exceptional values are checked.
13. Eight-speed spectrum: norm reduction and exhaustive lifting outside the
    three classified product families; the listed exceptional values are checked.
14. Eleven-through-fourteen-runner equality: discharge the lower-runner assumptions
    of the checked norm reductions, then prove all modular classifications and uniqueness.
15. Growing rectangles are complete: real tiling semantics, cumulative
    partition estimates, and the uniform asymptotic over every width `w ≥ h`.
16. Erdős 607 is complete: actual geometric counting, exact formal and
    analytic generating functions, Fourier extraction, the local limit and
    tail estimates, and the sharp asymptotic with its exact prefactor are
    proved and registered.
17. Graffiti.pc Conjecture 318 is complete, including the all-order theorem
    and sharp five-vertex example.
18. Loneliness on a fixed hyperplane is complete. Its original uniform
    probability estimate, exceptional-subspace description, exact counting
    polynomials, Haar-shift limits, endpoint density and sharpness are proved.
19. Li coefficient sign: the 44-module development includes actual tree
    properties, all connected partition types, full elementary coefficients,
    finite-colour stability and exact connected-partition counts. Its
    [verification and registration](../formalization.md#li-coefficient-sign-counterexample) appear in the formalization guide.

The pair-sum maximum theorem and the checked values of 31 finite speed lists
are reusable components. They do not establish any exhaustive classification.
The common interface is `Conjectures.LonelinessPairBridge`.
