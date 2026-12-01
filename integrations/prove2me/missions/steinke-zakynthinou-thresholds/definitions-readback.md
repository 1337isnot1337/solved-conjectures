An observation is an ordered pair (x,y), where x is a real number and y is a Boolean value, either false or true.

For every natural number n, a sample is a function assigning a real-and-Boolean observation to each natural number less than n. Equal observations may occur at different positions. For n = 0 there is one sample, the empty function.

For every natural number n, a pool assigns an observation, consisting of a real number and a Boolean label, to each pair of a natural-number index i < n and a Boolean slot b. Thus each i has two slots, which may hold the same observation. For n = 0 the empty pool is the only pool.

For every natural number n, a selector is a function from the natural numbers less than n to the Booleans, choosing one of the two slots at each index. For n = 0 there is exactly one selector.

For every natural number n, a pool T with one real-and-Boolean observation T(i,b) for each index i < n and Boolean slot b, and a selector s assigning a Boolean slot to each index, the selected sample is the ordered list of observations whose entry at i is T(i,s(i)). At n = 0 it is the empty sample.

For every natural number n, the selector law is the counting measure on all Boolean-valued functions on the natural numbers less than n, multiplied by the reciprocal of their number in the extended nonnegative reals. Each of the 2ⁿ functions has mass 1/2ⁿ. At n = 0 the unique selector has mass one.

For every natural number n and measure D on observations (real number, Boolean label), the pool law is the finite product measure across the indices i < n of the two-slot product measure that places a copy of D at each Boolean slot. For n = 0 it is the unit mass on the empty pool.

For every natural number n, kernel A from samples of n real-and-Boolean observations to real outputs, and fixed pool T of two real-and-Boolean observations at each index i < n, the joint law on selector-output pairs is the sum over Boolean-valued selectors s of the pushforward of A at the sample i ↦ T(i,s(i)) by the map t ↦ (s,t), multiplied by the uniform selector mass 1/2ⁿ. For n = 0 this sum has just the term for the empty selector and empty sample.

For every natural number n, kernel A from samples of n real-and-Boolean observations to real outputs, and measure D on real-and-Boolean observations, give the pools T the finite product measure with a copy of D in each of their two slots at each index i < n. For each fixed T, let Jₜ be the measure on selector-output pairs obtained by summing, over all Boolean-valued selectors s on the indices i < n, the measure A at the sample i ↦ T(i,s(i)) pushed forward by t ↦ (s,t) with weight 1/2ⁿ. The conditional information is the nonnegative integral over T of the Kullback–Leibler divergence from Jₜ to the product of the uniform selector law and the real-output marginal of Jₜ. The integral takes values in the extended nonnegative reals, and at n = 0 it uses the unique empty pool and selector.

For every real input x and threshold option, the predicted Boolean is false if the option is absent. If the option contains a real threshold a, the prediction is true exactly when a ≤ x, including at equality.

For every natural number n, sample z of n observations (xᵢ,yᵢ) with real inputs and Boolean labels, and threshold option t, the empirical loss is the sum over i < n of the real number 0 for a correct prediction and 1 for an incorrect prediction, divided by n in the reals. An absent threshold predicts false and a present real threshold a predicts true exactly for xᵢ ≥ a. For n = 0 the numerator is zero and real division by zero gives loss zero.

For every natural number n, kernel A from samples of n real-and-Boolean observations to real outputs, and sample z = ((xᵢ,yᵢ)) at the indices i < n, the expected loss is the real integral against the output measure A at z of the fraction of sample positions where the Boolean prediction ‘t ≤ xᵢ’ differs from yᵢ, with t ranging over real outputs. That fraction is the real count of mismatches divided by n, with division by zero giving zero for the empty sample. The real integral takes value zero if its integrand is nonintegrable.
