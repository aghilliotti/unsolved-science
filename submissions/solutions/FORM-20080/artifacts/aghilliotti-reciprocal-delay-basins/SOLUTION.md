# Basins for the two-delay reciprocal recurrence

Kulenović and Ladas, *Dynamics of Second Order Rational Difference Equations: With Open Problems and Conjectures*, printed p. 64, Open Problem 4.8.1, ask for all positive initial histories converging to a prescribed prime periodic solution of their Eq. (4.22). We give an exact parametrization of each basin, with a series and error bound that use only the initial history and coefficients. [Original, PDF p. 79](https://ndl.ethernet.edu.et/bitstream/123456789/42468/1/47.Mustafa%20R.S.%20Kulenovic%2C.pdf#page=79)

Put `s=k+1, t=l+1, d=gcd(s,t), a=s/d, b=t/d`, so that `1≤a<b` and `gcd(a,b)=1`. Normalize by `R=sqrt(A+B)`, `α=A/(A+B)` and `β=B/(A+B)`. For each class modulo `d` choose its last nonpositive index `j∈{1-d,…,0}`. Its normalized sequence `u_n=x_(j+dn)/R`, with history `1-b≤n≤0`, evolves independently by

    u_n = α/u_(n-a) + β/u_(n-b),  n≥1.

When `a,b` have opposite parities, every history converges to `x=R`. In particular no nonconstant periodic target exists. When both are odd, choose an arbitrary positive number `c_j` for each residue class. The periodic targets, with their phases fixed, are exactly

    Φ_(j+dn) = R c_j      if n is even,
    Φ_(j+dn) = R / c_j    if n is odd.

The targets have period dividing `2d`. This parametrization includes the equilibrium and may describe targets with a smaller fundamental period.

## Basin parametrization

For each class independently choose any normalized positive history `q_(1-b),…,q_0` with `q_0=1`. Compute transient values `y_i=q_i` for `i≤0`, and for `n≥1` let

    y_n = α y_(n-a) + β y_(n-b)                     if n is even,
    y_n = 1/(α/y_(n-a) + β/y_(n-b))                 if n is odd.

Define the function of the freely chosen initial data

    F(q) = [α Σ_(i=0)^(a-1) q_(-i) + β Σ_(i=0)^(b-1) q_(-i)
            − Σ_(n≥1 odd) αβ (y_(n-a)−y_(n-b))² /
                            (α y_(n-b) + β y_(n-a))]
           / (αa+βb).

It is positive. Scale the transformed history by `λ_j=c_j/F(q)`. Then every history in the basin and only those histories are obtained by setting

    x_(j+dn) = R λ_j q_n      if n is even,
    x_(j+dn) = R/(λ_j q_n)    if n is odd,

for `1-b≤n≤0`. All free choices are independent across classes. Thus a phase-specific basin is a continuous graph in these projective coordinates with one computed scale per class. If the target is meant up to cyclic shift, take the union of the finitely many phase-specific basins.

The series has the following explicit error estimate. Put `m=min_i q_i`, `M=max_i q_i`, `δ=min(α,β)m/M`, `h=2ab` and `η=1−δ^h`. If the series is cut at `n=N`, the truncated answer lies between the minimum and maximum of the current window `[N-b+1,N]` of the `y` sequence. Its error is at most

    (M−m) η^floor(N/h).

There is also a bound quadratic in the initial window diameter. The omitted sum after division by `αa+βb` is at most

    αβ (M−m)² h η^(2 floor(N/h)) / [ m(αa+βb)(1−η²) ].

Both bounds can be evaluated before summing the series. The actual current window gives a narrower bound whenever its diameter is smaller than the a priori estimate.

## Proof of convergence and the formula

We use the arithmetic and harmonic two-input means with weights `α,β`. Both send an interval `[m,M]⊂(0,∞)` into itself. On that interval either output is a convex combination of its two inputs with both weights at least `δ=min(α,β)m/M`. For the harmonic mean at inputs `v,w`, the convex weights on `v,w` are respectively `α w/(αw+βv)` and `β v/(αw+βv)`.

We first give the finite influence bound. For every integer `n≥(2a−1)b`, there are nonnegative expressions `n=ea+fb` with both values of `e+f` modulo two when `a,b` have opposite parity. Choose `f_0∈[0,a−1]` with `f_0 b≡n (mod a)` and compare `f=f_0` and `f=f_0+a`. The two remainders `e=(n−fb)/a` are nonnegative, and the path lengths in delay steps differ by `a−b`. Even without the parity assumption the first expression is available. For any window whose last index is `N`, every index in the window with last index `N+h` is at relative distance between `(2a−1)b+1` and `h`. Each representation is a path to the last index of the old window using delays `a,b`. Its intermediate indices are strictly above `N`, so all steps are genuine updates. A path has at most `h` steps. Repeated substitution therefore puts weight at least `δ^h` on the common ancestor at index `N`; the remaining weights are nonnegative and sum to at most `1−δ^h`.

If `a,b` are odd, set `y_n=u_n` for even `n` and `y_n=1/u_n` for odd `n`. Direct substitution gives the two mean updates above. Their window extrema are monotone, with minimum nondecreasing and maximum nonincreasing. One block of `h` updates reduces their diameter by a factor at most `η`: remove the common contribution `δ^h y_N` from each new coordinate, and the remaining convex mass lies between `(1−δ^h)` times the old minimum and maximum. Hence all `y_n` tend to one positive limit.

If `a,b` have opposite parity, use two simultaneous variables at each index, `v_n^+=u_n` and `v_n^-=1/u_n`. The first is computed by the arithmetic mean of the two minus-channel predecessors and the second by the harmonic mean of the two plus-channel predecessors. Start with the minimum and maximum across both channels. Each step along a path exchanges the channel. Since both parities of path length are available, all new coordinates of both channels share the same `v_N^+` ancestor in the previous window. The same block contraction gives a common positive limit. The two channel values are mutual reciprocals, hence the limit is 1.

An odd-delay trajectory follows the stated long-run pattern on each class. Such patterns satisfy the original recurrence exactly. Conversely a periodic sequence that tends to one of these patterns must already equal it: their difference is periodic with period the least common multiple of their periods, and a periodic sequence tending to zero is zero. This proves the target classification.

For the series, let

    P_N = α Σ_(i=0)^(a-1) y_(N-i) + β Σ_(i=0)^(b-1) y_(N-i).

A telescoping subtraction gives `P_N−P_(N-1)=y_N−α y_(N-a)−β y_(N-b)`. This vanishes for even updates. For odd updates it is the negative term displayed in the series, by bringing the arithmetic-minus-harmonic difference to a common denominator. The mean-normalized `P_N/(αa+βb)` tends to the common limit and lies between the current extrema. Its error is therefore at most the diameter bound. Squaring that bound and summing at most `h` terms per block yields the second certificate, because at step `n` the predecessors lie in the window ending at `n−1` and the defect denominator is at least `m`.

Thus the limit is precisely `F`. Homogeneity of both means gives `F(λq)=λF(q)`. For any transformed history there is a unique decomposition `λq` with `q_0=1`. It tends to the prescribed orbit on this class exactly when `λF(q)=c_j`, which proves the claimed complete parametrization. All the finite approximants for `F` are continuous in the initial data. The uniform error bound on each positive compact box gives continuity of `F` there, proving the claimed continuity of the graph.

## Relation to Conjecture 4.8.1

The neighboring conjecture asks for the period information given by the characteristic roots. In the original delay indices, a root of modulus at least one must have modulus one and satisfy `λ^s=λ^t=−1`. Indeed, after division by the appropriate power of `λ` the characteristic equation reads `α λ^(−s)+β λ^(−t)=−1`, and both triangle inequalities must be equalities. This unit-root condition is equivalent to both reduced delays being odd, and then the unit roots are precisely the solutions of `λ^d=−1`. They determine the maximal possible asymptotic period, as witnessed by taking one `c_j≠1` and all other `c_j=1`. The basin formula determines the actual period for each initial history. If the sentence in the conjecture is read as asking that the actual prime period depend only on the polynomial, it fails already because the same polynomial permits both the equilibrium history and a maximal-period history. The main result above answers the separate Open Problem 4.8.1.

## Earlier convergence theorems

Stević's 2007 paper treats higher-order monotone updates with a diagonal involution and gives a related parity dichotomy in Theorem 2.4. Its Theorem B, credited to Stević's 2002 *A global convergence result with applications to periodic solutions*, gives two-period convergence for the odd-delay case with first delay one when applied to the reciprocal update. Stević's 2002 reciprocal-power sum paper treats positive coefficients at all consecutive lags. These results supply qualitative convergence in overlapping regimes. The basin formula above identifies the actual limit and phase for arbitrary sparse two-delay histories and gives an explicit convergent error certificate. Berg's seven solutions to other conjectures from the book do not include Open Problem 4.8.1. [Stević 2007](https://doi.org/10.1155/2007/13737) · [Stević's reciprocal-power sums](https://doi.org/10.1080/10236190290032507) · [Berg 2002](https://doi.org/10.4171/ZAA/1127)

## Reproduction

Run `python3 verify.py` to replay 1,290 finite coprime-delay windows, 720 exact rational recurrence and series identities, and six exact rational interval trajectories. `ReciprocalBasin.lean` checks the finite influence estimate and block contraction, both normalized coprime recurrence limits, the series for the odd-delay limit, and the phase and scale identities. The manuscript supplies the original-coefficient residue decomposition, the error-bound formulas in terms of the initial extrema, the full target classification, and the resulting parametrization over all residue classes.
