# Multiscale rigidity and congruence transfer for integer parts of rational powers

[Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

Lean 4 companion to the preprint by YURI ODAGIRI. The main theorem `FloorRigidity.transfer` and the three-stage bound `FloorRigidity.Base.three_stage` in [FloorRigidity.lean](FloorRigidity.lean) have no unproved Diophantine hypotheses.

Let $A=a/b$ with coprime integers $a>b>1$. Fix distinct positive integers $w_j$ with $w_0=1$. For a positive integer $m$ put

$$
X=A^m,\quad Y_j=\lfloor X^{w_j}\rfloor,\quad P=Y_0,\quad
\theta=X-P,\quad \Delta_j=Y_j-X^{w_j}+\theta^{w_j}.
$$

In particular $\Delta_0=0$. For fixed integer polynomials $F_i$ in $X,Y_0,\ldots,Y_J$ and integer multipliers $u_i$, write $f=\sum_i u_iF_i$. The transfer statement is

$$
f(X,Y_0,\ldots,Y_J)\in P\mathbb Z[1/b]
\quad\Longleftrightarrow\quad
f(\theta,0,\Delta_1,\ldots,\Delta_J)=0\text{ in }\mathbb Q.
$$

For each fixed $\epsilon>0$ the threshold for $m$ works simultaneously for every vector with $\prod_i\max(1,|u_i|)\le P^{1-\epsilon}$. No primality assumptions enter.

## Unconditional results

- The right-to-left implication holds for every $m$ and all multipliers. For integers $N$, membership in $P\mathbb Z[1/b]$ means $P\mid b^kN$ for some $k\ge0$. When $P$ and $b$ are coprime this is exactly integer divisibility.
- For weights $(1,3,9)$, the identity $\Delta_2=d\Delta_1+c$ with integer $c,d$ implies $b^{8m}\mid 9^8P$. The elementary proof excludes the identity for $A<b^8$. The two-dimensional Subspace Theorem extends the exclusion to **every** allowed base and all integer pairs once $m$ is large enough (`eventual_error_gap_all`). This concerns equality of errors. The proof of the congruence bound also uses the forward implication.
- For given scale coordinates $\rho_j\ge0$ and integers $w_j$ with $n(N)/N\to\sum_j w_j\rho_j$, the exponent $n(N)-\sum_j w_j\lfloor N\rho_j\rfloor$ is $o(N)$. The corresponding power of $A$ has logarithmic height $o(N)$.
- [Adelic.lean](FloorRigidity/Adelic.lean) proves the change-of-basis estimate for rational points with finitely many places, including dimension one, common denominators and common divisors.
- `Base.scaleBoxes` in [Separation.lean](FloorRigidity/Separation.lean) proves independence of monomials of normalized floors over independent sequences of small height times inverse powers with distinct limiting rates. The proof takes germs along an arbitrary ultrafilter tending to infinity. It uses rational binomial translation and induction on degree.
- `Base.fixedNonvanishing` covers nonzero rational polynomials in $X$ and the floors of $X^{d_j}$ with uniformly bounded degree, coefficient logarithmic heights $o(m)$ and distinct positive integers $d_j$. `Base.localBox_lower` gives lower bounds for linear combinations at any fixed place.
- `Base.logPart_P` bounds the loss in $\log P$ from removing the prime factors in any fixed finite set containing the primes of $ab$. `Base.transfer_constant` proves transfer for the constant polynomial $1$.

[Certificate.lean](FloorRigidity/Certificate.lean) gives standalone statements of the localization and denominator implications using mathlib definitions. The proofs of the remaining results are in the namespace `FloorRigidity`.

## From independence to transfer

[GeneralEvaluation.lean](FloorRigidity/GeneralEvaluation.lean) proves eventual nonvanishing for moving polynomials in floors at distinct positive limiting rates and shows that a fixed prime contributes $o(m)$ to the valuation of an integer polynomial value. [MixedGrowth.lean](FloorRigidity/MixedGrowth.lean) proves the archimedean estimate for polynomials involving $X$, with the $X$-degree computed after changing to error coordinates.

- [`Base.coefficientReduction`](FloorRigidity/RelationsEstimate.lean) expresses the multipliers on an infinite subset in terms of independent sequences, using a common denominator and numerators polynomial in the errors.
- [`independentExclusion`](FloorRigidity/Independent.lean) forces every polynomial in a congruence with independent multipliers to be divisible by the variable $Y_0$.
- [`transfer`](FloorRigidity.lean) combines these steps. For weights $(1,3,9)$, `Base.three_stage` proves that $P\mid Y_2-dY_1-c$ in the integers implies $\max(1,|c|)\max(1,|d|)>P^{1-\epsilon}$ for all sufficiently large $m$.

## Independent scales and common divisors

[AlgebraicSeparation.lean](FloorRigidity/AlgebraicSeparation.lean) proves Theorem 2.2. Let $m_j(N)/N\to\rho_j$ with rationally independent positive limits, and $n_i(N)/N\to\lambda_i$ with distinct positive limits. The theorem `AlgebraicSeparation.ratios` gives joint algebraic independence of $A^{-m_j}$ and $\lfloor A^{n_i}\rfloor/A^{n_i}$ over the full field of rational germs of logarithmic height $o(N)$. The two sets of rates may be unrelated. The theorem `AlgebraicSeparation.arbitrary_scales` proves the result for unnormalized floors with the same freedom. Its proof chooses auxiliary rates spanning both lists and descends to the prescribed inverse powers. The intermediate substitution `AlgebraicSeparation.floors` applies when the rates of the floors are integer combinations of those of the inverse powers. The declarations `chosen_scales` and `exists_scales` handle a specified choice of basis and its construction.

[CommonDivisors.lean](FloorRigidity/CommonDivisors.lean) proves Theorem 3.2 as `General.gcd_tendsto`. If $F_m,G_m$ are nonzero integer polynomials of uniformly bounded total degree, coprime over $\mathbb Q$ at every index, with coefficient heights $o(m)$, then for $T_i=\lfloor A^{n_i(m)}\rfloor$,

$$
\log\gcd(F_m(T),G_m(T))=o(m).
$$

The argument allows both constant terms to vanish.

## Reproduction

Use Git and elan with the checked-in Lean 4.35.0-rc3 toolchain and Lake manifest. The mathlib revision is `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. The formalized Subspace Theorem comes from [Ralf Stephan's Subspace-Theorems at e345643](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc). In a fresh checkout run

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Boundary.lean
lake env lean checks/Verify.lean
```

The audit prints types, definitions of the hypotheses, and axiom lists for 71 declarations. Inspect `FloorCertificate.transfer` and `FloorCertificate.three_stage` in the [root module](FloorRigidity.lean) for statements written entirely in the vocabulary of Lean and mathlib. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The boundary tests instantiate the general theorem at weights $(1,5,2)$.

The boundary tests include $X=13/2$. At this point $2\Delta_1+1=0$, yet $2Y_1+1=549$ is divisible by $6$ only after localization at $2$. The tests also check zero multipliers and compute floors for powers of $3/2$ by integer division.

## Independent statement

[TransferReview/Challenge.lean](TransferReview/Challenge.lean) states the transfer equivalence using only mathlib. The weights include $w_0=1$, and the congruence is expressed by clearing a power of $b$. This module contains one intentional proof placeholder. The [proof](FloorRigidity.lean) is independent of it. The [Comparator configuration](comparator.json) compares `FloorCertificate.transfer` and restricts the proof to the three axioms above.

After the build, run the optional comparison on Linux with bubblewrap.

```sh
lake build TransferReview.Challenge FloorRigidity
lake comparator
```

## Publication and license

The [paper](https://doi.org/10.5281/zenodo.25584540) and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code in this repository is licensed under [Apache-2.0](LICENSE). Dependencies retain their own licenses.
