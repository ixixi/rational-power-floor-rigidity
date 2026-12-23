# Multiscale rigidity and congruence transfer for integer parts of rational powers

This Lean 4 project studies how polynomial congruences between integer parts of rational powers constrain their rounding errors. The formalization is partial. See [Reduction.lean](FloorRigidity/Reduction.lean) for the two steps in the forward implication.

Let $A=a/b$ with coprime integers $a>b>1$. For a positive integer $m$ put

$$
X=A^m,\quad Y_j=\lfloor X^{3^j}\rfloor,\quad P=Y_0,\quad
\theta=X-P,\quad \Delta_j=Y_j-X^{3^j}+\theta^{3^j}.
$$

In particular $\Delta_0=0$. For fixed integer polynomials $F_i$ in $X,Y_0,\ldots,Y_J$ and integer multipliers $u_i$, write $f=\sum_i u_iF_i$. The transfer statement is

$$
f(X,Y_0,\ldots,Y_J)\in P\mathbb Z[1/b]
\quad\Longleftrightarrow\quad
f(\theta,0,\Delta_1,\ldots,\Delta_J)=0\text{ in }\mathbb Q.
$$

For each fixed $\epsilon>0$ the threshold for $m$ must work simultaneously for every vector with $\prod_i\max(1,|u_i|)\le P^{1-\epsilon}$. No primality assumptions enter.

## Unconditional results

- The right-to-left implication holds for every $m$ and all multipliers. For integers $N$, membership in $P\mathbb Z[1/b]$ means $P\mid b^kN$ for some $k\ge0$. When $P$ and $b$ are coprime this is exactly integer divisibility.
- The identity $\Delta_2=d\Delta_1+c$ with integer $c,d$ implies $b^{8m}\mid 9^8P$. The elementary proof excludes the identity for $A<b^8$. The two-dimensional Subspace Theorem extends the exclusion to **every** allowed base and all integer pairs once $m$ is large enough (`eventual_error_gap_all`). This concerns equality of errors. A bound on solutions of the original congruence still needs the forward implication.
- For given scale coordinates $\rho_j\ge0$ and integers $w_j$ with $n(N)/N\to\sum_j w_j\rho_j$, the exponent $n(N)-\sum_j w_j\lfloor N\rho_j\rfloor$ is $o(N)$. The corresponding power of $A$ has logarithmic height $o(N)$.
- [Adelic.lean](FloorRigidity/Adelic.lean) proves the change-of-basis estimate for rational points with finitely many places, including dimension one, common denominators and common divisors.
- `Base.scaleBoxes` in [Separation.lean](FloorRigidity/Separation.lean) proves independence of monomials of normalized floors over independent sequences of small height times inverse powers with distinct limiting rates. The proof takes germs along an arbitrary ultrafilter tending to infinity. It uses rational binomial translation and induction on degree.
- `Base.fixedNonvanishing` covers nonzero rational polynomials in $X$ and the floors of $X^{d_j}$ with uniformly bounded degree, coefficient logarithmic heights $o(m)$ and distinct positive integers $d_j$. `Base.localBox_lower` gives lower bounds for linear combinations at any fixed place.
- `Base.logPart_P` bounds the loss in $\log P$ from removing the prime factors in any fixed finite set containing the primes of $ab$. `Base.transfer_constant` proves transfer for the constant polynomial $1$.

[Certificate.lean](FloorRigidity/Certificate.lean) gives standalone statements of the localization and denominator implications using mathlib definitions. The proofs of the remaining results are in the namespace `FloorRigidity`.

## Conditional results

| Declaration | Scope |
|---|---|
| `transfers_of_inputs` | Uniform transfer given `CoefficientReduction` and `IndependentExclusion` |
| `transfers_of_weights` | Uniform transfer given `RelationWeightEstimate` and `IndependentExclusion` |
| `three_stage` | The three-stage bound given transfer for just the list $(Y_2,Y_1,1)$ |
| `three_stage_of_inputs` | The bound given both inputs with $J=2$ and three original forms |

The three-stage bound says that $P\mid Y_2-dY_1-c$ in the integers implies $\max(1,|c|)\max(1,|d|)>P^{1-\epsilon}$ for all sufficiently large $m$. Transfer applied to $(0,0,N)$ excludes short positive integers $N$ in the localized ideal. The denominator implication would produce such an integer $N=9^8P/b^m$ from any exact error identity at sufficiently large $m$.

The first input expresses the moving vector on an infinite subset in terms of independent sequences, with a common denominator and numerators polynomial in the errors. The second forces a polynomial congruence with those independent coefficients to be termwise divisible by the variable $Y_0$. Independence here concerns recurring relations along a sequence. The algebra of primitive relations and the reduction to a lower bound on quotient weights are in [Relations.lean](FloorRigidity/Relations.lean) and [RelationsWeights.lean](FloorRigidity/RelationsWeights.lean). The quotient estimate, exclusion for independent multipliers and the general gcd estimate remain open in this formalization.

## Reproduction

Use Git and elan with the checked-in Lean 4.35.0-rc3 toolchain and Lake manifest. The mathlib revision is `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. The formalized Subspace Theorem comes from [Ralf Stephan's Subspace-Theorems at e345643](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc). In a fresh checkout run

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Boundary.lean
lake env lean checks/Verify.lean
```

The audit prints types, definitions of the hypotheses, and axiom lists. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The two Diophantine inputs are explicit parameters, so inspect the types as well as the axiom lists.

The boundary tests include $X=13/2$. At this point $2\Delta_1+1=0$, yet $2Y_1+1=549$ is divisible by $6$ only after localization at $2$. The tests also check zero multipliers and compute floors for powers of $3/2$ by integer division.
