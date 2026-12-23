# Multiscale rigidity and congruence transfer for integer parts of rational powers

This Lean 4 project studies how polynomial congruences between integer parts of rational powers constrain their rounding errors. The formalization is partial. The two inputs still needed for the forward implication are stated in [Reduction.lean](FloorRigidity/Reduction.lean).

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

## Results checked without Diophantine inputs

- The right-to-left implication holds for every $m$ and all multipliers. For integers $N$, membership in $P\mathbb Z[1/b]$ means $P\mid b^kN$ for some $k\ge0$. When $P$ and $b$ are coprime this is exactly integer divisibility.
- The identity $\Delta_2=d\Delta_1+c$ with integer $c,d$ implies $b^{8m}\mid 9^8P$. In particular, for $A<b^8$ the identity is impossible for **all** integer pairs once $m$ is large enough. This concerns equality of errors. A bound on solutions of the original congruence still needs the forward implication.
- For given scale coordinates $\rho_j\ge0$ and integers $w_j$ with $n(N)/N\to\sum_j w_j\rho_j$, the exponent $n(N)-\sum_j w_j\lfloor N\rho_j\rfloor$ is $o(N)$. The corresponding power of $A$ has logarithmic height $o(N)$.

[Certificate.lean](FloorRigidity/Certificate.lean) gives standalone statements of the localization and denominator implications using mathlib definitions. The proofs of the remaining results are in the namespace `FloorRigidity`.

## Conditional results

| Declaration | Scope |
|---|---|
| `transfers_of_inputs` | Uniform transfer given `CoefficientReduction` and `IndependentExclusion` |
| `three_stage` | The three-stage bound given transfer for just the list $(Y_2,Y_1,1)$ |
| `three_stage_of_inputs` | The bound given both inputs with $J=2$ and three original forms |

The three-stage bound says that $P\mid Y_2-dY_1-c$ in the integers implies $\max(1,|c|)\max(1,|d|)>P^{1-\epsilon}$ for all sufficiently large $m$. Transfer applied to $(0,0,N)$ excludes short positive integers $N$ in the localized ideal. The denominator implication would produce such an integer $N=9^8P/b^m$ from any exact error identity at sufficiently large $m$.

The first input expresses the moving vector on an infinite subset in terms of independent sequences, with a common denominator and numerators polynomial in the errors. The second forces a polynomial congruence with those independent coefficients to be termwise divisible by the variable $Y_0$. Independence here concerns recurring relations along a sequence. The fixed-scale nonvanishing target `FixedNonvanishing` in [ScaleBasis.lean](FloorRigidity/ScaleBasis.lean) is a definition. Its proof, the general independence theorem and the gcd estimate remain outside the Lean results.

## Reproduction

Use Git and elan with the checked-in Lean 4.36.0 toolchain and Lake manifest. The mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a fresh checkout run

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Boundary.lean
lake env lean checks/Verify.lean
```

The audit prints types, definitions of the hypotheses, and 24 axiom lists. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The two Diophantine inputs are explicit parameters, so inspect the types as well as the axiom lists.

The boundary tests include $X=13/2$. At this point $2\Delta_1+1=0$, yet $2Y_1+1=549$ is divisible by $6$ only after localization at $2$. The tests also check zero multipliers and compute floors for powers of $3/2$ by integer division.
