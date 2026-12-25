# Certified enclosure of the honeycomb monomer-dimer entropy

**Result.** `run.py` proves

    0.58170036637956955506 <= h_hc <= 0.58170036637956956678

(width 1.2e-17). The best proved bounds listed on the problem page are 0.58170036482 <= h_hc <= 0.58170036794
(Abért, Csikvári and Hubai 2015), so both ends improve, and the interval is about 10^8 times narrower. It
contains the numerical estimate 0.581700366379569 of Li, Liu and Wang (2026). The exact value stays open.

The program runs in about 50 seconds on one core with less than 0.5 GB of memory. It uses Python 3.12, NumPy
and the standard library (`fractions`). No floating-point number enters a bound: floats only produce a test
vector, and every inequality is then checked in exact integer and rational arithmetic.

## Notation

`H(m,n)` is the brick-wall graph of the problem: rows i = 1..m, columns j = 1..n, horizontal edges
(i,j)-(i,j+1), and rungs (i,j)-(i+1,j) when i+j is even. `M(m,n)` is its number of matchings.
`h = lim_{m,n->inf} ln M(m,n)/(mn)` is a joint limit; the problem states that it exists. (It also follows from
the standard argument: stacking strips whose heights are even gives M(m1+m2,n) >= M(m1,n)M(m2,n), deleting one
rung layer gives M(m1+m2,n) <= 2^n M(m1,n)M(m2,n), and the same holds in the other direction.)

**Column transfer.** A state s is a subset of the rows: the rows whose edge to the next column is used.
For column j let P_j be its rung pairs {i,i+1} with i+j even. Define

    T_j[s,t] = [s ∩ t = ∅] · ∏_{{a,b} ∈ P_j} (2 if a,b ∉ s ∪ t, else 1).

This is the number of ways to complete column j when s comes in and t goes out: each uncovered vertex is left
unmatched, or it takes its rung if the partner is also uncovered. Then M(m,n) = e_∅ᵀ T_1 T_2 ⋯ T_n e_∅. Only
two matrices occur, T_odd and T_even, and P = T_odd T_even is entrywise positive, since
P[s,t] >= T_odd[s,∅] T_even[∅,t] >= 1. Perron's theorem therefore gives
lim_n (1/n) ln M(m,n) = ln μ_m with μ_m = ρ(T_odd T_even)^{1/2}.

The **cylinder** Cyl(M,n), for M even, takes the rows mod M: there are also rungs (M,j)-(1,j) for even j. Its
count Z(M,n) has the same transfer form, and lim_n (1/n) ln Z(M,n) = ln ν_M with ν_M = ρ(T°_odd T°_even)^{1/2}.

**Row transfer.** Fix n. Let 𝒜 be the set of subsets of the odd columns and ℬ the set of subsets of the even
columns. Let f(S) be the number of matchings of the path 1-2-…-n with the vertices of S deleted. Put
F[a,b] = f(a ∪ b) for a ∈ 𝒜 and b ∈ ℬ, and u[a] = f(a).

The rungs between rows i and i+1 sit in the columns of the parity of i. So two rung layers never meet at a
vertex, and a matching is the same as two independent choices:

- a set R_i of rungs for each layer;
- in each row, a matching of the path that avoids R_{i-1} ∪ R_i.

Hence, for even m,

    M(m,n) = Σ_{R_1..R_{m-1}} ∏_{i=1}^m f(R_{i-1} ∪ R_i) = uᵀ A^{(m-2)/2} u,   with A = A_n = F Fᵀ,

and, for even M, Z(M,n) = tr(A^{M/2}). A is symmetric and positive semidefinite. Its entries and those of u are
all at least 1, since f >= 1 counts the empty matching.

## The two theorems

**Lemma.** b_n := lim_{m even} ln M(m,n)/(mn) exists, equals ln ρ(A_n)/(2n), and b_n → h.

*Proof.* A_n and u are positive, so uᵀ A^k u / ρ(A_n)^k tends to a positive constant (Perron). That gives the
value of b_n. Then b_n → h because the joint limit exists: given ε, there is N with
|ln M(m,n)/(mn) − h| < ε for all m,n >= N. Fix n >= N and let m → ∞. ∎

**Theorem A (lower bound).** For even m >= 2 and p >= 1, h >= (ln μ_{m+2p} − ln μ_m)/(2p).

*Proof.* Write A = Σ_l θ_l e_l e_lᵀ with θ_l >= 0. For k >= 0,
uᵀ A^{k+p} u = Σ_l θ_l^{k+p} (e_l·u)² <= ρ(A)^p uᵀ A^k u. With k = (m−2)/2 this gives
M(m+2p,n) <= ρ(A_n)^p M(m,n). Hence

    (1/n) ln M(m+2p,n) <= 2p·b_n + (1/n) ln M(m,n).

Let n → ∞ and use the Lemma: ln μ_{m+2p} <= 2p·h + ln μ_m. ∎

**Theorem B (upper bound).** For even M >= 4, h <= ln(ν_M)/M.

*Proof.* All eigenvalues of A are >= 0, so ρ(A_n)^{M/2} <= tr(A_n^{M/2}) = Z(M,n). Since ln ρ(A_n) = 2n·b_n,
this reads M·b_n <= (1/n) ln Z(M,n). Let n → ∞. ∎

This is the transfer-matrix method of Friedland and Peled for the square lattice (Adv. Appl. Math. 34 (2005)
486–522; see also Calkin and Wilf, SIAM J. Discrete Math. 11 (1998) 54–60). On the honeycomb lattice it needs
a symmetric transfer matrix. Here it comes from the row direction: the layers alternate between odd and even
columns, so two rows give F Fᵀ.

## What the program computes

`run.py` uses Theorem A with m = 18, p = 1:

    h >= (ln ρ_free(20) − ln ρ_free(18))/4

and Theorem B with M = 18:

    h <= ln ρ_cyl(18)/36

Here ρ_free(m) = ρ(T_odd T_even) for the strip of m rows, and ρ_cyl(M) is the same for the cylinder.

1. **Spectral radii (Collatz–Wielandt).** For Q >= 0 and x > 0,
   min_i (Qx)_i/x_i <= ρ(Q) <= max_i (Qx)_i/x_i. The program uses Q = (T_odd T_even)ᵀ, which has the same
   spectral radius.
   - Q is applied as a tensor product of one 4×4 factor per rung pair and one 2×2 factor per unpaired row;
     it is never formed.
   - x is built from a float power iteration: entries rounded to positive integers at scale 2^60, then 8 more
     power steps in exact integer arithmetic.
   - Qx and the ratios are computed exactly, with Python integers and `Fraction`. Any positive x gives valid
     bounds; the iteration only makes them tight.
   - The resulting enclosures have relative width below 10^-24.
2. **Logarithms.** For rational q >= 1:
   - write q = 2^k y with 1 <= y < 2, and round y outward to a multiple of 2^-256 (ln is increasing);
   - use ln q = k ln 2 + 2 atanh z with z = (y−1)/(y+1) ∈ [0, 1/3], and ln 2 = 2 atanh(1/3);
   - for 0 <= z <= 1/3, the partial sum S_N of Σ z^{2j+1}/(2j+1) satisfies
     S_N <= atanh z <= S_N + z^{2N+1}/((2N+1)(1−z²));
   - with N = 45 the enclosures have width below 10^-40. Everything is exact rational arithmetic.
3. **Combination and output.** The program combines the enclosures with the outward choice at every step: the
   lower bound of ρ_free(20), the upper bounds of ρ_free(18) and ρ_cyl(18), and lower or upper logarithms as
   needed. It then rounds the two ends outward to 20 decimals. The last line printed is the interval.

**Error budget.** Rounding contributes below 10^-24, from Collatz–Wielandt and the logarithms. The width
1.2e-17 is the truncation of the two theorems at these strip sizes. Both sides converge geometrically: the
upper bound of Theorem B is 2.6e-13 above the estimate at M = 12 and about 4e-15 at M = 14. A larger M_LOW or M_CYL
tightens the interval further, at about 4 times the cost per 2 rows.

**Self-checks.** These are sanity checks of the encodings, not part of the proof. Before the computation,
`run.py` checks against brute-force matching counts:

- the values M(1,2)=2, M(2,3)=18, M(2,5)=148 and M(4,4)=2679 given on the problem page;
- the column-transfer formula for strips (m <= 6, n <= 6) and cylinders (M = 4, 6, n <= 5);
- the row formulas uᵀA^{(m−2)/2}u and tr(A^{M/2});
- every entry of the tensor-product application against the definition of T_j.

## Files

- `run.py`: the program. Its last line is `{"interval": [lo, hi]}`; progress goes to stderr.
- `claim.json`: the claimed interval [0.58170036637956955, 0.58170036637956957], which contains the printed one.
