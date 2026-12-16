# Exact separation and sharp disturbance thresholds for Padovan prefixes

How far apart are two readings in the complex plane when their real coordinates differ by at most $H$? For the plastic substitution, the minimum distance is constant between consecutive powers of the plastic number. Only two opposite vectors attain it. For $H\ge1$ the same distance is attained between prefixes of the actual substitution word.

This determines how much error can enter at every iteration while preserving a unique nearest reading. The critical error changes in steps as the comparison window widens. The finite and infinite horizon tests differ at equality.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Prior work and credits](ORIGINS.md) · [Definition guide](MATHLIB_DEFINITIONS.md) · [Checks](BUILD.txt)

## Why the exact minimum matters

Write $r$ for the plastic number, $z$ for either nonreal root of the same cubic $X^3-X-1$, and $a=|z|=r^{-1/2}$. For $p=(p_0,p_1,p_2)\in\mathbb Z^3$, put $p(t)=p_0+p_1t+p_2t^2$. The integer norm inequality gives $|p(z)|\ge H^{-1/2}$ for a nonzero displacement with $|p(r)|\le H$.

At $H=2$ this lower bound is approximately $0.70711$. The actual minimum is $r^{-1}\approx0.75488$. A per-step disturbance of $0.048$ lies above the sufficient limit obtained from the continuous bound and below the exact threshold, approximately $0.049506$. At $H=r^3=2.324717\ldots$ a new competitor becomes eligible and the threshold falls to approximately $0.043013$. The same disturbance can then cause a strict error.

Two points make this a question for researchers in the geometry of numbers and symbolic dynamics. The field norm alone leaves the intervening widths undetermined. Also, a closest vector in an ambient lattice can be absent from a restricted set of prefix differences. The signed unit classification and the explicit substitution factors settle both issues for this cubic.

## Related results

[Alexander’s earlier Padovan formalization](https://github.com/stalex444/chiral-padovan-histories/tree/14711e6cffdc74669d15f808d4aec8cbb373d71f) gives a norm bound and explicit witnesses at every third power from the initial prefix. Here we classify the two shortest displacements for every width and allow two prefix endpoints. [Baake and Grimm](https://arxiv.org/abs/1904.08285) use the same substitution for diffraction. [Hejda and Pelantová, Theorem 1.2](https://arxiv.org/abs/1312.0653) obtain an exact distance law for a complex Tribonacci digit spectrum. We study the plastic cubic with a closed real displacement cutoff, then determine sharp error tolerances for the resulting prefix comparisons. The geometric sum for a rotating contraction is elementary. The main arithmetic question is which vectors can attain the obstruction. No priority claim is made.

## Reading rule

The reference is subtracted first. The window bounds **displacement from that reference**, so the allowed nonzero competitors satisfy $|p(r)|\le H$. If the complex error is $x$, the reference wins exactly when $|x|<|x-p(z)|$ for every competitor. A tie counts as failure. In prefix comparisons the displacement is the difference of two prefix sums. We test both orders and all pairs, including pairs with a nonempty first prefix.

An error path $w:\mathbb N\to\mathbb C$ satisfies

$$
|w_{n+1}-zw_n|\le\varepsilon,\qquad \varepsilon\ge0 .
$$

This is the error recurrence relative to a reference following multiplication by $z$. Every sequence of disturbances in the closed disk is allowed. The comparison set is fixed at each test. There is no distribution of errors, random choice of prefix, or assumption that the error path itself is a word. All guarantees are universal over permitted paths. Failure above a threshold means that a bad path exists.

## Six compared theorems

All names below belong to `PadovanStability`. In statements 2–4 take $H>0$ and $k\in\mathbb Z$ with $r^k\le H<r^{k+1}$. Put $D=a^k$ and $R=D/2$.

1. **`scales`.** A real root and a nonreal root exist. Every such choice satisfies $r>1$ and $0<a=r^{-1/2}<1$. Every positive width belongs to an interval of the indicated form.
2. **`nearest`.** The least modulus of a nonzero eligible lattice displacement is $D$. The set of complex displacements of that modulus is exactly $\{z^k,-z^k\}$. The lower window endpoint is included, the upper one excluded. The assertion covers negative $k$.
3. **`finite_horizon`.** From $w_0=0$, every path decodes correctly at all times $0\le n\le N$ exactly when
   $$\varepsilon\sum_{i=0}^{N-1} a^i<R.$$
   This includes $N=0$ with an empty sum. At equality a disturbance can reach a bisector.
4. **`infinite_horizon`.** From every start $|w_0|<R$, every path decodes correctly at every finite time exactly when
   $$\varepsilon\le(1-a)R.$$
   For a strictly larger bound, there is a path from zero and a finite time at which a competitor with complex coordinate $z^k$ is strictly closer.
5. **`prefix_attainment`.** Let $S$ send $a,b,c$ to $b,c,ab$, respectively. Here the letter $a$ is distinct from the real contraction factor above. Put $U_j=S^{3j}(a)$. Give the letters weights $1,t,t^2$ and write $V_t$ for the sum of letter weights. For every natural $k$, two fixed words $u,v$ are prefixes of every stage $U_j$ with $j\ge\lfloor k/3\rfloor+2$ and satisfy
   $$V_r(v)-V_r(u)=r^k,\qquad V_z(v)-V_z(u)=z^k.$$
   The stage bound is sufficient. No minimality of that stage is claimed.
6. **`prefix_thresholds`.** For $k\ge0$ and $r^k\le H<r^{k+1}$, both equivalences in 3 and 4 hold with the comparison restricted to prefix pairs. The strict failure in 4 is witnessed by one pair present in every stage from $\lfloor k/3\rfloor+2$ on. This covers all $H\ge1$. For $H<1$ distinct prefixes have real separation at least one, so the prefix comparison has no competitors.

The actual formulation in 5 and 6 uses nested finite stages. A prefix of any stage persists in all later stages. Their lengths grow without bound, so quantifying over pairs in a common stage is equivalent to quantifying over pairs of finite prefixes of their limit. Neither statement asserts simultaneous attainment for every fixed starting prefix.

## Proof account

### A short exclusion argument

The cubic is irreducible modulo two. Thus each nonzero triple has nonzero field norm and

$$
1\le |p(r)|\,|p(z)|^2.
$$

The same inequality applies to differences. Consequently, two distinct labels of transverse modulus at most one have real separation at least $1/4$. This elementary estimate is the step that excludes extra minimizers.

Normalize a putative competitor by multiplying by $r^{-k}$ in the ring. The inverse is integral because $r^{-1}=r^2-1$. After changing sign, the normalized real coordinate $x$ is positive and less than $r$. If the normalized complex modulus is at most one, the norm inequality forces $x\ge1$. Both endpoint labels $1$ and $r$ have complex modulus at most one. If $1<x<r$, the separation estimate gives $x-1\ge1/4$ and $r-x\ge1/4$. This contradicts $r<3/2$. At $x=1$, injectivity identifies the entire label. Rescaling gives exactly the signed unit vectors. Both are eligible. See [Gap.lean](Padovan/Gap.lean).

### Why the inequalities differ

With exact start, the triangle inequality bounds the error at tick $N$ by the geometric sum in 3. The bound grows monotonically. For a chosen final tick rotate each input so its contribution at that tick points toward $z^k$. For example put $u=z/a$ and
$$
w_n=\left(\varepsilon\sum_{i=0}^{n-1}a^i\right)u^n u^{-N}u^k.
$$
Each input has modulus $\varepsilon$. At tick $N$ the distance to $z^k$ is the absolute difference of the two radii. Reaching the midpoint is already enough to defeat strict decoding.

For the infinite horizon, $aR+\varepsilon\le R$ preserves the **open** disk because $a>0$. When this inequality fails, the limiting maximal radius $\varepsilon/(1-a)$ exceeds $R$. Consequently, $\varepsilon\sum_{i=0}^{N-1}a^i>R$ for some finite $N$. The aligned path gives a strict error. See [Noise.lean](Padovan/Noise.lean).

### Why the extremizers occur in the word

A substitution multiplies the sum of the weights by $t$ whenever $t^3=t+1$. Write $k=3m+i$ with $i=0,1,2$. Stage $U_2=abbc$ contains all three letters. Applying $S^{3m}$ to these letters produces blocks of weights $t^{3m},t^{3m+1},t^{3m+2}$. Choose the prefixes immediately before and after a suitable block in $U_{m+2}$. This works simultaneously for $t=r$ and $t=z$. Conversely, every prefix difference is a difference of integer letter-count triples. Thus all lattice safety bounds restrict to prefixes and the worst directions are still present. See [Words.lean](Padovan/Words.lean).

## Reproduction and scope

Use the pinned Lean and Mathlib revisions. After obtaining the dependencies, run

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
lake comparator --config=comparator.json
python3 scripts/audit.py
```

The Comparator command uses its normal sandbox on a supported Linux host. [BUILD.txt](BUILD.txt) describes the local environment and the independent kernel check. The six deliberate statement holes occur only in Challenge. The solution contains no proof holes.

The [numerical audit](scripts/audit.py) uses rational bounds and is separate from the compared statements. The arithmetic describes a planar error and a nearest-point rule. Identifying the errors, window or iteration with a physical process would require additional assumptions. No such identification enters this proof.
