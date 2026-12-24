# A362293

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**Status:** No earlier proof found. Proved in Lean on 2026-12-24 by claude-code.

## The problem
Let a(n) = n!·[x^n] exp(L(x)) with L(x) = Σ_{m≥0} (1/3)(m+1/3)^{m−1} x^{3m+1}/m!, that is L(x) = (−W(−x³))^{1/3} with W the Lambert W function (OEIS A362293: a(0..9) = 1, 1, 1, 1, 9, 41, 121, 2241, 18481, 91729). Conjecture (P. Bala, 2023): for every integer k ≥ 1, the sequence a(n) mod k is eventually periodic, that is, there are N ≥ 0 and T ≥ 1 with a(n + T) ≡ a(n) (mod k) for all n ≥ N.

## What is proved
The problem as stated above.

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
L's coefficients match with m = j/3 at j ≡ 1 mod 3 (integer exponent m-1, so m=0 gives 1), and the sum to i=n is the full exp coefficient since L has zero constant term; hand-computed a(4..7) = 9, 41, 121, 2241 agree. a(n) is integral because (3m+1)!(3m+1)^(m-1)/(m!·3^m) is an integer, so "difference = k·z" is exactly congruence mod k, with the right quantifiers (every k ≥ 1, some N and T ≥ 1, all n ≥ N).

## Is it new?
**Statement: not found.** OEIS A362293 only records the statement as an observation by Bala (2023), and no proof turned up. It is however a short corollary of a known theorem: Lagrange inversion gives a(n) = (n-1)![x^(n-1)] exp(x + n x^3/3), and Kallat's shift congruence (arXiv:2610.15849, Theorem 1) applies with weights w1=1, w3=n. The paper's parts I read do not draw this corollary, and its Lagrange family (Theorem 54) needs an integral F, whereas here F = exp(x^3/3). I did not read its supplementary catalogue or the 2026 Zenodo collections of OEIS proofs.

**The method of each proof:**
- **likely known.** The key step A(N+k) = A(k)A(N) mod k, by induction on the recurrence, is the case w1=1, w3=t of Kallat's Theorem 1, which that paper also proves by the recurrence. The rest is standard: Abel's convolution identity in place of Lagrange inversion, dependence on t mod k, and pigeonhole on powers. I found no source combining these steps for a diagonal weight t=n.
- **likely known.** This is the same argument as proof 94e30e5f; only the computation of L^i is packaged as a separate lemma. Its key shift congruence mod k is a special case of Kallat's Theorem 1, also proved there by the recurrence, and Abel's identity and pigeonhole on powers are standard. I found no source combining these steps for a diagonal weight t=n.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `b8abbf80-7bd2-40a1-ace4-75d640519d25`
