# stern-diatomic-sequence-7a8e

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-26 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
For M=2^b, b>=2, 1<=q and 4q<=M, the Hankel determinant det(c(i+j)) of size n=3M-q is a nonzero polynomial in u, where c(0)=1, c(2m+1)=u*c(m), c(2m+2)=c(m+1)+c(m).

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
The hypotheses define exactly the claimed sequence in Z[u] (consistent and uniquely determined), and the ranges b>=2, 1<=q, 4q<=2^b match. The subtraction 3*2^b - q never truncates since q <= 2^b/4, indices are added in ℕ, and the conclusion is that the size-n Hankel determinant is a nonzero polynomial.

## Is it new?
**Statement: not found.** The c(n) are the shifted Stern polynomials B_{n+1}(u) of Klavžar–Milutinović–Petr, with generating function ∏(1+u x^{2^k}+x^{2^{k+1}}). The finding says their Hankel determinants of order 3·2^b−q, for 1≤q≤2^b/4, are nonzero polynomials in u. Nonvanishing as a polynomial follows once any specialization is nonzero. At u=1 these are the shifted Stern determinants det(s(i+j+1)). Han 2016, Prop. 1.4, as quoted in arXiv:2612.26228, shows they are nonzero for n≡2,3 mod 4, so the cases q≡1,2 mod 4 are already implied by a published result. For n≡0,1 mod 4 Han only conjectures nonvanishing (Conjecture 5.1, open), so the cases q≡0,3 mod 4 are not covered by anything I found. Han's draft m3lifting treats integer ρ, not a polynomial in u, and I could not read its theorem list.

**The method of each proof:**
- **known.** The proof assigns half-integer potentials P_i with deg c(i+j) ≤ (P_i+P_j)/2. It then shows that the coefficient matrix at the top degree (the 'tight' matrix) is nonsingular, by an explicit kernel analysis that uses the Stern coefficient pattern at the powers of two. Finally it reads that matrix's determinant off as the leading coefficient of det, via expand(2) and the permutation expansion. Bounding the degree of a determinant by dual potentials, and certifying it through a nonsingular tight coefficient matrix, is Murota's standard combinatorial-relaxation criterion. Only the kernel computation is specific to this problem.
- **known.** It uses the same potential method as the other proof, with the same potentials and kernel analysis. The only difference is how the last step is done: from a polynomial kernel vector of the singular matrix it extracts leading coefficients and gets an integer kernel vector of the tight coefficient matrix, which is a contradiction. This is the standard kernel-vector form of the combinatorial-relaxation (dual potential) criterion for the degree of a determinant.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `7a8e57e0-3698-4cdc-a94e-65513722148c`
