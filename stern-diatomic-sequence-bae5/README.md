# stern-diatomic-sequence-bae5

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-25 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
For every a >= 0 the shifted Stern Hankel determinant H_n = det(s(i+j+1)) of size n = 2^a+1 is nonzero.

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
The hypotheses uniquely determine Stern's sequence, and the determinant is of s(i+j+1) with 0-based indices of size exactly 2^a+1, for every natural a, stated nonzero over the integers. The parenthetical only describes a numerical test and is not part of the mathematical claim.

## Is it new?
**Statement: not found.** This is a sub-family of Conjecture 5.1 of Guo-Niu Han (arXiv:2612.26228, Dec 2026), which he states as open. Han notes that sizes n = 2, 3 mod 4 were already settled in his 2016 paper, so a = 0, 1 (n = 2, 3) are known; for a >= 2 the size is 1 mod 4, where he says his lifting method does not apply. The searches found no proof for these sizes, only the conjecture, numerical checks and a Lean statement with sorry.

**The method of each proof:**
- **not found.** For sizes 8*4^i+1 the proof works mod 4: it finds the one-dimensional kernel mod 2 and shows a quadratic value is not divisible by 4, which is close in spirit to Han's lifting method, with a doubling recursion for the coefficient mod 2. For sizes 4*4^i+1 it uses a 2-adic doubling step V(x) to V(x^2) - c*y with congruences on the defects. The ingredients (grafting, periodic continued fraction mod 2, substitution x to x^2) are known, but no source found uses either recursion for these determinants.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `bae5779b-cf8e-4595-b17d-8c8ef559f780`
