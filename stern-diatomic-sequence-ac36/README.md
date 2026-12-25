# stern-diatomic-sequence-ac36

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-24 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
For every k >= 1, either the shifted Stern Hankel determinants H_{4k} and H_{4k+1} are both nonzero, or H_{8k} and H_{8k+1} are both nonzero.

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
The hypotheses consistently and uniquely define Stern's diatomic sequence, and the determinants are the n×n Hankel determinants of s(i+j+1) over the integers, the natural reading of "shifted" (the claim does not spell out the shift). The quantifier k >= 1, the sizes 4k, 4k+1, 8k, 8k+1 and the (and) or (and) structure match the claim exactly; the parenthetical about the arithmetic test is commentary and is not part of the Lean statement.

## Is it new?
**Statement: not found.** The finding is a partial result towards Conjecture 5.1 of Guo-Niu Han (arXiv:2612.26228v3, Dec 2026), that the shifted Stern Hankel determinants vanish only at n = 4. Han says the known mod 2 result settles only n = 2, 3 mod 4 and that his mod 4 lifting method does not apply to n = 0, 1 mod 4, the classes treated here. The searches found no proof of the conjecture or of this dichotomy, only a problem proposal, a Lean statement with sorry and an open preregistration. The paper is very recent, so unindexed work is possible.

**The method of each proof:**
- **not found.** Most of the framework is known: it follows the lifting method of Han's arXiv:2612.26228 (two grafting steps, the periodic Hankel continued fraction mod 2, a lift mod 4, and a correction coefficient over F_2). The deciding step was not found: a Frobenius doubling relation showing that this coefficient flips between k and 2k, so it vanishes for one of them. Han's method instead needs all its coefficients to equal 1, computes them by residues, and is said not to apply to these shifted determinants. The new part is therefore this last step only. A related paper on shifted Hankel determinants (arXiv 2611.21968) could be judged only by its summary.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `ac368c79-f9e5-4ca1-b185-64bda0fdd315`
