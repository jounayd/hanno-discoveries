# stern-diatomic-sequence-daa2

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-25 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
For every a >= 0 the shifted Stern Hankel determinant H_n = det(s(i+j+1)) of size n = 3*2^a is nonzero.

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
The hypotheses are the standard consistent recurrence that uniquely determines Stern's sequence, and the matrix is s(i+j+1) with 0-based indices of size 3*2^a, for every natural a, with det ≠ 0 over the integers. The parenthetical only describes a numerical test and is not part of the mathematical claim.

## Is it new?
**Statement: not found.** This is a sub-family of Conjecture 5.1 of Guo-Niu Han (arXiv:2612.26228, Dec 2026), which he states as open. Han notes that sizes n = 2, 3 mod 4 were already settled in his 2016 paper, so the cases a = 0, 1 (n = 3, 6) are known; for a >= 2 the size is 0 mod 4, where he says his lifting method does not apply. The searches found no proof for these sizes, only the conjecture, numerical checks and a Lean statement with sorry.

**The method of each proof:**
- **not found.** The building blocks are known: grafting out powers of 2 and a periodic continued fraction mod 2 (Han), and passing from q(x) to q(x^2) through the Mahler equation (Badziahin, Lemma 3). The proof combines them into a 2-adic induction: a near-kernel polynomial V of size n is replaced by V(x^2) - c*y at size 2n, while its defects c and d are tracked mod 8 and mod 4 over two doublings. No source found uses this corrected doubling, and Han says his own lifting method does not reach these sizes; it is a new combination of known tools as far as the searches show.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `daa27d44-68ea-4a9c-928d-ce3ed8b4d30b`
