# stern-diatomic-sequence-6df9

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-25 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
For every b >= 2 and n = 3*2^b+1, det(c(i+j)) over 0 <= i,j < n, with c(0)=1, c(2m+1)=u*c(m), c(2m+2)=c(m+1)+c(m), is a nonzero polynomial in u.

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
The Lean matches the determinant claim: same recurrence over Z[u] (consistent, and it determines c uniquely), 0-indexed Hankel matrix of size 3*2^b+1, b >= 2, and det ≠ 0 as a polynomial, with no subtraction or division. This verdict is on faithfulness only, not on whether the statement is proved.

## Is it new?
**Statement: not found.** At u=1 the sequence is c(n)=s(n+1), so this is a u-analogue of Han's Conjecture 5.1 (shifted Stern Hankel determinants are nonzero for n≠4), restricted to n=3*2^b+1. Those n are 1 mod 4, a class Han leaves open, and I found no source treating the determinants with u. The finding is weaker than the conjecture at these n: a nonzero polynomial may still vanish at u=1, so it does not settle any case of it. Not finding it is not a claim that it is new.

**The method of each proof:**
- **known.** The proof bounds entry degrees by row/column potentials and shows the matrix of tight coefficients is nonsingular. That is Murota's tightness criterion, Prop. 5.3 in arXiv 1907.04512. Only the choice of potentials and the kernel elimination are specific to this matrix.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `6df9f782-a5e8-4758-ad31-6d25503183bb`
