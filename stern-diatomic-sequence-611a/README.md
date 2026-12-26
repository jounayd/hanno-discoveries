# stern-diatomic-sequence-611a

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-26 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
Let c(0)=1, c(2m+1)=u*c(m), c(2m+2)=c(m+1)+c(m) in Z[u], the coefficients of the product over t>=0 of (1+u x^(2^t)+x^(2^(t+1))). For every a>=2, the Hankel determinant det(c(i+j)) of size n is divisible by (u+1)^(n-1) both for n=2^a and for n=2^a+1, one more factor than the general bound n-2.

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
The Lean statement takes the sequence c defined by the claim's recursion over Z[u], with u written as Polynomial.X, and says that for every a >= 2 the Hankel determinants of sizes 2^a and 2^a+1 are divisible by (u+1)^(2^a-1) and (u+1)^(2^a), which is exponent n-1 in both cases. The infinite-product description of c and the comparison with the general bound n-2 are background and are not part of the formal statement.

## Is it new?
**Statement: not found.** Searches on Hankel determinants of Stern's sequence and Stern polynomials found no statement about powers of (u+1) for this u-family. The case u=1 is known: Han (arXiv 2612.26228v3, introduction) quotes Proposition 1.4 of his 2016 paper, that H_n/2^(n-2) is even for n = 0,1 mod 4, which gives 2^(n-1) | H_n at n=2^a and 2^a+1. I read parts of the 2026 paper, not the 2016 one or the t-extensions paper. The finding is a modest polynomial analogue with a short elementary proof, and 'not found' does not mean new.

**The method of each proof:**
- **likely known.** I read the whole proof. Unimodular row operations from a three-term recurrence modulo (u+1) pull out (u+1)^(n-2); then an explicit kernel vector at u=-1, found by induction on t, gives one more factor. These are standard determinant arguments, but this is my judgement: the budget allowed no separate search for the method, so I cannot point to a source.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `611aa97f-6e8b-4fba-a9ca-093f6fd0d743`
