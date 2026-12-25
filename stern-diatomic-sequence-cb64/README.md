# stern-diatomic-sequence-cb64

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-25 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
Let c(n) in Z[u] be the coefficients of the product over t >= 0 of (1 + u x^(2^t) + x^(2^(t+1))). For every even n >= 2 the Hankel determinant det(c(i+j)) of size n is a nonzero polynomial in u.

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
P(x) = (1+ux+x^2)P(x^2) gives exactly c(0)=1, c(2m+1)=u*c(m), c(2m+2)=c(m+1)+c(m), which determine c uniquely and consistently, with no natural subtraction. The conclusion is that the n x n determinant of c(i+j), 0<=i,j<n, is nonzero in Z[X] for every even n>=2, as claimed. I judged only the statement, not its proof or the cross-reference to finding 4d57594e.

## Is it new?
**Statement: not found.** c(n) is the Stern polynomial B_{n+1}(u); no source found treats Hankel determinants of these polynomials. Half of the claim is already an immediate consequence of the literature: Han (2014, Prop. 1.4) shows that at u=1 the determinant divided by 2^(n-2) is odd for n = 2,3 mod 4, so it is nonzero for n = 2 mod 4. For n = 0 mod 4 nothing found settles it: u=1 gives 0 at n=4, and Han's Conjecture 5.1 (Dec 2026, open there), which would imply all n other than 4, is only stated. So only the case n = 0 mod 4 goes beyond what was found; this is not a claim that it is new.

**The method of each proof:**
- **likely known.** The proof reduces mod 3, compares the two lowest coefficients in u of a kernel vector to reach a bordered Hankel system for the paperfolding signs, splits it by parity of the indices, and closes the recursion with a finite set of states checked by computer. Reduction modulo a prime, even/odd splitting into a finite system of recurrences, and computer-checked finite certificates are the standard tools for Hankel determinants of automatic sequences. The particular combination (lowest order in u, then linear functionals on kernel vectors mod 3) was not found in one source, so this is a judgement from abstracts and introductions, not an exact match.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.
This one checks a large finite certificate in Lean's kernel: allow several minutes and about 13 GB of memory.

Hanno id: `cb649fb9-3661-4aa4-ba1b-271c1f6a7806`
