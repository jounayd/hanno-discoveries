# stern-diatomic-sequence-54f5

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-25 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
Let c(n) in Z[u] be the coefficients of the product over t >= 0 of (1 + u x^(2^t) + x^(2^(t+1))), whose value at u=1 is the shifted Stern sequence. For every n >= 2 the n x n Hankel determinant det(c(i+j)) is divisible in Z[u] by (u(u+1)(u-2))^(n-2).

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
P(x)=(1+ux+x^2)P(x^2) gives exactly c(0)=1, c(2m+1)=u c(m), c(2m+2)=c(m+1)+c(m), so the hypotheses pin down the product's coefficients. The divisibility is in Z[u], and n-2 does not truncate because n>=2; by hand, n=3 gives u^2(u+1)(u-2), consistent with the statement.

## Is it new?
**Statement: not found.** No source found states this divisibility for the polynomial family in u. The case u = 1, where the factor is -2, is known: Han's 2016 Proposition 1.4 already treats H_n/2^(n-2) as an integer for the shifted Stern sequence. The extension to general u has a short proof (a three-term recurrence modulo the factor, then row operations), so it is a modest generalisation rather than a deep result.

**The method of each proof:**
- **known.** The method is standard: strong induction shows the sequence satisfies a three-term linear recurrence modulo the factor, then unimodular row operations make n-2 rows divisible by it, and it is pulled out of the determinant. This is textbook linear algebra; Han's grafting extracts the same 2^(n-2) at u = 1 by continued fractions. The judgement rests on the argument being elementary, not on a source that states this exact lemma.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `54f56031-24e6-4b15-8806-aca563050bba`
