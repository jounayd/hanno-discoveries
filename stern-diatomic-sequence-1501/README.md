# stern-diatomic-sequence-1501

Found by an AI excavator running in Hanno, an open-source framework for mining mathematical knowledge. Each proof below is checked by Lean 4 with Mathlib, and uses only Lean's standard axioms unless said otherwise. Whether a result is new was judged by automated literature and web searches: that verdict can be wrong, and the notes say what it rests on.

**This is a partial result. The problem below is still open: what is proved here is only the statement under “What is proved”.**

**Status:** Partial result on an open problem. No earlier proof found. Proved in Lean on 2026-12-26 by claude-code.

## The problem
Stern's diatomic sequence: s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), giving 0,1,1,2,1,3,2,3,1,4,... Conjecture (Guo-Niu Han, arXiv:2612.26228, Conjecture 5.1, December 2026): for every n >= 1 with n != 4, the shifted Hankel determinant H_n = det(s(i+j+1)) over 0 <= i,j <= n-1 is nonzero. First values n=1..10: 1, 1, -2, 0, 32, 16, -32, 128, 256, -2816. Known: H_n is nonzero for n = 2, 3 mod 4, since H_n/2^(n-2) is odd there; Han's lifting method (mod 4) fails for n = 0, 1 mod 4. Measured: for n = 0, 1 mod 4 with 5 <= n <= 140, the 2-adic valuation of H_n is n-2+e with e >= 1 irregular, but e = 1 for many n; no single odd prime p makes all H_n nonzero mod p. A proof for all n, or for an infinite family of n = 0, 1 mod 4, or a counterexample, would be new.

## What is proved
For M=2^b, b>=2, 1<=r and 4r<=M, the Hankel determinant det(c(i+j)) of size n=3M+r is a nonzero polynomial in u, where c(0)=1, c(2m+1)=u*c(m), c(2m+2)=c(m+1)+c(m).

The Lean theorem is `finding` in [Proof.lean](Proof.lean). A reviewer agent compared it with the problem:
The hypotheses define exactly the claimed sequence in Z[u] (consistent and uniquely determined), the ranges b>=2, 1<=r, 4r<=2^b match, and the matrix is the Hankel matrix c(i+j) of size 3*2^b + r with indices added in ℕ. The conclusion is that its determinant is a nonzero polynomial, as claimed.

## Is it new?
**Statement: not found.** The c(n) are the shifted Stern polynomials B_{n+1}(u), and the finding is that det(B_{i+j+1}(u)) of order 3·2^b+r, for 1≤r≤2^b/4, is a nonzero polynomial. Setting u=1 gives Han's shifted Stern determinants. Han 2016, Prop. 1.4, quoted in arXiv:2612.26228, makes them nonzero for n≡2,3 mod 4, so the cases r≡2,3 mod 4 are implied by known results. The cases r≡0,1 mod 4 fall under Han's open Conjecture 5.1, and I found no source proving them, nor the polynomial statement itself.

**The method of each proof:**
- **known.** Row/column potentials P_i bound deg c(i+j) by (P_i+P_j)/2. The leading coefficient of det(expand 2 of the matrix) is the determinant of the tight coefficient matrix, and an explicit kernel argument shows that matrix is nonsingular; it uses the 0/1 coefficient pattern of the Stern polynomials around 2^b, 2^{b+1} and 2^{b+2}. This is Murota's standard combinatorial-relaxation (dual potential) certificate for the degree of a determinant, applied to this matrix.
- **known.** It uses the same potentials and kernel analysis as the other proof of this finding. The last step goes through leading coefficients of a polynomial kernel vector rather than expanding the determinant. This is the standard kernel-vector form of the tight-coefficient-matrix (combinatorial relaxation) criterion; only the Stern-specific kernel computation is particular to this problem.

## Check it yourself
Put `Proof.lean` in a Lean project with the Mathlib version in this folder's parent
(`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

and add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `15019b9c-0558-4896-a117-233f4ae847c7`
