# Stern's shifted Hankel determinants: an automatic set of sizes where they are nonzero

**Partial result. Han's Conjecture 5.1 (arXiv:2612.26228) is still open.**

Let s(0)=0, s(1)=1, s(2n)=s(n), s(2n+1)=s(n)+s(n+1), and H_n = det(s(i+j+1)), 0 <= i,j < n.

## What is proved
Define b on K >= 1 by b(1)=0 and
b(2k)=1-b(k), b(16k+1)=b(k) (k >= 1); b(16k+9)=b(2k+1), b(16k+3)=b(4k+1), b(16k+11)=1-b(4k+3), b(16k+5)=1-b(4k+1),
b(16k+13)=b(4k+3), b(16k+7)=b(2k+1), b(32k+15)=b(2k+1), b(32k+31)=1-b(16k+15) (k >= 0).

If b(K)=1, then H_{4K} and H_{4K+1} are both nonzero. First K: 2, 5, 6, 8, 11, 14, 18, 19, 20, 24, 26, 27, 30, ...
`rule_exists` shows that such a b exists. Since b(2k)=1-b(k), exactly one of K and 2K has b=1.
Measured, not proved: about half of all K have b=1 (0.4996 below 2^20).

## How
With power series over F_2, b(K)=1 iff one coefficient of (a power) x (a fixed series) is 0. Halving K acts on that series by two
linear maps, and the series generates a 17-dimensional space closed under both. Eleven of the 17 give 0 for every K, and the rules follow.

## Who did what
Hanno's AI agents proved the criterion linking that coefficient to the determinants, found the rule by measurement, and found that the
system closes. Claude, working by hand with the user outside a Hanno run, computed the exact system and finished the Lean proof.

## Checks
Lean 4 with Mathlib (versions in this folder's parent) accepts [Proof.lean](Proof.lean); the theorems are `finding` and `rule_exists`.
Both use only Lean's standard axioms: propext, Classical.choice, Quot.sound. For all 103 such K <= 221, both determinants were also
computed separately and are nonzero.
A fresh AI reviewer, given only these words and the Lean statement, judged the statement faithful to them (Hanno run of 2026-12-26).

## Is it new?
Searches of arXiv, GitHub and the web on 2026-12-26 found the conjecture but no proof of this statement. A second, independent literature check by a Hanno librarian agent later that day also found no earlier proof. They can miss things.
The approach is related to Han's lifting method (arXiv:1406.1593, arXiv:2612.26228) and to work on automatic Hankel determinants (arXiv:1806.05864).

## Check it yourself
Put `Proof.lean` in a Lean project with `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` from the parent folder, then run:

```bash
lake exe cache get
lake env lean Proof.lean
```

Add `#print axioms finding` at the end to see the axioms it rests on.

Hanno id: `6ab3db14-c94d-4688-8c42-5967dafdff26`
