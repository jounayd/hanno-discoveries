import Mathlib
theorem stern_poly_top_coeff (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) : ∀ n k : ℕ, n + 1 < 2 ^ (k + 1) → (c n).coeff k = if ∃ t ≤ k, n + 1 + 2 ^ t = 2 ^ (k + 1) then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk
  rcases k with _ | j
  · have : n = 0 := by simp at hk; omega
    subst this
    rw [h0]; simp
  have hp : (2:ℕ) ^ (j + 1 + 1) = 2 * 2 ^ (j+1) := by ring
  have hp' : (2:ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · have : ¬ ∃ t ≤ j + 1, 2 * 0 + 1 + 2 ^ t = 2 ^ (j + 1 + 1) := by
        rintro ⟨t, ht, h⟩
        rcases t with _ | t
        · simp at h; omega
        · rw [pow_succ 2 t] at h; omega
      rw [if_neg this]
      simp [h0, Polynomial.coeff_one]
    · rw [show 2 * (m+1) = 2 * m + 2 by ring, heven, Polynomial.coeff_add, ih (m+1) (by omega) (j+1) (by omega), ih m (by omega) (j+1) (by omega)]
      have h2 : ¬ ∃ t ≤ j + 1, m + 1 + 2 ^ t = 2 ^ (j + 1 + 1) := by
        rintro ⟨t, ht, h⟩
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) ht
        omega
      rw [if_neg h2, add_zero]
      congr 1
      apply propext
      constructor
      · rintro ⟨t, ht, h⟩
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) ht
        exact ⟨0, by omega, by simp; omega⟩
      · rintro ⟨t, ht, h⟩
        rcases t with _ | t
        · simp at h
          exact ⟨j+1, le_refl _, by omega⟩
        · rw [pow_succ 2 t] at h; omega
  · rw [hodd, Polynomial.coeff_X_mul, ih m (by omega) j (by omega)]
    congr 1
    apply propext
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨t+1, by omega, by rw [pow_succ 2 t]; omega⟩
    · rintro ⟨t, ht, h⟩
      rcases t with _ | t
      · simp at h; omega
      · rw [pow_succ 2 t] at h
        exact ⟨t, by omega, by omega⟩

theorem det_ne_zero_of_half_potential {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℤ)) (P : Fin n → ℕ)
  (hdeg : ∀ i j d, P i + P j < 2 * d → (A i j).coeff d = 0)
  (hker : ∀ v : Fin n → ℤ, (∀ i, ∑ j, (if 2 ∣ P i + P j then (A i j).coeff ((P i + P j) / 2) else 0) * v j = 0) → v = 0) : A.det ≠ 0 := by
  intro hdet
  set T : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if 2 ∣ P i + P j then (A i j).coeff ((P i + P j) / 2) else 0 with hT
  have hTdet : T.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact hv (hker v fun i => by simpa [Matrix.mulVec, dotProduct, hT] using congrFun hv2 i)
  apply hTdet
  have key : ∀ (s : Finset (Fin n)) (f : Fin n → Polynomial ℤ) (e : Fin n → ℕ), (∀ i, (f i).natDegree ≤ e i) →
      (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, e i ∧ (∏ i ∈ s, f i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (f i).coeff (e i) := by
    intro s f e h
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      refine ⟨Polynomial.natDegree_mul_le_of_le (h a) ih.1, ?_⟩
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (h a) ih.1, ih.2]
  have hnd : ∀ i j, (Polynomial.expand ℤ 2 (A i j)).natDegree ≤ P i + P j := by
    intro i j
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.coeff_expand (by norm_num)]
    split_ifs with h
    · obtain ⟨d, rfl⟩ := h
      simpa using hdeg i j d hN
    · rfl
  have h1 : (Polynomial.expand ℤ 2 A.det).coeff (∑ i, (P i + P i)) = T.det := by
    rw [Matrix.det_apply', Matrix.det_apply', map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hs : ∑ i, (P i + P i) = ∑ i, (P (σ i) + P i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ P]
    rw [map_mul, map_prod, hs, map_intCast, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul, (key Finset.univ _ _ fun i => hnd (σ i) i).2]
    simp [hT, Polynomial.coeff_expand]
  rw [← h1, hdet]; simp

theorem stern_block_kernel_core (b : ℕ) (hb : 2 ≤ b) (M : ℤ) (hM : M = 2 ^ b) (w z : ℤ → ℤ)
  (hw : ∀ x, ¬ (1 ≤ x ∧ x ≤ M - 2) → w x = 0)
  (hz : ∀ x, ¬ (M - 1 ≤ x ∧ x ≤ 3 * M ∧ x ≠ M ∧ x ≠ 2 * M - 1 ∧ x ≠ 2 * M ∧ x ≠ 3 * M - 1) → z x = 0)
  (hB : ∀ y, (M - 1 ≤ y ∧ y ≤ 3 * M ∧ y ≠ M ∧ y ≠ 2 * M - 1 ∧ y ≠ 2 * M ∧ y ≠ 3 * M - 1) →
    z (4 * M - 1 - y) + ∑ s ∈ Finset.range (b + 2), w (4 * M - 1 - 2 ^ s - y) = 0)
  (hS : ∀ i, 1 ≤ i → i ≤ M - 2 → ∑ s ∈ Finset.range (b + 1), w (2 * M - 1 - 2 ^ s - i) + ∑ t ∈ Finset.range (b + 2), z (4 * M - 1 - 2 ^ t - i) = 0) :
  (∀ x, w x = 0) ∧ ∀ x, z x = 0 := by
  have hM4 : 4 ≤ M := by
    rw [hM]; calc (4:ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
  have hsm : ∀ s < b, (1:ℤ) ≤ 2 ^ s ∧ 2 * (2:ℤ) ^ s ≤ M := by
    intro s hs
    refine ⟨one_le_pow₀ (by norm_num), ?_⟩
    rw [hM, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hs
  have hA : ∀ i, 1 ≤ i → i ≤ M - 2 → w (M - 1 - i) + ∑ s ∈ Finset.range b, w (2 * M - 1 - 2 ^ s - i) = 0 := by
    intro i h1 h2
    have e := hS i h1 h2
    have e1 := hB (2 * M + i) (by omega)
    have e2 := hB (M + i) (by omega)
    simp only [Finset.sum_range_succ, pow_succ, ← hM] at e e1 e2
    have e3 : ∑ t ∈ Finset.range b, z (4 * M - 1 - 2 ^ t - i) = - ∑ s ∈ Finset.range b, w (2 * M - 1 - 2 ^ s - i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := hsm t (Finset.mem_range.mp ht)
      by_cases hy : M - 1 ≤ i + 2 ^ t ∧ i + 2 ^ t ≠ M
      · have e4 := hB (i + 2 ^ t) (by omega)
        simp only [Finset.sum_range_succ, pow_succ, ← hM] at e4
        rw [Finset.sum_eq_zero (fun s hs => hw _ (by have := hsm s (Finset.mem_range.mp hs); omega)), hw (4 * M - 1 - M - (i + 2 ^ t)) (by omega)] at e4
        rw [show 4 * M - 1 - 2 ^ t - i = 4 * M - 1 - (i + 2 ^ t) by ring, show 2 * M - 1 - 2 ^ t - i = 4 * M - 1 - M * 2 - (i + 2 ^ t) by ring]
        linarith
      · rw [hz _ (by omega), hw _ (by omega)]; rfl
    have e5 : ∑ s ∈ Finset.range b, w (4 * M - 1 - 2 ^ s - (M + i)) = 0 :=
      Finset.sum_eq_zero (fun s hs => hw _ (by have := hsm s (Finset.mem_range.mp hs); omega))
    have e6 : ∑ s ∈ Finset.range b, w (4 * M - 1 - 2 ^ s - (2 * M + i)) = ∑ s ∈ Finset.range b, w (2 * M - 1 - 2 ^ s - i) :=
      Finset.sum_congr rfl fun s _ => by congr 1; ring
    rw [e6, hw (4 * M - 1 - M * 2 - (2 * M + i)) (by omega)] at e1
    rw [e5, hw (4 * M - 1 - M - (M + i)) (by omega)] at e2
    rw [e3] at e
    rw [show 4 * M - 1 - (2 * M + i) = 4 * M - 1 - M * 2 - i by ring, show 4 * M - 1 - M - (2 * M + i) = 2 * M - 1 - M - i by ring] at e1
    rw [show 4 * M - 1 - (M + i) = 4 * M - 1 - M - i by ring, show 4 * M - 1 - M * 2 - (M + i) = 2 * M - 1 - M - i by ring] at e2
    rw [show M - 1 - i = 2 * M - 1 - M - i by ring]
    linarith
  have hw0 : ∀ k : ℕ, ∀ x, M - 1 - k ≤ x → w x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; exact hw x (by push_cast at hx; omega)
    | succ k ih =>
      intro x hx
      by_cases hx1 : 1 ≤ x ∧ x ≤ M - 2
      · have e := hA (M - 1 - x) (by omega) (by omega)
        rw [Finset.sum_eq_zero (fun s hs => ih _ (by have := hsm s (Finset.mem_range.mp hs); push_cast at hx; omega))] at e
        rw [show M - 1 - (M - 1 - x) = x by ring] at e
        linarith
      · exact hw x hx1
  have hwz : ∀ x, w x = 0 := fun x => hw0 (M - 1 - x).toNat x (by omega)
  refine ⟨hwz, fun x => ?_⟩
  by_cases hx : (M - 1 ≤ x ∧ x ≤ 3 * M ∧ x ≠ M ∧ x ≠ 2 * M - 1 ∧ x ≠ 2 * M ∧ x ≠ 3 * M - 1)
  · have e := hB (4 * M - 1 - x) (by omega)
    simp only [hwz, Finset.sum_const_zero, add_zero] at e
    rwa [show 4 * M - 1 - (4 * M - 1 - x) = x by ring] at e
  · exact hz x hx

theorem stern_ones_sum (L k i : ℕ) (w : ℤ → ℤ) (hw : ∀ x : ℤ, ¬ (0 ≤ x ∧ x < (L:ℤ)) → w x = 0) :
  ∑ j ∈ Finset.range L, (if ∃ t ≤ k, i + j + 1 + 2 ^ t = 2 ^ (k + 1) then 1 else 0) * w j = ∑ t ∈ Finset.range (k + 1), w (2 ^ (k + 1) - 1 - 2 ^ t - i) := by
  have h1 : ∀ j ∈ Finset.range L, (if ∃ t ≤ k, i + j + 1 + 2 ^ t = 2 ^ (k + 1) then 1 else 0) * w j = ∑ t ∈ Finset.range (k + 1), if (j:ℤ) = 2 ^ (k + 1) - 1 - 2 ^ t - i then w j else 0 := by
    intro j _
    have hc : ∀ t : ℕ, ((j:ℤ) = 2 ^ (k + 1) - 1 - 2 ^ t - i) ↔ i + j + 1 + 2 ^ t = 2 ^ (k + 1) := by
      intro t
      rw [← Nat.cast_inj (R := ℤ)]
      push_cast
      constructor <;> intro h <;> linarith
    simp only [hc]
    split_ifs with h
    · obtain ⟨t, ht, h⟩ := h
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr (by omega)), if_pos h, one_mul]
      intro s _ hst
      rw [if_neg]
      intro h2
      exact hst (Nat.pow_right_injective (le_refl 2) (by simp only; omega))
    · rw [zero_mul, Finset.sum_eq_zero]
      intro t ht
      rw [if_neg]
      exact fun h2 => h ⟨t, by have := Finset.mem_range.mp ht; omega, h2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize (2:ℤ) ^ (k + 1) - 1 - 2 ^ t - i = x
  by_cases hx : 0 ≤ x ∧ x < (L:ℤ)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
    · simp
    · intro s _ hs
      rw [if_neg (by exact_mod_cast hs)]
  · rw [hw x hx, Finset.sum_eq_zero]
    intro j hj
    split_ifs with h
    · rw [h]; exact hw x hx
    · rfl

theorem stern_poly_block_coeffs (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) :
  (∀ n, n + 1 < 2 * M → n + 1 ≠ M → 2 * (n + 1) < 3 * M → (c n).coeff b = 0) ∧
  (∀ n, 2 * (n + 1) < 7 * M → n + 1 ≠ 2 * M → n + 1 ≠ 3 * M → (c n).coeff (b+1) = 0) ∧
  (∀ n, n + 1 < 7 * M → n + 1 ≠ 4 * M → n + 1 ≠ 6 * M → (c n).coeff (b+2) = 0) ∧
  (∀ n d, b + 3 ≤ d → n + 1 < 8 * M → (c n).coeff d = 0) ∧
  (c (2 * M)).coeff b = 1 ∧ (c (4 * M)).coeff (b+1) = 1 ∧
  (∀ n, n + 1 = 2 * M ∨ n + 1 = 3 * M → (c n).coeff (b+1) = 1) ∧
  (∀ n, n + 1 = 4 * M → (c n).coeff (b+2) = 1) := by
  have top := stern_poly_top_coeff c h0 hodd heven
  have hs : ∀ t < b, 1 ≤ 2 ^ t ∧ 2 * 2 ^ t ≤ M := by
    intro t ht
    refine ⟨Nat.one_le_two_pow, ?_⟩
    rw [hM, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) ht
  have hM4 : 4 ≤ M := by rw [hM]; exact Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  have p1 : 2 ^ (b+1) = 2 * M := by rw [hM]; ring
  have p2 : 2 ^ (b+1+1) = 4 * M := by rw [hM]; ring
  have p3 : 2 ^ (b+2+1) = 8 * M := by rw [hM]; ring
  have p2' : 2 ^ (b+2) = 4 * M := p2
  have hsp : ∀ e, 2 ≤ e → (c (2 ^ (e+1))).coeff e = 1 := by
    intro e he
    have q : 4 ≤ 2 ^ e := Nat.pow_le_pow_right (n := 2) (by norm_num) he
    have q1 : 2 ^ (e+1) = 2 * 2 ^ e := by ring
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ e = m + 1 := ⟨2 ^ e - 1, by omega⟩
    rw [q1, hm, show 2 * (m+1) = 2 * m + 2 by ring, heven, Polynomial.coeff_add, top _ _ (by omega), top _ _ (by omega), if_neg, if_pos ⟨e, le_refl _, by omega⟩]
    · rfl
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_or_ge t e with h' | h'
      · have : 2 * 2 ^ t ≤ 2 ^ e := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h'
        omega
      · have : t = e := by omega
        subst this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n h1 h2 h3
    rw [top n b (by omega), if_neg]
    rintro ⟨t, ht, h⟩
    rcases Nat.lt_or_ge t b with h' | h'
    · have := hs t h'; omega
    · have : t = b := by omega
      subst this; omega
  · intro n h1 h2 h3
    rw [top n (b+1) (by omega), if_neg]
    rintro ⟨t, ht, h⟩
    rcases Nat.lt_or_ge t b with h' | h'
    · have := hs t h'; omega
    · have : t = b ∨ t = b + 1 := by omega
      rcases this with h | h <;> subst h <;> omega
  · intro n h1 h2 h3
    rw [top n (b+2) (by omega), if_neg]
    rintro ⟨t, ht, h⟩
    rcases Nat.lt_or_ge t b with h' | h'
    · have := hs t h'; omega
    · have : t = b ∨ t = b + 1 ∨ t = b + 2 := by omega
      rcases this with h | h | h <;> subst h <;> omega
  · intro n d hd h1
    have q : 2 ^ (b+2+1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have q1 : 2 ^ (d+1) = 2 * 2 ^ d := by ring
    rw [top n d (by omega), if_neg]
    rintro ⟨t, ht, h⟩
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) ht
    omega
  · rw [← p1]; exact hsp b hb
  · rw [← p2]; exact hsp (b+1) (by omega)
  · intro n h
    rw [top n (b+1) (by omega), if_pos]
    rcases h with h | h
    · exact ⟨b+1, le_refl _, by omega⟩
    · exact ⟨b, by omega, by omega⟩
  · intro n h
    rw [top n (b+2) (by omega), if_pos ⟨b+2, le_refl _, by omega⟩]

theorem stern_block_kernel (b M : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (T : ℕ → ℕ → ℤ) (V : ℕ → ℤ)
  (h1 : ∀ j ≤ 3 * M, T M j = if j + 1 = 3 * M then 1 else 0)
  (h2 : ∀ j ≤ 3 * M, T (3 * M - 1) j = (if j = 0 then 1 else 0) + if j = M then 1 else 0)
  (h3 : ∀ j ≤ 3 * M, T (2 * M - 1) j = (if j = 0 then 1 else 0) + if j = 2 * M then 1 else 0)
  (h4 : ∀ j ≤ 3 * M, T 0 j = (if j + 1 = 2 * M then 1 else 0) + (if j = 2 * M then 1 else 0) + if j + 1 = 3 * M then 1 else 0)
  (h5 : ∀ j ≤ 3 * M, T (2 * M) j = (if j = 0 then 1 else 0) + (if j + 1 = 2 * M then 1 else 0) + if j = 2 * M then 1 else 0)
  (hB : ∀ y, (M ≤ y + 1 ∧ y ≤ 3 * M ∧ y ≠ M ∧ y + 1 ≠ 2 * M ∧ y ≠ 2 * M ∧ y + 1 ≠ 3 * M) → ∀ j ≤ 3 * M,
    T y j = (if y + j + 1 = 4 * M then 1 else 0) + if (1 ≤ j ∧ j + 2 ≤ M) ∧ ∃ t ≤ b + 1, y + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0)
  (hS : ∀ i, 1 ≤ i → i + 2 ≤ M → ∀ j ≤ 3 * M,
    T i j = (if (1 ≤ j ∧ j + 2 ≤ M) ∧ ∃ t ≤ b, i + j + 1 + 2 ^ t = 2 ^ (b + 1) then 1 else 0) + if (M ≤ j + 1 ∧ j ≤ 3 * M ∧ j ≠ M ∧ j + 1 ≠ 2 * M ∧ j ≠ 2 * M ∧ j + 1 ≠ 3 * M) ∧ ∃ t ≤ b + 1, i + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0)
  (hrow : ∀ i ≤ 3 * M, ∑ j ∈ Finset.range (3 * M + 1), T i j * V j = 0) : ∀ j ≤ 3 * M, V j = 0 := by
  have hM4 : 4 ≤ M := by rw [hM]; exact Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  have aux : ∀ (S E : Prop) {_ : Decidable E} {_ : Decidable (S ∧ E)} (x y : ℤ), (S → x = y) → (¬ S → x = 0) → (if E then (1:ℤ) else 0) * x = (if S ∧ E then (1:ℤ) else 0) * y := by
    intro S E _ _ x y a a'
    by_cases s : S
    · rw [a s]; by_cases e : E
      · rw [if_pos e, if_pos ⟨s, e⟩]
      · rw [if_neg e, if_neg (fun h => e h.2)]
    · rw [a' s, if_neg (c := S ∧ E) (fun h => s h.1), mul_zero, zero_mul]
  have sg : ∀ a ≤ 3 * M, ∀ p : ℕ → Prop, ∀ _ : DecidablePred p, (∀ j, p j ↔ j = a) → ∑ j ∈ Finset.range (3 * M + 1), (if p j then (1:ℤ) else 0) * V j = V a := by
    intro a ha p _ hp
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.2 (by omega))]
    · rw [if_pos ((hp a).2 rfl), one_mul]
    · intro j _ hj
      rw [if_neg (fun h => hj ((hp j).1 h)), zero_mul]
  have mem : ∀ {j}, j ∈ Finset.range (3 * M + 1) → j ≤ 3 * M := fun h => by have := Finset.mem_range.1 h; omega
  have e1 := hrow M (by omega)
  rw [Finset.sum_congr rfl (fun j hj => by rw [h1 j (mem hj)]), sg (3 * M - 1) (by omega) _ _ (fun j => by omega)] at e1
  have e2 := hrow (3 * M - 1) (by omega)
  rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j (mem hj), add_mul]), Finset.sum_add_distrib, sg 0 (by omega) _ _ (fun j => by omega), sg M (by omega) _ _ (fun j => by omega)] at e2
  have e3 := hrow (2 * M - 1) (by omega)
  rw [Finset.sum_congr rfl (fun j hj => by rw [h3 j (mem hj), add_mul]), Finset.sum_add_distrib, sg 0 (by omega) _ _ (fun j => by omega), sg (2 * M) (by omega) _ _ (fun j => by omega)] at e3
  have e4 := hrow 0 (by omega)
  rw [Finset.sum_congr rfl (fun j hj => by rw [h4 j (mem hj), add_mul, add_mul]), Finset.sum_add_distrib, Finset.sum_add_distrib, sg (2 * M - 1) (by omega) _ _ (fun j => by omega), sg (2 * M) (by omega) _ _ (fun j => by omega), sg (3 * M - 1) (by omega) _ _ (fun j => by omega)] at e4
  have e5 := hrow (2 * M) (by omega)
  rw [Finset.sum_congr rfl (fun j hj => by rw [h5 j (mem hj), add_mul, add_mul]), Finset.sum_add_distrib, Finset.sum_add_distrib, sg 0 (by omega) _ _ (fun j => by omega), sg (2 * M - 1) (by omega) _ _ (fun j => by omega), sg (2 * M) (by omega) _ _ (fun j => by omega)] at e5
  have q1 : (2:ℤ) ^ (b + 1) = 2 * M := by rw [hM]; push_cast; ring
  have q2 : (2:ℤ) ^ (b + 1 + 1) = 4 * M := by rw [hM]; push_cast; ring
  obtain ⟨w, hwd⟩ : ∃ w : ℤ → ℤ, ∀ x, w x = if 1 ≤ x ∧ x ≤ (M:ℤ) - 2 then V x.toNat else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z : ℤ → ℤ, ∀ x, z x = if (M:ℤ) - 1 ≤ x ∧ x ≤ 3 * M ∧ x ≠ M ∧ x ≠ 2 * M - 1 ∧ x ≠ 2 * M ∧ x ≠ 3 * M - 1 then V x.toNat else 0 := ⟨_, fun _ => rfl⟩
  have wS : ∀ j : ℕ, (1 ≤ j ∧ j + 2 ≤ M) → w j = V j := fun j h => by
    rw [hwd, if_pos (by omega), Int.toNat_natCast]
  have wN : ∀ j : ℕ, ¬ (1 ≤ j ∧ j + 2 ≤ M) → w j = 0 := fun j h => by
    rw [hwd, if_neg (by omega)]
  have zS : ∀ j : ℕ, (M ≤ j + 1 ∧ j ≤ 3 * M ∧ j ≠ M ∧ j + 1 ≠ 2 * M ∧ j ≠ 2 * M ∧ j + 1 ≠ 3 * M) → z j = V j := fun j h => by
    rw [hzd, if_pos (by omega), Int.toNat_natCast]
  have zN : ∀ j : ℕ, ¬ (M ≤ j + 1 ∧ j ≤ 3 * M ∧ j ≠ M ∧ j + 1 ≠ 2 * M ∧ j ≠ 2 * M ∧ j + 1 ≠ 3 * M) → z j = 0 := fun j h => by
    rw [hzd, if_neg (by omega)]
  have core := stern_block_kernel_core b hb (M:ℤ) (by rw [hM]; push_cast; ring) w z
    (fun x hx => by rw [hwd, if_neg hx]) (fun x hx => by rw [hzd, if_neg hx])
    (by
      intro y hy
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
      have s1 := stern_ones_sum (3 * M + 1) (b + 1) m w (fun x hx => by rw [hwd, if_neg (by push_cast at hx; omega)])
      rw [q2] at s1
      have hz : z (4 * M - 1 - (m:ℤ)) = V (4 * M - 1 - m) := by
        rw [show 4 * (M:ℤ) - 1 - (m:ℤ) = ((4 * M - 1 - m : ℕ) : ℤ) by omega]
        exact zS _ (by omega)
      rw [← s1, hz, ← sg (4 * M - 1 - m) (by omega) (fun j => m + j + 1 = 4 * M) (fun _ => inferInstance) (fun j => by omega), ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (hrow m (by omega))
      rw [hB m (by omega) j (mem hj), add_mul]
      exact congrArg₂ (· + ·) rfl (aux _ _ _ _ (wS j) (wN j)))
    (by
      intro y hy1 hy2
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
      have s1 := stern_ones_sum (3 * M + 1) b m w (fun x hx => by rw [hwd, if_neg (by push_cast at hx; omega)])
      have s2 := stern_ones_sum (3 * M + 1) (b + 1) m z (fun x hx => by rw [hzd, if_neg (by push_cast at hx; omega)])
      rw [q1] at s1
      rw [q2] at s2
      rw [← s1, ← s2, ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (hrow m (by omega))
      rw [hS m (by omega) (by omega) j (mem hj), add_mul]
      exact congrArg₂ (· + ·) (aux _ _ _ _ (wS j) (wN j)) (aux _ _ _ _ (zS j) (zN j)))
  intro j hj
  by_cases c1 : 1 ≤ j ∧ j + 2 ≤ M
  · rw [← wS j c1]; exact core.1 _
  by_cases c2 : (M ≤ j + 1 ∧ j ≤ 3 * M ∧ j ≠ M ∧ j + 1 ≠ 2 * M ∧ j ≠ 2 * M ∧ j + 1 ≠ 3 * M)
  · rw [← zS j c2]; exact core.2 _
  have c3 : j = 0 ∨ j = M ∨ j = 2 * M - 1 ∨ j = 2 * M ∨ j = 3 * M - 1 := by omega
  rcases c3 with h | h | h | h | h <;> rw [h] <;> linarith

theorem stern_poly_block_entries (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (P : ℕ → ℕ)
  (hP : ∀ i ≤ 3 * M, (i = 0 ∧ P i + 1 = b) ∨ ((1 ≤ i ∧ i + 2 ≤ M) ∧ P i = b) ∨ ((i = M ∨ i = 2 * M) ∧ P i = b + 1) ∨ ((i + 1 = 2 * M ∨ i + 1 = 3 * M) ∧ P i = b + 3) ∨ ((M ≤ i + 1 ∧ i ≤ 3 * M ∧ i ≠ M ∧ i + 1 ≠ 2 * M ∧ i ≠ 2 * M ∧ i + 1 ≠ 3 * M) ∧ P i = b + 2))
  (T : ℕ → ℕ → ℤ) (hT : ∀ i j, T i j = if 2 ∣ P i + P j then (c (i + j)).coeff ((P i + P j) / 2) else 0) :
  (∀ i ≤ 3 * M, ∀ j ≤ 3 * M, ∀ d, P i + P j < 2 * d → (c (i + j)).coeff d = 0) ∧
  (∀ j ≤ 3 * M, T M j = if j + 1 = 3 * M then 1 else 0) ∧
  (∀ j ≤ 3 * M, T (3 * M - 1) j = (if j = 0 then 1 else 0) + if j = M then 1 else 0) ∧
  (∀ j ≤ 3 * M, T (2 * M - 1) j = (if j = 0 then 1 else 0) + if j = 2 * M then 1 else 0) ∧
  (∀ j ≤ 3 * M, T 0 j = (if j + 1 = 2 * M then 1 else 0) + (if j = 2 * M then 1 else 0) + if j + 1 = 3 * M then 1 else 0) ∧
  (∀ j ≤ 3 * M, T (2 * M) j = (if j = 0 then 1 else 0) + (if j + 1 = 2 * M then 1 else 0) + if j = 2 * M then 1 else 0) ∧
  (∀ y, (M ≤ y + 1 ∧ y ≤ 3 * M ∧ y ≠ M ∧ y + 1 ≠ 2 * M ∧ y ≠ 2 * M ∧ y + 1 ≠ 3 * M) → ∀ j ≤ 3 * M,
    T y j = (if y + j + 1 = 4 * M then 1 else 0) + if (1 ≤ j ∧ j + 2 ≤ M) ∧ ∃ t ≤ b + 1, y + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0) ∧
  (∀ i, 1 ≤ i → i + 2 ≤ M → ∀ j ≤ 3 * M,
    T i j = (if (1 ≤ j ∧ j + 2 ≤ M) ∧ ∃ t ≤ b, i + j + 1 + 2 ^ t = 2 ^ (b + 1) then 1 else 0) + if (M ≤ j + 1 ∧ j ≤ 3 * M ∧ j ≠ M ∧ j + 1 ≠ 2 * M ∧ j ≠ 2 * M ∧ j + 1 ≠ 3 * M) ∧ ∃ t ≤ b + 1, i + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0) := by
  have hM4 : 4 ≤ M := by rw [hM]; exact Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  have top := stern_poly_top_coeff c h0 hodd heven
  obtain ⟨z0, z1, z2, z3, u0, u1, u2, u3⟩ := stern_poly_block_coeffs c h0 hodd heven b M hb hM
  have p1 : 2 ^ (b+1) = 2 * M := by rw [hM]; ring
  have p2 : 2 ^ (b+1+1) = 4 * M := by rw [hM]; ring
  have nA : ∀ (S E : Prop) {_ : Decidable (S ∧ E)}, ¬ S → (if S ∧ E then (1:ℤ) else 0) = 0 := fun S E _ h => if_neg (fun q => h q.1)
  have t0 : ∀ i j, (P i + P j) % 2 = 1 → T i j = 0 := fun i j h => by rw [hT, if_neg (by omega)]
  have t1 : ∀ i j k, P i + P j = 2 * k → T i j = (c (i + j)).coeff k := fun i j k h => by
    rw [hT, if_pos (by omega), h, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj d hd
    have a := hP i hi
    have a' := hP j hj
    rcases Nat.lt_or_ge d (b+3) with h | h
    · have : d = b + 2 ∨ d = b + 1 ∨ d = b := by omega
      rcases this with rfl | rfl | rfl
      · exact z2 _ (by omega) (by omega) (by omega)
      · exact z1 _ (by omega) (by omega) (by omega)
      · exact z0 _ (by omega) (by omega) (by omega)
    · exact z3 _ _ h (by omega)
  · intro j hj
    have a : P M = b + 1 := by have := hP M (by omega); omega
    rcases hP j hj with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [t1 _ _ b (by omega), z0 _ (by omega) (by omega) (by omega), if_neg (by omega)]
    · rw [t0 _ _ (by omega), if_neg (by omega)]
    · rw [t1 _ _ (b+1) (by omega), z1 _ (by omega) (by omega) (by omega), if_neg (by omega)]
    · rw [t1 _ _ (b+2) (by omega)]
      by_cases e : j + 1 = 3 * M
      · rw [u3 _ (by omega), if_pos e]
      · rw [z2 _ (by omega) (by omega) (by omega), if_neg e]
    · rw [t0 _ _ (by omega), if_neg (by omega)]
  · intro j hj
    have a : P (3 * M - 1) = b + 3 := by have := hP (3 * M - 1) (by omega); omega
    rcases hP j hj with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [t1 _ _ (b+1) (by omega), u2 _ (by omega), if_pos h, if_neg (by omega)]; rfl
    · rw [t0 _ _ (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · rw [t1 _ _ (b+2) (by omega), if_neg (by omega)]
      by_cases e : j = M
      · rw [u3 _ (by omega), if_pos e]; rfl
      · rw [z2 _ (by omega) (by omega) (by omega), if_neg e]; rfl
    · rw [t1 _ _ (b+3) (by omega), z3 _ _ (le_refl _) (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · rw [t0 _ _ (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · intro j hj
    have a : P (2 * M - 1) = b + 3 := by have := hP (2 * M - 1) (by omega); omega
    rcases hP j hj with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [t1 _ _ (b+1) (by omega), u2 _ (by omega), if_pos h, if_neg (by omega)]; rfl
    · rw [t0 _ _ (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · rw [t1 _ _ (b+2) (by omega), if_neg (by omega)]
      by_cases e : j = 2 * M
      · rw [u3 _ (by omega), if_pos e]; rfl
      · rw [z2 _ (by omega) (by omega) (by omega), if_neg e]; rfl
    · rw [t1 _ _ (b+3) (by omega), z3 _ _ (le_refl _) (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · rw [t0 _ _ (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · intro j hj
    have a : P 0 + 1 = b := by have := hP 0 (by omega); omega
    rcases hP j hj with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · subst h
      rw [t1 _ _ (b-1) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_zero, h0, Polynomial.coeff_one, if_neg (by omega)]; rfl
    · rw [t0 _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · rw [t1 _ _ b (by omega), if_neg (by omega), if_neg (show ¬ (j + 1 = 3 * M) by omega)]
      by_cases e : j = 2 * M
      · rw [if_pos e, Nat.zero_add, e, u0]; rfl
      · rw [z0 _ (by omega) (by omega) (by omega), if_neg e]; rfl
    · rw [t1 _ _ (b+1) (by omega), u2 _ (by omega), if_neg (show ¬ (j = 2 * M) by omega)]
      rcases h with e | e
      · rw [if_pos e, if_neg (by omega)]; rfl
      · rw [if_pos e, if_neg (by omega)]; rfl
    · rw [t0 _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · intro j hj
    have a : P (2 * M) = b + 1 := by have := hP (2 * M) (by omega); omega
    rcases hP j hj with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [t1 _ _ b (by omega), if_pos h, if_neg (by omega), if_neg (by omega), h, Nat.add_zero, u0]; rfl
    · rw [t0 _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · rw [t1 _ _ (b+1) (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases e : j = 2 * M
      · rw [if_pos e, e, show 2 * M + 2 * M = 4 * M by ring, u1]; rfl
      · rw [z1 _ (by omega) (by omega) (by omega), if_neg e]; rfl
    · rw [t1 _ _ (b+2) (by omega), if_neg (by omega), if_neg (show ¬ (j = 2 * M) by omega)]
      by_cases e : j + 1 = 2 * M
      · rw [u3 _ (by omega), if_pos e]; rfl
      · rw [z2 _ (by omega) (by omega) (by omega), if_neg e]; rfl
    · rw [t0 _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · intro y hy j hj
    have a : P y = b + 2 := by have := hP y (by omega); omega
    rcases hP j hj with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [t0 _ _ (by omega), nA (1 ≤ j ∧ j + 2 ≤ M) _ (by omega), if_neg (by omega)]; rfl
    · rw [t1 _ _ (b+1) (by omega), top _ _ (by omega), if_neg (show ¬ (y + j + 1 = 4 * M) by omega), if_congr (and_iff_right h) rfl rfl, zero_add]
    · rw [t0 _ _ (by omega), nA (1 ≤ j ∧ j + 2 ≤ M) _ (by omega), if_neg (by omega)]; rfl
    · rw [t0 _ _ (by omega), nA (1 ≤ j ∧ j + 2 ≤ M) _ (by omega), if_neg (by omega)]; rfl
    · rw [t1 _ _ (b+2) (by omega), nA (1 ≤ j ∧ j + 2 ≤ M) _ (by omega), add_zero]
      by_cases e : y + j + 1 = 4 * M
      · rw [u3 _ e, if_pos e]
      · rw [z2 _ (by omega) (by omega) (by omega), if_neg e]
  · intro y hy1 hy2 j hj
    have a : P y = b := by have := hP y (by omega); omega
    have nB := nA (M ≤ j + 1 ∧ j ≤ 3 * M ∧ j ≠ M ∧ j + 1 ≠ 2 * M ∧ j ≠ 2 * M ∧ j + 1 ≠ 3 * M)
    have nS := nA (1 ≤ j ∧ j + 2 ≤ M)
    rcases hP j hj with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [t0 _ _ (by omega), nS _ (by omega), nB _ (by omega)]; rfl
    · rw [t1 _ _ b (by omega), top _ _ (by omega), nB _ (by omega), if_congr (and_iff_right h) rfl rfl, add_zero]
    · rw [t0 _ _ (by omega), nS _ (by omega), nB _ (by omega)]; rfl
    · rw [t0 _ _ (by omega), nS _ (by omega), nB _ (by omega)]; rfl
    · rw [t1 _ _ (b+1) (by omega), top _ _ (by omega), nS _ (by omega), if_congr (and_iff_right h) rfl rfl, zero_add]
theorem finding (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b : ℕ) (hb : 2 ≤ b) : Matrix.det (Matrix.of (fun i j : Fin (3 * 2 ^ b + 1) => c ((i : ℕ) + (j : ℕ)))) ≠ 0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ b := ⟨_, rfl⟩
  rw [← hM]
  have hM4 : 4 ≤ M := by rw [hM]; exact Nat.pow_le_pow_right (n := 2) (by norm_num) hb
  obtain ⟨P, hPd⟩ : ∃ P : ℕ → ℕ, ∀ i, P i = if i = 0 then b - 1 else if i + 2 ≤ M then b else if i = M ∨ i = 2 * M then b + 1 else if i + 1 = 2 * M ∨ i + 1 = 3 * M then b + 3 else b + 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℤ, ∀ i j, T i j = if 2 ∣ P i + P j then (c (i + j)).coeff ((P i + P j) / 2) else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hd, h1, h2, h3, h4, h5, hB, hS⟩ := stern_poly_block_entries c h0 hodd heven b M hb hM P
    (by intro i hi; have := hPd i; split_ifs at this <;> omega) T hT
  apply det_ne_zero_of_half_potential _ (fun i => P i)
  · intro i j d h
    exact hd i (by omega) j (by omega) d h
  · intro v hv
    have K := stern_block_kernel b M hb hM T (fun j => if h : j < 3 * M + 1 then v ⟨j, h⟩ else 0) h1 h2 h3 h4 h5 hB hS (by
      intro i hi
      rw [← hv ⟨i, by omega⟩, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hT, dif_pos j.2]
      rfl)
    funext j
    exact (dif_pos j.2).symm.trans (K j (Nat.lt_succ_iff.mp j.2))
