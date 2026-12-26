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

theorem stern_poly_two_pow_sub_one (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (e k : ℕ) (hk : k + 1 = 2 ^ e) : c k = Polynomial.X ^ e := by
  induction e generalizing k with
  | zero => obtain rfl : k = 0 := by simpa using hk
            simpa using h0
  | succ e ih =>
    have : 0 < 2^e := by positivity
    obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨2^e - 1, by rw [pow_succ] at hk; omega⟩
    rw [hodd, ih m (by rw [pow_succ] at hk; omega), pow_succ, mul_comm]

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

theorem stern_poly_pow_add (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (e : ℕ) :
    ∀ l, l + 1 ≤ 2 ^ (e + 1) → (∀ d, e + 3 ≤ d → (c (2 ^ (e + 3) + l)).coeff d = 0) ∧
      (l + 1 < 2 ^ (e + 1) → ((∃ t, l + 1 = 2 ^ t) → (c (2 ^ (e + 3) + l)).coeff (e + 2) = 1) ∧ ((¬ ∃ t, l + 1 = 2 ^ t) → (c (2 ^ (e + 3) + l)).coeff (e + 2) = 0)) := by
  induction e with
  | zero =>
    have c1 : c 1 = Polynomial.X := by have := hodd 0; simpa [h0] using this
    have c2 : c 2 = Polynomial.X + 1 := by have := heven 0; simpa [h0, c1] using this
    have c3 : c 3 = Polynomial.X ^ 2 := by have := hodd 1; simp only [Nat.reduceMul, Nat.reduceAdd] at this; rw [this, c1]; ring
    have c4 : c 4 = Polynomial.C 2 * Polynomial.X + 1 := by
      have := heven 1; simp only [Nat.reduceMul, Nat.reduceAdd] at this; rw [this, c1, c2, show (Polynomial.C (2:ℤ)) = 2 from rfl]; ring
    have c8 : c 8 = Polynomial.X ^ 2 + (Polynomial.C 2 * Polynomial.X + 1) := by
      have := heven 3; simp only [Nat.reduceMul, Nat.reduceAdd] at this; rw [this, c3, c4]; ring
    have c9 : c 9 = Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) := by
      have := hodd 4; simp only [Nat.reduceMul, Nat.reduceAdd] at this; rw [this, c4]
    intro l hl
    have : l = 0 ∨ l = 1 := by norm_num at hl; omega
    rcases this with rfl | rfl
    · refine ⟨fun d hd => ?_, fun _ => ⟨fun _ => ?_, fun h => absurd ⟨0, rfl⟩ h⟩⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
        norm_num
        rw [c8]
        simp [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow, show ¬ (3 + k = 2) by omega, show ¬ (1 = 3 + k) by omega]
      · norm_num
        rw [c8]
        simp [Polynomial.coeff_X, Polynomial.coeff_one]
    · refine ⟨fun d hd => ?_, fun h => by norm_num at h⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
      norm_num
      rw [c9, show 3 + k = (k + 2) + 1 by omega, Polynomial.coeff_X_mul]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]
  | succ e ih =>
    intro l hl
    have p1 : 2 ^ (e + 1 + 1) = 2 * 2 ^ (e + 1) := pow_succ' 2 (e + 1)
    have p3 : 2 ^ (e + 1 + 3) = 2 * 2 ^ (e + 3) := pow_succ' 2 (e + 3)
    have p4 : 1 ≤ 2 ^ (e + 3) := Nat.one_le_two_pow
    have p5 : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
    obtain ⟨m, hm⟩ : ∃ m, l = 0 ∨ l = 2 * m + 1 ∨ l = 2 * m + 2 := ⟨(l - 1) / 2, by omega⟩
    rcases hm with rfl | rfl | rfl
    · have key : c (2 ^ (e + 1 + 3) + 0) = c (2 ^ (e + 3) + 0) + Polynomial.X ^ (e + 3) := by
        have := heven (2 ^ (e + 3) - 1)
        rw [show 2 * (2 ^ (e + 3) - 1) + 2 = 2 ^ (e + 1 + 3) + 0 by omega, show 2 ^ (e + 3) - 1 + 1 = 2 ^ (e + 3) + 0 by omega] at this
        rw [this, stern_poly_two_pow_sub_one c h0 hodd (e + 3) (2 ^ (e + 3) - 1) (by omega)]
      have i1 := (ih 0 (by omega)).1
      refine ⟨fun d hd => ?_, fun _ => ⟨fun _ => ?_, fun h => absurd ⟨0, rfl⟩ h⟩⟩
      · rw [key, Polynomial.coeff_add, i1 d (by omega), Polynomial.coeff_X_pow, if_neg (by omega), add_zero]
      · rw [key, Polynomial.coeff_add, i1 _ (by omega), Polynomial.coeff_X_pow, if_pos (by omega), zero_add]
    · have key : c (2 ^ (e + 1 + 3) + (2 * m + 1)) = Polynomial.X * c (2 ^ (e + 3) + m) := by
        rw [← hodd]; congr 1; omega
      have i1 := ih m (by omega)
      rw [key]
      refine ⟨fun d hd => ?_, fun h => ?_⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
        rw [Polynomial.coeff_X_mul]; exact i1.1 _ (by omega)
      · rw [show e + 1 + 2 = (e + 2) + 1 by omega, Polynomial.coeff_X_mul]
        have i2 := i1.2 (by omega)
        refine ⟨fun ⟨t, ht⟩ => i2.1 ?_, fun hn => i2.2 fun ⟨t, ht⟩ => hn ⟨t + 1, by rw [pow_succ]; omega⟩⟩
        cases t with
        | zero => simp at ht
        | succ t => exact ⟨t, by rw [pow_succ] at ht; omega⟩
    · have key : c (2 ^ (e + 1 + 3) + (2 * m + 2)) = c (2 ^ (e + 3) + (m + 1)) + c (2 ^ (e + 3) + m) := by
        have := heven (2 ^ (e + 3) + m)
        rw [show 2 * (2 ^ (e + 3) + m) + 2 = 2 ^ (e + 1 + 3) + (2 * m + 2) by omega] at this
        rw [this]; rfl
      have i1 := (ih m (by omega)).1
      have i2 := (ih (m + 1) (by omega)).1
      rw [key]
      refine ⟨fun d hd => by rw [Polynomial.coeff_add, i1 d (by omega), i2 d (by omega), add_zero], fun h => ⟨fun ⟨t, ht⟩ => ?_, fun _ => by rw [Polynomial.coeff_add, i1 _ (by omega), i2 _ (by omega), add_zero]⟩⟩
      cases t with
      | zero => simp at ht
      | succ t => rw [pow_succ] at ht; omega

theorem stern_core_general (b : ℕ) (hb : 2 ≤ b) (M q : ℤ) (hq : 0 ≤ q) (hM : M = 2 ^ b) (G : ℤ → Prop) (w z : ℤ → ℤ)
  (hGs : ∀ y, G y ↔ G (4 * M - 1 - y)) (hG : ∀ y, M + q ≤ y → y ≤ 2 * M - 1 - q → G y)
  (hw : ∀ x, ¬ (q ≤ x ∧ x ≤ M - 1 - q) → w x = 0)
  (hz : ∀ x, ¬ G x → z x = 0)
  (hB : ∀ y, G y → z (4 * M - 1 - y) + ∑ s ∈ Finset.range (b + 2), w (4 * M - 1 - 2 ^ s - y) = 0)
  (hS : ∀ i, q ≤ i → i ≤ M - 1 - q → ∑ s ∈ Finset.range (b + 1), w (2 * M - 1 - 2 ^ s - i) + ∑ t ∈ Finset.range (b + 2), z (4 * M - 1 - 2 ^ t - i) = 0) :
  (∀ x, w x = 0) ∧ ∀ x, z x = 0 := by
  have hM4 : 4 ≤ M := by
    rw [hM]; calc (4:ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
  have hsm : ∀ s < b, (1:ℤ) ≤ 2 ^ s ∧ 2 * (2:ℤ) ^ s ≤ M := by
    intro s hs
    refine ⟨one_le_pow₀ (by norm_num), ?_⟩
    rw [hM, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hs
  have hA : ∀ i, q ≤ i → i ≤ M - 1 - q → w (M - 1 - i) + ∑ s ∈ Finset.range b, w (2 * M - 1 - 2 ^ s - i) = 0 := by
    intro i h1 h2
    have e := hS i h1 h2
    have g2 : G (M + i) := hG _ (by omega) (by omega)
    have g1 : G (2 * M + i) := by
      rw [hGs]; exact hG _ (by omega) (by omega)
    have e1 := hB (2 * M + i) g1
    have e2 := hB (M + i) g2
    simp only [Finset.sum_range_succ, pow_succ, ← hM] at e e1 e2
    have e3 : ∑ t ∈ Finset.range b, z (4 * M - 1 - 2 ^ t - i) = - ∑ s ∈ Finset.range b, w (2 * M - 1 - 2 ^ s - i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := hsm t (Finset.mem_range.mp ht)
      by_cases hy : G (i + 2 ^ t)
      · have e4 := hB (i + 2 ^ t) hy
        simp only [Finset.sum_range_succ, pow_succ, ← hM] at e4
        rw [Finset.sum_eq_zero (fun s hs => hw _ (by have := hsm s (Finset.mem_range.mp hs); omega)), hw (4 * M - 1 - M - (i + 2 ^ t)) (by omega)] at e4
        rw [show 4 * M - 1 - 2 ^ t - i = 4 * M - 1 - (i + 2 ^ t) by ring, show 2 * M - 1 - 2 ^ t - i = 4 * M - 1 - M * 2 - (i + 2 ^ t) by ring]
        linarith
      · have h3 : ¬ (M + q ≤ i + 2 ^ t ∧ i + 2 ^ t ≤ 2 * M - 1 - q) := fun h => hy (hG _ h.1 h.2)
        have h4 : ¬ G (4 * M - 1 - 2 ^ t - i) := by
          rw [show 4 * M - 1 - 2 ^ t - i = 4 * M - 1 - (i + 2 ^ t) by ring, ← hGs]; exact hy
        rw [hz _ h4, hw _ (by omega)]; rfl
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
  have hw0 : ∀ k : ℕ, ∀ x, M - q - k ≤ x → w x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; exact hw x (by push_cast at hx; omega)
    | succ k ih =>
      intro x hx
      by_cases hx1 : q ≤ x ∧ x ≤ M - 1 - q
      · have e := hA (M - 1 - x) (by omega) (by omega)
        rw [Finset.sum_eq_zero (fun s hs => ih _ (by have := hsm s (Finset.mem_range.mp hs); push_cast at hx; omega))] at e
        rw [show M - 1 - (M - 1 - x) = x by ring] at e
        linarith
      · exact hw x hx1
  have hwz : ∀ x, w x = 0 := fun x => hw0 (M - q - x).toNat x (by omega)
  refine ⟨hwz, fun x => ?_⟩
  by_cases hx : G x
  · have e := hB (4 * M - 1 - x) ((hGs x).1 hx)
    simp only [hwz, Finset.sum_const_zero, add_zero] at e
    rwa [show 4 * M - 1 - (4 * M - 1 - x) = x by ring] at e
  · exact hz x hx

theorem pow_two_indicator_hankel_kernel (W : ℕ → ℤ) : ∀ (q : ℕ) (_ : ∀ k t, k + 1 < 2 * q → k + 1 = 2 ^ t → W k = 1) (_ : ∀ k, k + 1 < 2 * q → (∀ t, k + 1 ≠ 2 ^ t) → W k = 0) (v : ℕ → ℤ)
    (_ : ∀ l < q, ∑ j ∈ Finset.range q, W (l + j) * v j = 0), ∀ l < q, v l = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro h1 h0 v hv l0 hl0
  have a1 : 2 ^ (Nat.log 2 (2 * q - 1)) ≤ 2 * q - 1 := Nat.pow_log_le_self 2 (by omega)
  have a2 : 2 * q - 1 < 2 ^ (Nat.log 2 (2 * q - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  generalize Nat.log 2 (2 * q - 1) = e at a1 a2
  cases e with
  | zero =>
    have : q = 1 := by norm_num at a2; omega
    subst this
    have := hv 0 (by omega)
    rw [Finset.sum_range_one, h1 _ 0 (by omega) (by norm_num), one_mul] at this
    rw [show l0 = 0 by omega]; exact this
  | succ f =>
  have pp : ∀ t, 2 ^ t ≤ 2 ^ f ∨ 2 ^ t = 2 * 2 ^ f ∨ 4 * 2 ^ f ≤ 2 ^ t := by
    intro t
    rcases Nat.lt_or_ge f t with h | h
    · rcases Nat.lt_or_ge (f + 1) t with h' | h'
      · right; right
        calc 4 * 2 ^ f = 2 ^ (f + 2) := by ring
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h'
      · right; left; rw [show t = f + 1 by omega, pow_succ']
    · left; exact Nat.pow_le_pow_right (by norm_num) h
  have hN2 : 2 ^ (f + 1) = 2 * 2 ^ f := pow_succ' 2 f
  have hN3 : 2 ^ (f + 1 + 1) = 4 * 2 ^ f := by ring
  have hN1 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  rw [hN2] at a1
  rw [hN3] at a2
  have hone : ∀ k, k + 1 = 2 * 2 ^ f → W k = 1 := fun k hk => h1 k (f + 1) (by omega) (by omega)
  have hzero : ∀ k, k + 1 < 2 * q → 2 ^ f < k + 1 → k + 1 ≠ 2 * 2 ^ f → W k = 0 :=
    fun k hk hk1 hk2 => h0 k hk fun t ht => by have := pp t; omega
  generalize 2 ^ f = N at *
  have single : ∀ l < q, 2 * N - q ≤ l → (∀ j < q, j ≠ 2 * N - 1 - l → W (l + j) * v j = 0) → v (2 * N - 1 - l) = 0 := by
    intro l hl hl2 h
    have := hv l hl
    rw [Finset.sum_eq_single_of_mem (2 * N - 1 - l) (Finset.mem_range.2 (by omega)) (fun j hj hne => h j (Finset.mem_range.1 hj) hne), hone _ (by omega), one_mul] at this
    exact this
  have mid : ∀ j, 2 * N - q ≤ j → j < N → v j = 0 := by
    intro j hj1 hj2
    have := single (2 * N - 1 - j) (by omega) (by omega) (fun k hk hne => by
      rw [hzero _ (by omega) (by omega) (by omega), zero_mul])
    rwa [show 2 * N - 1 - (2 * N - 1 - j) = j by omega] at this
  have low : ∀ j < 2 * N - q, v j = 0 := by
    refine ih (2 * N - q) (by omega) (fun k t hk ht => h1 k t (by omega) ht) (fun k hk ht => h0 k (by omega) ht) v ?_
    intro l hl
    rw [← hv l (by omega)]
    refine Finset.sum_subset (fun x hx => Finset.mem_range.2 (by have := Finset.mem_range.1 hx; omega)) fun j hj hj2 => ?_
    have j1 := Finset.mem_range.1 hj
    have j2 : ¬ j < 2 * N - q := fun h => hj2 (Finset.mem_range.2 h)
    by_cases h : j < N
    · rw [mid j (by omega) h, mul_zero]
    · rw [hzero _ (by omega) (by omega) (by omega), zero_mul]
  by_cases c1 : l0 < 2 * N - q
  · exact low _ c1
  by_cases c2 : l0 < N
  · exact mid _ (by omega) c2
  have := single (2 * N - 1 - l0) (by omega) (by omega) (fun j hj hne => by
    by_cases d1 : j < 2 * N - q
    · rw [low j d1, mul_zero]
    by_cases d2 : j < N
    · rw [mid j (by omega) d2, mul_zero]
    rw [hzero _ (by omega) (by omega) (by omega), zero_mul])
  rwa [show 2 * N - 1 - (2 * N - 1 - l0) = l0 by omega] at this

theorem stern_poly_window_coeffs (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) :
  (∀ n d, (2 * (n + 1) < M ∧ b ≤ d + 1 ∨ n + 1 < M ∧ b ≤ d ∨ n + 1 < 2 * M ∧ b + 1 ≤ d ∨ n + 1 < 4 * M ∧ b + 2 ≤ d ∨ n + 1 < 8 * M ∧ b + 3 ≤ d) → (c n).coeff d = 0) ∧
  (∀ n, 2 * (n + 1) < 3 * M → (c n).coeff b = if n + 1 = M then 1 else 0) ∧
  (∀ n, 2 * (n + 1) < 7 * M → (c n).coeff (b + 1) = if n + 1 = 2 * M ∨ n + 1 = 3 * M then 1 else 0) ∧
  (∀ n, n + 1 < 7 * M → (c n).coeff (b + 2) = if n + 1 = 4 * M ∨ n + 1 = 6 * M then 1 else 0) ∧
  (∀ l, 2 * (l + 1) < M → (∀ d, b + 1 ≤ d → (c (2 * M + l)).coeff d = 0) ∧ (∀ d, b + 2 ≤ d → (c (4 * M + l)).coeff d = 0) ∧
    ((∃ t, l + 1 = 2 ^ t) → (c (2 * M + l)).coeff b = 1 ∧ (c (4 * M + l)).coeff (b + 1) = 1) ∧
    ((¬ ∃ t, l + 1 = 2 ^ t) → (c (2 * M + l)).coeff b = 0 ∧ (c (4 * M + l)).coeff (b + 1) = 0)) := by
  have top := stern_poly_top_coeff c h0 hodd heven
  have A0 : ∀ n d, n + 1 < 2 ^ d → (c n).coeff d = 0 := by
    intro n d h
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    rw [top n d (by omega), if_neg]
    rintro ⟨t, ht, h3⟩
    have : 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) ht
    omega
  obtain ⟨g, rfl⟩ : ∃ g, b = g + 2 := ⟨b - 2, by omega⟩
  have e1 : 2 ^ (g + 1) * 2 = M := by rw [hM]; ring
  have e3 : 2 ^ (g + 3) = 2 * M := by rw [hM]; ring
  have e4 : 2 ^ (g + 4) = 4 * M := by rw [hM]; ring
  have e5 : 2 ^ (g + 5) = 8 * M := by rw [hM]; ring
  have pw : ∀ t k, t ≤ k → 2 ^ t = 2 ^ k ∨ 2 * 2 ^ t = 2 ^ k ∨ 4 * 2 ^ t ≤ 2 ^ k := by
    intro t k h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases r with _ | _ | r
    · left; rfl
    · right; left; ring
    · right; right
      calc 4 * 2 ^ t = 2 ^ (t + 2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨fun n d h => A0 n d ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_, fun l hl => ?_⟩
  · have mono : ∀ k, k ≤ d → 2 ^ k ≤ 2 ^ d := fun k hk => Nat.pow_le_pow_right (by norm_num) hk
    rcases h with h | h | h | h | h
    · have := mono (g + 1) (by omega); omega
    · have := mono (g + 2) (by omega); omega
    · have := mono (g + 3) (by omega); omega
    · have := mono (g + 4) (by omega); omega
    · have := mono (g + 5) (by omega); omega
  · rw [top n (g + 2) (by rw [show g + 2 + 1 = g + 3 by rfl]; omega)]
    refine if_congr ⟨?_, fun h => ⟨g + 2, le_rfl, by rw [show g + 2 + 1 = g + 3 by rfl]; omega⟩⟩ rfl rfl
    rintro ⟨t, ht, h3⟩
    rw [show g + 2 + 1 = g + 3 by rfl] at h3
    have := pw t _ ht
    omega
  · rw [top n (g + 2 + 1) (by rw [show g + 2 + 1 + 1 = g + 4 by rfl]; omega)]
    refine if_congr ⟨?_, fun h => ?_⟩ rfl rfl
    · rintro ⟨t, ht, h3⟩
      rw [show g + 2 + 1 + 1 = g + 4 by rfl] at h3
      have := pw t _ ht
      rw [show g + 2 + 1 = g + 3 by rfl] at this
      omega
    · rcases h with h | h
      · exact ⟨g + 3, le_rfl, by rw [show g + 2 + 1 + 1 = g + 4 by rfl]; omega⟩
      · exact ⟨g + 2, by omega, by rw [show g + 2 + 1 + 1 = g + 4 by rfl]; omega⟩
  · rw [top n (g + 2 + 2) (by rw [show g + 2 + 2 + 1 = g + 5 by rfl]; omega)]
    refine if_congr ⟨?_, fun h => ?_⟩ rfl rfl
    · rintro ⟨t, ht, h3⟩
      rw [show g + 2 + 2 + 1 = g + 5 by rfl] at h3
      have := pw t _ ht
      rw [show g + 2 + 2 = g + 4 by rfl] at this
      omega
    · rcases h with h | h
      · exact ⟨g + 4, le_rfl, by rw [show g + 2 + 2 + 1 = g + 5 by rfl]; omega⟩
      · exact ⟨g + 3, by omega, by rw [show g + 2 + 2 + 1 = g + 5 by rfl]; omega⟩
  · have i1 := stern_poly_pow_add c h0 hodd heven g l (by omega)
    have i2 := stern_poly_pow_add c h0 hodd heven (g + 1) l (by rw [show g + 1 + 1 = g + 2 by rfl]; omega)
    rw [e3] at i1
    rw [show g + 1 + 3 = g + 4 by rfl, e4] at i2
    have j1 := i1.2 (by omega)
    have j2 := i2.2 (by rw [show g + 1 + 1 = g + 2 by rfl]; omega)
    exact ⟨fun d hd => i1.1 d (by omega), fun d hd => i2.1 d (by omega), fun h => ⟨j1.1 h, j2.1 h⟩, fun h => ⟨j1.2 h, j2.2 h⟩⟩

set_option maxHeartbeats 1000000 in
theorem stern_lower_potential_exists (b M q : ℕ) (hb : 2 ≤ b) (hqM : 4 * q ≤ M) : ∃ P : ℕ → ℕ, ∀ i < 3 * M - q, (i < q ∧ P i + 1 = b) ∨ (q ≤ i ∧ i + q < M ∧ P i = b) ∨ (M ≤ i + q ∧ i < M + q ∧ P i = b + 1) ∨ (M + q ≤ i ∧ i + q < 2 * M ∧ P i = b + 2) ∨ (2 * M ≤ i + q ∧ i < 2 * M ∧ P i = b + 3) ∨ (2 * M ≤ i ∧ i < 2 * M + q ∧ P i = b + 1) ∨ (2 * M + q ≤ i ∧ P i = b + 2) := by
  refine ⟨fun i => if i < q then b - 1 else if i + q < M then b else if i < M + q then b + 1 else if i + q < 2 * M then b + 2 else if i < 2 * M then b + 3 else if i < 2 * M + q then b + 1 else b + 2, fun i hi => ?_⟩
  dsimp only
  split_ifs <;> omega

theorem stern_lower_kernel (b M q : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hq : 1 ≤ q) (hqM : 4 * q ≤ M) (T : ℕ → ℕ → ℤ) (V W : ℕ → ℤ)
  (hW1 : ∀ k t, k + 1 < 2 * q → k + 1 = 2 ^ t → W k = 1) (hW0 : ∀ k, k + 1 < 2 * q → (∀ t, k + 1 ≠ 2 ^ t) → W k = 0)
  (hR : ∀ l < q, ∀ j < 3 * M - q, T (M + l) j = if j + l + 1 = M then 1 else 0)
  (hD : ∀ l < q, ∀ j < 3 * M - q, T (2 * M - 1 - l) j = (if j = l then 1 else 0) + if j = 2 * M + l then 1 else 0)
  (hL : ∀ l < q, ∀ j < 3 * M - q, T (M - 1 - l) j = (if j = l then 1 else 0) + (if j = M + l then 1 else 0) + if j = 2 * M + l then 1 else 0)
  (hE : ∀ l < q, ∀ j < 3 * M - q, T l j = (if j + l + 1 = M then 1 else 0) + (if j + l + 1 = 2 * M then 1 else 0) + if 2 * M ≤ j ∧ j < 2 * M + q then W (l + j - 2 * M) else 0)
  (hU : ∀ l < q, ∀ j < 3 * M - q, T (2 * M + l) j = (if j + l + 1 = M then 1 else 0) + (if j + l + 1 = 2 * M then 1 else 0) + (if 0 ≤ j ∧ j < 0 + q then W (l + j) else 0) + if 2 * M ≤ j ∧ j < 2 * M + q then W (l + j - 2 * M) else 0)
  (hB : ∀ y, ((M + q ≤ y ∧ y + q < 2 * M) ∨ (2 * M + q ≤ y ∧ y + q < 3 * M)) → ∀ j < 3 * M - q,
    T y j = (if y + j + 1 = 4 * M then 1 else 0) + if (q ≤ j ∧ j + q < M) ∧ ∃ t ≤ b + 1, y + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0)
  (hS : ∀ i, q ≤ i → i + q < M → ∀ j < 3 * M - q,
    T i j = (if (q ≤ j ∧ j + q < M) ∧ ∃ t ≤ b, i + j + 1 + 2 ^ t = 2 ^ (b + 1) then 1 else 0) + if ((M + q ≤ j ∧ j + q < 2 * M) ∨ (2 * M + q ≤ j ∧ j + q < 3 * M)) ∧ ∃ t ≤ b + 1, i + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0)
  (hrow : ∀ i < 3 * M - q, ∑ j ∈ Finset.range (3 * M - q), T i j * V j = 0) : ∀ j < 3 * M - q, V j = 0 := by
  have aux : ∀ (S E : Prop) {_ : Decidable E} {_ : Decidable (S ∧ E)} (x y : ℤ), (S → x = y) → (¬ S → x = 0) → (if E then (1:ℤ) else 0) * x = (if S ∧ E then (1:ℤ) else 0) * y := by
    intro S E _ _ x y a a'
    by_cases s : S
    · rw [a s]; by_cases e : E
      · rw [if_pos e, if_pos ⟨s, e⟩]
      · rw [if_neg e, if_neg (fun h => e h.2)]
    · rw [a' s, if_neg (c := S ∧ E) (fun h => s h.1), mul_zero, zero_mul]
  have sg : ∀ a < 3 * M - q, ∀ p : ℕ → Prop, ∀ _ : DecidablePred p, (∀ j, p j ↔ j = a) → ∑ j ∈ Finset.range (3 * M - q), (if p j then (1:ℤ) else 0) * V j = V a := by
    intro a ha p _ hp
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.2 ha)]
    · rw [if_pos ((hp a).2 rfl), one_mul]
    · intro j _ hj
      rw [if_neg (fun h => hj ((hp j).1 h)), zero_mul]
  have sh : ∀ a, a + q ≤ 3 * M - q → ∀ f : ℕ → ℤ, ∑ j ∈ Finset.range (3 * M - q), (if a ≤ j ∧ j < a + q then f j else 0) * V j = ∑ j ∈ Finset.range q, f (a + j) * V (a + j) := by
    intro a ha f
    have h1 : ∑ j ∈ Finset.Ico a (a + q), (if a ≤ j ∧ j < a + q then f j else 0) * V j = ∑ j ∈ Finset.range (3 * M - q), (if a ≤ j ∧ j < a + q then f j else 0) * V j := by
      refine Finset.sum_subset (fun x hx => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hx; omega)) fun x _ hx => ?_
      rw [if_neg (fun h => hx (Finset.mem_Ico.2 h)), zero_mul]
    rw [← h1, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [if_pos (by omega)]
  have mem : ∀ {j}, j ∈ Finset.range (3 * M - q) → j < 3 * M - q := fun h => Finset.mem_range.1 h
  have eR : ∀ l < q, V (M - 1 - l) = 0 := by
    intro l hl
    have e := hrow (M + l) (by omega)
    rwa [Finset.sum_congr rfl (fun j hj => by rw [hR l hl j (mem hj)]), sg (M - 1 - l) (by omega) _ _ (fun j => by omega)] at e
  have eD : ∀ l < q, V l + V (2 * M + l) = 0 := by
    intro l hl
    have e := hrow (2 * M - 1 - l) (by omega)
    rwa [Finset.sum_congr rfl (fun j hj => by rw [hD l hl j (mem hj), add_mul]), Finset.sum_add_distrib, sg l (by omega) _ _ (fun j => by omega), sg (2 * M + l) (by omega) _ _ (fun j => by omega)] at e
  have eL : ∀ l < q, V l + V (M + l) + V (2 * M + l) = 0 := by
    intro l hl
    have e := hrow (M - 1 - l) (by omega)
    rwa [Finset.sum_congr rfl (fun j hj => by rw [hL l hl j (mem hj), add_mul, add_mul]), Finset.sum_add_distrib, Finset.sum_add_distrib, sg l (by omega) _ _ (fun j => by omega), sg (M + l) (by omega) _ _ (fun j => by omega), sg (2 * M + l) (by omega) _ _ (fun j => by omega)] at e
  have shU : ∀ l, ∑ j ∈ Finset.range (3 * M - q), (if 2 * M ≤ j ∧ j < 2 * M + q then W (l + j - 2 * M) else 0) * V j = ∑ j ∈ Finset.range q, W (l + j) * V (2 * M + j) := by
    intro l
    rw [sh (2 * M) (by omega) (fun j => W (l + j - 2 * M))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show l + (2 * M + j) - 2 * M = l + j by omega]
  have eE : ∀ l < q, V (M - 1 - l) + V (2 * M - 1 - l) + ∑ j ∈ Finset.range q, W (l + j) * V (2 * M + j) = 0 := by
    intro l hl
    have e := hrow l (by omega)
    rwa [Finset.sum_congr rfl (fun j hj => by rw [hE l hl j (mem hj), add_mul, add_mul]), Finset.sum_add_distrib, Finset.sum_add_distrib, sg (M - 1 - l) (by omega) _ _ (fun j => by omega), sg (2 * M - 1 - l) (by omega) _ _ (fun j => by omega), shU] at e
  have eU : ∀ l < q, V (M - 1 - l) + V (2 * M - 1 - l) + ∑ j ∈ Finset.range q, W (l + j) * V j + ∑ j ∈ Finset.range q, W (l + j) * V (2 * M + j) = 0 := by
    intro l hl
    have e := hrow (2 * M + l) (by omega)
    rw [Finset.sum_congr rfl (fun j hj => by rw [hU l hl j (mem hj), add_mul, add_mul, add_mul]), Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sg (M - 1 - l) (by omega) _ _ (fun j => by omega), sg (2 * M - 1 - l) (by omega) _ _ (fun j => by omega), shU, sh 0 (by omega) (fun j => W (l + j))] at e
    simpa only [zero_add] using e
  have eN : ∀ l, ∑ j ∈ Finset.range q, W (l + j) * V j = - ∑ j ∈ Finset.range q, W (l + j) * V (2 * M + j) := by
    intro l
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show V j = - V (2 * M + j) by have := eD j (Finset.mem_range.1 hj); linarith, mul_neg]
  have zU : ∀ l < q, V (2 * M + l) = 0 :=
    pow_two_indicator_hankel_kernel W q hW1 hW0 (fun l => V (2 * M + l)) (fun l hl => by
      have a1 := eE l hl
      have a2 := eU l hl
      rw [eN] at a2
      linarith)
  have q1 : (2:ℤ) ^ (b + 1) = 2 * M := by rw [hM]; push_cast; ring
  have q2 : (2:ℤ) ^ (b + 1 + 1) = 4 * M := by rw [hM]; push_cast; ring
  obtain ⟨G, hGd⟩ : ∃ G : ℤ → Prop, ∀ x, G x ↔ (((M:ℤ) + q ≤ x ∧ x + q < 2 * M) ∨ (2 * (M:ℤ) + q ≤ x ∧ x + q < 3 * M)) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w : ℤ → ℤ, ∀ x, w x = if (q:ℤ) ≤ x ∧ x ≤ (M:ℤ) - 1 - q then V x.toNat else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z : ℤ → ℤ, ∀ x, z x = if (((M:ℤ) + q ≤ x ∧ x + q < 2 * M) ∨ (2 * (M:ℤ) + q ≤ x ∧ x + q < 3 * M)) then V x.toNat else 0 := ⟨_, fun _ => rfl⟩
  have wS : ∀ j : ℕ, (q ≤ j ∧ j + q < M) → w j = V j := fun j h => by
    rw [hwd, if_pos (by omega), Int.toNat_natCast]
  have wN : ∀ j : ℕ, ¬ (q ≤ j ∧ j + q < M) → w j = 0 := fun j h => by
    rw [hwd, if_neg (by omega)]
  have zS : ∀ j : ℕ, ((M + q ≤ j ∧ j + q < 2 * M) ∨ (2 * M + q ≤ j ∧ j + q < 3 * M)) → z j = V j := fun j h => by
    rw [hzd, if_pos (by omega), Int.toNat_natCast]
  have zN : ∀ j : ℕ, ¬ ((M + q ≤ j ∧ j + q < 2 * M) ∨ (2 * M + q ≤ j ∧ j + q < 3 * M)) → z j = 0 := fun j h => by
    rw [hzd, if_neg (by omega)]
  have core := stern_core_general b hb (M:ℤ) (q:ℤ) (by omega) (by rw [hM]; push_cast; ring) G w z
    (fun y => by rw [hGd, hGd]; omega) (fun y h1 h2 => by rw [hGd]; omega)
    (fun x hx => by rw [hwd, if_neg hx]) (fun x hx => by rw [hzd, if_neg (fun h => hx ((hGd x).2 h))])
    (by
      intro y hy
      rw [hGd] at hy
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
      have s1 := stern_ones_sum (3 * M - q) (b + 1) m w (fun x hx => by rw [hwd, if_neg (by omega)])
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
      have s1 := stern_ones_sum (3 * M - q) b m w (fun x hx => by rw [hwd, if_neg (by omega)])
      have s2 := stern_ones_sum (3 * M - q) (b + 1) m z (fun x hx => by rw [hzd, if_neg (by omega)])
      rw [q1] at s1
      rw [q2] at s2
      rw [← s1, ← s2, ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (hrow m (by omega))
      rw [hS m (by omega) (by omega) j (mem hj), add_mul]
      exact congrArg₂ (· + ·) (aux _ _ _ _ (wS j) (wN j)) (aux _ _ _ _ (zS j) (zN j)))
  intro j hj
  by_cases c1 : q ≤ j ∧ j + q < M
  · rw [← wS j c1]; exact core.1 _
  by_cases c2 : ((M + q ≤ j ∧ j + q < 2 * M) ∨ (2 * M + q ≤ j ∧ j + q < 3 * M))
  · rw [← zS j c2]; exact core.2 _
  by_cases d1 : j < q
  · have := eD j d1; have := zU j d1; linarith
  by_cases d2 : j < M
  · have := eR (M - 1 - j) (by omega)
    rwa [show M - 1 - (M - 1 - j) = j by omega] at this
  by_cases d3 : j < M + q
  · have a1 := eD (j - M) (by omega); have a2 := eL (j - M) (by omega)
    rw [show M + (j - M) = j by omega] at a2
    linarith
  by_cases d4 : j < 2 * M
  · have a1 := eU (2 * M - 1 - j) (by omega)
    rw [eN, eR _ (by omega), show 2 * M - 1 - (2 * M - 1 - j) = j by omega] at a1
    linarith
  · have := zU (j - 2 * M) (by omega)
    rwa [show 2 * M + (j - 2 * M) = j by omega] at this

set_option maxHeartbeats 2000000 in
theorem stern_lower_deg (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M q : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hq : 1 ≤ q) (hqM : 4 * q ≤ M) (P : ℕ → ℕ)
  (hP : ∀ i < 3 * M - q, (i < q ∧ P i + 1 = b) ∨ (q ≤ i ∧ i + q < M ∧ P i = b) ∨ (M ≤ i + q ∧ i < M + q ∧ P i = b + 1) ∨ (M + q ≤ i ∧ i + q < 2 * M ∧ P i = b + 2) ∨ (2 * M ≤ i + q ∧ i < 2 * M ∧ P i = b + 3) ∨ (2 * M ≤ i ∧ i < 2 * M + q ∧ P i = b + 1) ∨ (2 * M + q ≤ i ∧ P i = b + 2)) :
  ∀ i < 3 * M - q, ∀ j < 3 * M - q, ∀ d, P i + P j < 2 * d → (c (i + j)).coeff d = 0 := by
  obtain ⟨A, F, G, H, L⟩ := stern_poly_window_coeffs c h0 hodd heven b M hb hM
  clear hM F L
  intro i hi j hj d hd
  have pi := hP i hi
  have pj := hP j hj
  clear hP
  have hdb : b ≤ d := by omega
  rcases (by omega : d = b ∨ d = b + 1 ∨ d = b + 2 ∨ b + 3 ≤ d) with h | h | h | h
  · subst h
    have : i + j + 1 < M := by
      rcases pi with pi | pi | pi | pi | pi | pi | pi <;> rcases pj with pj | pj | pj | pj | pj | pj | pj <;> omega
    exact A _ _ (Or.inr (Or.inl ⟨this, le_refl _⟩))
  · subst h
    have : 2 * (i + j + 1) < 7 * M ∧ i + j + 1 ≠ 2 * M ∧ i + j + 1 ≠ 3 * M := by
      rcases pi with pi | pi | pi | pi | pi | pi | pi <;> rcases pj with pj | pj | pj | pj | pj | pj | pj <;> omega
    rw [G _ this.1, if_neg (by omega)]
  · subst h
    have : i + j + 1 ≠ 4 * M := by
      rcases pi with pi | pi | pi | pi | pi | pi | pi <;> rcases pj with pj | pj | pj | pj | pj | pj | pj <;> omega
    rw [H _ (by omega), if_neg (by omega)]
  · exact A _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))))

theorem stern_T_eval (P : ℕ → ℕ) (c : ℕ → Polynomial ℤ) (T : ℕ → ℕ → ℤ) (hT : ∀ i j, T i j = if 2 ∣ P i + P j then (c (i + j)).coeff ((P i + P j) / 2) else 0) (i j : ℕ) :
    (∀ e, P i + P j = 2 * e → T i j = (c (i + j)).coeff e) ∧ ((P i + P j) % 2 = 1 → T i j = 0) := by
  constructor
  · intro e he
    rw [hT, if_pos ⟨e, he⟩, he, Nat.mul_div_cancel_left _ (by norm_num)]
  · intro h
    rw [hT, if_neg (by omega)]

theorem stern_lower_row_R (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M q : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hq : 1 ≤ q) (hqM : 4 * q ≤ M) (P : ℕ → ℕ)
  (hP : ∀ i < 3 * M - q, (i < q ∧ P i + 1 = b) ∨ (q ≤ i ∧ i + q < M ∧ P i = b) ∨ (M ≤ i + q ∧ i < M + q ∧ P i = b + 1) ∨ (M + q ≤ i ∧ i + q < 2 * M ∧ P i = b + 2) ∨ (2 * M ≤ i + q ∧ i < 2 * M ∧ P i = b + 3) ∨ (2 * M ≤ i ∧ i < 2 * M + q ∧ P i = b + 1) ∨ (2 * M + q ≤ i ∧ P i = b + 2))
  (T : ℕ → ℕ → ℤ) (hT : ∀ i j, T i j = if 2 ∣ P i + P j then (c (i + j)).coeff ((P i + P j) / 2) else 0) :
  (∀ l < q, ∀ j < 3 * M - q, T (M + l) j = if j + l + 1 = M then 1 else 0) ∧
  (∀ l < q, ∀ j < 3 * M - q, T (2 * M - 1 - l) j = (if j = l then 1 else 0) + if j = 2 * M + l then 1 else 0) ∧
  (∀ l < q, ∀ j < 3 * M - q, T (M - 1 - l) j = (if j = l then 1 else 0) + (if j = M + l then 1 else 0) + if j = 2 * M + l then 1 else 0) := by
  obtain ⟨hA, hF, hG, hH, -⟩ := stern_poly_window_coeffs c h0 hodd heven b M hb hM
  refine ⟨?_, ?_, ?_⟩
  · intro l hl j hj
    have hi := hP (M + l) (by omega)
    obtain ⟨tev, todd⟩ := stern_T_eval P c T hT (M + l) j
    rcases hP j hj with h | h | h | h | h | h | h <;> rcases hi with g | g | g | g | g | g | g <;>
    first
      | omega
      | (rw [todd (by omega)]; split_ifs <;> omega)
      | (rw [tev b (by omega), hF _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+1) (by omega), hG _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+2) (by omega), hH _ (by omega)]; split_ifs <;> omega)
      | (rw [tev _ (by omega), hA _ _ (by omega)]; split_ifs <;> omega)
  · intro l hl j hj
    have hi := hP (2 * M - 1 - l) (by omega)
    obtain ⟨tev, todd⟩ := stern_T_eval P c T hT (2 * M - 1 - l) j
    rcases hP j hj with h | h | h | h | h | h | h <;> rcases hi with g | g | g | g | g | g | g <;>
    first
      | omega
      | (rw [todd (by omega)]; split_ifs <;> omega)
      | (rw [tev b (by omega), hF _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+1) (by omega), hG _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+2) (by omega), hH _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+3) (by omega), hA _ _ (by omega)]; split_ifs <;> omega)
  · intro l hl j hj
    have hi := hP (M - 1 - l) (by omega)
    obtain ⟨tev, todd⟩ := stern_T_eval P c T hT (M - 1 - l) j
    rcases hP j hj with h | h | h | h | h | h | h <;> rcases hi with g | g | g | g | g | g | g <;>
    first
      | omega
      | (rw [todd (by omega)]; split_ifs <;> omega)
      | (rw [tev b (by omega), hF _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+1) (by omega), hG _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+2) (by omega), hH _ (by omega)]; split_ifs <;> omega)

theorem stern_lower_row_SB (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M q : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hq : 1 ≤ q) (hqM : 4 * q ≤ M) (P : ℕ → ℕ)
  (hP : ∀ i < 3 * M - q, (i < q ∧ P i + 1 = b) ∨ (q ≤ i ∧ i + q < M ∧ P i = b) ∨ (M ≤ i + q ∧ i < M + q ∧ P i = b + 1) ∨ (M + q ≤ i ∧ i + q < 2 * M ∧ P i = b + 2) ∨ (2 * M ≤ i + q ∧ i < 2 * M ∧ P i = b + 3) ∨ (2 * M ≤ i ∧ i < 2 * M + q ∧ P i = b + 1) ∨ (2 * M + q ≤ i ∧ P i = b + 2))
  (T : ℕ → ℕ → ℤ) (hT : ∀ i j, T i j = if 2 ∣ P i + P j then (c (i + j)).coeff ((P i + P j) / 2) else 0) :
  (∀ y, ((M + q ≤ y ∧ y + q < 2 * M) ∨ (2 * M + q ≤ y ∧ y + q < 3 * M)) → ∀ j < 3 * M - q,
    T y j = (if y + j + 1 = 4 * M then 1 else 0) + if (q ≤ j ∧ j + q < M) ∧ ∃ t ≤ b + 1, y + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0) ∧
  (∀ i, q ≤ i → i + q < M → ∀ j < 3 * M - q,
    T i j = (if (q ≤ j ∧ j + q < M) ∧ ∃ t ≤ b, i + j + 1 + 2 ^ t = 2 ^ (b + 1) then 1 else 0) + if ((M + q ≤ j ∧ j + q < 2 * M) ∨ (2 * M + q ≤ j ∧ j + q < 3 * M)) ∧ ∃ t ≤ b + 1, i + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0) := by
  obtain ⟨hA, hF, hG, hH, -⟩ := stern_poly_window_coeffs c h0 hodd heven b M hb hM
  have h2 : 2 ^ (b + 1) = 2 * M := by rw [hM]; ring
  have h4 : 2 ^ (b + 1 + 1) = 4 * M := by rw [hM]; ring
  have top := stern_poly_top_coeff c h0 hodd heven
  refine ⟨?_, ?_⟩
  · intro y hy j hj
    have hi := hP y (by omega)
    obtain ⟨tev, todd⟩ := stern_T_eval P c T hT y j
    simp only [ite_and]
    rcases hP j hj with h | h | h | h | h | h | h <;> rcases hi with g | g | g | g | g | g | g <;>
    first
      | omega
      | (rw [todd (by omega)]; split_ifs <;> first | omega | contradiction)
      | (rw [tev (b+1) (by omega), top (y+j) (b+1) (by omega)]; split_ifs <;> first | omega | contradiction)
      | (rw [tev (b+2) (by omega), hH _ (by omega)]; split_ifs <;> first | omega | contradiction)
  · intro i hi1 hi2 j hj
    have hi := hP i (by omega)
    obtain ⟨tev, todd⟩ := stern_T_eval P c T hT i j
    simp only [ite_and]
    rcases hP j hj with h | h | h | h | h | h | h <;> rcases hi with g | g | g | g | g | g | g <;>
    first
      | omega
      | (rw [todd (by omega)]; split_ifs <;> first | omega | contradiction)
      | (rw [tev b (by omega), top (i+j) b (by omega)]; split_ifs <;> first | omega | contradiction)
      | (rw [tev (b+1) (by omega), top (i+j) (b+1) (by omega)]; split_ifs <;> first | omega | contradiction)

theorem stern_lower_row_EU (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M q : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hq : 1 ≤ q) (hqM : 4 * q ≤ M) (P : ℕ → ℕ)
  (hP : ∀ i < 3 * M - q, (i < q ∧ P i + 1 = b) ∨ (q ≤ i ∧ i + q < M ∧ P i = b) ∨ (M ≤ i + q ∧ i < M + q ∧ P i = b + 1) ∨ (M + q ≤ i ∧ i + q < 2 * M ∧ P i = b + 2) ∨ (2 * M ≤ i + q ∧ i < 2 * M ∧ P i = b + 3) ∨ (2 * M ≤ i ∧ i < 2 * M + q ∧ P i = b + 1) ∨ (2 * M + q ≤ i ∧ P i = b + 2))
  (T : ℕ → ℕ → ℤ) (hT : ∀ i j, T i j = if 2 ∣ P i + P j then (c (i + j)).coeff ((P i + P j) / 2) else 0) (W : ℕ → ℤ) (hW : ∀ k, W k = (c (2 * M + k)).coeff b) :
  (∀ l < q, ∀ j < 3 * M - q, T l j = (if j + l + 1 = M then 1 else 0) + (if j + l + 1 = 2 * M then 1 else 0) + if 2 * M ≤ j ∧ j < 2 * M + q then W (l + j - 2 * M) else 0) ∧
  (∀ l < q, ∀ j < 3 * M - q, T (2 * M + l) j = (if j + l + 1 = M then 1 else 0) + (if j + l + 1 = 2 * M then 1 else 0) + (if 0 ≤ j ∧ j < 0 + q then W (l + j) else 0) + if 2 * M ≤ j ∧ j < 2 * M + q then W (l + j - 2 * M) else 0) := by
  obtain ⟨hA, hF, hG, hH, hL⟩ := stern_poly_window_coeffs c h0 hodd heven b M hb hM
  have h4 : ∀ k, 2 * (k + 1) < M → (c (4 * M + k)).coeff (b + 1) = W k := by
    intro k hk
    rw [hW]
    obtain ⟨-, -, e1, e2⟩ := hL k hk
    by_cases hx : ∃ t, k + 1 = 2 ^ t
    · rw [(e1 hx).1, (e1 hx).2]
    · rw [(e2 hx).1, (e2 hx).2]
  refine ⟨?_, ?_⟩
  · intro l hl j hj
    have hi := hP l (by omega)
    obtain ⟨tev, todd⟩ := stern_T_eval P c T hT l j
    rcases hP j hj with h | h | h | h | h | h | h <;> rcases hi with g | g | g | g | g | g | g <;>
    first
      | omega
      | (rw [todd (by omega)]; split_ifs <;> omega)
      | (rw [tev b (by omega), hF _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+1) (by omega), hG _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b-1) (by omega), hA _ _ (by omega)]; split_ifs <;> omega)
      | (rw [tev b (by omega), hW, show 2 * M + (l + j - 2 * M) = l + j by omega]; split_ifs <;> first | omega | ring)
  · intro l hl j hj
    have hi := hP (2 * M + l) (by omega)
    obtain ⟨tev, todd⟩ := stern_T_eval P c T hT (2 * M + l) j
    rcases hP j hj with h | h | h | h | h | h | h <;> rcases hi with g | g | g | g | g | g | g <;>
    first
      | omega
      | (rw [todd (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+1) (by omega), hG _ (by omega)]; split_ifs <;> omega)
      | (rw [tev (b+2) (by omega), hH _ (by omega)]; split_ifs <;> omega)
      | (rw [tev b (by omega), hW, show 2 * M + l + j = 2 * M + (l + j) by omega]; split_ifs <;> first | omega | ring)
      | (rw [tev (b+1) (by omega), show 2 * M + l + j = 4 * M + (l + j - 2 * M) by omega, h4 _ (by omega)]; split_ifs <;> first | omega | ring)
theorem finding (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (hqM : 4 * q ≤ 2 ^ b) : Matrix.det (Matrix.of (fun i j : Fin (3 * 2 ^ b - q) => c ((i : ℕ) + (j : ℕ)))) ≠ 0 := by
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ b := ⟨_, rfl⟩
  rw [← hM]
  rw [← hM] at hqM
  obtain ⟨P, hP⟩ := stern_lower_potential_exists b M q hb hqM
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℤ, ∀ i j, T i j = if 2 ∣ P i + P j then (c (i + j)).coeff ((P i + P j) / 2) else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℤ, ∀ k, W k = (c (2 * M + k)).coeff b := ⟨_, fun _ => rfl⟩
  obtain ⟨-, -, -, -, hL⟩ := stern_poly_window_coeffs c h0 hodd heven b M hb hM
  obtain ⟨hR, hD, hLr⟩ := stern_lower_row_R c h0 hodd heven b M q hb hM hq hqM P hP T hT
  obtain ⟨hB, hS⟩ := stern_lower_row_SB c h0 hodd heven b M q hb hM hq hqM P hP T hT
  obtain ⟨hE, hU⟩ := stern_lower_row_EU c h0 hodd heven b M q hb hM hq hqM P hP T hT W hW
  have hdeg := stern_lower_deg c h0 hodd heven b M q hb hM hq hqM P hP
  apply det_ne_zero_of_half_potential _ (fun i => P i)
  · intro i j d h
    exact hdeg i i.2 j j.2 d h
  · intro v hv
    have K := stern_lower_kernel b M q hb hM hq hqM T (fun j => if h : j < 3 * M - q then v ⟨j, h⟩ else 0) W
      (by
        intro k t hk ht
        rw [hW]
        exact ((hL k (by omega)).2.2.1 ⟨t, ht⟩).1)
      (by
        intro k hk ht
        rw [hW]
        exact ((hL k (by omega)).2.2.2 (fun ⟨t, h⟩ => ht t h)).1)
      hR hD hLr hE hU hB hS (by
      intro i hi
      rw [← hv ⟨i, hi⟩, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hT, dif_pos j.2]
      rfl)
    funext j
    exact (dif_pos j.2).symm.trans (K j j.2)
