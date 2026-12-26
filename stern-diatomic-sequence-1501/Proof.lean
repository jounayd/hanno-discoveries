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

theorem halfint_potential_det_ne_zero (n : ℕ) (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)) (P : Fin n → ℕ)
    (hdeg : ∀ i j d, P i + P j < 2 * d → (M i j).coeff d = 0)
    (hker : ∀ x : Fin n → ℤ, (∀ i, ∑ j, (if (P i + P j) % 2 = 0 then (M i j).coeff ((P i + P j) / 2) else 0) * x j = 0) → ∀ j, x j = 0) :
    M.det ≠ 0 := by
  have mem : ∀ (a b m : ℕ), (a, b) ∈ Finset.HasAntidiagonal.antidiagonal m ↔ a + b = m := fun a b m => Finset.HasAntidiagonal.mem_antidiagonal
  intro hd
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  let S := Finset.univ.filter (fun j => v j ≠ 0)
  obtain ⟨j1, hj1, hmax⟩ := S.exists_max_image (fun j => 2 * (v j).natDegree + P j) ⟨j0, by simp [S, hj0]⟩
  set D := 2 * (v j1).natDegree + P j1 with hD
  have hvD : ∀ j d, D < 2 * d + P j → (v j).coeff d = 0 := by
    intro j d h
    by_cases h0 : v j = 0
    · rw [h0]; rfl
    · have := hmax j (by simp [S, h0])
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      change 2 * (v j).natDegree + P j ≤ 2 * (v j1).natDegree + P j1 at this; omega
  let x : Fin n → ℤ := fun j => if P j ≤ D ∧ (D - P j) % 2 = 0 then (v j).coeff ((D - P j)/2) else 0
  have hx := hker x ?_ j1
  · simp only [x] at hx
    rw [if_pos (by omega)] at hx
    have : (D - P j1)/2 = (v j1).natDegree := by omega
    rw [this] at hx
    simp only [S, Finset.mem_filter] at hj1
    exact hj1.2 (Polynomial.leadingCoeff_eq_zero.mp hx)
  · intro i
    by_cases hp : (P i + D) % 2 = 0
    · have h1 : (∑ j, M i j * v j).coeff ((P i + D)/2) = 0 := by
        have := congrFun hMv i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [this]; rfl
      rw [Polynomial.finsetSum_coeff] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.coeff_mul]
      by_cases hq : P j ≤ D ∧ (D - P j) % 2 = 0
      · simp only [x, if_pos hq]
        rw [if_pos (by omega)]
        rw [Finset.sum_eq_single ((P i + P j)/2, (D - P j)/2)]
        · rintro ⟨a, b⟩ hab hne
          rw [mem] at hab
          change (M i j).coeff a * (v j).coeff b = 0
          by_cases ha : P i + P j < 2 * a
          · rw [hdeg i j a ha, zero_mul]
          · have hb : D < 2 * b + P j := by
              by_contra hb
              exact hne (Prod.ext (by change a = (P i + P j)/2; omega) (by change b = (D - P j)/2; omega))
            rw [hvD j b hb, mul_zero]
        · intro h; exact absurd ((mem _ _ _).mpr (by omega)) h
      · simp only [x, if_neg hq, mul_zero]
        symm
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [mem] at hab
        change (M i j).coeff a * (v j).coeff b = 0
        by_cases ha : P i + P j < 2 * a
        · rw [hdeg i j a ha, zero_mul]
        · have hb : D < 2 * b + P j := by omega
          rw [hvD j b hb, mul_zero]
    · apply Finset.sum_eq_zero
      intro j _
      simp only [x]
      split_ifs <;> first | omega | simp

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

theorem stern_core_upper (b : ℕ) (M r : ℤ) (hM : M = 2 ^ b) (hr : 1 ≤ r) (hrM : 4 * r ≤ M) (w z : ℤ → ℤ)
  (hw : ∀ x, ¬ (r ≤ x ∧ x < M - r) → w x = 0)
  (hz : ∀ x, ¬ ((M - r ≤ x ∧ x < M) ∨ (M + r ≤ x ∧ x < 2 * M - r) ∨ (2 * M + r ≤ x ∧ x < 3 * M - r) ∨ (3 * M ≤ x ∧ x < 3 * M + r)) → z x = 0)
  (hB : ∀ y, ((M - r ≤ y ∧ y < M) ∨ (M + r ≤ y ∧ y < 2 * M - r) ∨ (2 * M + r ≤ y ∧ y < 3 * M - r) ∨ (3 * M ≤ y ∧ y < 3 * M + r)) →
    z (4 * M - 1 - y) + ∑ s ∈ Finset.range (b + 2), w (4 * M - 1 - 2 ^ s - y) = 0)
  (hS : ∀ i, r ≤ i → i < M - r → ∑ s ∈ Finset.range (b + 1), w (2 * M - 1 - 2 ^ s - i) + ∑ t ∈ Finset.range (b + 2), z (4 * M - 1 - 2 ^ t - i) = 0) :
  (∀ x, w x = 0) ∧ ∀ x, z x = 0 := by
  have hb1 : (2:ℤ) ^ (b + 1) = 2 * M := by rw [hM, pow_succ]; ring
  have P : ∀ s ∈ Finset.range b, (1:ℤ) ≤ 2 ^ s ∧ 2 * (2:ℤ) ^ s ≤ M := by
    intro s hs
    rw [Finset.mem_range] at hs
    constructor
    · exact one_le_pow₀ (by norm_num)
    · have : (2:ℤ) ^ (s+1) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hs
      rw [pow_succ] at this
      rw [hM]; linarith
  have hzf : ∀ x, M + r ≤ x → z x = -(∑ s ∈ Finset.range b, w (x - 2 ^ s) + w (x - M) + w (x - 2 * M)) := by
    intro x hx
    by_cases hL : (M - r ≤ x ∧ x < M) ∨ (M + r ≤ x ∧ x < 2 * M - r) ∨ (2 * M + r ≤ x ∧ x < 3 * M - r) ∨ (3 * M ≤ x ∧ x < 3 * M + r)
    · have h := hB (4 * M - 1 - x) (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hb1, ← hM] at h
      rw [show 4 * M - 1 - (4 * M - 1 - x) = x by ring, show 4 * M - 1 - M - (4 * M - 1 - x) = x - M by ring, show 4 * M - 1 - 2 * M - (4 * M - 1 - x) = x - 2 * M by ring,
        Finset.sum_congr rfl (fun s _ => by rw [show 4 * M - 1 - 2 ^ s - (4 * M - 1 - x) = x - 2 ^ s by ring])] at h
      linarith
    · rw [hz x hL, hw (x - M) (by omega), hw (x - 2 * M) (by omega), Finset.sum_eq_zero]
      · simp
      · intro s hs
        have := P s hs
        exact hw _ (by omega)
  have key : ∀ x, r ≤ x → x < M - r → w x + ∑ s ∈ Finset.range b, w (x + M - 2 ^ s) = 0 := by
    intro x h1 h2
    have h := hS (M - 1 - x) (by omega) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hb1, ← hM] at h
    rw [show 2 * M - 1 - M - (M - 1 - x) = x by ring, show 4 * M - 1 - M - (M - 1 - x) = x + 2 * M by ring, show 4 * M - 1 - 2 * M - (M - 1 - x) = x + M by ring,
      hzf (x + 2 * M) (by omega), hzf (x + M) (by omega),
      Finset.sum_congr rfl (fun s _ => by rw [show 2 * M - 1 - 2 ^ s - (M - 1 - x) = x + M - 2 ^ s by ring]),
      Finset.sum_congr (g := fun s => - w (x + M - 2 ^ s)) (s₁ := Finset.range b) (f := fun t => z (4 * M - 1 - 2 ^ t - (M - 1 - x))) rfl, Finset.sum_neg_distrib,
      Finset.sum_eq_zero (s := Finset.range b) (f := fun s => w (x + 2 * M - 2 ^ s)),
      hw (x + 2 * M - M) (by omega), hw (x + M - 2 * M) (by omega), show x + M - M = x by ring, show x + 2 * M - 2 * M = x by ring] at h
    · linarith
    · intro s hs
      have := P s hs
      exact hw _ (by omega)
    · intro t ht
      have := P t ht
      show z (4 * M - 1 - 2 ^ t - (M - 1 - x)) = - w (x + M - 2 ^ t)
      rw [hzf _ (by omega), hw (4 * M - 1 - 2 ^ t - (M - 1 - x) - M) (by omega), Finset.sum_eq_zero, show 4 * M - 1 - 2 ^ t - (M - 1 - x) - 2 * M = x + M - 2 ^ t by ring]
      · ring
      · intro s hs
        have := P s hs
        exact hw _ (by omega)
  have w0 : ∀ k : ℕ, ∀ x, M - x ≤ k → w x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; exact hw x (by push_cast at hx; omega)
    | succ k ih =>
      intro x hx
      push_cast at hx
      by_cases h : r ≤ x ∧ x < M - r
      · have e := key x h.1 h.2
        rw [Finset.sum_eq_zero] at e
        · linarith
        · intro s hs
          have := P s hs
          exact ih _ (by omega)
      · exact hw x h
  have w1 : ∀ x, w x = 0 := fun x => w0 (M - x).toNat x (Int.self_le_toNat _)
  refine ⟨w1, fun x => ?_⟩
  by_cases hL : (M - r ≤ x ∧ x < M) ∨ (M + r ≤ x ∧ x < 2 * M - r) ∨ (2 * M + r ≤ x ∧ x < 3 * M - r) ∨ (3 * M ≤ x ∧ x < 3 * M + r)
  · have h := hB (4 * M - 1 - x) (by omega)
    simp only [w1, Finset.sum_const_zero, add_zero] at h
    rwa [show 4 * M - 1 - (4 * M - 1 - x) = x by ring] at h
  · exact hz x hL

theorem pow_two_weight_kernel (W : ℕ → ℤ) (hW1 : ∀ t, W (2 ^ t) = 1) (hW0 : ∀ n, (∀ t, n ≠ 2 ^ t) → W n = 0) : ∀ (q : ℕ) (x : ℕ → ℤ), (∀ i < q, ∑ j ∈ Finset.range q, W (i + j + 1) * x j = 0) → ∀ j < q, x j = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro x h
  rcases Nat.lt_or_ge q 2 with hq | hq
  · intro j hj
    have hq1 : q = 1 := by omega
    subst hq1
    have h0 := h 0 (by omega)
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Finset.sum_range_one, show 0 + 0 + 1 = 2 ^ 0 by norm_num, hW1] at h0
    simpa using h0
  · obtain ⟨t, h1, h2⟩ : ∃ t, 2 ^ t < q ∧ q ≤ 2 * 2 ^ t := by
      refine ⟨Nat.log 2 (q-1), ?_, ?_⟩
      · have := Nat.pow_log_le_self 2 (x := q-1) (by omega)
        omega
      · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (q-1)
        rw [pow_succ] at this
        omega
    have P : ∀ u, 2 ^ u ≤ 2 ^ t ∨ 2 ^ u = 2 * 2 ^ t ∨ 4 * 2 ^ t ≤ 2 ^ u := by
      intro u
      rcases Nat.lt_or_ge t u with hu | hu
      · rcases Nat.lt_or_ge (t+1) u with hu' | hu'
        · right; right
          have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show t + 2 ≤ u from hu')
          rw [pow_add] at this
          omega
        · right; left
          have : u = t + 1 := by omega
          rw [this, pow_succ]; ring
      · left; exact Nat.pow_le_pow_right (by norm_num) hu
    have hone : ∀ n, n = 2 * 2 ^ t → W n = 1 := by
      intro n hn
      rw [hn, show 2 * 2 ^ t = 2 ^ (t+1) by ring, hW1]
    have hzero : ∀ n, 2 ^ t < n → n < 4 * 2 ^ t → n ≠ 2 * 2 ^ t → W n = 0 := by
      intro n a1 a2 a3
      apply hW0
      intro u hu
      rcases P u with p | p | p <;> omega
    have s1 : ∀ j < 2 ^ t, 2 * 2 ^ t - q ≤ j → x j = 0 := by
      intro j hj hj'
      have e := h (2 * 2 ^ t - 1 - j) (by omega)
      rw [Finset.sum_eq_single j] at e
      · rw [hone _ (by omega)] at e
        simpa using e
      · intro k hk hkj
        rw [Finset.mem_range] at hk
        rw [hzero _ (by omega) (by omega) (by omega), zero_mul]
      · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk
    have s2 : ∀ j < 2 * 2 ^ t - q, x j = 0 := by
      apply ih _ (by omega) x
      intro i hi
      refine Eq.trans ?_ (h i (by omega))
      apply Finset.sum_subset
      · intro a ha; rw [Finset.mem_range] at *; omega
      · intro k hk hk'
        rw [Finset.mem_range] at hk hk'
        by_cases hkt : k < 2 ^ t
        · rw [s1 k hkt (by omega), mul_zero]
        · rw [hzero _ (by omega) (by omega) (by omega), zero_mul]
    have s3 : ∀ j < 2 ^ t, x j = 0 := by
      intro j hj
      by_cases h' : 2 * 2 ^ t - q ≤ j
      · exact s1 j hj h'
      · exact s2 j (by omega)
    intro j hj
    by_cases hjt : j < 2 ^ t
    · exact s3 j hjt
    have e := h (2 * 2 ^ t - 1 - j) (by omega)
    rw [Finset.sum_eq_single j] at e
    · rw [hone _ (by omega)] at e
      simpa using e
    · intro k hk hkj
      rw [Finset.mem_range] at hk
      by_cases hkt : k < 2 ^ t
      · rw [s3 k hkt, mul_zero]
      · rw [hzero _ (by omega) (by omega) (by omega), zero_mul]
    · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk

theorem stern_upper_deg (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M r : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hr : 1 ≤ r) (hrM : 4 * r ≤ M) (P : ℕ → ℕ)
  (hP : ∀ i < 3 * M + r, (i < r ∧ P i + 1 = b) ∨ ((r ≤ i ∧ i + r < M) ∧ P i = b) ∨ ((M ≤ i + r ∧ i < M ∨ M + r ≤ i ∧ i + r < 2 * M ∨ 2 * M + r ≤ i ∧ i + r < 3 * M ∨ 3 * M ≤ i) ∧ P i = b + 2) ∨ ((M ≤ i ∧ i < M + r ∨ 2 * M ≤ i ∧ i < 2 * M + r) ∧ P i = b + 1) ∨ ((2 * M ≤ i + r ∧ i < 2 * M ∨ 3 * M ≤ i + r ∧ i < 3 * M) ∧ P i = b + 3)) :
  ∀ i < 3 * M + r, ∀ j < 3 * M + r, ∀ d, P i + P j < 2 * d → (c (i + j)).coeff d = 0 := by
  obtain ⟨Z, B0, B1, B2, -⟩ := stern_poly_window_coeffs c h0 hodd heven b M hb hM
  intro i hi j hj d hd
  have hi' := hP i hi
  have hj' := hP j hj
  have hd4 : d = b ∨ d = b + 1 ∨ d = b + 2 ∨ b + 3 ≤ d := by omega
  rcases hd4 with rfl | rfl | rfl | hd4
  · rw [B0 _ (by rcases hi' with h|h|h|h|h <;> rcases hj' with h'|h'|h'|h'|h' <;> omega), if_neg]
    rcases hi' with h|h|h|h|h <;> rcases hj' with h'|h'|h'|h'|h' <;> omega
  · rw [B1 _ (by rcases hi' with h|h|h|h|h <;> rcases hj' with h'|h'|h'|h'|h' <;> omega), if_neg]
    rcases hi' with h|h|h|h|h <;> rcases hj' with h'|h'|h'|h'|h' <;> omega
  · rw [B2 _ (by omega), if_neg]
    rcases hi' with h|h|h|h|h <;> rcases hj' with h'|h'|h'|h'|h' <;> omega
  · exact Z _ _ (by omega)

theorem stern_upper_odd_kernel (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M r : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hr : 1 ≤ r) (hrM : 4 * r ≤ M) (P : ℕ → ℕ)
  (hP : ∀ i < 3 * M + r, (i < r ∧ P i + 1 = b) ∨ ((r ≤ i ∧ i + r < M) ∧ P i = b) ∨ ((M ≤ i + r ∧ i < M ∨ M + r ≤ i ∧ i + r < 2 * M ∨ 2 * M + r ≤ i ∧ i + r < 3 * M ∨ 3 * M ≤ i) ∧ P i = b + 2) ∨ ((M ≤ i ∧ i < M + r ∨ 2 * M ≤ i ∧ i < 2 * M + r) ∧ P i = b + 1) ∨ ((2 * M ≤ i + r ∧ i < 2 * M ∨ 3 * M ≤ i + r ∧ i < 3 * M) ∧ P i = b + 3))
  (T : ℕ → ℕ → ℤ) (hTe : ∀ i j d, P i + P j = 2 * d → T i j = (c (i + j)).coeff d) (hTo : ∀ i j d, P i + P j = 2 * d + 1 → T i j = 0)
  (V : ℕ → ℤ) (hrow : ∀ i < 3 * M + r, ∑ j ∈ Finset.range (3 * M + r), T i j * V j = 0) :
  ∀ l < r, V l = 0 ∧ V (M + l) = 0 ∧ V (2 * M + l) = 0 ∧ V (2 * M - 1 - l) = 0 ∧ V (3 * M - 1 - l) = 0 := by
  obtain ⟨Z, B0, B1, B2, B3⟩ := stern_poly_window_coeffs c h0 hodd heven b M hb hM
  obtain ⟨W, hW1, hW0⟩ : ∃ W : ℕ → ℤ, (∀ t, W (2 ^ t) = 1) ∧ (∀ n, (∀ t, n ≠ 2 ^ t) → W n = 0) := by
    classical
    exact ⟨fun n => if ∃ t, n = 2 ^ t then 1 else 0, fun t => if_pos ⟨t, rfl⟩, fun n h => if_neg (by rintro ⟨t, ht⟩; exact h t ht)⟩
  have WU : ∀ l, 2 * (l + 1) < M → (c (2 * M + l)).coeff b = W (l + 1) ∧ (c (4 * M + l)).coeff (b + 1) = W (l + 1) := by
    intro l hl
    obtain ⟨-, -, a, a'⟩ := B3 l hl
    by_cases h : ∃ t, l + 1 = 2 ^ t
    · have e : W (l + 1) = 1 := by obtain ⟨t, ht⟩ := h; rw [ht, hW1]
      rw [e]; exact a h
    · rw [hW0 (l+1) (fun t ht => h ⟨t, ht⟩)]; exact a' h
  have H : ∀ a, a + r ≤ 3 * M + r → ∀ f : ℕ → ℤ, ∑ j ∈ Finset.range (3 * M + r), (if a ≤ j ∧ j < a + r then f (j - a) else 0) = ∑ k ∈ Finset.range r, f k := by
    intro a ha f
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_bij (fun k _ => a + k)
    · intro k hk; simp only [Finset.mem_range, Finset.mem_filter] at *; omega
    · intro k _ k' _ h; omega
    · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj; exact ⟨j - a, Finset.mem_range.2 (by omega), by omega⟩
    · intro k _; rw [Nat.add_sub_cancel_left]
  have S1 : ∀ a < 3 * M + r, ∑ j ∈ Finset.range (3 * M + r), (if j = a then V j else 0) = V a := by
    intro a ha
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 ha)]
  have rF : ∀ l < r, V (3 * M - 1 - l) = 0 := by
    intro l hl
    have p : P (M + l) = b + 1 := by rcases hP (M + l) (by omega) with h|h|h|h|h <;> omega
    rw [← hrow (M + l) (by omega), ← S1 (3 * M - 1 - l) (by omega)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rcases hP j hj with h|h|h|h|h
    · rw [hTe _ _ b (by omega), B0 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTo _ _ b (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTo _ _ (b+1) (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTe _ _ (b+1) (by omega), B1 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTe _ _ (b+2) (by omega), B2 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
  have rG : ∀ l < r, ∀ y u, (y = 2 * M - 1 - l ∧ u = 2 * M + l ∨ y = 3 * M - 1 - l ∧ u = M + l) → V l + V u = 0 := by
    intro l hl y u hyu
    have p : P y = b + 3 := by rcases hP y (by omega) with h|h|h|h|h <;> omega
    rw [← hrow y (by omega), ← S1 l (by omega), ← S1 u (by omega), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rcases hP j hj with h|h|h|h|h
    · rw [hTe _ _ (b+1) (by omega), B1 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTo _ _ (b+1) (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTo _ _ (b+2) (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTe _ _ (b+2) (by omega), B2 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTe _ _ (b+3) (by omega), Z _ _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
  have rE : ∀ l < r, V (2 * M - 1 - l) + V (3 * M - 1 - l) + ∑ k ∈ Finset.range r, W (l + k + 1) * V (2 * M + k) = 0 := by
    intro l hl
    have p : P l + 1 = b := by rcases hP l (by omega) with h|h|h|h|h <;> omega
    rw [← hrow l (by omega), ← S1 (2 * M - 1 - l) (by omega), ← S1 (3 * M - 1 - l) (by omega), ← H (2 * M) (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rcases hP j hj with h|h|h|h|h
    · rw [hTe _ _ (b-1) (by omega), Z _ _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTo _ _ (b-1) (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTo _ _ b (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · by_cases hu : 2 * M ≤ j
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
        rw [hTe _ _ b (by omega), show l + (2 * M + k) = 2 * M + (l + k) by ring, (WU (l + k) (by omega)).1, Nat.add_sub_cancel_left]
        split_ifs <;> first | (exfalso; omega) | simp
      · rw [hTe _ _ b (by omega), B0 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTe _ _ (b+1) (by omega), B1 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
  have rU : ∀ l < r, V (2 * M - 1 - l) + ∑ k ∈ Finset.range r, W (l + k + 1) * V k + ∑ k ∈ Finset.range r, W (l + k + 1) * V (2 * M + k) = 0 := by
    intro l hl
    have p : P (2 * M + l) = b + 1 := by rcases hP (2 * M + l) (by omega) with h|h|h|h|h <;> omega
    rw [← hrow (2 * M + l) (by omega), ← S1 (2 * M - 1 - l) (by omega), ← H 0 (by omega) (fun k => W (l + k + 1) * V k), ← H (2 * M) (by omega) (fun k => W (l + k + 1) * V (2 * M + k)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rcases hP j hj with h|h|h|h|h
    · rw [hTe _ _ b (by omega), show 2 * M + l + j = 2 * M + (l + j) by ring, (WU (l + j) (by omega)).1, Nat.sub_zero]
      split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTo _ _ b (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTo _ _ (b+1) (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · by_cases hu : 2 * M ≤ j
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
        rw [hTe _ _ (b+1) (by omega), show 2 * M + l + (2 * M + k) = 4 * M + (l + k) by ring, (WU (l + k) (by omega)).2, Nat.add_sub_cancel_left]
        split_ifs <;> first | (exfalso; omega) | simp
      · rw [hTe _ _ (b+1) (by omega), B1 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [hTe _ _ (b+2) (by omega), B2 _ (by omega)]; split_ifs <;> first | (exfalso; omega) | simp
  have hUE : ∀ k < r, V k = - V (2 * M + k) := fun k hk => by
    have := rG k hk _ _ (Or.inl ⟨rfl, rfl⟩)
    linarith
  have hG : ∀ l < r, V (2 * M - 1 - l) = 0 := by
    intro l hl
    have e := rU l hl
    rw [Finset.sum_congr (g := fun k => - (W (l + k + 1) * V (2 * M + k))) rfl (fun k hk => by rw [hUE k (Finset.mem_range.1 hk)]; ring), Finset.sum_neg_distrib] at e
    linarith
  have hU := pow_two_weight_kernel W hW1 hW0 r (fun k => V (2 * M + k)) (by
    intro l hl
    have e := rE l hl
    rw [hG l hl, rF l hl] at e
    simpa using e)
  intro l hl
  have hl0 : V l = 0 := by rw [hUE l hl, hU l hl, neg_zero]
  refine ⟨hl0, ?_, hU l hl, hG l hl, rF l hl⟩
  have := rG l hl _ _ (Or.inr ⟨rfl, rfl⟩)
  linarith

set_option maxHeartbeats 4000000 in
theorem stern_upper_entries_SG (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M r : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hr : 1 ≤ r) (hrM : 4 * r ≤ M) (P : ℕ → ℕ)
  (hP : ∀ i < 3 * M + r, (i < r ∧ P i + 1 = b) ∨ ((r ≤ i ∧ i + r < M) ∧ P i = b) ∨ ((M ≤ i + r ∧ i < M ∨ M + r ≤ i ∧ i + r < 2 * M ∨ 2 * M + r ≤ i ∧ i + r < 3 * M ∨ 3 * M ≤ i) ∧ P i = b + 2) ∨ ((M ≤ i ∧ i < M + r ∨ 2 * M ≤ i ∧ i < 2 * M + r) ∧ P i = b + 1) ∨ ((2 * M ≤ i + r ∧ i < 2 * M ∨ 3 * M ≤ i + r ∧ i < 3 * M) ∧ P i = b + 3))
  (T : ℕ → ℕ → ℤ) (hTe : ∀ i j d, P i + P j = 2 * d → T i j = (c (i + j)).coeff d) :
  (∀ i, r ≤ i → i + r < M → ∀ j, r ≤ j → j + r < M → T i j = if ∃ t ≤ b, i + j + 1 + 2 ^ t = 2 ^ (b + 1) then 1 else 0) ∧
  (∀ i, r ≤ i → i + r < M → ∀ j < 3 * M + r, (M ≤ j + r ∧ j < M ∨ M + r ≤ j ∧ j + r < 2 * M ∨ 2 * M + r ≤ j ∧ j + r < 3 * M ∨ 3 * M ≤ j) → T i j = if ∃ t ≤ b + 1, i + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0) ∧
  (∀ y < 3 * M + r, (M ≤ y + r ∧ y < M ∨ M + r ≤ y ∧ y + r < 2 * M ∨ 2 * M + r ≤ y ∧ y + r < 3 * M ∨ 3 * M ≤ y) → ∀ j, r ≤ j → j + r < M → T y j = if ∃ t ≤ b + 1, y + j + 1 + 2 ^ t = 2 ^ (b + 1 + 1) then 1 else 0) ∧
  (∀ y < 3 * M + r, (M ≤ y + r ∧ y < M ∨ M + r ≤ y ∧ y + r < 2 * M ∨ 2 * M + r ≤ y ∧ y + r < 3 * M ∨ 3 * M ≤ y) → ∀ j < 3 * M + r, (M ≤ j + r ∧ j < M ∨ M + r ≤ j ∧ j + r < 2 * M ∨ 2 * M + r ≤ j ∧ j + r < 3 * M ∨ 3 * M ≤ j) → T y j = if y + j + 1 = 4 * M then 1 else 0) := by
  obtain ⟨hA, hF, hG, hH, -⟩ := stern_poly_window_coeffs c h0 hodd heven b M hb hM
  have top := stern_poly_top_coeff c h0 hodd heven
  have hp1 : 2 ^ (b + 1) = 2 * M := by rw [pow_succ, hM]; ring
  have hp2 : 2 ^ (b + 1 + 1) = 4 * M := by rw [pow_succ, pow_succ, hM]; ring
  have cS : ∀ i, r ≤ i → i + r < M → P i = b := fun i h1 h2 => by
    rcases hP i (by omega) with h | h | h | h | h <;> omega
  have cG : ∀ i < 3 * M + r, (M ≤ i + r ∧ i < M ∨ M + r ≤ i ∧ i + r < 2 * M ∨ 2 * M + r ≤ i ∧ i + r < 3 * M ∨ 3 * M ≤ i) → P i = b + 2 := fun i h1 h2 => by
    rcases hP i h1 with h | h | h | h | h <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h1 h2 j h3 h4
    rw [hTe i j b (by rw [cS i h1 h2, cS j h3 h4]; ring), top (i+j) b (by omega)]
  · intro i h1 h2 j hj hg
    rw [hTe i j (b+1) (by rw [cS i h1 h2, cG j hj hg]; ring), top (i+j) (b+1) (by omega)]
  · intro y hy hg j h3 h4
    rw [hTe y j (b+1) (by rw [cS j h3 h4, cG y hy hg]; ring), top (y+j) (b+1) (by omega)]
  · intro y hy hg j hj hg'
    rw [hTe y j (b+2) (by rw [cG j hj hg', cG y hy hg]; ring), hH _ (by omega)]
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem stern_upper_kernel_full (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b M r : ℕ) (hb : 2 ≤ b) (hM : M = 2 ^ b) (hr : 1 ≤ r) (hrM : 4 * r ≤ M) (P : ℕ → ℕ)
  (hP : ∀ i < 3 * M + r, (i < r ∧ P i + 1 = b) ∨ ((r ≤ i ∧ i + r < M) ∧ P i = b) ∨ ((M ≤ i + r ∧ i < M ∨ M + r ≤ i ∧ i + r < 2 * M ∨ 2 * M + r ≤ i ∧ i + r < 3 * M ∨ 3 * M ≤ i) ∧ P i = b + 2) ∨ ((M ≤ i ∧ i < M + r ∨ 2 * M ≤ i ∧ i < 2 * M + r) ∧ P i = b + 1) ∨ ((2 * M ≤ i + r ∧ i < 2 * M ∨ 3 * M ≤ i + r ∧ i < 3 * M) ∧ P i = b + 3))
  (T : ℕ → ℕ → ℤ) (hTe : ∀ i j d, P i + P j = 2 * d → T i j = (c (i + j)).coeff d) (hTo : ∀ i j d, P i + P j = 2 * d + 1 → T i j = 0)
  (V : ℕ → ℤ) (hrow : ∀ i < 3 * M + r, ∑ j ∈ Finset.range (3 * M + r), T i j * V j = 0) : ∀ j < 3 * M + r, V j = 0 := by
  have z5 := stern_upper_odd_kernel c h0 hodd heven b M r hb hM hr hrM P hP T hTe hTo V hrow
  obtain ⟨eSS, eSG, eGS, eGG⟩ := stern_upper_entries_SG c h0 hodd heven b M r hb hM hr hrM P hP T hTe
  have vO : ∀ j < 3 * M + r, ¬ (r ≤ j ∧ j + r < M) → ¬ (M ≤ j + r ∧ j < M ∨ M + r ≤ j ∧ j + r < 2 * M ∨ 2 * M + r ≤ j ∧ j + r < 3 * M ∨ 3 * M ≤ j) → V j = 0 := by
    intro j hj h1 h2
    by_cases d1 : j < r
    · exact (z5 j d1).1
    by_cases d2 : j < M + r ∧ M ≤ j
    · have := (z5 (j - M) (by omega)).2.1; rwa [show M + (j - M) = j by omega] at this
    by_cases d3 : j < 2 * M + r ∧ 2 * M ≤ j
    · have := (z5 (j - 2 * M) (by omega)).2.2.1; rwa [show 2 * M + (j - 2 * M) = j by omega] at this
    by_cases d4 : j < 2 * M ∧ 2 * M ≤ j + r
    · have := (z5 (2 * M - 1 - j) (by omega)).2.2.2.1; rwa [show 2 * M - 1 - (2 * M - 1 - j) = j by omega] at this
    · have := (z5 (3 * M - 1 - j) (by omega)).2.2.2.2; rwa [show 3 * M - 1 - (3 * M - 1 - j) = j by omega] at this
  have mem : ∀ {j}, j ∈ Finset.range (3 * M + r) → j < 3 * M + r := fun h => Finset.mem_range.1 h
  have q1 : (2:ℤ) ^ (b + 1) = 2 * M := by rw [hM]; push_cast; ring
  have q2 : (2:ℤ) ^ (b + 1 + 1) = 4 * M := by rw [hM]; push_cast; ring
  obtain ⟨w, hwd⟩ : ∃ w : ℤ → ℤ, ∀ x, w x = if (r:ℤ) ≤ x ∧ x < (M:ℤ) - r then V x.toNat else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z : ℤ → ℤ, ∀ x, z x = if (((M:ℤ) - r ≤ x ∧ x < M) ∨ ((M:ℤ) + r ≤ x ∧ x < 2 * M - r) ∨ (2 * (M:ℤ) + r ≤ x ∧ x < 3 * M - r) ∨ (3 * (M:ℤ) ≤ x ∧ x < 3 * M + r)) then V x.toNat else 0 := ⟨_, fun _ => rfl⟩
  have wS : ∀ j : ℕ, (r ≤ j ∧ j + r < M) → w j = V j := fun j h => by
    rw [hwd, if_pos (by omega), Int.toNat_natCast]
  have wN : ∀ j : ℕ, ¬ (r ≤ j ∧ j + r < M) → w j = 0 := fun j h => by
    rw [hwd, if_neg (by omega)]
  have zS : ∀ j : ℕ, j < 3 * M + r → (M ≤ j + r ∧ j < M ∨ M + r ≤ j ∧ j + r < 2 * M ∨ 2 * M + r ≤ j ∧ j + r < 3 * M ∨ 3 * M ≤ j) → z j = V j := fun j hj h => by
    rw [hzd, if_pos (by omega), Int.toNat_natCast]
  have zN : ∀ j : ℕ, ¬ (M ≤ j + r ∧ j < M ∨ M + r ≤ j ∧ j + r < 2 * M ∨ 2 * M + r ≤ j ∧ j + r < 3 * M ∨ 3 * M ≤ j) → z j = 0 := fun j h => by
    rw [hzd, if_neg (by omega)]
  have core := stern_core_upper b (M:ℤ) (r:ℤ) (by rw [hM]; push_cast; ring) (by omega) (by omega) w z
    (fun x hx => by rw [hwd, if_neg hx]) (fun x hx => by rw [hzd, if_neg hx])
    (by
      intro y hy
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
      have s1 := stern_ones_sum (3 * M + r) (b + 1) m w (fun x hx => by rw [hwd, if_neg (by omega)])
      rw [q2] at s1
      have hz : z (4 * M - 1 - (m:ℤ)) = V (4 * M - 1 - m) := by
        rw [show 4 * (M:ℤ) - 1 - (m:ℤ) = ((4 * M - 1 - m : ℕ) : ℤ) by omega]
        exact zS _ (by omega) (by omega)
      have sg : ∑ j ∈ Finset.range (3 * M + r), (if m + j + 1 = 4 * M then (1:ℤ) else 0) * V j = V (4 * M - 1 - m) := by
        rw [Finset.sum_eq_single_of_mem (4 * M - 1 - m) (Finset.mem_range.2 (by omega))]
        · rw [if_pos (by omega), one_mul]
        · intro j _ hj
          rw [if_neg (by omega), zero_mul]
      rw [← s1, hz, ← sg, ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (hrow m (by omega))
      have hj' := mem hj
      by_cases c1 : r ≤ j ∧ j + r < M
      · rw [eGS m (by omega) (by omega) j c1.1 c1.2, wS j c1, if_neg (by omega)]; ring
      by_cases c2 : (M ≤ j + r ∧ j < M ∨ M + r ≤ j ∧ j + r < 2 * M ∨ 2 * M + r ≤ j ∧ j + r < 3 * M ∨ 3 * M ≤ j)
      · rw [eGG m (by omega) (by omega) j hj' c2, wN j c1]; ring
      · rw [vO j hj' c1 c2, wN j c1]; ring)
    (by
      intro y hy1 hy2
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
      have s1 := stern_ones_sum (3 * M + r) b m w (fun x hx => by rw [hwd, if_neg (by omega)])
      have s2 := stern_ones_sum (3 * M + r) (b + 1) m z (fun x hx => by rw [hzd, if_neg (by omega)])
      rw [q1] at s1
      rw [q2] at s2
      rw [← s1, ← s2, ← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (hrow m (by omega))
      have hj' := mem hj
      by_cases c1 : r ≤ j ∧ j + r < M
      · rw [eSS m (by omega) (by omega) j c1.1 c1.2, wS j c1, zN j (by omega)]; ring
      by_cases c2 : (M ≤ j + r ∧ j < M ∨ M + r ≤ j ∧ j + r < 2 * M ∨ 2 * M + r ≤ j ∧ j + r < 3 * M ∨ 3 * M ≤ j)
      · rw [eSG m (by omega) (by omega) j hj' c2, wN j c1, zS j hj' c2]; ring
      · rw [vO j hj' c1 c2, wN j c1, zN j c2]; ring)
  intro j hj
  by_cases c1 : r ≤ j ∧ j + r < M
  · rw [← wS j c1]; exact core.1 _
  by_cases c2 : (M ≤ j + r ∧ j < M ∨ M + r ≤ j ∧ j + r < 2 * M ∨ 2 * M + r ≤ j ∧ j + r < 3 * M ∨ 3 * M ≤ j)
  · rw [← zS j hj c2]; exact core.2 _
  · exact vO j hj c1 c2
set_option maxHeartbeats 1000000 in
theorem finding (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (b r : ℕ) (hb : 2 ≤ b) (hr : 1 ≤ r) (hrM : 4 * r ≤ 2 ^ b) : Matrix.det (Matrix.of (fun i j : Fin (3 * 2 ^ b + r) => c ((i : ℕ) + (j : ℕ)))) ≠ 0 := by
  set M := 2 ^ b with hM
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, ∀ i < 3 * M + r, (i < r ∧ P i + 1 = b) ∨ ((r ≤ i ∧ i + r < M) ∧ P i = b) ∨ ((M ≤ i + r ∧ i < M ∨ M + r ≤ i ∧ i + r < 2 * M ∨ 2 * M + r ≤ i ∧ i + r < 3 * M ∨ 3 * M ≤ i) ∧ P i = b + 2) ∨ ((M ≤ i ∧ i < M + r ∨ 2 * M ≤ i ∧ i < 2 * M + r) ∧ P i = b + 1) ∨ ((2 * M ≤ i + r ∧ i < 2 * M ∨ 3 * M ≤ i + r ∧ i < 3 * M) ∧ P i = b + 3) := by
    refine ⟨fun i => if i < r then b - 1 else if i + r < M then b else if i < M then b + 2 else if i < M + r then b + 1 else if i + r < 2 * M then b + 2 else if i < 2 * M then b + 3 else if i < 2 * M + r then b + 1 else if i + r < 3 * M then b + 2 else if i < 3 * M then b + 3 else b + 2, fun i hi => ?_⟩
    dsimp only
    split_ifs <;> omega
  have hdeg := stern_upper_deg c h0 hodd heven b M r hb hM hr hrM P hP
  apply halfint_potential_det_ne_zero (3 * M + r) _ (fun i => P i)
  · intro i j d hd
    simpa using hdeg i i.2 j j.2 d hd
  · intro x hx
    let T : ℕ → ℕ → ℤ := fun i j => if (P i + P j) % 2 = 0 then (c (i + j)).coeff ((P i + P j) / 2) else 0
    let V : ℕ → ℤ := fun j => if h : j < 3 * M + r then x ⟨j, h⟩ else 0
    have key := stern_upper_kernel_full c h0 hodd heven b M r hb hM hr hrM P hP T
      (fun i j d h => by simp only [T]; rw [h, if_pos (by omega), show 2 * d / 2 = d by omega])
      (fun i j d h => by simp only [T]; rw [h, if_neg (by omega)]) V (by
        intro i hi
        have := hx ⟨i, hi⟩
        rw [Finset.sum_range (fun j => T i j * V j)]
        rw [← this]
        apply Finset.sum_congr rfl
        intro j _
        simp only [T, V, dif_pos j.2, Matrix.of_apply])
    intro j
    have := key j j.2
    simpa [V, dif_pos j.2] using this
