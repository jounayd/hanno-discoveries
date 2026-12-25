import Mathlib
theorem stern_halving (s : ℕ → ℤ) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) :
    ∃ t : ℕ → ℤ, (∀ k, s k + s (k+1) + s (k+2) = 2 * t k) ∧ (∀ m, t (2*m) = s (2*m+1)) ∧
      (∀ m, t (2*m+1) = t m + s (m+1)) := by
  have key : ∀ k, ∃ x, s k + s (k+1) + s (k+2) = 2 * x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
      · refine ⟨s m + s (m+1), ?_⟩
        have h1 := heven m
        have h2 := hodd m
        have h3 := heven (m+1)
        rw [show 2*(m+1) = 2*m+2 by ring] at h3
        linarith
      · obtain ⟨x, hx⟩ := ih m (by omega)
        refine ⟨x + s (m+1), ?_⟩
        have h2 := hodd m
        have h3 := heven (m+1)
        have h4 := hodd (m+1)
        rw [show 2*(m+1) = 2*m+1+1 by ring] at h3
        rw [show 2*(m+1)+1 = 2*m+1+2 by ring] at h4
        linarith
  choose t ht using key
  refine ⟨t, ht, ?_, ?_⟩ <;> intro m
  · have h0 := ht (2*m)
    have h1 := heven m
    have h2 := hodd m
    have h3 := heven (m+1)
    rw [show 2*(m+1) = 2*m+2 by ring] at h3
    linarith
  · have h0 := ht (2*m+1)
    have hm := ht m
    have h2 := hodd m
    have h3 := heven (m+1)
    have h4 := hodd (m+1)
    rw [show 2*(m+1) = 2*m+1+1 by ring] at h3
    rw [show 2*(m+1)+1 = 2*m+1+2 by ring] at h4
    linarith

theorem stern_hankel_descent {R : Type*} [CommRing R] (d m : ℕ) (F A F' : PowerSeries R)
    (hF : F * (A - PowerSeries.X^(d+2) * F') = PowerSeries.X^d) (hA : ∀ i, d + 1 < i → PowerSeries.coeff i A = 0) (hA0 : IsUnit A)
    (h : ∀ v : PowerSeries R, (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v*F') = 0) → v = 0)
    (v : PowerSeries R) (hv : ∀ i, m+d+1 ≤ i → PowerSeries.coeff i v = 0)
    (hk : ∀ i, m+d+1 ≤ i+1 → i+2 ≤ 2*(m+d+1) → PowerSeries.coeff i (v*F) = 0) : v = 0 := by
  obtain ⟨Y, hY⟩ : ∃ Y : PowerSeries R, Y = PowerSeries.X := ⟨_, rfl⟩
  have cm : ∀ (p : PowerSeries R) (n i : ℕ), PowerSeries.coeff i (Y^n*p) = if n ≤ i then PowerSeries.coeff (i-n) p else 0 := by
    intro p n i; rw [hY, PowerSeries.coeff_X_pow_mul']
  rw [← hY] at hF
  obtain ⟨u, w, hu, huw⟩ : ∃ u w : PowerSeries R, (∀ i, m+d ≤ i → PowerSeries.coeff i u = 0) ∧ v*F = u + Y^(2*(m+d)+1)*w := by
    refine ⟨((PowerSeries.trunc (m+d) (v*F) : Polynomial R) : PowerSeries R), PowerSeries.mk fun i => PowerSeries.coeff (i+(2*(m+d)+1)) (v*F), ?_, ?_⟩
    · intro i hi
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_neg (by omega)]
    · ext i
      rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, cm]
      by_cases h1 : i < m+d
      · rw [if_pos h1, if_neg (by omega), add_zero]
      · by_cases h2 : 2*(m+d)+1 ≤ i
        · rw [if_neg h1, if_pos h2, PowerSeries.coeff_mk, zero_add]; congr 2; omega
        · rw [if_neg h1, if_neg h2, hk i (by omega) (by omega), add_zero]
  obtain ⟨B, hB⟩ := hA0.exists_left_inv
  have e1 : v * Y^d = u*A - Y^(d+2)*(u*F') + Y^(2*(m+d)+1)*(w*(A - Y^(d+2)*F')) := by
    rw [← hF]; linear_combination (A - Y^(d+2)*F') * huw
  obtain ⟨u1, rfl⟩ : ∃ u1, u = Y^d * u1 := by
    refine ⟨B * (v + Y^2*(u*F') - Y^(2*m+d+1)*(w*(A - Y^(d+2)*F'))), ?_⟩
    have : Y^(2*(m+d)+1) = Y^d * Y^(2*m+d+1) := by ring
    rw [this] at e1
    linear_combination (-u) * hB - B * e1
  have hu1 : ∀ i, m ≤ i → PowerSeries.coeff i u1 = 0 := by
    intro i hi
    have := hu (i+d) (by omega)
    rwa [cm, if_pos (by omega), Nat.add_sub_cancel] at this
  have e2 : v = u1*A - Y^(d+2)*(u1*F') + Y^(2*m+d+1)*(w*(A - Y^(d+2)*F')) := by
    subst hY
    apply PowerSeries.X_pow_mul_cancel (k := d)
    linear_combination e1
  have hz : u1 = 0 := by
    apply h u1 hu1
    intro i h1 h2
    have hdeg : PowerSeries.coeff (i+(d+2)) (u1*A) = 0 := by
      rw [PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      dsimp only at hab ⊢
      by_cases ha : m ≤ a
      · rw [hu1 a ha, zero_mul]
      · rw [hA b (by omega), mul_zero]
    have := congrArg (PowerSeries.coeff (i+(d+2))) e2
    rw [map_add, map_sub, cm, if_pos (by omega), Nat.add_sub_cancel, hv _ (by omega), hdeg, cm, if_neg (by omega)] at this
    simpa using this
  subst hz
  ext i
  by_cases hi : m+d+1 ≤ i
  · rw [hv i hi, map_zero]
  · rw [e2]
    simp only [zero_mul, mul_zero, sub_zero, zero_add]
    rw [cm, if_neg (by omega), map_zero]

theorem stern_hankel_phi_kernel (P : PowerSeries (ZMod 2)) (hP : P * ((1 + PowerSeries.X + PowerSeries.X^2) - PowerSeries.X^4 * P) = 1 + PowerSeries.X + PowerSeries.X^2) (m : ℕ) (hm : m % 4 = 0 ∨ m % 4 = 1) :
    ∀ v : PowerSeries (ZMod 2), (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v*P) = 0) → v = 0 := by
  have hT : IsUnit (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  obtain ⟨B, hB⟩ := hT.exists_left_inv
  have z0 : ∀ (F v : PowerSeries (ZMod 2)), (∀ i, 0 ≤ i → PowerSeries.coeff i v = 0) → (∀ i, 0 ≤ i+1 → i+2 ≤ 2*0 → PowerSeries.coeff i (v*F) = 0) → v = 0 := by
    intro F v h _
    ext i; rw [h i (Nat.zero_le _), map_zero]
  have s1 : P * (1 - PowerSeries.X^(0+2) * (PowerSeries.X^2 * (P * B))) = PowerSeries.X^0 := by
    linear_combination B * hP + (1 - P) * hB
  have s2 : (PowerSeries.X^2 * (P * B)) * ((1 + PowerSeries.X + PowerSeries.X^2) - PowerSeries.X^(2+2) * P) = PowerSeries.X^2 := by
    linear_combination PowerSeries.X^2 * B * hP + PowerSeries.X^2 * hB
  have a1 : ∀ i, 0 + 1 < i → PowerSeries.coeff i (1 : PowerSeries (ZMod 2)) = 0 := by
    intro i hi; rw [PowerSeries.coeff_one, if_neg (by omega)]
  have a2 : ∀ i, 2 + 1 < i → PowerSeries.coeff i (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2)) = 0 := by
    intro i hi
    rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h0 : m = 0
    · subst h0; exact z0 P
    by_cases h1 : m = 1
    · subst h1
      exact stern_hankel_descent 0 0 P 1 _ s1 a1 isUnit_one (z0 _)
    obtain ⟨j, rfl⟩ : ∃ j, m = (j + 2 + 1) + 0 + 1 := ⟨m - 4, by omega⟩
    exact stern_hankel_descent 0 (j+2+1) P 1 _ s1 a1 isUnit_one
      (stern_hankel_descent 2 j _ _ P s2 a2 hT (ih j (by omega) (by omega)))

theorem zmod_two_expand_eq_sq (f : PowerSeries (ZMod 2)) : PowerSeries.expand 2 two_ne_zero f = f^2 := by
  have := MvPowerSeries.map_frobenius_expand (σ := Unit) (p := 2) (hp := two_ne_zero) (f := f)
  rw [ZMod.frobenius_zmod] at this
  simp at this
  exact this

theorem hankel_det_ne_zero_of_kernel (s : ℕ → ℤ) (n : ℕ)
    (h : ∀ v : PowerSeries ℤ, (∀ i, n ≤ i → PowerSeries.coeff i v = 0) → (∀ i, n ≤ i+1 → i+2 ≤ 2*n → PowerSeries.coeff i (v * PowerSeries.mk (fun i => s (i+1))) = 0) → v = 0) :
    Matrix.det (Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hv0
  obtain ⟨g, hg, hg0⟩ : ∃ g : ℕ → ℤ, (∀ j : Fin n, g (n - (j+1)) = v j) ∧ ∀ a, n ≤ a → g a = 0 := by
    refine ⟨fun a => if ha : a < n then v ⟨n - (a+1), by omega⟩ else 0, ?_, ?_⟩
    · intro j
      have := j.isLt
      dsimp only
      rw [dif_pos (by omega)]
      congr 1
      ext
      dsimp only
      omega
    · intro a ha
      exact dif_neg (by omega)
  have hz := h (PowerSeries.mk g) (by intro i hi; rw [PowerSeries.coeff_mk, hg0 i hi])
    (by
      intro i h1 h2
      have hr := congrFun hv ⟨i + 1 - n, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hr
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n ≤ i.succ)), Finset.sum_range, ← hr,
        ← Equiv.sum_comp Fin.revPerm]
      · apply Finset.sum_congr rfl
        intro a _
        have ha := a.isLt
        rw [Fin.revPerm_apply, Fin.val_rev, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hg a, mul_comm]
        congr 2
        omega
      · intro a _ ha
        rw [Finset.mem_range] at ha
        rw [PowerSeries.coeff_mk, hg0 a (by omega), zero_mul])
  funext j
  have := congrArg (PowerSeries.coeff (n - (j+1))) hz
  rwa [PowerSeries.coeff_mk, hg, map_zero] at this

theorem stern_gf_identities (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) (G : PowerSeries ℤ) (hs : ∀ i, PowerSeries.coeff i G = s (i+1)) :
    G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G ∧
    ∃ K : PowerSeries ℤ, G * (1 - PowerSeries.X - PowerSeries.X^2) = 1 + 2 * PowerSeries.X^3 * K := by
  constructor
  · obtain ⟨E, hE⟩ : ∃ E, E = PowerSeries.expand 2 two_ne_zero G := ⟨_, rfl⟩
    have ev : ∀ j, PowerSeries.coeff (2*j) E = s (j+1) := by
      intro j; rw [hE, PowerSeries.coeff_expand_mul, hs]
    have od : ∀ j, PowerSeries.coeff (2*j+1) E = 0 := by
      intro j; rw [hE]; exact PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)
    rw [← hE]
    have e : (1 + PowerSeries.X + PowerSeries.X^2) * E = E + PowerSeries.X^1 * E + PowerSeries.X^2 * E := by ring
    rw [e]
    ext i
    rw [map_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', hs]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [hodd, ev]
      rcases j with _ | j
      · simp [h0]
      · rw [if_pos (by omega), if_pos (by omega), show 2*(j+1)-1 = 2*j+1 by omega, show 2*(j+1)-2 = 2*j by omega, od, ev]; ring
    · rw [od, if_pos (by omega), show 2*j+1-1 = 2*j by omega, ev, show 2*j+1+1 = 2*(j+1) by ring, heven]
      rcases j with _ | j
      · simp
      · rw [if_pos (by omega), show 2*(j+1)+1-2 = 2*j+1 by omega, od]; ring
  · obtain ⟨t, ht, -⟩ := stern_halving s heven hodd
    have h2 : s 2 = 1 := by have := heven 1; norm_num at this; rw [this, h1]
    have h3 : s 3 = 2 := by have := hodd 1; norm_num at this; rw [this, h1, h2]; norm_num
    refine ⟨PowerSeries.mk fun j => t (j+2) - s (j+3) - s (j+2), ?_⟩
    obtain ⟨K, hK⟩ : ∃ K, K = PowerSeries.mk fun j => t (j+2) - s (j+3) - s (j+2) := ⟨_, rfl⟩
    rw [← hK]
    have e : G * (1 - PowerSeries.X - PowerSeries.X^2) = G - PowerSeries.X^1 * G - PowerSeries.X^2 * G := by ring
    have e' : 1 + 2 * PowerSeries.X^3 * K = 1 + PowerSeries.X^3 * K + PowerSeries.X^3 * K := by ring
    rw [e, e']
    ext i
    simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one, hs]
    rcases i with _ | _ | _ | i
    · simp [h1]
    · simp [h1, h2]
    · simp [h1, h2, h3]
    · rw [hK, PowerSeries.coeff_mk, if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
        show i+3-1+1 = i+3 by omega, show i+3-2+1 = i+2 by omega, show i+3-3 = i by omega]
      have := ht (i+2)
      rw [show i+2+1 = i+3 by ring, show i+2+2 = i+4 by ring] at this
      rw [show i+3+1 = i+4 by ring]
      linarith

theorem hankel_kernel_lift_four (G q : PowerSeries ℤ) (m : ℕ) (hm : 1 ≤ m) (hqd : ∀ i, m ≤ i → PowerSeries.coeff i q = 0)
    (h : ∀ v : PowerSeries (ZMod 2), (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v * PowerSeries.map (Int.castRingHom (ZMod 2)) G) = 0) → v = 0 ∨ v = PowerSeries.map (Int.castRingHom (ZMod 2)) q)
    (hq : ¬ (4:ℤ) ∣ PowerSeries.coeff (2*m-2) (q^2*G)) :
    ∀ v : PowerSeries ℤ, (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v*(-2*G)) = 0) → v = 0 := by
  have dv : ∀ w : PowerSeries ℤ, PowerSeries.map (Int.castRingHom (ZMod 2)) w = 0 → ∃ c : PowerSeries ℤ, w = c + c := by
    intro w h0
    have hd : ∀ i, (2:ℤ) ∣ PowerSeries.coeff i w := by
      intro i
      have := congrArg (PowerSeries.coeff i) h0
      rw [PowerSeries.coeff_map, map_zero] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
    choose c hc using hd
    exact ⟨PowerSeries.mk c, by ext i; rw [map_add, PowerSeries.coeff_mk, hc i]; ring⟩
  have key : ∀ N : ℕ, ∀ v : PowerSeries ℤ, (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v*G) = 0) → ∀ i, (2:ℤ)^N ∣ PowerSeries.coeff i v := by
    intro N
    induction N with
    | zero => intro v _ _ i; simp
    | succ N ih =>
      intro v h1 h2 i
      have h0 := h (PowerSeries.map (Int.castRingHom (ZMod 2)) v)
        (by intro i hi; rw [PowerSeries.coeff_map, h1 i hi, map_zero])
        (by intro i hi hj; rw [← map_mul, PowerSeries.coeff_map, h2 i hi hj, map_zero])
      have h0' : PowerSeries.map (Int.castRingHom (ZMod 2)) v = 0 := by
        rcases h0 with h0 | h0
        · exact h0
        · exfalso
          obtain ⟨c, hc⟩ := dv (v - q) (by rw [map_sub, h0, sub_self])
          have hv : q = v - (c + c) := by rw [← hc]; ring
          have z : PowerSeries.coeff (2*m-2) (v*(v*G)) = 0 := by
            rw [PowerSeries.coeff_mul]
            apply Finset.sum_eq_zero
            rintro ⟨a, b⟩ hab
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
            dsimp only at hab ⊢
            by_cases ha : m ≤ a
            · rw [h1 a ha, zero_mul]
            · rw [h2 b (by omega) (by omega), mul_zero]
          apply hq
          have e : q^2*G = v*(v*G) + PowerSeries.C (4:ℤ) * (c*c*G - v*c*G) := by
            rw [hv, map_ofNat]; ring
          rw [e, map_add, z, zero_add, PowerSeries.coeff_C_mul]
          exact dvd_mul_right _ _
      obtain ⟨c, hv⟩ := dv v h0'
      have := ih c
        (by intro i hi; have := h1 i hi; rw [hv, map_add] at this; omega)
        (by intro i hi hj; have := h2 i hi hj; rw [hv, add_mul, map_add] at this; omega) i
      obtain ⟨e, he⟩ := this
      exact ⟨e, by rw [hv, map_add, he]; ring⟩
  intro v h1 h2
  ext i
  rw [map_zero]
  have := key (PowerSeries.coeff i v).natAbs v h1 (by
    intro i hi hj
    have := h2 i hi hj
    have e : v*(-2*G) = -(v*G) - v*G := by ring
    rw [e, map_sub, map_neg] at this
    omega) i
  apply Int.eq_zero_of_abs_lt_dvd this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_two_pow_self

theorem stern_conv_identity {R : Type*} [CommRing R] (A r : PowerSeries R) (F : ℕ → PowerSeries R)
    (hA : A = 1 + PowerSeries.X^4 * r) (hr : PowerSeries.X^8 * r^2 = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * r - 1)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k) (k : ℕ) :
    F (k+1) * A = F (k+1) + PowerSeries.X^4 * F k + PowerSeries.X^(8*k+4) * r^(k+1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [F0, F1, hA]; ring
    | 1, _ =>
      rw [hF 0, F0]; simp only [zero_add]; rw [F1, hA]
      linear_combination (-PowerSeries.X^4) * hr
    | (k+2), ih =>
      have a := ih (k+1) (by omega)
      have b := ih k (by omega)
      have c := hF (k+1)
      have d := hF k
      simp only [add_assoc, Nat.reduceAdd] at a b c d ⊢
      have e1 : (PowerSeries.X : PowerSeries R)^(8*(k+2)+4) = PowerSeries.X^(8*k+4) * PowerSeries.X^16 := by ring
      have e2 : (PowerSeries.X : PowerSeries R)^(8*(k+1)+4) = PowerSeries.X^(8*k+4) * PowerSeries.X^8 := by ring
      have e3 : r^(k+3) = r^(k+1)*r^2 := by ring
      have e4 : r^(k+2) = r^(k+1)*r := by ring
      rw [e2, e4] at a
      rw [e1, e3, c]
      linear_combination (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * a - PowerSeries.X^8 * b - PowerSeries.X^4*d - PowerSeries.X^(8*k+4)*PowerSeries.X^8*r^(k+1) * hr

theorem zps_two_eq_zero : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : PowerSeries (ZMod 2)) = PowerSeries.C (2 : ZMod 2) := (map_ofNat _ 2).symm
  rw [h, show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem zps_sq_coeff (g : PowerSeries (ZMod 2)) (n : ℕ) : PowerSeries.coeff (2*n) (g^2) = PowerSeries.coeff n g ∧ PowerSeries.coeff (2*n+1) (g^2) = 0 := by
  rw [← zmod_two_expand_eq_sq]
  constructor
  · rw [PowerSeries.coeff_expand]; simp
  · rw [PowerSeries.coeff_expand, if_neg (by omega)]

theorem zps_shift (g : PowerSeries (ZMod 2)) (a n m : ℕ) (h : n = m + a) : PowerSeries.coeff n (PowerSeries.X^a*g) = PowerSeries.coeff m g := by
  subst h; exact PowerSeries.coeff_X_pow_mul g a m

theorem stern_conv_degree {R : Type*} [CommRing R] (F : ℕ → PowerSeries R)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k) (k : ℕ) :
    ∀ i, 4*k < i + 4 → PowerSeries.coeff i (F k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => intro i _; rw [F0, map_zero]
    | 1, _ => intro i hi; rw [F1, PowerSeries.coeff_one, if_neg (by omega)]
    | (k+2), ih =>
      intro i hi
      have e : F (k+2) = F (k+1) + PowerSeries.X^1 * F (k+1) + PowerSeries.X^2 * F (k+1) - PowerSeries.X^4 * F (k+1) - PowerSeries.X^4 * F (k+1) - PowerSeries.X^8 * F k := by rw [hF]; ring
      have z : (if 8 ≤ i then PowerSeries.coeff (i-8) (F k) else 0) = 0 := by
        split_ifs with h
        · exact ih k (by omega) _ (by omega)
        · rfl
      rw [e]
      simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul']
      rw [z, if_pos (by omega), if_pos (by omega), if_pos (by omega), ih (k+1) (by omega) i (by omega), ih (k+1) (by omega) (i-1) (by omega), ih (k+1) (by omega) (i-2) (by omega), ih (k+1) (by omega) (i-4) (by omega)]
      ring

theorem powerSeries_zmod_two_two_eq_zero : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have : PowerSeries.C (2:ZMod 2) = PowerSeries.C 0 := by rw [h]
  rwa [map_ofNat, map_zero] at this

theorem stern_T_pow_deg (T : PowerSeries (ZMod 2)) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (j : ℕ) : ∀ n, 2*j < n → PowerSeries.coeff n (T^j) = 0 := by
  induction j with
  | zero => intro n hn; simp [PowerSeries.coeff_one]; omega
  | succ j ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    have : T^(j+1) = T^j + PowerSeries.X^1*T^j + PowerSeries.X^2*T^j := by rw [pow_succ]; nth_rw 2 [hT]; ring
    rw [this, map_add, map_add, zps_shift _ 1 (m+2) (m+1) rfl, zps_shift _ 2 (m+2) m rfl, ih _ (by omega), ih _ (by omega), ih _ (by omega)]; simp

theorem stern_conv_const {R : Type*} [CommRing R] (F : ℕ → PowerSeries R)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k) (k : ℕ) :
    PowerSeries.coeff 0 (F (k+1)) = 1 := by
  induction k with
  | zero => rw [F1]; simp
  | succ k ih =>
    rw [hF k]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at ih ⊢
    simp [ih]

theorem stern_fib_level (T : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k)
    (h : PowerSeries (ZMod 2)) (r : ℕ) (hyp : ∀ j, PowerSeries.coeff (4*j+r) (T^j*h) = 0) (k : ℕ) : ∀ j, PowerSeries.coeff (4*k+4*j+r) (T^j*(F (k+1)*h)) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro j
  rcases k with _ | _ | k
  · simpa [F1] using hyp j
  · have := hyp (j+1)
    rw [hF 0, F0, F1, show 4*(0+1)+4*j+r = 4*(j+1)+r by ring, ← this]; congr 1; ring
  · have e : T^j*(F (k+1+1+1)*h) = T^(j+1)*(F (k+1+1)*h) + PowerSeries.X^8*(T^j*(F (k+1)*h)) := by rw [hF (k+1)]; ring
    rw [e, map_add, zps_shift _ 8 _ (4*k+4*j+r) (by ring), ih k (by omega), show 4*(k+1+1)+4*j+r = 4*(k+1)+4*(j+1)+r by ring, ih (k+1) (by omega)]; simp

theorem stern_conv_tail_exists {R : Type*} [CommRing R] (A : PowerSeries R)
    (h : A * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * A^2) :
    ∃ r : PowerSeries R, A = 1 + PowerSeries.X^4 * r ∧ PowerSeries.constantCoeff r = 1 ∧ PowerSeries.X^8 * r^2 = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * r - 1 := by
  have hT : IsUnit (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  obtain ⟨B, hB⟩ := hT.exists_left_inv
  have hr : A = 1 + PowerSeries.X^4 * (B * A^2) := by linear_combination B * h - (A - 1) * hB
  have hTr : (1 + PowerSeries.X + PowerSeries.X^2) * (B*A^2) = A^2 := by linear_combination A^2 * hB
  have cA : PowerSeries.constantCoeff A = 1 := by
    have := congrArg (PowerSeries.constantCoeff (R := R)) h
    simpa using this
  have cB : PowerSeries.constantCoeff B = 1 := by
    have := congrArg (PowerSeries.constantCoeff (R := R)) hB
    simpa using this
  refine ⟨B * A^2, hr, by simp [cA, cB], ?_⟩
  linear_combination (-1:PowerSeries R) * hTr - (A + 1 + PowerSeries.X^4 * (B * A^2)) * hr

theorem stern_conv_top (F : ℕ → PowerSeries (ZMod 2))
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k) (k : ℕ) :
    PowerSeries.coeff (4*k+4) (F (k+2)) + PowerSeries.coeff (4*k) (F (k+1)) = 1 := by
  have c2 := powerSeries_zmod_two_two_eq_zero
  induction k with
  | zero =>
    rw [hF 0, F0]; simp only [zero_add]; rw [F1, c2]
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  | succ k ih =>
    have e : F (k+1+2) = F (k+2) + PowerSeries.X^1 * F (k+2) + PowerSeries.X^2 * F (k+2) + PowerSeries.X^8 * F (k+1) := by
      rw [hF (k+1)]; linear_combination (-PowerSeries.X^4 * F (k+2) - PowerSeries.X^8*F (k+1)) * c2
    have dg := stern_conv_degree F F0 F1 hF (k+2)
    rw [e]
    simp only [map_add, PowerSeries.coeff_X_pow_mul']
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), dg _ (by omega), dg _ (by omega), dg _ (by omega)]
    have : 4*(k+1)+4-8 = 4*k := by omega
    rw [this, show 4*(k+1) = 4*k+4 by ring, ← ih]
    ring

theorem stern_phi_vanish (T f : PowerSeries (ZMod 2)) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (hf : f*T = T + PowerSeries.X^4*f^2) (m : ℕ) :
    PowerSeries.coeff (4*m+1) (T^m*f) = 0 ∧ PowerSeries.coeff (4*m+2) (T^m*f) = 0 ∧ PowerSeries.coeff (4*m+3) (T^m*f) = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rcases j with _ | j
    · have e : f = 1 + PowerSeries.X^4*(f^2) + PowerSeries.X^1*(1+f) + PowerSeries.X^2*(1+f) := by
        rw [hT] at hf
        linear_combination hf - (PowerSeries.X+PowerSeries.X^2)*f*zps_two_eq_zero
      have c0 : PowerSeries.coeff 0 f = 1 := by rw [e]; simp
      have c1 : PowerSeries.coeff 1 f = 0 := by
        rw [e]; simp only [map_add]
        rw [zps_shift _ 1 1 0 rfl, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']; simp only [map_add, c0]; simp [PowerSeries.coeff_one]; decide
      have c2 : PowerSeries.coeff 2 f = 0 := by
        rw [e]; simp only [map_add]
        rw [zps_shift _ 1 2 1 rfl, zps_shift _ 2 2 0 rfl, PowerSeries.coeff_X_pow_mul']; simp only [map_add, c0, c1]; simp [PowerSeries.coeff_one]; decide
      have c3 : PowerSeries.coeff 3 f = 0 := by
        rw [e]; simp only [map_add]
        rw [zps_shift _ 1 3 2 rfl, zps_shift _ 2 3 1 rfl, PowerSeries.coeff_X_pow_mul']; simp only [map_add, c2, c1]; simp [PowerSeries.coeff_one]
      simp [c1, c2, c3]
    · obtain ⟨a, b, c⟩ := ih j (by omega)
      have e : T^(2*(j+1))*f = (T^(j+1))^2 + PowerSeries.X^4*(T^j*f)^2 + PowerSeries.X^5*(T^j*f)^2 + PowerSeries.X^6*(T^j*f)^2 := by
        have : T^(2*(j+1))*f = T^(2*j+1)*(f*T) := by ring
        rw [this, hf]
        have : T^(2*j+1)*(T+PowerSeries.X^4*f^2) = (T^(j+1))^2 + T*(PowerSeries.X^4*(T^j*f)^2) := by ring
        rw [this]; nth_rw 2 [hT]; ring
      have q := fun n => zps_sq_coeff (T^j*f) n
      rw [e]; simp only [map_add]
      refine ⟨?_, ?_, ?_⟩
      · rw [zps_shift _ 4 _ (2*(4*j+2)+1) (by ring), zps_shift _ 5 _ (2*(4*j+2)) (by ring), zps_shift _ 6 _ (2*(4*j+1)+1) (by ring), (q _).2, (q _).2, (q _).1, b,
          show 4*(2*(j+1))+1 = 2*(4*j+4)+1 by ring, (zps_sq_coeff _ _).2]; simp
      · rw [zps_shift _ 4 _ (2*(4*j+3)) (by ring), zps_shift _ 5 _ (2*(4*j+2)+1) (by ring), zps_shift _ 6 _ (2*(4*j+2)) (by ring), (q _).2, (q _).1, (q _).1, b, c,
          show 4*(2*(j+1))+2 = 2*(4*j+5) by ring, (zps_sq_coeff _ _).1, stern_T_pow_deg T hT _ _ (by omega)]; simp
      · rw [zps_shift _ 4 _ (2*(4*j+3)+1) (by ring), zps_shift _ 5 _ (2*(4*j+3)) (by ring), zps_shift _ 6 _ (2*(4*j+2)+1) (by ring), (q _).2, (q _).2, (q _).1, c,
          show 4*(2*(j+1))+3 = 2*(4*j+5)+1 by ring, (zps_sq_coeff _ _).2]; simp
  · obtain ⟨a, b, c⟩ := ih j (by omega)
    have e : T^(2*j+1)*f = T^(2*j+1) + PowerSeries.X^4*(T^j*f)^2 := by
      have : T^(2*j+1)*f = T^(2*j)*(f*T) := by ring
      rw [this, hf]; ring
    have q := fun n => zps_sq_coeff (T^j*f) n
    rw [e]; simp only [map_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [stern_T_pow_deg T hT _ _ (by omega), zps_shift _ 4 _ (2*(4*j)+1) (by ring), (q _).2]; simp
    · rw [stern_T_pow_deg T hT _ _ (by omega), zps_shift _ 4 _ (2*(4*j+1)) (by ring), (q _).1, a]; simp
    · rw [stern_T_pow_deg T hT _ _ (by omega), zps_shift _ 4 _ (2*(4*j+1)+1) (by ring), (q _).2]; simp

theorem stern_conv_error {R : Type*} [CommRing R] (A : PowerSeries R)
    (h : A * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * A^2) (F : ℕ → PowerSeries R)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k) (k : ℕ) :
    ∃ E : PowerSeries R, F (k+1) * A = F (k+1) + PowerSeries.X^4 * F k + PowerSeries.X^(8*k+4) * E ∧
      (∀ i, 4*k+1 ≤ i → i < 8*k+4 → PowerSeries.coeff i (F (k+1) * A) = 0) ∧ PowerSeries.coeff (8*k+4) (F (k+1) * A) = 1 := by
  obtain ⟨r, hA, hr0, hr⟩ := stern_conv_tail_exists A h
  have e := stern_conv_identity A r F hA hr F0 F1 hF k
  have d1 := stern_conv_degree F F0 F1 hF (k+1)
  have d0 := stern_conv_degree F F0 F1 hF k
  refine ⟨r^(k+1), e, ?_, ?_⟩
  · intro i hi hj
    rw [e]
    simp only [map_add, PowerSeries.coeff_X_pow_mul']
    rw [if_neg (show ¬ 8*k+4 ≤ i by omega), d1 i (by omega)]
    split_ifs with h4
    · rw [d0 _ (by omega)]; simp
    · simp
  · rw [e]
    simp only [map_add, PowerSeries.coeff_X_pow_mul']
    rw [if_pos (by omega), if_pos le_rfl, d1 _ (by omega), d0 _ (by omega), Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
    simp [hr0]

theorem stern_fib_double (T : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k) (k : ℕ) :
    F (2*k) = T*(F k)^2 ∧ F (2*k+1) = (PowerSeries.X^4*F k + F (k+1))^2 := by
  have h2 := zps_two_eq_zero
  generalize (PowerSeries.X : PowerSeries (ZMod 2)) = X at *
  induction k with
  | zero => simp [F0, F1]
  | succ k ih =>
    obtain ⟨a, b⟩ := ih
    have c : F (2*(k+1)) = T*(F (k+1))^2 := by
      rw [show 2*(k+1) = 2*k+2 by ring, hF, a, b]
      linear_combination (T*X^8*(F k)^2 + T*X^4*F k*F (k+1))*h2
    refine ⟨c, ?_⟩
    rw [show 2*(k+1)+1 = 2*k+1+2 by ring, hF, show 2*k+1+1 = 2*(k+1) by ring, c, b, hF k]
    linear_combination (X^12*F k*F (k+1) - X^4*T*(F (k+1))^2 - X^12*F (k+1)*F k - T*X^8*F (k+1)*F k)*h2

theorem stern_kernel_two_mod_four (f : PowerSeries (ZMod 2))
    (h : f * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * f^2) (F : ℕ → PowerSeries (ZMod 2))
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k) (k : ℕ)
    (v : PowerSeries (ZMod 2)) (hv : ∀ i, 4*k+2 ≤ i → PowerSeries.coeff i v = 0)
    (hk : ∀ i, 4*k+2 ≤ i+1 → i+2 ≤ 2*(4*k+2) → PowerSeries.coeff i (v*f) = 0) : v = 0 ∨ v = F (k+1) := by
  obtain ⟨E, _, e2, _⟩ := stern_conv_error f h F F0 F1 hF k
  have d1 := stern_conv_degree F F0 F1 hF (k+1)
  have c1 := stern_conv_const F F0 F1 hF k
  obtain ⟨c, hc⟩ : ∃ c, c = PowerSeries.coeff 0 v := ⟨_, rfl⟩
  have hu : v = PowerSeries.C c * F (k+1) := by
    obtain ⟨u, hu⟩ : PowerSeries.X ∣ v - PowerSeries.C c * F (k+1) := by
      rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_C_mul, c1, hc]; ring
    have hu0 : u = 0 := by
      apply stern_hankel_phi_kernel f (by linear_combination h) (4*k+1) (by omega)
      · intro i hi
        rw [← PowerSeries.coeff_succ_X_mul, ← hu, map_sub, PowerSeries.coeff_C_mul, hv _ (by omega), d1 _ (by omega)]; ring
      · intro i hi hj
        rw [← PowerSeries.coeff_succ_X_mul, ← mul_assoc, ← hu, sub_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, hk _ (by omega) (by omega), e2 _ (by omega) (by omega)]; ring
    rw [hu0, mul_zero] at hu
    linear_combination hu
  have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases this c with h | h
  · left; rw [hu, h]; simp
  · right; rw [hu, h]; simp

theorem stern_odd_level_one (T f U V : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (hf : f*T = T + PowerSeries.X^4*f^2)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k) (hU : T*U = 1)
    (hV : T*V = 1 + PowerSeries.X^3*f + PowerSeries.X^3*((1+PowerSeries.X)*U)) (j : ℕ) :
    PowerSeries.coeff (4*j) ((PowerSeries.X^4*F j + F (j+1))*V) = 1 := by
  have hW : ∀ j, PowerSeries.coeff (4*j+1) (T^j*((1+PowerSeries.X)*U)) = 0 := by
    intro j
    rcases j with _ | j
    · set W := (1+PowerSeries.X)*U with hWd
      have e : W = 1 + PowerSeries.X^1*(1 + W + PowerSeries.X*W) := by
        have : T*W = 1 + PowerSeries.X := by rw [hWd]; linear_combination (1+PowerSeries.X)*hU
        rw [hT] at this
        linear_combination this - (PowerSeries.X + PowerSeries.X^2)*W*zps_two_eq_zero
      have c0 : PowerSeries.coeff 0 W = 1 := by rw [e]; simp
      have c1 : PowerSeries.coeff 1 W = 0 := by
        rw [e, map_add, zps_shift _ 1 1 0 rfl]; simp only [map_add, c0]; simp [PowerSeries.coeff_one]; decide
      simpa using c1
    · have e : T^(j+1)*((1+PowerSeries.X)*U) = T^j + PowerSeries.X^1*T^j := by linear_combination T^j*(1+PowerSeries.X)*hU
      rw [e, map_add, zps_shift _ 1 _ (4*j+4) (by ring), stern_T_pow_deg T hT _ _ (by omega), stern_T_pow_deg T hT _ _ (by omega)]; simp
  induction j with
  | zero =>
    have a := congrArg (PowerSeries.coeff 0) hV
    simp [hT] at a
    simpa [F0, F1] using a
  | succ j ih =>
    have e : (PowerSeries.X^4*F (j+1) + F (j+1+1))*V = PowerSeries.X^4*((PowerSeries.X^4*F j + F (j+1))*V) + T^0*(F (j+1)*1) + PowerSeries.X^3*(T^0*(F (j+1)*f)) + PowerSeries.X^3*(T^0*(F (j+1)*((1+PowerSeries.X)*U))) := by
      rw [hF j]; linear_combination F (j+1)*hV
    have a1 := stern_fib_level T F F0 F1 hF 1 4 (fun j => by rw [mul_one]; exact stern_T_pow_deg T hT _ _ (by omega)) j 0
    have a2 := stern_fib_level T F F0 F1 hF f 1 (fun j => (stern_phi_vanish T f hT hf j).1) j 0
    have a3 := stern_fib_level T F F0 F1 hF _ 1 hW j 0
    rw [e, map_add, map_add, map_add, zps_shift _ 4 _ (4*j) (by ring), ih, zps_shift _ 3 _ (4*j+4*0+1) (by ring), zps_shift _ 3 _ (4*j+4*0+1) (by ring), a2, a3,
      show 4*(j+1) = 4*j+4*0+4 by ring, a1]; simp

theorem stern_kernel_three_mod_four (f : PowerSeries (ZMod 2))
    (h : f * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * f^2) (F : ℕ → PowerSeries (ZMod 2))
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k) (k : ℕ)
    (v : PowerSeries (ZMod 2)) (hv : ∀ i, 4*k+3 ≤ i → PowerSeries.coeff i v = 0)
    (hk : ∀ i, 4*k+3 ≤ i+1 → i+2 ≤ 2*(4*k+3) → PowerSeries.coeff i (v*f) = 0) : v = 0 ∨ v = PowerSeries.X * F (k+1) := by
  obtain ⟨E, _, e2, e3⟩ := stern_conv_error f h F F0 F1 hF k
  have d1 := stern_conv_degree F F0 F1 hF (k+1)
  have h0 : PowerSeries.coeff 0 v = 0 := by
    have a : PowerSeries.coeff (8*k+4) (v * (F (k+1) * f)) = PowerSeries.coeff 0 v := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 8*k+4)]
      · dsimp only; rw [e3, mul_one]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        dsimp only at hab ⊢
        by_cases ha : 4*k+3 ≤ a
        · rw [hv a ha, zero_mul]
        · have : a ≠ 0 := by
            rintro rfl
            apply hne; rw [Prod.mk.injEq]; omega
          rw [e2 b (by omega) (by omega), mul_zero]
      · intro hh; exfalso; apply hh; rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp
    have b : PowerSeries.coeff (8*k+4) (F (k+1) * (v * f)) = 0 := by
      rw [PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      dsimp only at hab ⊢
      by_cases ha : 4*k+1 ≤ a
      · rw [d1 a (by omega), zero_mul]
      · rw [hk b (by omega) (by omega), mul_zero]
    rw [← a, ← b]; congr 1; ring
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ v := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  have := stern_kernel_two_mod_four f h F F0 F1 hF k u
    (by intro i hi; rw [← PowerSeries.coeff_succ_X_mul, ← hu, hv _ (by omega)])
    (by intro i hi hj; rw [← PowerSeries.coeff_succ_X_mul, ← mul_assoc, ← hu, hk _ (by omega) (by omega)])
  rcases this with h | h
  · left; rw [hu, h, mul_zero]
  · right; rw [hu, h]

theorem stern_delta_level_one (T f M d : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (hf : f*T = T + PowerSeries.X^4*f^2)
    (hM : T*M = PowerSeries.X + (PowerSeries.X + PowerSeries.X^4)*f^2) (hd : T*d = 1 + PowerSeries.X + PowerSeries.X^4*M + PowerSeries.X^4*d^2)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k) :
    T^2*d = (1+PowerSeries.X^4*f+PowerSeries.X^2*d+PowerSeries.X^3*d)^2 + PowerSeries.X^3*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d)^2 ∧ ∀ n, PowerSeries.coeff (8*n+3) ((F (n+1))^2*d) = 1 := by
  obtain ⟨U, hU⟩ : ∃ U, T*U = 1 := (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hT]; simp)).exists_right_inv
  have s1 : T^2*d = (1+PowerSeries.X^4*f+PowerSeries.X^2*d+PowerSeries.X^3*d)^2 + PowerSeries.X^3*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d)^2 := by
    have h2 := zps_two_eq_zero
    generalize (PowerSeries.X : PowerSeries (ZMod 2)) = X at *
    rw [hT] at hM hd ⊢
    linear_combination (1+X+X^2)*hd + X^4*hM + (-X^7*d*f - X^6*d*f - X^5*d^2 - X^5*d*f - X^5*d - X^5*f - X^4*d - 2*X^4*f - X^4 - X^3*d - X^2*d + X^2 + X)*h2
  have s2 : T^3*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d) = (T+(PowerSeries.X^3+PowerSeries.X^4)*(1+f)+PowerSeries.X^5*f)^2+PowerSeries.X*(T*PowerSeries.X^2*(f+d)+PowerSeries.X^3*(1+f)+PowerSeries.X^4*f+PowerSeries.X^5*f)^2 := by
    have h2 := zps_two_eq_zero
    generalize (PowerSeries.X : PowerSeries (ZMod 2)) = X at *
    rw [hT] at hM hd hf ⊢
    linear_combination (1+X+X^2)^2*X*hf + (1+X+X^2)^2*X*hd + (1+X+X^2)*X^5*hM + (-X^10*d*f - 2*X^10*f^2 - 3*X^9*d*f - 4*X^9*f^2 - 2*X^9*f - 5*X^8*d*f - X^8*d - 5*X^8*f^2 - 4*X^8*f - 5*X^7*d*f - X^7*d - 3*X^7*f^2 - 5*X^7*f - 3*X^6*d*f - X^6*d - X^6*f^2 - 4*X^6*f + 3*X^6 - X^5*d*f - 3*X^5*f + 7*X^5 - 2*X^4*f + 10*X^4 - X^3*f + 10*X^3 + 6*X^2 + 2*X)*h2
  have hV : T*(U^2*(T+(PowerSeries.X^3+PowerSeries.X^4)*(1+f)+PowerSeries.X^5*f)) = 1 + PowerSeries.X^3*f + PowerSeries.X^3*((1+PowerSeries.X)*U) := by
    generalize (PowerSeries.X : PowerSeries (ZMod 2)) = X at *
    linear_combination ((T*U+1)*(1+X^3*f) + X^3*(1+X)*U)*hU - U^2*T*X^3*f*hT
  refine ⟨s1, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have e : (F (n+1))^2*d = (F (n+1)*U*(1+PowerSeries.X^4*f+PowerSeries.X^2*d+PowerSeries.X^3*d))^2 + PowerSeries.X^3*(F (n+1)*U*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d))^2 := by
    linear_combination (F (n+1))^2*U^2*s1 - (F (n+1))^2*d*(T*U+1)*hU
  rw [e, map_add, zps_shift _ 3 _ (2*(4*n)) (by ring), show 8*n+3 = 2*(4*n+1)+1 by ring, (zps_sq_coeff _ _).2, (zps_sq_coeff _ _).1, zero_add]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have g : F (2*m+1)*U*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d) = ((PowerSeries.X^4*F m + F (m+1))*(U^2*(T+(PowerSeries.X^3+PowerSeries.X^4)*(1+f)+PowerSeries.X^5*f)))^2 + PowerSeries.X*((PowerSeries.X^4*F m + F (m+1))*(U^2*(T*PowerSeries.X^2*(f+d)+PowerSeries.X^3*(1+f)+PowerSeries.X^4*f+PowerSeries.X^5*f)))^2 := by
      rw [(stern_fib_double T F F0 F1 hF m).2]
      generalize PowerSeries.X^4*F m + F (m+1) = P
      linear_combination P^2*U^4*s2 - P^2*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d)*U*(T^2*U^2+T*U+1)*hU
    have o : ∀ (g : PowerSeries (ZMod 2)) (i : ℕ), PowerSeries.coeff (2*i) (PowerSeries.X*g^2) = 0 := by
      intro g i
      rcases i with _ | i
      · simp
      · rw [show 2*(i+1) = (2*i+1)+1 by ring, PowerSeries.coeff_succ_X_mul, (zps_sq_coeff _ _).2]
    rw [g, map_add, show 4*(2*m) = 2*(4*m) by ring, o, (zps_sq_coeff _ _).1, stern_odd_level_one T f U _ F hT hf F0 F1 hF hU hV m, add_zero]
  · have g : F (2*m+1+1)*U*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d) = (T^0*(F (m+1)*1))^2 + PowerSeries.X^1*(F (m+1))^2 + PowerSeries.X^1*(T^0*(F (m+1)*(F (m+1)*f))) + PowerSeries.X^1*((F (m+1))^2*d) := by
      rw [show 2*m+1+1 = 2*(m+1) by ring, (stern_fib_double T F F0 F1 hF (m+1)).1]
      linear_combination (F (m+1))^2*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d)*hU
    have a1 := stern_fib_level T F F0 F1 hF 1 2 (fun j => by rw [mul_one]; exact stern_T_pow_deg T hT _ _ (by omega)) m 0
    have a2 := stern_fib_level T F F0 F1 hF (F (m+1)*f) (4*m+3) (fun j => by
      have := stern_fib_level T F F0 F1 hF f 3 (fun j => (stern_phi_vanish T f hT hf j).2.2) m j
      rw [← this]; congr 2; ring) m 0
    rw [g, map_add, map_add, map_add, zps_shift _ 1 _ (2*(4*m+1)+1) (by ring), zps_shift _ 1 _ (4*m+4*0+(4*m+3)) (by ring), zps_shift _ 1 _ (8*m+3) (by ring), a2, ih m (by omega),
      (zps_sq_coeff _ _).2, show 4*(2*m+1) = 2*(4*m+4*0+2) by ring, (zps_sq_coeff _ _).1, a1]; simp

theorem stern_delta_double (T f M d : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (hf : f*T = T + PowerSeries.X^4*f^2)
    (hM : T*M = PowerSeries.X + (PowerSeries.X + PowerSeries.X^4)*f^2) (hd : T*d = 1 + PowerSeries.X + PowerSeries.X^4*M + PowerSeries.X^4*d^2)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff (16*k-6) ((F (2*k))^2*d) = PowerSeries.coeff (8*k-6) ((F k)^2*d) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  obtain ⟨s1, h1⟩ := stern_delta_level_one T f M d F hT hf hM hd F0 F1 hF
  have e : (F (2*(n+1)))^2*d = ((F (n+1))^2*(1+PowerSeries.X^4*f+PowerSeries.X^2*d+PowerSeries.X^3*d))^2 + PowerSeries.X^3*((F (n+1))^2*(1+PowerSeries.X+PowerSeries.X*f+PowerSeries.X*d))^2 := by
    rw [(stern_fib_double T F F0 F1 hF (n+1)).1]
    linear_combination (F (n+1))^4*s1
  have g : (F (n+1))^2*(1+PowerSeries.X^4*f+PowerSeries.X^2*d+PowerSeries.X^3*d) = (F (n+1))^2 + PowerSeries.X^4*(T^0*(F (n+1)*(F (n+1)*f))) + PowerSeries.X^2*((F (n+1))^2*d) + PowerSeries.X^3*((F (n+1))^2*d) := by ring
  have a2 := stern_fib_level T F F0 F1 hF (F (n+1)*f) (4*n+1) (fun j => by
      have := stern_fib_level T F F0 F1 hF f 1 (fun j => (stern_phi_vanish T f hT hf j).1) n j
      rw [← this]; congr 2; ring) n 0
  rw [show 16*(n+1)-6 = 2*(8*n+5) by omega, show 8*(n+1)-6 = 8*n+2 by omega, e, map_add, zps_shift _ 3 _ (2*(8*n+3)+1) (by ring), (zps_sq_coeff _ _).1, (zps_sq_coeff _ _).2,
    g, map_add, map_add, map_add, zps_shift _ 4 _ (4*n+4*0+(4*n+1)) (by ring), zps_shift _ 2 _ (8*n+3) (by ring), zps_shift _ 3 _ (8*n+2) (by ring), a2, h1,
    show 8*n+5 = 2*(4*n+2)+1 by ring, (zps_sq_coeff _ _).2]; ring

theorem powerSeries_int_two_dvd_of_map_zero (w : PowerSeries ℤ) (h0 : PowerSeries.map (Int.castRingHom (ZMod 2)) w = 0) : ∃ c : PowerSeries ℤ, w = 2 * c := by
  have hd : ∀ i, (2:ℤ) ∣ PowerSeries.coeff i w := by
    intro i
    have := congrArg (PowerSeries.coeff i) h0
    rw [PowerSeries.coeff_map, map_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  choose c hc using hd
  exact ⟨PowerSeries.mk c, by ext i; rw [two_mul, map_add, PowerSeries.coeff_mk, hc i]; ring⟩

theorem stern_graft_mod_four (G K : PowerSeries ℤ) (hG : G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G)
    (hK : G * (1 - PowerSeries.X - PowerSeries.X^2) = 1 + 2 * PowerSeries.X^3 * K) (hc : PowerSeries.constantCoeff G = 1) :
    ∃ F P θ Z : PowerSeries ℤ, G * ((1 - PowerSeries.X) - PowerSeries.X^(0+2) * F) = PowerSeries.X^0 ∧
      F * ((1 + 2 * PowerSeries.X) - PowerSeries.X^(0+2) * (-2 * P)) = PowerSeries.X^0 ∧
      P = θ + 2 * (1 + PowerSeries.X * θ)^2 + 4 * Z ∧
      (1 + PowerSeries.X + PowerSeries.X^2) * θ = -1 - PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * PowerSeries.expand 2 two_ne_zero θ := by
  obtain ⟨W, hW⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one) : IsUnit G).exists_right_inv
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = -(K * W) := ⟨_, rfl⟩
  have hWQ : W = 1 - PowerSeries.X - PowerSeries.X^2 + 2 * PowerSeries.X^3 * Q := by
    rw [hQ]; linear_combination (-W) * hK + (1 - PowerSeries.X - PowerSeries.X^2) * hW
  have eX : PowerSeries.expand 2 two_ne_zero (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X^2 := PowerSeries.expand_X ..
  have hEW := congrArg (PowerSeries.expand 2 two_ne_zero) hW
  rw [map_mul, map_one] at hEW
  have hEWQ := congrArg (PowerSeries.expand 2 two_ne_zero) hWQ
  simp only [map_add, map_sub, map_mul, map_pow, map_one, eX, map_ofNat] at hEWQ
  have hTW : PowerSeries.expand 2 two_ne_zero W = (1 + PowerSeries.X + PowerSeries.X^2) * W := by
    linear_combination (-(PowerSeries.expand 2 two_ne_zero W)) * hW + W * (PowerSeries.expand 2 two_ne_zero W) * hG + (1 + PowerSeries.X + PowerSeries.X^2) * W * hEW
  have hF : (1 + PowerSeries.X + PowerSeries.X^2) * Q = 1 + PowerSeries.X^3 * PowerSeries.expand 2 two_ne_zero Q := by
    have h20 : (2 : PowerSeries ℤ) ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      rw [map_ofNat, map_zero] at this
      exact absurd this (by norm_num)
    apply mul_left_cancel₀ (mul_ne_zero h20 (pow_ne_zero 3 PowerSeries.X_ne_zero))
    linear_combination hEWQ - hTW - (1 + PowerSeries.X + PowerSeries.X^2) * hWQ
  obtain ⟨θ, hθ⟩ : ∃ θ, Q = 1 + PowerSeries.X * θ :=
    ⟨PowerSeries.X^2 * PowerSeries.expand 2 two_ne_zero Q - Q - PowerSeries.X * Q, by linear_combination hF⟩
  obtain ⟨J, hJ⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 - PowerSeries.X * (2 * Q))).exists_right_inv
  refine ⟨1 - 2 * PowerSeries.X * Q, (θ + 2 * Q) * J, θ, PowerSeries.X * Q^2 + (θ + 2*Q) * PowerSeries.X^2 * Q^2 * J, ?_, ?_, ?_, ?_⟩
  · linear_combination hW - G * hWQ
  · linear_combination 2 * PowerSeries.X^2 * (θ + 2*Q) * hJ - 2 * PowerSeries.X * hθ
  · linear_combination (θ + 2*Q) * (1 + 2 * PowerSeries.X * Q) * hJ + 2 * (1 + PowerSeries.X * θ) * hθ
  · have hEθ := congrArg (PowerSeries.expand 2 two_ne_zero) hθ
    simp only [map_add, map_mul, map_one, eX] at hEθ
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ))
    linear_combination hF - (1 + PowerSeries.X + PowerSeries.X^2) * hθ + PowerSeries.X^3 * hEθ

theorem stern_delta_lift (P θ Z : PowerSeries ℤ) (f M d : PowerSeries (ZMod 2))
    (hP : P = θ + 2 * (1 + PowerSeries.X * θ)^2 + 4 * Z)
    (hθ : (1 + PowerSeries.X + PowerSeries.X^2) * θ = -1 - PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * PowerSeries.expand 2 two_ne_zero θ)
    (hf : f = PowerSeries.map (Int.castRingHom (ZMod 2)) P)
    (hfT : f * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * f^2)
    (hM : (1 + PowerSeries.X + PowerSeries.X^2) * M = PowerSeries.X + (PowerSeries.X + PowerSeries.X^4) * f^2)
    (hd : (1 + PowerSeries.X + PowerSeries.X^2) * d = 1 + PowerSeries.X + PowerSeries.X^4 * M + PowerSeries.X^4 * d^2) :
    ∃ A D W : PowerSeries ℤ, P = A + 2 * D ∧ A * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * A^2 + 4 * W ∧
      PowerSeries.map (Int.castRingHom (ZMod 2)) D = d + (1 + PowerSeries.X * f)^2 := by
  have c2 := powerSeries_zmod_two_two_eq_zero
  have h20 : (2 : PowerSeries ℤ) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_ofNat, map_zero] at this
    exact absurd this (by norm_num)
  have eX : PowerSeries.expand 2 two_ne_zero (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X^2 := PowerSeries.expand_X ..
  have uT : IsUnit (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries ℤ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have T0 : (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2)) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  obtain ⟨B, hB⟩ := uT.exists_left_inv
  have hP2 := congrArg (PowerSeries.expand 2 two_ne_zero) hP
  simp only [map_add, map_mul, map_pow, map_one, eX, map_ofNat] at hP2
  obtain ⟨e, he⟩ := powerSeries_int_two_dvd_of_map_zero (P * (1 + PowerSeries.X + PowerSeries.X^2) - (1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * P^2)) (by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, ← hf]
    linear_combination hfT)
  obtain ⟨N, hN⟩ := powerSeries_int_two_dvd_of_map_zero (PowerSeries.expand 2 two_ne_zero P - P^2) (by
    rw [map_sub, PowerSeries.map_expand, zmod_two_expand_eq_sq, map_pow, sub_self])
  have he2 := congrArg (PowerSeries.expand 2 two_ne_zero) he
  simp only [map_add, map_sub, map_mul, map_pow, map_one, eX, map_ofNat] at he2
  generalize hPe : PowerSeries.expand 2 two_ne_zero P = P2 at *
  generalize hθe : PowerSeries.expand 2 two_ne_zero θ = θ2 at *
  generalize hZe : PowerSeries.expand 2 two_ne_zero Z = Z2 at *
  have eN : (1 + PowerSeries.X + PowerSeries.X^2)^2 * N = -PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X^2) + PowerSeries.X^8 * N * (2*N + 2*P^2) + PowerSeries.expand 2 two_ne_zero e + PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X^2) * P2 - (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.X^4 * P^2 - 2 * (e * (1 + PowerSeries.X + PowerSeries.X^2) + e * PowerSeries.X^4 * P^2 + e^2) := by
    apply mul_left_cancel₀ h20
    linear_combination (-(1 + PowerSeries.X + PowerSeries.X^2)^2 + PowerSeries.X^8*(P2 + P^2 + 2*N)) * hN + he2 - (P * (1 + PowerSeries.X + PowerSeries.X^2) + (1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4*P^2 + 2*e)) * he
  have eE : -1 - PowerSeries.X + PowerSeries.X^4 * N - PowerSeries.X^4 * (1 + PowerSeries.X^2 * θ2)^2 + (1 + PowerSeries.X + PowerSeries.X^2) * (1 + PowerSeries.X * θ)^2 + 2 * ((1 + PowerSeries.X + PowerSeries.X^2) * Z - PowerSeries.X^4 * Z2) = e := by
    apply mul_left_cancel₀ h20
    linear_combination he - (1 + PowerSeries.X + PowerSeries.X^2) * hP - hθ + PowerSeries.X^4 * hP2 - PowerSeries.X^4 * hN
  have mf : f = PowerSeries.map (Int.castRingHom (ZMod 2)) θ := by
    rw [hf, hP]; simp only [map_add, map_mul, map_ofNat, c2, show (4 : PowerSeries (ZMod 2)) = 2 * 2 by norm_num]; ring
  have mP2 : PowerSeries.map (Int.castRingHom (ZMod 2)) P2 = f^2 := by
    rw [← hPe, PowerSeries.map_expand, zmod_two_expand_eq_sq, hf]
  have mθ2 : PowerSeries.map (Int.castRingHom (ZMod 2)) θ2 = f^2 := by
    rw [← hθe, PowerSeries.map_expand, zmod_two_expand_eq_sq, mf]
  have mN := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) eN
  have mE := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) eE
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat, PowerSeries.map_expand, zmod_two_expand_eq_sq, mP2, mθ2, ← mf, ← hf, c2] at mN mE
  have hD : (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.map (Int.castRingHom (ZMod 2)) (B * e) = PowerSeries.map (Int.castRingHom (ZMod 2)) e := by
    have h1 : (1 + PowerSeries.X + PowerSeries.X^2) * (B * e) = e := by linear_combination e * hB
    have := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) h1
    rw [map_mul] at this
    simpa only [map_add, map_pow, map_one, PowerSeries.map_X] using this
  refine ⟨P - 2 * (B * e), B * e, PowerSeries.X^4 * (P * (B*e) - (B*e)^2), by ring, ?_, ?_⟩
  · linear_combination he - 2 * e * hB
  · generalize PowerSeries.map (Int.castRingHom (ZMod 2)) (B * e) = D at *
    generalize PowerSeries.map (Int.castRingHom (ZMod 2)) e = e' at *
    generalize PowerSeries.map (Int.castRingHom (ZMod 2)) N = n at *
    have hn : n = M + D^2 := by
      apply mul_left_cancel₀ (mul_ne_zero T0 T0)
      linear_combination mN - (1 + PowerSeries.X + PowerSeries.X^2) * hM - ((1 + PowerSeries.X + PowerSeries.X^2)*D + e') * hD - PowerSeries.X * (PowerSeries.X^3 * f^2 + 1) * (1 + PowerSeries.X + PowerSeries.X^2) * c2
    have hz : (D - d - (1 + PowerSeries.X * f)^2) * ((1 + PowerSeries.X + PowerSeries.X^2) - PowerSeries.X^4 * (D - d - (1 + PowerSeries.X * f)^2)) = 0 := by
      linear_combination hD - mE - hd + PowerSeries.X^4 * hn + (D*PowerSeries.X^4*d + D*PowerSeries.X^4*(1 + PowerSeries.X * f)^2 - PowerSeries.X^4*d^2 - PowerSeries.X^4*d*(1 + PowerSeries.X * f)^2 - PowerSeries.X^4*(1 + PowerSeries.X * f)^4 - PowerSeries.X - 1 + PowerSeries.X^4*(2*PowerSeries.X*f*(1+PowerSeries.X^2*f^2) + 2*PowerSeries.X^2*f^2)) * c2
    rcases mul_eq_zero.mp hz with h | h
    · linear_combination h
    · exfalso
      have := congrArg PowerSeries.constantCoeff h
      simp at this

theorem stern_conv_value (P A D W : PowerSeries ℤ) (f d : PowerSeries (ZMod 2)) (Fh : ℕ → PowerSeries ℤ)
    (hPA : P = A + 2 * D) (hA : A * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * A^2 + 4 * W)
    (hD : PowerSeries.map (Int.castRingHom (ZMod 2)) D = d + (1 + PowerSeries.X * f)^2)
    (hfT : f * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * f^2)
    (F0 : Fh 0 = 0) (F1 : Fh 1 = 1) (hF : ∀ k, Fh (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * Fh (k+1) - PowerSeries.X^8 * Fh k) (k : ℕ)
    (h0 : PowerSeries.coeff (8*k+2) ((PowerSeries.map (Int.castRingHom (ZMod 2)) (Fh (k+1)))^2 * d) = 0) :
    ¬ (4:ℤ) ∣ PowerSeries.coeff (8*k+2) ((Fh (k+1))^2 * P) := by
  have c4 : (4 : PowerSeries (ZMod 4)) = 0 := by
    have h : (4 : ZMod 4) = 0 := by decide
    have : PowerSeries.C (4:ZMod 4) = PowerSeries.C 0 := by rw [h]
    rwa [map_ofNat, map_zero] at this
  have mF : ∀ (n : ℕ), (PowerSeries.map (Int.castRingHom (ZMod n)) (Fh 0) = 0) ∧ (PowerSeries.map (Int.castRingHom (ZMod n)) (Fh 1) = 1) ∧ ∀ k, PowerSeries.map (Int.castRingHom (ZMod n)) (Fh (k+2)) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * PowerSeries.map (Int.castRingHom (ZMod n)) (Fh (k+1)) - PowerSeries.X^8 * PowerSeries.map (Int.castRingHom (ZMod n)) (Fh k) := by
    intro n
    refine ⟨by rw [F0, map_zero], by rw [F1, map_one], fun k => ?_⟩
    rw [hF k]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat]
  have a4 : (4:ℤ) ∣ PowerSeries.coeff (8*k+2) ((Fh (k+1))^2 * A) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    obtain ⟨g0, g1, g2⟩ := mF 4
    have mA := congrArg (PowerSeries.map (Int.castRingHom (ZMod 4))) hA
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat, c4, zero_mul, add_zero] at mA
    obtain ⟨E, _, e2, _⟩ := stern_conv_error _ mA (fun k => PowerSeries.map (Int.castRingHom (ZMod 4)) (Fh k)) g0 g1 g2 k
    have d1 := stern_conv_degree (fun k => PowerSeries.map (Int.castRingHom (ZMod 4)) (Fh k)) g0 g1 g2 (k+1)
    have : ((PowerSeries.coeff (8*k+2) ((Fh (k+1))^2 * A) : ℤ) : ZMod 4) = PowerSeries.coeff (8*k+2) (PowerSeries.map (Int.castRingHom (ZMod 4)) ((Fh (k+1))^2 * A)) := by
      rw [PowerSeries.coeff_map]; rfl
    rw [this, map_mul, map_pow, pow_two, mul_assoc, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    dsimp only at hab ⊢
    by_cases ha : 4*k+1 ≤ a
    · rw [d1 a (by omega), zero_mul]
    · rw [e2 b (by omega) (by omega), mul_zero]
  obtain ⟨g0, g1, g2⟩ := mF 2
  have b2 : PowerSeries.coeff (8*k+2) (PowerSeries.map (Int.castRingHom (ZMod 2)) ((Fh (k+1))^2 * D)) = 1 := by
    obtain ⟨E, e1, _, _⟩ := stern_conv_error f hfT (fun k => PowerSeries.map (Int.castRingHom (ZMod 2)) (Fh k)) g0 g1 g2 k
    have d1 := stern_conv_degree (fun k => PowerSeries.map (Int.castRingHom (ZMod 2)) (Fh k)) g0 g1 g2 (k+1)
    have tp := stern_conv_top (fun k => PowerSeries.map (Int.castRingHom (ZMod 2)) (Fh k)) g0 g1 g2
    rw [map_mul, map_pow, hD]
    rw [show ∀ g : PowerSeries (ZMod 2), g^2 * (d + (1 + PowerSeries.X * f)^2) = g^2*d + (g + PowerSeries.X * (g * f))^2 by intro g; ring, map_add, h0, zero_add, ← zmod_two_expand_eq_sq, show 8*k+2 = 2*(4*k+1) by ring, PowerSeries.coeff_expand_mul, map_add, d1 _ (by omega), zero_add, PowerSeries.coeff_succ_X_mul, e1]
    simp only [map_add, PowerSeries.coeff_X_pow_mul']
    rw [if_neg (show ¬ 8*k+4 ≤ 4*k by omega), add_zero]
    cases k with
    | zero => rw [F1, F0]; simp
    | succ j =>
      rw [if_pos (by omega), show 4*(j+1)-4 = 4*j by omega]
      exact tp j
  intro h
  have e : PowerSeries.coeff (8*k+2) ((Fh (k+1))^2 * P) = PowerSeries.coeff (8*k+2) ((Fh (k+1))^2 * A) + 2 * PowerSeries.coeff (8*k+2) ((Fh (k+1))^2 * D) := by
    rw [hPA, show (Fh (k+1))^2 * (A + 2*D) = (Fh (k+1))^2*A + ((Fh (k+1))^2*D + (Fh (k+1))^2*D) by ring, map_add, map_add]; ring
  have h2 : (2:ℤ) ∣ PowerSeries.coeff (8*k+2) ((Fh (k+1))^2 * D) := by omega
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
  rw [PowerSeries.coeff_map] at b2
  have b3 : ((PowerSeries.coeff (8*k+2) ((Fh (k+1))^2 * D) : ℤ) : ZMod 2) = 1 := b2
  rw [b3] at this
  exact absurd this (by decide)

theorem zmod_two_quadratic_exists (c y : PowerSeries (ZMod 2)) (hy : PowerSeries.coeff 0 y = 0) : ∃ d : PowerSeries (ZMod 2), d = c + y * d^2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ZMod 2, ∀ i, g i = PowerSeries.coeff i c + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, PowerSeries.coeff p.1 y * (if p.2 % 2 = 0 ∧ p.2 / 2 < i then g (p.2/2) else 0) := by
    let Φ : (i : ℕ) → ((j : ℕ) → j < i → ZMod 2) → ZMod 2 := fun i r => PowerSeries.coeff i c + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, PowerSeries.coeff p.1 y * (if h : p.2 % 2 = 0 ∧ p.2 / 2 < i then r (p.2/2) h.2 else 0)
    refine ⟨WellFounded.fix Nat.lt_wfRel.wf Φ, fun i => ?_⟩
    rw [WellFounded.fix_eq]
    simp only [Φ, dite_eq_ite]
  refine ⟨PowerSeries.mk g, ?_⟩
  ext i
  rw [map_add, PowerSeries.coeff_mk, hg i, PowerSeries.coeff_mul]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  dsimp only at hab ⊢
  by_cases ha : a = 0
  · rw [ha, hy, zero_mul, zero_mul]
  · congr 1
    rw [← zmod_two_expand_eq_sq, PowerSeries.coeff_expand]
    by_cases h2 : b % 2 = 0
    · rw [if_pos ⟨h2, by omega⟩, if_pos (Nat.dvd_of_mod_eq_zero h2), PowerSeries.coeff_mk]
    · rw [if_neg (fun h => h2 h.1), if_neg (fun h => h2 (Nat.mod_eq_zero_of_dvd h))]

theorem stern_conv_lift_exists : ∃ Fh : ℕ → PowerSeries ℤ, Fh 0 = 0 ∧ Fh 1 = 1 ∧ ∀ k, Fh (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * Fh (k+1) - PowerSeries.X^8 * Fh k := by
  let g : ℕ → PowerSeries ℤ × PowerSeries ℤ := fun n => Nat.rec (0, 1) (fun _ p => (p.2, (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * p.2 - PowerSeries.X^8 * p.1)) n
  exact ⟨fun n => (g n).1, rfl, rfl, fun k => rfl⟩

theorem stern_det_of_delta (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1))
    (T f M d : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (hf : f*T = T + PowerSeries.X^4*f^2)
    (hM : T*M = PowerSeries.X + (PowerSeries.X + PowerSeries.X^4)*f^2) (hd : T*d = 1 + PowerSeries.X + PowerSeries.X^4*M + PowerSeries.X^4*d^2)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k) (k : ℕ) (hk : 1 ≤ k)
    (hz : PowerSeries.coeff (8*k-6) ((F k)^2*d) = 0) :
    Matrix.det (Matrix.of (fun i j : Fin (4*k) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 ∧ Matrix.det (Matrix.of (fun i j : Fin (4*k+1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
  subst hT
  have c2 := powerSeries_zmod_two_two_eq_zero
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  obtain ⟨G, hGdef⟩ : ∃ G : PowerSeries ℤ, G = PowerSeries.mk (fun i => s (i+1)) := ⟨_, rfl⟩
  have hs : ∀ i, PowerSeries.coeff i G = s (i+1) := by intro i; rw [hGdef, PowerSeries.coeff_mk]
  obtain ⟨hG, K, hK⟩ := stern_gf_identities s h0 h1 heven hodd G hs
  have hc : PowerSeries.constantCoeff G = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hs, h1]
  obtain ⟨Y, P, θ, Z, g1, g2, hP, hθ⟩ := stern_graft_mod_four G K hG hK hc
  have hfT : PowerSeries.map (Int.castRingHom (ZMod 2)) P * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * (PowerSeries.map (Int.castRingHom (ZMod 2)) P)^2 := by
    have mf : PowerSeries.map (Int.castRingHom (ZMod 2)) P = PowerSeries.map (Int.castRingHom (ZMod 2)) θ := by
      rw [hP]; simp only [map_add, map_mul, map_ofNat, c2, show (4 : PowerSeries (ZMod 2)) = 2 * 2 by norm_num]; ring
    have := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hθ
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_expand, zmod_two_expand_eq_sq] at this
    rw [mf]
    linear_combination this - (1 + PowerSeries.X) * c2
  have hff : f = PowerSeries.map (Int.castRingHom (ZMod 2)) P := by
    generalize PowerSeries.map (Int.castRingHom (ZMod 2)) P = p at *
    have : (f - p) * ((1 + PowerSeries.X + PowerSeries.X^2) - PowerSeries.X^4 * (f + p)) = 0 := by linear_combination hf - hfT
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exfalso
      have := congrArg PowerSeries.constantCoeff h
      simp at this
  rw [← hff] at hfT
  obtain ⟨A, D, W, hPA, hA, hD⟩ := stern_delta_lift P θ Z f M d hP hθ hff hfT hM hd
  obtain ⟨Fh, H0, H1, H2⟩ := stern_conv_lift_exists
  have hF' : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k := by
    intro k; rw [hF k]; linear_combination (PowerSeries.X^4 * F (k+1) + PowerSeries.X^8 * F k) * c2
  have mF : ∀ k, PowerSeries.map (Int.castRingHom (ZMod 2)) (Fh k) = F k ∧ PowerSeries.map (Int.castRingHom (ZMod 2)) (Fh (k+1)) = F (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [H0, F0, map_zero], by rw [H1, F1, map_one]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [H2 k, hF' k, ← ih.1, ← ih.2]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat]
  have val := stern_conv_value P A D W f d Fh hPA hA hD hfT H0 H1 H2 j (by
    rw [(mF j).2, show 8*j+2 = 8*(j+1)-6 by omega]; exact hz)
  have dg := stern_conv_degree Fh H0 H1 H2 (j+1)
  have uA1 : IsUnit (1 - PowerSeries.X : PowerSeries ℤ) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have uA2 : IsUnit (1 + 2 * PowerSeries.X : PowerSeries ℤ) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have a1 : ∀ i, 0 + 1 < i → PowerSeries.coeff i (1 - PowerSeries.X : PowerSeries ℤ) = 0 := by
    intro i hi; rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, if_neg (by omega), if_neg (by omega), sub_zero]
  have a2 : ∀ i, 0 + 1 < i → PowerSeries.coeff i (1 + 2 * PowerSeries.X : PowerSeries ℤ) = 0 := by
    intro i hi; rw [two_mul, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, if_neg (by omega), if_neg (by omega)]; rfl
  have fin : ∀ (m : ℕ) (q : PowerSeries ℤ), 1 ≤ m → (∀ i, m ≤ i → PowerSeries.coeff i q = 0) →
      (∀ v : PowerSeries (ZMod 2), (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v * PowerSeries.map (Int.castRingHom (ZMod 2)) P) = 0) → v = 0 ∨ v = PowerSeries.map (Int.castRingHom (ZMod 2)) q) →
      ¬ (4:ℤ) ∣ PowerSeries.coeff (2*m-2) (q^2*P) → Matrix.det (Matrix.of (fun i j : Fin (m+0+1+0+1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
    intro m q hm hq hker h4
    apply hankel_det_ne_zero_of_kernel
    rw [← hGdef]
    exact stern_hankel_descent 0 (m+0+1) G _ Y g1 a1 uA1
      (stern_hankel_descent 0 m Y _ (-2*P) g2 a2 uA2 (hankel_kernel_lift_four P q m hm hq hker h4))
  constructor
  · refine fin (4*j+2) (Fh (j+1)) (by omega) (fun i hi => dg i (by omega)) ?_ ?_
    · rw [← hff, (mF j).2]
      exact stern_kernel_two_mod_four f hfT F F0 F1 hF' j
    · rw [show 2*(4*j+2)-2 = 8*j+2 by omega]; exact val
  · refine fin (4*j+3) (PowerSeries.X * Fh (j+1)) (by omega) ?_ ?_ ?_
    · intro i hi
      obtain ⟨i, rfl⟩ : ∃ l, i = l+1 := ⟨i-1, by omega⟩
      rw [PowerSeries.coeff_succ_X_mul, dg i (by omega)]
    · rw [← hff, map_mul, PowerSeries.map_X, (mF j).2]
      exact stern_kernel_three_mod_four f hfT F F0 F1 hF' j
    · rw [show 2*(4*j+3)-2 = 8*j+2+1+1 by omega, show (PowerSeries.X * Fh (j+1))^2*P = PowerSeries.X * (PowerSeries.X * ((Fh (j+1))^2*P)) by ring, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      exact val

theorem stern_delta_data_exists : ∃ (f M d : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)),
    f*(1 + PowerSeries.X + PowerSeries.X^2) = (1 + PowerSeries.X + PowerSeries.X^2) + PowerSeries.X^4*f^2 ∧
    (1 + PowerSeries.X + PowerSeries.X^2)*M = PowerSeries.X + (PowerSeries.X + PowerSeries.X^4)*f^2 ∧
    (1 + PowerSeries.X + PowerSeries.X^2)*d = 1 + PowerSeries.X + PowerSeries.X^4*M + PowerSeries.X^4*d^2 ∧
    F 0 = 0 ∧ F 1 = 1 ∧ ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2)*F (k+1) + PowerSeries.X^8*F k := by
  have uT : IsUnit (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  obtain ⟨B, hB⟩ := uT.exists_left_inv
  have hy : PowerSeries.coeff 0 (PowerSeries.X^4 * B) = 0 := by simp
  obtain ⟨f, hf⟩ := zmod_two_quadratic_exists 1 (PowerSeries.X^4 * B) hy
  obtain ⟨M, hM⟩ : ∃ M, M = B * (PowerSeries.X + (PowerSeries.X + PowerSeries.X^4)*f^2) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := zmod_two_quadratic_exists (B * (1 + PowerSeries.X + PowerSeries.X^4*M)) (PowerSeries.X^4 * B) hy
  let g : ℕ → PowerSeries (ZMod 2) × PowerSeries (ZMod 2) := fun n => Nat.rec (0, 1) (fun _ p => (p.2, (1 + PowerSeries.X + PowerSeries.X^2) * p.2 + PowerSeries.X^8 * p.1)) n
  refine ⟨f, M, d, fun n => (g n).1, ?_, ?_, ?_, rfl, rfl, fun k => rfl⟩
  · linear_combination (1 + PowerSeries.X + PowerSeries.X^2) * hf + PowerSeries.X^4 * f^2 * hB
  · linear_combination (1 + PowerSeries.X + PowerSeries.X^2) * hM + (PowerSeries.X + (PowerSeries.X + PowerSeries.X^4)*f^2) * hB
  · linear_combination (1 + PowerSeries.X + PowerSeries.X^2) * hd + (1 + PowerSeries.X + PowerSeries.X^4*M + PowerSeries.X^4*d^2) * hB
set_option autoImplicit false

theorem finding (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) (k : ℕ) (hk : 1 ≤ k) : (Matrix.det (Matrix.of (fun i j : Fin (4 * k) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 ∧ Matrix.det (Matrix.of (fun i j : Fin (4 * k + 1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0) ∨ (Matrix.det (Matrix.of (fun i j : Fin (8 * k) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 ∧ Matrix.det (Matrix.of (fun i j : Fin (8 * k + 1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0) := by
  obtain ⟨f, M, d, F, hf, hM, hd, F0, F1, hF⟩ := stern_delta_data_exists
  have dbl := stern_delta_double _ f M d F rfl hf hM hd F0 F1 hF k hk
  have two : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases two (PowerSeries.coeff (8*k-6) ((F k)^2*d)) with h | h
  · left
    exact stern_det_of_delta s h0 h1 heven hodd _ f M d F rfl hf hM hd F0 F1 hF k hk h
  · right
    rw [h] at dbl
    have hz : PowerSeries.coeff (8*(2*k)-6) ((F (2*k))^2*d) = 0 := by
      rw [show 8*(2*k)-6 = 16*k-6 by omega, dbl]; decide
    have tr : ∀ m : ℕ, m = 8*k → (Matrix.det (Matrix.of (fun i j : Fin m => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 ∧ Matrix.det (Matrix.of (fun i j : Fin (m + 1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0) → (Matrix.det (Matrix.of (fun i j : Fin (8 * k) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 ∧ Matrix.det (Matrix.of (fun i j : Fin (8 * k + 1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0) := by
      intro m hm h
      subst hm
      exact h
    exact tr (4*(2*k)) (by ring) (stern_det_of_delta s h0 h1 heven hodd _ f M d F rfl hf hM hd F0 F1 hF (2*k) (by omega) hz)
