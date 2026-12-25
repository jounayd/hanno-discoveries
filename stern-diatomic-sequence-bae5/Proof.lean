import Mathlib
theorem f4 (k N q : ℕ) (hk : 1 ≤ k) (hN : 2*k ≤ N) (hc : k^3 ≤ N^2) (b2 : 3*q < k) (a12 : N^k ≤ k^k*N^q) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, k = q + m := ⟨k-q, by omega⟩
  have hN0 : 0 < N := by omega
  have h1 : N^m ≤ (q+m)^(q+m) := by
    refine le_of_mul_le_mul_left (a := N^q) ?_ (pow_pos hN0 q)
    calc N^q*N^m = N^(q+m) := (pow_add _ _ _).symm
      _ ≤ _ := a12
      _ = _ := mul_comm _ _
  have h2 : N^(3*m) ≤ N^(2*(q+m)) := by
    calc N^(3*m) = (N^m)^3 := by rw [← pow_mul, mul_comm]
      _ ≤ ((q+m)^(q+m))^3 := Nat.pow_le_pow_left h1 3
      _ = ((q+m)^3)^(q+m) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (N^2)^(q+m) := Nat.pow_le_pow_left hc _
      _ = _ := by rw [← pow_mul]
  have h3 := (Nat.pow_le_pow_iff_right (by omega : 1 < N)).1 h2
  omega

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

theorem hankel_kernel_lift_two (G : PowerSeries ℤ) (m : ℕ)
    (h : ∀ v : PowerSeries (ZMod 2), (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v * PowerSeries.map (Int.castRingHom (ZMod 2)) G) = 0) → v = 0) :
    ∀ v : PowerSeries ℤ, (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v*(-2*G)) = 0) → v = 0 := by
  have key : ∀ N : ℕ, ∀ v : PowerSeries ℤ, (∀ i, m ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m ≤ i+1 → i+2 ≤ 2*m → PowerSeries.coeff i (v*G) = 0) → ∀ i, (2:ℤ)^N ∣ PowerSeries.coeff i v := by
    intro N
    induction N with
    | zero => intro v _ _ i; simp
    | succ N ih =>
      intro v h1 h2 i
      have h0 := h (PowerSeries.map (Int.castRingHom (ZMod 2)) v)
        (by intro i hi; rw [PowerSeries.coeff_map, h1 i hi, map_zero])
        (by intro i hi hj; rw [← map_mul, PowerSeries.coeff_map, h2 i hi hj, map_zero])
      have hd : ∀ i, (2:ℤ) ∣ PowerSeries.coeff i v := by
        intro i
        have := congrArg (PowerSeries.coeff i) h0
        rw [PowerSeries.coeff_map, map_zero] at this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
      choose c hc using hd
      have hv : v = PowerSeries.mk c + PowerSeries.mk c := by
        ext i; rw [map_add, PowerSeries.coeff_mk, hc i]; ring
      have := ih (PowerSeries.mk c)
        (by intro i hi; have := h1 i hi; rw [hc i] at this; rw [PowerSeries.coeff_mk]; omega)
        (by intro i hi hj; have := h2 i hi hj; rw [hv, add_mul, map_add] at this; omega) i
      rw [PowerSeries.coeff_mk] at this
      rw [hc i, pow_succ, mul_comm]
      exact mul_dvd_mul_left 2 this |>.trans (by rw [mul_comm]) |> fun h => by simpa [mul_comm] using h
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

theorem stern_graft_algebra (G K : PowerSeries ℤ) (hG : G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G)
    (hK : G * (1 - PowerSeries.X - PowerSeries.X^2) = 1 + 2 * PowerSeries.X^3 * K) (hc : PowerSeries.constantCoeff G = 1) :
    ∃ F P : PowerSeries ℤ, G * ((1 - PowerSeries.X) - PowerSeries.X^(0+2) * F) = PowerSeries.X^0 ∧
      F * ((1 + 2 * PowerSeries.X) - PowerSeries.X^(0+2) * (-2 * P)) = PowerSeries.X^0 ∧
      PowerSeries.map (Int.castRingHom (ZMod 2)) P * ((1 + PowerSeries.X + PowerSeries.X^2) - PowerSeries.X^4 * PowerSeries.map (Int.castRingHom (ZMod 2)) P) = 1 + PowerSeries.X + PowerSeries.X^2 := by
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
  refine ⟨1 - 2 * PowerSeries.X * Q, (θ + 2 * Q) * J, ?_, ?_, ?_⟩
  · linear_combination hW - G * hWQ
  · linear_combination 2 * PowerSeries.X^2 * (θ + 2*Q) * hJ - 2 * PowerSeries.X * hθ
  · have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      rw [← map_ofNat (PowerSeries.C (R := ZMod 2)) 2, this, map_zero]
    have mJ := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hJ
    have mF := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hF
    have mθ := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hθ
    rw [map_add, map_mul (PowerSeries.map _) (PowerSeries.X^3), PowerSeries.map_expand, zmod_two_expand_eq_sq] at mF
    simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat, h2, zero_mul, mul_zero, sub_zero, one_mul, add_zero] at mJ mF mθ ⊢
    rw [mJ, mul_one]
    rw [mθ] at mF
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ZMod 2))
    linear_combination mF + (PowerSeries.X^4 * PowerSeries.map (Int.castRingHom (ZMod 2)) θ - PowerSeries.X - PowerSeries.X^2) * h2

theorem stern_hankel_ne_zero_two_three_mod_four (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) : Matrix.det (Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
  apply hankel_det_ne_zero_of_kernel
  obtain ⟨hG, K, hK⟩ := stern_gf_identities s h0 h1 heven hodd (PowerSeries.mk fun i => s (i+1)) (fun i => PowerSeries.coeff_mk _ _)
  obtain ⟨F, P, e1, e2, e3⟩ := stern_graft_algebra _ K hG hK (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h1])
  obtain ⟨m, rfl⟩ : ∃ m, n = (m + 0 + 1) + 0 + 1 := ⟨n - 2, by omega⟩
  have c2 : (2 : PowerSeries ℤ) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  refine stern_hankel_descent 0 (m+0+1) _ _ F e1 ?_ ?_ (stern_hankel_descent 0 m F _ _ e2 ?_ ?_
    (hankel_kernel_lift_two P m (stern_hankel_phi_kernel _ e3 m (by omega))))
  · intro i hi
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, if_neg (by omega), if_neg (by omega), sub_zero]
  · rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  · intro i hi
    rw [map_add, c2, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_X, if_neg (by omega), if_neg (by omega)]; simp
  · rw [PowerSeries.isUnit_iff_constantCoeff]; simp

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

theorem stern_level_step {R : Type*} [CommRing R] (T A B : PowerSeries R) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (n : ℕ)
    (hA : ∀ i, 4*n < i → PowerSeries.coeff i A = 0) (hB : ∀ i, 4*(n+1) < i → PowerSeries.coeff i B = 0) :
    (∀ i, 4*(n+2) < i → PowerSeries.coeff i ((T - 2*PowerSeries.X^4)*B - PowerSeries.X^8*A) = 0) ∧
    PowerSeries.coeff (4*(n+2)) ((T - 2*PowerSeries.X^4)*B - PowerSeries.X^8*A) = -2*PowerSeries.coeff (4*(n+1)) B - PowerSeries.coeff (4*n) A := by
  have e : (T - 2*PowerSeries.X^4)*B - PowerSeries.X^8*A = B + PowerSeries.X^1*B + PowerSeries.X^2*B - PowerSeries.X^4*B - PowerSeries.X^4*B - PowerSeries.X^8*A := by rw [hT]; ring
  rw [e]
  constructor
  · intro i hi
    simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul']
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), hB _ (by omega), hB _ (by omega), hB _ (by omega), hB _ (by omega), hA _ (by omega)]; simp
  · simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul']
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), hB _ (by omega), hB (4*(n+2)-1) (by omega), hB (4*(n+2)-2) (by omega),
      show 4*(n+2)-4 = 4*(n+1) by omega, show 4*(n+2)-8 = 4*n by omega]; ring

theorem stern_orth_exact {R : Type*} [CommRing R] (T g U : PowerSeries R) (q : ℕ → PowerSeries R) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (hg : g*T = T + PowerSeries.X^4*g^2)
    (hU : T*U = 1) (q0 : q 0 = 0) (q1 : q 1 = 1) (hq : ∀ k, q (k+2) = (T - 2*PowerSeries.X^4)*q (k+1) - PowerSeries.X^8*q k) (n : ℕ) :
    (∀ i, 4*n < i → PowerSeries.coeff i (q (n+1)) = 0) ∧ PowerSeries.coeff 0 (q (n+1)) = 1 ∧
    ∃ A : PowerSeries R, q (n+1)*g = A + PowerSeries.X^(8*n+4)*(g^2*U)^(n+1) ∧ (∀ i, 4*n < i → PowerSeries.coeff i A = 0) ∧ PowerSeries.coeff (4*n) A = (-1)^n := by
  have hy : PowerSeries.X^4*(g^2*U) = g - 1 := by linear_combination -U*hg + (g-1)*hU
  have hW : T*(g^2*U) = g^2 := by linear_combination g^2*hU
  generalize g^2*U = W at *
  have hs : (T - 2*PowerSeries.X^4)*W - 1 = PowerSeries.X^8*W^2 := by
    linear_combination hW - 2*hy - (PowerSeries.X^4*W+g-1)*hy
  have one : ∀ i, 4*0 < i → PowerSeries.coeff i (1 : PowerSeries R) = 0 := by
    intro i hi; rw [PowerSeries.coeff_one, if_neg (by omega)]
  have tw : ∀ i, 4*1 < i → PowerSeries.coeff i (T - 2*PowerSeries.X^4) = 0 := by
    intro i hi
    rw [show T - 2*PowerSeries.X^4 = 1 + PowerSeries.X + PowerSeries.X^2 - PowerSeries.X^4 - PowerSeries.X^4 by rw [hT]; ring]
    simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have q2 : q 2 = T - 2*PowerSeries.X^4 := by rw [hq 0, q0, q1]; ring
  have main : ∀ n, ((∀ i, 4*n < i → PowerSeries.coeff i (q (n+1)) = 0) ∧ (∀ i, 4*(n+1) < i → PowerSeries.coeff i (q (n+2)) = 0)) ∧
      (PowerSeries.coeff 0 (q (n+1)) = 1 ∧ PowerSeries.coeff 0 (q (n+2)) = 1) ∧
      ∃ A B : PowerSeries R, (q (n+1)*g = A + PowerSeries.X^(8*n+4)*W^(n+1) ∧ q (n+2)*g = B + PowerSeries.X^(8*(n+1)+4)*W^(n+2)) ∧
        ((∀ i, 4*n < i → PowerSeries.coeff i A = 0) ∧ (∀ i, 4*(n+1) < i → PowerSeries.coeff i B = 0)) ∧
        PowerSeries.coeff (4*n) A = (-1)^n ∧ PowerSeries.coeff (4*(n+1)) B = (-1)^(n+1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨by simpa [q1] using one, by simpa [q2] using tw⟩, ⟨by simp [q1], by simp [q2, hT]⟩, 1, T - PowerSeries.X^4, ⟨?_, ?_⟩, ⟨one, ?_⟩, by simp, ?_⟩
      · rw [q1]; linear_combination -hy
      · rw [q2]; linear_combination hg - PowerSeries.X^4*(PowerSeries.X^4*W+g-1)*hy
      · intro i hi
        rw [hT]
        simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
      · rw [hT]
        simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        norm_num
    | succ n ih =>
      obtain ⟨⟨s1, s2⟩, ⟨z1, z2⟩, A, B, ⟨e1, e2⟩, ⟨a1, a2⟩, l1, l2⟩ := ih
      have st := stern_level_step T A B hT n a1 a2
      refine ⟨⟨s2, ?_⟩, ⟨z2, ?_⟩, B, _, ⟨e2, ?_⟩, ⟨a2, st.1⟩, l2, ?_⟩
      · rw [hq (n+1)]; exact (stern_level_step T _ _ hT n s1 s2).1
      · rw [hq (n+1)]
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at z2 ⊢
        simp [z2, hT]
      · rw [hq (n+1)]
        linear_combination (T - 2*PowerSeries.X^4)*e2 - PowerSeries.X^8*e1 + PowerSeries.X^(8*n+12)*W^(n+1)*hs
      · rw [st.2, l1, l2]; ring
  obtain ⟨⟨s1, _⟩, ⟨z1, _⟩, A, _, ⟨e1, _⟩, ⟨a1, _⟩, l1, _⟩ := main n
  exact ⟨s1, z1, A, e1, a1, l1⟩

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

theorem stern_det_ne_zero_pow_family (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) (a : ℕ) :
    Matrix.det (Matrix.of (fun i j : Fin (4*(2*4^a)) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 ∧ Matrix.det (Matrix.of (fun i j : Fin (4*(2*4^a)+1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
  obtain ⟨f, M, d, F, hf, hM, hd, F0, F1, hF⟩ := stern_delta_data_exists
  have dbl := stern_delta_double _ f M d F rfl hf hM hd F0 F1 hF
  have two : ∀ c : ZMod 2, c + 1 + 1 = c := by decide
  have pos : ∀ a : ℕ, 1 ≤ 4^a := fun a => Nat.one_le_pow _ _ (by norm_num)
  have dT : PowerSeries.coeff 2 ((1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2)) * d) = 0 := by
    rw [hd]; simp only [map_add, PowerSeries.coeff_X_pow_mul']; simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  have d1T : PowerSeries.coeff 1 ((1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2)) * d) = 1 := by
    rw [hd]; simp only [map_add, PowerSeries.coeff_X_pow_mul']; simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  have base : PowerSeries.coeff 2 d = 1 := by
    have e : (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2)) * d = d + PowerSeries.X^1*d + PowerSeries.X^2*d := by ring
    rw [e] at dT d1T
    simp only [map_add, PowerSeries.coeff_X_pow_mul'] at dT d1T
    norm_num at dT d1T
    have : ∀ x y z : ZMod 2, x + y + z = 0 → y + z = 1 → x = 1 := by decide
    exact this _ _ _ dT d1T
  have key : ∀ a : ℕ, PowerSeries.coeff (8*4^a-6) ((F (4^a))^2*d) = 1 := by
    intro a
    induction a with
    | zero => simp only [pow_zero]; rw [F1]; simpa using base
    | succ a ih =>
      have x := dbl (4^a) (pos a)
      have y := dbl (2*4^a) (by have := pos a; omega)
      rw [show 8*(2*4^a) = 16*4^a by ring, x, ih] at y
      rw [show 4^(a+1) = 2*(2*4^a) by ring, show 8*(2*(2*4^a)) = 16*(2*4^a) by ring, y]; decide
  have x := dbl (4^a) (pos a)
  rw [key a] at x
  exact stern_det_of_delta s h0 h1 heven hodd _ f M d F rfl hf hM hd F0 F1 hF (2*4^a) (by have := pos a; omega) (by
    rw [show 8*(2*4^a) = 16*4^a by ring, x]; decide)

theorem ps_conv_zero {R : Type*} [CommRing R] (a b : PowerSeries R) (p q J : ℕ) (ha : ∀ i, p ≤ i → PowerSeries.coeff i a = 0) (hb : ∀ j, q ≤ j → j ≤ J → PowerSeries.coeff j b = 0) (h : p + q ≤ J + 1) : PowerSeries.coeff J (a*b) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h' : p ≤ x.1
  · rw [ha _ h', zero_mul]
  · rw [hb x.2 (by omega) (by omega), mul_zero]

theorem ps_conv_succ {R : Type*} [CommRing R] (a b : PowerSeries R) (J : ℕ) : PowerSeries.coeff (J+1) (a*b) = PowerSeries.coeff 0 a * PowerSeries.coeff (J+1) b + PowerSeries.coeff J (PowerSeries.mk (fun i => PowerSeries.coeff (i+1) a) * b) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]

theorem ps_expand_two_coeff {R : Type*} [CommRing R] (a : PowerSeries R) (i : ℕ) : PowerSeries.coeff (2*i) (PowerSeries.expand 2 two_ne_zero a) = PowerSeries.coeff i a ∧ PowerSeries.coeff (2*i+1) (PowerSeries.expand 2 two_ne_zero a) = 0 := by
  constructor
  · simp [PowerSeries.coeff_expand]
  · rw [PowerSeries.coeff_expand, if_neg (by omega)]

theorem ps_conv_three_four {R : Type*} [CommRing R] (a b : PowerSeries R) (p q J : ℕ) (ha : ∀ i, p ≤ i → PowerSeries.coeff i a = 0) (hb : ∀ j, q ≤ j → j ≤ J → PowerSeries.coeff j b = 0) :
    (p + q ≤ J + 4 → 3 ≤ p → PowerSeries.coeff (J+3) (a*b) = PowerSeries.coeff 0 a * PowerSeries.coeff (J+3) b + PowerSeries.coeff 1 a * PowerSeries.coeff (J+2) b + PowerSeries.coeff 2 a * PowerSeries.coeff (J+1) b) ∧
    (p + q ≤ J + 5 → 4 ≤ p → PowerSeries.coeff (J+4) (a*b) = PowerSeries.coeff 0 a * PowerSeries.coeff (J+4) b + PowerSeries.coeff 1 a * PowerSeries.coeff (J+3) b + PowerSeries.coeff 2 a * PowerSeries.coeff (J+2) b + PowerSeries.coeff 3 a * PowerSeries.coeff (J+1) b) := by
  constructor
  · intro h h'
    rw [ps_conv_succ a b (J+2), ps_conv_succ _ b (J+1), ps_conv_succ _ b J]
    rw [ps_conv_zero _ b (p-3) q J (fun i hi => by simp only [PowerSeries.coeff_mk]; exact ha _ (by omega)) hb (by omega)]
    simp only [PowerSeries.coeff_mk, zero_add, add_zero, add_assoc, Nat.reduceAdd]
  · intro h h'
    rw [ps_conv_succ a b (J+3), ps_conv_succ _ b (J+2), ps_conv_succ _ b (J+1), ps_conv_succ _ b J]
    rw [ps_conv_zero _ b (p-4) q J (fun i hi => by simp only [PowerSeries.coeff_mk]; exact ha _ (by omega)) hb (by omega)]
    simp only [PowerSeries.coeff_mk, zero_add, add_zero, add_assoc, Nat.reduceAdd]

theorem stern_dbl_expand_coeffs {R : Type*} [CommRing R] (G V y V' : PowerSeries R) (hG : G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G) (m : ℕ) (c d : R)
    (hV' : V' = PowerSeries.expand 2 two_ne_zero V - PowerSeries.C c * y)
    (Vz : ∀ j, m+3 ≤ j → j ≤ 2*m+5 → PowerSeries.coeff j (V*G) = 0)
    (Vh : PowerSeries.coeff (2*m+6) (V*G) = 2*c) (Ve : PowerSeries.coeff (2*m+7) (V*G) = 2*d)
    (yz : ∀ j, 2*m+7 ≤ j → j ≤ 4*m+11 → PowerSeries.coeff j (y*G) = 0)
    (ya : PowerSeries.coeff (4*m+12) (y*G) = 2) (yb : PowerSeries.coeff (4*m+13) (y*G) = 2) :
    (∀ j, 2*m+7 ≤ j → j ≤ 4*m+13 → PowerSeries.coeff j (V'*G) = 0) ∧
    PowerSeries.coeff (4*m+14) (V'*G) = 2*c+2*d - c*PowerSeries.coeff (4*m+14) (y*G) ∧
    PowerSeries.coeff (4*m+15) (V'*G) = 2*d - c*PowerSeries.coeff (4*m+15) (y*G) := by
  have E' := ps_expand_two_coeff (V*G)
  have hVG : V'*G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero (V*G) - PowerSeries.C c * (y*G) := by
    rw [hV', map_mul]; linear_combination PowerSeries.expand 2 two_ne_zero V * hG
  have cg : ∀ i, PowerSeries.coeff (i+2) (V'*G) = PowerSeries.coeff (i+2) (PowerSeries.expand 2 two_ne_zero (V*G)) + PowerSeries.coeff (i+1) (PowerSeries.expand 2 two_ne_zero (V*G)) + PowerSeries.coeff i (PowerSeries.expand 2 two_ne_zero (V*G)) - c * PowerSeries.coeff (i+2) (y*G) := by
    intro i
    rw [hVG, map_sub, PowerSeries.coeff_C_mul, add_mul, add_mul, one_mul, map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro j h1 h2
    have ye : c * PowerSeries.coeff j (y*G) = if 4*m+12 ≤ j then 2*c else 0 := by
      split_ifs with h
      · rcases (by omega : j = 4*m+12 ∨ j = 4*m+13) with rfl | rfl
        · rw [ya]; ring
        · rw [yb]; ring
      · rw [yz j h1 (by omega), mul_zero]
    obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
    rw [cg, ye]
    have key : ∀ l, m+3 ≤ l → l ≤ 2*m+6 → PowerSeries.coeff l (V*G) = if l = 2*m+6 then 2*c else 0 := by
      intro l hl hl'
      split_ifs with h
      · rw [h, Vh]
      · exact Vz l hl (by omega)
    rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
    · rw [show 2*l+2 = 2*(l+1) by ring, (E' (l+1)).1, (E' l).2, (E' l).1, key (l+1) (by omega) (by omega), key l (by omega) (by omega)]
      split_ifs <;> first | omega | ring
    · rw [show 2*l+1+2 = 2*(l+1)+1 by ring, show 2*l+1+1 = 2*(l+1) by ring, (E' (l+1)).2, (E' (l+1)).1, (E' l).2, key (l+1) (by omega) (by omega)]
      split_ifs <;> first | omega | ring
  · have h := cg (4*m+12)
    have e1 : PowerSeries.coeff (4*m+12+2) (PowerSeries.expand 2 two_ne_zero (V*G)) = 2*d := by rw [show 4*m+12+2 = 2*(2*m+7) by ring, (E' _).1, Ve]
    have e2 : PowerSeries.coeff (4*m+12+1) (PowerSeries.expand 2 two_ne_zero (V*G)) = 0 := by rw [show 4*m+12+1 = 2*(2*m+6)+1 by ring, (E' _).2]
    have e3 : PowerSeries.coeff (4*m+12) (PowerSeries.expand 2 two_ne_zero (V*G)) = 2*c := by rw [show 4*m+12 = 2*(2*m+6) by ring, (E' _).1, Vh]
    rw [e1, e2, e3] at h
    linear_combination h
  · have h := cg (4*m+13)
    have e1 : PowerSeries.coeff (4*m+13+2) (PowerSeries.expand 2 two_ne_zero (V*G)) = 0 := by rw [show 4*m+13+2 = 2*(2*m+7)+1 by ring, (E' _).2]
    have e2 : PowerSeries.coeff (4*m+13+1) (PowerSeries.expand 2 two_ne_zero (V*G)) = 2*d := by rw [show 4*m+13+1 = 2*(2*m+7) by ring, (E' _).1, Ve]
    have e3 : PowerSeries.coeff (4*m+13) (PowerSeries.expand 2 two_ne_zero (V*G)) = 0 := by rw [show 4*m+13 = 2*(2*m+6)+1 by ring, (E' _).2]
    rw [e1, e2, e3] at h
    linear_combination h

theorem stern_dbl_step {R : Type*} [CommRing R] (G V y : PowerSeries R) (hG : G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G) (m : ℕ) (c d : R)
    (V0 : PowerSeries.coeff 0 V = 1) (Vn : ∀ i, m+4 ≤ i → PowerSeries.coeff i V = 0) (Vz : ∀ j, m+3 ≤ j → j ≤ 2*m+5 → PowerSeries.coeff j (V*G) = 0)
    (Vh : PowerSeries.coeff (2*m+6) (V*G) = 2*c) (Ve : PowerSeries.coeff (2*m+7) (V*G) = 2*d)
    (y0 : PowerSeries.coeff 0 y = 0) (yn : ∀ i, 2*m+8 ≤ i → PowerSeries.coeff i y = 0) (yz : ∀ j, 2*m+7 ≤ j → j ≤ 4*m+11 → PowerSeries.coeff j (y*G) = 0)
    (ya : PowerSeries.coeff (4*m+12) (y*G) = 2) (yb : PowerSeries.coeff (4*m+13) (y*G) = 2) :
    ∃ (V' : PowerSeries R) (a1 a2 a3 c' d' : R), PowerSeries.coeff 0 V' = 1 ∧ (∀ i, 2*m+8 ≤ i → PowerSeries.coeff i V' = 0) ∧ (∀ j, 2*m+7 ≤ j → j ≤ 4*m+13 → PowerSeries.coeff j (V'*G) = 0) ∧
      PowerSeries.coeff (4*m+14) (V'*G) = 2*c' ∧ PowerSeries.coeff (4*m+15) (V'*G) = 2*d' ∧ PowerSeries.coeff 1 V' = a1 ∧
      a1 = -c*PowerSeries.coeff 1 y ∧ a2 = PowerSeries.coeff 1 V - c*PowerSeries.coeff 2 y ∧ a3 = -c*PowerSeries.coeff 3 y ∧
      c' = c + d + c*(a1+a2) ∧ d' = d - c*(PowerSeries.coeff 1 y*c' + a1*(a1+a2) - a2 - a3) := by
  obtain ⟨V', hV'⟩ : ∃ V', V' = PowerSeries.expand 2 two_ne_zero V - PowerSeries.C c * y := ⟨_, rfl⟩
  have co : ∀ i, PowerSeries.coeff i V' = PowerSeries.coeff i (PowerSeries.expand 2 two_ne_zero V) - c * PowerSeries.coeff i y := by
    intro i; rw [hV', map_sub, PowerSeries.coeff_C_mul]
  have E := ps_expand_two_coeff V
  obtain ⟨vz, g1, g2⟩ := stern_dbl_expand_coeffs G V y V' hG m c d hV' Vz Vh Ve yz ya yb
  have v0 : PowerSeries.coeff 0 V' = 1 := by
    have h1 := co 0
    have h2 := (E 0).1
    rw [mul_zero] at h2
    rw [h1, h2, y0, V0]; ring
  have v1 : PowerSeries.coeff 1 V' = -c*PowerSeries.coeff 1 y := by
    have h1 := co 1
    have h2 := (E 0).2
    rw [mul_zero, zero_add] at h2
    rw [h1, h2]; ring
  have v2 : PowerSeries.coeff 2 V' = PowerSeries.coeff 1 V - c*PowerSeries.coeff 2 y := by
    have h1 := co 2
    have h2 := (E 1).1
    rw [mul_one] at h2
    rw [h1, h2]
  have v3 : PowerSeries.coeff 3 V' = -c*PowerSeries.coeff 3 y := by
    have h1 := co 3
    have h2 : PowerSeries.coeff 3 (PowerSeries.expand 2 two_ne_zero V) = 0 := (E 1).2
    rw [h1, h2]; ring
  have vn : ∀ i, 2*m+8 ≤ i → PowerSeries.coeff i V' = 0 := by
    intro i hi
    rw [co, yn i hi]
    rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
    · rw [(E l).1, Vn l (by omega)]; ring
    · rw [(E l).2]; ring
  have sw : y*(V'*G) = V'*(y*G) := by ring
  have z1 : PowerSeries.coeff (4*m+13+1) (y*(V'*G)) = 0 := by
    rw [ps_conv_succ, y0, zero_mul, zero_add]
    exact ps_conv_zero _ _ (2*m+7) (2*m+7) _ (fun i hi => by rw [PowerSeries.coeff_mk]; exact yn _ (by omega)) vz (by omega)
  have z2 : PowerSeries.coeff (4*m+13+1+1) (y*(V'*G)) = PowerSeries.coeff 1 y * PowerSeries.coeff (4*m+14) (V'*G) := by
    rw [ps_conv_succ, y0, zero_mul, zero_add, ps_conv_succ]
    rw [ps_conv_zero _ _ (2*m+6) (2*m+7) (4*m+13) (fun i hi => by simp only [PowerSeries.coeff_mk]; exact yn _ (by omega)) vz (by omega)]
    simp only [PowerSeries.coeff_mk, zero_add, add_zero]
  have w1 := (ps_conv_three_four V' (y*G) (2*m+8) (2*m+7) (4*m+11) vn yz).1 (by omega) (by omega)
  have w2 := (ps_conv_three_four V' (y*G) (2*m+8) (2*m+7) (4*m+11) vn yz).2 (by omega) (by omega)
  rw [← sw] at w1 w2
  have p1 := z1.symm.trans w1
  have p2 := z2.symm.trans w2
  simp only [add_assoc, Nat.reduceAdd] at p1 p2
  rw [ya, yb, v0] at p1 p2
  have h1 : PowerSeries.coeff (4*m+14) (V'*G) = 2*(c + d + c*(PowerSeries.coeff 1 V' + PowerSeries.coeff 2 V')) := by
    rw [g1]; linear_combination c*p1
  refine ⟨V', _, _, _, _, _, v0, vn, vz, h1, ?_, rfl, v1, v2, v3, rfl, rfl⟩
  rw [g2]
  linear_combination c*p2 - c*PowerSeries.coeff 1 y * h1 - c*PowerSeries.coeff 1 V' * p1

theorem stern_dbl_two_arith {R : Type*} [CommRing R] (c d v y1 y2 y3 a1 a2 a3 c' d' z1 z2 z3 b1 b2 b3 c'' d'' : R)
   (hc : ∃ t, c = 4*t) (hd : ∃ t, d = 2+4*t) (hz : ∃ t, z1+z2 = 1+2*t)
   (e1 : a1 = -c*y1) (e2 : a2 = v - c*y2) (e3 : a3 = -c*y3) (e4 : c' = c+d+c*(a1+a2)) (e5 : d' = d - c*(y1*c'+a1*(a1+a2)-a2-a3))
   (f1 : b1 = -c'*z1) (f2 : b2 = a1 - c'*z2) (f3 : b3 = -c'*z3) (f4 : c'' = c'+d'+c'*(b1+b2)) (f5 : d'' = d' - c'*(z1*c''+b1*(b1+b2)-b2-b3)) :
   (∃ t, c' = 2+4*t) ∧ (∃ t, c'' = c + 8*t) ∧ ∃ t, d'' = 2+4*t := by
  obtain ⟨p, rfl⟩ := hc
  obtain ⟨q, rfl⟩ := hd
  obtain ⟨r, hr⟩ := hz
  subst e1 e2 e3
  obtain ⟨c1, hc1⟩ : ∃ t, c' = 2+4*t := ⟨q + p + p*(-(4*p)*y1+(v-4*p*y2)), by rw [e4]; ring⟩
  obtain ⟨k, hk⟩ : ∃ t, c' = 4*p + (2+4*q) + 4*p*v + 8*t := ⟨-2*p*p*(y1+y2), by rw [e4]; ring⟩
  obtain ⟨l, hl⟩ : ∃ t, d' = (2+4*q) + 4*p*v + 8*t := ⟨-p*y1*(1+2*c1)+2*p^2*y1*(-(4*p)*y1+(v-4*p*y2))-2*p^2*y2-2*p^2*y3, by linear_combination e5 - 4*p*y1*hc1⟩
  obtain ⟨B, hB⟩ : ∃ t, b1+b2 = 2+4*t := ⟨-1-r-c1-2*c1*r-p*y1, by linear_combination f1 + f2 - (z1+z2)*hc1 - (2+4*c1)*hr⟩
  obtain ⟨t, ht⟩ : ∃ t, c'' = 4*p+8*t := ⟨1+q+p*v+k+l+c1+B*(1+2*c1), by linear_combination f4 + c'*hB + (2+4*B)*hc1 + hk + hl⟩
  refine ⟨⟨c1, hc1⟩, ⟨t, ht⟩, ?_⟩
  have hb1 : b1 = -2*(1+2*c1)*z1 := by linear_combination f1 - z1*hc1
  have hb2 : b2 = -4*p*y1-2*(1+2*c1)*z2 := by linear_combination f2 - z2*hc1
  have hb3 : b3 = -2*(1+2*c1)*z3 := by linear_combination f3 - z3*hc1
  obtain ⟨I, hI⟩ : ∃ I, z1*c''+b1*(b1+b2)-b2-b3 = 2*I := ⟨z1*(2*p+4*t)-(1+2*c1)*z1*(b1+b2)+2*p*y1+(1+2*c1)*z2+(1+2*c1)*z3, by linear_combination z1*ht + (b1+b2)*hb1 - hb2 - hb3⟩
  exact ⟨q+p*v+2*l-(1+2*c1)*I, by linear_combination f5 - c'*hI - 2*I*hc1 + hl⟩

theorem ps_conv_fin_sum {R : Type*} [CommRing R] (x P : PowerSeries R) (m l : ℕ) (hx : ∀ i, m+1 ≤ i → PowerSeries.coeff i x = 0) :
    PowerSeries.coeff (m+l) (x*P) = ∑ j : Fin (m+1), PowerSeries.coeff (m+l-(j:ℕ)) P * PowerSeries.coeff (j:ℕ) x := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Fin.sum_univ_eq_sum_range (fun j => PowerSeries.coeff (m+l-j) P * PowerSeries.coeff j x) (m+1)]
  symm
  have hs : Finset.range (m+1) ⊆ Finset.range (m+l+1) := by
    intro a ha; rw [Finset.mem_range] at *; omega
  rw [← Finset.sum_subset hs (fun i _ h => by rw [Finset.mem_range, not_lt] at h; rw [hx i h, zero_mul])]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem hankel_solve_padic (P : PowerSeries ℤ) (m : ℕ)
    (hinj : ∀ v : PowerSeries (ZMod 2), (∀ i, m+1 ≤ i → PowerSeries.coeff i v = 0) → (∀ i, m+1 ≤ i+1 → i+2 ≤ 2*(m+1) → PowerSeries.coeff i (v*PowerSeries.map (Int.castRingHom (ZMod 2)) P) = 0) → v = 0) (b : ℕ → ℤ_[2]) :
    ∃ x : PowerSeries ℤ_[2], (∀ i, m+1 ≤ i → PowerSeries.coeff i x = 0) ∧ ∀ l, l ≤ m → PowerSeries.coeff (m+l) (x*PowerSeries.map (Int.castRingHom ℤ_[2]) P) = b l := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ, ∀ l j, M l j = PowerSeries.coeff (m+(l:ℕ)-(j:ℕ)) P := ⟨fun l j => PowerSeries.coeff (m+(l:ℕ)-(j:ℕ)) P, fun _ _ => rfl⟩
  have lift : ∀ {S : Type} [CommRing S] (w : Fin (m+1) → S), ∃ x : PowerSeries S, (∀ i, m+1 ≤ i → PowerSeries.coeff i x = 0) ∧ ∀ j : Fin (m+1), PowerSeries.coeff (j:ℕ) x = w j := by
    intro S _ w
    refine ⟨PowerSeries.mk (fun i => if h : i < m+1 then w ⟨i, h⟩ else 0), fun i hi => ?_, fun j => ?_⟩
    · rw [PowerSeries.coeff_mk, dif_neg (by omega)]
    · rw [PowerSeries.coeff_mk, dif_pos j.2]
  have d2 : ((M.det : ℤ) : ZMod 2) ≠ 0 := by
    intro h0
    have : ((Int.castRingHom (ZMod 2)).mapMatrix M).det = 0 := by rw [← RingHom.map_det]; exact h0
    obtain ⟨w, hw, hw'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr this
    obtain ⟨v, hv, hv'⟩ := lift w
    apply hw
    have : v = 0 := by
      apply hinj v hv
      intro i h1 h2
      obtain ⟨l, rfl⟩ : ∃ l, i = m + l := ⟨i-m, by omega⟩
      rw [ps_conv_fin_sum v _ m l hv]
      have := congrFun hw' ⟨l, by omega⟩
      rw [Matrix.mulVec, dotProduct] at this
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
      rw [hv' j, RingHom.mapMatrix_apply, Matrix.map_apply, hM, PowerSeries.coeff_map]
    funext j
    rw [← hv' j, this]; simp
  have du : IsUnit ((Int.castRingHom ℤ_[2]).mapMatrix M).det := by
    rw [← RingHom.map_det, eq_intCast, PadicInt.isUnit_iff]
    by_contra h
    have h' := lt_of_le_of_ne (PadicInt.norm_le_one _) h
    rw [PadicInt.norm_int_lt_one_iff_dvd] at h'
    exact d2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h')
  obtain ⟨x, hx, hx'⟩ := lift ((((Int.castRingHom ℤ_[2]).mapMatrix M)⁻¹).mulVec (fun l => b l))
  refine ⟨x, hx, fun l hl => ?_⟩
  rw [ps_conv_fin_sum x _ m l hx]
  have h := congrFun (show ((Int.castRingHom ℤ_[2]).mapMatrix M).mulVec ((((Int.castRingHom ℤ_[2]).mapMatrix M)⁻¹).mulVec (fun l : Fin (m+1) => b l)) = _ by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ du, Matrix.one_mulVec]) ⟨l, by omega⟩
  rw [Matrix.mulVec, dotProduct] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  rw [hx' j, RingHom.mapMatrix_apply, Matrix.map_apply, hM, PowerSeries.coeff_map]

theorem stern_second_last_solution (f : PowerSeries (ZMod 2))
    (h : f * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * f^2) (k : ℕ) (hk : k % 2 = 0)
    (x : PowerSeries (ZMod 2)) (hx : ∀ i, 4*k+5 ≤ i → PowerSeries.coeff i x = 0)
    (hx0 : ∀ j, 4*k+4 ≤ j → j ≤ 8*k+6 → PowerSeries.coeff j (x*f) = 0) (hx1 : PowerSeries.coeff (8*k+7) (x*f) = 1) (hx2 : PowerSeries.coeff (8*k+8) (x*f) = 0) :
    PowerSeries.coeff 1 x = 1 := by
  obtain ⟨Fh, H0, H1, H2⟩ := stern_conv_lift_exists
  obtain ⟨F, hF⟩ : ∃ F : ℕ → PowerSeries (ZMod 2), ∀ k, F k = PowerSeries.map (Int.castRingHom (ZMod 2)) (Fh k) := ⟨_, fun _ => rfl⟩
  have F0 : F 0 = 0 := by rw [hF, H0, map_zero]
  have F1 : F 1 = 1 := by rw [hF, H1, map_one]
  have F2 : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k := by
    intro k; rw [hF, hF, hF, H2 k]; simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat]
  have uT : IsUnit (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2)) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  obtain ⟨U, hU⟩ := uT.exists_right_inv
  have O := stern_orth_exact _ f U F rfl h hU F0 F1 F2
  have cT : ∀ a : PowerSeries (ZMod 2), PowerSeries.coeff 0 (a * (1 + PowerSeries.X + PowerSeries.X^2)) = PowerSeries.coeff 0 a ∧ PowerSeries.coeff 1 (a * (1 + PowerSeries.X + PowerSeries.X^2)) = PowerSeries.coeff 1 a + PowerSeries.coeff 0 a := by
    intro a
    have e : a * (1 + PowerSeries.X + PowerSeries.X^2) = a + PowerSeries.X*(a + PowerSeries.X*a) := by ring
    constructor
    · rw [e, map_add, PowerSeries.coeff_zero_X_mul, add_zero]
    · rw [e, map_add, show 1 = 0+1 by rfl, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero]
  have one1 : PowerSeries.coeff 1 (1 : PowerSeries (ZMod 2)) = 0 := by rw [PowerSeries.coeff_one, if_neg (by omega)]
  have one0 : PowerSeries.coeff 0 (1 : PowerSeries (ZMod 2)) = 1 := by rw [PowerSeries.coeff_one, if_pos rfl]
  have u0 : PowerSeries.coeff 0 U = 1 := by rw [← (cT U).1, mul_comm, hU, one0]
  have u1 : PowerSeries.coeff 1 U = 1 := by
    have := (cT U).2
    rw [mul_comm, hU, one1, u0] at this
    generalize PowerSeries.coeff 1 U = a at *; revert a; decide
  have ch : ∀ i, i < 4 → PowerSeries.coeff i (f * (1 + PowerSeries.X + PowerSeries.X^2)) = PowerSeries.coeff i (1 * (1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries (ZMod 2))) := by
    intro i hi; rw [h, one_mul, map_add _ _ (PowerSeries.X^4*f^2), PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
  have f0 : PowerSeries.coeff 0 f = 1 := by rw [← (cT f).1, ch 0 (by omega), (cT 1).1, one0]
  have f1 : PowerSeries.coeff 1 f = 0 := by
    have := ch 1 (by omega)
    rw [(cT f).2, (cT 1).2, f0, one0, one1] at this
    linear_combination this
  have m1 : ∀ a b : PowerSeries (ZMod 2), PowerSeries.coeff 1 (a*b) = PowerSeries.coeff 0 a * PowerSeries.coeff 1 b + PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := by
    intro a b; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [Finset.sum_range_succ]
  have m0 : ∀ a b : PowerSeries (ZMod 2), PowerSeries.coeff 0 (a*b) = PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
    intro a b; simp
  have pw : ∀ n : ℕ, PowerSeries.coeff 0 ((f^2*U)^n) = 1 ∧ PowerSeries.coeff 1 ((f^2*U)^n) = (n : ZMod 2) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact ⟨one0, by rw [one1]; simp⟩
    | succ n ih => rw [pow_succ, m0, m1, ih.1, ih.2, m0, m1, sq, m0, m1, f0, f1, u0, u1]; constructor <;> push_cast <;> ring
  have kz : (k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff k 2).mpr (Nat.dvd_of_mod_eq_zero hk)
  have mone : ∀ n : ℕ, ((-1 : ZMod 2))^n = 1 := by intro n; rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
  have c1 : ∀ n : ℕ, PowerSeries.coeff 1 (F (n+1)) = (n : ZMod 2) := by
    intro n
    induction n with
    | zero => rw [F1, one1]; simp
    | succ n ih =>
      have e : F (n+2) = F (n+1) * (1 + PowerSeries.X + PowerSeries.X^2) + PowerSeries.X^4*(-2*F (n+1) - PowerSeries.X^4 * F n) := by rw [F2]; ring
      rw [show n+1+1 = n+2 by rfl, e, map_add, (cT _).2, ih, (O n).2.1, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]; push_cast; ring
  obtain ⟨s1, _, A, eA, a1, l1⟩ := O k
  obtain ⟨s2, _, B, eB, b1, l2⟩ := O (k+1)
  have key : x - (PowerSeries.X^3*F (k+1) + PowerSeries.X^4*F (k+1) + F (k+1+1)) = 0 := by
    apply stern_hankel_phi_kernel f (by linear_combination h) (4*k+5) (by omega)
    · intro i hi
      rw [map_sub, map_add, map_add, hx i hi, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', if_pos (by omega), if_pos (by omega), s1 _ (by omega), s1 _ (by omega), s2 _ (by omega)]; ring
    · intro i h1 h2
      have e : (x - (PowerSeries.X^3*F (k+1) + PowerSeries.X^4*F (k+1) + F (k+1+1)))*f = x*f - (PowerSeries.X^3*(A + PowerSeries.X^(8*k+4)*(f^2*U)^(k+1)) + PowerSeries.X^4*(A + PowerSeries.X^(8*k+4)*(f^2*U)^(k+1)) + (B + PowerSeries.X^(8*(k+1)+4)*(f^2*U)^(k+1+1))) := by
        rw [← eA, ← eB]; ring
      rw [e]
      simp only [map_sub, map_add, PowerSeries.coeff_X_pow_mul']
      rw [if_pos (by omega : 3 ≤ i), if_pos (by omega : 4 ≤ i), if_neg (by omega : ¬ 8*(k+1)+4 ≤ i), a1 (i-3) (by omega)]
      rcases (by omega : i = 4*k+4 ∨ (4*k+4 < i ∧ i ≤ 8*k+6) ∨ i = 8*k+7 ∨ i = 8*k+8) with rfl | h3 | rfl | rfl
      · rw [hx0 _ (by omega) (by omega), show 4*k+4-4 = 4*k by omega, l1, show 4*k+4 = 4*(k+1) by ring, l2, if_neg (by omega), if_neg (by omega), mone, mone]; decide
      · rw [hx0 _ (by omega) (by omega), a1 (i-4) (by omega), b1 i (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · rw [hx1, a1 _ (by omega), b1 _ (by omega), if_pos (by omega), if_neg (by omega), show 8*k+7-3-(8*k+4) = 0 by omega, (pw _).1]; ring
      · rw [hx2, a1 _ (by omega), b1 _ (by omega), if_pos (by omega), if_pos (by omega), show 8*k+8-3-(8*k+4) = 1 by omega, show 8*k+8-4-(8*k+4) = 0 by omega, (pw _).1, (pw _).2]; push_cast; rw [kz]; decide
  have : PowerSeries.coeff 1 x = PowerSeries.coeff 1 (PowerSeries.X^3*F (k+1) + PowerSeries.X^4*F (k+1) + F (k+1+1)) := by rw [sub_eq_zero.mp key]
  rw [this, map_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', if_neg (by omega), if_neg (by omega), c1]
  push_cast; rw [kz]; ring

theorem stern_dbl_y_exists (G K : PowerSeries ℤ) (hG : G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G)
    (hK : G * (1 - PowerSeries.X - PowerSeries.X^2) = 1 + 2 * PowerSeries.X^3 * K) (hc : PowerSeries.constantCoeff G = 1) (k : ℕ) (hk : k % 2 = 0) :
    ∃ y : PowerSeries ℤ_[2], PowerSeries.coeff 0 y = 0 ∧ (∀ i, 4*k+8 ≤ i → PowerSeries.coeff i y = 0) ∧
      (∀ j, 4*k+7 ≤ j → j ≤ 8*k+11 → PowerSeries.coeff j (y * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 0) ∧
      PowerSeries.coeff (8*k+12) (y * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 2 ∧ PowerSeries.coeff (8*k+13) (y * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 2 ∧
      ∃ t, PowerSeries.coeff 1 y + PowerSeries.coeff 2 y = 1 + 2*t := by
  have c2 := powerSeries_zmod_two_two_eq_zero
  obtain ⟨Y, P, θ, Z, g1, g2, hP, hθ⟩ := stern_graft_mod_four G K hG hK hc
  have hfT : PowerSeries.map (Int.castRingHom (ZMod 2)) P * (1 + PowerSeries.X + PowerSeries.X^2) = 1 + PowerSeries.X + PowerSeries.X^2 + PowerSeries.X^4 * (PowerSeries.map (Int.castRingHom (ZMod 2)) P)^2 := by
    have mf : PowerSeries.map (Int.castRingHom (ZMod 2)) P = PowerSeries.map (Int.castRingHom (ZMod 2)) θ := by
      rw [hP]; simp only [map_add, map_mul, map_ofNat, c2, show (4 : PowerSeries (ZMod 2)) = 2 * 2 by norm_num]; ring
    have := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hθ
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_expand, zmod_two_expand_eq_sq] at this
    rw [mf]
    linear_combination this - (1 + PowerSeries.X) * c2
  obtain ⟨x, hx, hb⟩ := hankel_solve_padic P (4*k+4) (stern_hankel_phi_kernel _ (by linear_combination hfT) (4*k+4+1) (by omega)) (fun l => if l = 4*k+3 then -1 else if l = 4*k+4 then -2 else 0)
  have hg1 := congrArg (PowerSeries.map (Int.castRingHom ℤ_[2])) g1
  have hg2 := congrArg (PowerSeries.map (Int.castRingHom ℤ_[2])) g2
  have mPP : PowerSeries.map (PadicInt.toZMod (p := 2)) (PowerSeries.map (Int.castRingHom ℤ_[2]) P) = PowerSeries.map (Int.castRingHom (ZMod 2)) P := by
    ext i; rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast, map_intCast]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X, pow_zero, zero_add] at hg1 hg2
  generalize PowerSeries.map (Int.castRingHom ℤ_[2]) G = G' at *
  generalize PowerSeries.map (Int.castRingHom ℤ_[2]) Y = Y' at *
  generalize PowerSeries.map (Int.castRingHom ℤ_[2]) P = P' at *
  have r1 : ∀ j, 4*k+4 ≤ j → j ≤ 8*k+6 → PowerSeries.coeff j (x*P') = 0 := by
    intro j h1 h2
    have := hb (j-(4*k+4)) (by omega)
    rw [show 4*k+4+(j-(4*k+4)) = j by omega] at this
    rw [this, if_neg (by omega), if_neg (by omega)]
  have r2 : PowerSeries.coeff (8*k+7) (x*P') = -1 := by
    have := hb (4*k+3) (by omega)
    rw [show 4*k+4+(4*k+3) = 8*k+7 by omega] at this
    rw [this, if_pos rfl]
  have r3 : PowerSeries.coeff (8*k+8) (x*P') = -2 := by
    have := hb (4*k+4) (by omega)
    rw [show 4*k+4+(4*k+4) = 8*k+8 by omega] at this
    rw [this, if_neg (by omega), if_pos rfl]
  have x1 : ∃ t, PowerSeries.coeff 1 x = 1 + 2*t := by
    have h1 : PowerSeries.coeff 1 (PowerSeries.map (PadicInt.toZMod (p := 2)) x) = 1 := by
      refine stern_second_last_solution _ hfT k hk _ (fun i hi => by rw [PowerSeries.coeff_map, hx i hi, map_zero]) (fun j h1 h2 => ?_) ?_ ?_
      · rw [← mPP, ← map_mul, PowerSeries.coeff_map, r1 j h1 h2, map_zero]
      · rw [← mPP, ← map_mul, PowerSeries.coeff_map, r2, map_neg, map_one]; decide
      · rw [← mPP, ← map_mul, PowerSeries.coeff_map, r3, map_neg, map_ofNat]; decide
    rw [PowerSeries.coeff_map] at h1
    have h2 : PowerSeries.coeff 1 x - 1 ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by rw [RingHom.mem_ker, map_sub, h1, map_one, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
    obtain ⟨t, ht⟩ := h2
    exact ⟨t, by push_cast at ht; linear_combination ht⟩
  obtain ⟨A, B, hs, hA, B0, B1⟩ : ∃ A B : PowerSeries ℤ_[2], x*P' = A + PowerSeries.X^(8*k+7)*B ∧ (∀ i, 4*k+4 ≤ i → PowerSeries.coeff i A = 0) ∧ PowerSeries.coeff 0 B = -1 ∧ PowerSeries.coeff 1 B = -2 := by
    refine ⟨PowerSeries.mk (fun i => if i < 4*k+4 then PowerSeries.coeff i (x*P') else 0), PowerSeries.mk (fun i => PowerSeries.coeff (8*k+7+i) (x*P')), ?_, ?_, ?_, ?_⟩
    · ext i
      rw [map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
      by_cases h1 : i < 4*k+4
      · rw [if_pos h1, if_neg (by omega), add_zero]
      · by_cases h2 : 8*k+7 ≤ i
        · rw [if_neg h1, if_pos h2, PowerSeries.coeff_mk, show 8*k+7+(i-(8*k+7)) = i by omega, zero_add]
        · rw [if_neg h1, if_neg h2, r1 i (by omega) (by omega), zero_add]
    · intro i hi; rw [PowerSeries.coeff_mk, if_neg (by omega)]
    · rw [PowerSeries.coeff_mk]; exact r2
    · rw [PowerSeries.coeff_mk]; exact r3
  obtain ⟨u, hu⟩ : ∃ u, u = x + 2*(PowerSeries.X*(x + PowerSeries.X*A)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -3*x + 2*(1-PowerSeries.X)*A := ⟨_, rfl⟩
  have cc : ∀ (g : PowerSeries ℤ_[2]) (i : ℕ), PowerSeries.coeff i (2*g) = 2 * PowerSeries.coeff i g := by
    intro g i
    rw [show (2 : PowerSeries ℤ_[2]) = PowerSeries.C 2 from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul]
  have sX : ∀ (g : PowerSeries ℤ_[2]) (n : ℕ), (∀ i, n ≤ i → PowerSeries.coeff i g = 0) → ∀ i, n+1 ≤ i → PowerSeries.coeff i (PowerSeries.X*g) = 0 := by
    intro g n h i hi
    obtain ⟨i, rfl⟩ : ∃ l, i = l+1 := ⟨i-1, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul, h i (by omega)]
  have uz : ∀ i, 4*k+6 ≤ i → PowerSeries.coeff i u = 0 := by
    intro i hi
    rw [hu, map_add, cc, hx i (by omega), sX _ (4*k+5) (fun j hj => by rw [map_add, hx j hj, sX _ (4*k+4) hA j hj, add_zero]) i hi]; ring
  have hy : PowerSeries.X*(x + PowerSeries.X*(x + PowerSeries.X*w)) = PowerSeries.X*((1-PowerSeries.X)*u - PowerSeries.X^2*x) := by rw [hw, hu]; ring
  have hyG : (PowerSeries.X*(x + PowerSeries.X*(x + PowerSeries.X*w)))*G' = PowerSeries.X*u + PowerSeries.X^(8*k+12)*(-(2*(B*(Y'*G')))) := by
    rw [hy, show 8*k+12 = 5+(8*k+7) by ring, pow_add, hu]; linear_combination PowerSeries.X*((x + 2*(PowerSeries.X*(x + PowerSeries.X*A)))*hg1 + PowerSeries.X^2*G'*x*hg2 - 2*PowerSeries.X^4*G'*Y'*hs)
  obtain ⟨R, hR⟩ : ∃ R, Y'*G' = 1 - PowerSeries.X + PowerSeries.X^2*R :=
    ⟨5*(Y'*G') + 4*PowerSeries.X*P'*(Y'*G') - 2*P'*(Y'*G') - G' - PowerSeries.X*(Y'*G'), by
      linear_combination G'*(1-2*PowerSeries.X)*hg2 + (1 - PowerSeries.X)*hg1⟩
  have W : B*(Y'*G') = B + PowerSeries.X*(-B + PowerSeries.X*(R*B)) := by rw [hR]; ring
  refine ⟨PowerSeries.X*(x + PowerSeries.X*(x + PowerSeries.X*w)), PowerSeries.coeff_zero_X_mul _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hy]
    refine sX _ (4*k+7) (fun j hj => ?_) i hi
    rw [show (1-PowerSeries.X)*u - PowerSeries.X^2*x = u - PowerSeries.X*u - PowerSeries.X*(PowerSeries.X*x) by ring, map_sub, map_sub, uz j (by omega), sX u _ uz j hj, sX _ (4*k+6) (sX x (4*k+5) hx) j hj]; ring
  · intro j h1 h2
    rw [hyG, map_add, sX u _ uz j h1, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
  · rw [hyG, map_add, sX u _ uz _ (by omega), PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, map_neg, cc, W, map_add, PowerSeries.coeff_zero_X_mul, B0]; ring
  · rw [hyG, map_add, sX u _ uz _ (by omega), PowerSeries.coeff_X_pow_mul', if_pos (by omega), show 8*k+13-(8*k+12) = 0+1 by omega, map_neg, cc, W, map_add, PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_zero_X_mul, map_neg, B0, zero_add, B1]; ring
  · obtain ⟨t, ht⟩ := x1
    refine ⟨PowerSeries.coeff 0 x + t, ?_⟩
    have q1 : ∀ g : PowerSeries ℤ_[2], PowerSeries.coeff 1 (PowerSeries.X*g) = PowerSeries.coeff 0 g := fun g => PowerSeries.coeff_succ_X_mul 0 g
    have q2 : ∀ g : PowerSeries ℤ_[2], PowerSeries.coeff 2 (PowerSeries.X*g) = PowerSeries.coeff 1 g := fun g => PowerSeries.coeff_succ_X_mul 1 g
    rw [q1, q2, map_add, map_add, PowerSeries.coeff_zero_X_mul, q1, map_add, PowerSeries.coeff_zero_X_mul, ht]; ring

theorem stern_level_four (G K : PowerSeries ℤ) (hG : G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G)
    (hK : G * (1 - PowerSeries.X - PowerSeries.X^2) = 1 + 2 * PowerSeries.X^3 * K) (hc : PowerSeries.constantCoeff G = 1)
    (L : ℕ → ℤ_[2] → Prop) (hL : ∀ m c, L m c ↔ ∃ (V : PowerSeries ℤ_[2]) (d : ℤ_[2]), PowerSeries.coeff 0 V = 1 ∧ (∀ i, m+4 ≤ i → PowerSeries.coeff i V = 0) ∧
      (∀ i, m+3 ≤ i → i ≤ 2*m+5 → PowerSeries.coeff i (V * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 0) ∧
      PowerSeries.coeff (2*m+6) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 2*c ∧ PowerSeries.coeff (2*m+7) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 2*d ∧ ∃ t, d = 2+4*t)
    (j : ℕ) (c : ℤ_[2]) (h4 : ∃ t, c = 4*t) (h : L (4*j) c) :
    (∃ t, L (4*(2*j+1)) (2+4*t)) ∧ ∃ t, L (4*(4*j+3)) (c+8*t) := by
  have hG' := congrArg (PowerSeries.map (Int.castRingHom ℤ_[2])) hG
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_expand] at hG'
  obtain ⟨y, y0, yn, yz, ya, yb, _⟩ := stern_dbl_y_exists G K hG hK hc (2*j) (by omega)
  obtain ⟨z, z0, zn, zz, za, zb, zt⟩ := stern_dbl_y_exists G K hG hK hc (4*j+2) (by omega)
  obtain ⟨V, d, V0, Vn, Vz, Vh, Ve, hd⟩ := (hL _ _).mp h
  generalize PowerSeries.map (Int.castRingHom ℤ_[2]) G = g at *
  obtain ⟨V1, a1, a2, a3, c1, d1, p0, pn, pz, ph, pe, pa, e1, e2, e3, e4, e5⟩ := stern_dbl_step g V y hG' (4*j) c d V0 Vn Vz Vh Ve y0
    (fun i hi => yn i (by omega)) (fun i h1 h2 => yz i (by omega) (by omega)) (by rw [← ya]; congr 2; omega) (by rw [← yb]; congr 2; omega)
  obtain ⟨V2, b1, b2, b3, c2, d2, q0, qn, qz, qh, qe, qa, f1, f2, f3, f4, f5⟩ := stern_dbl_step g V1 z hG' (4*(2*j+1)) c1 d1 p0 (fun i hi => pn i (by omega)) (fun i h1 h2 => pz i (by omega) (by omega))
    (by rw [← ph]; congr 2; omega) (by rw [← pe]; congr 2; omega) z0
    (fun i hi => zn i (by omega)) (fun i h1 h2 => zz i (by omega) (by omega)) (by rw [← za]; congr 2; omega) (by rw [← zb]; congr 2; omega)
  rw [pa] at f2
  obtain ⟨⟨t1, r1⟩, ⟨t2, r2⟩, r3⟩ := stern_dbl_two_arith c d _ _ _ _ a1 a2 a3 c1 d1 _ _ _ b1 b2 b3 c2 d2 h4 hd zt e1 e2 e3 e4 e5 f1 f2 f3 f4 f5
  have hd1 : ∃ t, d1 = 2+4*t := by
    obtain ⟨p, hp⟩ := h4
    obtain ⟨q, hq⟩ := hd
    exact ⟨q - p*(PowerSeries.coeff 1 y*c1 + a1*(a1+a2) - a2 - a3), by rw [e5, hp, hq]; ring⟩
  constructor
  · refine ⟨t1, (hL _ _).mpr ⟨V1, d1, p0, fun i hi => pn i (by omega), fun i h1 h2 => pz i (by omega) (by omega), ?_, ?_, hd1⟩⟩
    · rw [← r1, ← ph]; congr 2; omega
    · rw [← pe]; congr 2; omega
  · refine ⟨t2, (hL _ _).mpr ⟨V2, d2, q0, fun i hi => qn i (by omega), fun i h1 h2 => qz i (by omega) (by omega), ?_, ?_, r3⟩⟩
    · rw [← r2, ← qh]; congr 2; omega
    · rw [← qe]; congr 2; omega

theorem stern_level_chain (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1))
    (L : ℕ → ℤ_[2] → Prop) (hL : ∀ m c, L m c ↔ ∃ (V : PowerSeries ℤ_[2]) (d : ℤ_[2]), PowerSeries.coeff 0 V = 1 ∧ (∀ i, m+4 ≤ i → PowerSeries.coeff i V = 0) ∧
      (∀ i, m+3 ≤ i → i ≤ 2*m+5 → PowerSeries.coeff i (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 0) ∧
      PowerSeries.coeff (2*m+6) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2*c ∧ PowerSeries.coeff (2*m+7) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2*d ∧ ∃ t, d = 2+4*t)
    (j : ℕ) (c : ℤ_[2]) (h4 : ∃ t, c = 4*t) (h : L (4*j) c) (a : ℕ) :
    ∃ j' t t', j'+1 = (j+1)*4^a ∧ L (4*j') (c+8*t) ∧ L (4*(2*j'+1)) (2+4*t') := by
  obtain ⟨hG, K, hK⟩ := stern_gf_identities s h0 h1 heven hodd (PowerSeries.mk fun i => s (i+1)) (fun i => PowerSeries.coeff_mk _ _)
  have hc : PowerSeries.constantCoeff (PowerSeries.mk fun i => s (i+1)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h1]
  have step := stern_level_four _ K hG hK hc L hL
  obtain ⟨u, hu⟩ := h4
  suffices H : ∃ j' t, j'+1 = (j+1)*4^a ∧ L (4*j') (c+8*t) by
    obtain ⟨j', t, e, l⟩ := H
    obtain ⟨t', l'⟩ := (step j' _ ⟨u+2*t, by rw [hu]; ring⟩ l).1
    exact ⟨j', t, t', e, l, l'⟩
  induction a with
  | zero => exact ⟨j, 0, by simp, by simpa using h⟩
  | succ a ih =>
    obtain ⟨j', t, e, l⟩ := ih
    obtain ⟨t', l'⟩ := (step j' _ ⟨u+2*t, by rw [hu]; ring⟩ l).2
    exact ⟨4*j'+3, t+t', by rw [pow_succ]; linarith, by rw [show c+8*(t+t') = c+8*t+8*t' by ring]; exact l'⟩

theorem ps_conv_three {R : Type*} [CommRing R] (A B : PowerSeries R) (a b n : ℕ) (hA : ∀ i, a ≤ i → PowerSeries.coeff i A = 0)
    (hB : ∀ i, b ≤ i → i ≤ n → PowerSeries.coeff i B = 0) (h : a + b ≤ n + 4) :
    PowerSeries.coeff (n+3) (A*B) = PowerSeries.coeff 0 A * PowerSeries.coeff (n+3) B + PowerSeries.coeff 1 A * PowerSeries.coeff (n+2) B + PowerSeries.coeff 2 A * PowerSeries.coeff (n+1) B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp only [Nat.zero_add, Nat.reduceAdd, Nat.sub_zero, show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega]
    ring
  · intro i hi
    have hi := Finset.mem_range.mp hi
    dsimp only
    by_cases hh : a ≤ i+1+1+1
    · rw [hA _ hh, zero_mul]
    · rw [hB _ (by omega) (by omega), mul_zero]

theorem padic_two_odd_ne_zero (a : ℤ_[2]) : 1 + 2*a ≠ 0 := by
  intro h
  have h2 : IsUnit (2 : ℤ_[2]) := IsUnit.of_mul_eq_one (-a) (by linear_combination -h)
  exact (by exact_mod_cast PadicInt.prime_p (p := 2) : Prime (2 : ℤ_[2])).not_unit h2

theorem stern_level_odd_ne_zero_of_unit (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) (j : ℕ) (V x : PowerSeries ℤ_[2]) (c d : ℤ_[2])
    (hc : ∃ t, c = 8*t) (hd : ∃ t, d = 2+4*t)
    (Vn : ∀ i, 4*j+4 ≤ i → PowerSeries.coeff i V = 0)
    (Vz : ∀ i, 4*j+3 ≤ i → i ≤ 2*(4*j)+5 → PowerSeries.coeff i (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 0)
    (Vh : PowerSeries.coeff (2*(4*j)+6) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2*c)
    (Ve : PowerSeries.coeff (2*(4*j)+7) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2*d)
    (xn : ∀ i, 4*j+3 ≤ i → PowerSeries.coeff i x = 0)
    (xz : ∀ i, 4*j+2 ≤ i → i ≤ 8*j+3 → PowerSeries.coeff i (x * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 0)
    (xh : PowerSeries.coeff (8*j+4) (x * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2) :
    Matrix.det (Matrix.of (fun i j : Fin (4*(j+1)+1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
  apply hankel_det_ne_zero_of_kernel
  obtain ⟨hG, K, hK⟩ := stern_gf_identities s h0 h1 heven hodd (PowerSeries.mk fun i => s (i+1)) (fun i => PowerSeries.coeff_mk _ _)
  obtain ⟨F, P, e1, e2, e3⟩ := stern_graft_algebra _ K hG hK (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h1])
  have c2 : (2 : PowerSeries ℤ) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  have ker := stern_hankel_descent 0 (4*j+1+0+1) _ _ F e1 (fun i hi => by
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, if_neg (by omega), if_neg (by omega), sub_zero]) (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp)
    (stern_hankel_descent 0 (4*j+1) F _ _ e2 (fun i hi => by
      rw [map_add, c2, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_X, if_neg (by omega), if_neg (by omega)]; simp) (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp)
    (hankel_kernel_lift_two P (4*j+1) (stern_hankel_phi_kernel _ e3 (4*j+1) (by omega))))
  generalize (PowerSeries.mk fun i => s (i+1)) = G at *
  intro v hv hk
  have hkp : ∀ i, 4*j+4 ≤ i → i ≤ 8*j+8 → PowerSeries.coeff i (PowerSeries.map (Int.castRingHom ℤ_[2]) (v*G)) = 0 := fun i a b => by
    rw [PowerSeries.coeff_map, hk i (by omega) (by omega), map_zero]
  have hvp : ∀ i, 4*j+5 ≤ i → PowerSeries.coeff i (PowerSeries.map (Int.castRingHom ℤ_[2]) v) = 0 := fun i a => by
    rw [PowerSeries.coeff_map, hv i (by omega), map_zero]
  have sw : ∀ A : PowerSeries ℤ_[2], A * (PowerSeries.map (Int.castRingHom ℤ_[2]) (v*G)) = PowerSeries.map (Int.castRingHom ℤ_[2]) v * (A * PowerSeries.map (Int.castRingHom ℤ_[2]) G) := fun A => by rw [map_mul]; ring
  have R1 : PowerSeries.coeff (8*j+5+3) (V * (PowerSeries.map (Int.castRingHom ℤ_[2]) (v*G))) = 0 :=
    ps_conv_zero _ _ (4*j+4) (4*j+4) _ Vn (fun i a b => hkp i a (by omega)) (by omega)
  have R2 : PowerSeries.coeff (8*j+4+3) (V * (PowerSeries.map (Int.castRingHom ℤ_[2]) (v*G))) = 0 :=
    ps_conv_zero _ _ (4*j+4) (4*j+4) _ Vn (fun i a b => hkp i a (by omega)) (by omega)
  have R3 : PowerSeries.coeff (8*j+3+3) (x * (PowerSeries.map (Int.castRingHom ℤ_[2]) (v*G))) = 0 :=
    ps_conv_zero _ _ (4*j+3) (4*j+4) _ xn (fun i a b => hkp i a (by omega)) (by omega)
  have ev : ∃ e, PowerSeries.coeff (8*j+8) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 2*e := by
    have hK' := congrArg (PowerSeries.map (Int.castRingHom ℤ_[2])) hK
    simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat] at hK'
    generalize PowerSeries.map (Int.castRingHom ℤ_[2]) K = K' at hK'
    generalize PowerSeries.map (Int.castRingHom ℤ_[2]) G = G' at *
    have E : V * G' = PowerSeries.X * (V * G') + PowerSeries.X^2 * (V * G') + V + PowerSeries.C 2 * (PowerSeries.X^3 * K' * V) := by
      rw [show (PowerSeries.C (2:ℤ_[2])) = 2 from map_ofNat _ 2]
      linear_combination V * hK'
    have E' := congrArg (PowerSeries.coeff (8*j+8)) E
    rw [map_add, map_add, map_add, PowerSeries.coeff_C_mul] at E'
    generalize PowerSeries.coeff (8*j+8) (PowerSeries.X^3 * K' * V) = r at E'
    have q1 : PowerSeries.coeff (8*j+8) (PowerSeries.X * (V*G')) = 2*d := by
      rw [show 8*j+8 = (2*(4*j)+7)+1 by ring, PowerSeries.coeff_succ_X_mul, Ve]
    have q2 : PowerSeries.coeff (8*j+8) (PowerSeries.X^2 * (V*G')) = 2*c := by
      rw [show 8*j+8 = (2*(4*j)+6)+2 by ring, PowerSeries.coeff_X_pow_mul, Vh]
    exact ⟨d+c+r, by rw [E', q1, q2, Vn _ (by omega)]; ring⟩
  obtain ⟨e, he⟩ := ev
  rw [sw, ps_conv_three _ _ (4*j+5) (4*j+3) _ hvp (fun i a b => Vz i a (by omega)) (by omega), he, show 8*j+5+2 = 2*(4*j)+7 by ring, show 8*j+5+1 = 2*(4*j)+6 by ring, Ve, Vh] at R1
  rw [sw, ps_conv_three _ _ (4*j+5) (4*j+3) _ hvp (fun i a b => Vz i a (by omega)) (by omega), show 8*j+4+3 = 2*(4*j)+7 by ring, show 8*j+4+2 = 2*(4*j)+6 by ring, Ve, Vh, Vz _ (by omega) (by omega)] at R2
  rw [sw, ps_conv_three _ _ (4*j+5) (4*j+2) _ hvp xz (by omega), show 8*j+3+1 = 8*j+4 by ring, xh] at R3
  obtain ⟨t, rfl⟩ := hc
  obtain ⟨u, rfl⟩ := hd
  generalize PowerSeries.coeff (8*j+3+3) (x * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = q at R3
  generalize PowerSeries.coeff (8*j+3+2) (x * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = p at R3
  have two : (2:ℤ_[2]) ≠ 0 := two_ne_zero
  have v0 : PowerSeries.coeff 0 (PowerSeries.map (Int.castRingHom ℤ_[2]) v) = 0 := by
    have : PowerSeries.coeff 0 (PowerSeries.map (Int.castRingHom ℤ_[2]) v) * (2*(2*(2*(1+2*(2*u+2*u^2 - e*t + 4*t^2*q - t*(1+2*u)*p))))) = 0 := by
      linear_combination (2+4*u)*R2 - (8*t)*R1 + (8*t)^2*R3 - 4*t*p*R2
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero two (mul_ne_zero two (mul_ne_zero two (padic_two_odd_ne_zero _))))
  have v1 : PowerSeries.coeff 1 (PowerSeries.map (Int.castRingHom ℤ_[2]) v) = 0 := by
    have : PowerSeries.coeff 1 (PowerSeries.map (Int.castRingHom ℤ_[2]) v) * (2*(2*(1+2*(u-t*p)))) = 0 := by
      linear_combination R1 - 8*t*R3 + (8*t*q - 2*e)*v0
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero two (mul_ne_zero two (padic_two_odd_ne_zero _)))
  rw [PowerSeries.coeff_map, eq_intCast] at v0 v1
  have v0 : PowerSeries.coeff 0 v = 0 := by exact_mod_cast v0
  have v1 : PowerSeries.coeff 1 v = 0 := by exact_mod_cast v1
  obtain ⟨w, rfl⟩ : PowerSeries.X^2 ∣ v := PowerSeries.X_pow_dvd_iff.mpr (fun m hm => by interval_cases m <;> assumption)
  rw [ker w (fun i hi => by rw [← PowerSeries.coeff_X_pow_mul w 2 i]; exact hv _ (by omega))
    (fun i a b => by rw [← PowerSeries.coeff_X_pow_mul _ 2 i, ← mul_assoc]; exact hk _ (by omega) (by omega)), mul_zero]

theorem stern_graft_residue (G K : PowerSeries ℤ) (hG : G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G)
    (hK : G * (1 - PowerSeries.X - PowerSeries.X^2) = 1 + 2 * PowerSeries.X^3 * K) :
    ∃ f : PowerSeries (ZMod 2), (1+PowerSeries.X+PowerSeries.X^2) * PowerSeries.map (Int.castRingHom (ZMod 2)) K - 1 = PowerSeries.X * f ∧
      f * ((1 + PowerSeries.X + PowerSeries.X^2) - PowerSeries.X^4 * f) = 1 + PowerSeries.X + PowerSeries.X^2 := by
  have c2 := powerSeries_zmod_two_two_eq_zero
  have hk2 : 1 + K*(1-PowerSeries.X^2-PowerSeries.X^4) = PowerSeries.X^3 * PowerSeries.expand 2 two_ne_zero K * (1-PowerSeries.X^2-2*PowerSeries.X^3-PowerSeries.X^4) := by
    have E2 := congrArg (PowerSeries.expand 2 two_ne_zero) hK
    simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.expand_X, map_ofNat] at E2
    have t0 : (2 : PowerSeries ℤ) ≠ 0 := fun h => by
      have := congrArg PowerSeries.constantCoeff h
      rw [map_ofNat, map_zero] at this
      exact absurd this (by norm_num)
    apply mul_left_cancel₀ (mul_ne_zero t0 (pow_ne_zero 3 PowerSeries.X_ne_zero))
    linear_combination (-(1-PowerSeries.X^2-PowerSeries.X^4))*hK + (1-PowerSeries.X^2-2*PowerSeries.X^3-PowerSeries.X^4)*E2 + (1-PowerSeries.X-PowerSeries.X^2)*(1-PowerSeries.X^2-PowerSeries.X^4)*hG
  have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hk2
  simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat, PowerSeries.map_expand, zmod_two_expand_eq_sq] at hm
  generalize PowerSeries.map (Int.castRingHom (ZMod 2)) K = k at *
  obtain ⟨f, hf⟩ : PowerSeries.X ∣ (1+PowerSeries.X+PowerSeries.X^2)*k - 1 := by
    rw [PowerSeries.X_dvd_iff]
    have := congrArg PowerSeries.constantCoeff hm
    simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.constantCoeff_X] at this ⊢
    generalize PowerSeries.constantCoeff k = z at this ⊢
    have h2 : (2:ZMod 2) = 0 := rfl
    linear_combination this - h2
  refine ⟨f, hf, ?_⟩
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ZMod 2))
  linear_combination hm + (k*(PowerSeries.X+2*PowerSeries.X^2+PowerSeries.X^3+PowerSeries.X^4) - (1+PowerSeries.X+PowerSeries.X^2+PowerSeries.X^3) - PowerSeries.X^3*k^2*(PowerSeries.X+2*PowerSeries.X^2+2*PowerSeries.X^3+PowerSeries.X^4) + PowerSeries.X^3*(1+PowerSeries.X+PowerSeries.X^2)*k)*c2 - ((1+PowerSeries.X+PowerSeries.X^2) - PowerSeries.X^3*(PowerSeries.X*f+(1+PowerSeries.X+PowerSeries.X^2)*k-1))*hf

theorem stern_unit_descent (G K : PowerSeries ℤ) (f : PowerSeries (ZMod 2))
    (hK : G * (1 - PowerSeries.X - PowerSeries.X^2) = 1 + 2 * PowerSeries.X^3 * K)
    (hf : (1+PowerSeries.X+PowerSeries.X^2) * PowerSeries.map (Int.castRingHom (ZMod 2)) K - 1 = PowerSeries.X * f)
    (hP : f * ((1 + PowerSeries.X + PowerSeries.X^2) - PowerSeries.X^4 * f) = 1 + PowerSeries.X + PowerSeries.X^2) (j : ℕ) (x : PowerSeries ℤ)
    (xn : ∀ i, 4*j+3 ≤ i → PowerSeries.coeff i x = 0) (xz : ∀ i, 4*j+2 ≤ i → i ≤ 8*j+3 → PowerSeries.coeff i (x*G) = 0) :
    (2:ℤ) ∣ PowerSeries.coeff (8*j+4) (x*G) ∧ ((4:ℤ) ∣ PowerSeries.coeff (8*j+4) (x*G) → ∀ i, (2:ℤ) ∣ PowerSeries.coeff i x) := by
  have E : x*G = PowerSeries.X * (x*G) + PowerSeries.X^2 * (x*G) + x + PowerSeries.C 2 * (PowerSeries.X^3 * (K*x)) := by
    rw [show (PowerSeries.C (2:ℤ)) = 2 from map_ofNat _ 2]; linear_combination x*hK
  have co : ∀ i, PowerSeries.coeff (i+3) (x*G) = PowerSeries.coeff (i+2) (x*G) + PowerSeries.coeff (i+1) (x*G) + PowerSeries.coeff (i+3) x + 2 * PowerSeries.coeff i (K*x) := by
    intro i
    have := congrArg (PowerSeries.coeff (i+3)) E
    rwa [map_add, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, show PowerSeries.coeff (i+3) (PowerSeries.X * (x*G)) = PowerSeries.coeff (i+2) (x*G) from PowerSeries.coeff_succ_X_mul (i+2) _,
      show PowerSeries.coeff (i+3) (PowerSeries.X^2 * (x*G)) = PowerSeries.coeff (i+1) (x*G) from PowerSeries.coeff_X_pow_mul _ 2 (i+1)] at this
  have top := co (8*j+1)
  rw [show 8*j+1+3 = 8*j+4 by ring, xz (8*j+1+2) (by omega) (by omega), xz (8*j+1+1) (by omega) (by omega), xn _ (by omega)] at top
  refine ⟨⟨PowerSeries.coeff (8*j+1) (K*x), by rw [top]; ring⟩, fun h4 => ?_⟩
  have kx : ∀ i, 4*j+1 ≤ i → i ≤ 8*j+1 → (2:ℤ) ∣ PowerSeries.coeff i (K*x) := by
    intro i a b
    rcases Nat.lt_or_ge i (8*j+1) with h | h
    · have := co i
      rw [xz _ (by omega) (by omega), xz _ (by omega) (by omega), xz _ (by omega) (by omega), xn _ (by omega)] at this
      omega
    · obtain rfl : i = 8*j+1 := by omega
      omega
  have ev : ∀ n, (2:ℤ) ∣ PowerSeries.coeff (4*j+1+n) (x*G) ∧ (2:ℤ) ∣ PowerSeries.coeff (4*j+2+n) (x*G) := by
    intro n
    induction n with
    | zero =>
      have z2 := xz (4*j+2) (by omega) (by omega)
      have z3 := xz (4*j+3) (by omega) (by omega)
      have := co (4*j)
      rw [z3, z2, xn _ (by omega)] at this
      rw [add_zero, add_zero, z2]
      exact ⟨by omega, dvd_zero _⟩
    | succ n ih =>
      refine ⟨by rw [show 4*j+1+(n+1) = 4*j+2+n by ring]; exact ih.2, ?_⟩
      have := co (4*j+n)
      rw [xn _ (by omega), show 4*j+n+2 = 4*j+2+n by ring, show 4*j+n+1 = 4*j+1+n by ring] at this
      rw [show 4*j+2+(n+1) = 4*j+n+3 by ring, this]
      obtain ⟨a, b⟩ := ih
      omega
  have c2 := powerSeries_zmod_two_two_eq_zero
  have hb := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hK
  simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat] at hb
  have m0 : ∀ (a : PowerSeries ℤ) i, (2:ℤ) ∣ PowerSeries.coeff i a → PowerSeries.coeff i (PowerSeries.map (Int.castRingHom (ZMod 2)) a) = 0 := by
    intro a i h
    rw [PowerSeries.coeff_map, eq_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
  have vb : ∀ i, 4*j+1 ≤ i → PowerSeries.coeff i (PowerSeries.map (Int.castRingHom (ZMod 2)) (x*G)) = 0 := by
    intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact m0 _ _ (ev n).1
  have kb : ∀ i, 4*j+1 ≤ i → i ≤ 8*j+1 → PowerSeries.coeff i (PowerSeries.map (Int.castRingHom (ZMod 2)) (K*x)) = 0 := fun i a b => m0 _ _ (kx i a b)
  have fin : PowerSeries.map (Int.castRingHom (ZMod 2)) x = 0 := by
    rw [map_mul] at vb kb
    generalize PowerSeries.map (Int.castRingHom (ZMod 2)) x = y at *
    generalize PowerSeries.map (Int.castRingHom (ZMod 2)) K = k at *
    generalize PowerSeries.map (Int.castRingHom (ZMod 2)) G = g at *
    have hy : y = (1+PowerSeries.X+PowerSeries.X^2)*(y*g) := by
      linear_combination (-y)*hb + (-(y*g)*(PowerSeries.X+PowerSeries.X^2) - PowerSeries.X^3*k*y + y - y)*c2 + 2*y*hb - 2*y*hb + (y*g*(PowerSeries.X+PowerSeries.X^2) - y*g*(PowerSeries.X+PowerSeries.X^2))*c2
    have z := stern_hankel_phi_kernel f hP (4*j+1) (by omega) (y*g) vb (fun i a b => by
      have q : PowerSeries.X * (y*g*f) = k*y - y*g := by linear_combination (-(y*g))*hf - k*hy
      rw [← PowerSeries.coeff_succ_X_mul, q, map_sub, kb _ (by omega) (by omega), vb _ (by omega), sub_zero])
    rw [hy, z, mul_zero]
  intro i
  have := congrArg (PowerSeries.coeff i) fin
  rw [PowerSeries.coeff_map, eq_intCast, map_zero] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this

theorem hankel_last_solution (s : ℕ → ℤ) (m : ℕ) (h : Matrix.det (Matrix.of (fun i j : Fin (m+1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0) :
    ∃ (x : PowerSeries ℤ) (D : ℤ), D ≠ 0 ∧ (∀ i, m+1 ≤ i → PowerSeries.coeff i x = 0) ∧
      (∀ i, m ≤ i → i < 2*m → PowerSeries.coeff i (x * PowerSeries.mk fun i => s (i+1)) = 0) ∧ PowerSeries.coeff (2*m) (x * PowerSeries.mk fun i => s (i+1)) = D := by
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin (m+1)) (Fin (m+1)) ℤ, H = Matrix.of (fun i j : Fin (m+1) => s ((i : ℕ) + (j : ℕ) + 1)) := ⟨_, rfl⟩
  rw [← hH] at h
  have key : ∀ r : Fin (m+1), PowerSeries.coeff (m+(r:ℕ)) ((∑ k : Fin (m+1), PowerSeries.C (H.adjugate k (Fin.last m)) * PowerSeries.X^(m-(k:ℕ))) * PowerSeries.mk fun i => s (i+1)) = if r = Fin.last m then H.det else 0 := by
    intro r
    have e := congrFun (congrFun (Matrix.mul_adjugate H) r) (Fin.last m)
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
    rw [Finset.sum_mul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (e.trans (by split_ifs <;> simp))
    have hk := k.2
    rw [mul_assoc, PowerSeries.coeff_C_mul, show m+(r:ℕ) = ((r:ℕ)+(k:ℕ)) + (m-(k:ℕ)) by omega, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, hH, Matrix.of_apply, mul_comm]
  refine ⟨∑ k : Fin (m+1), PowerSeries.C (H.adjugate k (Fin.last m)) * PowerSeries.X^(m-(k:ℕ)), H.det, h, ?_, ?_, ?_⟩
  · intro i hi
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro i a b
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le a
    have := key ⟨r, by omega⟩
    rwa [if_neg (by intro hh; have := congrArg Fin.val hh; rw [Fin.val_last] at this; dsimp only at this; omega)] at this
  · have := key (Fin.last m)
    rwa [if_pos rfl, Fin.val_last, ← two_mul] at this

theorem stern_unit_solution_of_int (G K : PowerSeries ℤ) (hG : G = (1 + PowerSeries.X + PowerSeries.X^2) * PowerSeries.expand 2 two_ne_zero G)
    (hK : G * (1 - PowerSeries.X - PowerSeries.X^2) = 1 + 2 * PowerSeries.X^3 * K) (j N : ℕ) : ∀ (x : PowerSeries ℤ), PowerSeries.coeff (8*j+4) (x*G) ≠ 0 → (PowerSeries.coeff (8*j+4) (x*G)).natAbs ≤ N →
    (∀ i, 4*j+3 ≤ i → PowerSeries.coeff i x = 0) → (∀ i, 4*j+2 ≤ i → i ≤ 8*j+3 → PowerSeries.coeff i (x*G) = 0) →
    ∃ y : PowerSeries ℤ_[2], (∀ i, 4*j+3 ≤ i → PowerSeries.coeff i y = 0) ∧ (∀ i, 4*j+2 ≤ i → i ≤ 8*j+3 → PowerSeries.coeff i (y * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 0) ∧
      PowerSeries.coeff (8*j+4) (y * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = 2 := by
  obtain ⟨f, hf, hP⟩ := stern_graft_residue G K hG hK
  induction N with
  | zero => intro x a b; omega
  | succ N ih =>
    intro x a b xn xz
    obtain ⟨⟨o, ho⟩, d4⟩ := stern_unit_descent G K f hK hf hP j x xn xz
    by_cases h : (4:ℤ) ∣ PowerSeries.coeff (8*j+4) (x*G)
    · obtain ⟨x', hx⟩ : ∃ x', x = PowerSeries.C 2 * x' := ⟨PowerSeries.mk fun i => PowerSeries.coeff i x / 2, by
        ext i; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]; have := d4 h i; omega⟩
      have e : ∀ i, PowerSeries.coeff i (x*G) = 2 * PowerSeries.coeff i (x'*G) := fun i => by rw [hx, mul_assoc, PowerSeries.coeff_C_mul]
      rw [e] at a b
      refine ih x' (by omega) (by omega) (fun i hi => ?_) (fun i p q => ?_)
      · have := xn i hi
        rw [hx, PowerSeries.coeff_C_mul] at this; omega
      · have := xz i p q
        rw [e] at this; omega
    · have uo : IsUnit (o : ℤ_[2]) := by
        rw [PadicInt.isUnit_iff]
        by_contra hne
        have := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
        rw [PadicInt.norm_int_lt_one_iff_dvd] at this
        push_cast at this
        omega
      obtain ⟨u, hu⟩ := uo.exists_left_inv
      have e : ∀ i, PowerSeries.coeff i (PowerSeries.C u * PowerSeries.map (Int.castRingHom ℤ_[2]) x * PowerSeries.map (Int.castRingHom ℤ_[2]) G) = u * ((PowerSeries.coeff i (x*G) : ℤ) : ℤ_[2]) := fun i => by
        rw [mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, eq_intCast]
      refine ⟨PowerSeries.C u * PowerSeries.map (Int.castRingHom ℤ_[2]) x, fun i hi => ?_, fun i p q => ?_, ?_⟩
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, xn i hi, map_zero, mul_zero]
      · rw [e, xz i p q, Int.cast_zero, mul_zero]
      · rw [e, ho]; push_cast; linear_combination 2*hu

theorem stern_level_base_zero (s : ℕ → ℤ) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) :
    ∃ (V : PowerSeries ℤ_[2]) (d : ℤ_[2]), PowerSeries.coeff 0 V = 1 ∧ (∀ i, 4*0+4 ≤ i → PowerSeries.coeff i V = 0) ∧
      (∀ i, 4*0+3 ≤ i → i ≤ 2*(4*0)+5 → PowerSeries.coeff i (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 0) ∧
      PowerSeries.coeff (2*(4*0)+6) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2*0 ∧ PowerSeries.coeff (2*(4*0)+7) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2*d ∧ ∃ t, d = 2+4*t := by
  have h2 : s 2 = 1 := (heven 1).trans h1
  have h3 : s 3 = 2 := by have := hodd 1; norm_num [h1, h2] at this; exact this
  have h4 : s 4 = 1 := (heven 2).trans h2
  have h5 : s 5 = 3 := by have := hodd 2; norm_num [h2, h3] at this; exact this
  have h6 : s 6 = 2 := (heven 3).trans h3
  have h7 : s 7 = 3 := by have := hodd 3; norm_num [h3, h4] at this; exact this
  have h8 : s 8 = 1 := (heven 4).trans h4
  clear heven hodd
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℤ, w = fun i => ([1,1,-1,-2] : List ℤ).getD i 0 := ⟨_, rfl⟩
  have key : ∀ i, PowerSeries.coeff i (PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk w) * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = ((∑ k ∈ Finset.range (i+1), w k * s (i-k+1) : ℤ) : ℤ_[2]) := by
    intro i
    rw [← map_mul, PowerSeries.coeff_map, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk, eq_intCast]
  refine ⟨PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk w), -2, ?_, ?_, ?_, ?_, ?_, -1, by ring⟩
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hw]; simp
  · intro i hi
    have : w i = 0 := by rw [hw]; exact List.getD_eq_default _ _ (by simpa using hi)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, this, map_zero]
  · intro i a b
    rw [key]
    have : ∑ k ∈ Finset.range (i+1), w k * s (i-k+1) = 0 := by
      rw [hw]
      interval_cases i <;> simp [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6, h7, h8]
    rw [this, Int.cast_zero]
  · rw [key, show ∑ k ∈ Finset.range (2*(4*0)+6+1), w k * s (2*(4*0)+6-k+1) = 0 by rw [hw]; simp [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6, h7, h8], Int.cast_zero, mul_zero]
  · rw [key, show ∑ k ∈ Finset.range (2*(4*0)+7+1), w k * s (2*(4*0)+7-k+1) = -4 by rw [hw]; simp [Finset.sum_range_succ, h1, h2, h3, h4, h5, h6, h7, h8]]
    push_cast; ring

theorem stern_det_ne_zero_of_level_eight (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) (j : ℕ) (V : PowerSeries ℤ_[2]) (c d : ℤ_[2])
    (hc : ∃ t, c = 8*t) (hd : ∃ t, d = 2+4*t)
    (Vn : ∀ i, 4*j+4 ≤ i → PowerSeries.coeff i V = 0)
    (Vz : ∀ i, 4*j+3 ≤ i → i ≤ 2*(4*j)+5 → PowerSeries.coeff i (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 0)
    (Vh : PowerSeries.coeff (2*(4*j)+6) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2*c)
    (Ve : PowerSeries.coeff (2*(4*j)+7) (V * PowerSeries.map (Int.castRingHom ℤ_[2]) (PowerSeries.mk fun i => s (i+1))) = 2*d) :
    Matrix.det (Matrix.of (fun i j : Fin (4*(j+1)+1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
  obtain ⟨hG, K, hK⟩ := stern_gf_identities s h0 h1 heven hodd (PowerSeries.mk fun i => s (i+1)) (fun i => PowerSeries.coeff_mk _ _)
  obtain ⟨x, D, hD, xn, xz, xh⟩ := hankel_last_solution s (4*j+2) (stern_hankel_ne_zero_two_three_mod_four s h0 h1 heven hodd (4*j+2+1) (by omega))
  rw [show 2*(4*j+2) = 8*j+4 by ring] at xh
  obtain ⟨y, yn, yz, yh⟩ := stern_unit_solution_of_int _ K hG hK j D.natAbs x (by rw [xh]; exact hD) (by rw [xh]) xn (fun i p q => xz i p (by omega))
  exact stern_level_odd_ne_zero_of_unit s h0 h1 heven hodd j V y c d hc hd Vn Vz Vh Ve yn yz yh

theorem stern_det_ne_zero_four_pow_add_one (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) (i m : ℕ) (hm : m = 4*4^i+1) :
    Matrix.det (Matrix.of (fun i j : Fin m => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
  obtain ⟨V, d, V0, Vn, Vz, Vh, Ve, ht⟩ := stern_level_base_zero s h1 heven hodd
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[2], c = 0 := ⟨0, rfl⟩
  rw [← hc] at Vh
  obtain ⟨j, t, t', e, l, -⟩ := stern_level_chain s h0 h1 heven hodd _ (fun _ _ => Iff.rfl) 0 c ⟨0, by rw [hc, mul_zero]⟩ ⟨V, d, V0, Vn, Vz, Vh, Ve, ht⟩ i
  obtain ⟨V1, d1, -, n1, z1, k1, k2, hd⟩ := l
  have q : m = 4*(j+1)+1 := by rw [hm, e]; ring
  clear e hm
  subst q
  exact stern_det_ne_zero_of_level_eight s h0 h1 heven hodd j V1 _ d1 ⟨t, by rw [hc, zero_add]⟩ hd n1 z1 k1 k2

theorem pow_two_add_one_join (P : ℕ → Prop) (h23 : ∀ n, n % 4 = 2 ∨ n % 4 = 3 → P n) (h4 : ∀ i, P (4*4^i+1)) (h8 : ∀ i, P (4*(2*4^i)+1)) (a : ℕ) : P (2^a+1) := by
  rcases a with _ | _ | b
  · exact h23 _ (by norm_num)
  · exact h23 _ (by norm_num)
  · rcases Nat.even_or_odd' b with ⟨i, rfl | rfl⟩
    · have e : 2^(2*i+1+1)+1 = 4*4^i+1 := by rw [pow_succ, pow_succ, pow_mul]; ring
      rw [e]; exact h4 i
    · have e : 2^(2*i+1+1+1)+1 = 4*(2*4^i)+1 := by rw [pow_succ, pow_succ, pow_succ, pow_mul]; ring
      rw [e]; exact h8 i
set_option autoImplicit false

theorem finding (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1)) (a : ℕ) : Matrix.det (Matrix.of (fun i j : Fin (2 ^ a + 1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 :=
  pow_two_add_one_join (fun n => Matrix.det (Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0)
    (fun n hn => stern_hankel_ne_zero_two_three_mod_four s h0 h1 heven hodd n hn)
    (fun i => stern_det_ne_zero_four_pow_add_one s h0 h1 heven hodd i _ rfl)
    (fun i => (stern_det_ne_zero_pow_family s h0 h1 heven hodd i).2) a
