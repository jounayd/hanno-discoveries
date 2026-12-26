import Mathlib
theorem powerSeries_zmod_two_two_eq_zero : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have : PowerSeries.C (2:ZMod 2) = PowerSeries.C 0 := by rw [h]
  rwa [map_ofNat, map_zero] at this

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

theorem zmod_two_expand_eq_sq (f : PowerSeries (ZMod 2)) : PowerSeries.expand 2 two_ne_zero f = f^2 := by
  have := MvPowerSeries.map_frobenius_expand (σ := Unit) (p := 2) (hp := two_ne_zero) (f := f)
  rw [ZMod.frobenius_zmod] at this
  simp at this
  exact this

theorem powerSeries_int_two_dvd_of_map_zero (w : PowerSeries ℤ) (h0 : PowerSeries.map (Int.castRingHom (ZMod 2)) w = 0) : ∃ c : PowerSeries ℤ, w = 2 * c := by
  have hd : ∀ i, (2:ℤ) ∣ PowerSeries.coeff i w := by
    intro i
    have := congrArg (PowerSeries.coeff i) h0
    rw [PowerSeries.coeff_map, map_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  choose c hc using hd
  exact ⟨PowerSeries.mk c, by ext i; rw [two_mul, map_add, PowerSeries.coeff_mk, hc i]; ring⟩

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

theorem stern_conv_lift_exists : ∃ Fh : ℕ → PowerSeries ℤ, Fh 0 = 0 ∧ Fh 1 = 1 ∧ ∀ k, Fh (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * Fh (k+1) - PowerSeries.X^8 * Fh k := by
  let g : ℕ → PowerSeries ℤ × PowerSeries ℤ := fun n => Nat.rec (0, 1) (fun _ p => (p.2, (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * p.2 - PowerSeries.X^8 * p.1)) n
  exact ⟨fun n => (g n).1, rfl, rfl, fun k => rfl⟩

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

theorem stern_conv_const {R : Type*} [CommRing R] (F : ℕ → PowerSeries R)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = (1 + PowerSeries.X + PowerSeries.X^2 - 2*PowerSeries.X^4) * F (k+1) - PowerSeries.X^8 * F k) (k : ℕ) :
    PowerSeries.coeff 0 (F (k+1)) = 1 := by
  induction k with
  | zero => rw [F1]; simp
  | succ k ih =>
    rw [hF k]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at ih ⊢
    simp [ih]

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

theorem stern_fib_root_gap (T θ : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k)
    (hθ : θ^2 + T*θ + PowerSeries.X^8 = 0) (k : ℕ) :
    F (k+1) + (T+θ)*F k = θ^k := by
  have two : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [show (2:PowerSeries (ZMod 2)) = PowerSeries.C (2 : ZMod 2) from (map_ofNat _ 2).symm]
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [F0, F1]
    | 1 =>
      rw [hF 0, F0, F1]; linear_combination T * two
    | k+2 =>
      have h1 : F (k+2) + (T+θ)*F (k+1) = θ^(k+1) := ih (k+1) (by omega)
      have h3 : F (k+3) = T*F (k+2) + PowerSeries.X^8*F (k+1) := hF (k+1)
      rw [h3]
      linear_combination θ * h1 - F (k+1) * hθ + (T*F (k+2) + PowerSeries.X^8*F (k+1)) * two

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

theorem zps_sq_coeff (g : PowerSeries (ZMod 2)) (n : ℕ) : PowerSeries.coeff (2*n) (g^2) = PowerSeries.coeff n g ∧ PowerSeries.coeff (2*n+1) (g^2) = 0 := by
  rw [← zmod_two_expand_eq_sq]
  constructor
  · rw [PowerSeries.coeff_expand]; simp
  · rw [PowerSeries.coeff_expand, if_neg (by omega)]

theorem zps_shift (g : PowerSeries (ZMod 2)) (a n m : ℕ) (h : n = m + a) : PowerSeries.coeff n (PowerSeries.X^a*g) = PowerSeries.coeff m g := by
  subst h; exact PowerSeries.coeff_X_pow_mul g a m

theorem stern_L_step (al v P Q : PowerSeries (ZMod 2)) (m : ℕ) :
    (v = P^2 + PowerSeries.X*Q^2 → PowerSeries.coeff (4*(2*m)+3) (al^(2*m)*v) = PowerSeries.coeff (4*m+3) (al^m*(PowerSeries.X^2*Q))) ∧
    (al*v = P^2 + PowerSeries.X*Q^2 → PowerSeries.coeff (4*(2*m+1)+3) (al^(2*m+1)*v) = PowerSeries.coeff (4*m+3) (al^m*Q)) := by
  constructor
  · intro h
    have e : al^(2*m)*v = (al^m*P)^2 + PowerSeries.X*(al^m*Q)^2 := by rw [h]; ring
    rw [e, map_add, show 4*(2*m)+3 = 2*(4*m+1)+1 by ring, (zps_sq_coeff _ _).2,
      PowerSeries.coeff_succ_X_mul, (zps_sq_coeff _ _).1,
      show al^m*(PowerSeries.X^2*Q) = PowerSeries.X^2*(al^m*Q) by ring, zps_shift _ 2 _ (4*m+1) (by ring)]
    simp
  · intro h
    have e : al^(2*m+1)*v = (al^m*P)^2 + PowerSeries.X*(al^m*Q)^2 := by
      rw [show al^(2*m+1)*v = al^(2*m)*(al*v) by ring, h]; ring
    rw [e, map_add, show 4*(2*m+1)+3 = 2*(4*m+3)+1 by ring, (zps_sq_coeff _ _).2,
      PowerSeries.coeff_succ_X_mul, (zps_sq_coeff _ _).1]
    simp

theorem zps_two_eq_zero : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : PowerSeries (ZMod 2)) = PowerSeries.C (2 : ZMod 2) := (map_ofNat _ 2).symm
  rw [h, show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem stern_route_relations (T f M d U : PowerSeries (ZMod 2)) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2) (hf : f*T = T + PowerSeries.X^4*f^2)
    (hM : T*M = PowerSeries.X + (PowerSeries.X + PowerSeries.X^4)*f^2) (hd : T*d = 1 + PowerSeries.X + PowerSeries.X^4*M + PowerSeries.X^4*d^2) (hU : U*T = 1) :
    PowerSeries.X^4*f^2 = T*(f+1) ∧ PowerSeries.X^4*d^2 = T*d+1+PowerSeries.X+PowerSeries.X*(1+PowerSeries.X)*T*(f+1)+PowerSeries.X^5*U := by
  have two : (2 : PowerSeries (ZMod 2)) = 0 := zps_two_eq_zero
  have r1 : PowerSeries.X^4*f^2 = T*(f+1) := by linear_combination (-1)*hf + (-T)*two
  refine ⟨r1, ?_⟩
  linear_combination (-1)*hd + (-PowerSeries.X^4*M)*hU + (PowerSeries.X^4*U)*hM + (U*(PowerSeries.X+PowerSeries.X^4))*r1 + ((PowerSeries.X+PowerSeries.X^4)*(f+1))*hU - ((PowerSeries.X+PowerSeries.X^2)*(f+1))*hT + (-1 - PowerSeries.X - PowerSeries.X^4*M - (PowerSeries.X^2+PowerSeries.X^3)*(f+1))*two

theorem stern_ps_zmod2_charP : CharP (PowerSeries (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (R := ZMod 2) (A := PowerSeries (ZMod 2)) (by
    intro a b h
    have := congrArg (PowerSeries.constantCoeff) h
    simpa using this) 2
theorem row_e {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^2*(X^9*f+X^8*d+X^6) = P^2 + X*Q^2 ∧ X^2*Q = (U^2*(X^9*f+X^8*d+X^6)) ∧
    (1+X+X^2+X^4+X^4*f)*(U^2*(X^9*f+X^8*d+X^6)) = P'^2 + X*((U^2*(X^9*f+X^8*d+X^6)) + (U*X^4) + (U^2*X^5) + (U^3*X^9*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))))^2 := by
  have o : U^3*(X^6+X^3+f*(X^8+X^7)) = (U^2*(X^9*f+X^8*d+X^6)) + (U*X^4) + (U^2*X^5) + (U^3*X^9*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))) := by
    linear_combination (0)*r1 + (0)*r2 + (-U^2*X^7*f+U^2*X^4-U^2*X^3-U*X^4)*hU + (U^3*X^8*f+U^3*X^7*f+U^3*X^3-U^2*X^9*f-U^2*X^8*d-U^2*X^7*f+U^2*X^4-U^2*X^3-U*X^4)*two
  refine ⟨U^2*(X^5+X^3+d*(X^7+X^6)+f*(X^8+X^7)), U^2*(X^7*f+X^6*d+X^4), U^3*(X^11+X^9+X^8+X^3+d*f*(X^12+X^11+X^10)+d*(X^10+X^8+X^6)+f*(X^10+X^8+X^7)), ?_, ?_, ?_⟩
  · linear_combination (-U^4*X^12-3*U^4*X^11-U^4*X^10)*r1 + (-U^4*X^10-3*U^4*X^9-U^4*X^8)*r2 + (-U^4*X^13-2*U^4*X^12+2*U^4*X^11-2*U^3*X^12*f-9*U^3*X^11*f-3*U^3*X^10*d-7*U^3*X^10*f-5*U^3*X^9*d+U^3*X^9*f+U^3*X^8*d-11*U^3*X^8+5*U^3*X^7+3*U^3*X^6-9*U^2*X^9*f-3*U^2*X^8*d-11*U^2*X^6)*hU + (-U^5*X^11-U^4*X^15*d*f-3*U^4*X^14*d*f-U^4*X^14-U^4*X^13*d*f-5*U^4*X^13-8*U^4*X^12-6*U^4*X^11-U^4*X^10*f-U^4*X^9*d-U^4*X^9*f-U^4*X^8*d-4*U^4*X^7-2*U^4*X^6-U^3*X^12*f+U^3*X^10*f-U^3*X^9*d+5*U^3*X^9*f+2*U^3*X^8*d+8*U^3*X^7+7*U^3*X^6-4*U^2*X^9*f-U^2*X^8*d-5*U^2*X^6)*two
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · rw [← o]
    linear_combination (-U^6*X^20*d^2-3*U^6*X^18*d^2-3*U^6*X^18-9*U^6*X^17-U^6*X^16*d^2-13*U^6*X^16-14*U^6*X^15-15*U^6*X^14-16*U^6*X^13-17*U^6*X^12-15*U^6*X^11-3*U^6*X^9+U^2*X^9)*r1 + (-3*U^6*X^18*f-U^6*X^18-3*U^6*X^17*f-U^6*X^17-5*U^6*X^16-5*U^6*X^15*f-3*U^6*X^15-3*U^6*X^13*f-U^6*X^13-3*U^6*X^12*f-U^6*X^8)*r2 + (-3*U^6*X^21*f-U^6*X^21+3*U^6*X^19*f-4*U^6*X^19-8*U^6*X^18*f+U^6*X^18+5*U^6*X^17*f+3*U^6*X^17-5*U^6*X^16-8*U^6*X^15*f+2*U^6*X^15+8*U^6*X^14*f+3*U^6*X^14-5*U^6*X^13+4*U^6*X^11-4*U^6*X^10-4*U^5*X^20*f-13*U^5*X^19*f-9*U^5*X^18*d*f-U^5*X^18*d-7*U^5*X^18*f-U^5*X^17*d*f-5*U^5*X^17*d-26*U^5*X^17*f-35*U^5*X^17-3*U^5*X^16*d-9*U^5*X^16-9*U^5*X^15*d*f-5*U^5*X^15*d-35*U^5*X^15*f-9*U^5*X^15-35*U^5*X^14*f-43*U^5*X^14-3*U^5*X^13*d*f-U^5*X^13*d-7*U^5*X^12*d*f-59*U^5*X^11*f-55*U^5*X^11+21*U^5*X^10*f+37*U^5*X^9-U^5*X^8*d-U^5*X^6-13*U^4*X^17*f-9*U^4*X^16*d*f-U^4*X^16*d-13*U^4*X^15*f-35*U^4*X^15+9*U^4*X^14*d*f+13*U^4*X^14*f-5*U^4*X^13*d-35*U^4*X^13*f-9*U^4*X^12*d*f+5*U^4*X^12*d-13*U^4*X^12*f-43*U^4*X^12-U^4*X^11*d+43*U^4*X^11+13*U^4*X^10*f+U^4*X^9*d-U^4*X^8*d+37*U^4*X^7-37*U^4*X^6-13*U^3*X^15*f-9*U^3*X^14*d*f-U^3*X^14*d+13*U^3*X^14*f+9*U^3*X^13*d*f+U^3*X^13*d-13*U^3*X^13*f-35*U^3*X^13+9*U^3*X^12*d*f+13*U^3*X^12*f+35*U^3*X^12-35*U^3*X^11*f+5*U^3*X^10*d+9*U^3*X^10*f+43*U^3*X^9-5*U^3*X^8*d-43*U^3*X^8+43*U^3*X^6-13*U^2*X^13*f-9*U^2*X^12*d*f-U^2*X^12*d-35*U^2*X^11+U^2*X^10*d+13*U^2*X^10*f-U^2*X^9*d+35*U^2*X^9+5*U^2*X^8*d-35*U^2*X^8+43*U^2*X^7-51*U^2*X^6)*hU + (-4*U^7*X^14*f+U^7*X^14+2*U^7*X^10-U^6*X^23*d^2*f^2-U^6*X^23*d*f-U^6*X^22*d*f^2-U^6*X^22*d*f-U^6*X^22-U^6*X^21*d^2*f^2-U^6*X^21*d*f^2-2*U^6*X^21*d*f-U^6*X^21*d-2*U^6*X^21-4*U^6*X^20*d^2*f-2*U^6*X^20*d*f^2-7*U^6*X^20-2*U^6*X^19*d*f^2-4*U^6*X^18*d^2*f-3*U^6*X^18*d^2-2*U^6*X^18*d*f^2-U^6*X^18*d*f-20*U^6*X^18*f-U^6*X^17*d*f^2-2*U^6*X^16*d^2-U^6*X^16*d-3*U^6*X^15*f+2*U^6*X^15-U^6*X^14*d^2-U^6*X^14*d-5*U^6*X^14*f^2-10*U^6*X^14*f-3*U^6*X^14-U^6*X^13*d+2*U^6*X^12*d*f+10*U^6*X^12-U^6*X^11*d+7*U^6*X^11*f-14*U^6*X^10*f-24*U^6*X^10-U^6*X^9*d-2*U^6*X^9*f-21*U^6*X^9-2*U^5*X^20*f+3*U^5*X^18*f+4*U^5*X^17*d*f-2*U^5*X^17*d-U^5*X^16*d+13*U^5*X^16-9*U^5*X^15*d*f+13*U^5*X^15+3*U^5*X^13*d*f+24*U^5*X^13*f+U^5*X^12*d*f-2*U^5*X^12*d-36*U^5*X^11*f-49*U^5*X^11+4*U^5*X^10*f+18*U^5*X^6-9*U^4*X^13*d*f-3*U^4*X^13*d-9*U^4*X^12*d*f-39*U^4*X^12-3*U^4*X^11*d+13*U^4*X^11*f+2*U^4*X^10*f+3*U^4*X^9*d+2*U^4*X^8*d-3*U^4*X^7-40*U^4*X^6+13*U^3*X^14*f+9*U^3*X^13*d*f+U^3*X^13*d+9*U^3*X^12*d*f+35*U^3*X^12-24*U^3*X^11*f-2*U^3*X^10*f-2*U^3*X^9*d-5*U^3*X^8*d+4*U^3*X^7+47*U^3*X^6-6*U^2*X^13*f-4*U^2*X^12*d*f+U^2*X^11*f-17*U^2*X^11+U^2*X^10*d+8*U^2*X^10*f+U^2*X^10+U^2*X^9*f+18*U^2*X^9+3*U^2*X^8*d-17*U^2*X^8+22*U^2*X^7-25*U^2*X^6)*two
theorem row_n1 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, X^4 = P^2 + X*Q^2 ∧ X^2*Q = 0 ∧
    (1+X+X^2+X^4+X^4*f)*(X^4) = P'^2 + X*((U*X^4) + (U*(X^6*f+X^3+X^2)))^2 := by
  have o : U*(X^6*f+X^4+X^3+X^2) = (U*X^4) + (U*(X^6*f+X^3+X^2)) := by
    linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  refine ⟨X^2, 0, U*(X^5+X^2+f*(X^7+X^6)), ?_, ?_, ?_⟩
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · rw [← o]
    linear_combination (-U^2*X^10-3*U^2*X^9-U^2*X^8)*r1 + (0)*r2 + (-3*U*X^10*f-U*X^10-5*U*X^9*f-3*U*X^9+U*X^8*f-3*U*X^6+U*X^4-3*X^8*f-X^8+X^6-X^5-3*X^4)*hU + (-U^2*X^10-2*U^2*X^9*f-U^2*X^9-2*U^2*X^8*f-U^2*X^7-U^2*X^5-U^2*X^4-U*X^9*f-U*X^9+2*U*X^8*f+2*U*X^5+2*U*X^4-X^8*f+X^6-X^4)*two
theorem row_n7 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U*(X+f*(X^6+X^5)) = P^2 + X*Q^2 ∧ X^2*Q = (U*X^4) + (U*(X^6*f+X^3+X^2)) ∧
    (1+X+X^2+X^4+X^4*f)*(U*(X+f*(X^6+X^5))) = P'^2 + X*((U*X^4) + (X^4*f+X^2+X+1) + (U*(X^6*f+X^3+X^2)) + (U*(X+f*(X^6+X^5))))^2 := by
  have o : U*(X^3+X+f*(X^6+X^4)+1) = (U*X^4) + (X^4*f+X^2+X+1) + (U*(X^6*f+X^3+X^2)) + (U*(X+f*(X^6+X^5))) := by
    linear_combination (0)*r1 + (0)*r2 + (-X^4*f-X^2+X-1)*hU + (U*X^4*f+U-X^4*f-X^2-1)*two
  refine ⟨U*(X^5*f+X^4+X), U*(X^4*f+X^2+X+1), U*(X^7*f+X^6+X^5+X^4+X^3), ?_, ?_, ?_⟩
  · linear_combination (-U^2*X^6-U^2*X^5)*r1 + (0)*r2 + (-U*X^6*f-3*U*X^5*f-3*U*X)*hU + (-U^2*X^9*f-U^2*X^8-U^2*X^7-U^2*X^6*f-U^2*X^6-2*U^2*X^5-U^2*X^4+U^2*X-U*X^5*f-U*X)*two
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · rw [← o]
    linear_combination (-U^2*X^10-U^2*X^9-U^2*X^5+U*X^6+U*X^5)*r1 + (0)*r2 + (-3*U*X^10*f-U*X^9*f-5*U*X^8-3*U*X^5*f-3*U*X^3+U*X^2+U*X)*hU + (-U^2*X^13*f-U^2*X^12-U^2*X^11*f^2-2*U^2*X^11-U^2*X^10*f-2*U^2*X^8*f+U^2*X^8-2*U^2*X^7-U^2*X^6-2*U^2*X^2-U^2*X-U*X^10*f+U*X^8*f-2*U*X^8+2*U*X^7*f+U*X^7+2*U*X^6*f+U*X^6+U*X^5-U*X^3+U*X^2+U*X)*two
theorem row_bridge {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ Q : R, X^12*U^2*d = (U^2*(X^10*f+X^6+d*(X^9+X^8)))^2 + X*Q^2 := by
  refine ⟨U^2*(X^8*d+X^8*f+X^8+X^7), ?_⟩
  linear_combination (-U^4*X^16-U^4*X^13)*r1 + (-U^4*X^14-3*U^4*X^13-U^4*X^12)*r2 + (-U^4*X^17-2*U^4*X^16+2*U^4*X^15-2*U^3*X^16*f-6*U^3*X^15*f-3*U^3*X^14*d-6*U^3*X^14*f-3*U^3*X^13*d-U^3*X^12*d-3*U^2*X^12*d)*hU + (-U^5*X^15-U^4*X^19*d*f-U^4*X^18*d*f-U^4*X^18-U^4*X^17*d*f-U^4*X^17*d-4*U^4*X^17-7*U^4*X^16+U^4*X^15*f-5*U^4*X^15-5*U^4*X^14-U^4*X^13*f-3*U^4*X^13-U^4*X^12-U^3*X^16*f-3*U^3*X^15*f-3*U^3*X^14*f+U^3*X^12*d-U^2*X^12*d)*two
theorem row_h {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^2*(X^10*f+X^6+d*(X^9+X^8)) = P^2 + X*Q^2 ∧ X^2*Q = (U^2*(X^9*f+X^8*d+X^6)) + (U^2*(X^10*f+X^6+d*(X^9+X^8))) + (U*X^6) + (U^2*X^8*f) ∧
    (1+X+X^2+X^4+X^4*f)*(U^2*(X^10*f+X^6+d*(X^9+X^8))) = P'^2 + X*((U^3*(X^11+X^10*f+X^5+d*f*(X^12+X^11+X^10)+d*(X^9+X^6))) + (U*X^4) + (U*X^6) + (U^2*(X^8*d+X^3+f*(X^9+X^7))))^2 := by
  have o : U^3*(X^11+X^10+X^3+d*f*(X^12+X^11+X^10)+d*(X^10+X^8+X^6)+f*(X^11+X^8+X^7)) = (U^3*(X^11+X^10*f+X^5+d*f*(X^12+X^11+X^10)+d*(X^9+X^6))) + (U*X^4) + (U*X^6) + (U^2*(X^8*d+X^3+f*(X^9+X^7))) := by
    linear_combination (0)*r1 + (0)*r2 + (U^2*X^9*f+U^2*X^8*d+U^2*X^8-U^2*X^7*f-U^2*X^7+U^2*X^5-U^2*X^4-U^2*X^3+U*X^6-U*X^4)*hU + (-U^3*X^10*f-U^3*X^9*d+U^3*X^8*f+U^3*X^7*f+U^3*X^4+U^3*X^3-U^2*X^7*f-U^2*X^7+U^2*X^5-U^2*X^3-U*X^4)*two
  refine ⟨U^2*(X^6*d+X^3), U^2*(X^7*d+X^6+X^5+X^4+f*(X^8+X^7+X^6)), U^3*(X^11+X^6+X^5+X^3+d*f*(X^12+X^11+X^10)+d*(X^10+X^8+X^6)+f*(X^11+X^10+X^9+X^8+X^7)), ?_, ?_, ?_⟩
  · linear_combination (-U^4*X^13-3*U^4*X^11-U^4*X^9)*r1 + (-U^4*X^11-U^4*X^8)*r2 + (-U^4*X^14+U^4*X^13-2*U^4*X^11+2*U^4*X^10-4*U^3*X^13*f-3*U^3*X^12*f-3*U^3*X^11*d-5*U^3*X^11*f-U^3*X^10*f-U^3*X^8*d-3*U^3*X^8-U^3*X^7+3*U^3*X^6-3*U^2*X^10*f-3*U^2*X^9*d+3*U^2*X^8*d-3*U^2*X^6)*hU + (-U^5*X^10-U^4*X^16*d*f-U^4*X^16*f^2-U^4*X^15*d*f-U^4*X^15-U^4*X^14*d*f-U^4*X^14*d-U^4*X^14*f^2-2*U^4*X^14-3*U^4*X^13-4*U^4*X^12+U^4*X^11*d-U^4*X^11*f-6*U^4*X^11-U^4*X^10*f-U^4*X^9*d-U^4*X^9*f-U^4*X^7-2*U^4*X^6-2*U^3*X^13*f-U^3*X^11*f+U^3*X^10*f-2*U^3*X^8*d+U^3*X^7+3*U^3*X^6-U^2*X^10*f-U^2*X^9*d+2*U^2*X^8*d-U^2*X^6)*two
  · linear_combination (0)*r1 + (0)*r2 + (U*X^6)*hU + (-U^2*X^8*d-U^2*X^6)*two
  · rw [← o]
    linear_combination (-U^6*X^21*d^2-3*U^6*X^20*d^2-5*U^6*X^19*d^2-4*U^6*X^19-5*U^6*X^18*d^2-7*U^6*X^18-3*U^6*X^17*d^2-23*U^6*X^17-U^6*X^16*d^2-57*U^6*X^16-93*U^6*X^15-111*U^6*X^14-57*U^6*X^12-7*U^6*X^10-3*U^6*X^9+U^2*X^10)*r1 + (-3*U^6*X^19*f-U^6*X^19-15*U^6*X^17*f-19*U^6*X^16*f-19*U^6*X^15*f-15*U^6*X^15-15*U^6*X^14*f-11*U^6*X^14-7*U^6*X^13-3*U^6*X^12*f-U^6*X^9-U^6*X^8)*r2 + (-3*U^6*X^22*f-U^6*X^22+3*U^6*X^21*f+U^6*X^21-15*U^6*X^20*f-7*U^6*X^19*f-U^6*X^19+3*U^6*X^18*f-14*U^6*X^18-11*U^6*X^17*f+4*U^6*X^17+8*U^6*X^16*f+3*U^6*X^16-7*U^6*X^15-8*U^6*X^14*f+7*U^6*X^13-8*U^6*X^12+8*U^6*X^10-6*U^5*X^21*f-9*U^5*X^20*f-9*U^5*X^19*d*f-5*U^5*X^19*d-11*U^5*X^19*f-13*U^5*X^18-15*U^5*X^17*d*f-141*U^5*X^17*f-29*U^5*X^16*d*f-109*U^5*X^16*f-129*U^5*X^16-21*U^5*X^15*d*f-19*U^5*X^15*d-116*U^5*X^15*f-101*U^5*X^15-15*U^5*X^14*d*f-9*U^5*X^14*d-173*U^5*X^14*f-7*U^5*X^13*d-U^5*X^13*f-163*U^5*X^13-11*U^5*X^12*d*f-69*U^5*X^11*f+105*U^5*X^11-7*U^5*X^10*f-181*U^5*X^10-5*U^5*X^9*d+U^5*X^8*d-3*U^5*X^6-9*U^4*X^18*f-9*U^4*X^17*d*f-5*U^4*X^17*d+9*U^4*X^16*d*f+5*U^4*X^16*d+9*U^4*X^16*f-13*U^4*X^16-15*U^4*X^15*d*f+13*U^4*X^15-23*U^4*X^14*d*f-5*U^4*X^14*d-129*U^4*X^14+17*U^4*X^13*d*f+15*U^4*X^13-9*U^4*X^12*d*f-173*U^4*X^12*f-7*U^4*X^11*d+7*U^4*X^10*d+173*U^4*X^10*f+105*U^4*X^9-7*U^4*X^8*d-105*U^4*X^7+105*U^4*X^6-9*U^3*X^16*f-9*U^3*X^15*d*f-5*U^3*X^15*d+9*U^3*X^15*f+9*U^3*X^14*f-13*U^3*X^14+5*U^3*X^13*d-23*U^3*X^12*d*f-9*U^3*X^12*f-5*U^3*X^11*d+9*U^3*X^11*f+15*U^3*X^11+5*U^3*X^10*d-173*U^3*X^10*f-15*U^3*X^10-7*U^3*X^9*d+9*U^3*X^8*d+15*U^3*X^8-15*U^3*X^6-9*U^2*X^14*f-9*U^2*X^13*d*f-5*U^2*X^13*d+9*U^2*X^12*d*f+5*U^2*X^12*d-13*U^2*X^12+5*U^2*X^11*d+13*U^2*X^11-9*U^2*X^10*f+5*U^2*X^8*d-15*U^2*X^8+15*U^2*X^7+15*U^2*X^6)*hU + (2*U^7*X^16+4*U^7*X^15*f+4*U^7*X^14*f-4*U^7*X^11-4*U^7*X^10-U^6*X^24*d*f^2-U^6*X^24*d*f-2*U^6*X^23*d*f^2-3*U^6*X^23*d*f-U^6*X^23-4*U^6*X^22*d^2*f-2*U^6*X^22*d^2-3*U^6*X^22*d*f^2-4*U^6*X^22*d*f-U^6*X^22*d-3*U^6*X^22-5*U^6*X^21*d^2-4*U^6*X^21*d*f^2-3*U^6*X^21-7*U^6*X^20*d^2-5*U^6*X^20*d*f^2+U^6*X^20*d*f+U^6*X^20*d-33*U^6*X^20*f-5*U^6*X^19*d*f^2-19*U^6*X^19-3*U^6*X^18*d*f^2-U^6*X^18*d-4*U^6*X^17*d^2*f-U^6*X^17*d*f^2-46*U^6*X^17*f^2-2*U^6*X^16*d^2-48*U^6*X^16-U^6*X^15*d^2-5*U^6*X^15*d*f-12*U^6*X^15*f^2-U^6*X^14*d^2-3*U^6*X^14*d-18*U^6*X^14*f-17*U^6*X^14+2*U^6*X^13*d*f-2*U^6*X^13*d+4*U^6*X^12*d*f-2*U^6*X^12*d+29*U^6*X^11*f+30*U^6*X^11-4*U^6*X^10*f+87*U^6*X^10-2*U^6*X^9*f-4*U^6*X^9-U^6*X^8*d+U^6*X^7+U^6*X^6-3*U^5*X^21*f-U^5*X^19*f-75*U^5*X^17*f-59*U^5*X^16*f-7*U^5*X^15*d-58*U^5*X^15*f-2*U^5*X^14*d+57*U^5*X^14-4*U^5*X^13*d*f+86*U^5*X^13*f-89*U^5*X^13-U^5*X^12*d*f-121*U^5*X^11*f-90*U^5*X^10*f-143*U^5*X^10+U^5*X^9*d+4*U^5*X^8*d-54*U^5*X^6+9*U^4*X^16*d*f+5*U^4*X^16*d-3*U^4*X^15*d*f-9*U^4*X^15*f+13*U^4*X^15-5*U^4*X^14*d-58*U^4*X^14+20*U^4*X^13*d*f+7*U^4*X^12*d*f+82*U^4*X^11*f+173*U^4*X^10*f-U^4*X^9*d+45*U^4*X^9-8*U^4*X^8*d-45*U^4*X^7+60*U^4*X^6+9*U^3*X^15*f+9*U^3*X^14*f-16*U^3*X^12*d*f-5*U^3*X^12*d-5*U^3*X^11*d+9*U^3*X^11*f+U^3*X^11-82*U^3*X^10*f-6*U^3*X^9*d+2*U^3*X^8*d-15*U^3*X^7-15*U^3*X^6-4*U^2*X^14*f-4*U^2*X^13*d*f-2*U^2*X^13*d+5*U^2*X^12*d*f+3*U^2*X^12*d+U^2*X^12*f-6*U^2*X^12+3*U^2*X^11*d+U^2*X^11*f+7*U^2*X^11+U^2*X^10*d-3*U^2*X^10*f+U^2*X^10+U^2*X^9*d+3*U^2*X^8*d-7*U^2*X^8+8*U^2*X^7+8*U^2*X^6)*two
theorem row_n2 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U*X^4 = P^2 + X*Q^2 ∧ X^2*Q = (U*X^4) ∧
    (1+X+X^2+X^4+X^4*f)*(U*X^4) = P'^2 + X*(0)^2 := by
  refine ⟨U*(X^3+X^2), U*X^2, U*(X^6*f+X^4+X^3+X^2), ?_, ?_, ?_⟩
  · linear_combination (0)*r1 + (0)*r2 + (-U*X^4)*hU + (-U^2*X^5)*two
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · skip
    linear_combination (-U^2*X^8)*r1 + (0)*r2 + (-3*U*X^8*f-U*X^8-U*X^6-U*X^5-U*X^4)*hU + (-U*X^8*f)*two
theorem row_n8 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^2*X^8*f = P^2 + X*Q^2 ∧ X^2*Q = (U^2*X^8*f) ∧
    (1+X+X^2+X^4+X^4*f)*(U^2*X^8*f) = P'^2 + X*((U*X^4) + (U^2*X^8*f))^2 := by
  have o : U^2*(X^8*f+X^6+X^5+X^4) = (U*X^4) + (U^2*X^8*f) := by
    linear_combination (0)*r1 + (0)*r2 + (U*X^4)*hU + (0)*two
  refine ⟨U^2*(X^6+X^5+X^4+f*(X^7+X^6)), U^2*X^6*f, U^2*(X^8+X^6+X^4+f*(X^9+X^8)), ?_, ?_, ?_⟩
  · linear_combination (-U^4*X^10-3*U^4*X^9-U^4*X^8)*r1 + (0)*r2 + (-5*U^3*X^10*f-3*U^3*X^9*f+U^3*X^8*f-5*U^2*X^8*f)*hU + (-U^4*X^13*f-U^4*X^12-3*U^4*X^11-4*U^4*X^10-U^4*X^9*f-3*U^4*X^9-U^4*X^8*f-U^4*X^8+U^3*X^9*f+3*U^3*X^8*f-2*U^2*X^8*f)*two
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · rw [← o]
    linear_combination (-U^4*X^14-3*U^4*X^13-U^4*X^12+U^2*X^8)*r1 + (0)*r2 + (-3*U^3*X^14*f-5*U^3*X^13*f-U^3*X^12*f-7*U^3*X^12+U^3*X^10-5*U^3*X^8-3*U^2*X^12*f-7*U^2*X^10+7*U^2*X^9+U^2*X^8)*hU + (-U^4*X^17*f-U^4*X^16-2*U^4*X^15-U^4*X^13*f+U^4*X^13-U^4*X^12*f-2*U^4*X^11+2*U^4*X^9+2*U^4*X^8-U^3*X^13*f+U^3*X^12*f-4*U^3*X^9-3*U^3*X^8-U^2*X^12*f+U^2*X^10*f-3*U^2*X^10+U^2*X^9*f+4*U^2*X^9+U^2*X^8*f+U^2*X^8)*two
theorem row_p {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^3*(X^11+X^10*f+X^5+d*f*(X^12+X^11+X^10)+d*(X^9+X^6)) = P^2 + X*Q^2 ∧ X^2*Q = (U^3*(d*(X^11+X^8)+f*(X^12+X^11))) + (X^4) + (U^2*X^8*f) ∧
    (1+X+X^2+X^4+X^4*f)*(U^3*(X^11+X^10*f+X^5+d*f*(X^12+X^11+X^10)+d*(X^9+X^6))) = P'^2 + X*((U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) + (X^4) + (U*X^6) + (U*(X^6*f+X^3+X^2)) + (U^2*X^5) + (U^2*X^8*f) + (U^3*X^9*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))))^2 := by
  have o : U^3*(X^9+X^8+X^7+X^6+X^4+X^2+d*f*(X^11+X^10+X^9)+d*(X^11+X^10+X^7+X^5)+f*(X^12+X^10+X^8+X^7+X^6)) = (U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) + (X^4) + (U*X^6) + (U*(X^6*f+X^3+X^2)) + (U^2*X^5) + (U^2*X^8*f) + (U^3*X^9*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))) := by
    linear_combination (0)*r1 + (0)*r2 + (-U^2*X^9*f+U^2*X^8*d+U^2*X^7+U^2*X^6*f+U^2*X^4-U^2*X^3+U^2*X^2-U*X^6*f+U*X^5-U*X^4-U*X^3+3*U*X^2-X^4)*hU + (U^3*X^10*f-U^3*X^9*d-U^3*X^8*d-U^2*X^9*f+U^2*X^6*f-2*U^2*X^3-U^2*X^2-U*X^6*f+U*X^5-U*X^3+U*X^2-X^4)*two
  refine ⟨U^3*(X^10+X^6+X^5+d*f*(X^11+X^10+X^9)+d*(X^10+X^6+X^5)+f*(X^11+X^10+X^8)), U^3*(X^8+X^7+X^5+X^3+X^2+d*(X^9+X^6)+f*(X^10+X^9+X^8+X^7+X^6)), U^3*(X^12+X^10+X^9+X^8+X^6+X^5+X^4+X^3+d*f*(X^13+X^12+X^10+X^9)+d*(X^12+X^11+X^9+X^5)+f*(X^13+X^10+X^7)), ?_, ?_, ?_⟩
  · linear_combination (-U^6*X^18*d^2-U^6*X^18-3*U^6*X^17-3*U^6*X^16*d^2-6*U^6*X^16-14*U^6*X^15-U^6*X^14*d^2-19*U^6*X^13-18*U^6*X^11-20*U^6*X^10-17*U^6*X^9-11*U^6*X^8-3*U^6*X^7)*r1 + (-3*U^6*X^16*f-3*U^6*X^15*f-5*U^6*X^13*f-3*U^6*X^13-5*U^6*X^11*f-3*U^6*X^11-3*U^6*X^10*f-U^6*X^10-U^6*X^9-U^6*X^8-U^6*X^6)*r2 + (-3*U^6*X^19*f+3*U^6*X^17*f-8*U^6*X^16*f-3*U^6*X^16+5*U^6*X^15*f+3*U^6*X^15-2*U^6*X^14*f-3*U^6*X^14-6*U^6*X^13*f-U^6*X^13+8*U^6*X^12*f+3*U^6*X^12-3*U^6*X^11+2*U^6*X^9-2*U^6*X^8-7*U^5*X^16*d*f-7*U^5*X^15*d*f-46*U^5*X^15*f-27*U^5*X^15-17*U^5*X^14*f-9*U^5*X^13*d*f-11*U^5*X^13*d-15*U^5*X^13-45*U^5*X^12*f-5*U^5*X^11*d*f+3*U^5*X^11*d-36*U^5*X^11*f-37*U^5*X^11-3*U^5*X^10*d*f-13*U^5*X^10*d+21*U^5*X^10*f+U^5*X^9*d-37*U^5*X^9+5*U^5*X^8*d-80*U^5*X^8*f+U^5*X^7-7*U^5*X^6*d-7*U^5*X^5-7*U^4*X^14*d*f-27*U^4*X^13+7*U^4*X^12*d*f-17*U^4*X^12*f+27*U^4*X^12-11*U^4*X^11*d+17*U^4*X^11*f-15*U^4*X^11-7*U^4*X^10*d*f+11*U^4*X^10*d-45*U^4*X^10*f+3*U^4*X^9*d-27*U^4*X^8*d+25*U^4*X^7*d-37*U^4*X^7+7*U^4*X^6*d+37*U^4*X^6+U^4*X^5-7*U^3*X^12*d*f+7*U^3*X^11*d*f-27*U^3*X^11+7*U^3*X^10*d*f-17*U^3*X^10*f-11*U^3*X^9*d-27*U^3*X^6*d-37*U^3*X^5)*hU + (-U^7*X^13*f-4*U^7*X^12*f+U^7*X^8-U^6*X^22*d*f^2-U^6*X^21*d^2*f^2-U^6*X^21*d^2*f-2*U^6*X^21*d*f^2-2*U^6*X^21*d*f-U^6*X^21*f-U^6*X^20*d^2-2*U^6*X^20*d*f^2-3*U^6*X^20*d*f-U^6*X^20*d-3*U^6*X^20*f-U^6*X^20-U^6*X^19*d^2*f^2-U^6*X^19*d^2-2*U^6*X^19*d*f^2-2*U^6*X^19*d*f-9*U^6*X^19*f-2*U^6*X^19-2*U^6*X^18*d^2*f-2*U^6*X^18*d^2-U^6*X^18*d*f^2-U^6*X^18*d-9*U^6*X^18*f^2-14*U^6*X^18*f-5*U^6*X^18-U^6*X^17*d*f^2-U^6*X^17*d-4*U^6*X^16*d^2*f-4*U^6*X^16*d^2-2*U^6*X^16*d*f-2*U^6*X^16*d-9*U^6*X^16*f^2-3*U^6*X^16-U^6*X^14*d*f+3*U^6*X^14*d-11*U^6*X^14-6*U^6*X^12-U^6*X^11*d^2-30*U^6*X^11*f-10*U^6*X^10-5*U^6*X^9*d+22*U^6*X^9*f+32*U^6*X^8*f-11*U^6*X^8+3*U^6*X^7*d-2*U^6*X^7*f+3*U^6*X^6*d+2*U^6*X^6+3*U^6*X^5-23*U^5*X^15*f-8*U^5*X^13*d*f-6*U^5*X^12+U^5*X^11*d*f-4*U^5*X^11*f-11*U^5*X^11+2*U^5*X^10*d*f+33*U^5*X^10*f-40*U^5*X^8*f-16*U^5*X^7*d-7*U^5*X^6*d-19*U^5*X^6-4*U^5*X^5+27*U^4*X^12-7*U^4*X^11*d*f+17*U^4*X^11*f+6*U^4*X^11-7*U^4*X^10*d*f+11*U^4*X^10*d-14*U^4*X^10*f+7*U^4*X^9*d+26*U^4*X^7*d+17*U^4*X^6*d+37*U^4*X^6+19*U^4*X^5-3*U^3*X^12*d*f+4*U^3*X^11*d*f-13*U^3*X^11+4*U^3*X^10*d*f-8*U^3*X^10*f-5*U^3*X^9*d-13*U^3*X^6*d-18*U^3*X^5)*two
  · linear_combination (0)*r1 + (0)*r2 + (U^2*X^8*f+U^2*X^8-U^2*X^6+U^2*X^4+U*X^6-U*X^5-U*X^4+X^4)*hU + (U^3*X^7+U^2*X^5+U^2*X^4-U*X^5-U*X^4)*two
  · rw [← o]
    linear_combination (-U^6*X^22*d^2-U^6*X^22-U^6*X^21-U^6*X^20*d^2-5*U^6*X^20-3*U^6*X^19*d^2-19*U^6*X^19-5*U^6*X^17*d^2-3*U^6*X^16*d^2-3*U^6*X^15*d^2-U^6*X^14*d^2-22*U^6*X^13-45*U^6*X^12-55*U^6*X^11-41*U^6*X^10-3*U^6*X^7+U^3*X^12*d+U^3*X^11*d+U^3*X^10*d+U^3*X^10)*r1 + (-5*U^6*X^20*f-5*U^6*X^19*f-5*U^6*X^18-7*U^6*X^17-11*U^6*X^14-17*U^6*X^13*f-15*U^6*X^13-9*U^6*X^12*f-11*U^6*X^12-5*U^6*X^11-3*U^6*X^10*f-3*U^6*X^10-U^6*X^7-U^6*X^6)*r2 + (-5*U^6*X^23*f+5*U^6*X^21*f-5*U^6*X^21-5*U^6*X^20*f-2*U^6*X^20+7*U^6*X^19+5*U^6*X^18*f-5*U^6*X^18-5*U^6*X^17*f-13*U^6*X^17-17*U^6*X^16*f+3*U^6*X^16+13*U^6*X^15*f-U^6*X^15+4*U^6*X^14*f-7*U^6*X^14-20*U^6*X^13*f+5*U^6*X^13+16*U^6*X^12*f+2*U^6*X^12-7*U^6*X^11+4*U^6*X^10+2*U^6*X^9-6*U^6*X^8-17*U^5*X^20*d*f-38*U^5*X^20*f-5*U^5*X^19*d*f-23*U^5*X^19*f-49*U^5*X^19-13*U^5*X^18*d-13*U^5*X^18*f-7*U^5*X^17*d-17*U^5*X^17*f+9*U^5*X^16*f-63*U^5*X^15*f-19*U^5*X^14*d-81*U^5*X^14*f-69*U^5*X^14-29*U^5*X^13*d*f-21*U^5*X^13*d+U^5*X^13*f-9*U^5*X^12*d*f-9*U^5*X^12*d-94*U^5*X^12*f-91*U^5*X^12-9*U^5*X^11*d-127*U^5*X^11*f-11*U^5*X^10*d*f-7*U^5*X^10*d+15*U^5*X^9*f-123*U^5*X^9-66*U^5*X^8*f+75*U^5*X^8-3*U^5*X^7*d-3*U^5*X^6*d-91*U^5*X^6+81*U^5*X^5-17*U^4*X^18*d*f-23*U^4*X^17*f-49*U^4*X^17+17*U^4*X^16*d*f-13*U^4*X^16*d+49*U^4*X^16-17*U^4*X^15*d*f+13*U^4*X^14*d+9*U^4*X^14*f-49*U^4*X^14+17*U^4*X^13*d*f-13*U^4*X^13*d+49*U^4*X^13-17*U^4*X^12*d*f-19*U^4*X^12*d-69*U^4*X^12-29*U^4*X^11*d*f+11*U^4*X^11*d+U^4*X^11*f+37*U^4*X^10*d*f-U^4*X^10*d-95*U^4*X^10*f-19*U^4*X^9*d-33*U^4*X^9*f+13*U^4*X^8*d-123*U^4*X^7-13*U^4*X^6*d+123*U^4*X^5-17*U^3*X^16*d*f+17*U^3*X^15*d*f-23*U^3*X^15*f-49*U^3*X^15+17*U^3*X^14*d*f-13*U^3*X^14*d+23*U^3*X^14*f-51*U^3*X^13*d*f+13*U^3*X^13*d+49*U^3*X^13+13*U^3*X^12*d-39*U^3*X^11*d-17*U^3*X^10*d*f+7*U^3*X^10*d-69*U^3*X^10+43*U^3*X^9*d+U^3*X^9*f+69*U^3*X^9-51*U^3*X^8*d-11*U^3*X^7*d-69*U^3*X^7+75*U^3*X^6*d+69*U^3*X^6-123*U^3*X^5)*hU + (2*U^7*X^13*f-8*U^7*X^12*f+2*U^7*X^9+3*U^7*X^8-U^6*X^26*d*f^2-U^6*X^25*d^2*f^2-U^6*X^25*d^2*f-U^6*X^25*d*f^2-2*U^6*X^25*d*f-U^6*X^25*f-U^6*X^24*d^2-U^6*X^24*d*f^2-3*U^6*X^24*d*f-U^6*X^24*d-3*U^6*X^24*f-U^6*X^24-2*U^6*X^23*d^2-3*U^6*X^23*d*f^2-2*U^6*X^23*d*f-U^6*X^23*d-12*U^6*X^23*f-U^6*X^23-3*U^6*X^22*d^2*f^2-5*U^6*X^22*d^2*f-4*U^6*X^22*d*f^2-U^6*X^22*d-10*U^6*X^22*f^2-7*U^6*X^22-7*U^6*X^21*d^2*f-U^6*X^21*d*f^2-4*U^6*X^21*d-9*U^6*X^21*f^2-4*U^6*X^20*d^2*f-3*U^6*X^20*d^2-4*U^6*X^20*d*f^2-5*U^6*X^20*f^2-2*U^6*X^20-6*U^6*X^19*d^2*f-5*U^6*X^19*d^2-4*U^6*X^19*d*f^2-10*U^6*X^19*d*f-2*U^6*X^19*f^2+5*U^6*X^19-7*U^6*X^18*d^2*f-3*U^6*X^18*d*f^2-13*U^6*X^18*d*f-U^6*X^18*f^2-21*U^6*X^18-3*U^6*X^17*d*f^2-6*U^6*X^17*d*f-6*U^6*X^17*d-32*U^6*X^17-2*U^6*X^16*d*f^2-8*U^6*X^16*d*f-4*U^6*X^15*d^2*f-21*U^6*X^15-U^6*X^13*d^2+2*U^6*X^13*d*f-8*U^6*X^13*f^2-44*U^6*X^13-3*U^6*X^12*f^2+33*U^6*X^12*f-42*U^6*X^12+4*U^6*X^11*d*f+3*U^6*X^11*d+4*U^6*X^10*d*f-U^6*X^10*d+21*U^6*X^9*f+18*U^6*X^9+30*U^6*X^8*f+2*U^6*X^7*d-2*U^6*X^7*f+U^6*X^6*d+4*U^6*X^6-41*U^6*X^5-19*U^5*X^20*f+6*U^5*X^19*d*f+5*U^5*X^18*f+3*U^5*X^17*d+3*U^5*X^17*f-36*U^5*X^15*f-45*U^5*X^14*f+10*U^5*X^13-11*U^5*X^12-4*U^5*X^11*d*f-24*U^5*X^10*d*f+64*U^5*X^10*f+3*U^5*X^9*d+24*U^5*X^9*f-33*U^5*X^8*f+99*U^5*X^8+5*U^5*X^7*d+5*U^5*X^6*d-107*U^5*X^6-21*U^5*X^5+49*U^4*X^16+17*U^4*X^14*d*f-7*U^4*X^14*f-49*U^4*X^14+34*U^4*X^13*d*f-6*U^4*X^11*d*f+27*U^4*X^10*d*f-48*U^4*X^10*f-17*U^4*X^9*f-32*U^4*X^7*d-44*U^4*X^6*d+27*U^4*X^6+123*U^4*X^5-8*U^3*X^16*d*f+9*U^3*X^15*d*f-11*U^3*X^15*f-24*U^3*X^15+10*U^3*X^14*d*f-6*U^3*X^14*d+12*U^3*X^14*f-23*U^3*X^13*d*f+8*U^3*X^13*d+25*U^3*X^13+3*U^3*X^12*d*f+8*U^3*X^12*d+U^3*X^12*f+U^3*X^12+2*U^3*X^11*d*f-18*U^3*X^11*d+U^3*X^11*f+U^3*X^11-7*U^3*X^10*d*f+5*U^3*X^10*d+U^3*X^10*f-34*U^3*X^10+22*U^3*X^9*d+U^3*X^9*f+35*U^3*X^9-25*U^3*X^8*d-5*U^3*X^7*d-34*U^3*X^7+38*U^3*X^6*d+35*U^3*X^6-61*U^3*X^5)*two
theorem row_n3 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U*X^6 = P^2 + X*Q^2 ∧ X^2*Q = (X^4) + (U*X^4) + (U*X^6) ∧
    (1+X+X^2+X^4+X^4*f)*(U*X^6) = P'^2 + X*(0)^2 := by
  refine ⟨U*(X^4+X^3), U*X^3, U*(X^7*f+X^5+X^4+X^3), ?_, ?_, ?_⟩
  · linear_combination (0)*r1 + (0)*r2 + (-U*X^6)*hU + (-U^2*X^7)*two
  · linear_combination (0)*r1 + (0)*r2 + (-X^4)*hU + (U*X^5-X^4)*two
  · skip
    linear_combination (-U^2*X^10)*r1 + (0)*r2 + (-3*U*X^10*f-U*X^10-U*X^8-U*X^7-U*X^6)*hU + (-U*X^10*f)*two
theorem row_n9 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^3*X^9*f = P^2 + X*Q^2 ∧ X^2*Q = (X^4) + (U*X^4) + (U*X^6) + (U^2*X^5) + (U^2*X^8*f) ∧
    (1+X+X^2+X^4+X^4*f)*(U^3*X^9*f) = P'^2 + X*((X^4) + (U*X^6) + (U^2*X^5) + (U^2*X^8*f))^2 := by
  have o : U^2*(X^8*f+X^7+X^5+X^4) = (X^4) + (U*X^6) + (U^2*X^5) + (U^2*X^8*f) := by
    linear_combination (0)*r1 + (0)*r2 + (U*X^5-U*X^4-X^4)*hU + (U^2*X^4+U*X^5-X^4)*two
  refine ⟨U^2*X^5, U^2*(X^6*f+X^5+X^4), U^2*X^7, ?_, ?_, ?_⟩
  · linear_combination (-U^4*X^9)*r1 + (0)*r2 + (-3*U^3*X^9*f)*hU + (-U^4*X^12*f-U^4*X^11+U^4*X^10*f-2*U^4*X^10+U^4*X^9*f-U^4*X^9-U^3*X^9*f)*two
  · linear_combination (0)*r1 + (0)*r2 + (U*X^5-X^4)*hU + (-U^2*X^5+U*X^5-X^4)*two
  · rw [← o]
    linear_combination (-U^4*X^13+U^3*X^9)*r1 + (0)*r2 + (-U^3*X^13*f-3*U^3*X^11+U^3*X^10+U^3*X^9)*hU + (-U^4*X^16*f-U^4*X^15-U^4*X^14*f-U^4*X^14-U^4*X^13*f-2*U^4*X^10-U^4*X^9+U^3*X^11*f-U^3*X^11+U^3*X^10*f+U^3*X^10+U^3*X^9*f+U^3*X^9)*two
theorem row_q {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^3*(d*(X^11+X^8)+f*(X^12+X^11)) = P^2 + X*Q^2 ∧ X^2*Q = (U^2*(X^9*f+X^8*d+X^6)) + (U^3*(d*(X^11+X^8)+f*(X^12+X^11))) + (U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) + (U^2*(X^10*f+X^9*d*f+d*(X^9+X^8+X^7+X^6+X^5))) + (X^4) + (U*X^4) + (U^2*X^5) + (U^2*X^8*f) ∧
    (1+X+X^2+X^4+X^4*f)*(U^3*(d*(X^11+X^8)+f*(X^12+X^11))) = P'^2 + X*((U^2*(X^9*f+X^8*d+X^6)) + (U^2*(X^10*f+X^6+d*(X^9+X^8))) + (U^3*(X^11+X^10*f+X^5+d*f*(X^12+X^11+X^10)+d*(X^9+X^6))) + (U^3*(d*(X^11+X^8)+f*(X^12+X^11))) + (U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) + (U^2*(X^10*f+X^9*d*f+d*(X^9+X^8+X^7+X^6+X^5))) + (X^4) + (U*X^4) + (U^2*X^5))^2 := by
  have o : U^3*(X^11+X^10+X^9+X^8+X^5+d*f*(X^12+X^11+X^10)+d*(X^10+X^8+X^6)+f*(X^11+X^9)) = (U^2*(X^9*f+X^8*d+X^6)) + (U^2*(X^10*f+X^6+d*(X^9+X^8))) + (U^3*(X^11+X^10*f+X^5+d*f*(X^12+X^11+X^10)+d*(X^9+X^6))) + (U^3*(d*(X^11+X^8)+f*(X^12+X^11))) + (U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) + (U^2*(X^10*f+X^9*d*f+d*(X^9+X^8+X^7+X^6+X^5))) + (X^4) + (U*X^4) + (U^2*X^5) := by
    linear_combination (0)*r1 + (0)*r2 + (-U^2*X^9*d*f-U^2*X^9*f+U^2*X^8*d+U^2*X^8-3*U^2*X^7*d+U^2*X^6*d+U^2*X^5*d+U*X^6-U*X^5+X^4)*hU + (-U^3*X^12*f-U^3*X^11*d+U^3*X^9*f-U^3*X^6*d-U^3*X^5*d-U^2*X^10*f-U^2*X^9*d*f-U^2*X^9*d-U^2*X^9*f-U^2*X^8*d-2*U^2*X^7*d-U^2*X^6-U*X^5-U*X^4)*two
  refine ⟨U^2*(X^7*f+X^6*d+X^6+X^4), U^2*(X^7*d+X^6+X^4+f*(X^8+X^7+X^6)), U^3*(X^11+X^10+X^9+X^8+X^7+X^5+X^4+d*f*(X^12+X^11+X^10)+d*(X^10+X^8+X^6)+f*(X^10+X^8)), ?_, ?_, ?_⟩
  · linear_combination (-U^4*X^13-3*U^4*X^11-3*U^4*X^10-U^4*X^9)*r1 + (-U^4*X^11-U^4*X^8)*r2 + (-U^4*X^14+U^4*X^13-2*U^4*X^11+2*U^4*X^10-4*U^3*X^13*f-U^3*X^12*f-U^3*X^11*d-7*U^3*X^11*f-2*U^3*X^10*f-3*U^3*X^8*d)*hU + (-U^5*X^10-U^4*X^16*d*f-U^4*X^16*f^2-U^4*X^15*d*f-U^4*X^15-U^4*X^14*d*f-U^4*X^14*d-2*U^4*X^14-U^4*X^13*d*f-3*U^4*X^13-2*U^4*X^12*d-5*U^4*X^12-2*U^4*X^11*f-7*U^4*X^11-2*U^4*X^10*f-3*U^4*X^10+U^4*X^9*d-U^4*X^9*f-2*U^4*X^9+U^4*X^8*d-U^4*X^8-2*U^3*X^13*f-3*U^3*X^11*f-U^3*X^10*f-U^3*X^8*d)*two
  · linear_combination (0)*r1 + (0)*r2 + (-U^2*X^9*d*f-U^2*X^7*d-U^2*X^6*d+U^2*X^5*d+U*X^6-U*X^5+X^4)*hU + (-U^3*X^12*f-U^3*X^11*d-U^3*X^11*f-U^3*X^5*d-U^2*X^9*d*f-U^2*X^8*d-U^2*X^7*d-U^2*X^6*d-U*X^5-U*X^4)*two
  · rw [← o]
    linear_combination (-U^6*X^21*d^2-3*U^6*X^20*d^2-5*U^6*X^19*d^2-4*U^6*X^19-5*U^6*X^18*d^2-3*U^6*X^17*d^2-23*U^6*X^17-U^6*X^16*d^2-53*U^6*X^16-88*U^6*X^15-108*U^6*X^14-87*U^6*X^13-53*U^6*X^12-21*U^6*X^11-3*U^6*X^9+U^3*X^12+U^3*X^11)*r1 + (-3*U^6*X^19*f-U^6*X^19-15*U^6*X^17*f-19*U^6*X^16*f-19*U^6*X^15*f-15*U^6*X^15-15*U^6*X^14*f-11*U^6*X^14-7*U^6*X^13-3*U^6*X^12*f-U^6*X^9-U^6*X^8)*r2 + (-3*U^6*X^22*f-U^6*X^22+3*U^6*X^21*f+U^6*X^21-15*U^6*X^20*f-7*U^6*X^19*f-U^6*X^19+3*U^6*X^18*f-14*U^6*X^18-11*U^6*X^17*f+4*U^6*X^17+8*U^6*X^16*f+3*U^6*X^16-7*U^6*X^15-8*U^6*X^14*f+7*U^6*X^13-8*U^6*X^12+8*U^6*X^10-6*U^5*X^21*f-7*U^5*X^20*f-15*U^5*X^19*d*f-5*U^5*X^19*d-17*U^5*X^19*f-57*U^5*X^18*f-13*U^5*X^18-11*U^5*X^17*d*f-71*U^5*X^17*f-37*U^5*X^16*d*f-113*U^5*X^16*f-125*U^5*X^16-11*U^5*X^15*d*f-25*U^5*X^15*d-177*U^5*X^15*f-101*U^5*X^15-17*U^5*X^14*d*f-9*U^5*X^14*d-93*U^5*X^14-7*U^5*X^13*d-155*U^5*X^13-5*U^5*X^12*d*f-170*U^5*X^11*f-11*U^5*X^11+88*U^5*X^10*f-3*U^5*X^9*d-U^5*X^8*d-7*U^4*X^18*f-15*U^4*X^17*d*f-5*U^4*X^17*d+15*U^4*X^16*d*f+5*U^4*X^16*d-13*U^4*X^16-11*U^4*X^15*d*f-71*U^4*X^15*f+13*U^4*X^15-41*U^4*X^14*d*f-5*U^4*X^14*d-125*U^4*X^14+41*U^4*X^13*d*f+11*U^4*X^13-17*U^4*X^12*d*f+21*U^4*X^12-7*U^4*X^11*d-187*U^4*X^11+7*U^4*X^10*d-7*U^4*X^8*d-7*U^3*X^16*f-15*U^3*X^15*d*f-5*U^3*X^15*d+7*U^3*X^15*f-13*U^3*X^14+5*U^3*X^13*d-41*U^3*X^12*d*f-5*U^3*X^11*d+11*U^3*X^11+5*U^3*X^10*d-7*U^3*X^9*d+9*U^3*X^8*d)*hU + (2*U^7*X^16+4*U^7*X^15*f+4*U^7*X^14*f-4*U^7*X^11-4*U^7*X^10-U^6*X^24*d*f^2-U^6*X^24*d*f-U^6*X^23*d*f^2-3*U^6*X^23*d*f-U^6*X^23-4*U^6*X^22*d^2*f-2*U^6*X^22*d^2-3*U^6*X^22*d*f^2-6*U^6*X^22*d*f-U^6*X^22*d-3*U^6*X^22*f^2-3*U^6*X^22-5*U^6*X^21*d^2-2*U^6*X^21*d*f^2-5*U^6*X^21-7*U^6*X^20*d^2-3*U^6*X^20*d*f^2-2*U^6*X^20*d*f-U^6*X^20*d-U^6*X^19*d*f^2-2*U^6*X^19*d-19*U^6*X^19-U^6*X^18*d*f^2-4*U^6*X^18*d-4*U^6*X^17*d^2*f-2*U^6*X^16*d^2-47*U^6*X^16*f-U^6*X^15*d^2-5*U^6*X^15*d*f-96*U^6*X^15*f-U^6*X^14*d^2-4*U^6*X^14*d-3*U^6*X^14*f^2-143*U^6*X^14*f-16*U^6*X^14+U^6*X^13*d*f-2*U^6*X^13*d+U^6*X^12*d*f-2*U^6*X^12*d-39*U^6*X^12+27*U^6*X^11*f-10*U^6*X^11-47*U^6*X^10*f+U^6*X^9*d-2*U^6*X^9*f-4*U^6*X^9-U^6*X^8-3*U^5*X^21*f-5*U^5*X^19*f-25*U^5*X^18*f-21*U^5*X^16*f-10*U^5*X^15*d-53*U^5*X^15*f-2*U^5*X^14*d-12*U^5*X^13*d*f+6*U^5*X^12*d*f+83*U^5*X^12-85*U^5*X^11*f+88*U^5*X^11+44*U^5*X^10*f+2*U^5*X^9*d+3*U^5*X^8*d+15*U^4*X^16*d*f+5*U^4*X^16*d+2*U^4*X^15*d*f-39*U^4*X^15*f+13*U^4*X^15-5*U^4*X^14*d-56*U^4*X^14+41*U^4*X^13*d*f+12*U^4*X^12*d*f+5*U^4*X^12-99*U^4*X^11-U^4*X^9*d-8*U^4*X^8*d-3*U^3*X^16*f-7*U^3*X^15*d*f-2*U^3*X^15*d+4*U^3*X^15*f+U^3*X^14*f-6*U^3*X^14+3*U^3*X^13*d+2*U^3*X^13*f+U^3*X^13-20*U^3*X^12*d*f+U^3*X^12*d+2*U^3*X^12*f+U^3*X^12-2*U^3*X^11*d+U^3*X^11*f+6*U^3*X^11+3*U^3*X^10*d-3*U^3*X^9*d+5*U^3*X^8*d)*two
theorem row_n4 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, X^4*f+X^2+X+1 = P^2 + X*Q^2 ∧ X^2*Q = (U*X^4) + (U*(X^6*f+X^3+X^2)) ∧
    (1+X+X^2+X^4+X^4*f)*(X^4*f+X^2+X+1) = P'^2 + X*((U*X^4) + (U*(X^6*f+X^3+X^2)))^2 := by
  have o : U*(X^6*f+X^4+X^3+X^2) = (U*X^4) + (U*(X^6*f+X^3+X^2)) := by
    linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  refine ⟨U*(X^4+X^2+f*(X^5+X^4)+1), U*(X^4*f+X^2+X+1), U*(X^6+f*(X^7+X^5+X^4)+1), ?_, ?_, ?_⟩
  · linear_combination (-U^2*X^6-3*U^2*X^5-U^2*X^4)*r1 + (0)*r2 + (-3*U*X^6*f-5*U*X^5*f-U*X^4*f-7*U*X^4+U*X^2-5*U-3*X^4*f-7*X^2+7*X+1)*hU + (-U^2*X^9*f-U^2*X^8-2*U^2*X^7-U^2*X^5*f+U^2*X^5-U^2*X^4*f-2*U^2*X^3+2*U^2*X+2*U^2-U*X^5*f+U*X^4*f-4*U*X-3*U-X^4*f-3*X^2+4*X+1)*two
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · rw [← o]
    linear_combination (-U^2*X^10-U^2*X^9-U^2*X^6-U^2*X^4+X^4)*r1 + (0)*r2 + (-U*X^10*f-5*U*X^9*f-U*X^6*f-3*U*X^6-U*X^5-U*X^4*f-U*X^3+U*X-U-X^8*f+X^6*f-X^5*f-X^4*f-3*X^4+3*X^2-3)*hU + (-U^2*X^13*f-U^2*X^12*f^2-U^2*X^12-U^2*X^11*f^2-U^2*X^11-U^2*X^10-U^2*X^9*f^2+U^2*X^9*f-U^2*X^9-U^2*X^7*f-U^2*X^6-U^2*X^5*f-U^2*X^4*f-2*U*X^9*f+U*X^5*f+U*X^5-2*U*X^3+2*U*X+U+2*X^6*f+X^6+X^5*f+X^5+X^4*f+X^3+3*X^2+X-1)*two
theorem row_n10 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^2*(X^8*d+X^3+f*(X^9+X^7)) = P^2 + X*Q^2 ∧ X^2*Q = (X^4) + (U*X^6) + (U^2*X^8*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))) ∧
    (1+X+X^2+X^4+X^4*f)*(U^2*(X^8*d+X^3+f*(X^9+X^7))) = P'^2 + X*((X^4) + (U*X^6) + (U*(X^6*f+X^3+X^2)) + (U^2*X^5) + (U*(X+f*(X^6+X^5))) + (U^2*X^8*f) + (U^3*X^9*f))^2 := by
  have o : U^3*(X^9+X^8+X^7+X^6+X^2+X+f*(X^10+X^9+X^8+X^7+X^5)) = (X^4) + (U*X^6) + (U*(X^6*f+X^3+X^2)) + (U^2*X^5) + (U*(X+f*(X^6+X^5))) + (U^2*X^8*f) + (U^3*X^9*f) := by
    linear_combination (0)*r1 + (0)*r2 + (U^2*X^8*f-U^2*X^7*f+U^2*X^7+U^2*X^6*f+U^2*X^5*f+U^2*X^4-U^2*X^3+U^2*X-U*X^5*f+U*X^5-U*X^4-U*X^3+3*U*X^2-3*U*X-X^4)*hU + (-U^3*X^6*f+U^2*X^6*f+U^2*X^5*f+2*U^2*X-U*X^6*f-U*X^5*f+U*X^5-U*X^3+U*X^2-2*U*X-X^4)*two
  refine ⟨U^2*(X^4+d*(X^7+X^6)+f*(X^8+X^7+X^6)), U^2*(X^6*d+X^5+X^2+X+f*(X^7+X^6+X^5)), U^3*(X^11+X^9+X^8+X^7+X^6+X^5+X^4+X^2+d*f*(X^12+X^11+X^10)+d*(X^10+X^8+X^6)+f*(X^10+X^9+X^8+X^7+X^6)), ?_, ?_, ?_⟩
  · linear_combination (-U^4*X^12-3*U^4*X^11-5*U^4*X^10-5*U^4*X^9-3*U^4*X^8-U^4*X^7)*r1 + (-U^4*X^10-3*U^4*X^9-U^4*X^8)*r2 + (-U^4*X^13-2*U^4*X^12+2*U^4*X^11-2*U^3*X^12*f-9*U^3*X^11*f-3*U^3*X^10*d-11*U^3*X^10*f-3*U^3*X^9*d-U^3*X^8*d-11*U^3*X^8*f-3*U^3*X^7*f-3*U^3*X^5+3*U^3*X^4-U^3*X^3-9*U^2*X^9*f-3*U^2*X^8*d+9*U^2*X^7*f-3*U^2*X^3)*hU + (-U^5*X^11-U^4*X^15*d*f-3*U^4*X^14*d*f-U^4*X^14-3*U^4*X^13*d*f-5*U^4*X^13-2*U^4*X^12*d*f-10*U^4*X^12-3*U^4*X^11*f-11*U^4*X^11-11*U^4*X^10-U^4*X^9*d-7*U^4*X^9-U^4*X^8*d+3*U^4*X^8*f-4*U^4*X^8-2*U^4*X^4-U^3*X^12*f-U^3*X^10*f+U^3*X^8*d-10*U^3*X^8*f-6*U^3*X^7*f+3*U^3*X^4+U^3*X^3-4*U^2*X^9*f-U^2*X^8*d+5*U^2*X^7*f-U^2*X^3)*two
  · linear_combination (0)*r1 + (0)*r2 + (U*X^5-U*X^4-X^4)*hU + (U^2*X^4+U*X^5-X^4)*two
  · rw [← o]
    linear_combination (-U^6*X^20*d^2-3*U^6*X^18*d^2-3*U^6*X^18-10*U^6*X^17-U^6*X^16*d^2-15*U^6*X^16-19*U^6*X^15-20*U^6*X^13-23*U^6*X^12-19*U^6*X^11-7*U^6*X^9-U^6*X^8-U^6*X^7+U^2*X^9+U^2*X^7)*r1 + (-3*U^6*X^18*f-U^6*X^18-3*U^6*X^17*f-U^6*X^17-5*U^6*X^16-5*U^6*X^15*f-3*U^6*X^15-3*U^6*X^13*f-U^6*X^13-3*U^6*X^12*f-U^6*X^8)*r2 + (-3*U^6*X^21*f-U^6*X^21+3*U^6*X^19*f-4*U^6*X^19-8*U^6*X^18*f+U^6*X^18+5*U^6*X^17*f+3*U^6*X^17-5*U^6*X^16-8*U^6*X^15*f+2*U^6*X^15+8*U^6*X^14*f+3*U^6*X^14-5*U^6*X^13+4*U^6*X^11-4*U^6*X^10-4*U^5*X^20*f-13*U^5*X^19*f-9*U^5*X^18*d*f-U^5*X^18*d-11*U^5*X^18*f-5*U^5*X^17*d*f-5*U^5*X^17*d-27*U^5*X^17*f-37*U^5*X^17-3*U^5*X^16*d-13*U^5*X^15*d*f-7*U^5*X^15*d-56*U^5*X^15*f-29*U^5*X^15-3*U^5*X^13*d*f-3*U^5*X^13*d-11*U^5*X^12*d*f-49*U^5*X^12-83*U^5*X^11*f+23*U^5*X^10*f-U^5*X^10-33*U^5*X^9-5*U^5*X^8*d-41*U^5*X^8*f+11*U^5*X^8+27*U^5*X^7*f+3*U^5*X^7-U^5*X^3-13*U^4*X^17*f-9*U^4*X^16*d*f-U^4*X^16*d-37*U^4*X^15+9*U^4*X^14*d*f+37*U^4*X^14-7*U^4*X^13*d-29*U^4*X^13-9*U^4*X^12*d*f+7*U^4*X^12*d-3*U^4*X^11*d+29*U^4*X^11+3*U^4*X^9*d-83*U^4*X^9*f-29*U^4*X^9-3*U^4*X^8*d+83*U^4*X^7*f+11*U^4*X^6-11*U^4*X^4+11*U^4*X^3-13*U^3*X^15*f-9*U^3*X^14*d*f-U^3*X^14*d+13*U^3*X^14*f+9*U^3*X^13*d*f+U^3*X^13*d-37*U^3*X^13+9*U^3*X^12*d*f-13*U^3*X^12*f+13*U^3*X^11*f+7*U^3*X^10*d-13*U^3*X^9*f+29*U^3*X^9-7*U^3*X^8*d+13*U^3*X^8*f-29*U^3*X^8-83*U^3*X^7*f-29*U^3*X^7+29*U^3*X^5-29*U^3*X^3-13*U^2*X^13*f-9*U^2*X^12*d*f-U^2*X^12*d+13*U^2*X^11*f-37*U^2*X^11+U^2*X^10*d+37*U^2*X^10-U^2*X^9*d+7*U^2*X^8*d-37*U^2*X^8-13*U^2*X^7*f-29*U^2*X^5+29*U^2*X^4+29*U^2*X^3)*hU + (-4*U^7*X^14*f+U^7*X^14+2*U^7*X^10-U^6*X^23*d^2*f^2-U^6*X^23*d*f-U^6*X^22*d*f^2-U^6*X^22*d*f-U^6*X^22-U^6*X^21*d^2*f^2-2*U^6*X^21*d*f^2-2*U^6*X^21*d*f-U^6*X^21*d-2*U^6*X^21-4*U^6*X^20*d^2*f-3*U^6*X^20*d*f^2-7*U^6*X^20-3*U^6*X^19*d*f^2-4*U^6*X^18*d^2*f-3*U^6*X^18*d^2-3*U^6*X^18*d*f^2-U^6*X^18*d*f-10*U^6*X^18*f^2-23*U^6*X^18*f-7*U^6*X^18-2*U^6*X^17*d*f^2-2*U^6*X^16*d^2-U^6*X^16*d*f^2-2*U^6*X^16*d*f-U^6*X^16*d-8*U^6*X^16*f-16*U^6*X^16-13*U^6*X^15*f-11*U^6*X^15-U^6*X^14*d^2-2*U^6*X^14*d-7*U^6*X^14*f^2-31*U^6*X^14*f+2*U^6*X^13*d*f-U^6*X^13*d-14*U^6*X^13+2*U^6*X^12*d*f-3*U^6*X^12*d-U^6*X^11*d+11*U^6*X^11*f+2*U^6*X^9*d+U^6*X^8*d+4*U^6*X^8*f-11*U^6*X^8-15*U^6*X^7*f-3*U^6*X^7-U^6*X^6-U^6*X^4-2*U^5*X^20*f+U^5*X^18*f+2*U^5*X^17*d*f-2*U^5*X^17*d-7*U^5*X^17*f-U^5*X^16*d-11*U^5*X^15*d*f-28*U^5*X^15*f-4*U^5*X^14+3*U^5*X^13*d*f-U^5*X^12*d*f-2*U^5*X^12*d-39*U^5*X^12+53*U^5*X^10*f+14*U^5*X^10-2*U^5*X^9-U^5*X^8*d-62*U^5*X^8*f-28*U^5*X^7*f-4*U^5*X^7-6*U^5*X^3+37*U^4*X^14-9*U^4*X^13*d*f-4*U^4*X^13*d+4*U^4*X^13-9*U^4*X^12*d*f-5*U^4*X^11*d+5*U^4*X^9*d+2*U^4*X^8*d+35*U^4*X^8*f+29*U^4*X^8+83*U^4*X^7*f-9*U^4*X^6+9*U^4*X^4+20*U^4*X^3+13*U^3*X^14*f+9*U^3*X^13*d*f+U^3*X^13*d+9*U^3*X^12*d*f-13*U^3*X^12*f-3*U^3*X^9*d+33*U^3*X^9-7*U^3*X^8*d+13*U^3*X^8*f+4*U^3*X^8-35*U^3*X^7*f-29*U^3*X^4-29*U^3*X^3-6*U^2*X^13*f-4*U^2*X^12*d*f+8*U^2*X^11*f-18*U^2*X^11+U^2*X^10*d+U^2*X^10*f+19*U^2*X^10+2*U^2*X^9*f+U^2*X^9+4*U^2*X^8*d+U^2*X^8*f-18*U^2*X^8-5*U^2*X^7*f+U^2*X^7-14*U^2*X^5+15*U^2*X^4+15*U^2*X^3)*two
theorem row_r {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11)) = P^2 + X*Q^2 ∧ X^2*Q = (U^2*(X^10*f+X^6+d*(X^9+X^8))) + (U^3*(X^11+X^10*f+X^5+d*f*(X^12+X^11+X^10)+d*(X^9+X^6))) + (U^3*(d*(X^11+X^8)+f*(X^12+X^11))) + (U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) + (U^2*(X^10*f+X^9*d*f+d*(X^9+X^8+X^7+X^6+X^5))) + (X^4) + (U^3*X^9*f) ∧
    (1+X+X^2+X^4+X^4*f)*(U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) = P'^2 + X*((U^2*(X^10*f+X^9*d*f+d*(X^9+X^8+X^7+X^6+X^5))) + (U*(X^6*f+X^3+X^2)) + (U^2*X^5) + (U^3*X^9*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))) + (U^2*(X^9*f+X^8*d*f+X^7+d*(X^8+X^6+X^5+X^4))))^2 := by
  have o : U^3*(X^9+X^8+X^7+X^5+X^2+d*f*(X^11+X^8)+d*(X^11+X^9+X^7+X^6+X^5+X^4)+f*(X^12+X^11+X^7+X^6)) = (U^2*(X^10*f+X^9*d*f+d*(X^9+X^8+X^7+X^6+X^5))) + (U*(X^6*f+X^3+X^2)) + (U^2*X^5) + (U^3*X^9*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))) + (U^2*(X^9*f+X^8*d*f+X^7+d*(X^8+X^6+X^5+X^4))) := by
    linear_combination (0)*r1 + (0)*r2 + (U^2*X^10*f+U^2*X^9*d*f+U^2*X^9*d-U^2*X^8*d*f-U^2*X^8*d-U^2*X^8*f+U^2*X^7*d+U^2*X^7+U^2*X^6*f+U^2*X^4*d+U^2*X^3-U^2*X^2-U*X^6*f-U*X^3+U*X^2)*hU + (U^3*X^8*d*f+U^3*X^2-U^2*X^9*f-U^2*X^8*d*f-2*U^2*X^8*d-U^2*X^6*d+U^2*X^6*f-U^2*X^5*d-U^2*X^2-U*X^6*f-U*X^3)*two
  refine ⟨U^3*(X^7+X^6+X^4+X^3+d*(X^9+X^6)+f*(X^10+X^8+X^7)), U^3*(X^9+X^8+X^7+X^6+X^4+X^2+d*f*(X^10+X^9+X^8)+d*(X^7+X^4)+f*(X^8+X^7)), U^3*(X^11+X^9+X^8+X^6+d*f*(X^12+X^9)+d*(X^11+X^8+X^7+X^6+X^5)+f*(X^12+X^10)), ?_, ?_, ?_⟩
  · linear_combination (-U^6*X^17*d^2-U^6*X^16-3*U^6*X^15*d^2-U^6*X^15-7*U^6*X^14-U^6*X^13*d^2-11*U^6*X^13-15*U^6*X^12-14*U^6*X^10-14*U^6*X^9-9*U^6*X^7-3*U^6*X^6)*r1 + (-U^6*X^15*f-U^6*X^15-3*U^6*X^14*f-5*U^6*X^12*f-3*U^6*X^12-7*U^6*X^11-3*U^6*X^10*f-U^6*X^10-3*U^6*X^9*f-U^6*X^9-3*U^6*X^8-U^6*X^5)*r2 + (-U^6*X^18*f-U^6*X^18-2*U^6*X^17*f+U^6*X^17+3*U^6*X^16*f-6*U^6*X^15*f-4*U^6*X^15+3*U^6*X^14*f-3*U^6*X^14+6*U^6*X^13-6*U^6*X^12*f-4*U^6*X^12+6*U^6*X^11*f-5*U^6*X^11+9*U^6*X^10-10*U^6*X^8+10*U^6*X^7-2*U^5*X^17*f-9*U^5*X^16*f-9*U^5*X^15*d*f-3*U^5*X^15*d-9*U^5*X^15*f-5*U^5*X^14*d*f-11*U^5*X^14*f-41*U^5*X^13*f-7*U^5*X^12*d*f-7*U^5*X^12*d-23*U^5*X^12*f-9*U^5*X^11*d-7*U^5*X^11*f-5*U^5*X^10*d*f-3*U^5*X^10*d-40*U^5*X^10*f-3*U^5*X^9*d*f+U^5*X^9*d-7*U^5*X^8*d-30*U^5*X^7*f-3*U^5*X^5*d-9*U^4*X^14*f-9*U^4*X^13*d*f-3*U^4*X^13*d+3*U^4*X^12*d+9*U^4*X^11*d*f-41*U^4*X^11*f-9*U^4*X^9*d*f-9*U^4*X^9*d-7*U^4*X^6*d+7*U^4*X^5*d-9*U^3*X^12*f-9*U^3*X^11*d*f-3*U^3*X^11*d+9*U^3*X^11*f+9*U^3*X^10*d*f+9*U^3*X^9*d*f+3*U^3*X^9*d-3*U^3*X^8*d-9*U^3*X^7*d+9*U^3*X^5*d)*hU + (-3*U^7*X^11*f-2*U^7*X^11-5*U^7*X^7-U^6*X^20*d^2*f^2-U^6*X^20*d*f-U^6*X^19*d*f^2-3*U^6*X^19*d*f-U^6*X^19-U^6*X^18*d^2*f^2-U^6*X^18*d^2-2*U^6*X^18*d*f^2-3*U^6*X^18*d*f-3*U^6*X^18-3*U^6*X^17*d^2*f-2*U^6*X^17*d^2-2*U^6*X^17*d*f^2-3*U^6*X^17-U^6*X^16*d*f^2-U^6*X^16*d-9*U^6*X^16-3*U^6*X^15*d^2*f+2*U^6*X^15*d*f-U^6*X^15*d-8*U^6*X^15*f^2-20*U^6*X^15-31*U^6*X^14-3*U^6*X^13*d*f-24*U^6*X^13-6*U^6*X^12*f^2-31*U^6*X^12-U^6*X^11*f-28*U^6*X^11+U^6*X^10*d*f-4*U^6*X^10*f-17*U^6*X^10-U^6*X^9*d-18*U^6*X^9+2*U^6*X^8*d+8*U^6*X^8*f-14*U^6*X^8+8*U^6*X^7*f-4*U^6*X^7+U^6*X^6*d-2*U^6*X^6*f-3*U^6*X^6+U^6*X^5*d-U^6*X^5-U^5*X^17*f+2*U^5*X^14*d*f-U^5*X^14*f-8*U^5*X^12*d*f-5*U^5*X^12*d+9*U^5*X^12*f+17*U^5*X^11*f+2*U^5*X^10*d*f+3*U^5*X^10*d-20*U^5*X^10*f+3*U^5*X^9*d*f+5*U^5*X^9*d-15*U^5*X^7*f-5*U^5*X^5*d+3*U^4*X^12*d-25*U^4*X^11*f-9*U^4*X^10*d*f-9*U^4*X^9*d*f+6*U^4*X^8*d-8*U^4*X^6*d-U^4*X^5*d-4*U^3*X^12*f-4*U^3*X^11*d*f-U^3*X^11*d+5*U^3*X^11*f+5*U^3*X^10*d*f+5*U^3*X^9*d*f+2*U^3*X^9*d-U^3*X^8*d-4*U^3*X^7*d+5*U^3*X^5*d)*two
  · linear_combination (0)*r1 + (0)*r2 + (-U^2*X^9*d*f+U^2*X^8-U^2*X^7*d-U^2*X^6*d+U^2*X^5*d+U^2*X^4+U*X^6-U*X^5-U*X^4+X^4)*hU + (-U^3*X^12*f-U^3*X^11*d-U^3*X^11*f-U^3*X^5*d-U^3*X^5-U^2*X^10*f-U^2*X^9*d*f-U^2*X^9*d-U^2*X^8*d-U^2*X^7*d-U^2*X^6*d+U^2*X^5+U^2*X^4-U*X^5-U*X^4)*two
  · rw [← o]
    linear_combination (-U^6*X^21-U^6*X^20*d^2-3*U^6*X^20-U^6*X^19*d^2-U^6*X^19-3*U^6*X^18-5*U^6*X^16-10*U^6*X^15-U^6*X^14*d^2-U^6*X^13*d^2-12*U^6*X^12-15*U^6*X^11-11*U^6*X^9-3*U^6*X^6+U^3*X^12+U^3*X^11*d+U^3*X^11+U^3*X^10*d+U^3*X^9*d)*r1 + (-U^6*X^19-U^6*X^18*f-5*U^6*X^15*f-7*U^6*X^12*f-7*U^6*X^11-9*U^6*X^10-3*U^6*X^9*f-7*U^6*X^8-5*U^6*X^7-3*U^6*X^6-U^6*X^5)*r2 + (-U^6*X^22-U^6*X^21*f+U^6*X^21+U^6*X^20*f-U^6*X^19-6*U^6*X^18*f+U^6*X^18+6*U^6*X^17*f-U^6*X^16-13*U^6*X^15*f+U^6*X^15+13*U^6*X^14*f-7*U^6*X^14-3*U^6*X^13-16*U^6*X^12*f+10*U^6*X^12+16*U^6*X^11*f-14*U^6*X^11-U^6*X^10+12*U^6*X^9-12*U^6*X^8-4*U^5*X^21*f-5*U^5*X^20*f-3*U^5*X^19*d-9*U^5*X^19*f-11*U^5*X^18*d*f-U^5*X^18*f-11*U^5*X^18-5*U^5*X^17*f-25*U^5*X^16*f+U^5*X^16-21*U^5*X^15*d*f+7*U^5*X^15*f-23*U^5*X^15+3*U^5*X^14-62*U^5*X^13*f-U^5*X^13-15*U^5*X^12*d*f+22*U^5*X^12*f-17*U^5*X^11*d-63*U^5*X^11-7*U^5*X^10*d-112*U^5*X^10*f-7*U^5*X^9*d*f+68*U^5*X^9*f-13*U^5*X^8*d-2*U^5*X^8*f-U^5*X^7*d-106*U^5*X^7*f-3*U^5*X^6*d-7*U^5*X^5*d-5*U^4*X^18*f-3*U^4*X^17*d-11*U^4*X^16*d*f+3*U^4*X^16*d-11*U^4*X^16+11*U^4*X^15*d*f-5*U^4*X^15*f+11*U^4*X^15-3*U^4*X^14*d+U^4*X^14+3*U^4*X^13*d-35*U^4*X^13+37*U^4*X^12-3*U^4*X^11*d-3*U^4*X^11-15*U^4*X^10*d*f+3*U^4*X^10*d+15*U^4*X^9*d*f-17*U^4*X^9*d+7*U^4*X^8*d-U^4*X^5*d-5*U^3*X^16*f-3*U^3*X^15*d+5*U^3*X^15*f-11*U^3*X^14*d*f-11*U^3*X^14+3*U^3*X^13*d+11*U^3*X^12*d*f-11*U^3*X^11*d*f-35*U^3*X^11+11*U^3*X^9*d*f-3*U^3*X^9*d+7*U^3*X^6*d-7*U^3*X^5*d)*hU + (-8*U^7*X^11*f+6*U^7*X^8-2*U^6*X^24*d*f^2-U^6*X^24*d*f-2*U^6*X^23*d^2*f-U^6*X^23*d*f^2-3*U^6*X^23*d*f-U^6*X^23-U^6*X^22*d^2-U^6*X^22*d*f^2-U^6*X^22*d*f-U^6*X^22*d-4*U^6*X^22-U^6*X^21*d^2*f^2-2*U^6*X^21*d^2*f-2*U^6*X^21*d^2-2*U^6*X^21*d*f^2-4*U^6*X^21*d*f-U^6*X^21*f^2-3*U^6*X^21-U^6*X^20*d^2*f^2-4*U^6*X^20*d^2*f-U^6*X^20*d^2-U^6*X^20*d*f^2-U^6*X^20*d-3*U^6*X^19*d^2-2*U^6*X^19*d*f^2-3*U^6*X^19*d+U^6*X^19-3*U^6*X^18*d^2*f-2*U^6*X^18*d^2-U^6*X^18*d*f^2-3*U^6*X^18*d*f-2*U^6*X^18*d-6*U^6*X^18*f^2-3*U^6*X^17*d^2*f-3*U^6*X^17*d^2-6*U^6*X^17*d-5*U^6*X^17*f^2-4*U^6*X^16*d^2-U^6*X^16*d*f^2+4*U^6*X^16*d*f-5*U^6*X^16*d-10*U^6*X^16*f-3*U^6*X^15*d^2*f-U^6*X^15*d*f^2+5*U^6*X^15*d*f-6*U^6*X^15*d-3*U^6*X^14*d^2*f-7*U^6*X^14*d-8*U^6*X^14*f^2-24*U^6*X^14-4*U^6*X^13*d^2+2*U^6*X^13*d*f-19*U^6*X^13*f+2*U^6*X^12*d*f-3*U^6*X^12*f^2+2*U^6*X^12+2*U^6*X^11*d-3*U^6*X^11*f^2-12*U^6*X^11+2*U^6*X^10*d*f-25*U^6*X^10+2*U^6*X^9*d*f-15*U^6*X^9+46*U^6*X^8*f-21*U^6*X^8+49*U^6*X^7*f-8*U^6*X^7+3*U^6*X^6*d-2*U^6*X^6*f-4*U^6*X^6+3*U^6*X^5*d-U^6*X^5-2*U^5*X^21*f-2*U^5*X^19*f+2*U^5*X^18*f-10*U^5*X^16*f-16*U^5*X^15*d*f+6*U^5*X^15*f-31*U^5*X^13*f+11*U^5*X^12*f-17*U^5*X^12-30*U^5*X^11-56*U^5*X^10*f-11*U^5*X^9*d*f+5*U^5*X^9*d+34*U^5*X^9*f-10*U^5*X^8*d-U^5*X^8*f-53*U^5*X^7*f-U^5*X^6*d-3*U^5*X^5*d+3*U^4*X^16*d+11*U^4*X^15*d*f-5*U^4*X^15*f+11*U^4*X^15-3*U^4*X^14*d+6*U^4*X^14+36*U^4*X^12+16*U^4*X^11-13*U^4*X^10*d*f+3*U^4*X^10*d+2*U^4*X^9*d*f-7*U^4*X^9*d+3*U^4*X^5*d-2*U^3*X^16*f+U^3*X^15*d*f-U^3*X^15*d+3*U^3*X^15*f-5*U^3*X^14*d*f+U^3*X^14*f-5*U^3*X^14+2*U^3*X^13*d*f+3*U^3*X^13*d+2*U^3*X^13*f+U^3*X^13+8*U^3*X^12*d*f+2*U^3*X^12*d+2*U^3*X^12*f+U^3*X^12-2*U^3*X^11*d*f+3*U^3*X^11*d+U^3*X^11*f-17*U^3*X^11+2*U^3*X^10*d*f+2*U^3*X^10*d+7*U^3*X^9*d*f+U^3*X^9*d+U^3*X^8*d+U^3*X^7*d+4*U^3*X^6*d-3*U^3*X^5*d)*two
theorem row_n5 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U*(X^6*f+X^3+X^2) = P^2 + X*Q^2 ∧ X^2*Q = (X^4) + (U*X^6) ∧
    (1+X+X^2+X^4+X^4*f)*(U*(X^6*f+X^3+X^2)) = P'^2 + X*((X^4) + (U*X^4) + (U*X^6) + (U*(X^6*f+X^3+X^2)) + (U*(X+f*(X^6+X^5))))^2 := by
  have o : U*(X^5*f+X^5+X^3+X^2+X) = (X^4) + (U*X^4) + (U*X^6) + (U*(X^6*f+X^3+X^2)) + (U*(X+f*(X^6+X^5))) := by
    linear_combination (0)*r1 + (0)*r2 + (-X^4)*hU + (-U*X^6*f+U*X^5-X^4)*two
  refine ⟨U*(X^5*f+X^4+X^3+X), U*(X^3+X^2), U*(X^6+X^4+X^2+X+f*(X^7+X^5)), ?_, ?_, ?_⟩
  · linear_combination (-U^2*X^6)*r1 + (0)*r2 + (-3*U*X^6*f-3*U*X^3+U*X^2)*hU + (-U^2*X^9*f-U^2*X^8+U^2*X^7*f-2*U^2*X^7-2*U^2*X^6+U^2*X^3-U^2*X^2-U*X^6*f-U*X^3+U*X^2)*two
  · linear_combination (0)*r1 + (0)*r2 + (-X^4)*hU + (U*X^5+U*X^4-X^4)*two
  · rw [← o]
    linear_combination (-U^2*X^10-U^2*X^7-U^2*X^6+U*X^6)*r1 + (0)*r2 + (-U*X^10*f-3*U*X^8-7*U*X^7*f+U*X^6*f-7*U*X^5-3*U*X^2)*hU + (-U^2*X^13*f-U^2*X^12*f^2-U^2*X^12-3*U^2*X^11*f-U^2*X^11-2*U^2*X^8-2*U^2*X^6*f+U^2*X^6+U^2*X^5+U^2*X^2+U*X^8*f-U*X^8-2*U*X^7*f+U*X^7+2*U*X^6*f+U*X^6-3*U*X^5+U*X^4+U*X^3-U*X^2)*two
theorem row_n11 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^2*(X^9*f+X^8*d*f+X^7+d*(X^8+X^6+X^5+X^4)) = P^2 + X*Q^2 ∧ X^2*Q = (U*X^4) + (U^2*X^5) + (U^3*X^9*f) ∧
    (1+X+X^2+X^4+X^4*f)*(U^2*(X^9*f+X^8*d*f+X^7+d*(X^8+X^6+X^5+X^4))) = P'^2 + X*((U^2*X^5) + (U^2*(X^9*f+X^8*d*f+X^7+d*(X^8+X^6+X^5+X^4))))^2 := by
  have o : U^2*(X^9*f+X^8*d*f+X^7+X^5+d*(X^8+X^6+X^5+X^4)) = (U^2*X^5) + (U^2*(X^9*f+X^8*d*f+X^7+d*(X^8+X^6+X^5+X^4))) := by
    linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  refine ⟨U^3*(X^9+X^6*f+X^4+X^2+d*f*(X^10+X^9+X^8)+d*(X^8+X^6+X^4)), U^3*(X^7*f+X^6+X^5+X^3+X^2), U^2*(X^8+X^3+X^2+d*f*(X^9+X^8)+d*(X^9+X^8+X^7+X^4)+f*(X^10+X^9+X^8+X^6)), ?_, ?_, ?_⟩
  · linear_combination (-U^6*X^16*d^2-3*U^6*X^14*d^2-3*U^6*X^14-9*U^6*X^13-U^6*X^12*d^2-15*U^6*X^11-13*U^6*X^10-13*U^6*X^9-15*U^6*X^8-9*U^6*X^6-3*U^6*X^5)*r1 + (-3*U^6*X^14*f-U^6*X^14-3*U^6*X^13*f-U^6*X^13-5*U^6*X^12-5*U^6*X^11*f-3*U^6*X^11-3*U^6*X^9*f-U^6*X^9-3*U^6*X^8*f-U^6*X^4)*r2 + (-3*U^6*X^17*f-U^6*X^17+3*U^6*X^15*f-4*U^6*X^15-8*U^6*X^14*f+U^6*X^14+5*U^6*X^13*f+3*U^6*X^13-5*U^6*X^12-8*U^6*X^11*f+2*U^6*X^11+8*U^6*X^10*f+3*U^6*X^10-5*U^6*X^9+4*U^6*X^7-4*U^6*X^6-4*U^5*X^16*f-11*U^5*X^15*f-3*U^5*X^14*d*f-U^5*X^14*d-9*U^5*X^14*f-3*U^5*X^13*d*f-3*U^5*X^13*d-24*U^5*X^13*f-33*U^5*X^13-3*U^5*X^12*d-25*U^5*X^12*f+3*U^5*X^12-7*U^5*X^11*d*f-5*U^5*X^11*d-27*U^5*X^10*f-51*U^5*X^10-3*U^5*X^9*d*f+U^5*X^9*d-43*U^5*X^9*f-7*U^5*X^8*d*f+9*U^5*X^8-47*U^5*X^7-30*U^5*X^6*f-3*U^5*X^4*d-11*U^4*X^13*f-3*U^4*X^12*d*f-U^4*X^12*d-13*U^4*X^11*f-33*U^4*X^11+3*U^4*X^10*d*f-5*U^4*X^9*d+13*U^4*X^9*f+33*U^4*X^9-3*U^4*X^8*d*f+5*U^4*X^8*d+U^4*X^7*d-33*U^4*X^7-U^4*X^5*d+U^4*X^4*d-11*U^3*X^11*f-3*U^3*X^10*d*f-U^3*X^10*d+11*U^3*X^10*f+3*U^3*X^9*d*f+U^3*X^9*d-13*U^3*X^9*f-33*U^3*X^9+3*U^3*X^8*d*f+33*U^3*X^8+33*U^3*X^7+5*U^3*X^6*d-5*U^3*X^4*d-11*U^2*X^9*f-3*U^2*X^8*d*f-U^2*X^8*d-33*U^2*X^7+U^2*X^6*d-U^2*X^5*d+5*U^2*X^4*d)*hU + (-4*U^7*X^10*f+U^7*X^10+2*U^7*X^6-U^6*X^19*d^2*f^2-U^6*X^19*d*f-U^6*X^18*d*f-U^6*X^18-U^6*X^17*d^2*f^2-U^6*X^17*d*f-U^6*X^17*d-2*U^6*X^17-4*U^6*X^16*d^2*f-U^6*X^16*d*f^2-6*U^6*X^16*f^2-6*U^6*X^16-U^6*X^15*d*f^2-4*U^6*X^14*d^2*f-3*U^6*X^14*d^2-U^6*X^14*d*f^2-2*U^6*X^14*d*f-6*U^6*X^13-2*U^6*X^12*d^2-2*U^6*X^12*d*f-U^6*X^12*d-6*U^6*X^11*f^2+2*U^6*X^11-U^6*X^10*d^2-3*U^6*X^10*d+10*U^6*X^10*f+2*U^6*X^9*d*f-U^6*X^9*d+3*U^6*X^9*f+2*U^6*X^8*d*f-2*U^6*X^8*d+5*U^6*X^8+8*U^6*X^7*f+18*U^6*X^7+8*U^6*X^6*f-11*U^6*X^6+U^6*X^5*d-2*U^6*X^5*f-3*U^6*X^5+U^6*X^4*d-U^6*X^4-2*U^5*X^16*f+U^5*X^14*f-U^5*X^13*d-U^5*X^12*d-6*U^5*X^12*f+18*U^5*X^12-5*U^5*X^11*d*f-20*U^5*X^10*f-42*U^5*X^10-28*U^5*X^9*f-2*U^5*X^8*d*f-3*U^5*X^8*d+21*U^5*X^8-7*U^5*X^7-15*U^5*X^6*f-2*U^5*X^4*d+U^4*X^10*f-3*U^4*X^9*d*f-3*U^4*X^9*d+13*U^4*X^9*f-3*U^4*X^8*d*f-33*U^4*X^8-2*U^4*X^7*d-33*U^4*X^7+2*U^4*X^5*d+3*U^4*X^4*d+11*U^3*X^10*f+3*U^3*X^9*d*f+U^3*X^9*d-U^3*X^9*f+3*U^3*X^8*d*f+33*U^3*X^8+33*U^3*X^7-2*U^3*X^5*d-5*U^3*X^4*d-5*U^2*X^9*f-U^2*X^8*d*f-16*U^2*X^7+U^2*X^6*d+3*U^2*X^4*d)*two
  · linear_combination (0)*r1 + (0)*r2 + (U^2*X^6-U^2*X^4+U*X^4)*hU + (U^3*X^5+U^3*X^4-U^2*X^5-U^2*X^4)*two
  · rw [← o]
    linear_combination (-U^4*X^16-3*U^4*X^15-U^4*X^14*d^2-3*U^4*X^14-3*U^4*X^13*d^2-U^4*X^12*d^2-8*U^4*X^12-19*U^4*X^10-19*U^4*X^9-18*U^4*X^8-13*U^4*X^7-3*U^4*X^5+U^2*X^9+U^2*X^8*d)*r1 + (-U^4*X^14-3*U^4*X^13-5*U^4*X^12*f-7*U^4*X^10*f-9*U^4*X^9-3*U^4*X^8*f-5*U^4*X^8-5*U^4*X^7-U^4*X^5-U^4*X^4)*r2 + (-U^4*X^17-2*U^4*X^16-5*U^4*X^15*f+3*U^4*X^15+5*U^4*X^14*f-U^4*X^14-7*U^4*X^13*f+2*U^4*X^12*f-8*U^4*X^12+2*U^4*X^11*f+3*U^4*X^11-4*U^4*X^10*f-3*U^4*X^9+2*U^4*X^8-2*U^4*X^6-4*U^3*X^16*f-9*U^3*X^15*f-5*U^3*X^14*d-9*U^3*X^14*f-U^3*X^13*d-13*U^3*X^12*d*f-19*U^3*X^12*f-19*U^3*X^12-31*U^3*X^11*f-3*U^3*X^11-3*U^3*X^10*d*f-24*U^3*X^10*f-15*U^3*X^9*d-38*U^3*X^9*f-11*U^3*X^8*d*f-5*U^3*X^8*d-U^3*X^7*d-36*U^3*X^7*f-83*U^3*X^7-8*U^3*X^6*f-7*U^3*X^5*d+3*U^3*X^4*d-9*U^2*X^13*f-5*U^2*X^12*d+9*U^2*X^11*f-13*U^2*X^10*d*f+5*U^2*X^10*d-19*U^2*X^10+13*U^2*X^9*d*f-5*U^2*X^9*d-3*U^2*X^8*d*f+19*U^2*X^8-19*U^2*X^7-5*U^2*X^6*d+5*U^2*X^4*d)*hU + (-U^5*X^15+U^5*X^11*f+2*U^5*X^10*f+U^5*X^7+U^5*X^6-U^4*X^19*d*f^2-U^4*X^19*d*f-U^4*X^18*d^2*f-3*U^4*X^18*d*f^2-3*U^4*X^18*d*f-U^4*X^18-3*U^4*X^17*d^2*f-2*U^4*X^17*d*f^2-4*U^4*X^17*d*f-U^4*X^17*d-U^4*X^17*f^2-5*U^4*X^17-2*U^4*X^16*d^2-U^4*X^16*d*f^2-5*U^4*X^16*d*f-9*U^4*X^16-4*U^4*X^15*d^2*f-4*U^4*X^15*d^2-U^4*X^15*d*f^2-3*U^4*X^15*d*f-6*U^4*X^15*f^2-6*U^4*X^15*f-6*U^4*X^15-4*U^4*X^14*d^2-U^4*X^14*d*f^2-U^4*X^14*d-4*U^4*X^13*d^2*f+2*U^4*X^13*d*f-2*U^4*X^13*d-4*U^4*X^12*d-18*U^4*X^12-4*U^4*X^11*d*f-34*U^4*X^11-U^4*X^10*d^2-3*U^4*X^10*f^2-21*U^4*X^10*f-48*U^4*X^10+4*U^4*X^9*d*f+4*U^4*X^8*d*f-2*U^4*X^8*d+18*U^4*X^8+12*U^4*X^7*f+29*U^4*X^7+U^4*X^6*f-5*U^4*X^6+U^4*X^5*d-2*U^4*X^5*f-4*U^4*X^5-2*U^4*X^4*d-U^4*X^4-2*U^3*X^16*f+2*U^3*X^13*d-14*U^3*X^12*f-20*U^3*X^11*f+8*U^3*X^11-12*U^3*X^10*f-5*U^3*X^9*d*f-5*U^3*X^9*d-19*U^3*X^9*f-4*U^3*X^8*d*f+2*U^3*X^7*d-18*U^3*X^7*f-32*U^3*X^7-4*U^3*X^6*f-6*U^3*X^5*d-U^3*X^4*d-4*U^2*X^13*f+U^2*X^12*d*f-2*U^2*X^12*d+6*U^2*X^11*f+U^2*X^11-5*U^2*X^10*d*f+4*U^2*X^10*d+U^2*X^10*f-9*U^2*X^10+8*U^2*X^9*d*f-U^2*X^9*d+U^2*X^9*f+U^2*X^9+2*U^2*X^8*d+10*U^2*X^8+U^2*X^7*d-9*U^2*X^7-U^2*X^6*d+U^2*X^5*d+3*U^2*X^4*d)*two
theorem row_s {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^2*(X^10*f+X^9*d*f+d*(X^9+X^8+X^7+X^6+X^5)) = P^2 + X*Q^2 ∧ X^2*Q = (U^3*(X^11+X^10*f+X^5+d*f*(X^12+X^11+X^10)+d*(X^9+X^6))) + (U*X^4) + (U*X^6) + (U^2*X^5) + (U^3*X^9*f) ∧
    (1+X+X^2+X^4+X^4*f)*(U^2*(X^10*f+X^9*d*f+d*(X^9+X^8+X^7+X^6+X^5))) = P'^2 + X*((U^2*(X^10*f+X^6+d*(X^9+X^8))) + (U^3*(d*(X^11+X^8)+f*(X^12+X^11))) + (U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) + (X^4) + (U*X^4) + (U*X^6) + (U*(X^6*f+X^3+X^2)) + (U^3*X^9*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))) + (U^2*(X^9*f+X^8*d*f+X^7+d*(X^8+X^6+X^5+X^4))))^2 := by
  have o : U^3*(X^5+X^2+d*f*(X^11+X^8)+d*(X^11+X^9+X^7+X^6+X^5+X^4)+f*(X^12+X^11+X^7+X^6)) = (U^2*(X^10*f+X^6+d*(X^9+X^8))) + (U^3*(d*(X^11+X^8)+f*(X^12+X^11))) + (U^3*(d*f*(X^11+X^10+X^9)+d*(X^11+X^9+X^8+X^7+X^5)+f*(X^12+X^11))) + (X^4) + (U*X^4) + (U*X^6) + (U*(X^6*f+X^3+X^2)) + (U^3*X^9*f) + (U^2*(X^8*d+X^3+f*(X^9+X^7))) + (U^2*(X^9*f+X^8*d*f+X^7+d*(X^8+X^6+X^5+X^4))) := by
    linear_combination (0)*r1 + (0)*r2 + (-U^2*X^10*f-U^2*X^9*d-U^2*X^8*d*f+U^2*X^8*d+U^2*X^8*f-3*U^2*X^6*d-U^2*X^6*f+3*U^2*X^5*d+U^2*X^4*d+U^2*X^3-U^2*X^2+U*X^6*f-U*X^5+U*X^3-U*X^2-X^4)*hU + (-U^3*X^9*f+U^3*X^8*d*f+U^3*X^7*f+U^3*X^6*f-2*U^3*X^5*d+U^3*X^2-U^2*X^10*f-U^2*X^9*d-U^2*X^9*f-U^2*X^8*d*f-U^2*X^8*d-U^2*X^7*f-2*U^2*X^6*d-U^2*X^6*f+U^2*X^5*d-U*X^2-X^4)*two
  refine ⟨U^3*(X^8+X^7+X^6+X^5+X^4+X^3+d*(X^9+X^6)+f*(X^10+X^9)), U^3*(X^9+X^8+X^5+X^4+X^2+d*f*(X^10+X^9+X^8)+d*(X^7+X^4)+f*(X^8+X^7)), U^3*(X^11+X^10+X^8+X^6+X^5+d*f*(X^12+X^9)+d*(X^11+X^8+X^7+X^6+X^5)+f*(X^12+X^11+X^9)), ?_, ?_, ?_⟩
  · linear_combination (-U^6*X^17*d^2-U^6*X^16-3*U^6*X^15*d^2-3*U^6*X^15-6*U^6*X^14-U^6*X^13*d^2-9*U^6*X^13-14*U^6*X^12-13*U^6*X^10-14*U^6*X^9-9*U^6*X^7-3*U^6*X^6)*r1 + (-U^6*X^15*f-U^6*X^15-3*U^6*X^14*f-5*U^6*X^12*f-3*U^6*X^12-7*U^6*X^11-3*U^6*X^10*f-U^6*X^10-3*U^6*X^9*f-U^6*X^9-3*U^6*X^8-U^6*X^5)*r2 + (-U^6*X^18*f-U^6*X^18-2*U^6*X^17*f+U^6*X^17+3*U^6*X^16*f-6*U^6*X^15*f-4*U^6*X^15+3*U^6*X^14*f-3*U^6*X^14+6*U^6*X^13-6*U^6*X^12*f-4*U^6*X^12+6*U^6*X^11*f-5*U^6*X^11+9*U^6*X^10-10*U^6*X^8+10*U^6*X^7-2*U^5*X^17*f-11*U^5*X^16*f-3*U^5*X^15*d*f-5*U^5*X^15*d-11*U^5*X^15*f-7*U^5*X^14*d*f-8*U^5*X^14*f-39*U^5*X^13*f-5*U^5*X^12*d*f-9*U^5*X^12*d-22*U^5*X^12*f-9*U^5*X^11*d-9*U^5*X^11*f-7*U^5*X^10*d*f+U^5*X^10*d-37*U^5*X^10*f-U^5*X^9*d*f-3*U^5*X^9*d-9*U^5*X^8*d-30*U^5*X^7*f-3*U^5*X^5*d-11*U^4*X^14*f-3*U^4*X^13*d*f-5*U^4*X^13*d+5*U^4*X^12*d+3*U^4*X^12*f+3*U^4*X^11*d*f-25*U^4*X^10*f-3*U^4*X^9*d*f-9*U^4*X^9*d-9*U^4*X^6*d+9*U^4*X^5*d-11*U^3*X^12*f-3*U^3*X^11*d*f-5*U^3*X^11*d+11*U^3*X^11*f+3*U^3*X^10*d*f+3*U^3*X^10*f+3*U^3*X^9*d*f+5*U^3*X^9*d-5*U^3*X^8*d-9*U^3*X^7*d+9*U^3*X^5*d-11*U^2*X^10*f-3*U^2*X^9*d*f-5*U^2*X^9*d+5*U^2*X^8*d+5*U^2*X^7*d-15*U^2*X^6*d+U^2*X^5*d)*hU + (-3*U^7*X^11*f-2*U^7*X^11-5*U^7*X^7-U^6*X^20*d^2*f^2-U^6*X^20*d*f-U^6*X^19*d*f^2-3*U^6*X^19*d*f-U^6*X^19-U^6*X^18*d^2*f^2-U^6*X^18*d^2-2*U^6*X^18*d*f^2-3*U^6*X^18*d*f-3*U^6*X^18-3*U^6*X^17*d^2*f-2*U^6*X^17*d^2-2*U^6*X^17*d*f^2-3*U^6*X^17-U^6*X^16*d*f^2-8*U^6*X^16-3*U^6*X^15*d^2*f-U^6*X^15*d*f+U^6*X^15*d-7*U^6*X^15*f^2-20*U^6*X^15-30*U^6*X^14-3*U^6*X^13*d*f-23*U^6*X^13-6*U^6*X^12*f^2-31*U^6*X^12+U^6*X^11*f-29*U^6*X^11+U^6*X^10*d*f-4*U^6*X^10*f-17*U^6*X^10-U^6*X^9*d*f+2*U^6*X^9*d-18*U^6*X^9+3*U^6*X^8*d+8*U^6*X^8*f-16*U^6*X^8+8*U^6*X^7*f-4*U^6*X^7+U^6*X^6*d-2*U^6*X^6*f-3*U^6*X^6+U^6*X^5*d-U^6*X^5-U^5*X^17*f-2*U^5*X^14*d*f-21*U^5*X^13*f-4*U^5*X^12*d*f-7*U^5*X^12*d+8*U^5*X^11*f-2*U^5*X^10*d*f+5*U^5*X^10*d-6*U^5*X^10*f+U^5*X^9*d*f+3*U^5*X^9*d-15*U^5*X^7*f-6*U^5*X^5*d+5*U^4*X^12*d-7*U^4*X^11*f-3*U^4*X^10*d*f-14*U^4*X^10*f-3*U^4*X^9*d*f+7*U^4*X^8*d-9*U^4*X^6*d+11*U^3*X^11*f+3*U^3*X^10*d*f+7*U^3*X^10*f+3*U^3*X^9*d*f+7*U^3*X^6*d+4*U^3*X^5*d-5*U^2*X^10*f-U^2*X^9*d*f-2*U^2*X^9*d+3*U^2*X^8*d+3*U^2*X^7*d-7*U^2*X^6*d+U^2*X^5*d)*two
  · linear_combination (0)*r1 + (0)*r2 + (U^2*X^8-U^2*X^7+U^2*X^4+U*X^6-U*X^4)*hU + (U^3*X^7-U^3*X^5-U^2*X^7+U^2*X^4-U*X^4)*two
  · rw [← o]
    linear_combination (-U^6*X^21-U^6*X^20*d^2-3*U^6*X^20-U^6*X^19*d^2-3*U^6*X^19-2*U^6*X^18-10*U^6*X^15-U^6*X^14*d^2-13*U^6*X^14-U^6*X^13*d^2-12*U^6*X^12-15*U^6*X^11-11*U^6*X^9-3*U^6*X^6+U^2*X^10+U^2*X^9*d)*r1 + (-U^6*X^19-U^6*X^18*f-5*U^6*X^15*f-7*U^6*X^12*f-7*U^6*X^11-9*U^6*X^10-3*U^6*X^9*f-7*U^6*X^8-5*U^6*X^7-3*U^6*X^6-U^6*X^5)*r2 + (-U^6*X^22-U^6*X^21*f+U^6*X^21+U^6*X^20*f-U^6*X^19-6*U^6*X^18*f+U^6*X^18+6*U^6*X^17*f-U^6*X^16-13*U^6*X^15*f+U^6*X^15+13*U^6*X^14*f-7*U^6*X^14-3*U^6*X^13-16*U^6*X^12*f+10*U^6*X^12+16*U^6*X^11*f-14*U^6*X^11-U^6*X^10+12*U^6*X^9-12*U^6*X^8-4*U^5*X^21*f-7*U^5*X^20*f-3*U^5*X^19*d-3*U^5*X^19*f-11*U^5*X^18*d*f-11*U^5*X^18-13*U^5*X^17*f-23*U^5*X^15*d*f-9*U^5*X^15*f-33*U^5*X^14*f-29*U^5*X^14-24*U^5*X^13*f-19*U^5*X^12*d*f+4*U^5*X^12*f-15*U^5*X^11*d-9*U^5*X^10*d-94*U^5*X^10*f-57*U^5*X^10-7*U^5*X^9*d*f+50*U^5*X^9*f-13*U^5*X^8*d-2*U^5*X^8*f-U^5*X^7*d-88*U^5*X^7*f-3*U^5*X^6*d-7*U^5*X^5*d-7*U^4*X^18*f-3*U^4*X^17*d-11*U^4*X^16*d*f+3*U^4*X^16*d+7*U^4*X^16*f-11*U^4*X^16+11*U^4*X^15*d*f+11*U^4*X^15-3*U^4*X^14*d-7*U^4*X^14*f+3*U^4*X^13*d-11*U^4*X^13-3*U^4*X^11*d+11*U^4*X^11-19*U^4*X^10*d*f+3*U^4*X^10*d-11*U^4*X^10+19*U^4*X^9*d*f-15*U^4*X^9*d+3*U^4*X^8*d-U^4*X^5*d-7*U^3*X^16*f-3*U^3*X^15*d+7*U^3*X^15*f-11*U^3*X^14*d*f+7*U^3*X^14*f-11*U^3*X^14+3*U^3*X^13*d+11*U^3*X^12*d*f+11*U^3*X^12-11*U^3*X^11*d*f-11*U^3*X^10+11*U^3*X^9*d*f-3*U^3*X^9*d+3*U^3*X^6*d-3*U^3*X^5*d-7*U^2*X^14*f-3*U^2*X^13*d-11*U^2*X^12*d*f+3*U^2*X^12*d-11*U^2*X^12+11*U^2*X^11*d*f+3*U^2*X^11*d+11*U^2*X^11+11*U^2*X^10*d*f+11*U^2*X^10-33*U^2*X^9*d*f-3*U^2*X^9*d+3*U^2*X^8*d-3*U^2*X^7*d+3*U^2*X^5*d)*hU + (-8*U^7*X^11*f+6*U^7*X^8-2*U^6*X^24*d*f^2-U^6*X^24*d*f-2*U^6*X^23*d^2*f-2*U^6*X^23*d*f^2-3*U^6*X^23*d*f-U^6*X^23-U^6*X^22*d^2-3*U^6*X^22*d*f-U^6*X^22*d-4*U^6*X^22-U^6*X^21*d^2*f^2-2*U^6*X^21*d^2*f-2*U^6*X^21*d^2-3*U^6*X^21*d*f^2-U^6*X^21*d*f-2*U^6*X^21*f^2-5*U^6*X^21-U^6*X^20*d^2*f^2-4*U^6*X^20*d^2*f-U^6*X^20*d^2-2*U^6*X^20*d*f^2+U^6*X^20*d-3*U^6*X^20*f^2-2*U^6*X^20*f-3*U^6*X^19*d^2-U^6*X^19*d*f^2-U^6*X^19*d*f-U^6*X^19*d+U^6*X^19-3*U^6*X^18*d^2*f-2*U^6*X^18*d^2-2*U^6*X^18*d*f^2-U^6*X^18*d*f-2*U^6*X^18*d-5*U^6*X^18*f+4*U^6*X^18-3*U^6*X^17*d^2*f-3*U^6*X^17*d^2-4*U^6*X^17*d-5*U^6*X^17*f^2-6*U^6*X^17-4*U^6*X^16*d^2-U^6*X^16*d*f^2+5*U^6*X^16*d*f-4*U^6*X^16*d-3*U^6*X^15*d^2*f-U^6*X^15*d*f^2+6*U^6*X^15*d*f-3*U^6*X^15*d-U^6*X^15-3*U^6*X^14*d^2*f-3*U^6*X^14*d-8*U^6*X^14*f^2-14*U^6*X^14-4*U^6*X^13*d^2+4*U^6*X^13*d*f-29*U^6*X^13*f-32*U^6*X^13+4*U^6*X^12*d*f-3*U^6*X^12*f^2+U^6*X^11*d-3*U^6*X^11*f^2-15*U^6*X^11+2*U^6*X^10*d*f+4*U^6*X^10+2*U^6*X^9*d*f-15*U^6*X^9+37*U^6*X^8*f-21*U^6*X^8+40*U^6*X^7*f-8*U^6*X^7+3*U^6*X^6*d-2*U^6*X^6*f-4*U^6*X^6+3*U^6*X^5*d-U^6*X^5-2*U^5*X^21*f+2*U^5*X^19*f-10*U^5*X^17*f-17*U^5*X^15*d*f-U^5*X^15*f-13*U^5*X^14*f-9*U^5*X^14-12*U^5*X^13*f+2*U^5*X^12*f-47*U^5*X^10*f-23*U^5*X^10-13*U^5*X^9*d*f+6*U^5*X^9*d+25*U^5*X^9*f-8*U^5*X^8*d-U^5*X^8*f-44*U^5*X^7*f-U^5*X^6*d-3*U^5*X^5*d+3*U^4*X^16*d+11*U^4*X^15*d*f-7*U^4*X^15*f+11*U^4*X^15-3*U^4*X^14*d-7*U^4*X^14*f-11*U^4*X^13+11*U^4*X^11-15*U^4*X^10*d*f+3*U^4*X^10*d+4*U^4*X^9*d*f-6*U^4*X^9*d+U^4*X^5*d+7*U^3*X^15*f+7*U^3*X^14*f-3*U^3*X^12*d-11*U^3*X^11+11*U^3*X^10*d*f-11*U^3*X^10+22*U^3*X^9*d*f-3*U^3*X^5*d-3*U^2*X^14*f+U^2*X^13*d*f-U^2*X^13*d-5*U^2*X^12*d*f+2*U^2*X^12*d+U^2*X^12*f-5*U^2*X^12+7*U^2*X^11*d*f+3*U^2*X^11*d+U^2*X^11*f+6*U^2*X^11+7*U^2*X^10*d*f+2*U^2*X^10*d+U^2*X^10*f+6*U^2*X^10-15*U^2*X^9*d*f+U^2*X^9*d+3*U^2*X^8*d+U^2*X^6*d+2*U^2*X^5*d)*two
theorem row_n6 {R : Type*} [CommRing R] (X U f d : R) (two : (2:R)=0) (hU : U*(1+X+X^2)=1)
  (r1 : X^4*f^2 = (1+X+X^2)*f+(1+X+X^2)) (r2 : X^4*d^2 = (1+X+X^2)*d+(1+X)+X*(1+X)*(1+X+X^2)*(f+1)+X^5*U) :
  ∃ P Q P' : R, U^2*X^5 = P^2 + X*Q^2 ∧ X^2*Q = (U*X^4) ∧
    (1+X+X^2+X^4+X^4*f)*(U^2*X^5) = P'^2 + X*((U*(X^6*f+X^3+X^2)) + (U^2*X^8*f))^2 := by
  have o : U^2*(X^5+X^2+f*(X^7+X^6)) = (U*(X^6*f+X^3+X^2)) + (U^2*X^8*f) := by
    linear_combination (0)*r1 + (0)*r2 + (-U*X^6*f+U*X^3-U*X^2)*hU + (U^2*X^7*f+U^2*X^6*f+U^2*X^2-U*X^6*f-U*X^2)*two
  refine ⟨0, U*X^2, U^2*(X^7*f+X^5+X^4+X^3), ?_, ?_, ?_⟩
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · linear_combination (0)*r1 + (0)*r2 + (0)*hU + (0)*two
  · rw [← o]
    linear_combination (-U^4*X^11-3*U^4*X^10-U^4*X^9)*r1 + (0)*r2 + (-3*U^3*X^11*f-U^3*X^11-5*U^3*X^10*f-3*U^3*X^10+U^3*X^9*f-3*U^3*X^7+U^3*X^5-3*U^2*X^9*f-U^2*X^9+U^2*X^7-U^2*X^6-3*U^2*X^5)*hU + (-U^4*X^11-2*U^4*X^10*f-U^4*X^10-2*U^4*X^9*f-U^4*X^8-U^4*X^6-U^4*X^5-U^3*X^10*f-U^3*X^10+2*U^3*X^9*f+2*U^3*X^6+2*U^3*X^5-U^2*X^9*f+U^2*X^7-U^2*X^5)*two
theorem stern_table_rule (Fe Fh Fp Fq Fr Fs Fn1 Fn2 Fn3 Fn4 Fn5 Fn6 Fn7 Fn8 Fn9 Fn10 Fn11 : ℕ → ZMod 2)
  (Ee : ∀ m, Fe (2*m) = Fe m) (Oe : ∀ m, Fe (2*m+1) = Fe m + Fn2 m + Fn6 m + Fn9 m + Fn10 m) (Ze : Fe 0 = 0)
  (Eh : ∀ m, Fh (2*m) = Fe m + Fh m + Fn3 m + Fn8 m) (Oh : ∀ m, Fh (2*m+1) = Fp m + Fn2 m + Fn3 m + Fn10 m) (Zh : Fh 0 = 0)
  (Ep : ∀ m, Fp (2*m) = Fq m + Fn1 m + Fn8 m) (Op : ∀ m, Fp (2*m+1) = Fr m + Fn1 m + Fn3 m + Fn5 m + Fn6 m + Fn8 m + Fn9 m + Fn10 m) (Zp : Fp 0 = 0)
  (Eq : ∀ m, Fq (2*m) = Fe m + Fq m + Fr m + Fs m + Fn1 m + Fn2 m + Fn6 m + Fn8 m) (Oq : ∀ m, Fq (2*m+1) = Fe m + Fh m + Fp m + Fq m + Fr m + Fs m + Fn1 m + Fn2 m + Fn6 m) (Zq : Fq 0 = 0)
  (Er : ∀ m, Fr (2*m) = Fh m + Fp m + Fq m + Fr m + Fs m + Fn1 m + Fn9 m) (Or : ∀ m, Fr (2*m+1) = Fs m + Fn5 m + Fn6 m + Fn9 m + Fn10 m + Fn11 m) (Zr : Fr 0 = 0)
  (Es : ∀ m, Fs (2*m) = Fp m + Fn2 m + Fn3 m + Fn6 m + Fn9 m) (Os : ∀ m, Fs (2*m+1) = Fh m + Fq m + Fr m + Fn1 m + Fn2 m + Fn3 m + Fn5 m + Fn9 m + Fn10 m + Fn11 m) (Zs : Fs 0 = 0)
  (En1 : ∀ m, Fn1 (2*m) = 0) (On1 : ∀ m, Fn1 (2*m+1) = Fn2 m + Fn5 m) (Zn1 : Fn1 0 = 0)
  (En2 : ∀ m, Fn2 (2*m) = Fn2 m) (On2 : ∀ m, Fn2 (2*m+1) = 0) (Zn2 : Fn2 0 = 0)
  (En3 : ∀ m, Fn3 (2*m) = Fn1 m + Fn2 m + Fn3 m) (On3 : ∀ m, Fn3 (2*m+1) = 0) (Zn3 : Fn3 0 = 0)
  (En4 : ∀ m, Fn4 (2*m) = Fn2 m + Fn5 m) (On4 : ∀ m, Fn4 (2*m+1) = Fn2 m + Fn5 m) (Zn4 : Fn4 0 = 0)
  (En5 : ∀ m, Fn5 (2*m) = Fn1 m + Fn3 m) (On5 : ∀ m, Fn5 (2*m+1) = Fn1 m + Fn2 m + Fn3 m + Fn5 m + Fn7 m) (Zn5 : Fn5 0 = 0)
  (En6 : ∀ m, Fn6 (2*m) = Fn2 m) (On6 : ∀ m, Fn6 (2*m+1) = Fn5 m + Fn8 m) (Zn6 : Fn6 0 = 0)
  (En7 : ∀ m, Fn7 (2*m) = Fn2 m + Fn5 m) (On7 : ∀ m, Fn7 (2*m+1) = Fn2 m + Fn4 m + Fn5 m + Fn7 m) (Zn7 : Fn7 0 = 0)
  (En8 : ∀ m, Fn8 (2*m) = Fn8 m) (On8 : ∀ m, Fn8 (2*m+1) = Fn2 m + Fn8 m) (Zn8 : Fn8 0 = 0)
  (En9 : ∀ m, Fn9 (2*m) = Fn1 m + Fn2 m + Fn3 m + Fn6 m + Fn8 m) (On9 : ∀ m, Fn9 (2*m+1) = Fn1 m + Fn3 m + Fn6 m + Fn8 m) (Zn9 : Fn9 0 = 0)
  (En10 : ∀ m, Fn10 (2*m) = Fn1 m + Fn3 m + Fn8 m + Fn10 m) (On10 : ∀ m, Fn10 (2*m+1) = Fn1 m + Fn3 m + Fn5 m + Fn6 m + Fn7 m + Fn8 m + Fn9 m) (Zn10 : Fn10 0 = 1)
  (En11 : ∀ m, Fn11 (2*m) = Fn2 m + Fn6 m + Fn9 m) (On11 : ∀ m, Fn11 (2*m+1) = Fn6 m + Fn11 m) (Zn11 : Fn11 0 = 0)
  : Fh 1 = 1 ∧ (∀ k, 1 ≤ k → Fh (2*k) = Fh k + 1) ∧
    (∀ k, 1 ≤ k → Fh (16*k+1) = Fh (k)) ∧
    (∀ k, Fh (16*k+9) = Fh (2*k+1)) ∧
    (∀ k, Fh (16*k+3) = Fh (4*k+1)) ∧
    (∀ k, Fh (16*k+11) = Fh (4*k+3) + 1) ∧
    (∀ k, Fh (16*k+5) = Fh (4*k+1) + 1) ∧
    (∀ k, Fh (16*k+13) = Fh (4*k+3)) ∧
    (∀ k, Fh (16*k+7) = Fh (2*k+1)) ∧
    (∀ k, Fh (32*k+15) = Fh (2*k+1)) ∧
    (∀ k, Fh (32*k+31) = Fh (16*k+15) + 1) := by
  have ch : ∀ x : ZMod 2, x + x = 0 := by decide
  have V : ∀ k, 1 ≤ k → Fn1 k = 0 ∧ Fn2 k = 0 ∧ Fn3 k = 0 ∧ Fn4 k = 0 ∧ Fn5 k = 0 ∧ Fn6 k = 0 ∧ Fn7 k = 0 ∧ Fn8 k = 0 ∧ Fn9 k = 0 ∧ Fn10 k = 0 ∧ Fn11 k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih m (by omega) (by omega)
        simp only [En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, add_zero, and_self]
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp only [On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
          decide
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih m (by omega) hm
          simp only [On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, add_zero, and_self]
  have Vn1 : ∀ k, 1 ≤ k → Fn1 k = 0 := fun k hk => (V k hk).1
  have Vn2 : ∀ k, 1 ≤ k → Fn2 k = 0 := fun k hk => (V k hk).2.1
  have Vn3 : ∀ k, 1 ≤ k → Fn3 k = 0 := fun k hk => (V k hk).2.2.1
  have Vn4 : ∀ k, 1 ≤ k → Fn4 k = 0 := fun k hk => (V k hk).2.2.2.1
  have Vn5 : ∀ k, 1 ≤ k → Fn5 k = 0 := fun k hk => (V k hk).2.2.2.2.1
  have Vn6 : ∀ k, 1 ≤ k → Fn6 k = 0 := fun k hk => (V k hk).2.2.2.2.2.1
  have Vn7 : ∀ k, 1 ≤ k → Fn7 k = 0 := fun k hk => (V k hk).2.2.2.2.2.2.1
  have Vn8 : ∀ k, 1 ≤ k → Fn8 k = 0 := fun k hk => (V k hk).2.2.2.2.2.2.2.1
  have Vn9 : ∀ k, 1 ≤ k → Fn9 k = 0 := fun k hk => (V k hk).2.2.2.2.2.2.2.2.1
  have Vn10 : ∀ k, 1 ≤ k → Fn10 k = 0 := fun k hk => (V k hk).2.2.2.2.2.2.2.2.2.1
  have Vn11 : ∀ k, 1 ≤ k → Fn11 k = 0 := fun k hk => (V k hk).2.2.2.2.2.2.2.2.2.2
  have e1 : ∀ k, 1 ≤ k → Fe k = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [Ee]; exact ih m (by omega) (by omega)
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp only [Oe, Ze, Zn2, Zn6, Zn9, Zn10]; decide
        · simp only [Oe, ih m (by omega) hm, Vn2 m hm, Vn6 m hm, Vn9 m hm, Vn10 m hm, add_zero]
  have eh : ∀ m, 1 ≤ m → Fh (2*m) = 1 + Fh m := by
    intro m hm
    simp only [Eh, e1 m hm, Vn3 m hm, Vn8 m hm, add_zero]
  have oh : ∀ m, 1 ≤ m → Fh (2*m+1) = Fp m := by
    intro m hm
    simp only [Oh, Vn2 m hm, Vn3 m hm, Vn10 m hm, add_zero]
  have ep : ∀ m, 1 ≤ m → Fp (2*m) = Fq m := by
    intro m hm
    simp only [Ep, Vn1 m hm, Vn8 m hm, add_zero]
  have op : ∀ m, 1 ≤ m → Fp (2*m+1) = Fr m := by
    intro m hm
    simp only [Op, Vn1 m hm, Vn3 m hm, Vn5 m hm, Vn6 m hm, Vn8 m hm, Vn9 m hm, Vn10 m hm, add_zero]
  have eq : ∀ m, 1 ≤ m → Fq (2*m) = 1 + Fq m + Fr m + Fs m := by
    intro m hm
    simp only [Eq, e1 m hm, Vn1 m hm, Vn2 m hm, Vn6 m hm, Vn8 m hm, add_zero]
  have oq : ∀ m, 1 ≤ m → Fq (2*m+1) = 1 + Fh m + Fp m + Fq m + Fr m + Fs m := by
    intro m hm
    simp only [Oq, e1 m hm, Vn1 m hm, Vn2 m hm, Vn6 m hm, add_zero]
  have er : ∀ m, 1 ≤ m → Fr (2*m) = Fh m + Fp m + Fq m + Fr m + Fs m := by
    intro m hm
    simp only [Er, Vn1 m hm, Vn9 m hm, add_zero]
  have or : ∀ m, 1 ≤ m → Fr (2*m+1) = Fs m := by
    intro m hm
    simp only [Or, Vn5 m hm, Vn6 m hm, Vn9 m hm, Vn10 m hm, Vn11 m hm, add_zero]
  have es : ∀ m, 1 ≤ m → Fs (2*m) = Fp m := by
    intro m hm
    simp only [Es, Vn2 m hm, Vn3 m hm, Vn6 m hm, Vn9 m hm, add_zero]
  have os : ∀ m, 1 ≤ m → Fs (2*m+1) = Fh m + Fq m + Fr m := by
    intro m hm
    simp only [Os, Vn1 m hm, Vn2 m hm, Vn3 m hm, Vn5 m hm, Vn9 m hm, Vn10 m hm, Vn11 m hm, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Oh 0
    rw [show 2*0+1 = 1 from rfl] at this
    rw [this]; simp only [Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]; decide
  · intro k hk; rw [eh k hk, add_comm]
  · intro k hk
    rw [show 16*k+1 = 2*(2*(2*(2*(k))))+1 by ring]
    have g0 : 1 ≤ k := by omega
    have g1 : 1 ≤ 2*(k) := by omega
    have g2 : 1 ≤ 2*(2*(k)) := by omega
    have g3 : 1 ≤ 2*(2*(2*(k))) := by omega
    simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3]
    all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)
  · intro k 
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have z1 : ∀ F : ℕ → ZMod 2, F 0 = F 0 := fun _ => rfl
      rw [show 16*0+9 = 2*(2*(2*(2*(0)+1)))+1 from rfl, show 2*0+1 = 2*(0)+1 from rfl]
      simp only [Ee, Eh, Ep, Eq, Er, Es, En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, Oe, Oh, Op, Oq, Or, Os, On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
      decide
    · rw [show 16*k+9 = 2*(2*(2*(2*(k)+1)))+1 by ring, show 2*k+1 = 2*(k)+1 by ring]
      have g0 : 1 ≤ k := by omega
      have g1 : 1 ≤ 2*(k)+1 := by omega
      have g2 : 1 ≤ 2*(2*(k)+1) := by omega
      have g3 : 1 ≤ 2*(2*(2*(k)+1)) := by omega
      simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3]
      all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)
  · intro k 
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have z1 : ∀ F : ℕ → ZMod 2, F 0 = F 0 := fun _ => rfl
      rw [show 16*0+3 = 2*(2*(2*(2*(0)))+1)+1 from rfl, show 4*0+1 = 2*(2*(0))+1 from rfl]
      simp only [Ee, Eh, Ep, Eq, Er, Es, En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, Oe, Oh, Op, Oq, Or, Os, On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
      decide
    · rw [show 16*k+3 = 2*(2*(2*(2*(k)))+1)+1 by ring, show 4*k+1 = 2*(2*(k))+1 by ring]
      have g0 : 1 ≤ k := by omega
      have g1 : 1 ≤ 2*(k) := by omega
      have g2 : 1 ≤ 2*(2*(k)) := by omega
      have g3 : 1 ≤ 2*(2*(2*(k)))+1 := by omega
      simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3]
      all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)
  · intro k 
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have z1 : ∀ F : ℕ → ZMod 2, F 0 = F 0 := fun _ => rfl
      rw [show 16*0+11 = 2*(2*(2*(2*(0)+1))+1)+1 from rfl, show 4*0+3 = 2*(2*(0)+1)+1 from rfl]
      simp only [Ee, Eh, Ep, Eq, Er, Es, En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, Oe, Oh, Op, Oq, Or, Os, On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
      decide
    · rw [show 16*k+11 = 2*(2*(2*(2*(k)+1))+1)+1 by ring, show 4*k+3 = 2*(2*(k)+1)+1 by ring]
      have g0 : 1 ≤ k := by omega
      have g1 : 1 ≤ 2*(k)+1 := by omega
      have g2 : 1 ≤ 2*(2*(k)+1) := by omega
      have g3 : 1 ≤ 2*(2*(2*(k)+1))+1 := by omega
      simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3]
      all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)
  · intro k 
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have z1 : ∀ F : ℕ → ZMod 2, F 0 = F 0 := fun _ => rfl
      rw [show 16*0+5 = 2*(2*(2*(2*(0))+1))+1 from rfl, show 4*0+1 = 2*(2*(0))+1 from rfl]
      simp only [Ee, Eh, Ep, Eq, Er, Es, En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, Oe, Oh, Op, Oq, Or, Os, On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
      decide
    · rw [show 16*k+5 = 2*(2*(2*(2*(k))+1))+1 by ring, show 4*k+1 = 2*(2*(k))+1 by ring]
      have g0 : 1 ≤ k := by omega
      have g1 : 1 ≤ 2*(k) := by omega
      have g2 : 1 ≤ 2*(2*(k))+1 := by omega
      have g3 : 1 ≤ 2*(2*(2*(k))+1) := by omega
      simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3]
      all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)
  · intro k 
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have z1 : ∀ F : ℕ → ZMod 2, F 0 = F 0 := fun _ => rfl
      rw [show 16*0+13 = 2*(2*(2*(2*(0)+1)+1))+1 from rfl, show 4*0+3 = 2*(2*(0)+1)+1 from rfl]
      simp only [Ee, Eh, Ep, Eq, Er, Es, En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, Oe, Oh, Op, Oq, Or, Os, On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
      decide
    · rw [show 16*k+13 = 2*(2*(2*(2*(k)+1)+1))+1 by ring, show 4*k+3 = 2*(2*(k)+1)+1 by ring]
      have g0 : 1 ≤ k := by omega
      have g1 : 1 ≤ 2*(k)+1 := by omega
      have g2 : 1 ≤ 2*(2*(k)+1)+1 := by omega
      have g3 : 1 ≤ 2*(2*(2*(k)+1)+1) := by omega
      simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3]
      all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)
  · intro k 
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have z1 : ∀ F : ℕ → ZMod 2, F 0 = F 0 := fun _ => rfl
      rw [show 16*0+7 = 2*(2*(2*(2*(0))+1)+1)+1 from rfl, show 2*0+1 = 2*(0)+1 from rfl]
      simp only [Ee, Eh, Ep, Eq, Er, Es, En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, Oe, Oh, Op, Oq, Or, Os, On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
      decide
    · rw [show 16*k+7 = 2*(2*(2*(2*(k))+1)+1)+1 by ring, show 2*k+1 = 2*(k)+1 by ring]
      have g0 : 1 ≤ k := by omega
      have g1 : 1 ≤ 2*(k) := by omega
      have g2 : 1 ≤ 2*(2*(k))+1 := by omega
      have g3 : 1 ≤ 2*(2*(2*(k))+1)+1 := by omega
      simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3]
      all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)
  · intro k 
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have z1 : ∀ F : ℕ → ZMod 2, F 0 = F 0 := fun _ => rfl
      rw [show 32*0+15 = 2*(2*(2*(2*(2*(0))+1)+1)+1)+1 from rfl, show 2*0+1 = 2*(0)+1 from rfl]
      simp only [Ee, Eh, Ep, Eq, Er, Es, En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, Oe, Oh, Op, Oq, Or, Os, On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
      decide
    · rw [show 32*k+15 = 2*(2*(2*(2*(2*(k))+1)+1)+1)+1 by ring, show 2*k+1 = 2*(k)+1 by ring]
      have g0 : 1 ≤ k := by omega
      have g1 : 1 ≤ 2*(k) := by omega
      have g2 : 1 ≤ 2*(2*(k))+1 := by omega
      have g3 : 1 ≤ 2*(2*(2*(k))+1)+1 := by omega
      have g4 : 1 ≤ 2*(2*(2*(2*(k))+1)+1)+1 := by omega
      simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3, eh _ g4, ep _ g4, eq _ g4, er _ g4, es _ g4, oh _ g4, op _ g4, oq _ g4, or _ g4, os _ g4]
      all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)
  · intro k 
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have z1 : ∀ F : ℕ → ZMod 2, F 0 = F 0 := fun _ => rfl
      rw [show 32*0+31 = 2*(2*(2*(2*(2*(0)+1)+1)+1)+1)+1 from rfl, show 16*0+15 = 2*(2*(2*(2*(0)+1)+1)+1)+1 from rfl]
      simp only [Ee, Eh, Ep, Eq, Er, Es, En1, En2, En3, En4, En5, En6, En7, En8, En9, En10, En11, Oe, Oh, Op, Oq, Or, Os, On1, On2, On3, On4, On5, On6, On7, On8, On9, On10, On11, Ze, Zh, Zp, Zq, Zr, Zs, Zn1, Zn2, Zn3, Zn4, Zn5, Zn6, Zn7, Zn8, Zn9, Zn10, Zn11]
      decide
    · rw [show 32*k+31 = 2*(2*(2*(2*(2*(k)+1)+1)+1)+1)+1 by ring, show 16*k+15 = 2*(2*(2*(2*(k)+1)+1)+1)+1 by ring]
      have g0 : 1 ≤ k := by omega
      have g1 : 1 ≤ 2*(k)+1 := by omega
      have g2 : 1 ≤ 2*(2*(k)+1)+1 := by omega
      have g3 : 1 ≤ 2*(2*(2*(k)+1)+1)+1 := by omega
      have g4 : 1 ≤ 2*(2*(2*(2*(k)+1)+1)+1)+1 := by omega
      simp only [eh _ g0, ep _ g0, eq _ g0, er _ g0, es _ g0, oh _ g0, op _ g0, oq _ g0, or _ g0, os _ g0, eh _ g1, ep _ g1, eq _ g1, er _ g1, es _ g1, oh _ g1, op _ g1, oq _ g1, or _ g1, os _ g1, eh _ g2, ep _ g2, eq _ g2, er _ g2, es _ g2, oh _ g2, op _ g2, oq _ g2, or _ g2, os _ g2, eh _ g3, ep _ g3, eq _ g3, er _ g3, es _ g3, oh _ g3, op _ g3, oq _ g3, or _ g3, os _ g3, eh _ g4, ep _ g4, eq _ g4, er _ g4, es _ g4, oh _ g4, op _ g4, oq _ g4, or _ g4, os _ g4]
      all_goals (generalize Fh k = a, Fp k = b, Fq k = c, Fr k = d, Fs k = e; revert a b c d e; decide)

theorem stern_theta_bridge (T f al : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (U h d Q : PowerSeries (ZMod 2))
    (hU : U*T = 1) (r1 : PowerSeries.X^4*f^2 = T*(f+1)) (hal : al = T + PowerSeries.X^4 + PowerSeries.X^4*f)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k)
    (hb : PowerSeries.X^12*U^2*d = h^2 + PowerSeries.X*Q^2) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff (4*k+3) (al^k*h) = PowerSeries.coeff (8*k-6) ((F k)^2*d) := by
  have two : (2 : PowerSeries (ZMod 2)) = 0 := zps_two_eq_zero
  obtain ⟨th, hth⟩ : ∃ th, th = PowerSeries.X^4 + PowerSeries.X^4*f := ⟨_, rfl⟩
  have q1 : th^2 + T*th + PowerSeries.X^8 = 0 := by
    rw [hth]; linear_combination (PowerSeries.X^4)*r1 + (PowerSeries.X^8 + PowerSeries.X^8*f + PowerSeries.X^4*T*(1+f))*two
  have q2 : al^2 + T*al + PowerSeries.X^8 = 0 := by
    have : al = T + th := by rw [hal, hth]; ring
    rw [this]; linear_combination q1 + (T^2 + T*th)*two
  have g1 := stern_fib_root_gap T th F F0 F1 hF q1 k
  have g2 := stern_fib_root_gap T al F F0 F1 hF q2 k
  have e8 : th = PowerSeries.X^8*(U*f^2) := by
    rw [hth]; linear_combination (-PowerSeries.X^4*(f+1))*hU - (PowerSeries.X^4*U)*r1
  have ta : al^k = T*F k + th^k := by
    have ha : al = T + th := by rw [hal, hth]; ring
    rw [← g1, ← g2, ha]; ring
  have key : al^(2*k)*(PowerSeries.X^12*U^2*d) = PowerSeries.X^12*((F k)^2*d) + PowerSeries.X^(16*k+12)*((U*f^2)^(2*k)*U^2*d) := by
    have t2 : th^(2*k) = PowerSeries.X^(16*k)*(U*f^2)^(2*k) := by
      rw [e8, mul_pow, ← pow_mul]; congr 2; ring
    have : al^(2*k) = T^2*(F k)^2 + th^(2*k) := by
      rw [mul_comm 2 k, pow_mul, pow_mul, ta]; linear_combination (T*F k*th^k)*two
    rw [this, t2, pow_add]
    linear_combination (PowerSeries.X^12*(F k)^2*d*(U*T+1))*hU
  have sq : al^(2*k)*(PowerSeries.X^12*U^2*d) = (al^k*h)^2 + PowerSeries.X*(al^k*Q)^2 := by rw [hb]; ring
  have c1 : PowerSeries.coeff (2*(4*k+3)) (al^(2*k)*(PowerSeries.X^12*U^2*d)) = PowerSeries.coeff (4*k+3) (al^k*h) := by
    rw [sq, map_add, (zps_sq_coeff _ _).1, show 2*(4*k+3) = (2*(4*k+2)+1)+1 by ring, PowerSeries.coeff_succ_X_mul, (zps_sq_coeff _ _).2, add_zero]
  have c2 : PowerSeries.coeff (2*(4*k+3)) (al^(2*k)*(PowerSeries.X^12*U^2*d)) = PowerSeries.coeff (8*k-6) ((F k)^2*d) := by
    rw [key, map_add, show 2*(4*k+3) = (8*k-6)+12 by omega, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
  rw [← c1, c2]
theorem stern_row_steps (al v P Q P' B : PowerSeries (ZMod 2)) (A : PowerSeries (ZMod 2))
    (h1 : v = P^2 + PowerSeries.X*Q^2) (h2 : PowerSeries.X^2*Q = A) (h3 : al*v = P'^2 + PowerSeries.X*B^2) :
    (∀ m, PowerSeries.coeff (4*(2*m)+3) (al^(2*m)*v) = PowerSeries.coeff (4*m+3) (al^m*A)) ∧
    (∀ m, PowerSeries.coeff (4*(2*m+1)+3) (al^(2*m+1)*v) = PowerSeries.coeff (4*m+3) (al^m*B)) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · rw [(stern_L_step al v P Q m).1 h1, h2]
  · exact (stern_L_step al v P' B m).2 h3

set_option maxHeartbeats 4000000 in
theorem stern_c_rule (f M d U T : PowerSeries (ZMod 2)) (F : ℕ → PowerSeries (ZMod 2)) (hT : T = 1 + PowerSeries.X + PowerSeries.X^2)
    (hf : f*T = T + PowerSeries.X^4*f^2) (hM : T*M = PowerSeries.X + (PowerSeries.X + PowerSeries.X^4)*f^2)
    (hd : T*d = 1 + PowerSeries.X + PowerSeries.X^4*M + PowerSeries.X^4*d^2) (hUT : U*T = 1)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : ∀ k, F (k+2) = T*F (k+1) + PowerSeries.X^8*F k) :
    ∃ c : ℕ → ZMod 2, (∀ k, 1 ≤ k → c k = PowerSeries.coeff (8*k-6) ((F k)^2*d)) ∧ c 1 = 1 ∧ (∀ k, 1 ≤ k → c (2*k) = c k + 1) ∧
    (∀ k, 1 ≤ k → c (16*k+1) = c (k)) ∧
    (∀ k, c (16*k+9) = c (2*k+1)) ∧
    (∀ k, c (16*k+3) = c (4*k+1)) ∧
    (∀ k, c (16*k+11) = c (4*k+3) + 1) ∧
    (∀ k, c (16*k+5) = c (4*k+1) + 1) ∧
    (∀ k, c (16*k+13) = c (4*k+3)) ∧
    (∀ k, c (16*k+7) = c (2*k+1)) ∧
    (∀ k, c (32*k+15) = c (2*k+1)) ∧
    (∀ k, c (32*k+31) = c (16*k+15) + 1) := by
  have two : (2 : PowerSeries (ZMod 2)) = 0 := zps_two_eq_zero
  obtain ⟨r1, r2⟩ := stern_route_relations T f M d U hT hf hM hd hUT
  subst hT
  have r1' : PowerSeries.X^4*f^2 = (1+PowerSeries.X+PowerSeries.X^2)*f+(1+PowerSeries.X+PowerSeries.X^2) := by rw [r1]; ring
  have r2' : PowerSeries.X^4*d^2 = (1+PowerSeries.X+PowerSeries.X^2)*d+(1+PowerSeries.X)+PowerSeries.X*(1+PowerSeries.X)*(1+PowerSeries.X+PowerSeries.X^2)*(f+1)+PowerSeries.X^5*U := by rw [r2]; ring
  have ul : U = 1 + PowerSeries.X + PowerSeries.X^3*U := by
    linear_combination (1+PowerSeries.X)*hUT - (PowerSeries.X*U+PowerSeries.X^2*U+PowerSeries.X^3*U)*two
  have hi : ∀ g : PowerSeries (ZMod 2), PowerSeries.coeff 3 (PowerSeries.X^4*g) = 0 := fun g => by
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  obtain ⟨Qb, hb⟩ := row_bridge PowerSeries.X U f d two hUT r1' r2'
  obtain ⟨Pe, Qe, Re, ae, be, ce⟩ := row_e PowerSeries.X U f d two hUT r1' r2'
  have Se := stern_row_steps _ _ _ _ _ _ _ ae be ce
  clear ae be ce
  obtain ⟨Ph, Qh, Rh, ah, bh, ch⟩ := row_h PowerSeries.X U f d two hUT r1' r2'
  have Sh := stern_row_steps _ _ _ _ _ _ _ ah bh ch
  clear ah bh ch
  obtain ⟨Pp, Qp, Rp, ap, bp, cp⟩ := row_p PowerSeries.X U f d two hUT r1' r2'
  have Sp := stern_row_steps _ _ _ _ _ _ _ ap bp cp
  clear ap bp cp
  obtain ⟨Pq, Qq, Rq, aq, bq, cq⟩ := row_q PowerSeries.X U f d two hUT r1' r2'
  have Sq := stern_row_steps _ _ _ _ _ _ _ aq bq cq
  clear aq bq cq
  obtain ⟨Pr, Qr, Rr, ar, br, cr⟩ := row_r PowerSeries.X U f d two hUT r1' r2'
  have Sr := stern_row_steps _ _ _ _ _ _ _ ar br cr
  clear ar br cr
  obtain ⟨Ps, Qs, Rs, as, bs, cs⟩ := row_s PowerSeries.X U f d two hUT r1' r2'
  have Ss := stern_row_steps _ _ _ _ _ _ _ as bs cs
  clear as bs cs
  obtain ⟨Pn1, Qn1, Rn1, an1, bn1, cn1⟩ := row_n1 PowerSeries.X U f d two hUT r1' r2'
  have Sn1 := stern_row_steps _ _ _ _ _ _ _ an1 bn1 cn1
  clear an1 bn1 cn1
  obtain ⟨Pn2, Qn2, Rn2, an2, bn2, cn2⟩ := row_n2 PowerSeries.X U f d two hUT r1' r2'
  have Sn2 := stern_row_steps _ _ _ _ _ _ _ an2 bn2 cn2
  clear an2 bn2 cn2
  obtain ⟨Pn3, Qn3, Rn3, an3, bn3, cn3⟩ := row_n3 PowerSeries.X U f d two hUT r1' r2'
  have Sn3 := stern_row_steps _ _ _ _ _ _ _ an3 bn3 cn3
  clear an3 bn3 cn3
  obtain ⟨Pn4, Qn4, Rn4, an4, bn4, cn4⟩ := row_n4 PowerSeries.X U f d two hUT r1' r2'
  have Sn4 := stern_row_steps _ _ _ _ _ _ _ an4 bn4 cn4
  clear an4 bn4 cn4
  obtain ⟨Pn5, Qn5, Rn5, an5, bn5, cn5⟩ := row_n5 PowerSeries.X U f d two hUT r1' r2'
  have Sn5 := stern_row_steps _ _ _ _ _ _ _ an5 bn5 cn5
  clear an5 bn5 cn5
  obtain ⟨Pn6, Qn6, Rn6, an6, bn6, cn6⟩ := row_n6 PowerSeries.X U f d two hUT r1' r2'
  have Sn6 := stern_row_steps _ _ _ _ _ _ _ an6 bn6 cn6
  clear an6 bn6 cn6
  obtain ⟨Pn7, Qn7, Rn7, an7, bn7, cn7⟩ := row_n7 PowerSeries.X U f d two hUT r1' r2'
  have Sn7 := stern_row_steps _ _ _ _ _ _ _ an7 bn7 cn7
  clear an7 bn7 cn7
  obtain ⟨Pn8, Qn8, Rn8, an8, bn8, cn8⟩ := row_n8 PowerSeries.X U f d two hUT r1' r2'
  have Sn8 := stern_row_steps _ _ _ _ _ _ _ an8 bn8 cn8
  clear an8 bn8 cn8
  obtain ⟨Pn9, Qn9, Rn9, an9, bn9, cn9⟩ := row_n9 PowerSeries.X U f d two hUT r1' r2'
  have Sn9 := stern_row_steps _ _ _ _ _ _ _ an9 bn9 cn9
  clear an9 bn9 cn9
  obtain ⟨Pn10, Qn10, Rn10, an10, bn10, cn10⟩ := row_n10 PowerSeries.X U f d two hUT r1' r2'
  have Sn10 := stern_row_steps _ _ _ _ _ _ _ an10 bn10 cn10
  clear an10 bn10 cn10
  obtain ⟨Pn11, Qn11, Rn11, an11, bn11, cn11⟩ := row_n11 PowerSeries.X U f d two hUT r1' r2'
  have Sn11 := stern_row_steps _ _ _ _ _ _ _ an11 bn11 cn11
  clear an11 bn11 cn11
  obtain ⟨al, hal⟩ : ∃ al, al = 1+PowerSeries.X+PowerSeries.X^2+PowerSeries.X^4+PowerSeries.X^4*f := ⟨_, rfl⟩
  rw [← hal] at Se Sh Sp Sq Sr Ss Sn1 Sn2 Sn3 Sn4 Sn5 Sn6 Sn7 Sn8 Sn9 Sn10 Sn11
  have br := fun k hk => stern_theta_bridge _ f al F U _ d Qb hUT r1 hal F0 F1 hF hb k hk
  have ze : PowerSeries.coeff 3 ((U^2*(PowerSeries.X^9*f+PowerSeries.X^8*d+PowerSeries.X^6)) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^2*(PowerSeries.X^9*f+PowerSeries.X^8*d+PowerSeries.X^6)) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^2*PowerSeries.X^5*f + U^2*PowerSeries.X^4*d + U^2*PowerSeries.X^2))).trans (hi _)
  have zh : PowerSeries.coeff 3 ((U^2*(PowerSeries.X^10*f+PowerSeries.X^6+d*(PowerSeries.X^9+PowerSeries.X^8))) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^2*(PowerSeries.X^10*f+PowerSeries.X^6+d*(PowerSeries.X^9+PowerSeries.X^8))) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^2*PowerSeries.X^6*f + U^2*PowerSeries.X^5*d + U^2*PowerSeries.X^4*d + U^2*PowerSeries.X^2))).trans (hi _)
  have zp : PowerSeries.coeff 3 ((U^3*(PowerSeries.X^11+PowerSeries.X^10*f+PowerSeries.X^5+d*f*(PowerSeries.X^12+PowerSeries.X^11+PowerSeries.X^10)+d*(PowerSeries.X^9+PowerSeries.X^6))) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^3*(PowerSeries.X^11+PowerSeries.X^10*f+PowerSeries.X^5+d*f*(PowerSeries.X^12+PowerSeries.X^11+PowerSeries.X^10)+d*(PowerSeries.X^9+PowerSeries.X^6))) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^3*PowerSeries.X^8*d*f + U^3*PowerSeries.X^7*d*f + U^3*PowerSeries.X^7 + U^3*PowerSeries.X^6*d*f + U^3*PowerSeries.X^6*f + U^3*PowerSeries.X^5*d + U^3*PowerSeries.X^2*d + U^3*PowerSeries.X))).trans (hi _)
  have zq : PowerSeries.coeff 3 ((U^3*(d*(PowerSeries.X^11+PowerSeries.X^8)+f*(PowerSeries.X^12+PowerSeries.X^11))) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^3*(d*(PowerSeries.X^11+PowerSeries.X^8)+f*(PowerSeries.X^12+PowerSeries.X^11))) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^3*PowerSeries.X^8*f + U^3*PowerSeries.X^7*d + U^3*PowerSeries.X^7*f + U^3*PowerSeries.X^4*d))).trans (hi _)
  have zr : PowerSeries.coeff 3 ((U^3*(d*f*(PowerSeries.X^11+PowerSeries.X^10+PowerSeries.X^9)+d*(PowerSeries.X^11+PowerSeries.X^9+PowerSeries.X^8+PowerSeries.X^7+PowerSeries.X^5)+f*(PowerSeries.X^12+PowerSeries.X^11))) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^3*(d*f*(PowerSeries.X^11+PowerSeries.X^10+PowerSeries.X^9)+d*(PowerSeries.X^11+PowerSeries.X^9+PowerSeries.X^8+PowerSeries.X^7+PowerSeries.X^5)+f*(PowerSeries.X^12+PowerSeries.X^11))) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^3*PowerSeries.X^8*f + U^3*PowerSeries.X^7*d*f + U^3*PowerSeries.X^7*d + U^3*PowerSeries.X^7*f + U^3*PowerSeries.X^6*d*f + U^3*PowerSeries.X^5*d*f + U^3*PowerSeries.X^5*d + U^3*PowerSeries.X^4*d + U^3*PowerSeries.X^3*d + U^3*PowerSeries.X*d))).trans (hi _)
  have zs : PowerSeries.coeff 3 ((U^2*(PowerSeries.X^10*f+PowerSeries.X^9*d*f+d*(PowerSeries.X^9+PowerSeries.X^8+PowerSeries.X^7+PowerSeries.X^6+PowerSeries.X^5))) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^2*(PowerSeries.X^10*f+PowerSeries.X^9*d*f+d*(PowerSeries.X^9+PowerSeries.X^8+PowerSeries.X^7+PowerSeries.X^6+PowerSeries.X^5))) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^2*PowerSeries.X^6*f + U^2*PowerSeries.X^5*d*f + U^2*PowerSeries.X^5*d + U^2*PowerSeries.X^4*d + U^2*PowerSeries.X^3*d + U^2*PowerSeries.X^2*d + U^2*PowerSeries.X*d))).trans (hi _)
  have zn1 : PowerSeries.coeff 3 ((PowerSeries.X^4) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((PowerSeries.X^4) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(1))).trans (hi _)
  have zn2 : PowerSeries.coeff 3 ((U*PowerSeries.X^4) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U*PowerSeries.X^4) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U))).trans (hi _)
  have zn3 : PowerSeries.coeff 3 ((U*PowerSeries.X^6) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U*PowerSeries.X^6) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U*PowerSeries.X^2))).trans (hi _)
  have zn4 : PowerSeries.coeff 3 ((PowerSeries.X^4*f+PowerSeries.X^2+PowerSeries.X+1) : PowerSeries (ZMod 2)) = 0 := by
    have e : PowerSeries.X^4*f+PowerSeries.X^2+PowerSeries.X+1 = (1+PowerSeries.X+PowerSeries.X^2) + PowerSeries.X^4*(f) := by
      linear_combination (0)*ul + (0)*two
    rw [e, map_add, hi, add_zero]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]
  have zn5 : PowerSeries.coeff 3 ((U*(PowerSeries.X^6*f+PowerSeries.X^3+PowerSeries.X^2)) : PowerSeries (ZMod 2)) = 0 := by
    have e : U*(PowerSeries.X^6*f+PowerSeries.X^3+PowerSeries.X^2) = (PowerSeries.X^2) + PowerSeries.X^4*(U*PowerSeries.X^2*f + U*PowerSeries.X^2 + U*PowerSeries.X + 1) := by
      linear_combination (PowerSeries.X^3 + PowerSeries.X^2)*ul + (PowerSeries.X^3)*two
    rw [e, map_add, hi, add_zero]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]
  have zn6 : PowerSeries.coeff 3 ((U^2*PowerSeries.X^5) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^2*PowerSeries.X^5) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^2*PowerSeries.X))).trans (hi _)
  have zn7 : PowerSeries.coeff 3 ((U*(PowerSeries.X+f*(PowerSeries.X^6+PowerSeries.X^5))) : PowerSeries (ZMod 2)) = 0 := by
    have e : U*(PowerSeries.X+f*(PowerSeries.X^6+PowerSeries.X^5)) = (PowerSeries.X+PowerSeries.X^2) + PowerSeries.X^4*(U*PowerSeries.X^2*f + U*PowerSeries.X*f + U) := by
      linear_combination (PowerSeries.X)*ul + (0)*two
    rw [e, map_add, hi, add_zero]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]
  have zn8 : PowerSeries.coeff 3 ((U^2*PowerSeries.X^8*f) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^2*PowerSeries.X^8*f) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^2*PowerSeries.X^4*f))).trans (hi _)
  have zn9 : PowerSeries.coeff 3 ((U^3*PowerSeries.X^9*f) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^3*PowerSeries.X^9*f) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^3*PowerSeries.X^5*f))).trans (hi _)
  have zn10 : PowerSeries.coeff 3 ((U^2*(PowerSeries.X^8*d+PowerSeries.X^3+f*(PowerSeries.X^9+PowerSeries.X^7))) : PowerSeries (ZMod 2)) = 1 := by
    have e : U^2*(PowerSeries.X^8*d+PowerSeries.X^3+f*(PowerSeries.X^9+PowerSeries.X^7)) = (PowerSeries.X^3) + PowerSeries.X^4*(U^2*PowerSeries.X^5*f + U^2*PowerSeries.X^5 + U^2*PowerSeries.X^4*d + U^2*PowerSeries.X^3*f + 2*U*PowerSeries.X^3 + 2*U*PowerSeries.X^2 + PowerSeries.X + 2) := by
      linear_combination (U*PowerSeries.X^6 + U*PowerSeries.X^3 + PowerSeries.X^4 + PowerSeries.X^3)*ul + (0)*two
    rw [e, map_add, hi, add_zero]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]
  have zn11 : PowerSeries.coeff 3 ((U^2*(PowerSeries.X^9*f+PowerSeries.X^8*d*f+PowerSeries.X^7+d*(PowerSeries.X^8+PowerSeries.X^6+PowerSeries.X^5+PowerSeries.X^4))) : PowerSeries (ZMod 2)) = 0 := by
    exact (congrArg _ (by ring : ((U^2*(PowerSeries.X^9*f+PowerSeries.X^8*d*f+PowerSeries.X^7+d*(PowerSeries.X^8+PowerSeries.X^6+PowerSeries.X^5+PowerSeries.X^4))) : PowerSeries (ZMod 2)) = PowerSeries.X^4*(U^2*PowerSeries.X^5*f + U^2*PowerSeries.X^4*d*f + U^2*PowerSeries.X^4*d + U^2*PowerSeries.X^3 + U^2*PowerSeries.X^2*d + U^2*PowerSeries.X*d + U^2*d))).trans (hi _)
  have R := stern_table_rule
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^2*(PowerSeries.X^9*f+PowerSeries.X^8*d+PowerSeries.X^6))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^2*(PowerSeries.X^10*f+PowerSeries.X^6+d*(PowerSeries.X^9+PowerSeries.X^8)))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^3*(PowerSeries.X^11+PowerSeries.X^10*f+PowerSeries.X^5+d*f*(PowerSeries.X^12+PowerSeries.X^11+PowerSeries.X^10)+d*(PowerSeries.X^9+PowerSeries.X^6)))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^3*(d*(PowerSeries.X^11+PowerSeries.X^8)+f*(PowerSeries.X^12+PowerSeries.X^11)))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^3*(d*f*(PowerSeries.X^11+PowerSeries.X^10+PowerSeries.X^9)+d*(PowerSeries.X^11+PowerSeries.X^9+PowerSeries.X^8+PowerSeries.X^7+PowerSeries.X^5)+f*(PowerSeries.X^12+PowerSeries.X^11)))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^2*(PowerSeries.X^10*f+PowerSeries.X^9*d*f+d*(PowerSeries.X^9+PowerSeries.X^8+PowerSeries.X^7+PowerSeries.X^6+PowerSeries.X^5)))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(PowerSeries.X^4)))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U*PowerSeries.X^4)))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U*PowerSeries.X^6)))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(PowerSeries.X^4*f+PowerSeries.X^2+PowerSeries.X+1)))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U*(PowerSeries.X^6*f+PowerSeries.X^3+PowerSeries.X^2))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^2*PowerSeries.X^5)))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U*(PowerSeries.X+f*(PowerSeries.X^6+PowerSeries.X^5)))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^2*PowerSeries.X^8*f)))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^3*PowerSeries.X^9*f)))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^2*(PowerSeries.X^8*d+PowerSeries.X^3+f*(PowerSeries.X^9+PowerSeries.X^7)))))
    (fun k => PowerSeries.coeff (4*k+3) (al^k*(U^2*(PowerSeries.X^9*f+PowerSeries.X^8*d*f+PowerSeries.X^7+d*(PowerSeries.X^8+PowerSeries.X^6+PowerSeries.X^5+PowerSeries.X^4)))))
    (fun m => by have := Se.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Se.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using ze)
    (fun m => by have := Sh.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sh.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zh)
    (fun m => by have := Sp.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sp.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zp)
    (fun m => by have := Sq.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sq.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zq)
    (fun m => by have := Sr.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sr.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zr)
    (fun m => by have := Ss.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Ss.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zs)
    (fun m => by have := Sn1.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn1.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn1)
    (fun m => by have := Sn2.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn2.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn2)
    (fun m => by have := Sn3.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn3.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn3)
    (fun m => by have := Sn4.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn4.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn4)
    (fun m => by have := Sn5.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn5.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn5)
    (fun m => by have := Sn6.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn6.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn6)
    (fun m => by have := Sn7.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn7.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn7)
    (fun m => by have := Sn8.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn8.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn8)
    (fun m => by have := Sn9.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn9.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn9)
    (fun m => by have := Sn10.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn10.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn10)
    (fun m => by have := Sn11.1 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (fun m => by have := Sn11.2 m; simpa only [mul_add, map_add, mul_zero, map_zero] using this) (by simpa only [pow_zero, one_mul, mul_zero, zero_add] using zn11)
  exact ⟨_, br, R⟩

theorem rule_exists : ∃ b : ℕ → Bool, (b 1 = false) ∧ (∀ k, 1 ≤ k → b (2*k) = !b k) ∧ (∀ k, 1 ≤ k → b (16*k+1) = b (k)) ∧ (∀ k, b (16*k+9) = b (2*k+1)) ∧ (∀ k, b (16*k+3) = b (4*k+1)) ∧ (∀ k, b (16*k+11) = !b (4*k+3)) ∧ (∀ k, b (16*k+5) = !b (4*k+1)) ∧ (∀ k, b (16*k+13) = b (4*k+3)) ∧ (∀ k, b (16*k+7) = b (2*k+1)) ∧ (∀ k, b (32*k+15) = b (2*k+1)) ∧ (∀ k, b (32*k+31) = !b (16*k+15)) := by
  obtain ⟨f, M, d, F, hf, hM, hd, F0, F1, hF⟩ := stern_delta_data_exists
  obtain ⟨U, hU⟩ : ∃ U : PowerSeries (ZMod 2), U*(1 + PowerSeries.X + PowerSeries.X^2) = 1 :=
    ⟨(1 + PowerSeries.X + PowerSeries.X^2)⁻¹, PowerSeries.inv_mul_cancel _ (by simp)⟩
  obtain ⟨c, hc, c1, cd, c16_1, c16_9, c16_3, c16_11, c16_5, c16_13, c16_7, c32_15, c32_31⟩ := stern_c_rule f M d U _ F rfl hf hM hd hU F0 F1 hF
  have n1 : ∀ x y : ZMod 2, x = y + 1 → decide (x = 0) = !decide (y = 0) := by decide
  have n0 : ∀ x y : ZMod 2, x = y → decide (x = 0) = decide (y = 0) := by decide
  refine ⟨fun k => decide (c k = 0), by simp only [c1]; decide, fun k hk => n1 _ _ (cd k hk), fun k hk => n0 _ _ (c16_1 k hk), fun k => n0 _ _ (c16_9 k), fun k => n0 _ _ (c16_3 k), fun k => n1 _ _ (c16_11 k), fun k => n1 _ _ (c16_5 k), fun k => n0 _ _ (c16_13 k), fun k => n0 _ _ (c16_7 k), fun k => n0 _ _ (c32_15 k), fun k => n1 _ _ (c32_31 k)⟩

theorem finding (s : ℕ → ℤ) (h0 : s 0 = 0) (h1 : s 1 = 1) (heven : ∀ m : ℕ, s (2 * m) = s m) (hodd : ∀ m : ℕ, s (2 * m + 1) = s m + s (m + 1))
    (b : ℕ → Bool) (b1 : b 1 = false) (bd : ∀ k, 1 ≤ k → b (2*k) = !b k)
    (b16_1 : ∀ k, 1 ≤ k → b (16*k+1) = b (k))
    (b16_9 : ∀ k, b (16*k+9) = b (2*k+1))
    (b16_3 : ∀ k, b (16*k+3) = b (4*k+1))
    (b16_11 : ∀ k, b (16*k+11) = !b (4*k+3))
    (b16_5 : ∀ k, b (16*k+5) = !b (4*k+1))
    (b16_13 : ∀ k, b (16*k+13) = b (4*k+3))
    (b16_7 : ∀ k, b (16*k+7) = b (2*k+1))
    (b32_15 : ∀ k, b (32*k+15) = b (2*k+1))
    (b32_31 : ∀ k, b (32*k+31) = !b (16*k+15))
    (K : ℕ) (hK : 1 ≤ K) (hb : b K = true) :
    Matrix.det (Matrix.of (fun i j : Fin (4*K) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 ∧
    Matrix.det (Matrix.of (fun i j : Fin (4*K+1) => s ((i : ℕ) + (j : ℕ) + 1))) ≠ 0 := by
  obtain ⟨f, M, d, F, hf, hM, hd, F0, F1, hF⟩ := stern_delta_data_exists
  obtain ⟨U, hU⟩ : ∃ U : PowerSeries (ZMod 2), U*(1 + PowerSeries.X + PowerSeries.X^2) = 1 :=
    ⟨(1 + PowerSeries.X + PowerSeries.X^2)⁻¹, PowerSeries.inv_mul_cancel _ (by simp)⟩
  obtain ⟨c, hc, c1, cd, c16_1, c16_9, c16_3, c16_11, c16_5, c16_13, c16_7, c32_15, c32_31⟩ := stern_c_rule f M d U _ F rfl hf hM hd hU F0 F1 hF
  have key : ∀ k, 1 ≤ k → c k = if b k then 0 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have fl : ∀ x : Bool, (if x then (0 : ZMod 2) else 1) + 1 = if (!x) then 0 else 1 := by decide
      rcases Nat.lt_or_ge k 2 with h | h2
      · obtain rfl : k = 1 := by omega
        rw [c1, b1]; rfl
      have hs : (∃ j, 1 ≤ j ∧ k = 2*j) ∨ (∃ j, 1 ≤ j ∧ k = 16*j+1) ∨ (∃ j, k = 16*j+9) ∨ (∃ j, k = 16*j+3) ∨ (∃ j, k = 16*j+11) ∨ (∃ j, k = 16*j+5) ∨ (∃ j, k = 16*j+13) ∨ (∃ j, k = 16*j+7) ∨ (∃ j, k = 32*j+15) ∨ (∃ j, k = 32*j+31) := by
        by_cases e : k % 2 = 0
        · exact Or.inl ⟨k/2, by omega, by omega⟩
        right
        by_cases e1 : k % 16 = 1
        · exact Or.inl ⟨k/16, by omega, by omega⟩
        right
        by_cases e16_9 : k % 16 = 9
        · exact Or.inl ⟨k/16, by omega⟩
        right
        by_cases e16_3 : k % 16 = 3
        · exact Or.inl ⟨k/16, by omega⟩
        right
        by_cases e16_11 : k % 16 = 11
        · exact Or.inl ⟨k/16, by omega⟩
        right
        by_cases e16_5 : k % 16 = 5
        · exact Or.inl ⟨k/16, by omega⟩
        right
        by_cases e16_13 : k % 16 = 13
        · exact Or.inl ⟨k/16, by omega⟩
        right
        by_cases e16_7 : k % 16 = 7
        · exact Or.inl ⟨k/16, by omega⟩
        right
        by_cases e32_15 : k % 32 = 15
        · exact Or.inl ⟨k/32, by omega⟩
        right
        exact ⟨k/32, by omega⟩
      rcases hs with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [cd j hj, bd j hj, ih j (by omega) hj, fl]
      · rw [c16_1 j hj, b16_1 j hj, ih (j) (by omega) (by omega)]
      · rw [c16_9 j, b16_9 j, ih (2*j+1) (by omega) (by omega)]
      · rw [c16_3 j, b16_3 j, ih (4*j+1) (by omega) (by omega)]
      · rw [c16_11 j, b16_11 j, ih (4*j+3) (by omega) (by omega), fl]
      · rw [c16_5 j, b16_5 j, ih (4*j+1) (by omega) (by omega), fl]
      · rw [c16_13 j, b16_13 j, ih (4*j+3) (by omega) (by omega)]
      · rw [c16_7 j, b16_7 j, ih (2*j+1) (by omega) (by omega)]
      · rw [c32_15 j, b32_15 j, ih (2*j+1) (by omega) (by omega)]
      · rw [c32_31 j, b32_31 j, ih (16*j+15) (by omega) (by omega), fl]
  exact stern_det_of_delta s h0 h1 heven hodd _ f M d F rfl hf hM hd F0 F1 hF K hK (by rw [← hc K hK, key K hK, hb]; rfl)
