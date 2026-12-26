import Mathlib
theorem stern_K_three_term_dvd (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) :
    ∀ m : ℕ, (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X - 2) : Polynomial ℤ) ∣ c (m + 2) - Polynomial.X * c (m + 1) + (Polynomial.X^2 - Polynomial.X - 1) * c m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · have h1 := hodd 0
        have h2 := heven 0
        simp only [mul_zero, zero_add] at h1 h2
        rw [h2, h1, h0]; exact ⟨0, by ring⟩
      · have e1 : c (2 * (k+1) + 2) = c (k + 2) + c (k+1) := by
          rw [show 2*(k+1)+2 = 2*(k+1)+2 from rfl, heven (k+1)]
        have e2 : c (2 * (k+1) + 1) = Polynomial.X * c (k+1) := hodd (k+1)
        have e3 : c (2 * k + 2) = c (k+1) + c k := heven k
        have := ih k (by omega)
        rw [show 2 * (k+1) + 1 = 2*(k+1)+1 from rfl, e1, e2, show 2*(k+1) = 2*k+2 by ring, e3]
        obtain ⟨q, hq⟩ := this
        exact ⟨q, by rw [← hq]; ring⟩
    · have e1 : c (2 * k + 1 + 2) = Polynomial.X * c (k+1) := by
        rw [show 2*k+1+2 = 2*(k+1)+1 by ring, hodd]
      have e2 : c (2 * k + 1 + 1) = c (k+1) + c k := by
        rw [show 2*k+1+1 = 2*k+2 by ring, heven]
      rw [e1, e2, hodd k]
      exact ⟨c k, by ring⟩

theorem stern_um1_int_three_term (C Q : ℕ → ℤ) (hC : ∀ m, C m + C (m+1) + C (m+2) = 0) (hQ1 : ∀ k, Q (2*k+1) = C k + C (k+1)) (hQ2 : ∀ k, Q (2*k+2) = Q k + C (k+1)) (hQ0 : Q 0 = 2) (hC0 : C 0 = 1) (hC1 : C 1 = -1) (t : ℕ) :
    (∀ m, C m + C (m+2^t) + C (m+2*2^t) = 0) ∧ ∀ m, 2*2^t ≤ m+1 → m+3 ≤ 6*2^t → Q m + Q (m+2^t) + Q (m+2*2^t) = 0 := by
  have h3 : ∀ m, C (m+3) = C m := fun m => by
    have a := hC m
    have b := hC (m+1)
    have e : m+1+2 = m+3 := rfl
    rw [e] at b
    have e : m+1+1 = m+2 := rfl
    rw [e] at b
    linarith
  have h3k : ∀ k m, C (m+3*k) = C m := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih => intro m; rw [show m+3*(k+1) = (m+3*k)+3 by ring, h3, ih]
  have hS : ∀ t m, C m + C (m+2^t) + C (m+2*2^t) = 0 := by
    intro t m
    have h : (∃ k, 2^t = 3*k+1) ∨ (∃ k, 2^t = 3*k+2) := by
      induction t with
      | zero => left; exact ⟨0, rfl⟩
      | succ t ih =>
        rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
        · right; exact ⟨2*k, by rw [pow_succ]; omega⟩
        · left; exact ⟨2*k+1, by rw [pow_succ]; omega⟩
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show m+(3*k+1) = (m+1)+3*k by ring, show m+2*(3*k+1) = (m+2)+3*(2*k) by ring, h3k, h3k]; exact hC m
    · rw [hk, show m+(3*k+2) = (m+2)+3*k by ring, show m+2*(3*k+2) = (m+1)+3*(2*k+1) by ring, h3k, h3k]; linarith [hC m]
  refine ⟨hS t, ?_⟩
  induction t with
  | zero =>
    intro m h1 h2
    have c2 := hC 0
    have c3 := h3 0
    have q1 := hQ1 0
    have q2 := hQ2 0
    have q3 := hQ1 1
    have q4 := hQ2 1
    have q5 := hQ1 2
    norm_num at *
    have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num <;> linarith
  | succ t ih =>
    intro m h1 h2
    rw [pow_succ] at *
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by have := Nat.one_le_two_pow (n := t); omega⟩
      rw [show 2*(j+1)+2^t*2 = 2*(j+2^t)+2 by ring, show 2*(j+1)+2*(2^t*2) = 2*(j+2*2^t)+2 by ring, show 2*(j+1) = 2*j+2 by ring, hQ2, hQ2, hQ2]
      have a := ih j (by omega) (by omega)
      have b := hS t (j+1)
      rw [show j+1+2^t = j+2^t+1 by ring, show j+1+2*2^t = j+2*2^t+1 by ring] at b
      linarith
    · rw [show 2*k+1+2^t*2 = 2*(k+2^t)+1 by ring, show 2*k+1+2*(2^t*2) = 2*(k+2*2^t)+1 by ring, hQ1, hQ1, hQ1]
      have a := hS t k
      have b := hS t (k+1)
      rw [show k+1+2^t = k+2^t+1 by ring, show k+1+2*2^t = k+2*2^t+1 by ring] at b
      linarith

theorem hankel_three_term_factor {R : Type*} [CommRing R] (c q : ℕ → R) (v : R) (hq : ∀ m, c m + c (m+1) + c (m+2) = v * q m) (N : ℕ) :
    Matrix.det (Matrix.of (fun i j : Fin (N+2) => c ((i:ℕ)+(j:ℕ)))) = v^N * Matrix.det (Matrix.of (fun i j : Fin (N+2) => if (i:ℕ) < 2 then c ((i:ℕ)+(j:ℕ)) else q ((i:ℕ)-2+(j:ℕ)))) := by
  let P : Matrix (Fin (N+2)) (Fin (N+2)) R := Matrix.of (fun i k => (if (k:ℕ) = i then 1 else 0) + (if (k:ℕ) = (i:ℕ)-1 ∧ 2 ≤ (i:ℕ) then 1 else 0) + (if (k:ℕ) = (i:ℕ)-2 ∧ 2 ≤ (i:ℕ) then 1 else 0))
  let D : Fin (N+2) → R := fun i => if (i:ℕ) < 2 then 1 else v
  have hP : P.det = 1 := by
    rw [Matrix.det_of_lowerTriangular P]
    · apply Finset.prod_eq_one
      intro i _
      have h1 : ¬ ((i:ℕ) = (i:ℕ)-1 ∧ 2 ≤ (i:ℕ)) := by omega
      have h2 : ¬ ((i:ℕ) = (i:ℕ)-2 ∧ 2 ≤ (i:ℕ)) := by omega
      simp only [P, Matrix.of_apply, if_neg h1, if_neg h2]; simp
    · intro i k hik
      have hik' : (i:ℕ) < k := hik
      have h0 : ¬ ((k:ℕ) = i) := by omega
      have h1 : ¬ ((k:ℕ) = (i:ℕ)-1 ∧ 2 ≤ (i:ℕ)) := by omega
      have h2 : ¬ ((k:ℕ) = (i:ℕ)-2 ∧ 2 ≤ (i:ℕ)) := by omega
      simp only [P, Matrix.of_apply, if_neg h0, if_neg h1, if_neg h2]; simp
  have hD : ∏ i, D i = v^N := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [D]
  have key : P * Matrix.of (fun i j : Fin (N+2) => c ((i:ℕ)+(j:ℕ))) = Matrix.diagonal D * Matrix.of (fun i j : Fin (N+2) => if (i:ℕ) < 2 then c ((i:ℕ)+(j:ℕ)) else q ((i:ℕ)-2+(j:ℕ))) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [P, D, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => ((if k = (i:ℕ) then 1 else 0) + (if k = (i:ℕ)-1 ∧ 2 ≤ (i:ℕ) then 1 else 0) + (if k = (i:ℕ)-2 ∧ 2 ≤ (i:ℕ) then 1 else 0)) * c (k+(j:ℕ))) (N+2)]
    have hi := i.2
    by_cases h : (i:ℕ) < 2
    · have h' : ¬ 2 ≤ (i:ℕ) := by omega
      simp [h, h']
    · have h' : 2 ≤ (i:ℕ) := by omega
      obtain ⟨p, hp⟩ : ∃ p, (i:ℕ) = p+2 := ⟨i-2, by omega⟩
      have a1 : p+2 < N+2 := by omega
      have a2 : p+1 < N+2 := by omega
      have a3 : p < N+2 := by omega
      have := hq (p+j)
      rw [show p+j+1 = p+1+j by ring, show p+(j:ℕ)+2 = p+2+j by ring] at this
      simp only [hp, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
      simp [Finset.sum_ite_eq', a1, a2, a3, ← this]
      ring
  have := congrArg Matrix.det key
  rwa [Matrix.det_mul, Matrix.det_mul, hP, one_mul, Matrix.det_diagonal, hD] at this
set_option autoImplicit false

theorem stern_um1_extra_factor (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (t N : ℕ) (hN1 : 4 * 2^t ≤ N + 2) (hN2 : N + 2 ≤ 4 * 2^t + 1) :
    (Polynomial.X + 1) ^ (N+1) ∣ Matrix.det (Matrix.of (fun i j : Fin (N+2) => c ((i : ℕ) + (j : ℕ)))) := by
  have hex : ∀ m, ∃ q, c m + c (m+1) + c (m+2) = (Polynomial.X + 1) * q := by
    intro m
    obtain ⟨q, hq⟩ := stern_K_three_term_dvd c h0 hodd heven m
    refine ⟨Polynomial.X * (Polynomial.X - 2) * q + c (m+1) - (Polynomial.X - 2) * c m, ?_⟩
    linear_combination hq
  choose q hq using hex
  have hv : (Polynomial.X + 1 : Polynomial ℤ) ≠ 0 := Polynomial.X_add_C_ne_zero (1:ℤ)
  have c1 : c 1 = Polynomial.X := by have := hodd 0; simpa [h0] using this
  have q0 : q 0 = 2 := by
    apply mul_left_cancel₀ hv
    rw [← hq 0]
    have := heven 0
    norm_num at this ⊢
    rw [this, c1, h0]; ring
  have q1 : ∀ k, q (2*k+1) = c k + c (k+1) := by
    intro k
    apply mul_left_cancel₀ hv
    rw [← hq, hodd, show 2*k+1+1 = 2*k+2 by ring, heven, show 2*k+1+2 = 2*(k+1)+1 by ring, hodd]; ring
  have q2 : ∀ k, q (2*k+2) = q k + c (k+1) := by
    intro k
    apply mul_left_cancel₀ hv
    rw [mul_add, ← hq, ← hq, heven, show 2*k+2+1 = 2*(k+1)+1 by ring, hodd, show 2*k+2+2 = 2*(k+1)+2 by ring, heven]; ring
  let φ := Polynomial.evalRingHom (-1:ℤ)
  have hφ : φ Polynomial.X = -1 := by simp [φ]
  obtain ⟨A, B⟩ := stern_um1_int_three_term (fun m => φ (c m)) (fun m => φ (q m))
    (fun m => by have := congrArg φ (hq m); simpa [hφ] using this)
    (fun k => by simp only [q1, map_add]) (fun k => by simp only [q2, map_add])
    (by simp only [q0]; exact map_ofNat φ 2) (by simp [h0]) (by simp only [c1, hφ]) t
  have hp : 1 ≤ 2^t := Nat.one_le_two_pow
  rw [hankel_three_term_factor c q _ hq N, pow_succ]
  apply mul_dvd_mul_left
  have hroot : ∀ p : Polynomial ℤ, φ p = 0 → (Polynomial.X + 1) ∣ p := by
    intro p h
    have : Polynomial.X - Polynomial.C (-1:ℤ) ∣ p := Polynomial.dvd_iff_isRoot.2 h
    simpa using this
  apply hroot
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.1
  let a := 2 * 2^t - 1
  have ha : a + 1 = 2 * 2^t := by simp only [a]; omega
  refine ⟨fun j => (if (j:ℕ) = a then 1 else 0) + (if (j:ℕ) = a + 2^t then 1 else 0) + (if (j:ℕ) = a + 2*2^t then 1 else 0), ?_, ?_⟩
  · intro h
    have := congrFun h ⟨a, by omega⟩
    have e1 : ¬ (a = a + 2^t) := by omega
    have e2 : ¬ (a = a + 2*2^t) := by omega
    simp only [if_neg e1, if_neg e2, if_true] at this
    simp at this
  · have key : ∀ f : ℕ → ℤ, ∑ j : Fin (N+2), f j * ((if (j:ℕ) = a then 1 else 0) + (if (j:ℕ) = a + 2^t then 1 else 0) + (if (j:ℕ) = a + 2*2^t then 1 else 0)) = f a + f (a+2^t) + f (a+2*2^t) := by
      intro f
      rw [Fin.sum_univ_eq_sum_range (fun j => f j * ((if j = a then 1 else 0) + (if j = a + 2^t then 1 else 0) + (if j = a + 2*2^t then 1 else 0))) (N+2)]
      have a1 : a < N+2 := by omega
      have a2 : a + 2^t < N+2 := by omega
      have a3 : a + 2*2^t < N+2 := by omega
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, if_pos a1, if_pos a2, if_pos a3]
    funext i
    have hi := i.2
    by_cases h : (i:ℕ) < 2
    · have := key (fun j => φ (c (i+j)))
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, if_pos h, Pi.zero_apply]
      rw [this, ← add_assoc, ← add_assoc]
      exact A (i+a)
    · have := key (fun j => φ (q ((i:ℕ)-2+j)))
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, if_neg h, Pi.zero_apply]
      rw [this, ← add_assoc, ← add_assoc]
      exact B ((i:ℕ)-2+a) (by omega) (by omega)

theorem finding (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (a : ℕ) (ha : 2 ≤ a) : (Polynomial.X + 1) ^ (2 ^ a - 1) ∣ Matrix.det (Matrix.of (fun i j : Fin (2 ^ a) => c ((i : ℕ) + (j : ℕ)))) ∧ (Polynomial.X + 1) ^ (2 ^ a) ∣ Matrix.det (Matrix.of (fun i j : Fin (2 ^ a + 1) => c ((i : ℕ) + (j : ℕ)))) := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 2 := ⟨a-2, by omega⟩
  have hp : 1 ≤ 2^t := Nat.one_le_two_pow
  have e : 2^(t+2) = 4*2^t := by ring
  obtain ⟨N, hN⟩ : ∃ N, 2^(t+2) = N+2 := ⟨2^(t+2)-2, by omega⟩
  rw [hN]
  exact ⟨stern_um1_extra_factor c h0 hodd heven t N (by omega) (by omega), stern_um1_extra_factor c h0 hodd heven t (N+1) (by omega) (by omega)⟩
