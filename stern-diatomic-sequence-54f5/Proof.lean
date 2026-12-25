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

theorem hankel_det_dvd_of_three_term {R : Type*} [CommRing R] (c : ℕ → R) (P a b : R)
    (h : ∀ m, P ∣ c (m+2) + a * c (m+1) + b * c m) (n : ℕ) :
    P ^ (n-2) ∣ Matrix.det (Matrix.of (fun i j : Fin n => c ((i : ℕ) + (j : ℕ)))) := by
  have hprod : ∀ N : ℕ, P ^ (N-2) ∣ ∏ i ∈ Finset.range N, (if 2 ≤ i then P else 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ]
      rcases Nat.lt_or_ge N 2 with h | h
      · simp [show N + 1 - 2 = 0 by omega]
      · rw [if_pos h, show N + 1 - 2 = (N-2) + 1 by omega, pow_succ]
        exact mul_dvd_mul ih dvd_rfl
  choose e he using h
  let T : Matrix (Fin n) (Fin n) R := Matrix.of fun i k =>
    (if (k:ℕ) = i then 1 else 0) + (if 2 ≤ (i:ℕ) ∧ (k:ℕ) = (i:ℕ)-1 then a else 0) + (if 2 ≤ (i:ℕ) ∧ (k:ℕ) = (i:ℕ)-2 then b else 0)
  have hT : T.det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp only [T, Matrix.of_apply]
      rw [if_pos trivial, if_neg (by omega), if_neg (by omega)]; simp
    · intro i k hik
      simp only [T, Matrix.of_apply]
      have : (i:ℕ) < k := hik
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have hTH : T * Matrix.of (fun i j : Fin n => c ((i : ℕ) + (j : ℕ))) = Matrix.of fun i j : Fin n => (if 2 ≤ (i:ℕ) then P else 1) * (if 2 ≤ (i:ℕ) then e ((i:ℕ)-2+j) else c (i+j)) := by
    ext i j
    simp only [Matrix.mul_apply, T, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have key : ∀ (t : ℕ) (x : R) (Q : Prop) [Decidable Q], t < n → ∑ k : Fin n, (if Q ∧ (k:ℕ) = t then x else 0) * c (k + j) = if Q then x * c (t + j) else 0 := by
      intro t x Q _ ht
      rw [Finset.sum_eq_single ⟨t, ht⟩]
      · split_ifs <;> simp_all
      · intro k _ hk
        have : (k:ℕ) ≠ t := fun h => hk (Fin.ext h)
        simp [this]
      · simp
    have key1 : ∑ k : Fin n, (if (k:ℕ) = i then (1:R) else 0) * c (k + j) = c (i + j) := by
      have := key i 1 True i.2
      simpa using this
    rw [key1, key (i-1) a _ (by omega), key (i-2) b _ (by omega)]
    split_ifs with h2
    · rw [← he]
      have e1 : (i:ℕ) - 2 + j + 2 = i + j := by omega
      have e2 : (i:ℕ) - 2 + j + 1 = i - 1 + j := by omega
      rw [e1, e2]
    · simp
  have hdet : (Matrix.of (fun i j : Fin n => c ((i : ℕ) + (j : ℕ)))).det = (∏ i : Fin n, (if 2 ≤ (i:ℕ) then P else 1)) * (Matrix.of fun i j : Fin n => (if 2 ≤ (i:ℕ) then e ((i:ℕ)-2+j) else c (i+j))).det := by
    have hm := Matrix.det_mul_column (fun i : Fin n => if 2 ≤ (i:ℕ) then P else 1) (Matrix.of fun i j : Fin n => (if 2 ≤ (i:ℕ) then e ((i:ℕ)-2+j) else c (i+j)))
    simp only [Matrix.of_apply] at hm
    rw [← hm, ← hTH, Matrix.det_mul, hT, one_mul]
  rw [hdet]
  apply Dvd.dvd.mul_right
  rw [Fin.prod_univ_eq_prod_range (fun i => if 2 ≤ i then P else 1)]
  exact hprod n
set_option autoImplicit false

theorem finding (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (n : ℕ) (hn : 2 ≤ n) : (Polynomial.X * (Polynomial.X + 1) * (Polynomial.X - 2)) ^ (n - 2) ∣ Matrix.det (Matrix.of (fun i j : Fin n => c ((i : ℕ) + (j : ℕ)))) := by
  apply hankel_det_dvd_of_three_term c _ (-Polynomial.X) (Polynomial.X^2 - Polynomial.X - 1)
  intro m
  have := stern_K_three_term_dvd c h0 hodd heven m
  simpa [neg_mul, ← sub_eq_add_neg] using this
