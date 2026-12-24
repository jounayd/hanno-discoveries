import Mathlib
theorem bala_mult (t : ℕ) (A : ℕ → ℕ) (h0 : A 0 = 1) (h1 : A 1 = 1) (h2 : A 2 = 1) (hA : ∀ N, A (N+3) = A (N+2) + t*(N+2)*(N+1)*A N) (k N : ℕ) : A (N+k) ≡ A k * A N [MOD k] := by
  have key : ∀ N, A (N+k) ≡ A k * A N [MOD k] ∧ A (N+1+k) ≡ A k * A (N+1) [MOD k] ∧ A (N+2+k) ≡ A k * A (N+2) [MOD k] := by
    intro N
    induction N with
    | zero =>
      rcases k with _ | _ | k
      · simp [h0, h1, h2, Nat.ModEq]
      · simp [Nat.modEq_one]
      · refine ⟨by simp [h0, Nat.ModEq], ?_, ?_⟩
        · have := hA k
          rw [show 0+1+(k+1+1) = k+3 by ring, show k+1+1 = k+2 by ring, this, zero_add, h1, mul_one]
          have h : t*(k+2)*(k+1)*A k ≡ 0 [MOD (k+2)] := (Nat.modEq_zero_iff_dvd).2 ⟨t*(k+1)*A k, by ring⟩
          simpa using h.add_left (A (k+2))
        · have e1 := hA k
          have e2 := hA (k+1)
          rw [show 0+2+(k+1+1) = k+1+3 by ring, show k+1+1 = k+2 by ring, e2, zero_add, h2, mul_one, show k+1+2 = k+3 by ring, e1]
          have h : t*(k+2)*(k+1)*A k + t*(k+3)*(k+1+1)*A (k+1) ≡ 0 [MOD (k+2)] := (Nat.modEq_zero_iff_dvd).2 ⟨t*(k+1)*A k + t*(k+3)*A (k+1), by ring⟩
          simpa [add_assoc] using h.add_left (A (k+2))
    | succ N ih =>
      obtain ⟨a, b, c⟩ := ih
      refine ⟨b, c, ?_⟩
      have e1 := hA (N+k)
      have e2 := hA N
      have hx : N+2+k ≡ N+2 [MOD k] := by simp [Nat.ModEq]
      have hy : N+1+k ≡ N+1 [MOD k] := by simp [Nat.ModEq]
      have h := c.add ((((Nat.ModEq.refl t).mul hx).mul hy).mul a)
      have l : A (N+1+2+k) = A (N+2+k) + t*(N+2+k)*(N+1+k)*A (N+k) := by
        rw [show N+1+2+k = N+k+3 by ring, e1, show N+k+2 = N+2+k by ring, show N+k+1 = N+1+k by ring]
      have r : A k * A (N+1+2) = A k * A (N+2) + t*(N+2)*(N+1)*(A k * A N) := by
        rw [show N+1+2 = N+3 by ring, e2]; ring
      rw [l, r]
      exact h
  exact (key N).1

theorem bala_congr (t t' : ℕ) (A B : ℕ → ℕ) (h0 : A 0 = 1) (h1 : A 1 = 1) (h2 : A 2 = 1) (hA : ∀ N, A (N+3) = A (N+2) + t*(N+2)*(N+1)*A N) (g0 : B 0 = 1) (g1 : B 1 = 1) (g2 : B 2 = 1) (hB : ∀ N, B (N+3) = B (N+2) + t'*(N+2)*(N+1)*B N) (k : ℕ) (ht : t ≡ t' [MOD k]) (N : ℕ) : A N ≡ B N [MOD k] := by
  have key : ∀ N, A N ≡ B N [MOD k] ∧ A (N+1) ≡ B (N+1) [MOD k] ∧ A (N+2) ≡ B (N+2) [MOD k] := by
    intro N
    induction N with
    | zero => simp [h0, h1, h2, g0, g1, g2, Nat.ModEq.refl]
    | succ N ih =>
      obtain ⟨a, b, c⟩ := ih
      refine ⟨b, c, ?_⟩
      rw [show N+1+2 = N+3 by ring, hA, hB]
      exact c.add (((ht.mul_right _).mul_right _).mul a)
  exact (key N).1

theorem bala_pow (k c : ℕ) (hk : 1 ≤ k) : c^(k + k.factorial) ≡ c^k [MOD k] := by
  haveI : NeZero k := ⟨by omega⟩
  have : ∃ x y : Fin (k+1), x ≠ y ∧ (c:ZMod k)^(x:ℕ) = (c:ZMod k)^(y:ℕ) := by
    apply Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin (k+1) => (c:ZMod k)^(x:ℕ))
    simp [ZMod.card]
  have : ∃ i j : ℕ, i < j ∧ j ≤ k ∧ (c:ZMod k)^i = (c:ZMod k)^j := by
    obtain ⟨x, y, hne, h⟩ := this
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨x, y, hl, by omega, h⟩
    · exact ⟨y, x, hl, by omega, h.symm⟩
  obtain ⟨i, j, hij, hj, h⟩ := this
  obtain ⟨q, hq⟩ : (j - i) ∣ k.factorial := Nat.dvd_factorial (by omega) (by omega)
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have step : ∀ q, (c:ZMod k)^(i + (j-i)*q) = (c:ZMod k)^i := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show i + (j-i)*(q+1) = (i + (j-i)*q) + (j-i) by ring, pow_add, ih, ← pow_add, show i + (j-i) = j by omega, h]
  rw [hq, show k + (j-i)*q = (i + (j-i)*q) + (k-i) by omega, pow_add, step, ← pow_add, show i + (k-i) = k by omega]

theorem bala_rec (d : ℕ → ℕ) (hd0 : d 0 = 1) (hdS : ∀ m, d (m+1) = (3*m+1)*(3*m+2)*d m) (t N : ℕ) : ∑ m ∈ Finset.range (N+4), (N+3).choose (3*m) * d m * t^m = ∑ m ∈ Finset.range (N+3), (N+2).choose (3*m) * d m * t^m + t*(N+2)*(N+1) * ∑ m ∈ Finset.range (N+1), N.choose (3*m) * d m * t^m := by
  have hch : ∀ m, (N+2).choose (3*m+2) * ((3*m+2)*(3*m+1)) = (N+2)*(N+1) * N.choose (3*m) := by
    intro m
    have a := Nat.add_one_mul_choose_eq (N+1) (3*m+1)
    have b := Nat.add_one_mul_choose_eq N (3*m)
    calc _ = ((N+1+1).choose (3*m+1+1) * (3*m+1+1)) * (3*m+1) := by ring
      _ = (N+1+1) * ((N+1).choose (3*m+1) * (3*m+1)) := by rw [← a]; ring
      _ = _ := by rw [← b]; ring
  have e1 : ∑ m ∈ Finset.range (N+3), N.choose (3*m) * d m * t^m = ∑ m ∈ Finset.range (N+1), N.choose (3*m) * d m * t^m := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (show N < 3*(N+1) by omega), Nat.choose_eq_zero_of_lt (show N < 3*(N+1+1) by omega)]
    simp
  have e2 : ∑ m ∈ Finset.range (N+3), (N+2).choose (3*m) * d m * t^m = ∑ m ∈ Finset.range (N+4), (N+2).choose (3*m) * d m * t^m := by
    rw [Finset.sum_range_succ _ (N+3), Nat.choose_eq_zero_of_lt (show N+2 < 3*(N+3) by omega)]
    simp
  rw [← e1, e2, Finset.sum_range_succ' _ (N+3), Finset.sum_range_succ' _ (N+3), Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro m _
    rw [show 3*(m+1) = 3*m+2+1 by ring, Nat.choose_succ_succ (N+2) (3*m+2), hdS]
    have := hch m
    calc _ = (N+2).choose (3*m+2+1) * ((3*m+1)*(3*m+2)*d m) * t^(m+1) + ((N+2).choose (3*m+2) * ((3*m+2)*(3*m+1))) * d m * t^(m+1) := by ring
      _ = _ := by rw [this]; ring

theorem bala_term (p : ℕ → ℚ → ℚ) (h0 : ∀ s, p 0 s = 1) (hS : ∀ (m : ℕ) (s : ℚ), p (m+1) s = s * (s + ((m:ℚ)+1))^m / ((Nat.factorial (m+1) : ℕ) : ℚ)) (d : ℕ → ℕ) (hd0 : d 0 = 1) (hdS : ∀ m, d (m+1) = (3*m+1)*(3*m+2)*d m) (m i : ℕ) (hi : 1 ≤ i) : ((Nat.factorial (3*m+i) : ℕ) : ℚ) / ((Nat.factorial i : ℕ) : ℚ) * p m ((i:ℚ)/3) = (((3*m+i-1).choose (3*m) * d m * (3*m+i)^m : ℕ) : ℚ) := by
  have hd : ∀ m, d m * (3^m * m.factorial) = (3*m).factorial := by
    intro m
    induction m with
    | zero => simp [hd0]
    | succ m ih =>
      rw [show 3*(m+1) = 3*m+1+1+1 by ring, Nat.factorial_succ (3*m+1+1), Nat.factorial_succ (3*m+1), Nat.factorial_succ (3*m), ← ih, hdS, Nat.factorial_succ m]
      ring
  obtain ⟨i, rfl⟩ : ∃ i', i = i'+1 := ⟨i-1, by omega⟩
  have hc : (3*m+i).choose (3*m) * (3*m).factorial * i.factorial = (3*m+i).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 3*m ≤ 3*m+i by omega)
    simpa using this
  rcases m with _ | m
  · rw [h0, hd0, mul_one, Nat.mul_zero, Nat.zero_add, div_self (by positivity)]
    simp
  · rw [show 3*(m+1)+(i+1)-1 = 3*(m+1)+i by omega, show 3*(m+1)+(i+1) = (3*(m+1)+i)+1 by ring, Nat.factorial_succ, ← hc, ← hd (m+1), Nat.factorial_succ i]
    have hi0 : (i.factorial : ℚ) ≠ 0 := by positivity
    rw [hS]
    have hm0 : ((m+1).factorial : ℚ) ≠ 0 := by positivity
    have e : (((i+1:ℕ):ℚ)/3 + ((m:ℚ)+1)) = (3*(m+1)+i+1)/3 := by push_cast; ring
    rw [e, div_pow]
    push_cast
    field_simp
    ring

theorem bala_final_of_diag (a : ℕ → ℚ) (A : ℕ → ℕ → ℕ) (h0 : ∀ t, A t 0 = 1) (h1 : ∀ t, A t 1 = 1) (h2 : ∀ t, A t 2 = 1) (hA : ∀ t N, A t (N+3) = A t (N+2) + t*(N+2)*(N+1)*A t N) (hd : ∀ n, 1 ≤ n → a n = ((A n (n-1) : ℕ) : ℚ)) (k : ℕ) (hk : 1 ≤ k) : ∃ N T : ℕ, 1 ≤ T ∧ ∀ n : ℕ, N ≤ n → ∃ z : ℤ, a (n + T) - a n = (k : ℚ) * (z : ℚ) := by
  refine ⟨k^2+1, k*k.factorial, Nat.mul_pos hk (Nat.factorial_pos k), fun n hn => ?_⟩
  have iter : ∀ t N j, A t (N+j*k) ≡ (A t k)^j * A t N [MOD k] := by
    intro t N j
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      have := bala_mult t (A t) (h0 t) (h1 t) (h2 t) (hA t) k (N+j*k)
      rw [show N+(j+1)*k = N+j*k+k by ring, show (A t k)^(j+1) * A t N = A t k * ((A t k)^j * A t N) by ring]
      exact this.trans (ih.mul_left _)
  obtain ⟨M, rfl⟩ : ∃ M, n = M + k*k + 1 := ⟨n-(k*k+1), by rw [pow_two] at hn; omega⟩
  have hT : M + k*k + 1 + k*k.factorial ≡ M + k*k + 1 [MOD k] := by simp [Nat.ModEq]
  have hm : A (M+k*k+1+k*k.factorial) (M+(k+k.factorial)*k) ≡ A (M+k*k+1) (M+k*k) [MOD k] :=
    (bala_congr _ _ (A _) (A _) (h0 _) (h1 _) (h2 _) (hA _) (h0 _) (h1 _) (h2 _) (hA _) k hT _).trans
      ((iter _ M _).trans (((bala_pow k _ hk).mul_right _).trans (iter _ M k).symm))
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.1 hm.symm
  refine ⟨z, ?_⟩
  rw [hd _ (by omega), hd _ (by omega), show M+k*k+1+k*k.factorial-1 = M+(k+k.factorial)*k by rw [add_mul, Nat.mul_comm k.factorial k]; omega, show M+k*k+1-1 = M+k*k by omega]
  exact_mod_cast hz

theorem bala_goal_of_diag (a : ℕ → ℚ) (hd : ∀ n, 1 ≤ n → a n = ((∑ m ∈ Finset.range (n-1+1), (n-1).choose (3*m) * (∏ j ∈ Finset.range m, (3*j+1)*(3*j+2)) * n^m : ℕ) : ℚ)) (k : ℕ) (hk : 1 ≤ k) : ∃ N T : ℕ, 1 ≤ T ∧ ∀ n : ℕ, N ≤ n → ∃ z : ℤ, a (n + T) - a n = (k : ℚ) * (z : ℚ) := by
  refine bala_final_of_diag a (fun t N => ∑ m ∈ Finset.range (N+1), N.choose (3*m) * (∏ j ∈ Finset.range m, (3*j+1)*(3*j+2)) * t^m) ?_ ?_ ?_ ?_ hd k hk
  · intro t; simp
  · intro t; norm_num [Finset.sum_range_succ, Nat.choose]
  · intro t; norm_num [Finset.sum_range_succ, Nat.choose]
  · intro t N
    exact bala_rec (fun m => ∏ j ∈ Finset.range m, (3*j+1)*(3*j+2)) (by simp) (fun m => by simp only [Finset.prod_range_succ]; ring) t N

theorem bala_abel_conv (p : ℕ → ℚ → ℚ) (h0 : ∀ s, p 0 s = 1) (hS : ∀ (m : ℕ) (s : ℚ), p (m+1) s = s * (s + ((m:ℚ)+1))^m / ((Nat.factorial (m+1) : ℕ) : ℚ)) (m : ℕ) (s t : ℚ) : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, p ij.1 s * p ij.2 t = p m (s+t) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℚ → ℚ, ∀ (m : ℕ) (s : ℚ), g m s = (s + (m:ℚ))^m / ((Nat.factorial m : ℕ) : ℚ) := ⟨fun m s => (s + (m:ℚ))^m / ((Nat.factorial m : ℕ) : ℚ), fun _ _ => rfl⟩
  have hf : ∀ m : ℕ, ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := fun m => by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : ∀ m : ℕ, ((m:ℚ) + 1) ≠ 0 := fun m => by positivity
  have ea : ∀ (m : ℕ) (s : ℚ), g (m+1) s = p (m+1) s + g m (s+1) := by
    intro m s
    rw [hg, hg, hS, Nat.factorial_succ]
    have h1 := hf m
    have h2 := hm1 m
    push_cast
    rw [show s + 1 + (m:ℚ) = s + (m+1) by ring, pow_succ]
    field_simp
    try ring
  have eb : ∀ (m : ℕ) (s : ℚ), ((m:ℚ)+1) * p (m+1) s = s * g m (s+1) := by
    intro m s
    rw [hg, hS, Nat.factorial_succ]
    have h1 := hf m
    have h2 := hm1 m
    push_cast
    rw [show s + 1 + (m:ℚ) = s + (m+1) by ring]
    field_simp
    try ring
  have ec : ∀ m : ℕ, (∀ m' ≤ m, ∀ s t : ℚ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m', p ij.1 s * p ij.2 t = p m' (s+t)) →
      ∀ s t : ℚ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, g ij.1 s * p ij.2 t = g m (s+t) := by
    intro m
    induction m with
    | zero => intro _ s t; simp [hg, h0]
    | succ m ih =>
      intro hE s t
      have h1 := hE (m+1) le_rfl s t
      have h2 := ih (fun m' hm' => hE m' (by omega)) (s+1) t
      rw [Finset.Nat.sum_antidiagonal_succ] at h1 ⊢
      have h3 : g 0 s = p 0 s := by simp [hg, h0]
      simp only [ea, add_mul, Finset.sum_add_distrib] at h1 ⊢
      rw [h2, h3, ← add_assoc, h1, show s + 1 + t = s + t + 1 by ring]
  induction m using Nat.strong_induction_on generalizing s t with
  | _ m ih =>
    cases m with
    | zero => simp [h0]
    | succ m =>
      have hc := ec m (fun m' hm' s t => ih m' (by omega) s t)
      apply mul_left_cancel₀ (hm1 m)
      rw [eb, Finset.mul_sum]
      have h1 : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (m+1), ((m:ℚ)+1) * (p ij.1 s * p ij.2 t)
        = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (m+1), ((ij.1:ℚ) * p ij.1 s) * p ij.2 t
          + ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (m+1), p ij.1 s * ((ij.2:ℚ) * p ij.2 t) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ij hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        have : (ij.1:ℚ) + ij.2 = m + 1 := by exact_mod_cast hij
        rw [← this]; ring
      rw [h1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
      have h2 : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, (((ij.1+1 : ℕ):ℚ) * p (ij.1+1) s) * p ij.2 t = s * g m (s+1+t) := by
        rw [← hc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ij _
        push_cast
        rw [eb]; ring
      have h3 : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, p ij.1 s * (((ij.2+1 : ℕ):ℚ) * p (ij.2+1) t) = t * g m (t+1+s) := by
        rw [← hc, Finset.mul_sum, ← Finset.Nat.sum_antidiagonal_swap]
        apply Finset.sum_congr rfl
        intro ij _
        simp only [Prod.fst_swap, Prod.snd_swap]
        push_cast
        rw [eb]; ring
      simp only [h2, h3]
      rw [show s + 1 + t = s + t + 1 by ring, show t + 1 + s = s + t + 1 by ring]
      push_cast
      ring

theorem bala_F_mul (p : ℕ → ℚ → ℚ) (hp : ∀ (m : ℕ) (s t : ℚ), ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, p ij.1 s * p ij.2 t = p m (s+t)) (s t : ℚ) : (PowerSeries.mk (fun j : ℕ => if j % 3 = 0 then p (j/3) s else 0)) * (PowerSeries.mk (fun j : ℕ => if j % 3 = 0 then p (j/3) t else 0)) = PowerSeries.mk (fun j : ℕ => if j % 3 = 0 then p (j/3) (s+t) else 0) := by
  ext n
  rw [PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  split_ifs with h
  · rw [← hp]
    symm
    apply Finset.sum_of_injOn (fun ij : ℕ × ℕ => (3*ij.1, 3*ij.2))
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
      omega
    · rintro ⟨a, b⟩ h1 h2
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h1
      by_cases ha : a % 3 = 0
      · exfalso; apply h2
        refine ⟨(a/3, b/3), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · simp only [Prod.mk.injEq]; omega
      · simp [ha]
    · rintro ⟨a, b⟩ _
      simp
  · apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ h1
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at h1
    by_cases ha : a % 3 = 0
    · have : b % 3 ≠ 0 := by omega
      simp [this]
    · simp [ha]

theorem bala_L_eq (p : ℕ → ℚ → ℚ) (h0 : ∀ s, p 0 s = 1) (hS : ∀ (m : ℕ) (s : ℚ), p (m+1) s = s * (s + ((m:ℚ)+1))^m / ((Nat.factorial (m+1) : ℕ) : ℚ)) (L : PowerSeries ℚ) (hL : L = PowerSeries.mk (fun j : ℕ => if j % 3 = 1 then (1 / 3 : ℚ) * (((j / 3 : ℕ) : ℚ) + 1 / 3) ^ (((j / 3 : ℕ) : ℤ) - 1) / ((Nat.factorial (j / 3) : ℕ) : ℚ) else 0)) : L = PowerSeries.X * PowerSeries.mk (fun j : ℕ => if j % 3 = 0 then p (j/3) (1/3) else 0) := by
  rw [hL]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases h : n % 3 = 0
    · rw [if_pos h, if_pos (by omega), show (n+1)/3 = n/3 by omega]
      cases n/3 with
      | zero => simp [h0]
      | succ m =>
        rw [hS, show (((m+1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring, zpow_natCast]
        push_cast
        rw [add_comm (1/3 : ℚ)]
    · rw [if_neg h, if_neg (by omega)]

theorem bala_diag_of_coeff (p : ℕ → ℚ → ℚ) (h0 : ∀ s, p 0 s = 1) (hS : ∀ (m : ℕ) (s : ℚ), p (m+1) s = s * (s + ((m:ℚ)+1))^m / ((Nat.factorial (m+1) : ℕ) : ℚ)) (d : ℕ → ℕ) (hd0 : d 0 = 1) (hdS : ∀ m, d (m+1) = (3*m+1)*(3*m+2)*d m) (L : PowerSeries ℚ) (hc : ∀ i m : ℕ, PowerSeries.coeff (3*m+i) (L^i) = p m ((i:ℚ)/3)) (hz : ∀ i n : ℕ, (∀ m, n ≠ 3*m+i) → PowerSeries.coeff n (L^i) = 0) (a : ℕ → ℚ) (ha : ∀ n : ℕ, a n = (Nat.factorial n : ℚ) * ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (L ^ i) / (Nat.factorial i : ℚ)) (n : ℕ) (hn : 1 ≤ n) : a n = ((∑ m ∈ Finset.range (n-1+1), (n-1).choose (3*m) * d m * n^m : ℕ) : ℚ) := by
  have key : ∀ m, 3*m < n → (((n-1).choose (3*m) * d m * n^m : ℕ) : ℚ) = (n.factorial : ℚ) * (PowerSeries.coeff n (L^(n-3*m)) / ((n-3*m).factorial : ℚ)) := by
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i, n = 3*m+i := ⟨n-3*m, by omega⟩
    rw [show 3*m+i-3*m = i by omega, hc, ← bala_term p h0 hS d hd0 hdS m i (by omega)]
    ring
  have lt : ∀ m, (((n-1).choose (3*m) * d m * n^m : ℕ) : ℚ) ≠ 0 → 3*m < n := by
    intro m h
    by_contra hh
    exact h (by rw [Nat.choose_eq_zero_of_lt (show n-1 < 3*m by omega)]; simp)
  rw [ha, Finset.mul_sum, Nat.cast_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ => n-3*m) ?_ ?_ ?_ ?_
  · intro m _ _
    exact Finset.mem_range.2 (by omega)
  · intro m _ h m' _ h' e
    have := lt m h
    have := lt m' h'
    omega
  · intro b hb h
    have hex : ∃ m, n = 3*m+b := by
      by_contra hne
      push Not at hne
      exact h (by rw [hz b n hne]; simp)
    obtain ⟨m, hm⟩ := hex
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact h (by rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]; simp)
    have hbm : n - 3*m = b := by omega
    refine ⟨m, Finset.mem_range.2 (by omega), ?_, hbm⟩
    rw [key m (by omega), hbm]
    exact h
  · intro m _ h
    exact key m (lt m h)
set_option autoImplicit false

theorem finding (L : PowerSeries ℚ) (hL : L = PowerSeries.mk (fun j : ℕ => if j % 3 = 1 then (1 / 3 : ℚ) * (((j / 3 : ℕ) : ℚ) + 1 / 3) ^ (((j / 3 : ℕ) : ℤ) - 1) / ((Nat.factorial (j / 3) : ℕ) : ℚ) else 0)) (a : ℕ → ℚ) (ha : ∀ n : ℕ, a n = (Nat.factorial n : ℚ) * ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff n (L ^ i) / (Nat.factorial i : ℚ)) (k : ℕ) (hk : 1 ≤ k) : ∃ N T : ℕ, 1 ≤ T ∧ ∀ n : ℕ, N ≤ n → ∃ z : ℤ, a (n + T) - a n = (k : ℚ) * (z : ℚ) := by
  obtain ⟨p, h0, hS⟩ : ∃ p : ℕ → ℚ → ℚ, (∀ s, p 0 s = 1) ∧ (∀ (m : ℕ) (s : ℚ), p (m+1) s = s * (s + ((m:ℚ)+1))^m / ((Nat.factorial (m+1) : ℕ) : ℚ)) :=
    ⟨fun m s => match m with
      | 0 => 1
      | m+1 => s * (s + ((m:ℚ)+1))^m / ((Nat.factorial (m+1) : ℕ) : ℚ), fun _ => rfl, fun _ _ => rfl⟩
  have hF : ∀ i : ℕ, (PowerSeries.mk (fun j : ℕ => if j % 3 = 0 then p (j/3) (1/3) else 0))^i = PowerSeries.mk (fun j : ℕ => if j % 3 = 0 then p (j/3) ((i:ℚ)/3) else 0) := by
    intro i
    induction i with
    | zero =>
      ext n
      rw [pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_mk]
      by_cases hn : n = 0
      · subst hn; simp [h0]
      · rw [if_neg hn]
        by_cases h3 : n % 3 = 0
        · obtain ⟨m, hm⟩ : ∃ m, n / 3 = m + 1 := ⟨n/3 - 1, by omega⟩
          rw [if_pos h3, hm, hS]; simp
        · rw [if_neg h3]
    | succ i ih =>
      rw [pow_succ, ih, bala_F_mul p (bala_abel_conv p h0 hS) ((i:ℚ)/3) (1/3)]
      have e : (i:ℚ)/3 + 1/3 = ((i+1 : ℕ):ℚ)/3 := by push_cast; ring
      rw [e]
  have hp : ∀ i : ℕ, L^i = PowerSeries.X^i * PowerSeries.mk (fun j : ℕ => if j % 3 = 0 then p (j/3) ((i:ℚ)/3) else 0) := by
    intro i
    rw [bala_L_eq p h0 hS L hL, mul_pow, hF i]
  refine bala_goal_of_diag a (fun n hn => ?_) k hk
  refine bala_diag_of_coeff p h0 hS (fun m => ∏ j ∈ Finset.range m, (3*j+1)*(3*j+2)) (by simp)
    (fun m => by simp only [Finset.prod_range_succ]; ring) L ?_ ?_ a ha n hn
  · intro i m
    rw [hp, PowerSeries.coeff_X_pow_mul', if_pos (by omega), PowerSeries.coeff_mk, if_pos (by omega)]
    have e : (3*m+i-i)/3 = m := by omega
    rw [e]
  · intro i n hn
    rw [hp, PowerSeries.coeff_X_pow_mul']
    by_cases h : i ≤ n
    · have := hn ((n-i)/3)
      rw [if_pos h, PowerSeries.coeff_mk, if_neg (by omega)]
    · rw [if_neg h]
