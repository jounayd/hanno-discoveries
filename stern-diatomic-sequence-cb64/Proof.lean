import Mathlib
set_option maxRecDepth 1000000 in
theorem pf_auto_cert : ∃ (stp : ℕ → ℕ → ℕ) (L : List (List ℕ)),
   (stp = fun S0 S1 => (List.range 81).foldl (fun acc x => bif Nat.beq ((S0 >>> x) % 2) 1 then
    (List.range 9).foldl (fun acc y => bif Nat.beq ((S1 >>> ((2*(x/27))%3+3*y+27*(x%3))) % 2) 1 then
      acc ||| (1 <<< ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))) else acc) acc else acc) 0) ∧
   (fun b : List ℕ => b ++ [(0,1),(1,1),(1,2),(1,3),(1,4)].map fun p => stp (b.getD p.1 0) (b.getD p.2 0)) [9223407221226864641, 604472709677504329220097, 2115685756986374609928199, 9223407221226864641, 1208935331253360428974081] ∈ L ∧
   ∀ s ∈ L, ([(0,1),(1,1),(1,2),(1,3),(1,4)].map (fun p => stp (s.getD p.1 0) (s.getD p.2 0)) ++ [(0,1),(0,2),(1,2),(0,4),(1,4)].map (fun p => stp (s.getD (5+p.1) 0) (s.getD p.2 0))) ∈ L ∧
     ([(0,1),(0,2),(1,2),(0,4),(1,4)].map (fun p => stp (s.getD (5+p.1) 0) (s.getD p.2 0)) ++ [(0,1),(1,1),(1,2),(1,3),(1,4)].map (fun p => stp (s.getD (5+p.1) 0) (s.getD (5+p.2) 0))) ∈ L ∧
     ∃ x ∈ List.range 81, (s.getD 0 0 >>> x) % 2 = 1 ∧ ∃ y ∈ List.range 81, (s.getD 3 0 >>> y) % 2 = 1 ∧ ((x%3)*(y%3)+(x/27)*(y/27))%3 ≠ 0 := by
  refine ⟨_, (fun (stp : ℕ → ℕ → ℕ) (b : List ℕ) => ((fun p : List (List ℕ) × List (List ℕ) =>
   (fun N => (p.1 ++ N, N)) ((p.2.flatMap fun s => (fun o => [[(0,1),(1,1),(1,2),(1,3),(1,4)].map (fun p => stp (s.getD p.1 0) (s.getD p.2 0)) ++ o, o ++ [(0,1),(1,1),(1,2),(1,3),(1,4)].map (fun p => stp (s.getD (5+p.1) 0) (s.getD (5+p.2) 0))]) ([(0,1),(0,2),(1,2),(0,4),(1,4)].map (fun p => stp (s.getD (5+p.1) 0) (s.getD p.2 0)))).foldl (fun acc s => bif p.1.contains s || acc.contains s then acc else s :: acc) []))^[10]
    ([b ++ [(0,1),(1,1),(1,2),(1,3),(1,4)].map fun p => stp (b.getD p.1 0) (b.getD p.2 0)],[b ++ [(0,1),(1,1),(1,2),(1,3),(1,4)].map fun p => stp (b.getD p.1 0) (b.getD p.2 0)])).1) (fun S0 S1 => (List.range 81).foldl (fun acc x => bif Nat.beq ((S0 >>> x) % 2) 1 then
    (List.range 9).foldl (fun acc y => bif Nat.beq ((S1 >>> ((2*(x/27))%3+3*y+27*(x%3))) % 2) 1 then
      acc ||| (1 <<< ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))) else acc) acc else acc) 0) [9223407221226864641, 604472709677504329220097, 2115685756986374609928199, 9223407221226864641, 1208935331253360428974081], rfl, ?_⟩
  decide +kernel

theorem pf_step_sound (T0 T1 T : ℕ → Prop) (S0 S1 : ℕ)
  (h0 : ∀ x < 81, (S0 >>> x) % 2 = 1 → T0 x) (h1 : ∀ x < 81, (S1 >>> x) % 2 = 1 → T1 x)
  (hr : ∀ x < 81, ∀ y < 9, T0 x → T1 ((2*(x/27))%3+3*y+27*(x%3)) → T ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))) :
  ∀ w, (((List.range 81).foldl (fun acc x => bif Nat.beq ((S0 >>> x) % 2) 1 then
    (List.range 9).foldl (fun acc y => bif Nat.beq ((S1 >>> ((2*(x/27))%3+3*y+27*(x%3))) % 2) 1 then
      acc ||| (1 <<< ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))) else acc) acc else acc) 0) >>> w) % 2 = 1 → T w := by
  have key : ∀ (l : List ℕ) (f : ℕ → ℕ → ℕ) (a : ℕ), (∀ w, (a >>> w) % 2 = 1 → T w) →
      (∀ x ∈ l, ∀ a, (∀ w, (a >>> w) % 2 = 1 → T w) → ∀ w, (f a x >>> w) % 2 = 1 → T w) →
      ∀ w, (l.foldl f a >>> w) % 2 = 1 → T w := by
    intro l f
    induction l with
    | nil => intro a ha _; simpa using ha
    | cons x l ih =>
      intro a ha hf
      exact ih (f a x) (hf x (by simp) a ha) (fun y hy => hf y (by simp [hy]))
  refine key _ _ 0 (by simp) ?_
  intro x hx a ha
  have hx' : x < 81 := by simpa using hx
  try dsimp only
  cases hb : Nat.beq ((S0 >>> x) % 2) 1 with
  | false => simpa using ha
  | true =>
    have hx1 := h0 x hx' (Nat.eq_of_beq_eq_true hb)
    simp only [cond_true]
    refine key _ _ a ha ?_
    intro y hy a' ha'
    have hy' : y < 9 := by simpa using hy
    try dsimp only
    cases hc : Nat.beq ((S1 >>> ((2*(x/27))%3+3*y+27*(x%3))) % 2) 1 with
    | false => simpa using ha'
    | true =>
      have hy1 := h1 _ (by omega) (Nat.eq_of_beq_eq_true hc)
      have := hr x hx' y hy' hx1 hy1
      simp only [cond_true]
      intro w hw
      by_cases hwe : w = ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))
      · rw [hwe]; exact this
      · apply ha' w
        rw [Nat.shiftRight_or_distrib] at hw
        have h2 : ∀ n, n % 2 = 1 ↔ n.testBit 0 = true := by intro n; simp [Nat.testBit_zero]
        rw [h2] at hw ⊢
        simp only [Nat.testBit_or, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.add_zero, Bool.or_eq_true, decide_eq_true_eq] at hw ⊢
        rcases hw with h | h
        · exact h
        · exact absurd h.symm hwe

theorem pf_auto (T : ℕ → ℕ → ℕ → Prop)
  (hb : ∀ j < 5, ∀ w < 81, (([9223407221226864641, 604472709677504329220097, 2115685756986374609928199, 9223407221226864641, 1208935331253360428974081] : List ℕ).getD j 0 >>> w) % 2 = 1 → T 1 j w)
  (he : ∀ k ≥ 1, ∀ p ∈ [(0,0,1),(1,1,1),(2,1,2),(3,1,3),(4,1,4)], ∀ x < 81, ∀ y < 9, T k p.2.1 x → T k p.2.2 ((2*(x/27))%3+3*y+27*(x%3)) → T (2*k) p.1 ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3)))
  (ho : ∀ k ≥ 1, ∀ p ∈ [(0,0,1),(1,0,2),(2,1,2),(3,0,4),(4,1,4)], ∀ x < 81, ∀ y < 9, T (k+1) p.2.1 x → T k p.2.2 ((2*(x/27))%3+3*y+27*(x%3)) → T (2*k+1) p.1 ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))) :
  ∀ n ≥ 1, ∃ x < 81, T n 0 x ∧ ∃ y < 81, T n 3 y ∧ ((x%3)*(y%3)+(x/27)*(y/27))%3 ≠ 0 := by
  obtain ⟨stp, L, hstp, hini, hL⟩ := pf_auto_cert
  have S : ∀ (T0 T1 T : ℕ → Prop) (S0 S1 : ℕ), (∀ x < 81, (S0 >>> x) % 2 = 1 → T0 x) → (∀ x < 81, (S1 >>> x) % 2 = 1 → T1 x) →
     (∀ x < 81, ∀ y < 9, T0 x → T1 ((2*(x/27))%3+3*y+27*(x%3)) → T ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))) →
     ∀ w, (stp S0 S1 >>> w) % 2 = 1 → T w := by
    rw [hstp]; exact pf_step_sound
  clear hstp
  have E : ∀ k ≥ 1, ∀ f : ℕ → ℕ, (∀ j < 5, ∀ w < 81, (f j >>> w) % 2 = 1 → T k j w) →
      ∀ j < 5, ∀ w, (([stp (f 0) (f 1), stp (f 1) (f 1), stp (f 1) (f 2), stp (f 1) (f 3), stp (f 1) (f 4)] : List ℕ).getD j 0 >>> w) % 2 = 1 → T (2*k) j w := by
    intro k hk f hf j hj
    interval_cases j
    · exact S _ _ _ _ _ (hf 0 (by omega)) (hf 1 (by omega)) (he k hk (0,0,1) (by simp))
    · exact S _ _ _ _ _ (hf 1 (by omega)) (hf 1 (by omega)) (he k hk (1,1,1) (by simp))
    · exact S _ _ _ _ _ (hf 1 (by omega)) (hf 2 (by omega)) (he k hk (2,1,2) (by simp))
    · exact S _ _ _ _ _ (hf 1 (by omega)) (hf 3 (by omega)) (he k hk (3,1,3) (by simp))
    · exact S _ _ _ _ _ (hf 1 (by omega)) (hf 4 (by omega)) (he k hk (4,1,4) (by simp))
  have O : ∀ k ≥ 1, ∀ f g : ℕ → ℕ, (∀ j < 5, ∀ w < 81, (f j >>> w) % 2 = 1 → T k j w) → (∀ j < 5, ∀ w < 81, (g j >>> w) % 2 = 1 → T (k+1) j w) →
      ∀ j < 5, ∀ w, (([stp (g 0) (f 1), stp (g 0) (f 2), stp (g 1) (f 2), stp (g 0) (f 4), stp (g 1) (f 4)] : List ℕ).getD j 0 >>> w) % 2 = 1 → T (2*k+1) j w := by
    intro k hk f g hf hg j hj
    interval_cases j
    · exact S _ _ _ _ _ (hg 0 (by omega)) (hf 1 (by omega)) (ho k hk (0,0,1) (by simp))
    · exact S _ _ _ _ _ (hg 0 (by omega)) (hf 2 (by omega)) (ho k hk (1,0,2) (by simp))
    · exact S _ _ _ _ _ (hg 1 (by omega)) (hf 2 (by omega)) (ho k hk (2,1,2) (by simp))
    · exact S _ _ _ _ _ (hg 0 (by omega)) (hf 4 (by omega)) (ho k hk (3,0,4) (by simp))
    · exact S _ _ _ _ _ (hg 1 (by omega)) (hf 4 (by omega)) (ho k hk (4,1,4) (by simp))
  have main : ∀ n ≥ 1, ∃ s ∈ L, (∀ j < 5, ∀ w < 81, (s.getD j 0 >>> w) % 2 = 1 → T n j w) ∧ (∀ j < 5, ∀ w < 81, (s.getD (5+j) 0 >>> w) % 2 = 1 → T (n+1) j w) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 2 with h | h
      · obtain rfl : n = 1 := by omega
        refine ⟨_, hini, ?_, ?_⟩
        · intro j hj w hw h
          apply hb j hj w hw
          interval_cases j <;> exact h
        · intro j hj w _ h
          apply E 1 le_rfl _ hb j hj w
          interval_cases j <;> exact h
      · obtain ⟨s, hs, h1, h2⟩ := ih (n/2) (by omega) (by omega)
        obtain ⟨a, b, _⟩ := hL s hs
        have e1 := E (n/2) (by omega) _ h1
        have e2 := E (n/2+1) (by omega) _ h2
        have o1 := O (n/2) (by omega) _ _ h1 h2
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
        · refine ⟨_, a, ?_, ?_⟩
          · intro j hj w _ h
            rw [show n = 2*(n/2) by omega]
            apply e1 j hj w
            interval_cases j <;> exact h
          · intro j hj w _ h
            rw [show n+1 = 2*(n/2)+1 by omega]
            apply o1 j hj w
            interval_cases j <;> exact h
        · refine ⟨_, b, ?_, ?_⟩
          · intro j hj w _ h
            rw [show n = 2*(n/2)+1 by omega]
            apply o1 j hj w
            interval_cases j <;> exact h
          · intro j hj w _ h
            rw [show n+1 = 2*(n/2+1) by omega]
            apply e2 j hj w
            interval_cases j <;> exact h
  intro n hn
  obtain ⟨s, hs, h1, _⟩ := main n hn
  obtain ⟨_, _, x, hx, hx1, y, hy, hy1, hxy⟩ := hL s hs
  exact ⟨x, by simpa using hx, h1 0 (by omega) x (by simpa using hx) hx1, y, by simpa using hy, h1 3 (by omega) y (by simpa using hy) hy1, hxy⟩

theorem pf_halves (a : ℕ → ZMod 3) (e : ∀ k, a (2*k) = a k) (o : ∀ k, a (2*k+1) = (-1)^k) (P : ℕ → ZMod 3) (k r : ℕ) (hr : r ≤ 1) :
  (∀ f : ℕ → ZMod 3, ∑ t ∈ Finset.range (2*k+r), f t = ∑ t ∈ Finset.range (k+r), f (2*t) + ∑ t ∈ Finset.range k, f (2*t+1)) ∧
  (∀ i, ∑ t ∈ Finset.range (2*k+r), a (2*i+t) * P t = ∑ t ∈ Finset.range (k+r), a (i+t) * P (2*t) + (-1)^i * ∑ t ∈ Finset.range k, (-1)^t * P (2*t+1)) ∧
  (∀ i, ∑ t ∈ Finset.range (2*k+r), a (2*i+1+t) * P t = (-1)^i * ∑ t ∈ Finset.range (k+r), (-1)^t * P (2*t) + ∑ t ∈ Finset.range k, a (i+1+t) * P (2*t+1)) := by
  have S : ∀ f : ℕ → ZMod 3, ∑ t ∈ Finset.range (2*k+r), f t = ∑ t ∈ Finset.range (k+r), f (2*t) + ∑ t ∈ Finset.range k, f (2*t+1) := by
    intro f
    have h0 : ∀ k, ∑ t ∈ Finset.range (2*k), f t = ∑ t ∈ Finset.range k, f (2*t) + ∑ t ∈ Finset.range k, f (2*t+1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2*(k+1) = 2*k+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · exact h0 k
    · rw [Finset.sum_range_succ, h0, Finset.sum_range_succ]; ring
  refine ⟨S, fun i => ?_, fun i => ?_⟩
  · rw [S, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mul_add, e]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show 2*i+(2*t+1) = 2*(i+t)+1 by ring, o, pow_add]; ring
  · rw [S, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show 2*i+1+2*t = 2*(i+t)+1 by ring, o, pow_add]; ring
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show 2*i+1+(2*t+1) = 2*(i+1+t) by ring, e]

theorem pf_digit_step (x y : ℕ) (c d x0 y0 x1 y1 : ZMod 3)
  (h0 : ((x%3 : ℕ) : ZMod 3) * (-y1) + ((x/3%3 : ℕ) : ZMod 3) * (c+d) + ((x/9%3 : ℕ) : ZMod 3) * x0 + ((x/27 : ℕ) : ZMod 3) * y0 = 0)
  (hy : y < 9)
  (h1 : ((((2*(x/27))%3+3*y+27*(x%3))%3 : ℕ) : ZMod 3) * y0 + ((((2*(x/27))%3+3*y+27*(x%3))/3%3 : ℕ) : ZMod 3) * (d-c) + ((((2*(x/27))%3+3*y+27*(x%3))/9%3 : ℕ) : ZMod 3) * x1 + ((((2*(x/27))%3+3*y+27*(x%3))/27 : ℕ) : ZMod 3) * y1 = 0) :
  ((((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))%3 : ℕ) : ZMod 3) * c + ((((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))/3%3 : ℕ) : ZMod 3) * d + ((((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))/9%3 : ℕ) : ZMod 3) * (x0+x1) + ((((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))/27 : ℕ) : ZMod 3) * (x0-x1) = 0 := by
  have D : ∀ A B C E : ℕ, A < 3 → B < 3 → C < 3 → (A+3*B+9*C+27*E)%3 = A ∧ (A+3*B+9*C+27*E)/3%3 = B ∧ (A+3*B+9*C+27*E)/9%3 = C ∧ (A+3*B+9*C+27*E)/27 = E := by
    intro A B C E _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨g1, g2, g3, g4⟩ := D ((x/3%3+2*(y%3))%3) ((x/3%3+y%3)%3) ((2*(x/9%3+y/3))%3) ((y/3+2*(x/9%3))%3) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  obtain ⟨k1, k2, k3, k4⟩ := D ((2*(x/27))%3) (y%3) (y/3) (x%3) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (by omega)
  have ey : (2*(x/27))%3+3*y+27*(x%3) = (2*(x/27))%3+3*(y%3)+9*(y/3)+27*(x%3) := by
    have := Nat.mod_add_div y 3
    generalize (2*(x/27))%3 = u
    generalize x%3 = v
    omega
  rw [ey, k1, k2, k3, k4] at h1
  rw [g1, g2, g3, g4]
  generalize x%3 = p at *
  generalize x/3%3 = a1 at *
  generalize x/9%3 = a2 at *
  generalize x/27 = q at *
  generalize y%3 = b1 at *
  generalize y/3 = b2 at *
  have M : ∀ n : ℕ, ((n%3 : ℕ) : ZMod 3) = n := fun n => ZMod.natCast_mod n 3
  rw [M] at h1
  rw [M, M, M, M]
  push_cast at *
  have t : (3 : ZMod 3) = 0 := by decide
  linear_combination h0 + h1 + ((b1:ZMod 3)*c + (a2+b2)*x0 - q*y0) * t

theorem pf_base_digits : 
  (∀ w < 81, (9223407221226864641 >>> w) % 2 = 1 → w%3 = 0 ∧ w/3%3 = 0 ∧ (w/9%3+w/27)%3 = 0) ∧
  (∀ w < 81, (604472709677504329220097 >>> w) % 2 = 1 → (w%3+2*(w/9%3+w/27))%3 = 0 ∧ (w/3%3+w/9%3+w/27)%3 = 0) ∧
  (∀ w < 81, (2115685756986374609928199 >>> w) % 2 = 1 → (w/3%3+w/9%3+w/27)%3 = 0) ∧
  (∀ w < 81, (1208935331253360428974081 >>> w) % 2 = 1 → (w%3+w/9%3+w/27)%3 = 0 ∧ (w/3%3+w/9%3+w/27)%3 = 0) := by
  decide +kernel

theorem pf_window_halves (a : ℕ → ZMod 3) (e : ∀ k, a (2*k) = a k) (o : ∀ k, a (2*k+1) = (-1)^k) (P : ℕ → ZMod 3) (k r : ℕ) (hr : r ≤ 1) (c d : ZMod 3) (l u l0 u0 l1 u1 : ℕ)
  (h : ∀ i, l ≤ i → i < u → ∑ t ∈ Finset.range (2*k+r), a (i+t) * P t = d + c * (-1)^i)
  (hl0 : l ≤ 2*l0) (hu0 : 2*u0 ≤ u+1) (hl1 : l+1 ≤ 2*l1) (hu1 : 2*u1 ≤ u+2) (h1 : 1 ≤ l1) :
  (∀ i, l0 ≤ i → i < u0 → ∑ t ∈ Finset.range (k+r), a (i+t) * P (2*t) = (c+d) + (-(∑ t ∈ Finset.range k, (-1)^t * P (2*t+1))) * (-1)^i) ∧
  (∀ i, l1 ≤ i → i < u1 → ∑ t ∈ Finset.range k, a (i+t) * P (2*t+1) = (d-c) + (∑ t ∈ Finset.range (k+r), (-1)^t * P (2*t)) * (-1)^i) ∧
  ∑ t ∈ Finset.range (2*k+r), P t = ∑ t ∈ Finset.range (k+r), P (2*t) + ∑ t ∈ Finset.range k, P (2*t+1) ∧
  ∑ t ∈ Finset.range (2*k+r), (-1:ZMod 3)^t * P t = ∑ t ∈ Finset.range (k+r), P (2*t) - ∑ t ∈ Finset.range k, P (2*t+1) := by
  obtain ⟨S, A, B⟩ := pf_halves a e o P k r hr
  refine ⟨fun i hi hi' => ?_, fun i hi hi' => ?_, S P, ?_⟩
  · have q := h (2*i) (by omega) (by omega)
    rw [A i, pow_mul, neg_one_sq, one_pow] at q
    linear_combination q
  · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    have q := h (2*j+1) (by omega) (by omega)
    rw [B j, pow_succ, pow_mul, neg_one_sq, one_pow] at q
    rw [pow_succ]
    linear_combination q
  · rw [S, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => by rw [pow_mul, neg_one_sq, one_pow, one_mul]
    · exact Finset.sum_congr rfl fun t _ => by rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring

theorem stern_poly3_coeff (c : ℕ → Polynomial (ZMod 3)) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) : (∀ m, (c (2*m)).coeff 0 = 1 ∧ (c (2*m+1)).coeff 0 = 0) ∧ ∃ a : ℕ → ZMod 3, a 0 = 0 ∧ (∀ k, a (2*k) = a k) ∧ (∀ k, a (2*k+1) = (-1)^k) ∧ ∀ m, a (m+2) = (c (m+2)).coeff 1 - (c m).coeff 1 := by
  have o0 : ∀ m, (c (2*m+1)).coeff 0 = 0 := by intro m; rw [hodd]; simp
  have E0 : ∀ m, (c (2*m)).coeff 0 = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | m
      · simp [h0]
      · rw [show 2*(m+1) = 2*m+2 by ring, heven, Polynomial.coeff_add]
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · rw [o0, ih k (by omega)]; simp
        · rw [o0, show 2*k+1+1 = 2*(k+1) by ring, ih (k+1) (by omega)]; simp
  refine ⟨fun m => ⟨E0 m, o0 m⟩, ?_⟩
  have b0 : (c 0).coeff 1 = 0 := by rw [h0]; simp [Polynomial.coeff_one]
  have bo : ∀ m, (c (2*m+1)).coeff 1 = (c m).coeff 0 := by
    intro m; rw [hodd]; exact Polynomial.coeff_X_mul _ 0
  have be : ∀ m, (c (2*m+2)).coeff 1 = (c (m+1)).coeff 1 + (c m).coeff 1 := by
    intro m; rw [heven, Polynomial.coeff_add]
  have b1 : (c 1).coeff 1 = 1 := by have := bo 0; rw [h0] at this; simpa using this
  refine ⟨fun m => (c m).coeff 1 - if 2 ≤ m then (c (m-2)).coeff 1 else 0, by simp [b0], ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | k
    · simp
    · have := be 0
      simp at this
      simp [this, b0, b1]
    · have h1 := be (k+1)
      have h2 := be k
      show (c (2*(k+1)+2)).coeff 1 - (if 2 ≤ 2*(k+1)+2 then (c (2*k+2)).coeff 1 else 0) = (c (k+1+1)).coeff 1 - (if 2 ≤ k+2 then (c k).coeff 1 else 0)
      rw [if_pos (show 2 ≤ 2*(k+1)+2 by omega), if_pos (show 2 ≤ k+2 by omega), h1, h2]
      ring
  · intro k
    rcases k with _ | k
    · simp [b1]
    · simp only [show 2 ≤ 2*(k+1)+1 by omega, if_true, show 2*(k+1)+1-2 = 2*k+1 by omega, bo]
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [E0, o0]; simp [pow_succ, pow_mul]
      · rw [o0, show 2*j+1+1 = 2*(j+1) by ring, E0]; simp [pow_mul]
  · intro m; simp

theorem stern_poly3_X_dvd (pf : ∀ (a : ℕ → ZMod 3) (_ : a 0 = 0) (_ : ∀ k, a (2*k) = a k) (_ : ∀ k, a (2*k+1) = (-1)^k) (n : ℕ) (_ : 2 ≤ n) (_ : n % 2 = 0) (P : ℕ → ZMod 3) (_ : ∀ i, 2 ≤ i → i < n → ∑ t ∈ Finset.range n, a (i+t) * P t = 0) (_ : ∑ t ∈ Finset.range n, P t = 0) (_ : ∑ t ∈ Finset.range n, (-1)^t * P t = 0), ∀ t < n, P t = 0)
    (c : ℕ → Polynomial (ZMod 3)) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) (k : ℕ) : ∀ (v : ℕ → Polynomial (ZMod 3)) (_ : ∀ i < n, ∑ t ∈ Finset.range n, c (i+t) * v t = 0), ∀ t < n, Polynomial.X ^ k ∣ v t := by
  obtain ⟨z, a, a0, ae, ao, ab⟩ := stern_poly3_coeff c h0 hodd heven
  have zz : ∀ m, (c (m+2)).coeff 0 = (c m).coeff 0 := by
    intro m
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [(z j).1]; exact (z (j+1)).1
    · rw [(z j).2]; exact (z (j+1)).2
  have z01 : ∀ m, (c (0+m)).coeff 0 + (c (1+m)).coeff 0 = 1 ∧ (c (0+m)).coeff 0 - (c (1+m)).coeff 0 = (-1)^m := by
    intro m
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [zero_add, add_comm 1, (z j).1, (z j).2]; simp [pow_mul]
    · rw [zero_add, show 1+(2*j+1) = 2*(j+1) by ring, (z j).2, (z (j+1)).1]; simp [pow_succ, pow_mul]
  induction k with
  | zero => intro v _ t _; simp
  | succ k ih =>
    intro v hv
    have c0 : ∀ i < n, ∑ t ∈ Finset.range n, (c (i+t)).coeff 0 * (v t).coeff 0 = 0 := by
      intro i hi
      have := congrArg (fun p => Polynomial.coeff p 0) (hv i hi)
      simpa [Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero] using this
    have c1 : ∀ i < n, ∑ t ∈ Finset.range n, ((c (i+t)).coeff 0 * (v t).coeff 1 + (c (i+t)).coeff 1 * (v t).coeff 0) = 0 := by
      intro i hi
      have := congrArg (fun p => Polynomial.coeff p 1) (hv i hi)
      simpa only [Polynomial.finsetSum_coeff, Polynomial.mul_coeff_one, Polynomial.coeff_zero] using this
    have key : ∀ t < n, (v t).coeff 0 = 0 := by
      refine pf a a0 ae ao n hn he (fun t => (v t).coeff 0) ?_ ?_ ?_
      · intro i h2 hi
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h2
        rw [← sub_eq_zero.mpr ((c1 (i+2) hi).trans (c1 i (by omega)).symm), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show i+2+t = i+t+2 by ring, ab, zz]; ring
      · have := (congrArg₂ (·+·) (c0 0 (by omega)) (c0 1 (by omega)))
        simp only [← Finset.sum_add_distrib, ← add_mul, (z01 _).1] at this
        simpa using this
      · have := (congrArg₂ (·-·) (c0 0 (by omega)) (c0 1 (by omega)))
        simp only [← Finset.sum_sub_distrib, ← sub_mul, (z01 _).2] at this
        simpa using this
    have hd : ∀ t < n, v t = Polynomial.X * (v t).divX := by
      intro t ht
      have := Polynomial.X_mul_divX_add (v t)
      rw [key t ht] at this
      simpa using this.symm
    have := ih (fun t => (v t).divX) (by
      intro i hi
      have h := hv i hi
      have : Polynomial.X * ∑ t ∈ Finset.range n, c (i+t) * (v t).divX = 0 := by
        rw [← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        conv_rhs => rw [hd t (Finset.mem_range.mp ht)]
        ring
      exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero)
    intro t ht
    rw [hd t ht, pow_succ']
    exact mul_dvd_mul_left _ (this t ht)

theorem stern_poly_even_of_pf_kernel (pf : ∀ (a : ℕ → ZMod 3) (_ : a 0 = 0) (_ : ∀ k, a (2*k) = a k) (_ : ∀ k, a (2*k+1) = (-1)^k) (n : ℕ) (_ : 2 ≤ n) (_ : n % 2 = 0) (P : ℕ → ZMod 3) (_ : ∀ i, 2 ≤ i → i < n → ∑ t ∈ Finset.range n, a (i+t) * P t = 0) (_ : ∑ t ∈ Finset.range n, P t = 0) (_ : ∑ t ∈ Finset.range n, (-1)^t * P t = 0), ∀ t < n, P t = 0)
    (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) : Matrix.det (Matrix.of (fun i j : Fin n => c ((i : ℕ) + (j : ℕ)))) ≠ 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro hdet
  let f := Polynomial.mapRingHom (Int.castRingHom (ZMod 3))
  have h1 := congrArg f hdet
  rw [RingHom.map_det, map_zero] at h1
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
  apply hv0
  let w : ℕ → Polynomial (ZMod 3) := fun t => if h : t < n then v ⟨t, h⟩ else 0
  have hw : ∀ i < n, ∑ t ∈ Finset.range n, (fun m => f (c m)) (i+t) * w t = 0 := by
    intro i hi
    have := congrFun hv ⟨i, hi⟩
    rw [Finset.sum_range]
    simpa [Matrix.mulVec, dotProduct, w] using this
  have H := fun k => stern_poly3_X_dvd pf (fun m => f (c m)) (by simp [h0]) (by intro m; simp [hodd, f]) (by intro m; simp [heven]) n hn he k w hw
  funext t
  ext k
  have := (Polynomial.X_pow_dvd_iff.mp (H (k+1) t t.2)) k (by omega)
  simpa [w] using this

theorem pf_descent (a : ℕ → ZMod 3) (e : ∀ k, a (2*k) = a k) (o : ∀ k, a (2*k+1) = (-1)^k)
  (F : ∀ n ≥ 1, ∃ a0 b0 g0 d0 a3 b3 g3 d3 : ZMod 3,
    (∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, 1 ≤ i → i < n → ∑ t ∈ Finset.range n, a (i+t) * P t = d + c * (-1)^i) → a0 * c + b0 * d + g0 * (∑ t ∈ Finset.range n, P t) + d0 * (∑ t ∈ Finset.range n, (-1)^t * P t) = 0) ∧
    (∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, 2 ≤ i → i < n+1 → ∑ t ∈ Finset.range n, a (i+t) * P t = d + c * (-1)^i) → a3 * c + b3 * d + g3 * (∑ t ∈ Finset.range n, P t) + d3 * (∑ t ∈ Finset.range n, (-1)^t * P t) = 0) ∧
    a0 * a3 + d0 * d3 ≠ 0) (n : ℕ) :
  ∀ (P : ℕ → ZMod 3), (∀ t, n ≤ t → P t = 0) → ∑ t ∈ Finset.range n, P t = 0 → ∑ t ∈ Finset.range n, (-1)^t * P t = 0 →
   ((∀ i, 1 ≤ i → i < n → ∑ t ∈ Finset.range n, a (i+t) * P t = 0) ∨ (∀ i, 2 ≤ i → i < n+1 → ∑ t ∈ Finset.range n, a (i+t) * P t = 0) ∨ (n % 2 = 0 ∧ ∀ i, 2 ≤ i → i < n → ∑ t ∈ Finset.range n, a (i+t) * P t = 0)) → ∀ t, P t = 0 := by
  have dbl : ∀ z : ZMod 3, 2 * z = 0 → z = 0 := by decide
  have aux : ∀ a0 d0 a3 d3 y0 y1 : ZMod 3, a0 * a3 + d0 * d3 ≠ 0 → a0 * -y1 + d0 * y0 = 0 → a0 * y0 + d0 * y1 = 0 → y0 = 0 ∧ y1 = 0 := by decide +kernel
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hP hx hy hw
  rcases Nat.lt_or_ge n 2 with hn | hn
  · intro t
    interval_cases n
    · exact hP t (by omega)
    · rcases t with _ | t
      · simpa using hx
      · exact hP _ (by omega)
  obtain ⟨k, r, hr, hk, rfl⟩ : ∃ k r, r ≤ 1 ∧ 1 ≤ k ∧ n = 2*k+r := ⟨n/2, n%2, by omega, by omega, by omega⟩
  have key : ∃ l1 u1, 1 ≤ l1 ∧ l1 ≤ 2 ∧ k + 1 ≤ u1 ∧ ((l1 = 1 ∧ r = 1) ∨ k+r+1 ≤ u1) ∧
     (∀ i, 1 ≤ i → i < k+r → ∑ t ∈ Finset.range (k+r), a (i+t) * P (2*t) = (0+0) + (-(∑ t ∈ Finset.range k, (-1)^t * P (2*t+1))) * (-1)^i) ∧
     (∀ i, l1 ≤ i → i < u1 → ∑ t ∈ Finset.range k, a (i+t) * P (2*t+1) = (0-0) + (∑ t ∈ Finset.range (k+r), (-1)^t * P (2*t)) * (-1)^i) := by
    rcases hw with h | h | ⟨h2, h⟩
    · have H := pf_window_halves a e o P k r hr 0 0 1 (2*k+r) 1 (k+r) 1 (k+1) (by intro i h1 h2; rw [h i h1 h2]; simp) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨1, k+1, by omega, by omega, by omega, by omega, H.1, H.2.1⟩
    · have H := pf_window_halves a e o P k r hr 0 0 2 (2*k+r+1) 1 (k+r) 2 (k+r+1) (by intro i h1 h2; rw [h i h1 h2]; simp) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨2, k+r+1, by omega, by omega, by omega, by omega, H.1, H.2.1⟩
    · have H := pf_window_halves a e o P k r hr 0 0 2 (2*k+r) 1 (k+r) 2 (k+r+1) (by intro i h1 h2; rw [h i h1 h2]; simp) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact ⟨2, k+r+1, by omega, by omega, by omega, by omega, H.1, H.2.1⟩
  obtain ⟨l1, u1, hl, hl', hu, hu', K0, K1⟩ := key
  have H := pf_window_halves a e o P k r hr 0 0 0 0 0 0 1 1 (by intro i h1 h2; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s1 := H.2.2.1
  have s2 := H.2.2.2
  rw [hx] at s1
  rw [hy] at s2
  have x0 : ∑ t ∈ Finset.range (k+r), P (2*t) = 0 := by
    apply dbl
    linear_combination -s1 - s2
  have x1 : ∑ t ∈ Finset.range k, P (2*t+1) = 0 := by rw [x0] at s1; simpa using s1.symm
  have ext : ∀ f : ℕ → ZMod 3, ∑ t ∈ Finset.range (k+r), f t * P (2*t+1) = ∑ t ∈ Finset.range k, f t * P (2*t+1) := by
    intro f
    interval_cases r
    · rfl
    · rw [Finset.sum_range_succ, hP (2*k+1) (by omega)]; simp
  have x1' : ∑ t ∈ Finset.range (k+r), P (2*t+1) = 0 := by
    have := ext (fun _ => 1); simpa [x1] using this
  obtain ⟨a0, b0, g0, d0, a3, b3, g3, d3, F0, F3, nd⟩ := F (k+r) (by omega)
  have E0 := F0 _ _ _ K0
  rw [x0] at E0
  have ys : ∑ t ∈ Finset.range (k+r), (-1)^t * P (2*t) = 0 ∧ ∑ t ∈ Finset.range k, (-1)^t * P (2*t+1) = 0 := by
    generalize hY0 : ∑ t ∈ Finset.range (k+r), (-1)^t * P (2*t) = y0 at *
    generalize hY1 : ∑ t ∈ Finset.range k, (-1)^t * P (2*t+1) = y1 at *
    have hY1' := (ext (fun t => (-1)^t)).trans hY1
    rcases hu' with ⟨rfl, rfl⟩ | hu'
    · have E1 := F0 (fun t => P (2*t+1)) y0 (0-0) (by
        intro i h1 h2; rw [← K1 i h1 (by omega)]; exact ext (fun t => a (i+t)))
      simp only [x1', hY1'] at E1
      exact aux a0 d0 a3 d3 y0 y1 nd (by linear_combination E0) (by linear_combination E1)
    · have E1 := F3 (fun t => P (2*t+1)) y0 (0-0) (by
        intro i h1 h2; rw [← K1 i (by omega) (by omega)]; exact ext (fun t => a (i+t)))
      simp only [x1', hY1'] at E1
      have t0 : (a0*a3+d0*d3) * y0 = 0 := by linear_combination d3 * E0 + a0 * E1
      have t1 : (a0*a3+d0*d3) * y1 = 0 := by linear_combination d0 * E1 - a3 * E0
      exact ⟨(mul_eq_zero.mp t0).resolve_left nd, (mul_eq_zero.mp t1).resolve_left nd⟩
  have R0 := ih (k+r) (by omega) (fun t => P (2*t)) (fun t ht => hP _ (by omega)) x0 ys.1 (Or.inl (by
    intro i h1 h2; rw [K0 i h1 h2, ys.2]; simp))
  have R1 := ih k (by omega) (fun t => P (2*t+1)) (fun t ht => hP _ (by omega)) x1 ys.2 (Or.inr (Or.inl (by
    intro i h1 h2; rw [K1 i (by omega) (by omega), ys.1]; simp)))
  intro t
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · exact R0 j
  · exact R1 j

theorem pf_functional_base (a : ℕ → ZMod 3) (a1 : a 1 = 1) (a2 : a 2 = 1) :
  ∀ j < 5, ∀ w < 81, (([9223407221226864641, 604472709677504329220097, 2115685756986374609928199, 9223407221226864641, 1208935331253360428974081] : List ℕ).getD j 0 >>> w) % 2 = 1 → 
  ∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, ([1,1,1,2,2] : List ℕ).getD j 0 ≤ i → i < 1 + ([0,1,2,1,2] : List ℕ).getD j 0 → ∑ t ∈ Finset.range 1, a (i+t) * P t = d + c * (-1)^i) → ((w%3 : ℕ) : ZMod 3) * c + ((w/3%3 : ℕ) : ZMod 3) * d + ((w/9%3 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range 1, P t) + ((w/27 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range 1, (-1)^t * P t) = 0 := by
  have cast0 : ∀ m : ℕ, m % 3 = 0 → (m : ZMod 3) = 0 := fun m h => (ZMod.natCast_eq_zero_iff m 3).mpr (Nat.dvd_of_mod_eq_zero h)
  have three : (3 : ZMod 3) = 0 := by decide
  have dbl : ∀ z : ZMod 3, 2 * z = 0 → z = 0 := by decide
  obtain ⟨B0, B1, B2, B4⟩ := pf_base_digits
  intro j hj w hw hs P c d h
  rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero, one_mul]
  have h' : ∀ i, ([1,1,1,2,2] : List ℕ).getD j 0 ≤ i → i < 1 + ([0,1,2,1,2] : List ℕ).getD j 0 → a i * P 0 = d + c * (-1)^i := by
    intro i u v; have := h i u v; rwa [Finset.sum_range_one] at this
  clear h
  generalize P 0 = z at *
  have fin0 : w%3 = 0 ∧ w/3%3 = 0 ∧ (w/9%3+w/27)%3 = 0 → ((w%3 : ℕ) : ZMod 3) * c + ((w/3%3 : ℕ) : ZMod 3) * d + ((w/9%3 : ℕ) : ZMod 3) * z + ((w/27 : ℕ) : ZMod 3) * z = 0 := by
    rintro ⟨p, q, s⟩
    have s' := cast0 _ s
    rw [Nat.cast_add] at s'
    rw [p, q, Nat.cast_zero]
    linear_combination z * s'
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl
  · exact fin0 (B0 w hw hs)
  · obtain ⟨p, q⟩ := B1 w hw hs
    have p' := cast0 _ p
    have q' := cast0 _ q
    have h1 := h' 1 (by decide) (by decide)
    rw [a1] at h1
    simp only [Nat.cast_add, Nat.cast_mul] at p' q'
    generalize ((w%3 : ℕ) : ZMod 3) = A at *
    generalize ((w/3%3 : ℕ) : ZMod 3) = B at *
    generalize ((w/9%3 : ℕ) : ZMod 3) = C at *
    generalize ((w/27 : ℕ) : ZMod 3) = D at *
    have hd : d = z + c := by linear_combination -h1
    subst hd
    push_cast at p'
    linear_combination c * p' + (z + c) * q' - c * (C + D) * three
  · have q' := cast0 _ (B2 w hw hs)
    have h1 := h' 1 (by decide) (by decide)
    have h2 := h' 2 (by decide) (by decide)
    rw [a1] at h1
    rw [a2] at h2
    have hc : c = 0 := dbl c (by linear_combination h1 - h2)
    subst hc
    simp only [Nat.cast_add] at q'
    linear_combination z * q' - ((w/3%3 : ℕ) : ZMod 3) * h1
  · exact fin0 (B0 w hw hs)
  · obtain ⟨p, q⟩ := B4 w hw hs
    have p' := cast0 _ p
    have q' := cast0 _ q
    have h2 := h' 2 (by decide) (by decide)
    rw [a2] at h2
    simp only [Nat.cast_add] at p' q'
    linear_combination c * p' + d * q' + (((w/9%3 : ℕ) : ZMod 3) + ((w/27 : ℕ) : ZMod 3)) * h2

theorem pf_functional_step (a : ℕ → ZMod 3) (e : ∀ k, a (2*k) = a k) (o : ∀ k, a (2*k+1) = (-1)^k) (k r : ℕ) (hr : r ≤ 1) (l u l0 u0 l1 u1 x y : ℕ) (hy : y < 9) (g1 : 1 ≤ l1) (g2 : l ≤ 2*l0) (g3 : 2*u0 ≤ u+1) (g4 : l+1 ≤ 2*l1) (g5 : 2*u1 ≤ u+2)
  (t0 : ∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, l0 ≤ i → i < u0 → ∑ t ∈ Finset.range (k+r), a (i+t) * P t = d + c * (-1)^i) → ((x%3 : ℕ) : ZMod 3) * c + ((x/3%3 : ℕ) : ZMod 3) * d + ((x/9%3 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range (k+r), P t) + ((x/27 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range (k+r), (-1)^t * P t) = 0)
  (z : ℕ) (hz : z = (2*(x/27))%3+3*y+27*(x%3))
  (t1 : ∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, l1 ≤ i → i < u1 → ∑ t ∈ Finset.range k, a (i+t) * P t = d + c * (-1)^i) → ((z%3 : ℕ) : ZMod 3) * c + ((z/3%3 : ℕ) : ZMod 3) * d + ((z/9%3 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range k, P t) + ((z/27 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range k, (-1)^t * P t) = 0)
  (w : ℕ) (hw : w = (x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3)) 
  (P : ℕ → ZMod 3) (c d : ZMod 3) (h : ∀ i, l ≤ i → i < u → ∑ t ∈ Finset.range (2*k+r), a (i+t) * P t = d + c * (-1)^i) : ((w%3 : ℕ) : ZMod 3) * c + ((w/3%3 : ℕ) : ZMod 3) * d + ((w/9%3 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range (2*k+r), P t) + ((w/27 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range (2*k+r), (-1)^t * P t) = 0 := by
  obtain ⟨H0, H1, H2, H3⟩ := pf_window_halves a e o P k r hr c d l u l0 u0 l1 u1 h g2 g3 g4 g5 g1
  have E0 := t0 (fun t => P (2*t)) _ _ H0
  have E1 := t1 (fun t => P (2*t+1)) _ _ H1
  rw [H2, H3]
  subst hz hw
  exact pf_digit_step x y c d _ _ _ _ E0 hy E1

theorem pf_T_closed (a : ℕ → ZMod 3) (e : ∀ k, a (2*k) = a k) (o : ∀ k, a (2*k+1) = (-1)^k) (T : ℕ → ℕ → ℕ → Prop)
  (hT : ∀ n j w, T n j w ↔ ∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, ([1,1,1,2,2] : List ℕ).getD j 0 ≤ i → i < n + ([0,1,2,1,2] : List ℕ).getD j 0 → ∑ t ∈ Finset.range n, a (i+t) * P t = d + c * (-1)^i) → ((w%3 : ℕ) : ZMod 3) * c + ((w/3%3 : ℕ) : ZMod 3) * d + ((w/9%3 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range n, P t) + ((w/27 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range n, (-1)^t * P t) = 0) :
  (∀ j < 5, ∀ w < 81, (([9223407221226864641, 604472709677504329220097, 2115685756986374609928199, 9223407221226864641, 1208935331253360428974081] : List ℕ).getD j 0 >>> w) % 2 = 1 → T 1 j w) ∧
  (∀ k ≥ 1, ∀ p ∈ [(0,0,1),(1,1,1),(2,1,2),(3,1,3),(4,1,4)], ∀ x < 81, ∀ y < 9, T k p.2.1 x → T k p.2.2 ((2*(x/27))%3+3*y+27*(x%3)) → T (2*k) p.1 ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))) ∧
  (∀ k ≥ 1, ∀ p ∈ [(0,0,1),(1,0,2),(2,1,2),(3,0,4),(4,1,4)], ∀ x < 81, ∀ y < 9, T (k+1) p.2.1 x → T k p.2.2 ((2*(x/27))%3+3*y+27*(x%3)) → T (2*k+1) p.1 ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))) := by
  have a1 : a 1 = 1 := by simpa using o 0
  have a2 : a 2 = 1 := by have := e 1; rw [a1] at this; simpa using this
  have st : ∀ k r, r ≤ 1 → ∀ j j0 j1 x y : ℕ, y < 9 → 1 ≤ ([1,1,1,2,2] : List ℕ).getD j1 0 → ([1,1,1,2,2] : List ℕ).getD j 0 ≤ 2 * ([1,1,1,2,2] : List ℕ).getD j0 0 → 2*(([0,1,2,1,2] : List ℕ).getD j0 0) + r ≤ ([0,1,2,1,2] : List ℕ).getD j 0+1 → ([1,1,1,2,2] : List ℕ).getD j 0 + 1 ≤ 2 * ([1,1,1,2,2] : List ℕ).getD j1 0 → 2*(([0,1,2,1,2] : List ℕ).getD j1 0) ≤ r+([0,1,2,1,2] : List ℕ).getD j 0+2 → T (k+r) j0 x → T k j1 ((2*(x/27))%3+3*y+27*(x%3)) → T (2*k+r) j ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3)) := by
    intro k r hr j j0 j1 x y hy g1 g2 g3 g4 g5 t0 t1
    rw [hT] at t0 t1 ⊢
    intro P c d h
    exact pf_functional_step a e o k r hr _ _ _ _ _ _ x y hy g1 g2 (by omega) g4 (by omega) t0 _ rfl t1 _ rfl P c d h
  refine ⟨?_, ?_, ?_⟩
  · intro j hj w hw hs
    rw [hT]
    exact pf_functional_base a a1 a2 j hj w hw hs
  · intro k hk p hp x _ y hy t0 t1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact st k 0 (by omega) 0 0 1 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
    · exact st k 0 (by omega) 1 1 1 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
    · exact st k 0 (by omega) 2 1 2 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
    · exact st k 0 (by omega) 3 1 3 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
    · exact st k 0 (by omega) 4 1 4 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
  · intro k hk p hp x _ y hy t0 t1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact st k 1 (by omega) 0 0 1 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
    · exact st k 1 (by omega) 1 0 2 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
    · exact st k 1 (by omega) 2 1 2 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
    · exact st k 1 (by omega) 3 0 4 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1
    · exact st k 1 (by omega) 4 1 4 x y hy (by decide) (by decide) (by decide) (by decide) (by decide) t0 t1

theorem pf_kernel_zero_of_auto (A : ∀ (T : ℕ → ℕ → ℕ → Prop)
  (_ : ∀ j < 5, ∀ w < 81, (([9223407221226864641, 604472709677504329220097, 2115685756986374609928199, 9223407221226864641, 1208935331253360428974081] : List ℕ).getD j 0 >>> w) % 2 = 1 → T 1 j w)
  (_ : ∀ k ≥ 1, ∀ p ∈ [(0,0,1),(1,1,1),(2,1,2),(3,1,3),(4,1,4)], ∀ x < 81, ∀ y < 9, T k p.2.1 x → T k p.2.2 ((2*(x/27))%3+3*y+27*(x%3)) → T (2*k) p.1 ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3)))
  (_ : ∀ k ≥ 1, ∀ p ∈ [(0,0,1),(1,0,2),(2,1,2),(3,0,4),(4,1,4)], ∀ x < 81, ∀ y < 9, T (k+1) p.2.1 x → T k p.2.2 ((2*(x/27))%3+3*y+27*(x%3)) → T (2*k+1) p.1 ((x/3%3+2*(y%3))%3+3*((x/3%3+y%3)%3)+9*((2*(x/9%3+y/3))%3)+27*((y/3+2*(x/9%3))%3))),
  ∀ n ≥ 1, ∃ x < 81, T n 0 x ∧ ∃ y < 81, T n 3 y ∧ ((x%3)*(y%3)+(x/27)*(y/27))%3 ≠ 0)
  (a : ℕ → ZMod 3) (_ : a 0 = 0) (e : ∀ k, a (2*k) = a k) (o : ∀ k, a (2*k+1) = (-1)^k) (n : ℕ) (_ : 2 ≤ n) (he : n % 2 = 0) (P : ℕ → ZMod 3) (h : ∀ i, 2 ≤ i → i < n → ∑ t ∈ Finset.range n, a (i+t) * P t = 0) (hx : ∑ t ∈ Finset.range n, P t = 0) (hy : ∑ t ∈ Finset.range n, (-1)^t * P t = 0) : ∀ t < n, P t = 0 := by
  have F : ∀ n ≥ 1, ∃ a0 b0 g0 d0 a3 b3 g3 d3 : ZMod 3,
    (∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, 1 ≤ i → i < n → ∑ t ∈ Finset.range n, a (i+t) * P t = d + c * (-1)^i) → a0 * c + b0 * d + g0 * (∑ t ∈ Finset.range n, P t) + d0 * (∑ t ∈ Finset.range n, (-1)^t * P t) = 0) ∧
    (∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, 2 ≤ i → i < n+1 → ∑ t ∈ Finset.range n, a (i+t) * P t = d + c * (-1)^i) → a3 * c + b3 * d + g3 * (∑ t ∈ Finset.range n, P t) + d3 * (∑ t ∈ Finset.range n, (-1)^t * P t) = 0) ∧
    a0 * a3 + d0 * d3 ≠ 0 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → Prop, ∀ n j w, T n j w ↔ ∀ (P : ℕ → ZMod 3) (c d : ZMod 3), (∀ i, ([1,1,1,2,2] : List ℕ).getD j 0 ≤ i → i < n + ([0,1,2,1,2] : List ℕ).getD j 0 → ∑ t ∈ Finset.range n, a (i+t) * P t = d + c * (-1)^i) → ((w%3 : ℕ) : ZMod 3) * c + ((w/3%3 : ℕ) : ZMod 3) * d + ((w/9%3 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range n, P t) + ((w/27 : ℕ) : ZMod 3) * (∑ t ∈ Finset.range n, (-1)^t * P t) = 0 := ⟨_, fun _ _ _ => Iff.rfl⟩
    obtain ⟨hb, h2, h3⟩ := pf_T_closed a e o T hT
    intro n hn
    obtain ⟨x, -, hx, y, -, hy, hne⟩ := A T hb h2 h3 n hn
    rw [hT] at hx hy
    refine ⟨((x%3 : ℕ) : ZMod 3), ((x/3%3 : ℕ) : ZMod 3), ((x/9%3 : ℕ) : ZMod 3), ((x/27 : ℕ) : ZMod 3), ((y%3 : ℕ) : ZMod 3), ((y/3%3 : ℕ) : ZMod 3), ((y/9%3 : ℕ) : ZMod 3), ((y/27 : ℕ) : ZMod 3), fun P c d h => hx P c d h, fun P c d h => hy P c d h, ?_⟩
    intro h
    apply hne
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add] at h
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp h)
  let Q : ℕ → ZMod 3 := fun t => if t < n then P t else 0
  have hQ : ∀ f : ℕ → ZMod 3, ∑ t ∈ Finset.range n, f t * Q t = ∑ t ∈ Finset.range n, f t * P t := by
    intro f
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Q, if_pos (Finset.mem_range.mp ht)]
  have hQ1 : ∑ t ∈ Finset.range n, Q t = 0 := by
    have := hQ (fun _ => 1)
    simp only [one_mul] at this
    rw [this, hx]
  have R := pf_descent a e o F n Q (fun t ht => if_neg (by omega)) hQ1 ((hQ _).trans hy)
    (Or.inr (Or.inr ⟨he, fun i h1 h2 => (hQ (fun t => a (i+t))).trans (h i h1 h2)⟩))
  intro t ht
  have := R t
  simpa only [Q, if_pos ht] using this
theorem finding (c : ℕ → Polynomial ℤ) (h0 : c 0 = 1) (hodd : ∀ m : ℕ, c (2 * m + 1) = Polynomial.X * c m) (heven : ∀ m : ℕ, c (2 * m + 2) = c (m + 1) + c m) (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) : Matrix.det (Matrix.of (fun i j : Fin n => c ((i : ℕ) + (j : ℕ)))) ≠ 0 :=
  stern_poly_even_of_pf_kernel (pf_kernel_zero_of_auto pf_auto) c h0 hodd heven n hn he
