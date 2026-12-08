import Mathlib

theorem goal : (
  (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in Filter.atTop,
          ∃ m : ℕ, (m : ℝ) * ((2 : ℕ) ^ t : ℕ) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t) ∧
            ∀ B ⊆ Finset.Icc 1 (2 ^ ((2 : ℕ) ^ t)),
              (¬∃ a d : ℕ, 0 < d ∧ ∀ i < 2, a + i * d ∈ B) → B.card ≤ m) ∧
        (∀ (k t : ℕ) (ε : ℝ), 0 < ε →
          (∀ B ⊆ Finset.Icc 1 (2 ^ ((2 : ℕ) ^ t)),
            (¬∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B) →
            (B.card : ℝ) * ((2 : ℕ) ^ t : ℕ) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t)) →
          ∃ m : ℕ, (m : ℝ) * ((2 : ℕ) ^ t : ℕ) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t) ∧
            ∀ B ⊆ Finset.Icc 1 (2 ^ ((2 : ℕ) ^ t)),
              (¬∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ B) → B.card ≤ m)
) := by
  have hcp : ∀ u : ℕ, Nat.cast (2 ^ u) = (2 : ℝ) ^ u := by
    intro u
    induction u with
    | zero => norm_num
    | succ u ih => rw [pow_succ, pow_succ, Nat.cast_mul, ih]; norm_num
  constructor
  · -- k = 2 case
    intro ε hε
    have key3 : ∀ u : ℕ, (2 : ℕ) * (u + 2) ≤ (2 : ℕ) ^ (u + 2) := by
      intro u
      induction u with
      | zero => norm_num
      | succ u ih =>
        rw [pow_succ]
        nlinarith [ih, Nat.one_le_pow]
    have key2 : ∀ t : ℕ, 2 ≤ t → (2 : ℕ) * t ≤ (2 : ℕ) ^ t := by
      intro t ht
      have heq : t = (t - 2) + 2 := by omega
      rw [heq]
      exact key3 (t - 2)
    have hX1 : ∀ᶠ t : ℕ in Filter.atTop,
        (1 : ℝ) ≤ ε * ((2 : ℝ) ^ ((2 : ℕ) ^ t) / ↑(2 ^ t)) := by
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (1 / ε),
        Filter.eventually_ge_atTop (2 : ℕ)] with t ht h2
      have h2t := key2 t h2
      have hsq : ((2 : ℝ) ^ t) * ((2 : ℝ) ^ t) ≤ (2 : ℝ) ^ ((2 : ℕ) ^ t) := by
        have h1 : (2 : ℝ) ^ (t + t) = (2 : ℝ) ^ t * (2 : ℝ) ^ t :=
          pow_add (a := (2 : ℝ)) (m := t) t
        have h2 : (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ (t + t) := by
          rw [show (2 : ℕ) * t = t + t by omega]
        rw [← h1, ← h2]
        exact pow_le_pow_right₀ (a := (2 : ℝ)) (le_of_lt (by norm_num : (1 : ℝ) < (2 : ℝ))) h2t
      rw [div_lt_iff₀ hε] at ht
      have h1 : (1 : ℝ) < ε * (2 : ℝ) ^ t := by linarith
      have ha : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
      have hmm : (1 : ℝ) * (2 : ℝ) ^ t ≤ (ε * (2 : ℝ) ^ t) * (2 : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right (le_of_lt h1) ha
      have hlower : ((2 : ℝ) ^ t) ≤ ε * ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
        calc (2 : ℝ) ^ t = (1 : ℝ) * (2 : ℝ) ^ t := by ring
          _ ≤ (ε * (2 : ℝ) ^ t) * (2 : ℝ) ^ t := hmm
          _ = ε * ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by ring
      have hmain : ↑(2 ^ t) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t) := by
        have hmul : ε * ((2 : ℝ) ^ t * (2 : ℝ) ^ t) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t) :=
          mul_le_mul_of_nonneg_left hsq (le_of_lt hε)
        exact le_trans hlower hmul
      have heq : ε * ((2 : ℝ) ^ ((2 : ℕ) ^ t) / ↑(2 ^ t))
          = (ε * (2 : ℝ) ^ ((2 : ℕ) ^ t)) / ↑(2 ^ t) := by ring
      rw [heq]
      have h1 : (1 : ℝ) * ↑(2 ^ t) ≤ ε * (2 : ℝ) ^ ((2 : ℕ) ^ t) := by
        rw [one_mul]; exact hmain
      exact (le_div_iff₀ (by
        have h : (0 : ℕ) < 2 ^ t := by positivity
        exact_mod_cast h)).mpr h1
    filter_upwards [hX1] with t ht1
    refine ⟨Nat.floor (ε * ((2 : ℝ) ^ ((2 : ℕ) ^ t) / ↑(2 ^ t))), ?_, ?_⟩
    · have hpos : (0 : ℝ) ≤ ε * ((2 : ℝ) ^ ((2 : ℕ) ^ t) / ↑(2 ^ t)) := by
        have hε0 : (0 : ℝ) ≤ ε := le_of_lt hε
        have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℕ) ^ t) := by positivity
        have hden : (0 : ℝ) < ↑(2 ^ t) := by positivity
        exact mul_nonneg hε0 (div_nonneg hnum (le_of_lt hden))
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le hpos) ?_) ?_
      · positivity
      · rw [hcp t]
        field_simp; linarith
    · intro B hB hBA
      have hcard : B.card ≤ 1 := by
        refine Finset.card_le_one_iff_subsingleton.mpr ?_
        intro x hx y hy
        rw [Finset.mem_coe] at hx hy
        by_contra hne
        have hlt : x < y ∨ y < x := by omega
        rcases hlt with hlt | hlt
        · refine hBA ⟨x, y - x, ⟨Nat.sub_pos_of_lt hlt, fun i hi => ?_⟩⟩
          interval_cases i
          · simpa using hx
          · rw [one_mul, Nat.add_sub_of_le (le_of_lt hlt)]; exact hy
        · refine hBA ⟨y, x - y, ⟨Nat.sub_pos_of_lt hlt, fun i hi => ?_⟩⟩
          interval_cases i
          · simpa using hy
          · rw [one_mul, Nat.add_sub_of_le (le_of_lt hlt)]; exact hx
      have hcast : (B.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      exact Nat.le_floor (by linarith [hcast, ht1])
  · -- general k case
    intro k t ε hε hyp
    refine ⟨Nat.floor (ε * ((2 : ℝ) ^ ((2 : ℕ) ^ t) / ↑(2 ^ t))), ?_, ?_⟩
    · have hpos : (0 : ℝ) ≤ ε * ((2 : ℝ) ^ ((2 : ℕ) ^ t) / ↑(2 ^ t)) := by
        have hε0 : (0 : ℝ) ≤ ε := le_of_lt hε
        have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℕ) ^ t) := by positivity
        have hden : (0 : ℝ) < ↑(2 ^ t) := by positivity
        exact mul_nonneg hε0 (div_nonneg hnum (le_of_lt hden))
      refine le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le hpos) ?_) ?_
      · positivity
      · rw [hcp t]
        field_simp; linarith
    · intro B hB hBA
      have hhyp := hyp B hB hBA
      rw [hcp t] at hhyp
      have heq : ε * ((2 : ℝ) ^ ((2 : ℕ) ^ t) / ↑(2 ^ t))
          = (ε * (2 : ℝ) ^ ((2 : ℕ) ^ t)) / ↑(2 ^ t) := by ring
      rw [heq]
      exact Nat.le_floor ((le_div_iff₀ (by
        have h : (0 : ℕ) < 2 ^ t := by positivity
        exact_mod_cast h)).mpr hhyp)
