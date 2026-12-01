import OMAStatements.S_mo_335960
import Mathlib

open OMA.S_mo_335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    simp only [fraction, partialSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add]
    field_simp [hx0]
    ring
  | succ n ih =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    set y : ℝ := (n : ℝ) + 4 - ((n : ℝ) + 2) / x
    have hy : 2 ≤ y := by
      have hdiv : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 := by
        have hpos : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
        exact div_le_div_of_nonneg_left hpos (by norm_num) hx
      simp only [y]
      linarith
    rw [fraction, ih y hy]
    have hps : partialSum (n + 2) = partialSum (n + 1) + 1 / ((n + 2).factorial : ℝ) := by
      simp only [partialSum, Finset.sum_range_succ]
    rw [hps]
    have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac_ne : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hn2_ne : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hden1 : (((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ)) ≠ 0 := by
      push_cast
      nlinarith
    have hden2 : (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ)) ≠ 0 := by
      push_cast
      nlinarith
    rw [hfac]
    have hkey :
        (y - 1) / (((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ)) =
        1 / ((n : ℝ) + 2) +
          1 / ((n : ℝ) + 2) * (x - 1) / (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ)) := by
      rw [div_eq_iff hden1]
      have h1 : (((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ)) * x =
          ((n : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ)) := by
        simp only [y]; push_cast; field_simp [hx0]; ring
      have h2 : (y - 1) * x = ((n : ℝ) + 3) * x - ((n : ℝ) + 2) := by
        simp only [y]; field_simp [hx0]; ring
      apply mul_right_cancel₀ hx0
      rw [h2, mul_assoc, h1]
      set d : ℝ := (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ))
      have hd : d ≠ 0 := hden2
      have hcalc : (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) * (x - 1) / d) * (((n : ℝ) + 2) * d) =
          d + (x - 1) := by
        field_simp [hn2_ne, hd]
      rw [hcalc]
      simp only [d]
      push_cast
      ring
    calc
      partialSum (n + 1) + 1 / ((n + 1).factorial : ℝ) * (y - 1) /
          (((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ))
        = partialSum (n + 1) + 1 / ((n + 1).factorial : ℝ) *
            ((y - 1) / (((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ))) := by ring
      _ = partialSum (n + 1) + 1 / ((n + 1).factorial : ℝ) *
            (1 / ((n : ℝ) + 2) +
              1 / ((n : ℝ) + 2) * (x - 1) / (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ))) := by
          rw [hkey]
      _ = partialSum (n + 1) + 1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) +
            1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) * (x - 1) /
              (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ)) := by
          field_simp [hfac_ne, hn2_ne, hden2]
          ring
