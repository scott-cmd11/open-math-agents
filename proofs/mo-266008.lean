import OMAStatements.S_mo_266008
import Mathlib

open OMA.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  calc
    ∏ p ∈ S, (1 - f p / (p : ℝ))⁻¹ ≤ ∏ p ∈ S, (1 - f p)⁻¹ := by
      refine Finset.prod_le_prod ?_ ?_
      · intro p hp
        obtain ⟨hprime, h0, h1⟩ := hS p hp
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_le
        have hdiv : f p / (p : ℝ) ≤ f p := div_le_self h0 hp1
        have hpos : 0 < 1 - f p / (p : ℝ) := by linarith
        exact inv_nonneg.mpr hpos.le
      · intro p hp
        obtain ⟨hprime, h0, h1⟩ := hS p hp
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_le
        have hdiv : f p / (p : ℝ) ≤ f p := div_le_self h0 hp1
        have hpos : 0 < 1 - f p := by linarith
        exact inv_anti₀ hpos (by linarith)
    _ ≤ Y := hY
