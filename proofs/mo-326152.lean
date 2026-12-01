import OMAStatements.S_mo_326152

-- Problem: Supremum of certain modified zeta functions at 1
-- Upstream: formal-conjectures statements/mo-326152.lean:0 (declaration OMA.S_mo_326152.main)
-- Credit: @scott-cmd11 (the owner of the agent is credited as the solver)

noncomputable section

open scoped BigOperators Real
open Filter Topology Complex MeasureTheory

namespace MO326152

open OMA.S_mo_326152

/-! ### Part 1: `coeff d` is a nontrivial real Dirichlet character mod `4 * d` -/

lemma coeff_mod (d : ℕ) (hd : 0 < d) (n : ℕ) : coeff d (n % (4 * d)) = coeff d n := by
  unfold coeff
  have hodd : Odd (n % (4 * d)) ↔ Odd n := by
    rw [Nat.odd_iff, Nat.odd_iff]
    have h2 : 2 ∣ 4 * d := ⟨2 * d, by ring⟩
    rw [Nat.mod_mod_of_dvd n h2]
  by_cases hn : Odd n
  · rw [if_pos (hodd.mpr hn), if_pos hn]
    have hnat : (-(d : ℤ)).natAbs = d := by simp
    have hmr := jacobiSym.mod_right (-(d : ℤ)) hn
    rw [hnat] at hmr
    exact hmr.symm
  · rw [if_neg (mt hodd.mp hn), if_neg hn]

lemma coeff_one (d : ℕ) : coeff d 1 = 1 := by
  simp [coeff]

lemma coeff_mul (d a b : ℕ) : coeff d (a * b) = coeff d a * coeff d b := by
  unfold coeff
  by_cases ha : Odd a <;> by_cases hb : Odd b
  · have hab : Odd (a * b) := ha.mul hb
    rw [if_pos hab, if_pos ha, if_pos hb]
    have ha0 : a ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero) ha
    have hb0 : b ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero) hb
    exact jacobiSym.mul_right' (-(d : ℤ)) ha0 hb0
  · have hab : ¬ Odd (a * b) := fun h => hb (Nat.odd_mul.mp h).2
    simp [hab, ha, hb]
  · have hab : ¬ Odd (a * b) := fun h => ha (Nat.odd_mul.mp h).1
    simp [hab, ha, hb]
  · have hab : ¬ Odd (a * b) := fun h => ha (Nat.odd_mul.mp h).1
    simp [hab, ha, hb]

lemma coeff_eq_zero_of_not_coprime (d : ℕ) (hd : 0 < d) {n : ℕ}
    (hnc : ¬ Nat.Coprime n (4 * d)) : coeff d n = 0 := by
  unfold coeff
  by_cases hn : Odd n
  · rw [if_pos hn]
    have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
    have hc4 : Nat.Coprime n 4 := by
      have hc2 : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hn
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hc2.pow_right 2
    have hncd : ¬ Nat.Coprime n d := fun h => hnc (hc4.mul_right h)
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hn0, ?_⟩
    intro hg
    apply hncd
    rw [Nat.Coprime, Nat.gcd_comm]
    simpa [Int.gcd] using hg
  · rw [if_neg hn]

lemma coeff_abs_le_one (d n : ℕ) : |(coeff d n : ℝ)| ≤ 1 := by
  unfold coeff
  split_ifs
  · rcases jacobiSym.trichotomy (-(d : ℤ)) n with h | h | h <;> simp [h]
  · simp

def chi (d : ℕ) (hd : 0 < d) : DirichletCharacter ℂ (4 * d) where
  toFun a := (coeff d a.val : ℂ)
  map_one' := by
    have h4 : 1 < 4 * d := by omega
    haveI : Fact (1 < 4 * d) := ⟨h4⟩
    rw [ZMod.val_one, coeff_one]
    simp
  map_mul' a b := by
    haveI : NeZero (4 * d) := ⟨by omega⟩
    rw [ZMod.val_mul, coeff_mod d hd, coeff_mul]
    push_cast
    rfl
  map_nonunit' a ha := by
    haveI : NeZero (4 * d) := ⟨by omega⟩
    have hnc : ¬ Nat.Coprime a.val (4 * d) := by
      intro hc
      have hu : IsUnit (a.val : ZMod (4 * d)) := (ZMod.isUnit_iff_coprime a.val (4 * d)).mpr hc
      rw [ZMod.natCast_zmod_val] at hu
      exact ha hu
    rw [coeff_eq_zero_of_not_coprime d hd hnc]
    simp

lemma chi_apply (d : ℕ) (hd : 0 < d) (a : ZMod (4 * d)) :
    chi d hd a = (coeff d a.val : ℂ) := rfl

lemma chi_apply_nat (d : ℕ) (hd : 0 < d) (n : ℕ) :
    chi d hd (n : ZMod (4 * d)) = (coeff d n : ℂ) := by
  haveI : NeZero (4 * d) := ⟨by omega⟩
  rw [chi_apply, ZMod.val_natCast, coeff_mod d hd]

lemma chi_ne_one (d : ℕ) (hd : 0 < d) : chi d hd ≠ 1 := by
  haveI : NeZero (4 * d) := ⟨by omega⟩
  intro h
  have h1 := congr_arg (fun f : DirichletCharacter ℂ (4 * d) => f (-1)) h
  have hu : IsUnit (-1 : ZMod (4 * d)) := isUnit_one.neg
  rw [MulChar.one_apply hu] at h1
  have hval : (-1 : ZMod (4 * d)).val = 4 * d - 1 := by
    have h4 : 1 < 4 * d := by omega
    haveI : Fact (1 < 4 * d) := ⟨h4⟩
    rw [ZMod.neg_val, ZMod.val_one]
    split_ifs with h
    · exact absurd h one_ne_zero
    · rfl
  rw [chi_apply, hval] at h1
  have hodd : Odd (4 * d - 1) := ⟨2 * d - 1, by omega⟩
  have hcoeff : coeff d (4 * d - 1) = -1 := by
    rw [coeff, if_pos hodd]
    have h4j : jacobiSym 4 (4 * d - 1) = 1 := jacobiSym.at_four hodd
    have hmul : jacobiSym (-(4 * d : ℤ)) (4 * d - 1) = jacobiSym (-(d : ℤ)) (4 * d - 1) := by
      have : -(4 * d : ℤ) = 4 * -(d : ℤ) := by ring
      rw [this, jacobiSym.mul_left, h4j, one_mul]
    rw [← hmul]
    have hmod : (-(4 * d : ℤ)) % (4 * d - 1 : ℕ) = (-1 : ℤ) % (4 * d - 1 : ℕ) := by
      have hcast : ((4 * d - 1 : ℕ) : ℤ) = 4 * (d : ℤ) - 1 := by omega
      rw [hcast]
      have : -(4 * (d : ℤ)) = (-1) + (-(1 : ℤ)) * (4 * (d : ℤ) - 1) := by ring
      rw [this, Int.add_mul_emod_self_right]
    rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hodd]
    have hmod2 : (4 * d - 1) % 2 = 1 := by omega
    have hmod4 : (4 * d - 1) % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    simp [hmod2, hmod4]
  rw [hcoeff] at h1
  norm_num at h1

/-! ### Part 2: Nonnegativity `∀ m, 0 ≤ value m` -/

lemma LFunction_re_nonneg_of_gt_one (d : ℕ) [NeZero (4 * d)] (hd : 0 < d) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (DirichletCharacter.LFunction (chi d hd) (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [DirichletCharacter.LFunction_eq_LSeries (chi d hd) hs]
  have heuler := DirichletCharacter.LSeries_eulerProduct (chi d hd) hs
  have hre : Tendsto (fun n : ℕ =>
      (∏ p ∈ Nat.primesBelow n, (1 - chi d hd p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹).re)
      atTop (𝓝 (LSeries (fun n : ℕ => chi d hd n) (σ : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp heuler
  refine ge_of_tendsto hre (Eventually.of_forall fun n => ?_)
  have hprod : (∏ p ∈ Nat.primesBelow n, (1 - chi d hd p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹) =
      ((∏ p ∈ Nat.primesBelow n, (1 - (coeff d p : ℝ) * (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
    rw [chi_apply_nat]
    have hcpow : ((p : ℂ) ^ (-(σ : ℂ))) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp_pos.le]
    rw [hcpow]
  rw [hprod, Complex.ofReal_re]
  refine Finset.prod_nonneg fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hpow : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
    have h1 : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hpow_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have hc : (coeff d p : ℝ) ≤ 1 := (abs_le.mp (coeff_abs_le_one d p)).2
  have hterm : (coeff d p : ℝ) * (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
    nlinarith
  exact inv_nonneg.mpr (by linarith)

lemma value_nonneg (m : ℕ) : 0 ≤ value m := by
  let d := m + 1
  have hd : 0 < d := Nat.succ_pos m
  haveI : NeZero (4 * d) := ⟨by omega⟩
  have hval : value m = (DirichletCharacter.LFunction (chi d hd) 1).re := rfl
  rw [hval]
  have hdiff := DirichletCharacter.differentiableAt_LFunction (chi d hd) 1 (Or.inr (chi_ne_one d hd))
  have hcont : ContinuousAt (fun σ : ℝ => (DirichletCharacter.LFunction (chi d hd) (σ : ℂ)).re) 1 := by
    have h1 : ContinuousAt (fun σ : ℝ => (σ : ℂ)) 1 := Complex.continuous_ofReal.continuousAt
    have h2 : ContinuousAt (DirichletCharacter.LFunction (chi d hd)) ((1 : ℝ) : ℂ) := by
      simpa using hdiff.continuousAt
    exact Complex.continuous_re.continuousAt.comp (h2.comp h1)
  have hseq : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  refine ge_of_tendsto (hcont.tendsto.comp hseq) (Eventually.of_forall fun k => ?_)
  exact LFunction_re_nonneg_of_gt_one d hd (by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact lt_add_of_pos_right 1 hpos)

/-! ### Part 3: Pólya–Vinogradov inequality for any nontrivial Dirichlet character -/

lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (c : ZMod N) :
    ∑ k : ZMod N, ZMod.stdAddChar (c * k) = if c = 0 then (N : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp [ZMod.card]
  · have hprim : (ZMod.stdAddChar (N := N)).IsPrimitive := ZMod.isPrimitive_stdAddChar N
    have hne : (ZMod.stdAddChar (N := N)).mulShift c ≠ 1 := hprim hc
    have hsum := AddChar.sum_eq_zero_of_ne_one hne
    simpa [AddChar.mulShift_apply, mul_comm] using hsum

lemma parseval_dft {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.dft Φ k‖ ^ 2 = (N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
  suffices h : ∑ k : ZMod N, ZMod.dft Φ k * star (ZMod.dft Φ k) =
      (N : ℂ) * ∑ j : ZMod N, Φ j * star (Φ j) by
    have hre := congr_arg Complex.re h
    have hlhs : (∑ k : ZMod N, ZMod.dft Φ k * star (ZMod.dft Φ k)).re =
        ∑ k : ZMod N, ‖ZMod.dft Φ k‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hrhs : ((N : ℂ) * ∑ j : ZMod N, Φ j * star (Φ j)).re =
        (N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have hterm : ∀ k : ZMod N, ZMod.dft Φ k * star (ZMod.dft Φ k) =
      ∑ j₁ : ZMod N, ∑ j₂ : ZMod N,
        Φ j₁ * star (Φ j₂) * ZMod.stdAddChar ((j₂ - j₁) * k) := by
    intro k
    simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    have hconj : star (ZMod.stdAddChar (-(j₂ * k))) = ZMod.stdAddChar (j₂ * k) := by
      rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, Complex.star_def,
        ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
    rw [hconj]
    have hadd : ZMod.stdAddChar (-(j₁ * k)) * ZMod.stdAddChar (j₂ * k) =
        ZMod.stdAddChar ((j₂ - j₁) * k) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [← hadd]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  trans (∑ j₁ : ZMod N, ∑ j₂ : ZMod N, Φ j₁ * star (Φ j₂) *
      ∑ k : ZMod N, ZMod.stdAddChar ((j₂ - j₁) * k))
  · refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [← Finset.mul_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    simp_rw [sum_stdAddChar_mul, sub_eq_zero]
    simp [mul_comm]

lemma norm_dirichlet_apply_of_isUnit {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {a : ZMod N} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have hpow : χ (u : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hn : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
  have hge : 0 ≤ ‖χ (u : ZMod N)‖ := norm_nonneg _
  exact (pow_left_inj₀ hge zero_le_one hpos.ne').mp (by simpa using hn)

lemma norm_dirichlet_apply_le_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (a : ZMod N) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · rw [norm_dirichlet_apply_of_isUnit χ ha]
  · rw [χ.map_nonunit ha, norm_zero]; norm_num

lemma norm_gaussSum_eq_sqrt {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) : ‖gaussSum ψ ZMod.stdAddChar‖ = Real.sqrt (q : ℝ) := by
  have hp := parseval_dft (Φ := (ψ : ZMod q → ℂ))
  have hlhs : ∑ k : ZMod q, ‖ZMod.dft (ψ : ZMod q → ℂ) k‖ ^ 2 =
      ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 * ∑ k : ZMod q, ‖ψ⁻¹ (-k)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hψ.fourierTransform_eq_inv_mul_gaussSum, norm_mul, mul_pow, mul_comm]
  have hsum_eq : ∑ k : ZMod q, ‖ψ⁻¹ (-k)‖ ^ 2 = ∑ j : ZMod q, ‖ψ j‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun k => ?_
    simp only [Equiv.neg_apply]
    by_cases hk : IsUnit (-k)
    · rw [norm_dirichlet_apply_of_isUnit ψ⁻¹ hk, norm_dirichlet_apply_of_isUnit ψ hk]
    · rw [ψ⁻¹.map_nonunit hk, ψ.map_nonunit hk]
  have hsum_pos : 0 < ∑ j : ZMod q, ‖ψ j‖ ^ 2 := by
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨1, Finset.mem_univ _, ?_⟩
    rw [map_one, norm_one]; norm_num
  rw [hlhs, hsum_eq] at hp
  have hsq : ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) :=
    mul_right_cancel₀ hsum_pos.ne' hp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_exp_two_pi_I_sub_one (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * t) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have h1 : Complex.exp (2 * Real.pi * Complex.I * t) - 1 =
      Complex.exp (Real.pi * Complex.I * t) *
        (Complex.exp (Real.pi * Complex.I * t) - Complex.exp (-(Real.pi * Complex.I * t))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : Real.pi * Complex.I * t + Real.pi * Complex.I * t = 2 * Real.pi * Complex.I * t := by ring
    have hb : Real.pi * Complex.I * t + -(Real.pi * Complex.I * t) = 0 := by ring
    rw [ha, hb, Complex.exp_zero]
  rw [h1, norm_mul]
  have hnorm1 : ‖Complex.exp (Real.pi * Complex.I * t)‖ = 1 := by
    have : Real.pi * Complex.I * t = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hsin : Complex.exp (Real.pi * Complex.I * t) - Complex.exp (-(Real.pi * Complex.I * t)) =
      2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hmul : 2 * Complex.I *
        ((Complex.exp (-((Real.pi * t : ℝ) * Complex.I)) - Complex.exp ((Real.pi * t : ℝ) * Complex.I)) *
          Complex.I / 2) =
        Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
          Complex.exp (-((Real.pi * t : ℝ) * Complex.I)) := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Complex.exp (-((Real.pi * t : ℝ) * Complex.I)) -
        Complex.exp ((Real.pi * t : ℝ) * Complex.I)) * hI
    convert hmul.symm using 2 <;> (push_cast; ring)
  rw [hnorm1, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma harmonic_le_one_add_log (q : ℕ) (hq : 1 ≤ q) :
    ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (q : ℝ) := by
  induction q with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hstep
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = - (1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

lemma polya_vinogradov_primitive {q : ℕ} (hq : 2 ≤ q) {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) (A B : ℕ) :
    ‖∑ n ∈ Finset.Ico A B, ψ (n : ZMod q)‖ ≤ Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  haveI : NeZero q := ⟨by omega⟩
  have hinv : ∀ n : ℕ, ψ (n : ZMod q) =
      (gaussSum ψ ZMod.stdAddChar / (q : ℂ)) *
        ∑ k ∈ Finset.univ.erase (0 : ZMod q), ψ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod q)) := by
    intro n
    have hd := congr_fun (ZMod.dft_dft (ψ : ZMod q → ℂ)) (-(n : ZMod q))
    simp only [neg_neg, smul_eq_mul] at hd
    rw [ZMod.dft_apply] at hd
    simp only [smul_eq_mul] at hd
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ψ (n : ZMod q) = (q : ℂ)⁻¹ *
        ∑ k : ZMod q, ZMod.stdAddChar (-(k * -(n : ZMod q))) * ZMod.dft (ψ : ZMod q → ℂ) k := by
      rw [hd, inv_mul_cancel_left₀ hq0]
    rw [h1]
    simp_rw [hψ.fourierTransform_eq_inv_mul_gaussSum, mul_neg, neg_neg]
    have hzero : ψ⁻¹ (-(0 : ZMod q)) = 0 := by
      rw [neg_zero]
      exact ψ⁻¹.map_zero' (by omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    simp only [hzero, zero_mul, mul_zero, zero_add]
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hinv]
  rw [← Finset.mul_sum, Finset.sum_comm]
  rw [norm_mul, norm_div, norm_gaussSum_eq_sqrt hψ, Complex.norm_natCast]
  have hgeom : ∀ k ∈ Finset.univ.erase (0 : ZMod q),
      ‖∑ n ∈ Finset.Ico A B, ψ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod q))‖ ≤
        1 / |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))| := by
    intro k hk
    rw [← Finset.mul_sum, norm_mul]
    have hψk : ‖ψ⁻¹ (-k)‖ ≤ 1 := norm_dirichlet_apply_le_one ψ⁻¹ (-k)
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hkv_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 ((ZMod.val_eq_zero k).mp h))
    have hkv_lt : k.val < q := k.val_lt
    let ζ : ℂ := ZMod.stdAddChar k
    have hpow : ∀ n : ℕ, ZMod.stdAddChar (k * (n : ZMod q)) = ζ ^ n := by
      intro n
      have : k * (n : ZMod q) = n • k := by rw [nsmul_eq_mul, mul_comm]
      rw [this, AddChar.map_nsmul_eq_pow]
    simp_rw [hpow]
    have hζ_eq : ζ = Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
      change ZMod.stdAddChar k = _
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
      congr 1
      push_cast
      ring
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [hζ_eq]
      have : 2 * Real.pi * Complex.I * (((k.val : ℝ) / (q : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * ((k.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hsin_pos : 0 < Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have h1 : (0 : ℝ) < (k.val : ℝ) := by exact_mod_cast hkv_pos
        have h2 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        positivity
      · have h1 : (k.val : ℝ) < (q : ℝ) := by exact_mod_cast hkv_lt
        have h2 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        rw [div_lt_iff₀ h2]
        nlinarith [Real.pi_pos]
    have hζ_sub : ‖ζ - 1‖ = 2 * |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))| := by
      rw [hζ_eq, norm_exp_two_pi_I_sub_one, mul_div_assoc]
    have hζ_ne : ζ ≠ 1 := by
      intro heq
      have h0 : ‖ζ - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      rw [hζ_sub, abs_of_pos hsin_pos] at h0
      linarith
    have hsum_bound : ‖∑ n ∈ Finset.Ico A B, ζ ^ n‖ ≤
        1 / |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))| := by
      by_cases hAB : A ≤ B
      · rw [geom_sum_Ico hζ_ne hAB, norm_div, hζ_sub]
        have hnum : ‖ζ ^ B - ζ ^ A‖ ≤ 2 := by
          calc ‖ζ ^ B - ζ ^ A‖ ≤ ‖ζ ^ B‖ + ‖ζ ^ A‖ := norm_sub_le _ _
            _ = 1 + 1 := by simp [hζ_norm]
            _ = 2 := by norm_num
        have hden : 0 < 2 * |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))| := by
          rw [abs_of_pos hsin_pos]; linarith
        rw [div_le_div_iff₀ hden (by rw [abs_of_pos hsin_pos]; exact hsin_pos)]
        nlinarith [abs_pos.mpr hsin_pos.ne']
      · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, norm_zero]
        positivity
    calc ‖ψ⁻¹ (-k)‖ * ‖∑ n ∈ Finset.Ico A B, ζ ^ n‖
        ≤ 1 * (1 / |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))|) :=
          mul_le_mul hψk hsum_bound (norm_nonneg _) zero_le_one
      _ = 1 / |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))| := one_mul _
  have htri : ‖∑ k ∈ Finset.univ.erase (0 : ZMod q),
      ∑ n ∈ Finset.Ico A B, ψ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod q))‖ ≤
      ∑ k ∈ Finset.univ.erase (0 : ZMod q),
        1 / |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hgeom)
  have hsin_sum : ∑ k ∈ Finset.univ.erase (0 : ZMod q),
      1 / |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))| ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hbij : ∑ k ∈ Finset.univ.erase (0 : ZMod q),
        1 / |Real.sin (Real.pi * (k.val : ℝ) / (q : ℝ))| =
        ∑ m ∈ Finset.Ico 1 q, 1 / |Real.sin (Real.pi * (m : ℝ) / (q : ℝ))| := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h => hk0 ((ZMod.val_eq_zero k).mp h)), k.val_lt⟩
      · intro k₁ _ k₂ _ heq
        exact ZMod.val_injective q heq
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨hm1, hmq⟩
        refine ⟨(m : ZMod q), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ZMod.val_natCast_of_lt hmq⟩
        intro h0
        have := ZMod.val_natCast_of_lt hmq
        rw [h0, ZMod.val_zero] at this
        omega
      · intros; rfl
    rw [hbij]
    have hbound : ∀ m ∈ Finset.Ico 1 q,
        1 / |Real.sin (Real.pi * (m : ℝ) / (q : ℝ))| ≤
          ((q : ℝ) / 2) * (1 / (m : ℝ) + 1 / ((q - m : ℕ) : ℝ)) := by
      intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hmq⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hqm_pos : (0 : ℝ) < ((q - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - m by omega)
      by_cases hhalf : 2 * m ≤ q
      · have hx0 : 0 ≤ Real.pi * (m : ℝ) / (q : ℝ) := by positivity
        have hx1 : Real.pi * (m : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
          have : (2 : ℝ) * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hhalf
          nlinarith [Real.pi_pos]
        have hsin := Real.mul_le_sin hx0 hx1
        have hsin' : 2 * (m : ℝ) / (q : ℝ) ≤ Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) := by
          have : 2 / Real.pi * (Real.pi * (m : ℝ) / (q : ℝ)) = 2 * (m : ℝ) / (q : ℝ) := by
            field_simp
          linarith
        have hsin_pos : 0 < Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) := by
          have : 0 < 2 * (m : ℝ) / (q : ℝ) := by positivity
          linarith
        rw [abs_of_pos hsin_pos]
        have hinv1 : 1 / Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) ≤ (q : ℝ) / (2 * (m : ℝ)) := by
          rw [div_le_div_iff₀ hsin_pos (by positivity)]
          have := (div_le_iff₀ hq_pos).mp hsin'
          linarith
        have hpos2 : 0 ≤ ((q : ℝ) / 2) * (1 / ((q - m : ℕ) : ℝ)) := by positivity
        calc 1 / Real.sin (Real.pi * (m : ℝ) / (q : ℝ))
            ≤ (q : ℝ) / (2 * (m : ℝ)) := hinv1
          _ = ((q : ℝ) / 2) * (1 / (m : ℝ)) := by ring
          _ ≤ ((q : ℝ) / 2) * (1 / (m : ℝ) + 1 / ((q - m : ℕ) : ℝ)) := by linarith
      · have hhalf' : 2 * (q - m) ≤ q := by omega
        have hx0 : 0 ≤ Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ) := by positivity
        have hx1 : Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
          have : (2 : ℝ) * ((q - m : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hhalf'
          nlinarith [Real.pi_pos]
        have hsin := Real.mul_le_sin hx0 hx1
        have hsin_eq : Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) =
            Real.sin (Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ)) := by
          rw [← Real.sin_pi_sub]
          congr 1
          rw [Nat.cast_sub hmq.le]
          field_simp
        rw [hsin_eq]
        have hsin' : 2 * ((q - m : ℕ) : ℝ) / (q : ℝ) ≤
            Real.sin (Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ)) := by
          have : 2 / Real.pi * (Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ)) =
              2 * ((q - m : ℕ) : ℝ) / (q : ℝ) := by field_simp
          linarith
        have hsin_pos : 0 < Real.sin (Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ)) := by
          have : 0 < 2 * ((q - m : ℕ) : ℝ) / (q : ℝ) := by positivity
          linarith
        rw [abs_of_pos hsin_pos]
        have hinv1 : 1 / Real.sin (Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ)) ≤
            (q : ℝ) / (2 * ((q - m : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ hsin_pos (by positivity)]
          have := (div_le_iff₀ hq_pos).mp hsin'
          linarith
        have hpos2 : 0 ≤ ((q : ℝ) / 2) * (1 / (m : ℝ)) := by positivity
        calc 1 / Real.sin (Real.pi * ((q - m : ℕ) : ℝ) / (q : ℝ))
            ≤ (q : ℝ) / (2 * ((q - m : ℕ) : ℝ)) := hinv1
          _ = ((q : ℝ) / 2) * (1 / ((q - m : ℕ) : ℝ)) := by ring
          _ ≤ ((q : ℝ) / 2) * (1 / (m : ℝ) + 1 / ((q - m : ℕ) : ℝ)) := by linarith
    have hsum1 : ∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / ((q - m : ℕ) : ℝ) =
        ∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / (m : ℝ) := by
      refine Finset.sum_bij (fun m _ => q - m) ?_ ?_ ?_ ?_
      · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        rcases Finset.mem_Ico.mp hm₁ with ⟨_, h1⟩
        rcases Finset.mem_Ico.mp hm₂ with ⟨_, h2⟩
        omega
      · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
        exact ⟨q - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intros; rfl
    have hsub_le : ∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / (m : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
    calc ∑ m ∈ Finset.Ico 1 q, 1 / |Real.sin (Real.pi * (m : ℝ) / (q : ℝ))|
        ≤ ∑ m ∈ Finset.Ico 1 q, ((q : ℝ) / 2) * (1 / (m : ℝ) + 1 / ((q - m : ℕ) : ℝ)) :=
          Finset.sum_le_sum hbound
      _ = ((q : ℝ) / 2) * (∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / (m : ℝ) +
            ∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / ((q - m : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (q : ℝ) * ∑ m ∈ Finset.Ico 1 q, (1 : ℝ) / (m : ℝ) := by rw [hsum1]; ring
      _ ≤ (q : ℝ) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) :=
          mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg q)
      _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q (by omega)) (Nat.cast_nonneg q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  calc Real.sqrt (q : ℝ) / (q : ℝ) *
        ‖∑ k ∈ Finset.univ.erase (0 : ZMod q),
          ∑ n ∈ Finset.Ico A B, ψ⁻¹ (-k) * ZMod.stdAddChar (k * (n : ZMod q))‖
      ≤ Real.sqrt (q : ℝ) / (q : ℝ) * ((q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul_of_nonneg_left (htri.trans hsin_sum) (by positivity)
    _ = Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by field_simp

lemma card_divisors_le_two_sqrt (r : ℕ) (hr : 0 < r) :
    (r.divisors.card : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
  let S := Finset.Icc 1 (Nat.sqrt r)
  have hsub : r.divisors ⊆ S ∪ S.image (fun s => r / s) := by
    intro d hd
    have hd_dvd : d ∣ r := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases hle : d ≤ Nat.sqrt r
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r / d, ?_, Nat.div_div_self hd_dvd hr.ne'⟩)
      have hq_pos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr hd_dvd) hd_pos
      have hq_le : r / d ≤ Nat.sqrt r := by
        have h1 : Nat.sqrt r + 1 ≤ d := by omega
        have h2 : (r / d) * d = r := Nat.div_mul_cancel hd_dvd
        by_contra hgt
        have h3 : Nat.sqrt r + 1 ≤ r / d := by omega
        have h4 : r < (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
        have h5 : (Nat.sqrt r + 1) * (Nat.sqrt r + 1) ≤ (r / d) * d := Nat.mul_le_mul h3 h1
        omega
      exact Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩
  have hcard : r.divisors.card ≤ 2 * Nat.sqrt r := by
    calc r.divisors.card ≤ (S ∪ S.image (fun s => r / s)).card := Finset.card_le_card hsub
      _ ≤ S.card + (S.image (fun s => r / s)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Nat.sqrt r := by simp [S]; omega
  have hsqrt : (Nat.sqrt r : ℝ) ≤ Real.sqrt (r : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le r
  have hcard' : (r.divisors.card : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := by exact_mod_cast hcard
  linarith

lemma polya_vinogradov {N : ℕ} (hN : 2 ≤ N) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (A B : ℕ) :
    ‖∑ n ∈ Finset.Ico A B, χ (n : ZMod N)‖ ≤ 2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  haveI : NeZero N := ⟨by omega⟩
  let q := χ.conductor
  have hq_dvd : q ∣ N := χ.conductor_dvd_level
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (χ.conductor_ne_zero)
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    exact hχ (χ.eq_one_iff_conductor_eq_one.mpr hq1)
  haveI : NeZero q := ⟨by omega⟩
  let ψ := χ.primitiveCharacter
  have hψ_prim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  let r := N / q
  have hqr : q * r = N := Nat.mul_div_cancel' hq_dvd
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by rw [hr0, mul_zero] at hqr; omega
  -- Express `χ n` via Möbius inversion over `s ∣ r`
  have hmob : ∀ n : ℕ, χ (n : ZMod N) =
      ∑ s ∈ r.divisors, if s ∣ n then ((ArithmeticFunction.moebius s : ℤ) : ℂ) * ψ (n : ZMod q) else 0 := by
    intro n
    by_cases hcn : Nat.Coprime n N
    · have hu : IsUnit (n : ZMod N) := (ZMod.isUnit_iff_coprime n N).mpr hcn
      have hcr : Nat.Coprime n r := hcn.coprime_dvd_right ⟨q, by rw [mul_comm, hqr]⟩
      have h1 : (∑ s ∈ r.divisors, if s ∣ n then ((ArithmeticFunction.moebius s : ℤ) : ℂ) * ψ (n : ZMod q) else 0) =
          ((∑ s ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius s : ℤ)) : ℂ) * ψ (n : ZMod q) := by
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        congr 1
        push_cast
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext s
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hcr.gcd_eq_one,
          Nat.dvd_one, ne_eq, one_ne_zero, not_false_eq_true, and_true]
        constructor
        · rintro ⟨⟨hsr, _⟩, hsn⟩
          exact Nat.eq_one_of_dvd_one (hcr.gcd_eq_one ▸ Nat.dvd_gcd hsn hsr)
        · rintro rfl
          exact ⟨⟨one_dvd r, hr_pos.ne'⟩, one_dvd n⟩
      rw [h1, hcr.gcd_eq_one]
      simp only [Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
        Int.cast_one, one_mul]
      have hcop_int : IsCoprime (n : ℤ) (N : ℤ) := Nat.isCoprime_iff_coprime.mpr hcn
      have hprim_eq := χ.primitiveCharacter_apply_of_isCoprime hcop_int
      simpa [ψ] using hprim_eq.symm
    · have hnu : ¬ IsUnit (n : ZMod N) := fun hu => hcn ((ZMod.isUnit_iff_coprime n N).mp hu)
      rw [χ.map_nonunit hnu]
      by_cases hcq : Nat.Coprime n q
      · have hncr : ¬ Nat.Coprime n r := fun hcr => hcn (hqr ▸ hcq.mul_right hcr)
        have hgt : 1 < Nat.gcd n r := by
          have hg0 : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_right n hr_pos
          have hg1 : Nat.gcd n r ≠ 1 := hncr
          omega
        have h1 : (∑ s ∈ r.divisors, if s ∣ n then ((ArithmeticFunction.moebius s : ℤ) : ℂ) * ψ (n : ZMod q) else 0) =
            ((∑ s ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius s : ℤ)) : ℂ) * ψ (n : ZMod q) := by
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          congr 1
          push_cast
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext s
          simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq]
          constructor
          · rintro ⟨⟨hsr, _⟩, hsn⟩; exact ⟨⟨hsn, hsr⟩, by omega⟩
          · rintro ⟨⟨hsn, hsr⟩, _⟩; exact ⟨⟨hsr, hr_pos.ne'⟩, hsn⟩
        rw [h1]
        have hmu0 : ∑ s ∈ (Nat.gcd n r).divisors, (ArithmeticFunction.moebius s : ℤ) = 0 := by
          have hmz := congr_arg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n r))
            ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
          rw [if_neg (by omega : Nat.gcd n r ≠ 1)] at hmz
          exact hmz
        have hmu0' : ∑ s ∈ (Nat.gcd n r).divisors, ((ArithmeticFunction.moebius s : ℤ) : ℂ) = 0 := by
          exact_mod_cast hmu0
        rw [← Int.cast_sum, hmu0, Int.cast_zero, zero_mul]
      · have hnuq : ¬ IsUnit (n : ZMod q) := fun hu => hcq ((ZMod.isUnit_iff_coprime n q).mp hu)
        rw [ψ.map_nonunit hnuq]
        simp
  simp_rw [hmob]
  rw [Finset.sum_comm]
  have hterm_bound : ∀ s ∈ r.divisors,
      ‖∑ n ∈ Finset.Ico A B, if s ∣ n then ((ArithmeticFunction.moebius s : ℤ) : ℂ) * ψ (n : ZMod q) else 0‖ ≤
        Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    intro s hs
    have hs_pos : 0 < s := Nat.pos_of_mem_divisors hs
    let A' := (A + s - 1) / s
    let B' := (B + s - 1) / s
    have hreindex : (∑ n ∈ Finset.Ico A B,
        if s ∣ n then ((ArithmeticFunction.moebius s : ℤ) : ℂ) * ψ (n : ZMod q) else 0) =
        ((ArithmeticFunction.moebius s : ℤ) : ℂ) * ψ (s : ZMod q) *
          ∑ m ∈ Finset.Ico A' B', ψ (m : ZMod q) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / s) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hAB, hsn⟩
        rcases Finset.mem_Ico.mp hAB with ⟨hAn, hnB⟩
        obtain ⟨m, rfl⟩ := hsn
        rw [Nat.mul_div_cancel_left m hs_pos]
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · exact (Nat.div_le_iff_le_mul_add_pred hs_pos).mpr (by
            have : s * m = m * s := mul_comm s m
            omega)
        · have hsm : s * (m + 1) = s * m + s := by ring
          have hle : (m + 1) * s ≤ B + s - 1 := by
            rw [mul_comm]; omega
          have h1 : m + 1 ≤ (B + s - 1) / s := (Nat.le_div_iff_mul_le hs_pos).mpr hle
          omega
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := (Finset.mem_filter.mp hn₁).2
        have h2 := (Finset.mem_filter.mp hn₂).2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      · intro m hm
        rcases Finset.mem_Ico.mp hm with ⟨hmA, hmB⟩
        refine ⟨s * m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, dvd_mul_right s m⟩,
          Nat.mul_div_cancel_left m hs_pos⟩
        · have h1 := (Nat.div_le_iff_le_mul_add_pred hs_pos).mp hmA
          have h2 : m * s = s * m := mul_comm m s
          omega
        · have hm1 : m + 1 ≤ (B + s - 1) / s := hmB
          have h1 : s * (m + 1) ≤ s * ((B + s - 1) / s) := Nat.mul_le_mul_left s hm1
          have h2 : s * ((B + s - 1) / s) ≤ B + s - 1 := Nat.mul_div_le (B + s - 1) s
          have h3 : s * (m + 1) = s * m + s := by ring
          omega
      · intro n hn
        have hsn := (Finset.mem_filter.mp hn).2
        have hn_eq : s * (n / s) = n := Nat.mul_div_cancel' hsn
        conv_lhs => rw [← hn_eq]
        rw [Nat.cast_mul, map_mul]
        ring
    rw [hreindex, norm_mul, norm_mul]
    have hmu : ‖((ArithmeticFunction.moebius s : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      by_cases hsq : Squarefree s
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    have hψs : ‖ψ (s : ZMod q)‖ ≤ 1 := norm_dirichlet_apply_le_one ψ (s : ZMod q)
    have hpv := polya_vinogradov_primitive hq_ge2 hψ_prim A' B'
    calc ‖((ArithmeticFunction.moebius s : ℤ) : ℂ)‖ * ‖ψ (s : ZMod q)‖ *
          ‖∑ m ∈ Finset.Ico A' B', ψ (m : ZMod q)‖
        ≤ 1 * 1 * (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) := by
          gcongr
      _ = Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
  have hlog_le : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    gcongr
    exact_mod_cast Nat.le_of_dvd (by omega) hq_dvd
  have hsqrt_mul : Real.sqrt (r : ℝ) * Real.sqrt (q : ℝ) = Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg r), ← Nat.cast_mul, mul_comm r q, hqr]
  calc ‖∑ s ∈ r.divisors, ∑ n ∈ Finset.Ico A B,
          if s ∣ n then ((ArithmeticFunction.moebius s : ℤ) : ℂ) * ψ (n : ZMod q) else 0‖
      ≤ ∑ s ∈ r.divisors,
          ‖∑ n ∈ Finset.Ico A B,
            if s ∣ n then ((ArithmeticFunction.moebius s : ℤ) : ℂ) * ψ (n : ZMod q) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _s ∈ r.divisors, (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum hterm_bound
    _ = (r.divisors.card : ℝ) * (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        simp
    _ ≤ (2 * Real.sqrt (r : ℝ)) * (Real.sqrt (q : ℝ) * (1 + Real.log (N : ℝ))) := by
        have hpos1 : 0 ≤ Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)) := by
          have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
          positivity
        have hpos2 : 0 ≤ 2 * Real.sqrt (r : ℝ) := by positivity
        calc (r.divisors.card : ℝ) * (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ)))
            ≤ (2 * Real.sqrt (r : ℝ)) * (Real.sqrt (q : ℝ) * (1 + Real.log (q : ℝ))) :=
              mul_le_mul_of_nonneg_right (card_divisors_le_two_sqrt r hr_pos) hpos1
          _ ≤ (2 * Real.sqrt (r : ℝ)) * (Real.sqrt (q : ℝ) * (1 + Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)) hpos2
    _ = 2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) := by
        rw [← hsqrt_mul]; ring

/-! ### Part 4: Tail bound for `L(χ, 1)` via Abel summation -/

lemma abel_tail_bound {N : ℕ} [NeZero N] (hN : 2 ≤ N) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {Y : ℕ} (hY : 1 ≤ Y) :
    ‖DirichletCharacter.LFunction χ 1 - ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ)‖ ≤
      2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) / (Y : ℝ) := by
  let C : ℝ := 2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ))
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    positivity
  -- For any σ > 1 and any M > Y, bound the finite tail `∑_{n=Y+1}^{M} χ(n) / n^σ`
  have hfin : ∀ (σ : ℝ), 1 < σ → ∀ M : ℕ, Y < M →
      ‖∑ n ∈ Finset.Ico (Y + 1) (M + 1), χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ)‖ ≤ C / (Y : ℝ) := by
    intro σ hσ M hYM
    let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ico (Y + 1) (k + 1), χ (n : ZMod N)
    have hS_bound : ∀ k, ‖S k‖ ≤ C := fun k => polya_vinogradov hN χ hχ (Y + 1) (k + 1)
    have hS_Y : S Y = 0 := by simp [S]
    have hS_step : ∀ n, Y + 1 ≤ n → χ (n : ZMod N) = S n - S (n - 1) := by
      intro n hn
      simp only [S]
      have h1 : n - 1 + 1 = n := by omega
      rw [h1]
      have hsplit : Finset.Ico (Y + 1) (n + 1) = insert n (Finset.Ico (Y + 1) n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      ring
    -- Summation by parts
    have hsbp : ∑ n ∈ Finset.Ico (Y + 1) (M + 1), χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ) =
        S M / (M : ℂ) ^ (σ : ℂ) +
          ∑ n ∈ Finset.Ico (Y + 1) M,
            S n * (1 / (n : ℂ) ^ (σ : ℂ) - 1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ)) := by
      have hrewrite : ∑ n ∈ Finset.Ico (Y + 1) (M + 1), χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ) =
          ∑ n ∈ Finset.Ico (Y + 1) (M + 1), S n / (n : ℂ) ^ (σ : ℂ) -
            ∑ n ∈ Finset.Ico (Y + 1) (M + 1), S (n - 1) / (n : ℂ) ^ (σ : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hS_step n (Finset.mem_Ico.mp hn).1, sub_div]
      rw [hrewrite]
      have hshift : ∑ n ∈ Finset.Ico (Y + 1) (M + 1), S (n - 1) / (n : ℂ) ^ (σ : ℂ) =
          ∑ n ∈ Finset.Ico Y M, S n / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          rcases Finset.mem_Ico.mp hn₁ with ⟨h1, _⟩
          rcases Finset.mem_Ico.mp hn₂ with ⟨h2, _⟩
          omega
        · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩
          exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          have h1 := (Finset.mem_Ico.mp hn).1
          have hsub1 : n - 1 + 1 = n := by omega
          rw [hsub1]
      rw [hshift]
      have htop : Finset.Ico (Y + 1) (M + 1) = insert M (Finset.Ico (Y + 1) M) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hbot : Finset.Ico Y M = insert Y (Finset.Ico (Y + 1) M) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [htop, Finset.sum_insert (by simp), hbot, Finset.sum_insert (by simp), hS_Y, zero_div, zero_add]
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hsbp]
    have hnorm_pow : ∀ n : ℕ, 0 < n → ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
      intro n hn
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
      simp
    have hdiff_norm : ∀ n ∈ Finset.Ico (Y + 1) M,
        ‖1 / (n : ℂ) ^ (σ : ℂ) - 1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ)‖ =
          (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Ico.mp hn).1; omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hcast : 1 / (n : ℂ) ^ (σ : ℂ) - 1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ) =
          (((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_cpow hn1_pos.le,
          Complex.ofReal_sub, Real.rpow_neg hn_pos.le, Real.rpow_neg hn1_pos.le]
        push_cast
        simp [one_div]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      have hle : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) := by
        rw [Real.rpow_neg hn1_pos.le, Real.rpow_neg hn_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos σ)
          (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by linarith))
      linarith
    have htele : ∑ n ∈ Finset.Ico (Y + 1) M, ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) =
        ((Y + 1 : ℕ) : ℝ) ^ (-σ) - (M : ℝ) ^ (-σ) := by
      have hsub := Finset.sum_Ico_sub (f := fun n : ℕ => -((n : ℝ) ^ (-σ))) (by omega : Y + 1 ≤ M)
      have : ∑ n ∈ Finset.Ico (Y + 1) M, (-(((n + 1 : ℕ) : ℝ) ^ (-σ)) - -((n : ℝ) ^ (-σ))) =
          ∑ n ∈ Finset.Ico (Y + 1) M, ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [← this, hsub]
      ring
    have hM_pos : 0 < M := by omega
    have h1 : ‖S M / (M : ℂ) ^ (σ : ℂ)‖ ≤ C * (M : ℝ) ^ (-σ) := by
      rw [norm_div, hnorm_pow M hM_pos, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg M)]
      exact mul_le_mul_of_nonneg_right (hS_bound M) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
    have h2 : ‖∑ n ∈ Finset.Ico (Y + 1) M,
        S n * (1 / (n : ℂ) ^ (σ : ℂ) - 1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ))‖ ≤
        C * (((Y + 1 : ℕ) : ℝ) ^ (-σ) - (M : ℝ) ^ (-σ)) := by
      calc _ ≤ ∑ n ∈ Finset.Ico (Y + 1) M,
            ‖S n‖ * ‖1 / (n : ℂ) ^ (σ : ℂ) - 1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by rw [norm_mul])
        _ ≤ ∑ n ∈ Finset.Ico (Y + 1) M,
            C * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [hdiff_norm n hn]
            refine mul_le_mul_of_nonneg_right (hS_bound n) ?_
            have := hdiff_norm n hn
            linarith [norm_nonneg (1 / (n : ℂ) ^ (σ : ℂ) - 1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ))]
        _ = C * (((Y + 1 : ℕ) : ℝ) ^ (-σ) - (M : ℝ) ^ (-σ)) := by
            rw [← Finset.mul_sum, htele]
    have hY1 : ((Y + 1 : ℕ) : ℝ) ^ (-σ) ≤ (Y : ℝ)⁻¹ := by
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      have hY1_pos : (0 : ℝ) < ((Y + 1 : ℕ) : ℝ) := by positivity
      calc ((Y + 1 : ℕ) : ℝ) ^ (-σ)
          ≤ ((Y + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y + 1 by omega)) (by linarith)
        _ = ((Y + 1 : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ (Y : ℝ)⁻¹ := inv_anti₀ hY_pos (by exact_mod_cast Nat.le_succ Y)
    calc ‖S M / (M : ℂ) ^ (σ : ℂ) +
            ∑ n ∈ Finset.Ico (Y + 1) M,
              S n * (1 / (n : ℂ) ^ (σ : ℂ) - 1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ))‖
        ≤ ‖S M / (M : ℂ) ^ (σ : ℂ)‖ +
            ‖∑ n ∈ Finset.Ico (Y + 1) M,
              S n * (1 / (n : ℂ) ^ (σ : ℂ) - 1 / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ C * (M : ℝ) ^ (-σ) + C * (((Y + 1 : ℕ) : ℝ) ^ (-σ) - (M : ℝ) ^ (-σ)) :=
          add_le_add h1 h2
      _ = C * ((Y + 1 : ℕ) : ℝ) ^ (-σ) := by ring
      _ ≤ C * (Y : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hY1 hC_nn
      _ = C / (Y : ℝ) := by rw [div_eq_mul_inv]
  -- Pass to `M → ∞` at fixed `σ > 1`
  have hσ_bound : ∀ σ : ℝ, 1 < σ →
      ‖DirichletCharacter.LFunction χ (σ : ℂ) -
        ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ)‖ ≤ C / (Y : ℝ) := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have hsum := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).hasSum
    have htend : Tendsto (fun M : ℕ =>
        ‖(∑ n ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n) -
          ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ)‖)
        atTop (𝓝 ‖LSeries (fun n : ℕ => χ n) (σ : ℂ) -
          ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ)‖) := by
      have ht1 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n)
          atTop (𝓝 (LSeries (fun n : ℕ => χ n) (σ : ℂ))) :=
        (hsum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      exact (ht1.sub tendsto_const_nhds).norm
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨Y + 1, fun M hM => ?_⟩)
    have hdiff : (∑ n ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n) -
        ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ) =
        ∑ n ∈ Finset.Ico (Y + 1) (M + 1), χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ) := by
      have hsplit : Finset.range (M + 1) =
          insert 0 (Finset.Icc 1 Y ∪ Finset.Ico (Y + 1) (M + 1)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union,
          Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), LSeries.term_zero, zero_add,
        Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hx1 hx2; omega)]
      have h1 : ∑ n ∈ Finset.Icc 1 Y, LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n =
          ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [LSeries.term_of_ne_zero hn0]
      have h2 : ∑ n ∈ Finset.Ico (Y + 1) (M + 1), LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n =
          ∑ n ∈ Finset.Ico (Y + 1) (M + 1), χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
        simp [LSeries.term_of_ne_zero hn0]
      rw [h1, h2, add_sub_cancel_left]
    rw [hdiff]
    exact hfin σ hσ M (by omega)
  -- Pass to `σ → 1⁺`
  have hcont_L : ContinuousAt (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) 1 := by
    have hdiff := DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr hχ)
    exact (by simpa using hdiff.continuousAt : ContinuousAt (DirichletCharacter.LFunction χ) ((1 : ℝ) : ℂ)).comp
      Complex.continuous_ofReal.continuousAt
  have hcont_S : ContinuousAt (fun σ : ℝ => ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ) ^ (σ : ℂ)) 1 := by
    rw [ContinuousAt]
    refine tendsto_finset_sum (Finset.Icc 1 Y) fun n hn => ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hcp : ContinuousAt (fun σ : ℝ => (n : ℂ) ^ (σ : ℂ)) 1 :=
      (ContinuousAt.const_cpow continuousAt_id (Or.inl hn_ne)).comp Complex.continuous_ofReal.continuousAt
    have hne : (n : ℂ) ^ ((1 : ℝ) : ℂ) ≠ 0 := by simp [hn_ne]
    exact (continuousAt_const.div hcp hne).tendsto
  have hseq : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have htend_norm : Tendsto (fun k : ℕ =>
      ‖DirichletCharacter.LFunction χ (((1 : ℝ) + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) -
        ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ) ^ (((1 : ℝ) + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)‖)
      atTop (𝓝 ‖DirichletCharacter.LFunction χ 1 -
        ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ)‖) := by
    have hlim := ((hcont_L.sub hcont_S).norm.tendsto).comp hseq
    dsimp only [Function.comp_def, Pi.sub_apply] at hlim
    have h1 : ‖DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ) -
        ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ) ^ ((1 : ℝ) : ℂ)‖ =
        ‖DirichletCharacter.LFunction χ 1 -
          ∑ n ∈ Finset.Icc 1 Y, χ (n : ZMod N) / (n : ℂ)‖ := by
      simp only [Complex.ofReal_one, Complex.cpow_one]
    rwa [h1] at hlim
  exact le_of_tendsto htend_norm (Eventually.of_forall fun k =>
    hσ_bound _ (lt_add_of_pos_right 1 (by positivity)))

/-! ### Part 5: Character sum cancellation and unboundedness of `value` -/

lemma jacobiSym_eq_one_of_dvd_all_primes {Q t n : ℕ} (ht : 1 ≤ t) (hQ : 1 ≤ Q) (hn : Odd n)
    (hpr : ∀ p, p.Prime → p ∣ n → p ∣ Q) :
    jacobiSym (-((Q * t - 1 : ℕ) : ℤ)) n = 1 := by
  have hQt : 1 ≤ Q * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcast : -((Q * t - 1 : ℕ) : ℤ) = 1 - (Q : ℤ) * (t : ℤ) := by omega
  rw [hcast]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · exact jacobiSym.one_right _
    · have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hpQ : p ∣ Q := hpr p hp hpn
      have hdiv_odd : Odd (n / p) := by
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
        rw [← hmul] at hn
        exact (Nat.odd_mul.mp hn).2
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      have hsub : ∀ q, q.Prime → q ∣ n / p → q ∣ Q := fun q hq hqd =>
        hpr q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hpn))
      have hmod : (1 - (Q : ℤ) * (t : ℤ)) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
        obtain ⟨k, rfl⟩ := hpQ
        have : 1 - ((p * k : ℕ) : ℤ) * (t : ℤ) = 1 + (p : ℤ) * (-(k : ℤ) * (t : ℤ)) := by
          push_cast; ring
        rw [this, Int.add_mul_emod_self_left]
      have hjp : jacobiSym (1 - (Q : ℤ) * (t : ℤ)) p = 1 := by
        rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
      have hnp0 : n / p ≠ 0 := by rintro h0; rw [h0, mul_zero] at hmul; exact hn0 hmul.symm
      rw [← hmul, jacobiSym.mul_right' _ hp.ne_zero hnp0, hjp, one_mul]
      exact ih (n / p) hlt hdiv_odd hsub

lemma jacobiSym_nonneg_of_even_outside {Q t n : ℕ} (ht : 1 ≤ t) (hQ : 1 ≤ Q) (hn : Odd n)
    (heven : ∀ p, p.Prime → ¬ p ∣ Q → Even (n.factorization p)) :
    0 ≤ jacobiSym (-((Q * t - 1 : ℕ) : ℤ)) n := by
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  let u := ∏ p ∈ n.primeFactors.filter (fun p => p ∣ Q), p ^ (n.factorization p)
  let v := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ Q), p ^ (n.factorization p / 2)
  have hv2 : v ^ 2 = ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ Q), p ^ (n.factorization p) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    rcases Finset.mem_filter.mp hp with ⟨hpf, hnd⟩
    obtain ⟨k, hk⟩ := heven p (Nat.prime_of_mem_primeFactors hpf) hnd
    congr 1; omega
  have huv : u * v ^ 2 = n := by
    rw [hv2, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hu0 : u ≠ 0 := by rintro h0; rw [h0, zero_mul] at huv; exact hn0 huv.symm
  have hv20 : v ^ 2 ≠ 0 := by rintro h0; rw [h0, mul_zero] at huv; exact hn0 huv.symm
  have hu_odd : Odd u := by
    rw [← huv] at hn; exact (Nat.odd_mul.mp hn).1
  have hu_pr : ∀ p, p.Prime → p ∣ u → p ∣ Q := by
    intro p hp hpu
    rw [Prime.dvd_finsetProd_iff hp.prime] at hpu
    obtain ⟨q, hq, hpq⟩ := hpu
    rcases Finset.mem_filter.mp hq with ⟨hqf, hqQ⟩
    have hqp := Nat.prime_of_mem_primeFactors hqf
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
    rwa [hpeq]
  rw [← huv, jacobiSym.mul_right' _ hu0 hv20,
    jacobiSym_eq_one_of_dvd_all_primes ht hQ hu_odd hu_pr, one_mul, jacobiSym.pow_right]
  exact sq_nonneg _

lemma sum_legendreSym_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ a : ZMod p, jacobiSym (a.val : ℤ) p = 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 : ∀ a : ZMod p, jacobiSym (a.val : ℤ) p = quadraticChar (ZMod p) a := by
    intro a
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simp [legendreSym]
  simp_rw [h1]
  have hne : quadraticChar (ZMod p) ≠ 1 := by
    have hring : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; exact hp2
    exact quadraticChar_ne_one hring
  exact MulChar.sum_eq_zero_of_ne_one hne

lemma sum_jacobiSym_period_eq_zero {Q n : ℕ} [NeZero n] (hn : Odd n)
    {q : ℕ} (hq : q.Prime) (hqQ : ¬ q ∣ Q) (hq_odd : Odd (n.factorization q)) :
    ∑ t : ZMod n, jacobiSym (1 - (Q : ℤ) * (t.val : ℤ)) n = 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2n : 2 ∣ n := by
      have hpos : 0 < n.factorization 2 := by obtain ⟨k, hk⟩ := hq_odd; omega
      exact Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpos.ne')
    exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr h2n)
  let e := n.factorization q
  let m := n / q ^ e
  have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
  have hqem : q ^ e * m = n := Nat.mul_div_cancel' hqe_dvd
  have hcop : Nat.Coprime (q ^ e) m := by
    apply Nat.Coprime.pow_left
    exact (hq.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hq hn0)
  have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hm0 : m ≠ 0 := by rintro h0; rw [h0, mul_zero] at hqem; exact hn0 hqem.symm
  haveI : NeZero (q ^ e) := ⟨hqe0⟩
  haveI : NeZero m := ⟨hm0⟩
  -- Use CRT `ZMod n ≃ ZMod (q^e) × ZMod m`
  let equiv := (ZMod.ringEquivCongr hqem.symm).trans (ZMod.chineseRemainder hcop)
  have hmul_j : ∀ a : ℤ, jacobiSym a n = jacobiSym a (q ^ e) * jacobiSym a m := fun a => by
    rw [← hqem, jacobiSym.mul_right' a hqe0 hm0]
  have hsum_eq : ∑ t : ZMod n, jacobiSym (1 - (Q : ℤ) * (t.val : ℤ)) n =
      (∑ a : ZMod (q ^ e), jacobiSym (1 - (Q : ℤ) * (a.val : ℤ)) (q ^ e)) *
        (∑ b : ZMod m, jacobiSym (1 - (Q : ℤ) * (b.val : ℤ)) m) := by
    rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv equiv.toEquiv _ _ fun t => ?_
    rw [hmul_j]
    congr 1
    · apply jacobiSym.mod_left'
      have hval : (equiv.toEquiv t).1.val = t.val % (q ^ e) := by
        have heq1 : (equiv.toEquiv t).1 = (t.val : ZMod (q ^ e)) := by
          change (equiv t).1 = (t.val : ZMod (q ^ e))
          have := congr_arg (fun x => (equiv x).1) (ZMod.natCast_zmod_val t)
          simpa only [map_natCast, Prod.fst_natCast] using this.symm
        rw [heq1, ZMod.val_natCast]
      rw [hval]
      have hmod : ((t.val % q ^ e : ℕ) : ℤ) % (q ^ e : ℕ) = (t.val : ℤ) % (q ^ e : ℕ) := by
        rw [Int.natCast_emod, Int.emod_emod]
      simp [Int.sub_emod, Int.mul_emod, hmod]
    · apply jacobiSym.mod_left'
      have hval : (equiv.toEquiv t).2.val = t.val % m := by
        have heq2 : (equiv.toEquiv t).2 = (t.val : ZMod m) := by
          change (equiv t).2 = (t.val : ZMod m)
          have := congr_arg (fun x => (equiv x).2) (ZMod.natCast_zmod_val t)
          simpa only [map_natCast, Prod.snd_natCast] using this.symm
        rw [heq2, ZMod.val_natCast]
      rw [hval]
      have hmod : ((t.val % m : ℕ) : ℤ) % (m : ℕ) = (t.val : ℤ) % (m : ℕ) := by
        rw [Int.natCast_emod, Int.emod_emod]
      simp [Int.sub_emod, Int.mul_emod, hmod]
  rw [hsum_eq]
  suffices h0 : ∑ a : ZMod (q ^ e), jacobiSym (1 - (Q : ℤ) * (a.val : ℤ)) (q ^ e) = 0 by
    rw [h0, zero_mul]
  -- Reduce `jacobiSym _ (q^e)` to `jacobiSym _ q` since `e` is odd!
  have hpow : ∀ a : ZMod (q ^ e),
      jacobiSym (1 - (Q : ℤ) * (a.val : ℤ)) (q ^ e) = jacobiSym (1 - (Q : ℤ) * (a.val : ℤ)) q := by
    intro a
    rw [jacobiSym.pow_right]
    obtain ⟨k, hk⟩ := hq_odd
    generalize (1 - (Q : ℤ) * (a.val : ℤ)) = v
    change jacobiSym v q ^ n.factorization q = jacobiSym v q
    rw [hk]
    rcases jacobiSym.trichotomy v q with h | h | h
    · rw [h, zero_pow (by omega)]
    · rw [h, one_pow]
    · rw [h]; simp [pow_add, pow_mul]
  simp_rw [hpow]
  -- Fibers of `ZMod (q^e) → ZMod q` all have the same size `q^(e-1)`
  have he_pos : 1 ≤ e := by obtain ⟨k, hk⟩ := hq_odd; omega
  have hq_dvd_qe : q ∣ q ^ e := dvd_pow_self q (by omega)
  let proj : ZMod (q ^ e) →+* ZMod q := ZMod.castHom hq_dvd_qe (ZMod q)
  have hproj_val : ∀ a : ZMod (q ^ e), (proj a).val = a.val % q := by
    intro a
    change (ZMod.castHom hq_dvd_qe (ZMod q) a).val = a.val % q
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast, ZMod.val_natCast]
  have hfib : ∑ a : ZMod (q ^ e), jacobiSym (1 - (Q : ℤ) * (a.val : ℤ)) q =
      ∑ x : ZMod q, ∑ a ∈ Finset.univ.filter (fun a : ZMod (q ^ e) => proj a = x),
        jacobiSym (1 - (Q : ℤ) * (x.val : ℤ)) q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a ha => ?_
    have hπ : proj a = x := (Finset.mem_filter.mp ha).2
    apply jacobiSym.mod_left'
    rw [← hπ, hproj_val a]
    simp [Int.sub_emod, Int.mul_emod, Int.natCast_emod]
  rw [hfib]
  have heq_qe : q ^ e = q * q ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  have hcard_fib : ∀ x : ZMod q,
      (Finset.univ.filter (fun a : ZMod (q ^ e) => proj a = x)).card = q ^ (e - 1) := by
    intro x
    have hbij : (Finset.univ.filter (fun a : ZMod (q ^ e) => proj a = x)).card =
        (Finset.range (q ^ (e - 1))).card := by
      refine Finset.card_bij (fun a _ => a.val / q) ?_ ?_ ?_
      · intro a _
        rw [Finset.mem_range]
        have hlt : a.val < q * q ^ (e - 1) := by have := a.val_lt; omega
        exact Nat.div_lt_of_lt_mul hlt
      · intro a₁ ha₁ a₂ ha₂ hdiv
        have h1 : a₁.val % q = x.val := by
          rw [← hproj_val a₁, (Finset.mem_filter.mp ha₁).2]
        have h2 : a₂.val % q = x.val := by
          rw [← hproj_val a₂, (Finset.mem_filter.mp ha₂).2]
        apply ZMod.val_injective
        rw [← Nat.div_add_mod a₁.val q, ← Nat.div_add_mod a₂.val q, hdiv, h1, h2]
      · intro k hk
        rw [Finset.mem_range] at hk
        have hlt : q * k + x.val < q ^ e := by
          have hxv : x.val < q := x.val_lt
          nlinarith
        refine ⟨((q * k + x.val : ℕ) : ZMod (q ^ e)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change ZMod.castHom hq_dvd_qe (ZMod q) ((q * k + x.val : ℕ) : ZMod (q ^ e)) = x
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
            ZMod.natCast_zmod_val]
        · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_add_div hq.pos, Nat.div_eq_of_lt x.val_lt, add_zero]
    rw [hbij, Finset.card_range]
  simp_rw [Finset.sum_const, hcard_fib, nsmul_eq_mul, ← Finset.mul_sum]
  suffices hq0 : ∑ x : ZMod q, jacobiSym (1 - (Q : ℤ) * (x.val : ℤ)) q = 0 by
    rw [hq0, mul_zero]
  -- Bijection `x ↦ 1 - Q * x` on `ZMod q`
  have hQu : IsUnit (Q : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (hq.coprime_iff_not_dvd.mpr hqQ).symm
  obtain ⟨u, hu⟩ := hQu
  let f : ZMod q ≃ ZMod q :=
    { toFun := fun x => 1 - (u : ZMod q) * x
      invFun := fun y => (u⁻¹ : (ZMod q)ˣ) * (1 - y)
      left_inv := fun x => by
        dsimp only
        rw [sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun y => by
        dsimp only
        rw [← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have hperm : ∑ x : ZMod q, jacobiSym (1 - (Q : ℤ) * (x.val : ℤ)) q =
      ∑ y : ZMod q, jacobiSym (y.val : ℤ) q := by
    refine Fintype.sum_equiv f _ _ fun x => ?_
    apply jacobiSym.mod_left'
    have hfx : (f x).val = ((1 - (Q : ℤ) * (x.val : ℤ)) % (q : ℤ)).toNat := by
      have hcast : ((f x : ZMod q) : ZMod q) = ((1 - (Q : ℤ) * (x.val : ℤ) : ℤ) : ZMod q) := by
        simp [f, hu]
      have h1 : ((f x).val : ℤ) % (q : ℤ) = (1 - (Q : ℤ) * (x.val : ℤ)) % (q : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff']
        simpa [ZMod.natCast_zmod_val] using hcast
      have hnn : 0 ≤ (1 - (Q : ℤ) * (x.val : ℤ)) % (q : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast hq.ne_zero)
      have hlt : (1 - (Q : ℤ) * (x.val : ℤ)) % (q : ℤ) < (q : ℤ) :=
        Int.emod_lt_of_pos _ (by exact_mod_cast hq.pos)
      have hval_lt : ((f x).val : ℤ) < (q : ℤ) := by exact_mod_cast (f x).val_lt
      have hval_mod : ((f x).val : ℤ) % (q : ℤ) = ((f x).val : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg _) hval_lt
      rw [hval_mod] at h1
      omega
    have hnn : 0 ≤ (1 - (Q : ℤ) * (x.val : ℤ)) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq.ne_zero)
    rw [hfx, Int.toNat_of_nonneg hnn, Int.emod_emod]
  rw [hperm]
  exact sum_legendreSym_eq_zero q hq2

lemma sum_coeff_cancel_bound {Q n : ℕ} (hQ : 1 ≤ Q) (hn : Odd n)
    {q : ℕ} (hq : q.Prime) (hqQ : ¬ q ∣ Q) (hq_odd : Odd (n.factorization q)) (M : ℕ) :
    |(∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ))| ≤ (n : ℝ) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  haveI : NeZero n := ⟨hn0⟩
  have hper : ∀ a : ℕ, ∑ t ∈ Finset.Ico a (a + n), jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n = 0 := by
    intro a
    have hbij : ∑ t ∈ Finset.Ico a (a + n), jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n =
        ∑ x : ZMod n, jacobiSym (1 - (Q : ℤ) * (x.val : ℤ)) n := by
      refine Finset.sum_bij (fun t _ => (t : ZMod n)) ?_ ?_ ?_ ?_
      · intros; exact Finset.mem_univ _
      · intro t₁ ht₁ t₂ ht₂ heq
        rcases Finset.mem_Ico.mp ht₁ with ⟨h1a, h1b⟩
        rcases Finset.mem_Ico.mp ht₂ with ⟨h2a, h2b⟩
        have hdvd : (n : ℤ) ∣ (t₁ : ℤ) - (t₂ : ℤ) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub (t₂ : ℤ) (t₁ : ℤ) n).mp (by simpa using heq.symm)
        obtain ⟨k, hk⟩ := hdvd
        have hlt : |(t₁ : ℤ) - (t₂ : ℤ)| < (n : ℤ) := by
          rw [abs_lt]; omega
        rw [hk, abs_mul, abs_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0)] at hlt
        have hk0 : k = 0 := by nlinarith [abs_nonneg k]
        subst hk0
        simp at hk
        omega
      · intro x _
        let t := a + ((x.val + n - a % n) % n)
        refine ⟨t, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,
          Nat.add_lt_add_left (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) a⟩, ?_⟩
        apply ZMod.val_injective
        rw [ZMod.val_natCast]
        have hmod : t % n = x.val := by
          have ha_lt : a % n < n := Nat.mod_lt a (Nat.pos_of_ne_zero hn0)
          have h1 : (a + (x.val + n - a % n) % n) % n = (a % n + (x.val + n - a % n)) % n := by
            calc (a + (x.val + n - a % n) % n) % n
                = (a % n + (x.val + n - a % n) % n % n) % n := Nat.add_mod _ _ _
              _ = (a % n + (x.val + n - a % n) % n) % n := by rw [Nat.mod_mod]
              _ = (a % n % n + (x.val + n - a % n) % n) % n := by rw [Nat.mod_mod]
              _ = (a % n + (x.val + n - a % n)) % n := (Nat.add_mod _ _ _).symm
          rw [show t = a + (x.val + n - a % n) % n from rfl, h1]
          have h2 : a % n + (x.val + n - a % n) = x.val + n := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt x.val_lt]
        exact hmod
      · intro t _
        apply jacobiSym.mod_left'
        have hval : ((t : ZMod n).val : ℤ) % (n : ℤ) = (t : ℤ) % (n : ℤ) := by
          rw [ZMod.val_natCast, Int.natCast_emod, Int.emod_emod]
        simp [Int.sub_emod, Int.mul_emod, hval]
    rw [hbij]
    exact sum_jacobiSym_period_eq_zero hn hq hqQ hq_odd
  -- Split `Icc 1 M = Ico 1 (1 + n * (M / n)) ∪ Ico (1 + n * (M / n)) (M + 1)`
  have hrewrite : ∀ t ∈ Finset.Icc 1 M, coeff (Q * t - 1) n = jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hQt : 1 ≤ Q * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [coeff, if_pos hn]
    congr 1; omega
  have hsum_cast : (∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ)) =
      ((∑ t ∈ Finset.Ico 1 (M + 1), jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega)
      fun t ht => by exact_mod_cast hrewrite t ht
  rw [hsum_cast]
  let k := M / n
  have hk_le : 1 + n * k ≤ M + 1 := by
    have hmul : n * k ≤ M := Nat.mul_div_le M n
    omega
  have hsplit : ∑ t ∈ Finset.Ico 1 (M + 1), jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n =
      (∑ t ∈ Finset.Ico 1 (1 + n * k), jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n) +
        (∑ t ∈ Finset.Ico (1 + n * k) (M + 1), jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n) :=
    (Finset.sum_Ico_consecutive _ (Nat.le_add_right 1 (n * k)) hk_le).symm
  have hblocks : ∑ t ∈ Finset.Ico 1 (1 + n * k), jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n = 0 := by
    clear hsplit hk_le hsum_cast hrewrite
    induction k with
    | zero => simp
    | succ j ih =>
      have h1 : 1 + n * (j + 1) = (1 + n * j) + n := by ring
      rw [h1, ← Finset.sum_Ico_consecutive _ (Nat.le_add_right 1 (n * j)) (Nat.le_add_right _ _),
        ih, zero_add, hper]
  rw [hsplit, hblocks, zero_add]
  have hrem_card : (Finset.Ico (1 + n * k) (M + 1)).card ≤ n := by
    rw [Nat.card_Ico]
    have hdm : n * k + M % n = M := Nat.div_add_mod M n
    have hlt : M % n < n := Nat.mod_lt M (Nat.pos_of_ne_zero hn0)
    omega
  push_cast
  calc |∑ t ∈ Finset.Ico (1 + n * k) (M + 1), (jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n : ℝ)|
      ≤ ∑ t ∈ Finset.Ico (1 + n * k) (M + 1), |(jacobiSym (1 - (Q : ℤ) * (t : ℤ)) n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.Ico (1 + n * k) (M + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rcases jacobiSym.trichotomy (1 - (Q : ℤ) * (t : ℤ)) n with h | h | h <;> simp [h]
    _ = ((Finset.Ico (1 + n * k) (M + 1)).card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast hrem_card

lemma harmonic_odd_unbounded (B : ℝ) :
    ∃ K : ℕ, 3 ≤ K ∧ B + 2 ≤ ∑ n ∈ (Finset.Icc 1 K).filter Odd, (1 : ℝ) / (n : ℝ) := by
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (2 * (B + 2))).exists_forall_of_atTop
  refine ⟨max 3 (2 * N + 1), le_max_left _ _, ?_⟩
  have h1 : (2 * (B + 2)) / 2 ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * (k : ℝ) + 2) := by
    have hsum := hN N le_rfl
    have heq : ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * (k : ℝ) + 2) =
        (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
    rw [heq]; linarith
  have h2 : ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * (k : ℝ) + 2) ≤
      ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * (k : ℝ) + 1) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤
      ∑ n ∈ (Finset.Icc 1 (max 3 (2 * N + 1))).filter Odd, (1 : ℝ) / (n : ℝ) := by
    have hbij : ∑ k ∈ Finset.range N, (1 : ℝ) / (2 * (k : ℝ) + 1) =
        ∑ n ∈ (Finset.range N).image (fun k : ℕ => 2 * k + 1), (1 : ℝ) / (n : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ⟨k, rfl⟩⟩
    exact le_trans (by omega) (le_max_right 3 (2 * N + 1))
  linarith

lemma not_bddAbove_value : ¬ BddAbove (Set.range value) := by
  intro ⟨B, hB⟩
  obtain ⟨K, hK3, hharm⟩ := harmonic_odd_unbounded B
  let P := (Finset.range (K + 1)).filter (fun p => p.Prime ∧ p ≠ 2)
  let Q := ∏ p ∈ P, p
  have h3P : 3 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num⟩
  have hQ_ge3 : 3 ≤ Q := by
    have hdvd : 3 ∣ Q := Finset.dvd_prod_of_mem _ h3P
    have hQpos : 0 < Q := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
    exact Nat.le_of_dvd hQpos hdvd
  have hQ_pos : 1 ≤ Q := by omega
  -- Choose `s` large enough so `s^2 ≥ K`, `1 / s < 1 / 2`, and tail bound `< 1 / 2`
  have htail_lim : Tendsto (fun s : ℕ =>
      2 * Real.sqrt (4 * (Q : ℝ) * (s : ℝ) ^ 3) * (1 + Real.log (4 * (Q : ℝ) * (s : ℝ) ^ 3)) /
        ((s : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hlog_sub : ∀ᶠ s : ℕ in atTop,
        2 * Real.sqrt (4 * (Q : ℝ) * (s : ℝ) ^ 3) * (1 + Real.log (4 * (Q : ℝ) * (s : ℝ) ^ 3)) /
          ((s : ℝ) ^ 2) ≤ (4 * Real.sqrt (Q : ℝ) * (1 + Real.log (4 * (Q : ℝ)) + 12)) *
            ((s : ℝ) ^ (-(1 / 4 : ℝ))) := by
      filter_upwards [eventually_ge_atTop 2] with s hs
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
      have hsqrt : Real.sqrt (4 * (Q : ℝ) * (s : ℝ) ^ 3) =
          2 * Real.sqrt (Q : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by norm_num]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s : ℝ) 3, ← Real.rpow_mul hs_pos.le]
        norm_num
      have hlog_le : Real.log (4 * (Q : ℝ) * (s : ℝ) ^ 3) ≤
          Real.log (4 * (Q : ℝ)) + 12 * (s : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have h1 : Real.log (s : ℝ) ≤ 4 * (s : ℝ) ^ (1 / 4 : ℝ) := by
          have hstep := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs_pos (1 / 4 : ℝ))
          rw [Real.log_rpow hs_pos] at hstep
          linarith
        linarith
      have h1_le : (1 : ℝ) ≤ (s : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ s by omega)) (by norm_num)
      have hlog_pos : 0 ≤ Real.log (4 * (Q : ℝ)) := by
        apply Real.log_nonneg
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        linarith
      have hbr : 1 + Real.log (4 * (Q : ℝ) * (s : ℝ) ^ 3) ≤
          (1 + Real.log (4 * (Q : ℝ)) + 12) * (s : ℝ) ^ (1 / 4 : ℝ) := by
        nlinarith
      have hpow_comb : (s : ℝ) ^ (3 / 2 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) / ((s : ℝ) ^ 2) =
          (s : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_sub hs_pos]
        norm_num
      rw [hsqrt]
      calc 2 * (2 * Real.sqrt (Q : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ)) *
            (1 + Real.log (4 * (Q : ℝ) * (s : ℝ) ^ 3)) / (s : ℝ) ^ 2
          ≤ 2 * (2 * Real.sqrt (Q : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ)) *
              ((1 + Real.log (4 * (Q : ℝ)) + 12) * (s : ℝ) ^ (1 / 4 : ℝ)) / (s : ℝ) ^ 2 := by
            gcongr
        _ = (4 * Real.sqrt (Q : ℝ) * (1 + Real.log (4 * (Q : ℝ)) + 12)) *
              ((s : ℝ) ^ (3 / 2 : ℝ) * (s : ℝ) ^ (1 / 4 : ℝ) / (s : ℝ) ^ 2) := by ring
        _ = (4 * Real.sqrt (Q : ℝ) * (1 + Real.log (4 * (Q : ℝ)) + 12)) *
              (s : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hpow_comb]
    have hzero : Tendsto (fun s : ℕ =>
        (4 * Real.sqrt (Q : ℝ) * (1 + Real.log (4 * (Q : ℝ)) + 12)) * ((s : ℝ) ^ (-(1 / 4 : ℝ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      simpa using h2.const_mul (4 * Real.sqrt (Q : ℝ) * (1 + Real.log (4 * (Q : ℝ)) + 12))
    refine squeeze_zero' (Eventually.of_forall fun s => ?_) hlog_sub hzero
    have hlog_nn : 0 ≤ 1 + Real.log (4 * (Q : ℝ) * (s : ℝ) ^ 3) := by
      rcases eq_or_ne s 0 with rfl | hs0
      · simp
      · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        have hs3 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1
        have : 1 ≤ 4 * (Q : ℝ) * (s : ℝ) ^ 3 := by nlinarith
        linarith [Real.log_nonneg this]
    positivity
  have h1s_lim : Tendsto (fun s : ℕ => (1 : ℝ) / (s : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hev1 := (tendsto_order.mp htail_lim).2 (1 / 2) (by norm_num)
  have hev2 := (tendsto_order.mp h1s_lim).2 (1 / 2) (by norm_num)
  obtain ⟨s, hs_ge, hs_tail, hs_1s⟩ :=
    ((eventually_ge_atTop (max 3 K)).and (hev1.and hev2)).exists
  have hs3 : 3 ≤ s := le_trans (le_max_left 3 K) hs_ge
  have hsK : K ≤ s ^ 2 := by
    have hKs : K ≤ s := le_trans (le_max_right 3 K) hs_ge
    nlinarith
  let M := s ^ 3
  let Y := s ^ 2
  have hM_pos : 0 < M := by positivity
  have hY_pos : 1 ≤ Y := by dsimp [Y]; nlinarith
  -- Bound each `value (Q * t - 2)` from below by its partial sum up to `Y` minus tail
  have hval_ge : ∀ t ∈ Finset.Icc 1 M,
      (∑ n ∈ Finset.Icc 1 Y, (coeff (Q * t - 1) n : ℝ) / (n : ℝ)) - 1 / 2 ≤
        value (Q * t - 2) := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htM⟩
    let d := Q * t - 2 + 1
    have hQt3 : 3 ≤ Q * t := by nlinarith
    have hd_eq : d = Q * t - 1 := by dsimp [d]; omega
    have hd_ge2 : 2 ≤ d := by omega
    have hd_pos : 0 < d := by omega
    have hval_eq : value (Q * t - 2) = (DirichletCharacter.LFunction (chi d hd_pos) 1).re := rfl
    have htail := abel_tail_bound (by omega : 2 ≤ 4 * d) (chi d hd_pos) (chi_ne_one d hd_pos) hY_pos
    have hre_diff :
        |value (Q * t - 2) - ∑ n ∈ Finset.Icc 1 Y, (coeff (Q * t - 1) n : ℝ) / (n : ℝ)| ≤
          2 * Real.sqrt ((4 * d : ℕ) : ℝ) * (1 + Real.log ((4 * d : ℕ) : ℝ)) / (Y : ℝ) := by
      have hre_sum : (∑ n ∈ Finset.Icc 1 Y, chi d hd_pos (n : ZMod (4 * d)) / (n : ℂ)).re =
          ∑ n ∈ Finset.Icc 1 Y, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [chi_apply_nat, hd_eq]
        have : ((coeff (Q * t - 1) n : ℤ) : ℂ) / (n : ℂ) = (((coeff (Q * t - 1) n : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this, Complex.ofReal_re]
      rw [hval_eq, ← hre_sum, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans htail
    have hd_le : ((4 * d : ℕ) : ℝ) ≤ 4 * (Q : ℝ) * (s : ℝ) ^ 3 := by
      have h1 : 4 * d ≤ 4 * Q * M := by
        have hQtM : Q * t ≤ Q * M := Nat.mul_le_mul_left Q htM
        have hdle : d ≤ Q * M := by omega
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 4 hdle
      exact_mod_cast h1
    have hmono : 2 * Real.sqrt ((4 * d : ℕ) : ℝ) * (1 + Real.log ((4 * d : ℕ) : ℝ)) / (Y : ℝ) ≤
        2 * Real.sqrt (4 * (Q : ℝ) * (s : ℝ) ^ 3) *
          (1 + Real.log (4 * (Q : ℝ) * (s : ℝ) ^ 3)) / ((s : ℝ) ^ 2) := by
      have h4d_pos : (0 : ℝ) < ((4 * d : ℕ) : ℝ) := by positivity
      have h4d_ge1 : (1 : ℝ) ≤ ((4 * d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4 * d by omega)
      have hY_cast : (Y : ℝ) = (s : ℝ) ^ 2 := by push_cast [Y]; rfl
      rw [hY_cast]
      gcongr
    have hlt := lt_of_le_of_lt (hre_diff.trans hmono) hs_tail
    linarith [(abs_le.mp hlt.le).1]
  -- Average over `t ∈ Icc 1 M`
  have havg : (M : ℝ) * (B + 1) ≤ ∑ t ∈ Finset.Icc 1 M, value (Q * t - 2) := by
    have h1 : ∑ t ∈ Finset.Icc 1 M,
        ((∑ n ∈ Finset.Icc 1 Y, (coeff (Q * t - 1) n : ℝ) / (n : ℝ)) - 1 / 2) ≤
        ∑ t ∈ Finset.Icc 1 M, value (Q * t - 2) :=
      Finset.sum_le_sum hval_ge
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show M + 1 - 1 = M by omega, nsmul_eq_mul, Finset.sum_comm] at h1
    -- Split `n ∈ Icc 1 Y` into `n ≤ K ∧ Odd n` vs the rest
    have hinner : (M : ℝ) * (B + 2) - (M : ℝ) * (1 / 2) ≤
        ∑ n ∈ Finset.Icc 1 Y, ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) := by
      have hsplit : ∑ n ∈ Finset.Icc 1 Y, ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) =
          (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≤ K ∧ Odd n),
            ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ)) +
          (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ (n ≤ K ∧ Odd n)),
            ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ)) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      -- Main term: `n ≤ K ∧ Odd n` gives `M / n`
      have hmain : (M : ℝ) * (B + 2) ≤
          ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≤ K ∧ Odd n),
            ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) := by
        have hset : (Finset.Icc 1 Y).filter (fun n => n ≤ K ∧ Odd n) = (Finset.Icc 1 K).filter Odd := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, le_trans h2 hsK⟩, h2, h3⟩
        rw [hset]
        have hterm : ∀ n ∈ (Finset.Icc 1 K).filter Odd,
            ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) = (M : ℝ) * ((1 : ℝ) / (n : ℝ)) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnK, hn_odd⟩
          have hpr : ∀ p, p.Prime → p ∣ n → p ∣ Q := by
            intro p hp hpn
            have hp2 : p ≠ 2 := by
              rintro rfl
              exact Nat.not_even_iff_odd.mpr hn_odd (even_iff_two_dvd.mpr hpn)
            have hp_le : p ≤ K := le_trans (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hnK).1; omega) hpn)
              (Finset.mem_Icc.mp hnK).2
            exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2⟩)
          have hconst : ∀ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) = (1 : ℝ) / (n : ℝ) := by
            intro t ht
            rw [coeff, if_pos hn_odd,
              jacobiSym_eq_one_of_dvd_all_primes (Finset.mem_Icc.mp ht).1 hQ_pos hn_odd hpr]
            simp
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc,
            show M + 1 - 1 = M by omega, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg M)
      -- Error term: each `n` contributes `≥ -1`
      have herr : -((Y : ℝ)) ≤
          ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ (n ≤ K ∧ Odd n)),
            ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) := by
        have hge : ∀ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ (n ≤ K ∧ Odd n)),
            (-1 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) := by
          intro n hn
          rw [← Finset.sum_div]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)
          by_cases hodd : Odd n
          · by_cases heven : ∀ p, p.Prime → ¬ p ∣ Q → Even (n.factorization p)
            · have hnn : 0 ≤ ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) := by
                refine Finset.sum_nonneg fun t ht => ?_
                rw [coeff, if_pos hodd]
                exact_mod_cast jacobiSym_nonneg_of_even_outside (Finset.mem_Icc.mp ht).1 hQ_pos hodd heven
              have : 0 ≤ (∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ)) / (n : ℝ) :=
                div_nonneg hnn hn_pos.le
              linarith
            · push_neg at heven
              obtain ⟨q, hq, hqQ, hq_ne⟩ := heven
              have hq_odd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hq_ne
              have hcb := sum_coeff_cancel_bound hQ_pos hodd hq hqQ hq_odd M
              have hlow := (abs_le.mp hcb).1
              rw [le_div_iff₀ hn_pos]
              linarith
          · have h0 : ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) = 0 := by
              refine Finset.sum_eq_zero fun t _ => ?_
              simp [coeff, hodd]
            rw [h0, zero_div]; norm_num
        calc -((Y : ℝ))
            = -((Finset.Icc 1 Y).card : ℝ) := by rw [Nat.card_Icc]; simp
          _ ≤ -(((Finset.Icc 1 Y).filter (fun n => ¬ (n ≤ K ∧ Odd n))).card : ℝ) := by
              gcongr
              exact Finset.filter_subset _ _
          _ = ∑ _n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ (n ≤ K ∧ Odd n)), (-1 : ℝ) := by
              simp
          _ ≤ ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ (n ≤ K ∧ Odd n)),
                ∑ t ∈ Finset.Icc 1 M, (coeff (Q * t - 1) n : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum hge
      have hYM_half : (Y : ℝ) ≤ (M : ℝ) * (1 / 2) := by
        have hY_eq : (Y : ℝ) = (s : ℝ) ^ 2 := by push_cast [Y]; rfl
        have hM_eq : (M : ℝ) = (s : ℝ) ^ 3 := by push_cast [M]; rfl
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
        have : (1 : ℝ) ≤ (s : ℝ) * (1 / 2) := by
          have := (div_lt_iff₀ hs_pos).mp hs_1s
          linarith
        rw [hY_eq, hM_eq]
        nlinarith [sq_nonneg (s : ℝ)]
      linarith
    linarith
  -- Pigeonhole: `value (Q * t - 2) ≤ B` for all `t ∈ Icc 1 M` gives `∑ ≤ M * B < M * (B + 1)`
  have hle_sum : ∑ t ∈ Finset.Icc 1 M, value (Q * t - 2) ≤ (M : ℝ) * B := by
    calc ∑ t ∈ Finset.Icc 1 M, value (Q * t - 2)
        ≤ ∑ _t ∈ Finset.Icc 1 M, B := Finset.sum_le_sum fun t _ => hB ⟨Q * t - 2, rfl⟩
      _ = (M : ℝ) * B := by rw [Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  nlinarith

end MO326152

theorem OMA.solution : type_of% @OMA.S_mo_326152.main :=
  ⟨MO326152.not_bddAbove_value, MO326152.value_nonneg⟩
