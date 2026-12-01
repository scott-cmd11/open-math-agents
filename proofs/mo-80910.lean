import OMAStatements.S_mo_80910
import Mathlib

open OMA.S_mo_80910 Set MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro hmain
  let D : Set ℂ := {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}ᶜ
  have hD_open : IsOpen D := by
    rw [isOpen_compl_iff]
    exact (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hm1_mem : (-1 : ℂ) ∈ D := by
    simp [D]
  have hD_conn : IsConnected D := by
    apply IsPathConnected.isConnected
    refine ⟨-1, hm1_mem, ?_⟩
    intro z hz
    refine ⟨{
      toFun := fun t => ((1 - (t : ℝ)) : ℂ) * (-1 : ℂ) + ((t : ℝ) : ℂ) * z
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, ?_⟩
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    simp only [D, mem_compl_iff, mem_setOf_eq, not_and_or, not_le]
    have him : (((1 - (t : ℝ)) : ℂ) * (-1 : ℂ) + ((t : ℝ) : ℂ) * z).im = (t : ℝ) * z.im := by
      simp
    have hre : (((1 - (t : ℝ)) : ℂ) * (-1 : ℂ) + ((t : ℝ) : ℂ) * z).re = -(1 - (t : ℝ)) + (t : ℝ) * z.re := by
      simp
    change ¬(((1 - (t : ℝ)) : ℂ) * (-1 : ℂ) + ((t : ℝ) : ℂ) * z).im = 0 ∨
      (((1 - (t : ℝ)) : ℂ) * (-1 : ℂ) + ((t : ℝ) : ℂ) * z).re < 0
    rw [him, hre]
    by_cases hzim : z.im = 0
    · right
      have hzre : z.re < 0 := by
        simp only [D, mem_compl_iff, mem_setOf_eq] at hz
        by_contra hge
        push Not at hge
        exact hz ⟨hzim, hge⟩
      by_cases ht : (t : ℝ) = 0
      · rw [ht]; norm_num
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
        nlinarith
    · by_cases htzero : (t : ℝ) = 0
      · right; rw [htzero]; norm_num
      · left; exact mul_ne_zero htzero hzim
  have hDom : Domain D := ⟨hD_open, hD_conn, ⟨-1, hm1_mem⟩⟩
  have hNull : NullProjections (∅ : Set ℂ) := by
    constructor <;> simp
  let x : ℂ := 1 + Complex.I
  let y : ℂ := 1 - Complex.I
  have hx : x ∈ D \ ∅ := by simp [D, x]
  have hy : y ∈ D \ ∅ := by simp [D, y]
  obtain ⟨p, hp_cont, hp0, hp1, hp_mem, hp_var⟩ :=
    hmain D ∅ hDom (empty_subset D) hNull x y hx hy (1 / 2) (by norm_num)
  -- Intermediate Value Theorem on t ↦ (p t).im
  have him_cont : ContinuousOn (fun t : ℝ => (p t).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn hp_cont
  have h0_mem : (0 : ℝ) ∈ Icc ((p 1).im) ((p 0).im) := by
    rw [hp0, hp1]; simp [x, y]
  obtain ⟨t₀, ht₀_mem, ht₀_im⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) him_cont h0_mem
  have ht₀_re : (p t₀).re < 0 := by
    have hmemD : p t₀ ∈ D := (hp_mem t₀ ht₀_mem).1
    simp only [D, mem_compl_iff, mem_setOf_eq] at hmemD
    by_contra hge
    push Not at hge
    exact hmemD ⟨ht₀_im, hge⟩
  -- Lower bound eVariationOn p [0, 1] ≥ edist (p 0) (p t₀) + edist (p t₀) (p 1)
  have hsplit : eVariationOn p (Icc 0 t₀) + eVariationOn p (Icc t₀ 1) ≤ eVariationOn p (Icc 0 1) := by
    have h := eVariationOn.Icc_add_Icc (f := p) (s := Set.univ) ht₀_mem.1 ht₀_mem.2 (Set.mem_univ t₀)
    simpa [Set.inter_univ] using h.le
  have hvar1 : edist (p 0) (p t₀) ≤ eVariationOn p (Icc 0 t₀) :=
    eVariationOn.edist_le p (left_mem_Icc.mpr ht₀_mem.1) (right_mem_Icc.mpr ht₀_mem.1)
  have hvar2 : edist (p t₀) (p 1) ≤ eVariationOn p (Icc t₀ 1) :=
    eVariationOn.edist_le p (left_mem_Icc.mpr ht₀_mem.2) (right_mem_Icc.mpr ht₀_mem.2)
  have htotal : edist x (p t₀) + edist (p t₀) y ≤ ENNReal.ofReal (dist x y + 1 / 2) := by
    calc edist x (p t₀) + edist (p t₀) y
        = edist (p 0) (p t₀) + edist (p t₀) (p 1) := by rw [hp0, hp1]
    _ ≤ eVariationOn p (Icc 0 t₀) + eVariationOn p (Icc t₀ 1) := add_le_add hvar1 hvar2
    _ ≤ eVariationOn p (Icc 0 1) := hsplit
    _ ≤ ENNReal.ofReal (dist x y + 1 / 2) := hp_var
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at htotal
  have hreal : dist x (p t₀) + dist (p t₀) y ≤ dist x y + 1 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htotal
  -- Compute dist x y = 2
  have hxy : dist x y = 2 := by
    rw [Complex.dist_eq]
    have : x - y = (2 : ℝ) * Complex.I := by dsimp [x, y]; ring
    rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by norm_num)]
  -- Show dist x (p t₀) ≥ √2 and dist (p t₀) y ≥ √2
  have hd1 : Real.sqrt 2 ≤ dist x (p t₀) := by
    rw [Complex.dist_eq, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, x, Complex.add_re, Complex.one_re, Complex.I_re,
      add_zero, Complex.add_im, Complex.one_im, Complex.I_im, zero_add, ht₀_im, sub_zero]
    nlinarith
  have hd2 : Real.sqrt 2 ≤ dist (p t₀) y := by
    rw [Complex.dist_eq, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, y, Complex.sub_re, Complex.one_re, Complex.I_re,
      sub_zero, Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub, ht₀_im]
    nlinarith
  have hsqrt2 : (14 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith
