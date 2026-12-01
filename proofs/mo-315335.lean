import OMAStatements.S_mo_315335
import Mathlib

open OMA.S_mo_315335 ZeroAtInfty

private lemma norm_apply_le {K : Type*} [TopologicalSpace K] (f : C₀(K, ℝ)) (x : K) :
    ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

private lemma exists_bump {K : Type*} [TopologicalSpace K] [LocallyCompactSpace K] [T2Space K]
    (x : K) {U : Set K} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ φ : C₀(K, ℝ), φ x = 1 ∧ (∀ y, y ∉ U → φ y = 0) ∧ (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ ‖φ‖ = 1 := by
  have hd : Disjoint ({x} : Set K) Uᶜ := Set.disjoint_singleton_left.mpr (by simpa using hx)
  obtain ⟨f, hf1, hf0, hsupp, h01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hU.isClosed_compl hd
  have hzero : Filter.Tendsto f (Filter.cocompact K) (nhds 0) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    have h0s : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
    have hmem : (tsupport f)ᶜ ∈ Filter.cocompact K :=
      Filter.mem_cocompact.mpr ⟨tsupport f, hsupp.isCompact, Set.Subset.rfl⟩
    filter_upwards [hmem] with y hy
    have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [hfy]
    exact h0s
  let φ : C₀(K, ℝ) := ⟨f, hzero⟩
  have hφx : φ x = 1 := hf1 (Set.mem_singleton x)
  have hφout : ∀ y, y ∉ U → φ y = 0 := fun y hy => hf0 hy
  have hφ01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y => h01 y
  have hnorm : ‖φ‖ = 1 := by
    apply le_antisymm
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro y
      change ‖φ y‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 y).1]
      exact (hφ01 y).2
    · calc (1 : ℝ) = ‖φ x‖ := by rw [hφx]; norm_num
      _ ≤ ‖φ‖ := norm_apply_le φ x
  exact ⟨φ, hφx, hφout, hφ01, hnorm⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315335.main) := by
  rintro ⟨K, tK, hLC, hT2, hConn, E, ⟨hE_closed, F, hCompl, hMax⟩, hE_bot, hE_top⟩
  letI : TopologicalSpace K := tK
  haveI : LocallyCompactSpace K := hLC
  haveI : T2Space K := hT2
  haveI : ConnectedSpace K := hConn
  let P : C₀(K, ℝ) →ₗ[ℝ] C₀(K, ℝ) := E.subtype.comp (Submodule.linearProjOfIsCompl E F hCompl)
  let Q : C₀(K, ℝ) →ₗ[ℝ] C₀(K, ℝ) := LinearMap.id - P
  have hP_mem : ∀ f, P f ∈ E := fun f => (Submodule.linearProjOfIsCompl E F hCompl f).2
  have hPQ_add : ∀ f, P f + Q f = f := fun f => by
    change P f + (f - P f) = f; abel
  have hQ_mem : ∀ f, Q f ∈ F := by
    intro f
    have hf : f ∈ E ⊔ F := by rw [hCompl.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hf
    have hPu : P u = u := by
      change (Submodule.linearProjOfIsCompl E F hCompl u : C₀(K, ℝ)) = u
      exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hCompl ⟨u, hu⟩)
    have hPv : P v = 0 := by
      change (Submodule.linearProjOfIsCompl E F hCompl v : C₀(K, ℝ)) = 0
      exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hCompl ⟨v, hv⟩)
    have hPf : P f = u := by rw [← huv, map_add, hPu, hPv, add_zero]
    have hQf : Q f = v := by
      have : P f + Q f = u + v := by rw [hPQ_add, huv]
      rw [hPf] at this
      exact add_left_cancel this
    rw [hQf]; exact hv
  have hP_eq_self : ∀ u ∈ E, P u = u := fun u hu => by
    change (Submodule.linearProjOfIsCompl E F hCompl u : C₀(K, ℝ)) = u
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hCompl ⟨u, hu⟩)
  have hP_idem : ∀ f, P (P f) = P f := fun f => hP_eq_self (P f) (hP_mem f)
  have hP_norm : ∀ f, ‖P f‖ ≤ ‖f‖ := fun f => by
    have h := hMax (P f) (hP_mem f) (Q f) (hQ_mem f)
    rw [hPQ_add] at h
    rw [h]
    exact le_max_left _ _
  have hQ_norm : ∀ f, ‖Q f‖ ≤ ‖f‖ := fun f => by
    have h := hMax (P f) (hP_mem f) (Q f) (hQ_mem f)
    rw [hPQ_add] at h
    rw [h]
    exact le_max_right _ _
  -- Pointwise L1 bound: for u ∈ E, v ∈ F with ‖u‖ ≤ 1, ‖v‖ ≤ 1, |u x| + |v x| ≤ 1
  have habs_add_le : ∀ (x : K) (u : C₀(K, ℝ)), u ∈ E → ‖u‖ ≤ 1 →
      ∀ (v : C₀(K, ℝ)), v ∈ F → ‖v‖ ≤ 1 → |u x| + |v x| ≤ 1 := by
    intro x u hu hu1 v hv hv1
    have hplus : |u x + v x| ≤ 1 := by
      calc |u x + v x| = ‖(u + v) x‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖u + v‖ := norm_apply_le (u + v) x
      _ = max ‖u‖ ‖v‖ := hMax u hu v hv
      _ ≤ 1 := max_le hu1 hv1
    have hminus : |u x - v x| ≤ 1 := by
      have hnv : -v ∈ F := F.neg_mem hv
      calc |u x - v x| = ‖(u + (-v)) x‖ := by simp [Real.norm_eq_abs, sub_eq_add_neg]
      _ ≤ ‖u + (-v)‖ := norm_apply_le (u + (-v)) x
      _ = max ‖u‖ ‖-v‖ := hMax u hu (-v) hnv
      _ = max ‖u‖ ‖v‖ := by rw [norm_neg]
      _ ≤ 1 := max_le hu1 hv1
    rw [abs_le] at hplus hminus
    rcases le_total 0 (u x) with hu0 | hu0 <;> rcases le_total 0 (v x) with hv0 | hv0
    · rw [abs_of_nonneg hu0, abs_of_nonneg hv0]; linarith
    · rw [abs_of_nonneg hu0, abs_of_nonpos hv0]; linarith
    · rw [abs_of_nonpos hu0, abs_of_nonneg hv0]; linarith
    · rw [abs_of_nonpos hu0, abs_of_nonpos hv0]; linarith
  -- Define α(x) and β(x)
  let α : K → ℝ := fun x => sSup {r : ℝ | ∃ u ∈ E, ‖u‖ ≤ 1 ∧ r = |u x|}
  let β : K → ℝ := fun x => sSup {r : ℝ | ∃ v ∈ F, ‖v‖ ≤ 1 ∧ r = |v x|}
  have hα_ne : ∀ x, ({r : ℝ | ∃ u ∈ E, ‖u‖ ≤ 1 ∧ r = |u x|}).Nonempty := fun x =>
    ⟨0, 0, E.zero_mem, by simp, by simp⟩
  have hβ_ne : ∀ x, ({r : ℝ | ∃ v ∈ F, ‖v‖ ≤ 1 ∧ r = |v x|}).Nonempty := fun x =>
    ⟨0, 0, F.zero_mem, by simp, by simp⟩
  have hα_bdd : ∀ x, BddAbove {r : ℝ | ∃ u ∈ E, ‖u‖ ≤ 1 ∧ r = |u x|} := fun x =>
    ⟨1, by
      rintro r ⟨u, _, hu1, rfl⟩
      calc |u x| = ‖u x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ := norm_apply_le u x
      _ ≤ 1 := hu1⟩
  have hβ_bdd : ∀ x, BddAbove {r : ℝ | ∃ v ∈ F, ‖v‖ ≤ 1 ∧ r = |v x|} := fun x =>
    ⟨1, by
      rintro r ⟨v, _, hv1, rfl⟩
      calc |v x| = ‖v x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_apply_le v x
      _ ≤ 1 := hv1⟩
  have hα_nonneg : ∀ x, 0 ≤ α x := fun x =>
    le_csSup (hα_bdd x) ⟨0, E.zero_mem, by simp, by simp⟩
  have hα_le_one : ∀ x, α x ≤ 1 := fun x =>
    csSup_le (hα_ne x) (by
      rintro r ⟨u, _, hu1, rfl⟩
      calc |u x| = ‖u x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ := norm_apply_le u x
      _ ≤ 1 := hu1)
  have hα_add_β_le : ∀ x, α x + β x ≤ 1 := by
    intro x
    have h1 : α x ≤ 1 - β x := by
      refine csSup_le (hα_ne x) ?_
      rintro r ⟨u, hu, hu1, rfl⟩
      have h2 : β x ≤ 1 - |u x| := by
        refine csSup_le (hβ_ne x) ?_
        rintro s ⟨v, hv, hv1, rfl⟩
        linarith [habs_add_le x u hu hu1 v hv hv1]
      linarith
    linarith
  have hP_eval_le : ∀ (x : K) (f : C₀(K, ℝ)), |(P f) x| ≤ α x * ‖f‖ := by
    intro x f
    by_cases h0 : ‖P f‖ = 0
    · have hPf0 : P f = 0 := norm_eq_zero.mp h0
      rw [hPf0]; simp
      exact mul_nonneg (hα_nonneg x) (norm_nonneg f)
    · have hpos : 0 < ‖P f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let u : C₀(K, ℝ) := (‖P f‖⁻¹) • P f
      have huE : u ∈ E := E.smul_mem _ (hP_mem f)
      have hu_norm : ‖u‖ ≤ 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
      have hux : |u x| ≤ α x := le_csSup (hα_bdd x) ⟨u, huE, hu_norm, rfl⟩
      have hu_eval : |u x| = |(P f) x| / ‖P f‖ := by
        change |‖P f‖⁻¹ * (P f) x| = |(P f) x| / ‖P f‖
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div]
      rw [hu_eval, div_le_iff₀ hpos] at hux
      calc |(P f) x| ≤ α x * ‖P f‖ := hux
      _ ≤ α x * ‖f‖ := mul_le_mul_of_nonneg_left (hP_norm f) (hα_nonneg x)
  have hP_at_peak : ∀ (x : K) (φ : C₀(K, ℝ)), ‖φ‖ ≤ 1 → φ x = 1 → (P φ) x = α x := by
    intro x φ hφ1 hφx
    have h1 : |(P φ) x| ≤ α x := le_csSup (hα_bdd x) ⟨P φ, hP_mem φ, (hP_norm φ).trans hφ1, rfl⟩
    have h2 : |(Q φ) x| ≤ β x := le_csSup (hβ_bdd x) ⟨Q φ, hQ_mem φ, (hQ_norm φ).trans hφ1, rfl⟩
    have hsum : (P φ) x + (Q φ) x = 1 := by
      have := congrArg (fun g : C₀(K, ℝ) => g x) (hPQ_add φ)
      simpa [hφx] using this
    have hle1 := hα_add_β_le x
    have hP_le : (P φ) x ≤ α x := (le_abs_self _).trans h1
    have hQ_le : (Q φ) x ≤ β x := (le_abs_self _).trans h2
    linarith
  -- Key step: f x = 0 → (P f) x = 0
  have hP_zero_of_eval_zero : ∀ (x : K) (f : C₀(K, ℝ)), f x = 0 → (P f) x = 0 := by
    intro x f hfx
    have habs_le : ∀ ε : ℝ, 0 < ε → |(P f) x| ≤ ε := by
      intro ε hε
      let M : ℝ := ‖f‖ + 1
      have hM_pos : 0 < M := by dsimp [M]; linarith [norm_nonneg f]
      let U : Set K := {y : K | |f y| < ε}
      have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp f.continuous) continuous_const
      have hxU : x ∈ U := by change |f x| < ε; rw [hfx]; simpa using hε
      obtain ⟨φ, hφx, hφout, hφ01, hφnorm⟩ := exists_bump x hU_open hxU
      have hPφ : (P φ) x = α x := hP_at_peak x φ (le_of_eq hφnorm) hφx
      let g₁ : C₀(K, ℝ) := φ + (M⁻¹) • f
      let g₂ : C₀(K, ℝ) := φ - (M⁻¹) • f
      have hg_bound : ∀ (s : ℝ), |s| = 1 → ‖φ + (s * M⁻¹) • f‖ ≤ 1 + ε / M := by
        intro s hs
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
        intro y
        change ‖φ y + s * M⁻¹ * f y‖ ≤ 1 + ε / M
        rw [Real.norm_eq_abs]
        by_cases hyU : y ∈ U
        · have hfy : |f y| < ε := hyU
          calc |φ y + s * M⁻¹ * f y| ≤ |φ y| + |s * M⁻¹ * f y| := abs_add_le _ _
          _ = φ y + M⁻¹ * |f y| := by
            rw [abs_of_nonneg (hφ01 y).1, abs_mul, abs_mul, hs, one_mul, abs_of_pos (inv_pos.mpr hM_pos)]
          _ ≤ 1 + M⁻¹ * ε := by
            have h1 : φ y ≤ 1 := (hφ01 y).2
            have h2 : |f y| ≤ ε := le_of_lt hfy
            gcongr
          _ = 1 + ε / M := by rw [inv_mul_eq_div]
        · have hφy : φ y = 0 := hφout y hyU
          rw [hφy, zero_add, abs_mul, abs_mul, hs, one_mul, abs_of_pos (inv_pos.mpr hM_pos)]
          have hfy : |f y| ≤ ‖f‖ := by
            rw [← Real.norm_eq_abs]; exact norm_apply_le f y
          have h1 : M⁻¹ * |f y| ≤ 1 := by
            rw [inv_mul_eq_div, div_le_one hM_pos]
            dsimp [M]; linarith
          have h2 : 0 ≤ ε / M := div_nonneg (le_of_lt hε) (le_of_lt hM_pos)
          linarith
      have h1 : ‖g₁‖ ≤ 1 + ε / M := by
        have := hg_bound 1 (by norm_num); simpa [g₁] using this
      have h2 : ‖g₂‖ ≤ 1 + ε / M := by
        have := hg_bound (-1) (by norm_num)
        have heq : g₂ = φ + (-1 * M⁻¹) • f := by
          ext y; change φ y - M⁻¹ * f y = φ y + (-1 * M⁻¹) * f y; ring
        rwa [← heq] at this
      have hp1 : α x + M⁻¹ * (P f) x ≤ α x * (1 + ε / M) := by
        have h := hP_eval_le x g₁
        have hval : (P g₁) x = α x + M⁻¹ * (P f) x := by
          dsimp [g₁]; rw [map_add, map_smul]; simp [hPφ]
        rw [hval] at h
        calc α x + M⁻¹ * (P f) x ≤ |α x + M⁻¹ * (P f) x| := le_abs_self _
        _ ≤ α x * ‖g₁‖ := h
        _ ≤ α x * (1 + ε / M) := mul_le_mul_of_nonneg_left h1 (hα_nonneg x)
      have hp2 : α x - M⁻¹ * (P f) x ≤ α x * (1 + ε / M) := by
        have h := hP_eval_le x g₂
        have hval : (P g₂) x = α x - M⁻¹ * (P f) x := by
          dsimp [g₂]; rw [map_sub, map_smul]; simp [hPφ]
        rw [hval] at h
        calc α x - M⁻¹ * (P f) x ≤ |α x - M⁻¹ * (P f) x| := le_abs_self _
        _ ≤ α x * ‖g₂‖ := h
        _ ≤ α x * (1 + ε / M) := mul_le_mul_of_nonneg_left h2 (hα_nonneg x)
      have hbound : |(P f) x| ≤ α x * ε := by
        rw [abs_le]
        constructor
        · have : -((P f) x / M) ≤ α x * (ε / M) := by
            rw [div_eq_inv_mul]; linarith
          have hmul := mul_le_mul_of_nonneg_right this (le_of_lt hM_pos)
          have hM0 : M ≠ 0 := ne_of_gt hM_pos
          field_simp [hM0] at hmul; linarith
        · have : (P f) x / M ≤ α x * (ε / M) := by
            rw [div_eq_inv_mul]; linarith
          have hmul := mul_le_mul_of_nonneg_right this (le_of_lt hM_pos)
          have hM0 : M ≠ 0 := ne_of_gt hM_pos
          field_simp [hM0] at hmul; linarith
      calc |(P f) x| ≤ α x * ε := hbound
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hα_le_one x) (le_of_lt hε)
      _ = ε := one_mul ε
    by_contra hne
    have hpos : 0 < |(P f) x| := abs_pos.mpr hne
    have := habs_le (|(P f) x| / 2) (half_pos hpos)
    linarith
  -- Pointwise multiplication formula: (P f) x = α x * f x
  have hP_mul : ∀ (f : C₀(K, ℝ)) (x : K), (P f) x = α x * f x := by
    intro f x
    obtain ⟨φ, hφx, _, _, hφnorm⟩ := exists_bump x isOpen_univ (Set.mem_univ x)
    have hPφ : (P φ) x = α x := hP_at_peak x φ (le_of_eq hφnorm) hφx
    let h : C₀(K, ℝ) := f - (f x) • φ
    have hhx : h x = 0 := by dsimp [h]; simp [hφx]
    have hPh : (P h) x = 0 := hP_zero_of_eval_zero x h hhx
    have hval : (P h) x = (P f) x - f x * (P φ) x := by
      dsimp [h]; rw [map_sub, map_smul]; simp
    rw [hval, hPφ] at hPh
    linarith
  -- Idempotence: α x = 0 ∨ α x = 1
  have hα_zero_or_one : ∀ x : K, α x = 0 ∨ α x = 1 := by
    intro x
    obtain ⟨φ, hφx, _, _, hφnorm⟩ := exists_bump x isOpen_univ (Set.mem_univ x)
    have h1 : (P (P φ)) x = (P φ) x := congrArg (fun g : C₀(K, ℝ) => g x) (hP_idem φ)
    rw [hP_mul (P φ) x, hP_mul φ x, hφx, mul_one] at h1
    have h2 : α x * (α x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  -- Continuity of α
  have hα_cont : Continuous α := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨φ, hφx₀, _, _, _⟩ := exists_bump x₀ isOpen_univ (Set.mem_univ x₀)
    have hne : φ x₀ ≠ 0 := by rw [hφx₀]; norm_num
    have hcont_div : ContinuousAt (fun x => (P φ) x / φ x) x₀ :=
      (P φ).continuous.continuousAt.div φ.continuous.continuousAt hne
    refine hcont_div.congr ?_
    have hopen : IsOpen {x : K | φ x ≠ 0} := isOpen_ne_fun φ.continuous continuous_const
    filter_upwards [hopen.mem_nhds hne] with x hx
    rw [hP_mul φ x, mul_div_cancel_right₀ _ hx]
  -- Clopen set S = {x | α x = 1}
  let S : Set K := {x : K | α x = 1}
  have hS_closed : IsClosed S := isClosed_eq hα_cont continuous_const
  have hSc_closed : IsClosed Sᶜ := by
    have heq : Sᶜ = {x : K | α x = 0} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, S]
      rcases hα_zero_or_one x with h | h <;> simp [h]
    rw [heq]
    exact isClosed_eq hα_cont continuous_const
  have hS_clopen : IsClopen S := ⟨hS_closed, isClosed_compl_iff.mp hSc_closed⟩
  rcases isClopen_iff.mp hS_clopen with hS_empty | hS_univ
  · apply hE_bot
    ext u
    simp only [Submodule.mem_bot]
    constructor
    · intro hu
      ext x
      have hx : α x = 0 := by
        rcases hα_zero_or_one x with h | h
        · exact h
        · exfalso; have : x ∈ S := h; rw [hS_empty] at this; exact this
      have h1 : u x = (P u) x := (congrArg (fun g : C₀(K, ℝ) => g x) (hP_eq_self u hu)).symm
      rw [h1, hP_mul u x, hx, zero_mul]; rfl
    · rintro rfl; exact E.zero_mem
  · apply hE_top
    ext f
    simp only [Submodule.mem_top, iff_true]
    have hPf : P f = f := by
      ext x
      have hx : α x = 1 := by
        have : x ∈ S := by rw [hS_univ]; trivial
        exact this
      rw [hP_mul f x, hx, one_mul]
    rw [← hPf]
    exact hP_mem f
