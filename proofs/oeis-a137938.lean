import OMAStatements.S_oeis_a137938

namespace OMA.P_oeis_a137938

private lemma vert_30_0 : OMA.S_oeis_a137938.vert 30 0 = 1 := by
  simp [OMA.S_oeis_a137938.vert]

private lemma vert_30_15 : OMA.S_oeis_a137938.vert 30 15 = -1 := by
  unfold OMA.S_oeis_a137938.vert
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((15 : Fin 30) : ℕ) : ℂ) / ((30 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    change 2 * (Real.pi : ℂ) * Complex.I * ((15 : ℕ) : ℂ) / ((30 : ℕ) : ℂ) = _
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma vert_30_16 : OMA.S_oeis_a137938.vert 30 16 = -OMA.S_oeis_a137938.vert 30 1 := by
  unfold OMA.S_oeis_a137938.vert
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((16 : Fin 30) : ℕ) : ℂ) / ((30 : ℕ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((1 : Fin 30) : ℕ) : ℂ) / ((30 : ℕ) : ℂ) +
      (Real.pi : ℂ) * Complex.I := by
    change 2 * (Real.pi : ℂ) * Complex.I * ((16 : ℕ) : ℂ) / ((30 : ℕ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((30 : ℕ) : ℂ) + _
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma one_mem_pts (n : ℕ) (hn : n = 30) : (1 : ℂ) ∈ OMA.S_oeis_a137938.pts n := by
  subst hn
  unfold OMA.S_oeis_a137938.pts
  rw [Finset.mem_image]
  refine ⟨((0, 1), (15, 16)), ?_, ?_⟩
  · simp
  · unfold OMA.S_oeis_a137938.crossPt OMA.S_oeis_a137938.chordMeet
    dsimp only
    rw [vert_30_0, vert_30_15, vert_30_16]
    have hdiff : (-1 : ℂ) - -OMA.S_oeis_a137938.vert 30 1 = OMA.S_oeis_a137938.vert 30 1 - 1 := by
      ring
    rw [hdiff]
    have him : ((OMA.S_oeis_a137938.vert 30 1 - 1) * star (OMA.S_oeis_a137938.vert 30 1 - 1)).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj]
      simp
    rw [him, div_zero, neg_zero]
    simp

private lemma eight_le_mult (n : ℕ) (hn : n = 30) : 8 ≤ OMA.S_oeis_a137938.mult n 1 := by
  subst hn
  classical
  unfold OMA.S_oeis_a137938.mult
  let S : Finset (Fin 30 × Fin 30) :=
    {(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9)}
  have hcard : S.card = 8 := by decide
  rw [← hcard]
  apply Finset.card_le_card
  intro d hd
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ d, ?_⟩
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by rw [vert_30_0, sub_self, zero_div, Complex.zero_im]⟩

private lemma main_false
    (h : ∀ k : ℕ, 1 ≤ k → ∀ p ∈ OMA.S_oeis_a137938.pts (30 * k), p ≠ 0 →
      OMA.S_oeis_a137938.mult (30 * k) p ≤ 7) : False := by
  have hk : ∀ k : ℕ, 1 ≤ k → 30 * k = 30 → False := fun k hk1 h30 => by
    have h7 := h k hk1 1 (one_mem_pts (30 * k) h30) one_ne_zero
    have h8 := eight_le_mult (30 * k) h30
    omega
  exact hk 1 (le_refl 1) (mul_one 30)

end OMA.P_oeis_a137938

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a137938.main) :=
  fun h => OMA.P_oeis_a137938.main_false h.2.2.2
