import OMAStatements.S_mo_403988
import Mathlib

namespace OMA_mo_403988_Proof

noncomputable section

abbrev SL3 := Matrix.SpecialLinearGroup (Fin 3) ℤ

private def matR (x : SL3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((x.1 i j : ℤ) : ℝ)

private lemma matR_mul (x y : SL3) : matR (x * y) = matR x * matR y := by
  ext i j
  simp [matR, Matrix.mul_apply]

private lemma matR_one : matR 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matR, Matrix.one_apply, h]

/-- Squared Frobenius norm of a 3×3 real matrix. -/
private def frobSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

private lemma frobSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobSq_pos (x : SL3) : 0 < frobSq (matR x) := by
  by_contra h
  have hle : frobSq (matR x) ≤ 0 := le_of_not_gt h
  have heq : frobSq (matR x) = 0 := le_antisymm hle (frobSq_nonneg _)
  have hzero : ∀ i j : Fin 3, x.1 i j = 0 := by
    intro i j
    have hi : ∑ j' : Fin 3, (matR x i j') ^ 2 = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg (fun l _ => sq_nonneg (matR x k l)))).mp heq i (Finset.mem_univ i)
      exact h1
    have hj : (matR x i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (matR x i l))).mp hi j (Finset.mem_univ j)
    have h0 : ((x.1 i j : ℤ) : ℝ) = 0 := sq_eq_zero_iff.mp hj
    exact Int.cast_eq_zero.mp h0
  have hx0 : x.1 = 0 := by ext i j; exact hzero i j
  have hdet : x.1.det = 1 := x.2
  rw [hx0, Matrix.det_zero] at hdet
  omega

private lemma frobSq_ge_one (x : SL3) : 1 ≤ frobSq (matR x) := by
  have hpos := frobSq_pos x
  have hex : ∃ i j : Fin 3, x.1 i j ≠ 0 := by
    by_contra hall
    push_neg at hall
    have : frobSq (matR x) = 0 := by
      simp [frobSq, matR, hall]
    linarith
  obtain ⟨i0, j0, hij⟩ := hex
  have hsq1 : (1 : ℝ) ≤ ((x.1 i0 j0 : ℤ) : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |x.1 i0 j0| := Int.one_le_abs hij
    have habsR : (1 : ℝ) ≤ |((x.1 i0 j0 : ℤ) : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs ((x.1 i0 j0 : ℤ) : ℝ)]
  have hrow : ((x.1 i0 j0 : ℤ) : ℝ) ^ 2 ≤ ∑ j : Fin 3, (matR x i0 j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (matR x i0 j)) (Finset.mem_univ j0)
  have htot : ∑ j : Fin 3, (matR x i0 j) ^ 2 ≤ frobSq (matR x) :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (matR x i j))
      (Finset.mem_univ i0)
  linarith

private lemma frobSq_mul_le (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  unfold frobSq
  calc
    ∑ i : Fin 3, ∑ j : Fin 3, ((A * B) i j) ^ 2
        = ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, A i k * B k j) ^ 2 := by
          simp [Matrix.mul_apply]
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, (A i k) ^ 2) * (∑ k : Fin 3, (B k j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = (∑ i : Fin 3, ∑ k : Fin 3, (A i k) ^ 2) * (∑ j : Fin 3, ∑ k : Fin 3, (B k j) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin 3, ∑ k : Fin 3, (A i k) ^ 2) * (∑ k : Fin 3, ∑ j : Fin 3, (B k j) ^ 2) := by
          congr 1; exact Finset.sum_comm

private def qMap (x : SL3) : ℝ :=
  Real.log (frobSq (matR x)) - Real.log (frobSq (matR x⁻¹))

private lemma qMap_right_bound (x u : SL3) :
    |qMap (x * u) - qMap x| ≤ 2 * (Real.log (frobSq (matR u)) + Real.log (frobSq (matR u⁻¹))) := by
  have hx := frobSq_pos x
  have hxi := frobSq_pos x⁻¹
  have hu := frobSq_pos u
  have hui := frobSq_pos u⁻¹
  have hxu := frobSq_pos (x * u)
  have hxui := frobSq_pos (x * u)⁻¹
  have hlu0 : 0 ≤ Real.log (frobSq (matR u)) := Real.log_nonneg (frobSq_ge_one u)
  have hlui0 : 0 ≤ Real.log (frobSq (matR u⁻¹)) := Real.log_nonneg (frobSq_ge_one u⁻¹)
  have h1 : frobSq (matR (x * u)) ≤ frobSq (matR x) * frobSq (matR u) := by
    rw [matR_mul]; exact frobSq_mul_le _ _
  have h2 : frobSq (matR x) ≤ frobSq (matR (x * u)) * frobSq (matR u⁻¹) := by
    have : x = (x * u) * u⁻¹ := by group
    conv_lhs => rw [this, matR_mul]
    exact frobSq_mul_le _ _
  have h3 : frobSq (matR (x * u)⁻¹) ≤ frobSq (matR u⁻¹) * frobSq (matR x⁻¹) := by
    rw [mul_inv_rev, matR_mul]; exact frobSq_mul_le _ _
  have h4 : frobSq (matR x⁻¹) ≤ frobSq (matR u) * frobSq (matR (x * u)⁻¹) := by
    have : x⁻¹ = u * (x * u)⁻¹ := by group
    conv_lhs => rw [this, matR_mul]
    exact frobSq_mul_le _ _
  have hl1 : Real.log (frobSq (matR (x * u))) ≤ Real.log (frobSq (matR x)) + Real.log (frobSq (matR u)) := by
    rw [← Real.log_mul hx.ne' hu.ne']; exact Real.log_le_log hxu h1
  have hl2 : Real.log (frobSq (matR x)) ≤ Real.log (frobSq (matR (x * u))) + Real.log (frobSq (matR u⁻¹)) := by
    rw [← Real.log_mul hxu.ne' hui.ne']; exact Real.log_le_log hx h2
  have hl3 : Real.log (frobSq (matR (x * u)⁻¹)) ≤ Real.log (frobSq (matR u⁻¹)) + Real.log (frobSq (matR x⁻¹)) := by
    rw [← Real.log_mul hui.ne' hxi.ne']; exact Real.log_le_log hxui h3
  have hl4 : Real.log (frobSq (matR x⁻¹)) ≤ Real.log (frobSq (matR u)) + Real.log (frobSq (matR (x * u)⁻¹)) := by
    rw [← Real.log_mul hu.ne' hxui.ne']; exact Real.log_le_log hxi h4
  unfold qMap
  rw [abs_le]
  constructor <;> linarith

/-- Explicit matrix U = [[1, 10, 0], [0, 1, 10], [0, 0, 1]] in SL(3, ℤ). -/
private def U10 : SL3 :=
  ⟨!![1, 10, 0; 0, 1, 10; 0, 0, 1], by decide⟩

/-- Cyclic shift permutation matrix P in SL(3, ℤ): (P * A) i j = A (i + 1) j. -/
private def Pshift : SL3 :=
  ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by decide⟩

private def cycPow : Fin 3 → SL3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Pshift
  | ⟨2, _⟩ => Pshift * Pshift

private lemma U10_inv_val :
    (U10⁻¹ : SL3).1 = !![1, -10, 100; 0, 1, -10; 0, 0, 1] := by
  have hmul : U10 * ⟨!![1, -10, 100; 0, 1, -10; 0, 0, 1], by decide⟩ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have heq : (U10⁻¹ : SL3) = ⟨!![1, -10, 100; 0, 1, -10; 0, 0, 1], by decide⟩ :=
    inv_eq_of_mul_eq_one_right hmul
  exact congr_arg Subtype.val heq

private lemma frobSq_U10 : frobSq (matR U10) = 203 := by
  simp only [frobSq, matR, U10, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

private lemma frobSq_U10_inv : frobSq (matR U10⁻¹) = 10203 := by
  simp only [frobSq, matR, U10_inv_val, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num

private lemma frobSq_mul_Pshift (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq (A * matR Pshift) = frobSq A := by
  simp only [frobSq, matR, Pshift, Fin.sum_univ_three, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma frobSq_Pshift_mul (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq (matR Pshift * A) = frobSq A := by
  simp only [frobSq, matR, Pshift, Fin.sum_univ_three, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma frobSq_mul_cycPow (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    frobSq (A * matR (cycPow k)) = frobSq A := by
  fin_cases k
  · simp [cycPow, matR_one]
  · exact frobSq_mul_Pshift A
  · simp only [cycPow, matR_mul, ← Matrix.mul_assoc]
    rw [frobSq_mul_Pshift, frobSq_mul_Pshift]

private lemma frobSq_cycPow_mul (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    frobSq (matR (cycPow k) * A) = frobSq A := by
  fin_cases k
  · simp [cycPow, matR_one]
  · exact frobSq_Pshift_mul A
  · simp only [cycPow, matR_mul, Matrix.mul_assoc]
    rw [frobSq_Pshift_mul, frobSq_Pshift_mul]

private lemma frobSq_mul_cycPow_inv (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    frobSq (A * matR (cycPow k)⁻¹) = frobSq A := by
  have h := frobSq_mul_cycPow (A * matR (cycPow k)⁻¹) k
  rw [Matrix.mul_assoc, ← matR_mul, inv_mul_cancel, matR_one, Matrix.mul_one] at h
  exact h.symm

private lemma frobSq_cycPow_inv_mul (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    frobSq (matR (cycPow k)⁻¹ * A) = frobSq A := by
  have h := frobSq_cycPow_mul (matR (cycPow k)⁻¹ * A) k
  rw [← Matrix.mul_assoc, ← matR_mul, mul_inv_cancel, matR_one, Matrix.one_mul] at h
  exact h.symm

/-- Elementary quadratic lower bound: (a - b + c)^2 ≥ a^2/2 - 2 b^2 - 2 c^2. -/
private lemma sq_sub_add_ge (a b c : ℝ) :
    a ^ 2 / 2 - 2 * b ^ 2 - 2 * c ^ 2 ≤ (a - b + c) ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b + 2 * c), sq_nonneg (b + c)]

/-- Lower bound on `frobSq (A * matR U10⁻¹)` when column 0 of A has squared norm ≥ frobSq A / 3. -/
private lemma frobSq_mul_U10_inv_ge (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hcol : frobSq A / 3 ≤ ∑ i : Fin 3, (A i 0) ^ 2) :
    1400 * frobSq A ≤ frobSq (A * matR U10⁻¹) := by
  have hcol2 : ∑ i : Fin 3, ((A * matR U10⁻¹) i 2) ^ 2 ≤ frobSq (A * matR U10⁻¹) := by
    unfold frobSq
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hentry : ∀ i : Fin 3,
      (A * matR U10⁻¹) i 2 = 100 * A i 0 - 10 * A i 1 + A i 2 := by
    intro i
    simp only [Matrix.mul_apply, matR, U10_inv_val, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hsum : ∑ i : Fin 3, ((100 * A i 0) ^ 2 / 2 - 2 * (10 * A i 1) ^ 2 - 2 * (A i 2) ^ 2) ≤
      ∑ i : Fin 3, ((A * matR U10⁻¹) i 2) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hentry i]
    exact sq_sub_add_ge (100 * A i 0) (10 * A i 1) (A i 2)
  have h1 : ∑ i : Fin 3, (A i 1) ^ 2 ≤ frobSq A := by
    unfold frobSq
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ (1 : Fin 3))
  have h2 : ∑ i : Fin 3, (A i 2) ^ 2 ≤ frobSq A := by
    unfold frobSq
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hlin : ∑ i : Fin 3, ((100 * A i 0) ^ 2 / 2 - 2 * (10 * A i 1) ^ 2 - 2 * (A i 2) ^ 2) =
      5000 * (∑ i : Fin 3, (A i 0) ^ 2) - 200 * (∑ i : Fin 3, (A i 1) ^ 2) -
        2 * (∑ i : Fin 3, (A i 2) ^ 2) := by
    simp only [Fin.sum_univ_three]
    ring
  have hnn := frobSq_nonneg A
  linarith

/-- Lower bound on `frobSq (matR U10⁻¹ * A)` when row 2 of A has squared norm ≥ frobSq A / 3. -/
private lemma frobSq_U10_inv_mul_ge (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hrow : frobSq A / 3 ≤ ∑ j : Fin 3, (A 2 j) ^ 2) :
    1400 * frobSq A ≤ frobSq (matR U10⁻¹ * A) := by
  have hrow0 : ∑ j : Fin 3, ((matR U10⁻¹ * A) 0 j) ^ 2 ≤ frobSq (matR U10⁻¹ * A) := by
    unfold frobSq
    exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin 3))
  have hentry : ∀ j : Fin 3,
      (matR U10⁻¹ * A) 0 j = 100 * A 2 j - 10 * A 1 j + A 0 j := by
    intro j
    simp only [Matrix.mul_apply, matR, U10_inv_val, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hsum : ∑ j : Fin 3, ((100 * A 2 j) ^ 2 / 2 - 2 * (10 * A 1 j) ^ 2 - 2 * (A 0 j) ^ 2) ≤
      ∑ j : Fin 3, ((matR U10⁻¹ * A) 0 j) ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hentry j]
    exact sq_sub_add_ge (100 * A 2 j) (10 * A 1 j) (A 0 j)
  have h1 : ∑ j : Fin 3, (A 1 j) ^ 2 ≤ frobSq A := by
    unfold frobSq
    exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.mem_univ (1 : Fin 3))
  have h0 : ∑ j : Fin 3, (A 0 j) ^ 2 ≤ frobSq A := by
    unfold frobSq
    exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin 3))
  have hlin : ∑ j : Fin 3, ((100 * A 2 j) ^ 2 / 2 - 2 * (10 * A 1 j) ^ 2 - 2 * (A 0 j) ^ 2) =
      5000 * (∑ j : Fin 3, (A 2 j) ^ 2) - 200 * (∑ j : Fin 3, (A 1 j) ^ 2) -
        2 * (∑ j : Fin 3, (A 0 j) ^ 2) := by
    simp only [Fin.sum_univ_three]
    ring
  have hnn := frobSq_nonneg A
  linarith

private lemma log_ratio_gt_one : (1 : ℝ) ≤ Real.log (1400 / 203) := by
  have hexp : Real.exp 1 ≤ (1400 : ℝ) / 203 := by
    have h := Real.exp_one_lt_d9
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hexp

/-- The 6 generators: 3 for stepping up, 3 for stepping down. -/
private def upGen (k : Fin 3) : SL3 := cycPow k * U10⁻¹ * (cycPow k)⁻¹
private def downGen (k : Fin 3) : SL3 := cycPow k * U10 * (cycPow k)⁻¹

private lemma frobSq_upGen (k : Fin 3) : frobSq (matR (upGen k)) = 10203 := by
  simp only [upGen, matR_mul]
  rw [frobSq_mul_cycPow_inv, frobSq_cycPow_mul, frobSq_U10_inv]

private lemma frobSq_downGen (k : Fin 3) : frobSq (matR (downGen k)) = 203 := by
  simp only [downGen, matR_mul]
  rw [frobSq_mul_cycPow_inv, frobSq_cycPow_mul, frobSq_U10]

private lemma upGen_inv (k : Fin 3) : (upGen k)⁻¹ = downGen k := by
  simp [upGen, downGen, mul_assoc]

private lemma downGen_inv (k : Fin 3) : (downGen k)⁻¹ = upGen k := by
  simp [upGen, downGen, mul_assoc]

private lemma exists_max_col (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ k : Fin 3, frobSq (A * matR (cycPow k)) / 3 ≤ ∑ i : Fin 3, ((A * matR (cycPow k)) i 0) ^ 2 := by
  have htot : (∑ i : Fin 3, (A i 0) ^ 2) + (∑ i : Fin 3, (A i 1) ^ 2) + (∑ i : Fin 3, (A i 2) ^ 2) =
      frobSq A := by
    simp only [frobSq, Fin.sum_univ_three]; ring
  have hcase : frobSq A / 3 ≤ ∑ i : Fin 3, (A i 0) ^ 2 ∨
      frobSq A / 3 ≤ ∑ i : Fin 3, (A i 1) ^ 2 ∨
      frobSq A / 3 ≤ ∑ i : Fin 3, (A i 2) ^ 2 := by
    by_contra h; push_neg at h; linarith
  rcases hcase with h0 | h1 | h2
  · refine ⟨0, ?_⟩
    rw [frobSq_mul_cycPow]
    simpa [cycPow, matR_one] using h0
  · refine ⟨2, ?_⟩
    rw [frobSq_mul_cycPow]
    have hcol : ∀ i : Fin 3, (A * matR (cycPow 2)) i 0 = A i 1 := by
      intro i
      change (A * matR (Pshift * Pshift)) i 0 = A i 1
      rw [matR_mul]
      simp only [Matrix.mul_apply, matR, Pshift, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    simpa [hcol] using h1
  · refine ⟨1, ?_⟩
    rw [frobSq_mul_cycPow]
    have hcol : ∀ i : Fin 3, (A * matR (cycPow 1)) i 0 = A i 2 := by
      intro i
      simp only [cycPow, Matrix.mul_apply, matR, Pshift, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    simpa [hcol] using h2

private lemma exists_max_row (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ k : Fin 3, frobSq (matR (cycPow k)⁻¹ * A) / 3 ≤ ∑ j : Fin 3, ((matR (cycPow k)⁻¹ * A) 2 j) ^ 2 := by
  have htot : (∑ j : Fin 3, (A 0 j) ^ 2) + (∑ j : Fin 3, (A 1 j) ^ 2) + (∑ j : Fin 3, (A 2 j) ^ 2) =
      frobSq A := by
    simp only [frobSq, Fin.sum_univ_three]
  have hcase : frobSq A / 3 ≤ ∑ j : Fin 3, (A 0 j) ^ 2 ∨
      frobSq A / 3 ≤ ∑ j : Fin 3, (A 1 j) ^ 2 ∨
      frobSq A / 3 ≤ ∑ j : Fin 3, (A 2 j) ^ 2 := by
    by_contra h; push_neg at h; linarith
  have hPinv : (Pshift⁻¹ : SL3).1 = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
    have hmul : Pshift * ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by decide⟩ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have heq : (Pshift⁻¹ : SL3) = ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by decide⟩ :=
      inv_eq_of_mul_eq_one_right hmul
    exact congr_arg Subtype.val heq
  rcases hcase with h0 | h1 | h2
  · refine ⟨2, ?_⟩
    rw [frobSq_cycPow_inv_mul]
    have hrow : ∀ j : Fin 3, (matR (cycPow 2)⁻¹ * A) 2 j = A 0 j := by
      intro j
      change (matR (Pshift * Pshift)⁻¹ * A) 2 j = A 0 j
      rw [mul_inv_rev, matR_mul]
      simp only [Matrix.mul_apply, matR, hPinv, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    simpa [hrow] using h0
  · refine ⟨1, ?_⟩
    rw [frobSq_cycPow_inv_mul]
    have hrow : ∀ j : Fin 3, (matR (cycPow 1)⁻¹ * A) 2 j = A 1 j := by
      intro j
      simp only [cycPow, Matrix.mul_apply, matR, hPinv, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    simpa [hrow] using h1
  · refine ⟨0, ?_⟩
    rw [frobSq_cycPow_inv_mul]
    simpa [cycPow, matR_one] using h2

private lemma step_up (x : SL3) :
    ∃ k : Fin 3, 1 ≤ qMap (x * upGen k) - qMap x ∧
      qMap (x * upGen k) - qMap x ≤ 2 * (Real.log 10203 + Real.log 203) := by
  obtain ⟨k, hk⟩ := exists_max_col (matR x)
  refine ⟨k, ?_, ?_⟩
  · have hx := frobSq_pos x
    have hxi := frobSq_pos x⁻¹
    have hxu := frobSq_pos (x * upGen k)
    have hxui := frobSq_pos (x * upGen k)⁻¹
    have hnum : 1400 * frobSq (matR x) ≤ frobSq (matR (x * upGen k)) := by
      have h1 := frobSq_mul_U10_inv_ge (matR x * matR (cycPow k)) hk
      rw [frobSq_mul_cycPow] at h1
      have h2 : frobSq (matR (x * upGen k)) = frobSq (matR x * matR (cycPow k) * matR U10⁻¹) := by
        simp only [upGen, matR_mul]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, frobSq_mul_cycPow_inv]
      linarith
    have hden : frobSq (matR (x * upGen k)⁻¹) ≤ 203 * frobSq (matR x⁻¹) := by
      have h1 : frobSq (matR (x * upGen k)⁻¹) ≤ frobSq (matR (upGen k)⁻¹) * frobSq (matR x⁻¹) := by
        rw [mul_inv_rev, matR_mul]; exact frobSq_mul_le _ _
      rw [upGen_inv, frobSq_downGen] at h1
      exact h1
    have hlog1 : Real.log 1400 + Real.log (frobSq (matR x)) ≤ Real.log (frobSq (matR (x * upGen k))) := by
      rw [← Real.log_mul (by norm_num) hx.ne']
      exact Real.log_le_log (by positivity) hnum
    have hlog2 : Real.log (frobSq (matR (x * upGen k)⁻¹)) ≤ Real.log 203 + Real.log (frobSq (matR x⁻¹)) := by
      rw [← Real.log_mul (by norm_num) hxi.ne']
      exact Real.log_le_log hxui hden
    have hlog3 : Real.log 1400 - Real.log 203 = Real.log (1400 / 203) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
    have hgt := log_ratio_gt_one
    unfold qMap
    linarith
  · have h := (abs_le.mp (qMap_right_bound x (upGen k))).2
    rw [frobSq_upGen, upGen_inv, frobSq_downGen] at h
    exact h

private lemma step_down (x : SL3) :
    ∃ k : Fin 3, 1 ≤ qMap x - qMap (x * downGen k) ∧
      qMap x - qMap (x * downGen k) ≤ 2 * (Real.log 10203 + Real.log 203) := by
  obtain ⟨k, hk⟩ := exists_max_row (matR x⁻¹)
  refine ⟨k, ?_, ?_⟩
  · have hx := frobSq_pos x
    have hxi := frobSq_pos x⁻¹
    have hxu := frobSq_pos (x * downGen k)
    have hxui := frobSq_pos (x * downGen k)⁻¹
    have hnum : frobSq (matR (x * downGen k)) ≤ 203 * frobSq (matR x) := by
      have h1 : frobSq (matR (x * downGen k)) ≤ frobSq (matR x) * frobSq (matR (downGen k)) := by
        rw [matR_mul]; exact frobSq_mul_le _ _
      rw [frobSq_downGen] at h1
      linarith
    have hden : 1400 * frobSq (matR x⁻¹) ≤ frobSq (matR (x * downGen k)⁻¹) := by
      have h1 := frobSq_U10_inv_mul_ge (matR (cycPow k)⁻¹ * matR x⁻¹) hk
      rw [frobSq_cycPow_inv_mul] at h1
      have h2 : frobSq (matR (x * downGen k)⁻¹) = frobSq (matR U10⁻¹ * (matR (cycPow k)⁻¹ * matR x⁻¹)) := by
        rw [mul_inv_rev, downGen_inv]
        simp only [upGen, matR_mul, Matrix.mul_assoc]
        rw [frobSq_cycPow_mul]
      linarith
    have hlog1 : Real.log (frobSq (matR (x * downGen k))) ≤ Real.log 203 + Real.log (frobSq (matR x)) := by
      rw [← Real.log_mul (by norm_num) hx.ne']
      exact Real.log_le_log hxu hnum
    have hlog2 : Real.log 1400 + Real.log (frobSq (matR x⁻¹)) ≤ Real.log (frobSq (matR (x * downGen k)⁻¹)) := by
      rw [← Real.log_mul (by norm_num) hxi.ne']
      exact Real.log_le_log (by positivity) hden
    have hlog3 : Real.log 1400 - Real.log 203 = Real.log (1400 / 203) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
    have hgt := log_ratio_gt_one
    unfold qMap
    linarith
  · have h := (abs_le.mp (qMap_right_bound x (downGen k))).1
    rw [frobSq_downGen, downGen_inv, frobSq_upGen] at h
    linarith

end

end OMA_mo_403988_Proof

open OMA_mo_403988_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_403988.main := by
  intro d hleft hfin
  letI : MetricSpace SL3 := d
  let K : ℝ := 2 * (Real.log 10203 + Real.log 203) + 1
  have hKpos : 0 < K := by
    have h1 : (0 : ℝ) ≤ Real.log 10203 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) ≤ Real.log 203 := Real.log_nonneg (by norm_num)
    dsimp [K]; linarith
  refine ⟨qMap, K, hKpos, ?_⟩
  intro R hR
  -- Bound on qMap over the finite ball B_R
  let B : Finset SL3 := (hfin R).toFinset
  let S1 : ℝ := 1 + 2 * ∑ u ∈ B, (Real.log (frobSq (matR u)) + Real.log (frobSq (matR u⁻¹)))
  -- Bound on generator distances
  let D : ℝ := 1 + (∑ k : Fin 3, d.dist 1 (upGen k)) + (∑ k : Fin 3, d.dist 1 (downGen k))
  have hDpos : 0 < D := by
    have h1 : 0 ≤ ∑ k : Fin 3, d.dist 1 (upGen k) :=
      Finset.sum_nonneg fun k _ => dist_nonneg
    have h2 : 0 ≤ ∑ k : Fin 3, d.dist 1 (downGen k) :=
      Finset.sum_nonneg fun k _ => dist_nonneg
    dsimp [D]; linarith
  have hDup : ∀ k : Fin 3, d.dist 1 (upGen k) ≤ D := by
    intro k
    have h1 : d.dist 1 (upGen k) ≤ ∑ j : Fin 3, d.dist 1 (upGen j) :=
      Finset.single_le_sum (fun j _ => dist_nonneg) (Finset.mem_univ k)
    have h2 : 0 ≤ ∑ j : Fin 3, d.dist 1 (downGen j) :=
      Finset.sum_nonneg fun j _ => dist_nonneg
    dsimp [D]; linarith
  have hDdown : ∀ k : Fin 3, d.dist 1 (downGen k) ≤ D := by
    intro k
    have h1 : 0 ≤ ∑ j : Fin 3, d.dist 1 (upGen j) :=
      Finset.sum_nonneg fun j _ => dist_nonneg
    have h2 : d.dist 1 (downGen k) ≤ ∑ j : Fin 3, d.dist 1 (downGen j) :=
      Finset.single_le_sum (fun j _ => dist_nonneg) (Finset.mem_univ k)
    dsimp [D]; linarith
  let M : ℕ := Nat.ceil R + 1
  let S : ℝ := max S1 ((M : ℝ) * D + 1)
  have hSpos : 0 < S := by
    have hM : (0 : ℝ) ≤ (M : ℝ) * D := by positivity
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨S, hSpos, ?_⟩
  intro x
  constructor
  · -- Bornologous
    intro z hxz
    have hu_mem : x⁻¹ * z ∈ B := by
      rw [Set.Finite.mem_toFinset]
      change d.dist 1 (x⁻¹ * z) ≤ R
      have hinv : d.dist 1 (x⁻¹ * z) = d.dist x z := by
        have := hleft x 1 (x⁻¹ * z)
        simpa [mul_assoc] using this.symm
      rw [hinv]
      exact le_of_lt hxz
    have hbd := qMap_right_bound x (x⁻¹ * z)
    have hxz_eq : x * (x⁻¹ * z) = z := by group
    rw [hxz_eq] at hbd
    have hterm : Real.log (frobSq (matR (x⁻¹ * z))) + Real.log (frobSq (matR (x⁻¹ * z)⁻¹)) ≤
        ∑ u ∈ B, (Real.log (frobSq (matR u)) + Real.log (frobSq (matR u⁻¹))) := by
      refine Finset.single_le_sum (f := fun u : SL3 => Real.log (frobSq (matR u)) + Real.log (frobSq (matR u⁻¹))) (fun u _ => ?_) hu_mem
      have h1 : 0 ≤ Real.log (frobSq (matR u)) := Real.log_nonneg (frobSq_ge_one u)
      have h2 : 0 ≤ Real.log (frobSq (matR u⁻¹)) := Real.log_nonneg (frobSq_ge_one u⁻¹)
      linarith
    have hleS1 : |qMap z - qMap x| < S1 := by dsimp [S1]; linarith
    exact lt_of_lt_of_le hleS1 (le_max_left _ _)
  · -- Coarsely open
    intro y hy
    by_cases hyx : qMap x ≤ y
    · -- Walk upward M steps
      have hex_seq : ∀ n : ℕ, ∃ z : SL3,
          d.dist x z ≤ (n : ℝ) * D ∧
          qMap x + (n : ℝ) ≤ qMap z ∧
          (∀ w : ℝ, qMap x ≤ w → w ≤ qMap z →
            ∃ z' : SL3, d.dist x z' ≤ (n : ℝ) * D ∧ |w - qMap z'| < K) := by
        intro n
        induction n with
        | zero =>
          refine ⟨x, by simp, by simp, ?_⟩
          intro w h1 h2
          refine ⟨x, by simp, ?_⟩
          have hw : w = qMap x := le_antisymm h2 h1
          rw [hw, sub_self, abs_zero]
          exact hKpos
        | succ n ih =>
          obtain ⟨z, hdz, hqz, hcov⟩ := ih
          obtain ⟨k, hstep1, hstep2⟩ := step_up z
          let z1 := z * upGen k
          have hdz1 : d.dist x z1 ≤ ((n + 1 : ℕ) : ℝ) * D := by
            have htri := dist_triangle x z z1
            have hzz1 : d.dist z z1 = d.dist 1 (upGen k) := by
              have := hleft z 1 (upGen k)
              simpa [z1] using this
            have hkD := hDup k
            push_cast
            linarith
          have hqz1 : qMap x + ((n + 1 : ℕ) : ℝ) ≤ qMap z1 := by
            push_cast; linarith
          refine ⟨z1, hdz1, hqz1, ?_⟩
          intro w hw1 hw2
          by_cases hwz : w ≤ qMap z
          · obtain ⟨z', hdz', hqz'⟩ := hcov w hw1 hwz
            refine ⟨z', ?_, hqz'⟩
            push_cast; linarith
          · refine ⟨z1, hdz1, ?_⟩
            have hlt : qMap z < w := lt_of_not_ge hwz
            rw [abs_lt]
            dsimp [K]
            constructor <;> linarith
      obtain ⟨zM, _, hqM, hcovM⟩ := hex_seq M
      have hyM : y ≤ qMap zM := by
        have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
        have hy2 : y < qMap x + R := by linarith [(abs_lt.mp hy).2]
        have hMdef : (M : ℝ) = (Nat.ceil R : ℝ) + 1 := by dsimp [M]; push_cast; ring
        linarith
      obtain ⟨z', hdz', hqz'⟩ := hcovM y hyx hyM
      refine ⟨z', ?_, hqz'⟩
      exact lt_of_le_of_lt (by linarith) (lt_of_lt_of_le (by linarith : (M : ℝ) * D < (M : ℝ) * D + 1) (le_max_right _ _))
    · -- Walk downward M steps
      have hyx' : y ≤ qMap x := le_of_not_ge hyx
      have hex_seq : ∀ n : ℕ, ∃ z : SL3,
          d.dist x z ≤ (n : ℝ) * D ∧
          qMap z ≤ qMap x - (n : ℝ) ∧
          (∀ w : ℝ, qMap z ≤ w → w ≤ qMap x →
            ∃ z' : SL3, d.dist x z' ≤ (n : ℝ) * D ∧ |w - qMap z'| < K) := by
        intro n
        induction n with
        | zero =>
          refine ⟨x, by simp, by simp, ?_⟩
          intro w h1 h2
          refine ⟨x, by simp, ?_⟩
          have hw : w = qMap x := le_antisymm h2 h1
          rw [hw, sub_self, abs_zero]
          exact hKpos
        | succ n ih =>
          obtain ⟨z, hdz, hqz, hcov⟩ := ih
          obtain ⟨k, hstep1, hstep2⟩ := step_down z
          let z1 := z * downGen k
          have hdz1 : d.dist x z1 ≤ ((n + 1 : ℕ) : ℝ) * D := by
            have htri := dist_triangle x z z1
            have hzz1 : d.dist z z1 = d.dist 1 (downGen k) := by
              have := hleft z 1 (downGen k)
              simpa [z1] using this
            have hkD := hDdown k
            push_cast
            linarith
          have hqz1 : qMap z1 ≤ qMap x - ((n + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          refine ⟨z1, hdz1, hqz1, ?_⟩
          intro w hw1 hw2
          by_cases hwz : qMap z ≤ w
          · obtain ⟨z', hdz', hqz'⟩ := hcov w hwz hw2
            refine ⟨z', ?_, hqz'⟩
            push_cast; linarith
          · refine ⟨z1, hdz1, ?_⟩
            have hlt : w < qMap z := lt_of_not_ge hwz
            rw [abs_lt]
            dsimp [K]
            constructor <;> linarith
      obtain ⟨zM, _, hqM, hcovM⟩ := hex_seq M
      have hyM : qMap zM ≤ y := by
        have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
        have hy1 : qMap x - R < y := by linarith [(abs_lt.mp hy).1]
        have hMdef : (M : ℝ) = (Nat.ceil R : ℝ) + 1 := by dsimp [M]; push_cast; ring
        linarith
      obtain ⟨z', hdz', hqz'⟩ := hcovM y hyM hyx'
      refine ⟨z', ?_, hqz'⟩
      exact lt_of_le_of_lt (by linarith) (lt_of_lt_of_le (by linarith : (M : ℝ) * D < (M : ℝ) * D + 1) (le_max_right _ _))
