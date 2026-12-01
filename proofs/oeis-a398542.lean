import OMAStatements.S_oeis_a398542
import Mathlib

open OMA.S_oeis_a398542

section Helpers

private def cat : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ v ∈ (Finset.HasAntidiagonal.antidiagonal n).attach, cat v.val.1 * cat v.val.2
termination_by n => n
decreasing_by
  all_goals
    have hv := Finset.HasAntidiagonal.mem_antidiagonal.1 v.property
    omega

private noncomputable def S : PowerSeries ℚ :=
  PowerSeries.mk fun k => (Nat.choose (2 * k) k : ℚ)

private noncomputable def C : PowerSeries ℚ :=
  PowerSeries.mk fun k => (cat k : ℚ)

private noncomputable def F (u : ℕ → ℕ) (i j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (count u i j k : ℚ)

private lemma C_eq_one_add_X_mul_C_sq : C = 1 + PowerSeries.X * (C * C) := by
  ext k
  cases k with
  | zero =>
    simp [C, cat]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul]
    simp only [C, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [cat, Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n) (fun v => cat v.1 * cat v.2), Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp

private lemma coeff_X_mul_S_deriv_aux (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) =
      (2 * (2 * (k : ℚ) + 1)) * (Nat.choose (2 * k) k : ℚ) := by
  have hnat : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    have h1 : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1).factorial * (k + 1).factorial =
        (2 * (k + 1)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
      simpa [show 2 * (k + 1) - (k + 1) = k + 1 by omega] using this
    have h2 : Nat.choose (2 * k) k * k.factorial * k.factorial = (2 * k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      simpa [show 2 * k - k = k by omega] using this
    have hfac1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hfac2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hpos : 0 < (k + 1) * k.factorial * k.factorial := by
      positivity
    have heq : ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) * ((k + 1) * k.factorial * k.factorial) =
        (2 * (2 * k + 1) * Nat.choose (2 * k) k) * ((k + 1) * k.factorial * k.factorial) := by
      calc
        ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) * ((k + 1) * k.factorial * k.factorial)
          = Nat.choose (2 * (k + 1)) (k + 1) * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by ring
        _ = Nat.choose (2 * (k + 1)) (k + 1) * (k + 1).factorial * (k + 1).factorial := by rw [← hfac1]
        _ = (2 * (k + 1)).factorial := h1
        _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := hfac2
        _ = (2 * k + 2) * (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by rw [← h2]
        _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) * ((k + 1) * k.factorial * k.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  have hq : (((k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℚ) =
      ((2 * (2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq ⊢
  linarith

private lemma deriv_mul_eq (f g : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (f * g) =
      f * PowerSeries.derivative ℚ g + g * PowerSeries.derivative ℚ f := by
  simpa [smul_eq_mul] using Derivation.leibniz (PowerSeries.derivative ℚ) f g

private lemma one_sub_4X_mul_deriv_S :
    (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * PowerSeries.derivative ℚ S =
      PowerSeries.C (2 : ℚ) * S := by
  ext k
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, PowerSeries.coeff_derivative]
    simp [S]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    simp only [S, PowerSeries.coeff_mk]
    have h1 := coeff_X_mul_S_deriv_aux (m + 1)
    have h2 := coeff_X_mul_S_deriv_aux m
    push_cast at h1 h2 ⊢
    linarith

private lemma one_sub_4X_mul_S_sq :
    (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * (S * S) = 1 := by
  set G : PowerSeries ℚ := (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * (S * S)
  have hderiv : PowerSeries.derivative ℚ G = 0 := by
    have h1 : PowerSeries.derivative ℚ (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) =
        -PowerSeries.C (4 : ℚ) := by
      rw [map_sub, PowerSeries.derivative_one, deriv_mul_eq,
        PowerSeries.derivative_X, PowerSeries.derivative_C]
      ring
    have h2 : PowerSeries.derivative ℚ (S * S) =
        PowerSeries.C (2 : ℚ) * S * PowerSeries.derivative ℚ S := by
      rw [deriv_mul_eq]
      simp only [map_ofNat]
      ring
    calc
      PowerSeries.derivative ℚ G
        = (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * PowerSeries.derivative ℚ (S * S) +
            (S * S) * PowerSeries.derivative ℚ (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) :=
          deriv_mul_eq _ _
      _ = (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) *
            (PowerSeries.C (2 : ℚ) * S * PowerSeries.derivative ℚ S) +
            (S * S) * (-PowerSeries.C (4 : ℚ)) := by rw [h1, h2]
      _ = PowerSeries.C (2 : ℚ) * S *
            ((1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * PowerSeries.derivative ℚ S) -
            PowerSeries.C (4 : ℚ) * (S * S) := by ring
      _ = PowerSeries.C (2 : ℚ) * S * (PowerSeries.C (2 : ℚ) * S) -
            PowerSeries.C (4 : ℚ) * (S * S) := by rw [one_sub_4X_mul_deriv_S]
      _ = 0 := by
          simp only [map_ofNat]
          ring
  ext k
  cases k with
  | zero =>
    simp [G, S]
  | succ m =>
    have hm := congrArg (PowerSeries.coeff m) hderiv
    rw [PowerSeries.coeff_derivative, map_zero] at hm
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have h0 : PowerSeries.coeff (m + 1) G = 0 := by
      have hm' : PowerSeries.coeff (m + 1) G * ((m + 1 : ℕ) : ℚ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hm
      exact (mul_eq_zero.1 hm').resolve_right hne
    simpa [PowerSeries.coeff_one] using h0

private lemma one_sub_2XC_mul_S : (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) * S = 1 := by
  set H : PowerSeries ℚ := (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) * S
  have hsq : H * H = 1 := by
    have hC : (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) *
        (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) =
        1 - PowerSeries.C (4 : ℚ) * PowerSeries.X := by
      have h1 : PowerSeries.X * (C * C) = C - 1 := by
        have := C_eq_one_add_X_mul_C_sq
        linear_combination -this
      calc
        (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) *
            (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C)
          = 1 - PowerSeries.C (4 : ℚ) * PowerSeries.X * C +
              PowerSeries.C (4 : ℚ) * PowerSeries.X * (PowerSeries.X * (C * C)) := by
            simp only [map_ofNat]; ring
        _ = 1 - PowerSeries.C (4 : ℚ) * PowerSeries.X * C +
              PowerSeries.C (4 : ℚ) * PowerSeries.X * (C - 1) := by rw [h1]
        _ = 1 - PowerSeries.C (4 : ℚ) * PowerSeries.X := by ring
    calc
      H * H = ((1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) *
          (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C)) * (S * S) := by ring
      _ = (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * (S * S) := by rw [hC]
      _ = 1 := one_sub_4X_mul_S_sq
  have h0 : PowerSeries.constantCoeff H = 1 := by
    simp [H, S]
  have hfac : (H - 1) * (H + 1) = 0 := by
    linear_combination hsq
  have hne : H + 1 ≠ 0 := by
    intro hzero
    have := congrArg PowerSeries.constantCoeff hzero
    simp [h0] at this
  have hsub : H - 1 = 0 := (mul_eq_zero.1 hfac).resolve_right hne
  exact sub_eq_zero.1 hsub

private lemma two_XCS : PowerSeries.C (2 : ℚ) * PowerSeries.X * C * S = S - 1 := by
  have := one_sub_2XC_mul_S
  linear_combination -this

private lemma four_XSS : PowerSeries.C (4 : ℚ) * PowerSeries.X * (S * S) = S * S - 1 := by
  have := one_sub_4X_mul_S_sq
  linear_combination -this

private lemma deriv_S_eq : PowerSeries.derivative ℚ S = PowerSeries.C (2 : ℚ) * S ^ 3 := by
  have h1 := one_sub_4X_mul_deriv_S
  have h2 := one_sub_4X_mul_S_sq
  calc
    PowerSeries.derivative ℚ S
      = 1 * PowerSeries.derivative ℚ S := (one_mul _).symm
    _ = ((1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * (S * S)) * PowerSeries.derivative ℚ S := by
        rw [h2]
    _ = (S * S) * ((1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) * PowerSeries.derivative ℚ S) := by
        ring
    _ = (S * S) * (PowerSeries.C (2 : ℚ) * S) := by rw [h1]
    _ = PowerSeries.C (2 : ℚ) * S ^ 3 := by ring

private lemma deriv_S_pow (r : ℕ) :
    PowerSeries.derivative ℚ (S ^ r) = PowerSeries.C (2 * (r : ℚ)) * S ^ (r + 2) := by
  induction r with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, deriv_mul_eq, ih, deriv_S_eq]
    have hC : PowerSeries.C (2 * ((n + 1 : ℕ) : ℚ)) =
        PowerSeries.C (2 * (n : ℚ)) + PowerSeries.C (2 : ℚ) := by
      rw [← map_add]
      congr 1
      push_cast
      ring
    rw [hC]
    ring

private lemma coeff_S_sq (k : ℕ) : PowerSeries.coeff k (S ^ 2) = 4 ^ k := by
  induction k with
  | zero =>
    simp [sq, S]
  | succ m ih =>
    have h := congrArg (PowerSeries.coeff (m + 1)) one_sub_4X_mul_S_sq
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at h
    simp only [Nat.succ_ne_zero, ↓reduceIte] at h
    have hsq : S * S = S ^ 2 := (sq S).symm
    rw [hsq] at h
    have h4 : PowerSeries.coeff (m + 1) (S ^ 2) = 4 * PowerSeries.coeff m (S ^ 2) := by
      linarith
    rw [h4, ih, pow_succ]
    ring

private lemma coeff_S_odd (t : ℕ) :
    ∃ p : Polynomial ℚ, (∀ e, t < e → p.coeff e = 0) ∧
      ∀ k : ℕ, PowerSeries.coeff k (S ^ (2 * t + 1)) =
        p.eval (k : ℚ) * (Nat.choose (2 * k) k : ℚ) := by
  induction t with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · intro e he
      rw [Polynomial.coeff_one]
      simp [show e ≠ 0 by omega]
    · intro k
      simp [S]
  | succ m ih =>
    rcases ih with ⟨p, hp_deg, hp_eval⟩
    let c : ℚ := (2 * (m : ℚ) + 1)⁻¹
    let p' : Polynomial ℚ :=
      Polynomial.C c * (2 * Polynomial.X + 1) * p.comp (Polynomial.X + 1)
    refine ⟨p', ?_, ?_⟩
    · intro e he
      have hdeg_p : p.natDegree ≤ m := by
        by_contra hlt
        push Not at hlt
        have hne : p.coeff p.natDegree ≠ 0 := by
          intro hz
          have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.1 hz
          subst hp0
          simp at hlt
        exact hne (hp_deg p.natDegree hlt)
      have hdeg_comp : (p.comp (Polynomial.X + 1)).natDegree ≤ m := by
        calc
          (p.comp (Polynomial.X + 1)).natDegree ≤ p.natDegree * (Polynomial.X + 1 : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_comp_le
          _ ≤ m * 1 := by
            have hX1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
            rw [hX1]
            omega
          _ = m := mul_one m
      have hdeg_lin : (Polynomial.C c * (2 * Polynomial.X + 1)).natDegree ≤ 1 := by
        calc
          (Polynomial.C c * (2 * Polynomial.X + 1)).natDegree
            ≤ (Polynomial.C c).natDegree + (2 * Polynomial.X + 1 : Polynomial ℚ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by
              have h1 : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
              have h2 : (2 * Polynomial.X + 1 : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
              omega
          _ = 1 := zero_add 1
      have hdeg_p' : p'.natDegree ≤ m + 1 := by
        calc
          p'.natDegree ≤ (Polynomial.C c * (2 * Polynomial.X + 1)).natDegree +
              (p.comp (Polynomial.X + 1)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + m := by omega
          _ = m + 1 := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro k
      have hd := congrArg (PowerSeries.coeff k) (deriv_S_pow (2 * m + 1))
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at hd
      have hpow : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by omega
      rw [hpow]
      have h2m1 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
      have hcoef : PowerSeries.coeff k (S ^ (2 * m + 1 + 2)) =
          ((k + 1 : ℕ) : ℚ) / (2 * (2 * (m : ℚ) + 1)) * PowerSeries.coeff (k + 1) (S ^ (2 * m + 1)) := by
        have hcast : ((2 * m + 1 : ℕ) : ℚ) = 2 * (m : ℚ) + 1 := by push_cast; ring
        rw [hcast] at hd
        field_simp [h2m1]
        push_cast at hd ⊢
        linarith
      rw [hcoef, hp_eval (k + 1)]
      have hbin := coeff_X_mul_S_deriv_aux k
      simp only [p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp, c]
      push_cast at hbin ⊢
      have hstep : ((k + 1 : ℚ) / (2 * (2 * (m : ℚ) + 1))) *
          (p.eval ((k : ℚ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ)) =
          p.eval ((k : ℚ) + 1) / (2 * (2 * (m : ℚ) + 1)) *
            (((k : ℚ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ)) := by ring
      rw [hstep, hbin]
      field_simp [h2m1]

private lemma coeff_S_even (t : ℕ) :
    ∃ q : Polynomial ℚ, (∀ e, t < e → q.coeff e = 0) ∧
      ∀ k : ℕ, PowerSeries.coeff k (S ^ (2 * t + 2)) = q.eval (k : ℚ) * 4 ^ k := by
  induction t with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · intro e he
      rw [Polynomial.coeff_one]
      simp [show e ≠ 0 by omega]
    · intro k
      simpa using coeff_S_sq k
  | succ m ih =>
    rcases ih with ⟨q, hq_deg, hq_eval⟩
    let c : ℚ := ((m : ℚ) + 1)⁻¹
    let q' : Polynomial ℚ :=
      Polynomial.C c * (Polynomial.X + 1) * q.comp (Polynomial.X + 1)
    refine ⟨q', ?_, ?_⟩
    · intro e he
      have hdeg_q : q.natDegree ≤ m := by
        by_contra hlt
        push Not at hlt
        have hne : q.coeff q.natDegree ≠ 0 := by
          intro hz
          have hq0 : q = 0 := Polynomial.leadingCoeff_eq_zero.1 hz
          subst hq0
          simp at hlt
        exact hne (hq_deg q.natDegree hlt)
      have hdeg_comp : (q.comp (Polynomial.X + 1)).natDegree ≤ m := by
        calc
          (q.comp (Polynomial.X + 1)).natDegree ≤ q.natDegree * (Polynomial.X + 1 : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_comp_le
          _ ≤ m * 1 := by
            have hX1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
            rw [hX1]
            omega
          _ = m := mul_one m
      have hdeg_lin : (Polynomial.C c * (Polynomial.X + 1)).natDegree ≤ 1 := by
        calc
          (Polynomial.C c * (Polynomial.X + 1)).natDegree
            ≤ (Polynomial.C c).natDegree + (Polynomial.X + 1 : Polynomial ℚ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by
              have h1 : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
              have h2 : (Polynomial.X + 1 : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
              omega
          _ = 1 := zero_add 1
      have hdeg_q' : q'.natDegree ≤ m + 1 := by
        calc
          q'.natDegree ≤ (Polynomial.C c * (Polynomial.X + 1)).natDegree +
              (q.comp (Polynomial.X + 1)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 1 + m := by omega
          _ = m + 1 := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro k
      have hd := congrArg (PowerSeries.coeff k) (deriv_S_pow (2 * m + 2))
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at hd
      have hpow : 2 * (m + 1) + 2 = 2 * m + 2 + 2 := by omega
      rw [hpow]
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hcoef : PowerSeries.coeff k (S ^ (2 * m + 2 + 2)) =
          ((k + 1 : ℕ) : ℚ) / (4 * ((m : ℚ) + 1)) * PowerSeries.coeff (k + 1) (S ^ (2 * m + 2)) := by
        have hcast : ((2 * m + 2 : ℕ) : ℚ) = 2 * ((m : ℚ) + 1) := by push_cast; ring
        rw [hcast] at hd
        field_simp [hm1]
        push_cast at hd ⊢
        linarith
      rw [hcoef, hq_eval (k + 1)]
      simp only [q', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp, c, pow_succ]
      push_cast
      field_simp [hm1]

private lemma F_diag (u : ℕ → ℕ) (hu : ∀ h, h ≤ u h) (i : ℕ) : F u i i = C := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [F, C, count, cat]
    | succ n =>
      simp only [F, C, PowerSeries.coeff_mk]
      rw [count, cat, Finset.Icc_self, Finset.sum_singleton]
      simp only [min_eq_left (hu i)]
      rw [Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)
        (fun v => count u i i v.1 * count u i i v.2),
        Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n) (fun v => cat v.1 * cat v.2),
        Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := Finset.HasAntidiagonal.mem_antidiagonal.1 hv
      have h1 : (count u i i v.1 : ℚ) = (cat v.1 : ℚ) := by
        simpa [F, C] using ih v.1 (by omega)
      have h2 : (count u i i v.2 : ℚ) = (cat v.2 : ℚ) := by
        simpa [F, C] using ih v.2 (by omega)
      push_cast
      rw [h1, h2]

private lemma F_recurrence (u : ℕ → ℕ) (hu : ∀ h, h ≤ u h) (i j : ℕ) (hij : i < j) (hju : j ≤ u i) :
    F u i j = S + ∑ h ∈ Finset.Ioo i j, PowerSeries.X * S * F u i h * F u h (min j (u h)) := by
  have hraw : F u i j = 1 + PowerSeries.X * ∑ h ∈ Finset.Icc i j, F u i h * F u h (min j (u h)) := by
    ext k
    cases k with
    | zero =>
      simp [F, count]
    | succ n =>
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul, map_sum]
      simp only [F, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Nat.succ_ne_zero, ↓reduceIte, zero_add]
      rw [count, Nat.cast_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)
        (fun v => count u i h v.1 * count u h (min j (u h)) v.2), Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp
  have hsplit : Finset.Icc i j = insert i (insert j (Finset.Ioo i j)) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have hi_not : i ∉ insert j (Finset.Ioo i j) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo]
    omega
  have hj_not : j ∉ Finset.Ioo i j := by
    simp only [Finset.mem_Ioo]
    omega
  rw [hsplit, Finset.sum_insert hi_not, Finset.sum_insert hj_not] at hraw
  rw [min_eq_left hju, min_eq_left (hu j), F_diag u hu i, F_diag u hu j] at hraw
  have hlin : (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) * F u i j =
      1 + PowerSeries.X * ∑ h ∈ Finset.Ioo i j, F u i h * F u h (min j (u h)) := by
    have h2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := map_ofNat _ 2
    rw [h2]
    linear_combination hraw
  have hmul := congrArg (fun g => S * g) hlin
  have hlhs : S * ((1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) * F u i j) = F u i j := by
    calc
      S * ((1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) * F u i j)
        = ((1 - PowerSeries.C (2 : ℚ) * PowerSeries.X * C) * S) * F u i j := by ring
      _ = 1 * F u i j := by rw [one_sub_2XC_mul_S]
      _ = F u i j := one_mul _
  rw [hlhs] at hmul
  rw [hmul, mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => by ring

private def InSpan (d : ℕ) (g : PowerSeries ℚ) : Prop :=
  ∃ coeff : ℕ → ℚ, g = ∑ r ∈ Finset.Icc 1 (2 * d - 1), PowerSeries.C (coeff r) * S ^ r

private lemma inSpan_zero (d : ℕ) : InSpan d 0 := by
  refine ⟨fun _ => 0, ?_⟩
  simp

private lemma inSpan_add {d : ℕ} {g₁ g₂ : PowerSeries ℚ} (h1 : InSpan d g₁) (h2 : InSpan d g₂) :
    InSpan d (g₁ + g₂) := by
  rcases h1 with ⟨c₁, rfl⟩
  rcases h2 with ⟨c₂, rfl⟩
  refine ⟨fun r => c₁ r + c₂ r, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by
    rw [map_add, add_mul]

private lemma inSpan_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → PowerSeries ℚ)
    (hf : ∀ x ∈ s, InSpan d (f x)) : InSpan d (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using inSpan_zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact inSpan_add (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma inSpan_smul {d : ℕ} (a : ℚ) {g : PowerSeries ℚ} (hg : InSpan d g) :
    InSpan d (PowerSeries.C a * g) := by
  rcases hg with ⟨c, rfl⟩
  refine ⟨fun r => a * c r, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by
    rw [map_mul, mul_assoc]

private lemma inSpan_pow {d r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * d - 1) :
    InSpan d (S ^ r) := by
  refine ⟨fun k => if k = r then 1 else 0, ?_⟩
  have hmem : r ∈ Finset.Icc 1 (2 * d - 1) := Finset.mem_Icc.2 ⟨hr1, hr2⟩
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hkr
    simp [hkr]
  · intro hnot
    exact absurd hmem hnot

private lemma inSpan_XSC_mul {d d₁ : ℕ} (hd : d₁ + 1 ≤ d) {g : PowerSeries ℚ} (hg : InSpan d₁ g) :
    InSpan d (PowerSeries.X * S * g * C) := by
  rcases hg with ⟨c, rfl⟩
  have hXCS : PowerSeries.X * C * S = PowerSeries.C (1 / 2 : ℚ) * (S - 1) := by
    have h2 := two_XCS
    have hinv : PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C (2 : ℚ) = 1 := by
      rw [← map_mul]; norm_num
    calc
      PowerSeries.X * C * S
        = (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C (2 : ℚ)) * (PowerSeries.X * C * S) := by
          rw [hinv, one_mul]
      _ = PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.C (2 : ℚ) * PowerSeries.X * C * S) := by
          ring
      _ = PowerSeries.C (1 / 2 : ℚ) * (S - 1) := by rw [h2]
  have heq : PowerSeries.X * S * (∑ r ∈ Finset.Icc 1 (2 * d₁ - 1), PowerSeries.C (c r) * S ^ r) * C =
      ∑ r ∈ Finset.Icc 1 (2 * d₁ - 1), PowerSeries.C (c r / 2) * (S ^ (r + 1) - S ^ r) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hdiv : PowerSeries.C (c r / 2) = PowerSeries.C (c r) * PowerSeries.C (1 / 2 : ℚ) := by
      rw [← map_mul]; ring_nf
    calc
      PowerSeries.X * S * (PowerSeries.C (c r) * S ^ r) * C
        = PowerSeries.C (c r) * (PowerSeries.X * C * S) * S ^ r := by ring
      _ = PowerSeries.C (c r) * (PowerSeries.C (1 / 2 : ℚ) * (S - 1)) * S ^ r := by rw [hXCS]
      _ = (PowerSeries.C (c r) * PowerSeries.C (1 / 2 : ℚ)) * (S * S ^ r - S ^ r) := by ring
      _ = PowerSeries.C (c r / 2) * (S ^ (r + 1) - S ^ r) := by rw [← hdiv, pow_succ']
  rw [heq]
  refine inSpan_sum _ d _ fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  have hr2 : r ≤ 2 * d₁ - 1 := (Finset.mem_Icc.1 hr).2
  refine inSpan_smul (c r / 2) ?_
  have hsub : S ^ (r + 1) - S ^ r = S ^ (r + 1) + PowerSeries.C (-1 : ℚ) * S ^ r := by
    simp [sub_eq_add_neg]
  rw [hsub]
  exact inSpan_add (inSpan_pow (by omega) (by omega))
    (inSpan_smul (-1) (inSpan_pow (by omega) (by omega)))

private lemma inSpan_XS_mul_mul {d d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd : d₁ + d₂ ≤ d)
    {g₁ g₂ : PowerSeries ℚ} (h1 : InSpan d₁ g₁) (h2 : InSpan d₂ g₂) :
    InSpan d (PowerSeries.X * S * g₁ * g₂) := by
  rcases h1 with ⟨c₁, rfl⟩
  rcases h2 with ⟨c₂, rfl⟩
  have hXSS : PowerSeries.X * (S * S) = PowerSeries.C (1 / 4 : ℚ) * (S * S - 1) := by
    have h4 := four_XSS
    have hinv : PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (4 : ℚ) = 1 := by
      rw [← map_mul]; norm_num
    calc
      PowerSeries.X * (S * S)
        = (PowerSeries.C (1 / 4 : ℚ) * PowerSeries.C (4 : ℚ)) * (PowerSeries.X * (S * S)) := by
          rw [hinv, one_mul]
      _ = PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C (4 : ℚ) * PowerSeries.X * (S * S)) := by
          ring
      _ = PowerSeries.C (1 / 4 : ℚ) * (S * S - 1) := by rw [h4]
  have heq :
      PowerSeries.X * S * (∑ r₁ ∈ Finset.Icc 1 (2 * d₁ - 1), PowerSeries.C (c₁ r₁) * S ^ r₁) *
        (∑ r₂ ∈ Finset.Icc 1 (2 * d₂ - 1), PowerSeries.C (c₂ r₂) * S ^ r₂) =
      ∑ r₁ ∈ Finset.Icc 1 (2 * d₁ - 1), ∑ r₂ ∈ Finset.Icc 1 (2 * d₂ - 1),
        PowerSeries.X * S * (PowerSeries.C (c₁ r₁) * S ^ r₁) * (PowerSeries.C (c₂ r₂) * S ^ r₂) := by
    have h1 : PowerSeries.X * S * (∑ r₁ ∈ Finset.Icc 1 (2 * d₁ - 1), PowerSeries.C (c₁ r₁) * S ^ r₁) =
        ∑ r₁ ∈ Finset.Icc 1 (2 * d₁ - 1), PowerSeries.X * S * (PowerSeries.C (c₁ r₁) * S ^ r₁) :=
      Finset.mul_sum _ _ _
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
  rw [heq]
  refine inSpan_sum _ d _ fun r₁ hr₁ => ?_
  refine inSpan_sum _ d _ fun r₂ hr₂ => ?_
  have hr₁_1 : 1 ≤ r₁ := (Finset.mem_Icc.1 hr₁).1
  have hr₁_2 : r₁ ≤ 2 * d₁ - 1 := (Finset.mem_Icc.1 hr₁).2
  have hr₂_1 : 1 ≤ r₂ := (Finset.mem_Icc.1 hr₂).1
  have hr₂_2 : r₂ ≤ 2 * d₂ - 1 := (Finset.mem_Icc.1 hr₂).2
  obtain ⟨r₁', rfl⟩ : ∃ r₁', r₁ = r₁' + 1 := ⟨r₁ - 1, by omega⟩
  have hterm :
      PowerSeries.X * S * (PowerSeries.C (c₁ (r₁' + 1)) * S ^ (r₁' + 1)) *
        (PowerSeries.C (c₂ r₂) * S ^ r₂) =
      PowerSeries.C (c₁ (r₁' + 1) * c₂ r₂ / 4) *
        (S ^ (r₁' + r₂ + 2) + PowerSeries.C (-1 : ℚ) * S ^ (r₁' + r₂)) := by
    have hdiv : PowerSeries.C (c₁ (r₁' + 1) * c₂ r₂ / 4) =
        PowerSeries.C (c₁ (r₁' + 1)) * PowerSeries.C (c₂ r₂) * PowerSeries.C (1 / 4 : ℚ) := by
      rw [← map_mul, ← map_mul]; ring_nf
    calc
      PowerSeries.X * S * (PowerSeries.C (c₁ (r₁' + 1)) * S ^ (r₁' + 1)) *
          (PowerSeries.C (c₂ r₂) * S ^ r₂)
        = PowerSeries.C (c₁ (r₁' + 1)) * PowerSeries.C (c₂ r₂) *
            (PowerSeries.X * (S * S)) * (S ^ r₁' * S ^ r₂) := by
          rw [pow_succ]; ring
      _ = PowerSeries.C (c₁ (r₁' + 1)) * PowerSeries.C (c₂ r₂) *
            (PowerSeries.C (1 / 4 : ℚ) * (S * S - 1)) * S ^ (r₁' + r₂) := by
          rw [hXSS, ← pow_add]
      _ = (PowerSeries.C (c₁ (r₁' + 1)) * PowerSeries.C (c₂ r₂) * PowerSeries.C (1 / 4 : ℚ)) *
            (S ^ (r₁' + r₂ + 2) + PowerSeries.C (-1 : ℚ) * S ^ (r₁' + r₂)) := by
          simp only [map_neg, map_one, pow_add, pow_two]
          ring
      _ = PowerSeries.C (c₁ (r₁' + 1) * c₂ r₂ / 4) *
            (S ^ (r₁' + r₂ + 2) + PowerSeries.C (-1 : ℚ) * S ^ (r₁' + r₂)) := by
          rw [← hdiv]
  rw [hterm]
  refine inSpan_smul _ ?_
  exact inSpan_add (inSpan_pow (by omega) (by omega))
    (inSpan_smul (-1) (inSpan_pow (by omega) (by omega)))

private lemma F_inSpan (u : ℕ → ℕ) (hu : ∀ h, h ≤ u h) :
    ∀ d : ℕ, 1 ≤ d → ∀ i j : ℕ, j - i = d → i < j → j ≤ u i → InSpan d (F u i j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd i j hdiff hij hju
    rw [F_recurrence u hu i j hij hju]
    refine inSpan_add ?_ ?_
    · simpa [pow_one] using inSpan_pow (d := d) (r := 1) (le_refl 1) (by omega)
    · refine inSpan_sum _ d _ fun h hh => ?_
      have hih : i < h := (Finset.mem_Ioo.1 hh).1
      have hhj : h < j := (Finset.mem_Ioo.1 hh).2
      have hleft : InSpan (h - i) (F u i h) :=
        ih (h - i) (by omega) (by omega) i h rfl hih (by omega)
      set j' := min j (u h)
      by_cases hj' : j' = h
      · rw [hj', F_diag u hu h]
        exact inSpan_XSC_mul (d := d) (d₁ := h - i) (by omega) hleft
      · have hh_lt : h < j' := by
          have h1 : h ≤ j' := le_min (by omega) (hu h)
          omega
        have hright : InSpan (j' - h) (F u h j') :=
          ih (j' - h) (by omega) (by omega) h j' rfl hh_lt (min_le_right j (u h))
        exact inSpan_XS_mul_mul (d := d) (d₁ := h - i) (d₂ := j' - h)
          (by omega) (by omega) (by omega) hleft hright

private lemma cutoff_zero (b : List ℕ) : cutoff b 0 = b.length := by
  unfold cutoff
  simp

private lemma le_cutoff (b : List ℕ) (h : ℕ) : h ≤ cutoff b h := by
  unfold cutoff
  omega

end Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a398542.main := by
  intro b hb_len _hb_perm _hb_avoids
  have hspan : InSpan b.length (F (cutoff b) 0 b.length) :=
    F_inSpan (cutoff b) (le_cutoff b) b.length hb_len 0 b.length
      (by omega) (by omega) (by rw [cutoff_zero])
  rcases hspan with ⟨c, hc⟩
  have hodd : ∀ t : ℕ, ∃ p : Polynomial ℚ, (∀ e, t < e → p.coeff e = 0) ∧
      ∀ k : ℕ, PowerSeries.coeff k (S ^ (2 * t + 1)) =
        p.eval (k : ℚ) * (Nat.choose (2 * k) k : ℚ) := coeff_S_odd
  have heven : ∀ t : ℕ, ∃ q : Polynomial ℚ, (∀ e, t < e → q.coeff e = 0) ∧
      ∀ k : ℕ, PowerSeries.coeff k (S ^ (2 * t + 2)) = q.eval (k : ℚ) * 4 ^ k := coeff_S_even
  choose P hP_deg hP_eval using hodd
  choose Q hQ_deg hQ_eval using heven
  let p : Polynomial ℚ :=
    ∑ t ∈ Finset.range b.length, Polynomial.C (c (2 * t + 1)) * P t
  let q : Polynomial ℚ :=
    ∑ t ∈ Finset.range (b.length - 1), Polynomial.C (c (2 * t + 2)) * Q t
  refine ⟨p, q, ?_, ?_, ?_⟩
  · intro e he
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_lt : t < b.length := Finset.mem_range.1 ht
    rw [hP_deg t e (by omega), mul_zero]
  · intro e he
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_lt : t < b.length - 1 := Finset.mem_range.1 ht
    rw [hQ_deg t e (by omega), mul_zero]
  · intro k
    have hfk : (d b k : ℚ) = PowerSeries.coeff k (F (cutoff b) 0 b.length) := by
      simp [d, F]
    rw [hfk, hc, map_sum]
    have hsplit :
        ∑ r ∈ Finset.Icc 1 (2 * b.length - 1), PowerSeries.coeff k (PowerSeries.C (c r) * S ^ r) =
        (∑ t ∈ Finset.range b.length, PowerSeries.coeff k (PowerSeries.C (c (2 * t + 1)) * S ^ (2 * t + 1))) +
        (∑ t ∈ Finset.range (b.length - 1), PowerSeries.coeff k (PowerSeries.C (c (2 * t + 2)) * S ^ (2 * t + 2))) := by
      have hunion :
          Finset.Icc 1 (2 * b.length - 1) =
          (Finset.range b.length).image (fun t => 2 * t + 1) ∪
          (Finset.range (b.length - 1)).image (fun t => 2 * t + 2) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hr1, hr2⟩
          by_cases hodd_r : r % 2 = 1
          · exact Or.inl ⟨(r - 1) / 2, by omega, by omega⟩
          · exact Or.inr ⟨(r - 2) / 2, by omega, by omega⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> omega
      have hdisj : Disjoint
          ((Finset.range b.length).image (fun t => 2 * t + 1))
          ((Finset.range (b.length - 1)).image (fun t => 2 * t + 2)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rcases Finset.mem_image.1 hr1 with ⟨t₁, _, rfl⟩
        rcases Finset.mem_image.1 hr2 with ⟨t₂, _, h⟩
        omega
      rw [hunion, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by omega),
          Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hsplit]
    congr 1
    · rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [PowerSeries.coeff_C_mul, hP_eval t k, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
    · rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [PowerSeries.coeff_C_mul, hQ_eval t k, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
