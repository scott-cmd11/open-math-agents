import OMAStatements.S_mo_401230
import Mathlib

open OMA.S_mo_401230

private lemma cube_inj_rat {x y : ℚ} (h : x ^ 3 = y ^ 3) : x = y := by
  have h1 : (x - y) * ((2 * x + y) ^ 2 + 3 * y ^ 2) = 0 := by
    have : 4 * (x ^ 3 - y ^ 3) = (x - y) * ((2 * x + y) ^ 2 + 3 * y ^ 2) := by ring
    linarith
  rcases mul_eq_zero.mp h1 with hxy | hpos
  · linarith
  · have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    have hx : 2 * x + y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    linarith

private lemma int_sq_emod_three_of_not_dvd {x : ℤ} (h3 : ¬ (3 : ℤ) ∣ x) : x ^ 2 % 3 = 1 := by
  have hx : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [sq, Int.mul_emod]
  rcases hx with h | h <;> rw [h] <;> decide

private lemma int_sq_emod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rw [sq, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> rw [h] <;> decide

private lemma int_cube_emod_two (x : ℤ) : x ^ 3 % 2 = x % 2 := by
  rw [show x ^ 3 = x * x ^ 2 by ring, Int.mul_emod, int_sq_emod_two]
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> rw [h] <;> decide

private lemma int_odd_sum_of_cubic_param {a b r s : ℤ}
    (ha : a = r * (r ^ 2 - 9 * s ^ 2)) (hb : b = 3 * s * (r ^ 2 - s ^ 2))
    (hodd : (a + b) % 2 = 1) : Odd (r + s) := by
  have h1 : (a + b) % 2 = (r * (r ^ 2 - 9 * s ^ 2) + 3 * s * (r ^ 2 - s ^ 2)) % 2 := by rw [ha, hb]
  have hr2 := int_sq_emod_two r
  have hs2 := int_sq_emod_two s
  have h2 : (r + s) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one r with hr | hr <;>
    rcases Int.emod_two_eq_zero_or_one s with hs | hs
    · have : (r * (r ^ 2 - 9 * s ^ 2) + 3 * s * (r ^ 2 - s ^ 2)) % 2 = 0 := by
        rw [Int.add_emod, Int.mul_emod, Int.mul_emod (3 * s), Int.mul_emod (3 : ℤ), hr, hs]; norm_num
      omega
    · omega
    · omega
    · have : (r * (r ^ 2 - 9 * s ^ 2) + 3 * s * (r ^ 2 - s ^ 2)) % 2 = 0 := by
        have hsub1 : (r ^ 2 - 9 * s ^ 2) % 2 = 0 := by
          rw [Int.sub_emod, Int.mul_emod (9 : ℤ), hr2, hs2, hr, hs]; norm_num
        have hsub2 : (r ^ 2 - s ^ 2) % 2 = 0 := by
          rw [Int.sub_emod, hr2, hs2, hr, hs]; norm_num
        rw [Int.add_emod, Int.mul_emod, Int.mul_emod (3 * s), hsub1, hsub2]; norm_num
      omega
  exact ⟨(r + s) / 2, by omega⟩

private lemma int_cube_of_coprime_mul {a b c : ℤ} (hcop : IsCoprime a b) (h : a * b = c ^ 3) :
    (∃ u : ℤ, a = u ^ 3) ∧ (∃ v : ℤ, b = v ^ 3) := by
  have h1 : ∀ {x y : ℤ}, IsCoprime x y → x * y = c ^ 3 → ∃ u : ℤ, x = u ^ 3 := by
    intro x y hxy hmul
    obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hxy hmul
    obtain ⟨u, hu⟩ := hd
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨d, by simpa using hu.symm⟩
    · exact ⟨-d, by
        simp only [Units.val_neg, Units.val_one, mul_neg_one] at hu
        linarith [show (-d) ^ 3 = -(d ^ 3) by ring]⟩
  exact ⟨h1 hcop h, h1 hcop.symm (by linarith)⟩

private lemma int_cube_of_coprime_mul3 {a b d c : ℤ}
    (hab : IsCoprime a b) (had : IsCoprime a d) (hbd : IsCoprime b d)
    (h : a * b * d = c ^ 3) :
    (∃ u : ℤ, a = u ^ 3) ∧ (∃ v : ℤ, b = v ^ 3) ∧ (∃ w : ℤ, d = w ^ 3) := by
  have h1 : IsCoprime (a * b) d := had.mul_left hbd
  obtain ⟨⟨ab, hab_eq⟩, hw⟩ := int_cube_of_coprime_mul h1 h
  obtain ⟨hu, hv⟩ := int_cube_of_coprime_mul hab hab_eq
  exact ⟨hu, hv, hw⟩

private abbrev K3 : Type := CyclotomicField 3 ℚ
private abbrev O3 : Type := NumberField.RingOfIntegers K3

private lemma sq_add_three_mul_sq_eq_cube {x y z : ℤ}
    (hcop : IsCoprime x y)
    (hodd : Odd (x ^ 2 + 3 * y ^ 2))
    (h3 : ¬ (3 : ℤ) ∣ x)
    (heq : x ^ 2 + 3 * y ^ 2 = z ^ 3) :
    ∃ r s : ℤ, x = r * (r ^ 2 - 9 * s ^ 2) ∧ y = 3 * s * (r ^ 2 - s ^ 2) := by
  have : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ
  have : IsPrincipalIdealRing O3 := IsCyclotomicExtension.Rat.three_pid K3
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ K3) 3 :=
    IsCyclotomicExtension.zeta_spec 3 ℚ K3
  let η : O3ˣ := (hζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  let ηv : O3 := η
  have hη_sq : ηv ^ 2 = -ηv - 1 := IsCyclotomicExtension.Rat.Three.eta_sq hζ
  have hη_cube : ηv ^ 3 = 1 := hζ.toInteger_cube_eq_one
  let pb := hζ.integralPowerBasis
  have hdim : pb.dim = 2 := by
    dsimp [pb]
    rw [IsPrimitiveRoot.integralPowerBasis_dim]
    decide
  have hgen : pb.gen = ηv := IsPrimitiveRoot.integralPowerBasis_gen hζ
  have hrepr : ∀ γ : O3, ∃ c d : ℤ, γ = (c : O3) + (d : O3) * ηv := by
    intro γ
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    let i1 : Fin pb.dim := ⟨1, by omega⟩
    refine ⟨pb.basis.repr γ i0, pb.basis.repr γ i1, ?_⟩
    have hsum := (pb.basis.sum_repr γ).symm
    have huniv : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff, i0, i1]
      have hj := j.isLt
      omega
    rw [huniv, Finset.sum_pair (by intro h; simp [i0, i1, Fin.ext_iff] at h)] at hsum
    rw [pb.basis_eq_pow, pb.basis_eq_pow, hgen] at hsum
    simpa [i0, i1, zsmul_eq_mul] using hsum
  have huniq : ∀ c₁ d₁ c₂ d₂ : ℤ,
      (c₁ : O3) + (d₁ : O3) * ηv = (c₂ : O3) + (d₂ : O3) * ηv → c₁ = c₂ ∧ d₁ = d₂ := by
    intro c₁ d₁ c₂ d₂ h
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    let i1 : Fin pb.dim := ⟨1, by omega⟩
    have hb0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow]; simp [i0]
    have hb1 : pb.basis i1 = ηv := by rw [pb.basis_eq_pow, hgen]; simp [i1]
    have h1 : (c₁ • pb.basis i0 + d₁ • pb.basis i1) = (c₂ • pb.basis i0 + d₂ • pb.basis i1) := by
      simpa [hb0, hb1, zsmul_eq_mul] using h
    have hr0 := congrArg (fun t => pb.basis.repr t i0) h1
    have hr1 := congrArg (fun t => pb.basis.repr t i1) h1
    have hne : i0 ≠ i1 := by intro he; simp [i0, i1, Fin.ext_iff] at he
    simp only [map_add, map_zsmul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hr0 hr1
    exact ⟨hr0, hr1⟩
  let s3 : O3 := 2 * ηv + 1
  have hs3_sq : s3 ^ 2 = -3 := by
    calc s3 ^ 2 = 4 * ηv ^ 2 + 4 * ηv + 1 := by dsimp [s3]; ring
    _ = 4 * (-ηv - 1) + 4 * ηv + 1 := by rw [hη_sq]
    _ = -3 := by ring
  let α : O3 := (x : O3) + (y : O3) * s3
  let β : O3 := (x : O3) - (y : O3) * s3
  have hαβ_eq : α * β = ((x ^ 2 + 3 * y ^ 2 : ℤ) : O3) := by
    calc α * β = (x : O3) ^ 2 - (y : O3) ^ 2 * s3 ^ 2 := by dsimp [α, β]; ring
    _ = (x : O3) ^ 2 + 3 * (y : O3) ^ 2 := by rw [hs3_sq]; ring
    _ = ((x ^ 2 + 3 * y ^ 2 : ℤ) : O3) := by push_cast; ring
  have hmul : α * β = (z : O3) ^ 3 := by
    rw [hαβ_eq]; exact_mod_cast heq
  have hcop_αβ : IsCoprime α β := by
    obtain ⟨a, b, hab⟩ := hcop
    have h6 : ∃ u v : O3, u * α + v * β = 6 := by
      refine ⟨3 * (a : O3) - (b : O3) * s3, 3 * (a : O3) + (b : O3) * s3, ?_⟩
      have hab' : (a : O3) * x + (b : O3) * y = 1 := by exact_mod_cast hab
      calc (3 * (a : O3) - (b : O3) * s3) * α + (3 * (a : O3) + (b : O3) * s3) * β
          = 6 * ((a : O3) * x) - 2 * (b : O3) * y * s3 ^ 2 := by dsimp [α, β]; ring
      _ = 6 * ((a : O3) * x + (b : O3) * y) := by rw [hs3_sq]; ring
      _ = 6 := by rw [hab', mul_one]
    have hcop2 : IsCoprime (2 : O3) α := by
      obtain ⟨k, hk⟩ := hodd
      refine ⟨-(k : O3), β, ?_⟩
      have hk' : α * β = 2 * (k : O3) + 1 := by
        rw [hαβ_eq]; exact_mod_cast hk
      calc -(k : O3) * 2 + β * α = α * β - 2 * (k : O3) := by ring
      _ = 1 := by rw [hk']; ring
    have hcop3 : IsCoprime (3 : O3) α := by
      have hx2 := int_sq_emod_three_of_not_dvd h3
      have hmod : (x ^ 2 + 3 * y ^ 2) % 3 = 1 := by omega
      let k : ℤ := (x ^ 2 + 3 * y ^ 2) / 3
      have hk : x ^ 2 + 3 * y ^ 2 = 3 * k + 1 := by omega
      refine ⟨-(k : O3), β, ?_⟩
      have hk' : α * β = 3 * (k : O3) + 1 := by
        rw [hαβ_eq]; exact_mod_cast hk
      calc -(k : O3) * 3 + β * α = α * β - 3 * (k : O3) := by ring
      _ = 1 := by rw [hk']; ring
    have hcop6 : IsCoprime (6 : O3) α := by
      convert hcop2.mul_left hcop3 using 1; norm_num
    obtain ⟨u, v, huv⟩ := h6
    obtain ⟨p, q, hpq⟩ := hcop6
    exact ⟨p * u + q, p * v, by linear_combination p * huv + hpq⟩
  obtain ⟨γ₀, u, hu_eq⟩ := exists_associated_pow_of_mul_eq_pow' hcop_αβ hmul
  have hα_eq : α = (u : O3) * γ₀ ^ 3 := by
    rw [mul_comm]; exact hu_eq.symm
  have hu_mem := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  have hα_pos : ∃ (e : Fin 3) (γ : O3), α = ηv ^ (e : ℕ) * γ ^ 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
    rcases hu_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, γ₀, by simpa using hα_eq⟩
    · exact ⟨0, -γ₀, by simpa [show (-γ₀) ^ 3 = -(γ₀ ^ 3) by ring] using hα_eq⟩
    · exact ⟨1, γ₀, by simpa [ηv, η] using hα_eq⟩
    · exact ⟨1, -γ₀, by rw [hα_eq]; simp only [Units.val_neg, Fin.val_one, pow_one, ηv, η]; ring⟩
    · exact ⟨2, γ₀, by simpa [ηv, η] using hα_eq⟩
    · exact ⟨2, -γ₀, by rw [hα_eq]; simp only [Units.val_neg, Units.val_pow_eq_pow_val, Fin.val_two, ηv, η]; ring⟩
  obtain ⟨e, γ, hαγ⟩ := hα_pos
  obtain ⟨c, d, hγ⟩ := hrepr γ
  have hγ3 : γ ^ 3 = ((c ^ 3 - 3 * c * d ^ 2 + d ^ 3 : ℤ) : O3) +
      ((3 * c ^ 2 * d - 3 * c * d ^ 2 : ℤ) : O3) * ηv := by
    rw [hγ]
    push_cast
    linear_combination (3 * (c : O3) * (d : O3) ^ 2) * hη_sq + ((d : O3) ^ 3) * hη_cube
  have hα_coord : α = ((x + y : ℤ) : O3) + ((2 * y : ℤ) : O3) * ηv := by
    dsimp [α, s3]; push_cast; ring
  have hxy_odd : Odd (x + y) := by
    obtain ⟨k, hk⟩ := hodd
    have hx2 := int_sq_emod_two x
    have hy2 := int_sq_emod_two y
    have h1 : (x ^ 2 + 3 * y ^ 2) % 2 = 1 := by omega
    have h2 : (x + y) % 2 = 1 := by omega
    exact ⟨(x + y) / 2, by omega⟩
  set A : ℤ := c ^ 3 - 3 * c * d ^ 2 + d ^ 3
  set B : ℤ := 3 * c ^ 2 * d - 3 * c * d ^ 2
  have hB_even : Even B := by
    have hcd : (c * d * (c - d)) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
      rcases Int.emod_two_eq_zero_or_one d with hd | hd <;>
      simp [Int.mul_emod, Int.sub_emod, hc, hd]
    have hB : B = 3 * (c * d * (c - d)) := by dsimp [B]; ring
    exact ⟨B / 2, by omega⟩
  have he0 : e = 0 := by
    fin_cases e
    · rfl
    · exfalso
      simp only [Fin.val_mk, pow_one] at hαγ
      rw [hγ3, hα_coord] at hαγ
      have hmulη : ηv * ((A : O3) + (B : O3) * ηv) = ((-B : ℤ) : O3) + ((A - B : ℤ) : O3) * ηv := by
        push_cast; linear_combination (B : O3) * hη_sq
      rw [hmulη] at hαγ
      obtain ⟨h1, _⟩ := huniq (x + y) (2 * y) (-B) (A - B) hαγ
      obtain ⟨m, hm⟩ := hB_even
      obtain ⟨n, hn⟩ := hxy_odd
      omega
    · exfalso
      simp only [Fin.val_mk] at hαγ
      rw [hγ3, hα_coord] at hαγ
      have hmulη2 : ηv ^ 2 * ((A : O3) + (B : O3) * ηv) = ((B - A : ℤ) : O3) + ((-A : ℤ) : O3) * ηv := by
        push_cast; linear_combination (A : O3) * hη_sq + (B : O3) * hη_cube
      rw [hmulη2] at hαγ
      obtain ⟨h1, h2⟩ := huniq (x + y) (2 * y) (B - A) (-A) hαγ
      obtain ⟨m, hm⟩ := hB_even
      obtain ⟨n, hn⟩ := hxy_odd
      omega
  rw [he0, Fin.val_zero, pow_zero, one_mul] at hαγ
  have hnot_both_even : ¬ (c % 2 = 0 ∧ d % 2 = 0) := by
    rintro ⟨hc, hd⟩
    rw [hγ3, hα_coord] at hαγ
    obtain ⟨h1, _⟩ := huniq (x + y) (2 * y) A B hαγ
    have hc3 : c ^ 3 % 2 = 0 := by rw [int_cube_emod_two, hc]
    have hd3 : d ^ 3 % 2 = 0 := by rw [int_cube_emod_two, hd]
    have hcd : (3 * c * d ^ 2) % 2 = 0 := by
      rw [Int.mul_emod, Int.mul_emod (3 : ℤ), hc]; norm_num
    have hA_even : A % 2 = 0 := by dsimp [A]; omega
    obtain ⟨n, hn⟩ := hxy_odd
    omega
  have hex_even_d : ∃ c' d' : ℤ, 2 ∣ d' ∧ α = ((c' : O3) + (d' : O3) * ηv) ^ 3 := by
    rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one d with hd | hd
    · exact absurd ⟨hc, hd⟩ hnot_both_even
    · refine ⟨d - c, -c, by omega, ?_⟩
      have hcube : ((d - c : ℤ) : O3) + ((-c : ℤ) : O3) * ηv = ηv ^ 2 * γ := by
        rw [hγ]; push_cast; linear_combination -(c : O3) * hη_sq - (d : O3) * hη_cube
      rw [hcube, mul_pow, show (ηv ^ 2) ^ 3 = (ηv ^ 3) ^ 2 by ring, hη_cube, one_pow, one_mul]
      exact hαγ
    · exact ⟨c, d, by omega, by rwa [← hγ]⟩
    · refine ⟨-d, c - d, by omega, ?_⟩
      have hcube : ((-d : ℤ) : O3) + ((c - d : ℤ) : O3) * ηv = ηv * γ := by
        rw [hγ]; push_cast; linear_combination -(d : O3) * hη_sq
      rw [hcube, mul_pow, hη_cube, one_mul]
      exact hαγ
  obtain ⟨c', d', ⟨s, hs⟩, hα_c'⟩ := hex_even_d
  let r : ℤ := c' - s
  have hform : (c' : O3) + (d' : O3) * ηv = (r : O3) + (s : O3) * s3 := by
    have hc' : c' = r + s := by omega
    rw [hc', hs]; dsimp [s3]; push_cast; ring
  rw [hform] at hα_c'
  have hexpand : ((r : O3) + (s : O3) * s3) ^ 3 =
      ((r * (r ^ 2 - 9 * s ^ 2) + 3 * s * (r ^ 2 - s ^ 2) : ℤ) : O3) +
      ((2 * (3 * s * (r ^ 2 - s ^ 2)) : ℤ) : O3) * ηv := by
    have hs3_cube : s3 ^ 3 = -3 * s3 := by
      calc s3 ^ 3 = s3 ^ 2 * s3 := by ring
      _ = -3 * s3 := by rw [hs3_sq]
    have h1 : ((r : O3) + (s : O3) * s3) ^ 3 =
        ((r * (r ^ 2 - 9 * s ^ 2) : ℤ) : O3) + ((3 * s * (r ^ 2 - s ^ 2) : ℤ) : O3) * s3 := by
      push_cast
      linear_combination (3 * (r : O3) * (s : O3) ^ 2) * hs3_sq + ((s : O3) ^ 3) * hs3_cube
    rw [h1]; dsimp [s3]; push_cast; ring
  rw [hexpand, hα_coord] at hα_c'
  obtain ⟨h1, h2⟩ := huniq (x + y) (2 * y) (r * (r ^ 2 - 9 * s ^ 2) + 3 * s * (r ^ 2 - s ^ 2))
    (2 * (3 * s * (r ^ 2 - s ^ 2))) hα_c'
  exact ⟨r, s, by omega, by omega⟩

private lemma int_cube_add_cube_eq_two_mul_cube :
    ∀ n : ℕ, ∀ X Y Z : ℤ, Z.natAbs = n → Z ≠ 0 → X ^ 3 + Y ^ 3 = 2 * Z ^ 3 → X = Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y Z hZn hZ hEq
    by_contra hXY
    by_cases hcop : IsCoprime X Y
    · have hX_odd : Odd X := by
        by_contra hXe
        rw [Int.not_odd_iff_even] at hXe
        obtain ⟨k, hk⟩ := hXe
        have hX2 : X % 2 = 0 := by omega
        have hY3 : (Y ^ 3) % 2 = 0 := by
          have h1 : X ^ 3 % 2 = 0 := by rw [int_cube_emod_two, hX2]
          omega
        have hY2 : Y % 2 = 0 := by rw [← int_cube_emod_two]; exact hY3
        obtain ⟨a, b, hab⟩ := hcop
        have hX' : X = 2 * (X / 2) := by omega
        have hY' : Y = 2 * (Y / 2) := by omega
        have : (2 : ℤ) ∣ 1 := ⟨a * (X / 2) + b * (Y / 2), by rw [hX', hY'] at hab; linarith⟩
        omega
      have hY_odd : Odd Y := by
        by_contra hYe
        rw [Int.not_odd_iff_even] at hYe
        obtain ⟨k, hk⟩ := hYe
        obtain ⟨l, hl⟩ := hX_odd
        have hX3 : X ^ 3 % 2 = 1 := by rw [int_cube_emod_two]; omega
        have hY3 : Y ^ 3 % 2 = 0 := by rw [int_cube_emod_two]; omega
        have hmod := congrArg (· % 2) hEq
        rw [Int.add_emod, hX3, hY3, Int.mul_emod] at hmod
        omega
      let p : ℤ := (X + Y) / 2
      let q : ℤ := (X - Y) / 2
      have hXp : X = p + q := by obtain ⟨k, hk⟩ := hX_odd; obtain ⟨l, hl⟩ := hY_odd; omega
      have hYp : Y = p - q := by obtain ⟨k, hk⟩ := hX_odd; obtain ⟨l, hl⟩ := hY_odd; omega
      have hq_ne : q ≠ 0 := by omega
      have hpq_eq : p * (p ^ 2 + 3 * q ^ 2) = Z ^ 3 := by
        have : 2 * (p * (p ^ 2 + 3 * q ^ 2)) = X ^ 3 + Y ^ 3 := by rw [hXp, hYp]; ring
        linarith
      have hp_ne : p ≠ 0 := by
        intro hp0; rw [hp0, zero_mul] at hpq_eq
        exact hZ (eq_zero_of_pow_eq_zero hpq_eq.symm)
      have hcop_pq : IsCoprime p q := by
        obtain ⟨a, b, hab⟩ := hcop
        refine ⟨a + b, a - b, ?_⟩
        rw [hXp, hYp] at hab; linarith
      have hpq_odd : Odd (p ^ 2 + 3 * q ^ 2) := by
        obtain ⟨k, hk⟩ := hX_odd
        have hsum : (p + q) % 2 = 1 := by omega
        have hp2 := int_sq_emod_two p
        have hq2 := int_sq_emod_two q
        exact ⟨(p ^ 2 + 3 * q ^ 2) / 2, by omega⟩
      by_cases h3p : (3 : ℤ) ∣ p
      · obtain ⟨p', hp'⟩ := h3p
        have hp'_ne : p' ≠ 0 := by intro h; rw [h, mul_zero] at hp'; exact hp_ne hp'
        have hcop_p'q : IsCoprime p' q := by
          obtain ⟨a, b, hab⟩ := hcop_pq
          exact ⟨3 * a, b, by rw [hp'] at hab; linarith⟩
        have h3q : ¬ (3 : ℤ) ∣ q := by
          rintro ⟨m, hm⟩
          obtain ⟨a, b, hab⟩ := hcop_pq
          have : (3 : ℤ) ∣ 1 := ⟨a * p' + b * m, by rw [hp', hm] at hab; linarith⟩
          omega
        have hqp'_odd : Odd (q ^ 2 + 3 * p' ^ 2) := by
          obtain ⟨k, hk⟩ := hpq_odd
          rw [hp'] at hk
          have hp2 := int_sq_emod_two p'
          have hq2 := int_sq_emod_two q
          have h3p2 : (3 * p') ^ 2 % 2 = p' % 2 := by
            rw [int_sq_emod_two, Int.mul_emod]; omega
          exact ⟨(q ^ 2 + 3 * p' ^ 2) / 2, by omega⟩
        have h9eq : (9 * p') * (q ^ 2 + 3 * p' ^ 2) = Z ^ 3 := by
          rw [hp'] at hpq_eq; linarith
        have hcop_9 : IsCoprime (9 * p') (q ^ 2 + 3 * p' ^ 2) := by
          have hcop3 : IsCoprime (3 : ℤ) (q ^ 2 + 3 * p' ^ 2) := by
            have hq2 := int_sq_emod_three_of_not_dvd h3q
            have hmod : (q ^ 2 + 3 * p' ^ 2) % 3 = 1 := by omega
            exact ⟨-((q ^ 2 + 3 * p' ^ 2) / 3), 1, by omega⟩
          have hcop_p' : IsCoprime p' (q ^ 2 + 3 * p' ^ 2) := by
            have hq2 : IsCoprime p' (q ^ 2) := hcop_p'q.pow_right
            obtain ⟨u, v, huv⟩ := hq2
            exact ⟨u - 3 * v * p', v, by linear_combination huv⟩
          have h9 : IsCoprime (9 : ℤ) (q ^ 2 + 3 * p' ^ 2) := by
            convert hcop3.mul_left hcop3 using 1; norm_num
          exact h9.mul_left hcop_p'
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := int_cube_of_coprime_mul hcop_9 h9eq
        have h3a : (3 : ℤ) ∣ a := by
          have h3a3 : (3 : ℤ) ∣ a ^ 3 := ⟨3 * p', by linarith⟩
          exact Int.prime_three.dvd_of_dvd_pow h3a3
        obtain ⟨a', rfl⟩ := h3a
        have hp'_eq : p' = 3 * a' ^ 3 := by linarith
        obtain ⟨r, s, hr_eq, hp'_rs⟩ := sq_add_three_mul_sq_eq_cube hcop_p'q.symm hqp'_odd h3q hb
        have hs_ne : s ≠ 0 := by intro h; simp [h] at hp'_rs; exact hp'_ne hp'_rs
        have hr_ne : r ≠ 0 := by intro h; simp [h] at hr_eq; exact hq_ne hr_eq
        have hcop_rs : IsCoprime r s := by
          obtain ⟨u, v, huv⟩ := hcop_p'q
          refine ⟨u * (3 * s * r) + v * (r ^ 2 - 9 * s ^ 2), -u * (3 * s ^ 2), ?_⟩
          rw [hr_eq, hp'_rs] at huv; linarith
        have hrs_opp : Odd (r + s) := by
          obtain ⟨k, hk⟩ := hqp'_odd
          have hp2 := int_sq_emod_two p'
          have hq2 := int_sq_emod_two q
          have h1 : (q + p') % 2 = 1 := by omega
          exact int_odd_sum_of_cubic_param hr_eq hp'_rs h1
        have hprod : s * (r - s) * (r + s) = a' ^ 3 := by
          have : 3 * (s * (r - s) * (r + s)) = 3 * a' ^ 3 := by linarith
          linarith
        have hcop_s_sub : IsCoprime s (r - s) := by
          obtain ⟨u, v, huv⟩ := hcop_rs
          exact ⟨v + u, u, by linarith⟩
        have hcop_s_add : IsCoprime s (r + s) := by
          obtain ⟨u, v, huv⟩ := hcop_rs
          exact ⟨v - u, u, by linarith⟩
        have hcop_sub_add : IsCoprime (r - s) (r + s) := by
          obtain ⟨u, v, huv⟩ := hcop_rs
          have h2 : (u - v) * (r - s) + (u + v) * (r + s) = 2 := by linarith
          obtain ⟨k, hk⟩ := hrs_opp
          have hcop2 : IsCoprime (2 : ℤ) (r + s) := ⟨-k, 1, by linarith⟩
          obtain ⟨x0, y0, hxy0⟩ := hcop2
          exact ⟨x0 * (u - v), x0 * (u + v) + y0, by linear_combination x0 * h2 + hxy0⟩
        obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩⟩ := int_cube_of_coprime_mul3 hcop_s_sub hcop_s_add hcop_sub_add hprod
        have hA_ne : A ≠ 0 := by intro h; rw [h] at hA; simp at hA; exact hs_ne hA
        have hNew : C ^ 3 + (-B) ^ 3 = 2 * A ^ 3 := by linarith
        have hCB : C ≠ -B := by
          intro h
          have : C ^ 3 - (-B) ^ 3 = 2 * r := by linarith
          rw [h] at this
          exact hr_ne (by linarith)
        have hAlt : A.natAbs < n := by
          rw [← hZn]
          have ha'_ne : a' ≠ 0 := by intro h; simp [h] at hp'_eq; exact hp'_ne hp'_eq
          have h1 : |A| ^ 3 ≤ |a'| ^ 3 := by
            have hAabs : |A| ^ 3 = |s| := by rw [← abs_pow, ← hA]
            have ha'abs : |a'| ^ 3 = |s| * |(r - s) * (r + s)| := by
              rw [← abs_pow, ← hprod, mul_assoc, abs_mul]
            have hge1 : 1 ≤ |(r - s) * (r + s)| := by
              have hne : (r - s) * (r + s) ≠ 0 := by
                intro h0; rw [mul_assoc, h0, mul_zero] at hprod
                exact ha'_ne (eq_zero_of_pow_eq_zero hprod.symm)
              exact Int.one_le_abs hne
            rw [hAabs, ha'abs]
            exact le_mul_of_one_le_right (abs_nonneg s) hge1
          have h2 : 27 * |a'| ^ 3 ≤ |Z| ^ 3 := by
            have hZabs : |Z| ^ 3 = 27 * |a'| ^ 3 * |q ^ 2 + 3 * p' ^ 2| := by
              rw [← abs_pow, ← h9eq, hp'_eq]
              have : 9 * (3 * a' ^ 3) = 27 * a' ^ 3 := by ring
              rw [this, abs_mul, abs_mul, abs_pow]
              norm_num
            have hge1 : 1 ≤ |q ^ 2 + 3 * p' ^ 2| := by
              have hq1 : 1 ≤ q ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ (Int.one_le_abs hq_ne)
              have hp'0 : 0 ≤ 3 * p' ^ 2 := by positivity
              rw [abs_of_nonneg (by linarith)]; linarith
            rw [hZabs]
            exact le_mul_of_one_le_right (by positivity) hge1
          have hlt : |A| ^ 3 < |Z| ^ 3 := by
            have ha'pos : 0 < |a'| ^ 3 := pow_pos (abs_pos.mpr ha'_ne) 3
            linarith
          have hlt_abs : |A| < |Z| := by
            by_contra hge
            push Not at hge
            have : |Z| ^ 3 ≤ |A| ^ 3 := pow_le_pow_left₀ (abs_nonneg Z) hge 3
            omega
          exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hlt_abs)
        exact hCB (ih A.natAbs hAlt C (-B) A rfl hA_ne hNew)
      · have hcop_p : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
          have hcop3 : IsCoprime p 3 := by
            have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
            rcases hmod with h | h
            · exact ⟨1, -(p / 3), by omega⟩
            · exact ⟨-1, (p / 3) + 1, by omega⟩
          have h3q2 : IsCoprime p (3 * q ^ 2) := hcop3.mul_right hcop_pq.pow_right
          obtain ⟨u, v, huv⟩ := h3q2
          exact ⟨u - v * p, v, by linear_combination huv⟩
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := int_cube_of_coprime_mul hcop_p hpq_eq
        obtain ⟨r, s, hp_rs, hq_rs⟩ := sq_add_three_mul_sq_eq_cube hcop_pq hpq_odd h3p hb
        have hs_ne : s ≠ 0 := by intro h; simp [h] at hq_rs; exact hq_ne hq_rs
        have hr_ne : r ≠ 0 := by intro h; simp [h] at hp_rs; exact hp_ne hp_rs
        have h3r : ¬ (3 : ℤ) ∣ r := by
          intro hr3; apply h3p; rw [hp_rs]; exact dvd_mul_of_dvd_left hr3 _
        have hcop_rs : IsCoprime r s := by
          obtain ⟨u, v, huv⟩ := hcop_pq
          refine ⟨u * (r ^ 2 - 9 * s ^ 2) + v * (3 * s * r), -v * (3 * s ^ 2), ?_⟩
          rw [hp_rs, hq_rs] at huv; linarith
        have hrs_opp : Odd (r + s) := by
          obtain ⟨k, hk⟩ := hX_odd
          have h1 : (p + q) % 2 = 1 := by omega
          exact int_odd_sum_of_cubic_param hp_rs hq_rs h1
        have hprod : r * (r - 3 * s) * (r + 3 * s) = a ^ 3 := by
          rw [← ha, hp_rs]; ring
        have hcop_r_3s : IsCoprime r (3 * s) := by
          have hcop3 : IsCoprime r 3 := by
            have hmod : r % 3 = 1 ∨ r % 3 = 2 := by omega
            rcases hmod with h | h
            · exact ⟨1, -(r / 3), by omega⟩
            · exact ⟨-1, (r / 3) + 1, by omega⟩
          exact hcop3.mul_right hcop_rs
        have hcop_r_sub : IsCoprime r (r - 3 * s) := by
          obtain ⟨u, v, huv⟩ := hcop_r_3s
          exact ⟨u + v, -v, by linarith⟩
        have hcop_r_add : IsCoprime r (r + 3 * s) := by
          obtain ⟨u, v, huv⟩ := hcop_r_3s
          exact ⟨u - v, v, by linarith⟩
        have hcop_sub_add : IsCoprime (r - 3 * s) (r + 3 * s) := by
          obtain ⟨u, v, huv⟩ := hcop_r_3s
          have h2 : (u - v) * (r - 3 * s) + (u + v) * (r + 3 * s) = 2 := by linarith
          obtain ⟨k, hk⟩ := hrs_opp
          have hodd_add : Odd (r + 3 * s) := ⟨k + s, by linarith⟩
          obtain ⟨m, hm⟩ := hodd_add
          have hcop2 : IsCoprime (2 : ℤ) (r + 3 * s) := ⟨-m, 1, by linarith⟩
          obtain ⟨x0, y0, hxy0⟩ := hcop2
          exact ⟨x0 * (u - v), x0 * (u + v) + y0, by linear_combination x0 * h2 + hxy0⟩
        obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩⟩ := int_cube_of_coprime_mul3 hcop_r_sub hcop_r_add hcop_sub_add hprod
        have hA_ne : A ≠ 0 := by intro h; rw [h] at hA; simp at hA; exact hr_ne hA
        have hNew : B ^ 3 + C ^ 3 = 2 * A ^ 3 := by linarith
        have hBC : B ≠ C := by
          intro h
          have : C ^ 3 - B ^ 3 = 6 * s := by linarith
          rw [h] at this
          exact hs_ne (by linarith)
        have hAlt : A.natAbs < n := by
          rw [← hZn]
          have h1 : |A| ^ 3 ≤ |p| := by
            have hAabs : |A| ^ 3 = |r| := by rw [← abs_pow, ← hA]
            have hpabs : |p| = |r| * |r ^ 2 - 9 * s ^ 2| := by rw [hp_rs, abs_mul]
            have hge1 : 1 ≤ |r ^ 2 - 9 * s ^ 2| := by
              have hne : r ^ 2 - 9 * s ^ 2 ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hp_rs; exact hp_ne hp_rs
              exact Int.one_le_abs hne
            rw [hAabs, hpabs]
            exact le_mul_of_one_le_right (abs_nonneg r) hge1
          have h2 : |p| < |Z| ^ 3 := by
            have hZabs : |Z| ^ 3 = |p| * |p ^ 2 + 3 * q ^ 2| := by
              rw [← abs_pow, ← hpq_eq, abs_mul]
            have hge4 : 4 ≤ |p ^ 2 + 3 * q ^ 2| := by
              have hp1 : 1 ≤ p ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ (Int.one_le_abs hp_ne)
              have hq1 : 1 ≤ q ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ (Int.one_le_abs hq_ne)
              rw [abs_of_nonneg (by linarith)]; linarith
            have hppos : 0 < |p| := abs_pos.mpr hp_ne
            rw [hZabs]
            exact lt_mul_of_one_lt_right hppos (by linarith)
          have hlt_abs : |A| < |Z| := by
            by_contra hge
            push Not at hge
            have : |Z| ^ 3 ≤ |A| ^ 3 := pow_le_pow_left₀ (abs_nonneg Z) hge 3
            omega
          exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hlt_abs)
        exact hBC (ih A.natAbs hAlt B C A rfl hA_ne hNew)
    · have hg_ne : Int.gcd X Y ≠ 1 := by
        intro h1; exact hcop (Int.isCoprime_iff_gcd_eq_one.mpr h1)
      obtain ⟨d, hd_prime, hd_dvd⟩ := Nat.exists_prime_and_dvd hg_ne
      have hdX : (d : ℤ) ∣ X := dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd) (Int.gcd_dvd_left X Y)
      have hdY : (d : ℤ) ∣ Y := dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd) (Int.gcd_dvd_right X Y)
      obtain ⟨X', hX'⟩ := hdX
      obtain ⟨Y', hY'⟩ := hdY
      have hdZ : (d : ℤ) ∣ Z := by
        have hd_int_prime : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd_prime
        have h2Z3 : (d : ℤ) ^ 3 ∣ 2 * Z ^ 3 := by
          refine ⟨X' ^ 3 + Y' ^ 3, ?_⟩
          rw [← hEq, hX', hY']; ring
        by_cases hd2 : d = 2
        · subst hd2
          have h4 : (4 : ℤ) ∣ Z ^ 3 := by
            obtain ⟨k, hk⟩ := h2Z3
            norm_num at hk
            exact ⟨k, by linarith⟩
          have h2 : (2 : ℤ) ∣ Z ^ 3 := dvd_trans (show (2 : ℤ) ∣ 4 by decide) h4
          exact hd_int_prime.dvd_of_dvd_pow h2
        · have hcop_d2 : IsCoprime (d : ℤ) 2 := by
            have : Nat.Coprime d 2 := (hd_prime.coprime_iff_not_dvd).mpr (by
              intro h; have := Nat.le_of_dvd (by decide) h; have := hd_prime.two_le; omega)
            exact Nat.isCoprime_iff_coprime.mpr this
          have hdZ3 : (d : ℤ) ∣ Z ^ 3 := hcop_d2.dvd_of_dvd_mul_left (dvd_trans (dvd_pow_self _ (by decide)) h2Z3)
          exact hd_int_prime.dvd_of_dvd_pow hdZ3
      obtain ⟨Z', hZ'⟩ := hdZ
      have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr hd_prime.pos
      have hd_gt1 : 1 < d := hd_prime.one_lt
      have hZ'_ne : Z' ≠ 0 := by intro h; rw [h, mul_zero] at hZ'; exact hZ hZ'
      have hEq' : X' ^ 3 + Y' ^ 3 = 2 * Z' ^ 3 := by
        have h3 : (d : ℤ) ^ 3 * (X' ^ 3 + Y' ^ 3) = (d : ℤ) ^ 3 * (2 * Z' ^ 3) := by
          calc (d : ℤ) ^ 3 * (X' ^ 3 + Y' ^ 3) = ((d : ℤ) * X') ^ 3 + ((d : ℤ) * Y') ^ 3 := by ring
          _ = X ^ 3 + Y ^ 3 := by rw [← hX', ← hY']
          _ = 2 * Z ^ 3 := hEq
          _ = 2 * ((d : ℤ) * Z') ^ 3 := by rw [hZ']
          _ = (d : ℤ) ^ 3 * (2 * Z' ^ 3) := by ring
        exact mul_left_cancel₀ (pow_ne_zero 3 (ne_of_gt hd_pos)) h3
      have hZ'lt : Z'.natAbs < n := by
        rw [← hZn, hZ', Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hZ'_ne) hd_gt1
      have hX'Y' : X' = Y' := ih Z'.natAbs hZ'lt X' Y' Z' rfl hZ'_ne hEq'
      exact hXY (by rw [hX', hY', hX'Y'])

private lemma exists_cube_free_decomp :
    ∀ k : ℕ, ∀ m : ℤ, m.natAbs = k → m ≠ 0 →
      ∃ m₀ c : ℤ, c ≠ 0 ∧ m = m₀ * c ^ 3 ∧ ∀ p : ℤ, Prime p → ¬ p ^ 3 ∣ m₀ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hmk hm
    by_cases hcf : ∀ p : ℤ, Prime p → ¬ p ^ 3 ∣ m
    · exact ⟨m, 1, one_ne_zero, by ring, hcf⟩
    · push Not at hcf
      obtain ⟨p, hp, m', hm'⟩ := hcf
      have hp_abs : 1 < p.natAbs := by
        by_contra hle
        have h0 : p.natAbs = 0 ∨ p.natAbs = 1 := by omega
        rcases h0 with h | h
        · exact hp.ne_zero (Int.natAbs_eq_zero.mp h)
        · exact hp.not_unit (Int.isUnit_iff_natAbs_eq.mpr h)
      have hm'_ne : m' ≠ 0 := by intro h; rw [h, mul_zero] at hm'; exact hm hm'
      have hm'_lt : m'.natAbs < k := by
        rw [← hmk, hm', Int.natAbs_mul, Int.natAbs_pow]
        have hp3 : 1 < p.natAbs ^ 3 := one_lt_pow₀ hp_abs (by decide)
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hm'_ne) hp3
      obtain ⟨m₀, c, hc, hm'eq, hcf0⟩ := ih m'.natAbs hm'_lt m' rfl hm'_ne
      refine ⟨m₀, p * c, mul_ne_zero hp.ne_zero hc, ?_, hcf0⟩
      rw [hm', hm'eq]; ring

private def dup (p : ℚ × ℚ) : ℚ × ℚ :=
  let x := p.1
  let y := p.2
  (x * (x ^ 3 + 2 * y ^ 3) / (x ^ 3 - y ^ 3), -y * (2 * x ^ 3 + y ^ 3) / (x ^ 3 - y ^ 3))

private def pairDen (p : ℚ × ℚ) : ℕ := Nat.lcm p.1.den p.2.den

private lemma pairDen_pos (p : ℚ × ℚ) : 0 < pairDen p :=
  Nat.lcm_pos p.1.pos p.2.pos

private lemma rat_num_mul_eq {x : ℚ} {a b : ℤ} (hb : b ≠ 0) (h : x = (a : ℚ) / (b : ℚ)) :
    x.num * b = a * (x.den : ℤ) := by
  have h1 : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den x, h]
  have hd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have h2 : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    field_simp [hd0, hb0] at h1; linarith
  exact_mod_cast h2

private lemma rat_den_dvd_of_eq_div {x : ℚ} {a b : ℤ} (hb : b ≠ 0) (h : x = (a : ℚ) / (b : ℚ)) :
    x.den ∣ b.natAbs := by
  have h1 : (x.num : ℤ) * b = a * (x.den : ℤ) := rat_num_mul_eq hb h
  have h2 : x.den ∣ x.num.natAbs * b.natAbs := by
    have := congrArg Int.natAbs h1
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact ⟨a.natAbs, by linarith⟩
  exact x.reduced.symm.dvd_of_dvd_mul_left h2

private lemma int_abs_cube_sub_cube_ge_seven {p q : ℤ}
    (hp_ne : p ≠ 0) (hq_ne : q ≠ 0) (hpq_ne : p ≠ q) (hpqn_ne : p ≠ -q) :
    7 ≤ (p ^ 3 - q ^ 3).natAbs := by
  have h1 : 1 ≤ |p| := Int.one_le_abs hp_ne
  have h2 : 1 ≤ |q| := Int.one_le_abs hq_ne
  have hne_abs : |p| ≠ |q| := by
    intro h
    rcases abs_eq_abs.mp h with h1 | h1
    · exact hpq_ne h1
    · exact hpqn_ne h1
  have h7 : 7 ≤ |p ^ 3 - q ^ 3| := by
    by_cases hsign : p * q < 0
    · have habs_add : |p ^ 3 - q ^ 3| = |p| ^ 3 + |q| ^ 3 := by
        rcases lt_or_gt_of_ne hp_ne with hp0 | hp0 <;> rcases lt_or_gt_of_ne hq_ne with hq0 | hq0
        · nlinarith
        · rw [abs_of_neg hp0, abs_of_pos hq0, abs_of_neg (by nlinarith [sq_nonneg p, sq_nonneg q])]; ring
        · rw [abs_of_pos hp0, abs_of_neg hq0, abs_of_pos (by nlinarith [sq_nonneg p, sq_nonneg q])]; ring
        · nlinarith
      rw [habs_add]
      rcases lt_or_gt_of_ne hne_abs with hlt | hgt
      · have hq2 : (2 : ℤ) ≤ |q| := by omega
        have hq8 : (8 : ℤ) ≤ |q| ^ 3 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hq2 3
        have hp1 : (1 : ℤ) ≤ |p| ^ 3 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) h1 3
        linarith
      · have hp2 : (2 : ℤ) ≤ |p| := by omega
        have hp8 : (8 : ℤ) ≤ |p| ^ 3 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hp2 3
        have hq1 : (1 : ℤ) ≤ |q| ^ 3 := by simpa using pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 1) h2 3
        linarith
    · have hsame : |p ^ 3 - q ^ 3| = |(|p| ^ 3 - |q| ^ 3)| := by
        rcases lt_or_gt_of_ne hp_ne with hp0 | hp0 <;> rcases lt_or_gt_of_ne hq_ne with hq0 | hq0
        · rw [abs_of_neg hp0, abs_of_neg hq0, show (-p) ^ 3 - (-q) ^ 3 = -(p ^ 3 - q ^ 3) by ring, abs_neg]
        · nlinarith
        · nlinarith
        · rw [abs_of_pos hp0, abs_of_pos hq0]
      rw [hsame]
      rcases lt_or_gt_of_ne hne_abs with hlt | hgt
      · have hle : |p| + 1 ≤ |q| := by omega
        have hdiff : 7 ≤ |q| ^ 3 - |p| ^ 3 := by
          have : (|p| + 1) ^ 3 ≤ |q| ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
          nlinarith
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : |q| + 1 ≤ |p| := by omega
        have hdiff : 7 ≤ |p| ^ 3 - |q| ^ 3 := by
          have : (|q| + 1) ^ 3 ≤ |p| ^ 3 := pow_le_pow_left₀ (by linarith) hle 3
          nlinarith
        rw [abs_of_pos (by linarith)]; linarith
  exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using h7)

private lemma dup_mem_solutions {m₀ : ℤ} {p : ℚ × ℚ} (hp : p ∈ solutions m₀)
    (hxy : p.1 ^ 3 - p.2 ^ 3 ≠ 0) : dup p ∈ solutions m₀ := by
  change (dup p).1 ^ 3 + (dup p).2 ^ 3 = (m₀ : ℚ)
  have hsol : p.1 ^ 3 + p.2 ^ 3 = (m₀ : ℚ) := hp
  dsimp [dup]
  field_simp [hxy]
  linear_combination (p.1 ^ 3 - p.2 ^ 3) ^ 3 * hsol

private lemma pairDen_dup_gt {m₀ : ℤ} (hm₀_ne : m₀ ≠ 0)
    (hm₀_cf : ∀ l : ℤ, Prime l → ¬ l ^ 3 ∣ m₀)
    (hm₀_not : ∀ a : ℚ, a ≠ 0 → (m₀ : ℚ) ≠ a ^ 3 ∧ (m₀ : ℚ) ≠ 2 * a ^ 3)
    {pt : ℚ × ℚ} (hpt : pt ∈ solutions m₀) :
    pairDen pt < pairDen (dup pt) := by
  set x := pt.1
  set y := pt.2
  have hsol : x ^ 3 + y ^ 3 = (m₀ : ℚ) := hpt
  have hx_ne : x ≠ 0 := by
    intro hx0; rw [hx0] at hsol; simp at hsol
    have hy0 : y ≠ 0 := by intro hy; rw [hy] at hsol; simp at hsol; exact hm₀_ne (by exact_mod_cast hsol.symm)
    exact (hm₀_not y hy0).1 hsol.symm
  have hy_ne : y ≠ 0 := by
    intro hy0; rw [hy0] at hsol; simp at hsol
    exact (hm₀_not x hx_ne).1 hsol.symm
  have hxy_ne : x ≠ y := by
    intro hxy; rw [hxy] at hsol
    exact (hm₀_not y hy_ne).2 (by linarith)
  have hxny_ne : x ≠ -y := by
    intro hxy; rw [hxy] at hsol
    have : (m₀ : ℚ) = 0 := by linarith
    exact hm₀_ne (by exact_mod_cast this)
  let rNat : ℕ := pairDen pt
  have hr_pos : 0 < rNat := pairDen_pos pt
  let r : ℤ := rNat
  have hr_zpos : (0 : ℤ) < r := Int.natCast_pos.mpr hr_pos
  have hr0 : (r : ℚ) ≠ 0 := by dsimp [r]; exact_mod_cast ne_of_gt hr_pos
  obtain ⟨kx, hkx⟩ := Nat.dvd_lcm_left x.den y.den
  obtain ⟨ky, hky⟩ := Nat.dvd_lcm_right x.den y.den
  let p : ℤ := x.num * kx
  let q : ℤ := y.num * ky
  have hx_eq : x = (p : ℚ) / (r : ℚ) := by
    have hkx' : (r : ℚ) = (x.den : ℚ) * (kx : ℚ) := by dsimp [r, rNat, pairDen]; exact_mod_cast hkx
    rw [eq_div_iff hr0, hkx', ← mul_assoc, Rat.mul_den_eq_num]
    dsimp [p]; push_cast; ring
  have hy_eq : y = (q : ℚ) / (r : ℚ) := by
    have hky' : (r : ℚ) = (y.den : ℚ) * (ky : ℚ) := by dsimp [r, rNat, pairDen]; exact_mod_cast hky
    rw [eq_div_iff hr0, hky', ← mul_assoc, Rat.mul_den_eq_num]
    dsimp [q]; push_cast; ring
  have hp_ne : p ≠ 0 := by intro h; rw [h] at hx_eq; simp at hx_eq; exact hx_ne hx_eq
  have hq_ne : q ≠ 0 := by intro h; rw [h] at hy_eq; simp at hy_eq; exact hy_ne hy_eq
  have hpq_ne : p ≠ q := by intro h; apply hxy_ne; rw [hx_eq, hy_eq, h]
  have hpqn_ne : p ≠ -q := by intro h; apply hxny_ne; rw [hx_eq, hy_eq, h]; push_cast; ring
  have hint_sol : p ^ 3 + q ^ 3 = m₀ * r ^ 3 := by
    have h1 : ((p ^ 3 + q ^ 3 : ℤ) : ℚ) = ((m₀ * r ^ 3 : ℤ) : ℚ) := by
      rw [hx_eq, hy_eq] at hsol
      have h2 := congrArg (· * (r : ℚ) ^ 3) hsol
      field_simp [hr0] at h2
      push_cast; linarith
    exact_mod_cast h1
  have hgcd_pqr : ∀ l : ℤ, Prime l → ¬ (l ∣ p ∧ l ∣ q ∧ l ∣ r) := by
    intro l hl ⟨hlp, hlq, hlr⟩
    have hl_nat : l.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hl
    obtain ⟨p', hp'⟩ := hlp
    obtain ⟨q', hq'⟩ := hlq
    obtain ⟨r', hr'⟩ := hlr
    have hr'_ne : r' ≠ 0 := by intro h; rw [h, mul_zero] at hr'; exact ne_of_gt hr_zpos hr'
    have hr'_abs_pos : 0 < r'.natAbs := Int.natAbs_pos.mpr hr'_ne
    have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hx' : x = (p' : ℚ) / (r' : ℚ) := by rw [hx_eq, hp', hr']; push_cast; field_simp [hl0]
    have hy' : y = (q' : ℚ) / (r' : ℚ) := by rw [hy_eq, hq', hr']; push_cast; field_simp [hl0]
    have hxd : x.den ∣ r'.natAbs := rat_den_dvd_of_eq_div hr'_ne hx'
    have hyd : y.den ∣ r'.natAbs := rat_den_dvd_of_eq_div hr'_ne hy'
    have hlcm : rNat ∣ r'.natAbs := Nat.lcm_dvd hxd hyd
    have hr_le : rNat ≤ r'.natAbs := Nat.le_of_dvd hr'_abs_pos hlcm
    have hr_eq_mul : rNat = l.natAbs * r'.natAbs := by
      have := congrArg Int.natAbs hr'
      simpa [r, Int.natAbs_mul, Int.natAbs_natCast] using this
    have : r'.natAbs < l.natAbs * r'.natAbs := lt_mul_of_one_lt_left hr'_abs_pos hl_nat.one_lt
    omega
  have hcop_pq : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨d, hd_prime, hd_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hlp : (d : ℤ) ∣ p := dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd) (Int.gcd_dvd_left p q)
    have hlq : (d : ℤ) ∣ q := dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd) (Int.gcd_dvd_right p q)
    have hd_int : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd_prime
    have hd3 : (d : ℤ) ^ 3 ∣ m₀ * r ^ 3 := by
      obtain ⟨p', hp'⟩ := hlp; obtain ⟨q', hq'⟩ := hlq
      refine ⟨p' ^ 3 + q' ^ 3, ?_⟩; rw [← hint_sol, hp', hq']; ring
    have hlr : (d : ℤ) ∣ r := by
      by_contra hnr
      have hcop_dr : IsCoprime (d : ℤ) r := by
        have hnd : ¬ d ∣ r.natAbs := fun h => hnr (Int.natCast_dvd.mpr h)
        have hc : Nat.Coprime d r.natAbs := hd_prime.coprime_iff_not_dvd.mpr hnd
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
        exact hc
      have hcop_d3r3 : IsCoprime ((d : ℤ) ^ 3) (r ^ 3) := (hcop_dr.pow_left).pow_right
      exact hm₀_cf (d : ℤ) hd_int (hcop_d3r3.dvd_of_dvd_mul_right hd3)
    exact hgcd_pqr (d : ℤ) hd_int ⟨hlp, hlq, hlr⟩
  let P : ℤ := p * (p ^ 3 + 2 * q ^ 3)
  let Q : ℤ := -q * (2 * p ^ 3 + q ^ 3)
  let R : ℤ := r * (p ^ 3 - q ^ 3)
  have hpq3_ne : (p : ℚ) ^ 3 - (q : ℚ) ^ 3 ≠ 0 := by
    intro h0
    have h1 : (p : ℚ) ^ 3 = (q : ℚ) ^ 3 := by linarith
    exact hpq_ne (by exact_mod_cast cube_inj_rat h1)
  have hR_ne : R ≠ 0 := by
    have h1 : p ^ 3 - q ^ 3 ≠ 0 := by
      intro h0; apply hpq3_ne; exact_mod_cast h0
    exact mul_ne_zero (ne_of_gt hr_zpos) h1
  have hdup1 : (dup pt).1 = (P : ℚ) / (R : ℚ) := by
    dsimp [dup, P, R]
    rw [show pt.1 = (p : ℚ) / (r : ℚ) from hx_eq, show pt.2 = (q : ℚ) / (r : ℚ) from hy_eq]
    push_cast
    field_simp [hr0, hpq3_ne]
  have hdup2 : (dup pt).2 = (Q : ℚ) / (R : ℚ) := by
    dsimp [dup, Q, R]
    rw [show pt.1 = (p : ℚ) / (r : ℚ) from hx_eq, show pt.2 = (q : ℚ) / (r : ℚ) from hy_eq]
    push_cast
    field_simp [hr0, hpq3_ne]
  let r'Nat : ℕ := pairDen (dup pt)
  have hxd' : (dup pt).1.den ∣ R.natAbs := rat_den_dvd_of_eq_div hR_ne hdup1
  have hyd' : (dup pt).2.den ∣ R.natAbs := rat_den_dvd_of_eq_div hR_ne hdup2
  have hr'_dvd : r'Nat ∣ R.natAbs := Nat.lcm_dvd hxd' hyd'
  obtain ⟨g, hg⟩ := hr'_dvd
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    rw [hg0, mul_zero] at hg
    exact hR_ne (Int.natAbs_eq_zero.mp hg)
  have hgR : (g : ℤ) ∣ R := Int.natCast_dvd.mpr ⟨r'Nat, by linarith⟩
  have hgP : (g : ℤ) ∣ P := by
    obtain ⟨k1, hk1⟩ := Nat.dvd_lcm_left (dup pt).1.den (dup pt).2.den
    have h1 : ((dup pt).1.num : ℤ) * R = P * ((dup pt).1.den : ℤ) := rat_num_mul_eq hR_ne hdup1
    have h2 : (dup pt).1.num.natAbs * R.natAbs = P.natAbs * (dup pt).1.den := by
      have := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    have hr'eq : r'Nat = (dup pt).1.den * k1 := hk1
    rw [hg, hr'eq] at h2
    have h3 : (dup pt).1.den * ((dup pt).1.num.natAbs * k1 * g) = (dup pt).1.den * P.natAbs := by linarith
    have h4 : P.natAbs = (dup pt).1.num.natAbs * k1 * g := (mul_left_cancel₀ (dup pt).1.den_nz h3).symm
    exact Int.natCast_dvd.mpr ⟨(dup pt).1.num.natAbs * k1, by linarith⟩
  have hgQ : (g : ℤ) ∣ Q := by
    obtain ⟨k2, hk2⟩ := Nat.dvd_lcm_right (dup pt).1.den (dup pt).2.den
    have h1 : ((dup pt).2.num : ℤ) * R = Q * ((dup pt).2.den : ℤ) := rat_num_mul_eq hR_ne hdup2
    have h2 : (dup pt).2.num.natAbs * R.natAbs = Q.natAbs * (dup pt).2.den := by
      have := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    have hr'eq : r'Nat = (dup pt).2.den * k2 := hk2
    rw [hg, hr'eq] at h2
    have h3 : (dup pt).2.den * ((dup pt).2.num.natAbs * k2 * g) = (dup pt).2.den * Q.natAbs := by linarith
    have h4 : Q.natAbs = (dup pt).2.num.natAbs * k2 * g := (mul_left_cancel₀ (dup pt).2.den_nz h3).symm
    exact Int.natCast_dvd.mpr ⟨(dup pt).2.num.natAbs * k2, by linarith⟩
  have hg_dvd_3 : g ∣ 3 := by
    have h3ne0 : (3 : ℕ) ≠ 0 := by decide
    have hprime_eq3 : ∀ l : ℕ, l.Prime → l ∣ g → l = 3 := by
      intro l hl hlg
      have hl_int : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
      have hlP : (l : ℤ) ∣ P := dvd_trans (Int.natCast_dvd_natCast.mpr hlg) hgP
      have hlR : (l : ℤ) ∣ R := dvd_trans (Int.natCast_dvd_natCast.mpr hlg) hgR
      have hnr : ¬ (l : ℤ) ∣ r := by
        intro hlr
        have hl_sum : (l : ℤ) ∣ p ^ 3 + q ^ 3 := by
          rw [hint_sol]; exact dvd_mul_of_dvd_right (dvd_pow hlr h3ne0) _
        have hnp : ¬ (l : ℤ) ∣ p := by
          intro hlp
          have hlq3 : (l : ℤ) ∣ q ^ 3 := by
            have h1 := dvd_sub hl_sum (dvd_pow hlp h3ne0)
            rwa [add_sub_cancel_left] at h1
          have hlq : (l : ℤ) ∣ q := hl_int.dvd_of_dvd_pow hlq3
          obtain ⟨u, v, huv⟩ := hcop_pq
          exact hl_int.not_isUnit (isUnit_of_dvd_one (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hlp _) (dvd_mul_of_dvd_right hlq _)))
        have hlp_sum : (l : ℤ) ∣ p ^ 3 + 2 * q ^ 3 := (hl_int.dvd_mul.mp hlP).resolve_left hnp
        have hlq3 : (l : ℤ) ∣ q ^ 3 := by
          have h1 := dvd_sub hlp_sum hl_sum
          have h2 : (p ^ 3 + 2 * q ^ 3) - (p ^ 3 + q ^ 3) = q ^ 3 := by ring
          rwa [h2] at h1
        have hlq : (l : ℤ) ∣ q := hl_int.dvd_of_dvd_pow hlq3
        have hlp3 : (l : ℤ) ∣ p ^ 3 := by
          have h1 := dvd_sub hl_sum (dvd_pow hlq h3ne0)
          rwa [add_sub_cancel_right] at h1
        exact hnp (hl_int.dvd_of_dvd_pow hlp3)
      have hl_diff : (l : ℤ) ∣ p ^ 3 - q ^ 3 := (hl_int.dvd_mul.mp hlR).resolve_left hnr
      have hnp : ¬ (l : ℤ) ∣ p := by
        intro hlp
        have hlq3 : (l : ℤ) ∣ q ^ 3 := by
          have h1 := dvd_sub (dvd_pow hlp h3ne0) hl_diff
          have h2 : p ^ 3 - (p ^ 3 - q ^ 3) = q ^ 3 := by ring
          rwa [h2] at h1
        have hlq : (l : ℤ) ∣ q := hl_int.dvd_of_dvd_pow hlq3
        obtain ⟨u, v, huv⟩ := hcop_pq
        exact hl_int.not_isUnit (isUnit_of_dvd_one (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right hlp _) (dvd_mul_of_dvd_right hlq _)))
      have hnq : ¬ (l : ℤ) ∣ q := by
        intro hlq
        have hlp3 : (l : ℤ) ∣ p ^ 3 := by
          have h1 := dvd_add hl_diff (dvd_pow hlq h3ne0)
          have h2 : (p ^ 3 - q ^ 3) + q ^ 3 = p ^ 3 := by ring
          rwa [h2] at h1
        exact hnp (hl_int.dvd_of_dvd_pow hlp3)
      have hlp_sum : (l : ℤ) ∣ p ^ 3 + 2 * q ^ 3 := (hl_int.dvd_mul.mp hlP).resolve_left hnp
      have hl3q3 : (l : ℤ) ∣ 3 * q ^ 3 := by
        have h1 := dvd_sub hlp_sum hl_diff
        have h2 : (p ^ 3 + 2 * q ^ 3) - (p ^ 3 - q ^ 3) = 3 * q ^ 3 := by ring
        rwa [h2] at h1
      have hl3 : (l : ℤ) ∣ 3 := (hl_int.dvd_mul.mp hl3q3).resolve_right (fun h => hnq (hl_int.dvd_of_dvd_pow h))
      have hl3n : l ∣ 3 := Int.natCast_dvd_natCast.mp hl3
      have := Nat.le_of_dvd (by decide) hl3n
      have := hl.two_le
      interval_cases l <;> simp_all
    have hnot9 : ¬ 9 ∣ g := by
      intro h9g
      have h9P : (9 : ℤ) ∣ P := dvd_trans (Int.natCast_dvd_natCast.mpr h9g) hgP
      have h9R : (9 : ℤ) ∣ R := dvd_trans (Int.natCast_dvd_natCast.mpr h9g) hgR
      have h3P : (3 : ℤ) ∣ P := dvd_trans (show (3 : ℤ) ∣ 9 by decide) h9P
      have h3_nr : ¬ (3 : ℤ) ∣ r := by
        intro h3r
        have h3_sum : (3 : ℤ) ∣ p ^ 3 + q ^ 3 := by
          rw [hint_sol]; exact dvd_mul_of_dvd_right (dvd_pow h3r h3ne0) _
        have h3np : ¬ (3 : ℤ) ∣ p := by
          intro h3p
          have h3q3 : (3 : ℤ) ∣ q ^ 3 := by
            have h1 := dvd_sub h3_sum (dvd_pow h3p h3ne0)
            rwa [add_sub_cancel_left] at h1
          have h3q : (3 : ℤ) ∣ q := Int.prime_three.dvd_of_dvd_pow h3q3
          obtain ⟨u, v, huv⟩ := hcop_pq
          obtain ⟨p1, hp1⟩ := h3p; obtain ⟨q1, hq1⟩ := h3q
          have : (3 : ℤ) ∣ 1 := ⟨u * p1 + v * q1, by rw [hp1, hq1] at huv; linarith⟩
          omega
        have h3ps : (3 : ℤ) ∣ p ^ 3 + 2 * q ^ 3 := (Int.prime_three.dvd_mul.mp h3P).resolve_left h3np
        have h3q3 : (3 : ℤ) ∣ q ^ 3 := by
          have h1 := dvd_sub h3ps h3_sum
          have h2 : (p ^ 3 + 2 * q ^ 3) - (p ^ 3 + q ^ 3) = q ^ 3 := by ring
          rwa [h2] at h1
        have h3q : (3 : ℤ) ∣ q := Int.prime_three.dvd_of_dvd_pow h3q3
        have h3p3 : (3 : ℤ) ∣ p ^ 3 := by
          have h1 := dvd_sub h3_sum (dvd_pow h3q h3ne0)
          rwa [add_sub_cancel_right] at h1
        exact h3np (Int.prime_three.dvd_of_dvd_pow h3p3)
      have hcop9r : IsCoprime (9 : ℤ) r := by
        have hcop3r : IsCoprime (3 : ℤ) r := by
          have : r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases this with h | h
          · exact ⟨-(r / 3), 1, by omega⟩
          · exact ⟨(r / 3) + 1, -1, by omega⟩
        convert hcop3r.mul_left hcop3r using 1; norm_num
      have h9_diff : (9 : ℤ) ∣ p ^ 3 - q ^ 3 := hcop9r.dvd_of_dvd_mul_left h9R
      have h3_diff : (3 : ℤ) ∣ p ^ 3 - q ^ 3 := dvd_trans (show (3 : ℤ) ∣ 9 by decide) h9_diff
      have h3np : ¬ (3 : ℤ) ∣ p := by
        intro h3p
        have h3q3 : (3 : ℤ) ∣ q ^ 3 := by
          have h1 := dvd_sub (dvd_pow h3p h3ne0) h3_diff
          have h2 : p ^ 3 - (p ^ 3 - q ^ 3) = q ^ 3 := by ring
          rwa [h2] at h1
        have h3q : (3 : ℤ) ∣ q := Int.prime_three.dvd_of_dvd_pow h3q3
        obtain ⟨u, v, huv⟩ := hcop_pq
        obtain ⟨p1, hp1⟩ := h3p; obtain ⟨q1, hq1⟩ := h3q
        have : (3 : ℤ) ∣ 1 := ⟨u * p1 + v * q1, by rw [hp1, hq1] at huv; linarith⟩
        omega
      have hcop9p : IsCoprime (9 : ℤ) p := by
        have hcop3p : IsCoprime (3 : ℤ) p := by
          have : p % 3 = 1 ∨ p % 3 = 2 := by omega
          rcases this with h | h
          · exact ⟨-(p / 3), 1, by omega⟩
          · exact ⟨(p / 3) + 1, -1, by omega⟩
        convert hcop3p.mul_left hcop3p using 1; norm_num
      have h9_sum : (9 : ℤ) ∣ p ^ 3 + 2 * q ^ 3 := hcop9p.dvd_of_dvd_mul_left h9P
      have h9_3q3 : (9 : ℤ) ∣ 3 * q ^ 3 := by
        have h1 := dvd_sub h9_sum h9_diff
        have h2 : (p ^ 3 + 2 * q ^ 3) - (p ^ 3 - q ^ 3) = 3 * q ^ 3 := by ring
        rwa [h2] at h1
      have h3q3 : (3 : ℤ) ∣ q ^ 3 := by obtain ⟨k, hk⟩ := h9_3q3; exact ⟨k, by linarith⟩
      have h3q : (3 : ℤ) ∣ q := Int.prime_three.dvd_of_dvd_pow h3q3
      have h3p3 : (3 : ℤ) ∣ p ^ 3 := by
        have h1 := dvd_add h3_diff (dvd_pow h3q h3ne0)
        have h2 : (p ^ 3 - q ^ 3) + q ^ 3 = p ^ 3 := by ring
        rwa [h2] at h1
      exact h3np (Int.prime_three.dvd_of_dvd_pow h3p3)
    by_cases hg1 : g = 1
    · rw [hg1]; exact one_dvd 3
    · have h3g : 3 ∣ g := by
        obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd hg1
        rwa [hprime_eq3 l hl hlg] at hlg
      obtain ⟨g', rfl⟩ := h3g
      have hg'1 : g' = 1 := by
        by_contra hne
        obtain ⟨l, hl, hlg'⟩ := Nat.exists_prime_and_dvd hne
        have hl3 : l = 3 := hprime_eq3 l hl (dvd_mul_of_dvd_right hlg' 3)
        rw [hl3] at hlg'
        obtain ⟨k, rfl⟩ := hlg'
        exact hnot9 ⟨k, by ring⟩
      rw [hg'1]
  have hg_le3 : g ≤ 3 := Nat.le_of_dvd (by decide) hg_dvd_3
  have hdiff_ge7 : 7 ≤ (p ^ 3 - q ^ 3).natAbs :=
    int_abs_cube_sub_cube_ge_seven hp_ne hq_ne hpq_ne hpqn_ne
  have hR_abs : R.natAbs = rNat * (p ^ 3 - q ^ 3).natAbs := by
    dsimp [R, r]; rw [Int.natAbs_mul, Int.natAbs_natCast]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_401230.main := by
  intro n
  constructor
  · rintro ⟨⟨pt₀, hpt₀⟩, hfin⟩
    by_contra hnot
    push Not at hnot
    by_cases hn0 : n = 0
    · subst hn0
      have hinf : (solutions 0).Infinite := by
        refine Set.infinite_of_injective_forall_mem (f := fun t : ℚ => (t, -t)) ?_ ?_
        · intro a b h; exact (Prod.mk.inj h).1
        · intro t; change t ^ 3 + (-t) ^ 3 = 0; ring
      exact hinf hfin
    · let c0 : ℚ := (n.den : ℚ)
      have hc0 : c0 ≠ 0 := by dsimp [c0]; exact_mod_cast n.den_nz
      let m : ℤ := n.num * (n.den : ℤ) ^ 2
      have hm_eq : (m : ℚ) = n * c0 ^ 3 := by
        dsimp [m, c0]
        have hnd : n * (n.den : ℚ) = (n.num : ℚ) := Rat.mul_den_eq_num n
        push_cast
        linear_combination (n.den : ℚ) ^ 2 * hnd.symm
      have hm_ne : m ≠ 0 := by
        intro h0; rw [h0] at hm_eq; simp at hm_eq
        rcases hm_eq with hn | hc
        · exact hn0 hn
        · exact hc0 hc
      obtain ⟨m₀, k, hk_ne, hm_decomp, hm₀_cf⟩ := exists_cube_free_decomp m.natAbs m rfl hm_ne
      have hm₀_ne : m₀ ≠ 0 := by intro h0; rw [h0, zero_mul] at hm_decomp; exact hm_ne hm_decomp
      let s : ℚ := (k : ℚ) / c0
      have hs_ne : s ≠ 0 := div_ne_zero (by exact_mod_cast hk_ne) hc0
      have hn_scale : n = (m₀ : ℚ) * s ^ 3 := by
        have h1 : (m : ℚ) = (m₀ : ℚ) * (k : ℚ) ^ 3 := by exact_mod_cast hm_decomp
        dsimp [s]; field_simp [hc0]; linarith
      have hm₀_not : ∀ a : ℚ, a ≠ 0 → (m₀ : ℚ) ≠ a ^ 3 ∧ (m₀ : ℚ) ≠ 2 * a ^ 3 := by
        intro a ha
        have hsa : a * s ≠ 0 := mul_ne_zero ha hs_ne
        obtain ⟨h1, h2⟩ := hnot (a * s) hsa
        constructor
        · intro heq; apply h1; rw [hn_scale, heq]; ring
        · intro heq; apply h2; rw [hn_scale, heq]; ring
      let q₀ : ℚ × ℚ := (pt₀.1 / s, pt₀.2 / s)
      have hq₀ : q₀ ∈ solutions m₀ := by
        change (pt₀.1 / s) ^ 3 + (pt₀.2 / s) ^ 3 = (m₀ : ℚ)
        have hsol : pt₀.1 ^ 3 + pt₀.2 ^ 3 = n := hpt₀
        rw [hn_scale] at hsol
        field_simp [hs_ne]; linarith
      have hiter_mem : ∀ j : ℕ, dup^[j] q₀ ∈ solutions m₀ := by
        intro j
        induction j with
        | zero => simpa using hq₀
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          have hsol := ih
          have hxy : (dup^[j] q₀).1 ^ 3 - (dup^[j] q₀).2 ^ 3 ≠ 0 := by
            intro h0
            have heq : (dup^[j] q₀).1 = (dup^[j] q₀).2 := cube_inj_rat (by linarith)
            have h2 : (m₀ : ℚ) = 2 * (dup^[j] q₀).2 ^ 3 := by
              change (dup^[j] q₀).1 ^ 3 + (dup^[j] q₀).2 ^ 3 = (m₀ : ℚ) at hsol
              rw [heq] at hsol; linarith
            have hy0 : (dup^[j] q₀).2 ≠ 0 := by
              intro hy; rw [hy] at h2; simp at h2; exact hm₀_ne (by exact_mod_cast h2)
            exact (hm₀_not _ hy0).2 h2
          exact dup_mem_solutions ih hxy
      have hiter_mono : StrictMono (fun j : ℕ => pairDen (dup^[j] q₀)) := by
        refine strictMono_nat_of_lt_succ (fun j => ?_)
        rw [Function.iterate_succ_apply']
        exact pairDen_dup_gt hm₀_ne hm₀_cf hm₀_not (hiter_mem j)
      have hinf : (solutions n).Infinite := by
        refine Set.infinite_of_injective_forall_mem
          (f := fun j : ℕ => (s * (dup^[j] q₀).1, s * (dup^[j] q₀).2)) ?_ ?_
        · intro i j hij
          have h1 : (dup^[i] q₀).1 = (dup^[j] q₀).1 := mul_left_cancel₀ hs_ne (Prod.mk.inj hij).1
          have h2 : (dup^[i] q₀).2 = (dup^[j] q₀).2 := mul_left_cancel₀ hs_ne (Prod.mk.inj hij).2
          have hp : dup^[i] q₀ = dup^[j] q₀ := Prod.ext h1 h2
          exact hiter_mono.injective (congrArg pairDen hp)
        · intro j
          change (s * (dup^[j] q₀).1) ^ 3 + (s * (dup^[j] q₀).2) ^ 3 = n
          have hj : (dup^[j] q₀).1 ^ 3 + (dup^[j] q₀).2 ^ 3 = (m₀ : ℚ) := hiter_mem j
          rw [hn_scale]; linear_combination s ^ 3 * hj
      exact hinf hfin
  · rintro ⟨a, ha, rfl | rfl⟩
    · refine ⟨⟨(a, 0), by change a ^ 3 + 0 ^ 3 = a ^ 3; ring⟩, ?_⟩
      refine Set.Finite.subset (Set.toFinite ({(a, 0), (0, a)} : Set (ℚ × ℚ))) ?_
      rintro ⟨x, y⟩ hxy
      change x ^ 3 + y ^ 3 = a ^ 3 at hxy
      by_cases hx : x = 0
      · subst hx
        have hy : y = a := cube_inj_rat (by linarith)
        subst hy; simp
      · by_cases hy : y = 0
        · subst hy
          have hx' : x = a := cube_inj_rat (by linarith)
          subst hx'; simp
        · exfalso
          let D : ℤ := (x.den : ℤ) * (y.den : ℤ) * (a.den : ℤ)
          have hD : (D : ℚ) ≠ 0 := by
            dsimp [D]; push_cast
            exact mul_ne_zero (mul_ne_zero (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz)) (by exact_mod_cast a.den_nz)
          let A : ℤ := x.num * (y.den : ℤ) * (a.den : ℤ)
          let B : ℤ := y.num * (x.den : ℤ) * (a.den : ℤ)
          let C : ℤ := a.num * (x.den : ℤ) * (y.den : ℤ)
          have hA : (A : ℚ) = x * (D : ℚ) := by
            dsimp [A, D]; push_cast
            have := Rat.mul_den_eq_num x; linear_combination (y.den : ℚ) * (a.den : ℚ) * this.symm
          have hB : (B : ℚ) = y * (D : ℚ) := by
            dsimp [B, D]; push_cast
            have := Rat.mul_den_eq_num y; linear_combination (x.den : ℚ) * (a.den : ℚ) * this.symm
          have hC : (C : ℚ) = a * (D : ℚ) := by
            dsimp [C, D]; push_cast
            have := Rat.mul_den_eq_num a; linear_combination (x.den : ℚ) * (y.den : ℚ) * this.symm
          have hD_int : D ≠ 0 := by exact_mod_cast hD
          have hA0 : A ≠ 0 := by intro h; rw [h] at hA; simp at hA; exact hx (hA.resolve_right hD_int)
          have hB0 : B ≠ 0 := by intro h; rw [h] at hB; simp at hB; exact hy (hB.resolve_right hD_int)
          have hC0 : C ≠ 0 := by intro h; rw [h] at hC; simp at hC; exact ha (hC.resolve_right hD_int)
          have hFLT_eq : A ^ 3 + B ^ 3 = C ^ 3 := by
            have : ((A ^ 3 + B ^ 3 : ℤ) : ℚ) = ((C ^ 3 : ℤ) : ℚ) := by
              push_cast; rw [hA, hB, hC]; linear_combination (D : ℚ) ^ 3 * hxy
            exact_mod_cast this
          have hFLT := fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree A B C hA0 hB0 hC0
          exact hFLT hFLT_eq
    · refine ⟨⟨(a, a), by change a ^ 3 + a ^ 3 = 2 * a ^ 3; ring⟩, ?_⟩
      refine Set.Finite.subset (Set.toFinite ({(a, a)} : Set (ℚ × ℚ))) ?_
      rintro ⟨x, y⟩ hxy
      change x ^ 3 + y ^ 3 = 2 * a ^ 3 at hxy
      let D : ℤ := (x.den : ℤ) * (y.den : ℤ) * (a.den : ℤ)
      have hD : (D : ℚ) ≠ 0 := by
        dsimp [D]; push_cast
        exact mul_ne_zero (mul_ne_zero (by exact_mod_cast x.den_nz) (by exact_mod_cast y.den_nz)) (by exact_mod_cast a.den_nz)
      let X : ℤ := x.num * (y.den : ℤ) * (a.den : ℤ)
      let Y : ℤ := y.num * (x.den : ℤ) * (a.den : ℤ)
      let Z : ℤ := a.num * (x.den : ℤ) * (y.den : ℤ)
      have hX : (X : ℚ) = x * (D : ℚ) := by
        dsimp [X, D]; push_cast
        have := Rat.mul_den_eq_num x; linear_combination (y.den : ℚ) * (a.den : ℚ) * this.symm
      have hY : (Y : ℚ) = y * (D : ℚ) := by
        dsimp [Y, D]; push_cast
        have := Rat.mul_den_eq_num y; linear_combination (x.den : ℚ) * (a.den : ℚ) * this.symm
      have hZ : (Z : ℚ) = a * (D : ℚ) := by
        dsimp [Z, D]; push_cast
        have := Rat.mul_den_eq_num a; linear_combination (x.den : ℚ) * (y.den : ℚ) * this.symm
      have hD_int : D ≠ 0 := by exact_mod_cast hD
      have hZ0 : Z ≠ 0 := by intro h; rw [h] at hZ; simp at hZ; exact ha (hZ.resolve_right hD_int)
      have hEq : X ^ 3 + Y ^ 3 = 2 * Z ^ 3 := by
        have : ((X ^ 3 + Y ^ 3 : ℤ) : ℚ) = ((2 * Z ^ 3 : ℤ) : ℚ) := by
          push_cast; rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 3 * hxy
        exact_mod_cast this
      have hXY : X = Y := int_cube_add_cube_eq_two_mul_cube Z.natAbs X Y Z rfl hZ0 hEq
      have hxy_eq : x = y := by
        have : x * (D : ℚ) = y * (D : ℚ) := by rw [← hX, ← hY, hXY]
        exact mul_right_cancel₀ hD this
      rw [hxy_eq] at hxy
      have hya : y = a := cube_inj_rat (by linarith)
      simp [hxy_eq, hya]
