import OMAStatements.S_mo_266678

open Function OMA.S_mo_266678

namespace OMA_mo_266678_Proof

section
variable (n a s : ℕ)

private abbrev e (x : ℤ) : ℤ := endpoint n a s x

private lemma e_add_mul_n (x q : ℤ) : e n a s (x + q * (n : ℤ)) = e n a s x + q * (n : ℤ) := by
  simp only [e, endpoint, Int.add_mul_emod_self_right]
  ring

private lemma e_emod (x y : ℤ) (h : x % (n : ℤ) = y % (n : ℤ)) :
    e n a s x % (n : ℤ) = e n a s y % (n : ℤ) := by
  simp only [e, endpoint, h]
  rw [Int.add_emod (x + (a : ℤ)), Int.add_emod (y + (a : ℤ)), Int.add_emod x, Int.add_emod y, h]

private lemma e_iter_add_mul_n (k : ℕ) (x q : ℤ) :
    ((e n a s)^[k]) (x + q * (n : ℤ)) = ((e n a s)^[k]) x + q * (n : ℤ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply, e_add_mul_n, ih]

private lemma e_iter_emod (k : ℕ) (x y : ℤ) (h : x % (n : ℤ) = y % (n : ℤ)) :
    (((e n a s)^[k]) x) % (n : ℤ) = (((e n a s)^[k]) y) % (n : ℤ) := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    exact ih _ _ (e_emod n a s x y h)

private def seq (p : ℤ × ℤ) (i : ℕ) : ℤ := (((step n a s)^[i]) p).1

private lemma step_iter_eq (p : ℤ × ℤ) (i : ℕ) :
    ((step n a s)^[i]) p = (seq n a s p i, seq n a s p (i + 1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ih]
    refine Prod.ext rfl ?_
    change endpoint n a s (seq n a s p i) = (((step n a s)^[i + 2]) p).1
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    rfl

private lemma seq_zero (p : ℤ × ℤ) : seq n a s p 0 = p.1 := rfl
private lemma seq_one (p : ℤ × ℤ) : seq n a s p 1 = p.2 := rfl

private lemma seq_add_two (p : ℤ × ℤ) (i : ℕ) :
    seq n a s p (i + 2) = e n a s (seq n a s p i) := by
  change (((step n a s)^[i + 2]) p).1 = _
  rw [iterate_succ_apply', iterate_succ_apply', step_iter_eq]
  rfl

private lemma seq_even (p : ℤ × ℤ) (k : ℕ) : seq n a s p (2 * k) = ((e n a s)^[k]) p.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [this, seq_add_two, ih, iterate_succ_apply']

private lemma seq_odd (p : ℤ × ℤ) (k : ℕ) : seq n a s p (2 * k + 1) = ((e n a s)^[k]) p.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [this, seq_add_two, ih, iterate_succ_apply']

private lemma seq_shift (p : ℤ × ℤ) (q : ℤ) (i : ℕ) :
    seq n a s (p.1 + q * (n : ℤ), p.2 + q * (n : ℤ)) i = seq n a s p i + q * (n : ℤ) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, seq_even, seq_even, e_iter_add_mul_n]
  · rw [seq_odd, seq_odd, e_iter_add_mul_n]

private lemma projectiveAt_iff (p : ℤ × ℤ) (i : ℕ) :
    projectiveAt n a s p i ↔ seq n a s p (i + 1) = e n a s (seq n a s p i) := by
  simp only [projectiveAt, step_iter_eq, e]

private abbrev u (k : ℕ) : ℤ := seq n a s ((s : ℤ), (s : ℤ) + (a : ℤ)) k
private abbrev w (r : ℕ) : ℤ := ((e n a s)^[r]) ((s : ℤ) + (a : ℤ))

private lemma u_odd (r : ℕ) : u n a s (2 * r + 1) = w n a s r := seq_odd n a s _ r
private lemma u_even (r : ℕ) : u n a s (2 * r) = ((e n a s)^[r]) (s : ℤ) := seq_even n a s _ r

variable (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
include hn hs1 hsn

private lemma add_one_emod_eq (x : ℤ) :
    (x + 1) % (n : ℤ) = if x % (n : ℤ) = (n : ℤ) - 1 then 0 else x % (n : ℤ) + 1 := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hr0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
  have hrl : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn0
  have h1 : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.add_emod, h1]
  split_ifs with h
  · rw [h, sub_add_cancel, Int.emod_self]
  · exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma add_one_emod_ne (x : ℤ) (hx : x % (n : ℤ) ≠ (n : ℤ) - 1) :
    (x + 1) % (n : ℤ) = x % (n : ℤ) + 1 := by
  rw [add_one_emod_eq n s hn hs1 hsn, if_neg hx]

private lemma add_one_emod_zero_iff (x : ℤ) :
    (x + 1) % (n : ℤ) = 0 ↔ x % (n : ℤ) = (n : ℤ) - 1 := by
  have hr0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
  rw [add_one_emod_eq n s hn hs1 hsn]
  split_ifs with h
  · simp [h]
  · constructor
    · intro h0; omega
    · intro h1; exact absurd h1 h

private lemma sub_one_emod_of_zero (x : ℤ) (hx : x % (n : ℤ) = 0) :
    (x - 1) % (n : ℤ) = (n : ℤ) - 1 := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hx
  have h1 : x - 1 = ((n : ℤ) - 1) + (q - 1) * (n : ℤ) := by linarith
  rw [h1, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma e_succ (x : ℤ) :
    e n a s (x + 1) = e n a s x +
      (if (x + 1) % (n : ℤ) = 0 then 0 else if (x + 1) % (n : ℤ) = (s : ℤ) then 2 else 1) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hr0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
  have hrl : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn0
  simp only [e, endpoint]
  rw [add_one_emod_eq n s hn hs1 hsn]
  split_ifs <;> omega

private lemma e_mono : Monotone (e n a s) := by
  intro x y hxy
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = x + (k : ℤ) := ⟨(y - x).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x + ((k + 1 : ℕ) : ℤ) = (x + (k : ℤ)) + 1 := by push_cast; ring
    rw [h1, e_succ n a s hn hs1 hsn]
    split_ifs <;> omega

private lemma e_iter_mono (k : ℕ) : Monotone ((e n a s)^[k]) := by
  induction k with
  | zero => exact monotone_id
  | succ k ih =>
    intro x y hxy
    rw [iterate_succ_apply, iterate_succ_apply]
    exact ih (e_mono n a s hn hs1 hsn hxy)

private lemma e_eq_iff_of_lt {x y : ℤ} (hxy : x < y) :
    e n a s x = e n a s y ↔ y = x + 1 ∧ y % (n : ℤ) = 0 := by
  constructor
  · intro heq
    have h1 : e n a s x ≤ e n a s (x + 1) := e_mono n a s hn hs1 hsn (by omega)
    have h2 : e n a s (x + 1) ≤ e n a s y := e_mono n a s hn hs1 hsn (by omega)
    have heq1 : e n a s (x + 1) = e n a s x := by omega
    rw [e_succ n a s hn hs1 hsn] at heq1
    have hmod : (x + 1) % (n : ℤ) = 0 := by
      by_contra hne
      split_ifs at heq1 <;> omega
    have hy : y = x + 1 := by
      by_contra hne
      have h3 : e n a s (x + 2) ≤ e n a s y := e_mono n a s hn hs1 hsn (by omega)
      have h21 : x + 2 = (x + 1) + 1 := by ring
      rw [h21, e_succ n a s hn hs1 hsn] at h3
      have hmod2 : (x + 1 + 1) % (n : ℤ) = 1 := by
        rw [add_one_emod_ne n s hn hs1 hsn (x + 1) (by omega), hmod, zero_add]
      split_ifs at h3 <;> omega
    exact ⟨hy, hy ▸ hmod⟩
  · rintro ⟨rfl, hmod⟩
    rw [e_succ n a s hn hs1 hsn, if_pos hmod, add_zero]

private lemma e_ne_s_add_a_mod (x : ℤ) :
    e n a s x % (n : ℤ) ≠ ((s : ℤ) + (a : ℤ)) % (n : ℤ) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hr0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
  have hrl : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn0
  intro h
  simp only [e, endpoint] at h
  have hsub : (x + (a : ℤ) + (if x % (n : ℤ) < (s : ℤ) then 0 else 1) - ((s : ℤ) + (a : ℤ))) % (n : ℤ) = 0 := by
    rw [Int.sub_emod, h, sub_self, Int.zero_emod]
  have hsimp : (x + (if x % (n : ℤ) < (s : ℤ) then 0 else 1) - (s : ℤ)) % (n : ℤ) = 0 := by
    convert hsub using 2; ring
  have hmod : (x % (n : ℤ) + (if x % (n : ℤ) < (s : ℤ) then 0 else 1) - (s : ℤ)) % (n : ℤ) = 0 := by
    have hdiv : x = x % (n : ℤ) + (n : ℤ) * (x / (n : ℤ)) := (Int.emod_add_mul_ediv x (n : ℤ)).symm
    have heq : x + (if x % (n : ℤ) < (s : ℤ) then 0 else 1) - (s : ℤ) =
        (x % (n : ℤ) + (if x % (n : ℤ) < (s : ℤ) then 0 else 1) - (s : ℤ)) + (n : ℤ) * (x / (n : ℤ)) := by
      linarith
    rw [heq, Int.add_mul_emod_self_left] at hsimp
    exact hsimp
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by omega
  have hs1Z : (1 : ℤ) ≤ (s : ℤ) := by omega
  have hsnZ : (s : ℤ) ≤ (n : ℤ) - 1 := by omega
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hmod
  split_ifs at hk with hlt
  · have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega

private lemma e_surj_compl (y : ℤ) (hy : y % (n : ℤ) ≠ ((s : ℤ) + (a : ℤ)) % (n : ℤ)) :
    ∃ x : ℤ, e n a s x = y := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  let r := (y - (a : ℤ)) % (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrl : r < (n : ℤ) := Int.emod_lt_of_pos _ hn0
  have hrs : r ≠ (s : ℤ) := by
    intro h
    apply hy
    have hsmod : (s : ℤ) % (n : ℤ) = (s : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have h1 : (y - (a : ℤ) - (s : ℤ)) % (n : ℤ) = 0 := by
      rw [Int.sub_emod, show (y - (a : ℤ)) % (n : ℤ) = r from rfl, h, hsmod, sub_self, Int.zero_emod]
    have h2 : (y - ((s : ℤ) + (a : ℤ))) % (n : ℤ) = 0 := by convert h1 using 2; ring
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h2
    have : y = ((s : ℤ) + (a : ℤ)) + (n : ℤ) * k := by linarith
    rw [this, Int.add_mul_emod_self_left]
  by_cases hlt : r < (s : ℤ)
  · refine ⟨y - (a : ℤ), ?_⟩
    simp only [e, endpoint]
    have hlt' : (y - (a : ℤ)) % (n : ℤ) < (s : ℤ) := hlt
    rw [if_pos hlt']
    ring
  · refine ⟨y - (a : ℤ) - 1, ?_⟩
    simp only [e, endpoint]
    have hm : (y - (a : ℤ) - 1) % (n : ℤ) = r - 1 := by
      have hrpos : 1 ≤ r := by omega
      have hadd : y - (a : ℤ) = (y - (a : ℤ) - 1) + 1 := by ring
      have hne : (y - (a : ℤ) - 1) % (n : ℤ) ≠ (n : ℤ) - 1 := by
        intro heq
        have h0 : (y - (a : ℤ)) % (n : ℤ) = 0 := by
          rw [hadd, add_one_emod_zero_iff n s hn hs1 hsn]; exact heq
        change r = 0 at h0
        omega
      have h1 : r = (y - (a : ℤ) - 1) % (n : ℤ) + 1 := by
        change (y - (a : ℤ)) % (n : ℤ) = _
        conv_lhs => rw [hadd]
        exact add_one_emod_ne n s hn hs1 hsn _ hne
      omega
    rw [hm, if_neg (by omega : ¬ r - 1 < (s : ℤ))]
    ring

private lemma e_emod_inj {x y : ℤ} (h : e n a s x % (n : ℤ) = e n a s y % (n : ℤ))
    (hx : x % (n : ℤ) ≠ 0 ∧ x % (n : ℤ) ≠ (n : ℤ) - 1) :
    x % (n : ℤ) = y % (n : ℤ) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by omega
  have hs1Z : (1 : ℤ) ≤ (s : ℤ) := by omega
  have hsnZ : (s : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hrx0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
  have hrxl : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn0
  have hry0 : 0 ≤ y % (n : ℤ) := Int.emod_nonneg y (by omega)
  have hryl : y % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos y hn0
  have hrx1 : 1 ≤ x % (n : ℤ) := by omega
  have hrx2 : x % (n : ℤ) ≤ (n : ℤ) - 2 := by omega
  have heq : e n a s (x % (n : ℤ)) % (n : ℤ) = e n a s (y % (n : ℤ)) % (n : ℤ) := by
    rw [← e_emod n a s x (x % (n : ℤ)) (Int.emod_emod x _).symm,
        ← e_emod n a s y (y % (n : ℤ)) (Int.emod_emod y _).symm, h]
  have hsub : (e n a s (x % (n : ℤ)) - e n a s (y % (n : ℤ))) % (n : ℤ) = 0 := by
    rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hsub
  simp only [e, endpoint, Int.emod_emod] at hk
  split_ifs at hk with h1 h2 h3
  · have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega

/-! ### Monotonicity and characterization of first projective step -/

private lemma seq_mono_of_valid {x z : ℤ} (hxz : x < z) (hze : z ≤ e n a s x) :
    ∀ i : ℕ, seq n a s (x, z) i ≤ seq n a s (x, z) (i + 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact le_of_lt hxz
    | 1 => exact hze
    | j + 2 =>
      rw [seq_add_two, seq_add_two]
      exact e_mono n a s hn hs1 hsn (ih j (by omega))

private lemma seq_strict_before_proj {x z : ℤ} (hxz : x < z) (hze : z ≤ e n a s x)
    {i : ℕ} (hno : ∀ j < i, ¬ projectiveAt n a s (x, z) j) :
    ∀ j < i, seq n a s (x, z) j < seq n a s (x, z) (j + 1) := by
  intro j hj
  have hle := seq_mono_of_valid n a s hn hs1 hsn hxz hze j
  cases j with
  | zero => exact hxz
  | succ j =>
    refine lt_of_le_of_ne hle fun heq => hno j (by omega) ?_
    rw [projectiveAt_iff, ← seq_add_two]
    exact heq

private lemma proj_char {x z : ℤ} (hxz : x < z) (hze : z ≤ e n a s x)
    {i : ℕ} (hi : 1 ≤ i) (hproj : projectiveAt n a s (x, z) i)
    (hno : ∀ j < i, ¬ projectiveAt n a s (x, z) j) :
    seq n a s (x, z) i = seq n a s (x, z) (i - 1) + 1 ∧
      seq n a s (x, z) i % (n : ℤ) = 0 := by
  have hlt : seq n a s (x, z) (i - 1) < seq n a s (x, z) i := by
    have := seq_strict_before_proj n a s hn hs1 hsn hxz hze hno (i - 1) (by omega)
    rwa [Nat.sub_add_cancel hi] at this
  have heq : e n a s (seq n a s (x, z) (i - 1)) = e n a s (seq n a s (x, z) i) := by
    rw [← seq_add_two, show i - 1 + 2 = i + 1 by omega]
    exact (projectiveAt_iff n a s (x, z) i).mp hproj
  exact (e_eq_iff_of_lt n a s hn hs1 hsn hlt).mp heq

/-! ### Canonical sequence `u` and odd tail `w` -/

private lemma exists_w_hit :
    ∃ r : ℕ, w n a s r % (n : ℤ) = 0 ∨ w n a s r % (n : ℤ) = (n : ℤ) - 1 := by
  by_contra hall
  push_neg at hall
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  let f : Fin (n + 1) → Fin n := fun i =>
    ⟨(w n a s i.1 % (n : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (w n a s i.1) hn_ne
      have h2 := Int.emod_lt_of_pos (w n a s i.1) hn0
      exact (Int.toNat_lt h1).mpr h2⟩
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hmod : w n a s i.1 % (n : ℤ) = w n a s j.1 % (n : ℤ) := by
    have h1 := congr_arg Fin.val hfeq
    dsimp only [f] at h1
    have hi0 := Int.emod_nonneg (w n a s i.1) hn_ne
    have hj0 := Int.emod_nonneg (w n a s j.1) hn_ne
    have h2 := congr_arg (fun z : ℕ => (z : ℤ)) h1
    rwa [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hj0] at h2
  have hex : ∃ r₁ : ℕ, ∃ r₂ : ℕ, r₁ < r₂ ∧ w n a s r₁ % (n : ℤ) = w n a s r₂ % (n : ℤ) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.1, j.1, hlt, hmod⟩
    · exact ⟨j.1, i.1, hgt, hmod.symm⟩
  classical
  obtain ⟨r₂, hr12, hreq⟩ := Nat.find_spec hex
  generalize hr1 : Nat.find hex = r₁ at hr12 hreq
  cases r₁ with
  | zero =>
    have hrew : w n a s r₂ = e n a s (w n a s (r₂ - 1)) := by
      conv_lhs => rw [show r₂ = (r₂ - 1) + 1 by omega]
      exact iterate_succ_apply' (e n a s) _ _
    rw [hrew] at hreq
    exact e_ne_s_add_a_mod n a s hn hs1 hsn (w n a s (r₂ - 1)) hreq.symm
  | succ r₁' =>
    have hrew1 : w n a s (r₁' + 1) = e n a s (w n a s r₁') := iterate_succ_apply' (e n a s) _ _
    have hrew2 : w n a s r₂ = e n a s (w n a s (r₂ - 1)) := by
      conv_lhs => rw [show r₂ = (r₂ - 1) + 1 by omega]
      exact iterate_succ_apply' (e n a s) _ _
    rw [hrew1, hrew2] at hreq
    have hprev := e_emod_inj n a s hn hs1 hsn hreq (hall r₁')
    exact Nat.find_min hex (by omega : r₁' < Nat.find hex) ⟨r₂ - 1, by omega, hprev⟩

private lemma u_gap_one_of_no_s {t : ℕ}
    (hno_hit : ∀ j < t, w n a s j % (n : ℤ) ≠ 0 ∧ w n a s j % (n : ℤ) ≠ (n : ℤ) - 1)
    (hno_s : ∀ j < t, w n a s j % (n : ℤ) ≠ (s : ℤ) - 1) :
    ∀ j ≤ t, u n a s (2 * j + 2) = u n a s (2 * j + 1) + 1 := by
  intro j hj
  induction j with
  | zero =>
    dsimp only [u]
    rw [show 2 * 0 + 2 = 0 + 2 from rfl, show 2 * 0 + 1 = 1 from rfl, seq_add_two, seq_zero, seq_one]
    simp only [e, endpoint]
    have hsm : (s : ℤ) % (n : ℤ) = (s : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsm, if_neg (by omega)]
  | succ j ih =>
    have hprev := ih (by omega)
    dsimp only [u] at hprev ⊢
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega,
        show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]
    rw [seq_add_two n a s _ (2 * j + 2), seq_add_two n a s _ (2 * j + 1),
        hprev, e_succ n a s hn hs1 hsn]
    have hwj := hno_hit j (by omega)
    have hws := hno_s j (by omega)
    change _ = _ + 1
    rw [show seq n a s ((s : ℤ), (s : ℤ) + (a : ℤ)) (2 * j + 1) = w n a s j from u_odd n a s j]
    rw [add_one_emod_ne n s hn hs1 hsn _ hwj.2]
    have hr0 : 0 ≤ w n a s j % (n : ℤ) := Int.emod_nonneg _ (by omega)
    split_ifs <;> omega

/-- Key Lemma C: if `t` is the first index where `w t % n ∈ {0, n - 1}` and `w t % n = n - 1`,
then `w j % n ≠ s - 1` for all `j < t`. -/
private lemma no_s_pred_before_n_pred {t : ℕ}
    (ht : w n a s t % (n : ℤ) = (n : ℤ) - 1)
    (hmin : ∀ j < t, w n a s j % (n : ℤ) ≠ 0 ∧ w n a s j % (n : ℤ) ≠ (n : ℤ) - 1) :
    ∀ j < t, w n a s j % (n : ℤ) ≠ (s : ℤ) - 1 := by
  by_contra hex
  push_neg at hex
  classical
  let j₀ := Nat.find hex
  have hj₀_lt : j₀ < t := (Nat.find_spec hex).1
  have hj₀_eq : w n a s j₀ % (n : ℤ) = (s : ℤ) - 1 := (Nat.find_spec hex).2
  have hj₀_min : ∀ j < j₀, w n a s j % (n : ℤ) ≠ (s : ℤ) - 1 := fun j hj => by
    by_contra h
    exact Nat.find_min hex hj ⟨by omega, h⟩
  have hgap := u_gap_one_of_no_s n a s hn hs1 hsn (t := j₀)
    (fun j hj => hmin j (by omega)) hj₀_min
  have hu_eq : u n a s (2 * j₀ + 2) = w n a s j₀ + 1 := by
    rw [← u_odd]; exact hgap j₀ le_rfl
  have hu_mod_s : u n a s (2 * j₀ + 2) % (n : ℤ) = (s : ℤ) := by
    rw [hu_eq, add_one_emod_ne n s hn hs1 hsn _ (by omega), hj₀_eq]
    ring
  have hsmod : (s : ℤ) % (n : ℤ) = (s : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  have hsub_mod : (u n a s (2 * j₀ + 2) - (s : ℤ)) % (n : ℤ) = 0 := by
    rw [Int.sub_emod, hu_mod_s, hsmod, sub_self, Int.zero_emod]
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hsub_mod
  have he_s : ((e n a s)^[j₀ + 1]) (s : ℤ) = (s : ℤ) + m * (n : ℤ) := by
    have : u n a s (2 * j₀ + 2) = ((e n a s)^[j₀ + 1]) (s : ℤ) := by
      rw [show 2 * j₀ + 2 = 2 * (j₀ + 1) by omega, u_even]
    linarith
  let Cs : Set ℤ := {r | ∃ k : ℕ, k < j₀ + 1 ∧ (((e n a s)^[k]) (s : ℤ)) % (n : ℤ) = r}
  have hCs_step : ∀ k : ℕ, (((e n a s)^[k]) (s : ℤ)) % (n : ℤ) ∈ Cs := by
    intro k
    refine ⟨k % (j₀ + 1), Nat.mod_lt k (by omega), ?_⟩
    have hper : ∀ q : ℕ, ∀ r : ℕ, (((e n a s)^[q * (j₀ + 1) + r]) (s : ℤ)) % (n : ℤ) =
        (((e n a s)^[r]) (s : ℤ)) % (n : ℤ) := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ihq =>
        intro r
        have : (q + 1) * (j₀ + 1) + r = (q * (j₀ + 1) + r) + (j₀ + 1) := by ring
        rw [this, iterate_add_apply, he_s, e_iter_add_mul_n, Int.add_mul_emod_self_right, ihq]
    have hdiv : k = (k / (j₀ + 1)) * (j₀ + 1) + k % (j₀ + 1) := by
      rw [mul_comm]; exact (Nat.div_add_mod k (j₀ + 1)).symm
    conv_rhs => rw [hdiv]
    exact (hper _ _).symm
  have h0_not_Cs : (0 : ℤ) ∉ Cs := by
    rintro ⟨k, hk, hkeq⟩
    cases k with
    | zero =>
      simp only [iterate_zero_apply] at hkeq
      rw [hsmod] at hkeq; omega
    | succ k' =>
      have h1 : ((e n a s)^[k' + 1]) (s : ℤ) = u n a s (2 * k' + 2) := by
        rw [show 2 * k' + 2 = 2 * (k' + 1) by omega, u_even]
      rw [h1, hgap k' (by omega), u_odd] at hkeq
      have hwk := hmin k' (by omega)
      rw [add_one_emod_zero_iff n s hn hs1 hsn] at hkeq
      exact hwk.2 hkeq
  have hnm1_not_Cs : ((n : ℤ) - 1) ∉ Cs := by
    intro hmem
    have hback : ∀ r ≤ t, w n a s r % (n : ℤ) ∈ Cs → r = 0 ∨ w n a s (r - 1) % (n : ℤ) ∈ Cs := by
      intro r _ hrCs
      cases r with
      | zero => exact Or.inl rfl
      | succ r' =>
        right
        obtain ⟨k, _, hkeq⟩ := hrCs
        have hprev_k : (((e n a s)^[k + j₀]) (s : ℤ)) % (n : ℤ) ∈ Cs := hCs_step (k + j₀)
        have he_prev : e n a s (((e n a s)^[k + j₀]) (s : ℤ)) % (n : ℤ) =
            e n a s (w n a s r') % (n : ℤ) := by
          rw [← iterate_succ_apply' (e n a s) (k + j₀) (s : ℤ),
              show (k + j₀).succ = k + (j₀ + 1) by omega,
              iterate_add_apply, he_s, e_iter_add_mul_n, Int.add_mul_emod_self_right, hkeq]
          exact congr_arg (· % (n : ℤ)) (iterate_succ_apply' (e n a s) r' _)
        have hmod_eq := e_emod_inj n a s hn hs1 hsn he_prev.symm (hmin r' (by omega))
        simp only [Nat.add_sub_cancel]
        rw [hmod_eq]
        exact hprev_k
    have hw_in_Cs : ∀ d ≤ t, w n a s (t - d) % (n : ℤ) ∈ Cs := by
      intro d hd
      induction d with
      | zero => simpa [ht] using hmem
      | succ d ihd =>
        have h1 := hback (t - d) (by omega) (ihd (by omega))
        rcases h1 with h0 | hprev
        · omega
        · rwa [show t - d - 1 = t - (d + 1) by omega] at hprev
    have hw0_Cs : w n a s 0 % (n : ℤ) ∈ Cs := by simpa using hw_in_Cs t le_rfl
    obtain ⟨k, _, hkeq⟩ := hw0_Cs
    have he_prev : e n a s (((e n a s)^[k + j₀]) (s : ℤ)) % (n : ℤ) =
        ((s : ℤ) + (a : ℤ)) % (n : ℤ) := by
      rw [← iterate_succ_apply' (e n a s) (k + j₀) (s : ℤ),
          show (k + j₀).succ = k + (j₀ + 1) by omega,
          iterate_add_apply, he_s, e_iter_add_mul_n, Int.add_mul_emod_self_right, hkeq]
      rfl
    exact e_ne_s_add_a_mod n a s hn hs1 hsn _ he_prev
  have he_pre_Cs : ∀ y : ℤ, e n a s y % (n : ℤ) ∈ Cs → y % (n : ℤ) ∈ Cs := by
    intro y hy
    obtain ⟨k, _, hkeq⟩ := hy
    have hprev_k : (((e n a s)^[k + j₀]) (s : ℤ)) % (n : ℤ) ∈ Cs := hCs_step (k + j₀)
    have hprev_not : (((e n a s)^[k + j₀]) (s : ℤ)) % (n : ℤ) ≠ 0 ∧
        (((e n a s)^[k + j₀]) (s : ℤ)) % (n : ℤ) ≠ (n : ℤ) - 1 :=
      ⟨fun h => h0_not_Cs (h ▸ hprev_k), fun h => hnm1_not_Cs (h ▸ hprev_k)⟩
    have he_eq : e n a s (((e n a s)^[k + j₀]) (s : ℤ)) % (n : ℤ) = e n a s y % (n : ℤ) := by
      rw [← iterate_succ_apply' (e n a s) (k + j₀) (s : ℤ),
          show (k + j₀).succ = k + (j₀ + 1) by omega,
          iterate_add_apply, he_s, e_iter_add_mul_n, Int.add_mul_emod_self_right, hkeq]
    have hmod_eq := e_emod_inj n a s hn hs1 hsn he_eq hprev_not
    rw [← hmod_eq]
    exact hprev_k
  let g : ℤ → ℤ := fun x => ((e n a s)^[j₀ + 1]) x - m * (n : ℤ)
  have hg_step_le : ∀ x : ℤ, (x + 1) % (n : ℤ) ∉ Cs → g (x + 1) ≤ g x + 1 := by
    intro x hx
    have hiter : ∀ k : ℕ, ((e n a s)^[k]) (x + 1) ≤ ((e n a s)^[k]) x + 1 ∧
        (((e n a s)^[k]) (x + 1)) % (n : ℤ) ∉ Cs := by
      intro k
      induction k with
      | zero => exact ⟨le_rfl, hx⟩
      | succ k ihk =>
        obtain ⟨hle, hnot⟩ := ihk
        rw [iterate_succ_apply', iterate_succ_apply']
        refine ⟨?_, fun hmem => hnot (he_pre_Cs _ hmem)⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, e_succ n a s hn hs1 hsn]
          have hne_s : (((e n a s)^[k]) x + 1) % (n : ℤ) ≠ (s : ℤ) := by
            intro hs_eq
            apply hnot
            rw [heq, hs_eq]
            exact ⟨0, by omega, by simpa using hsmod⟩
          split_ifs <;> omega
        · have hle' : ((e n a s)^[k]) (x + 1) ≤ ((e n a s)^[k]) x := by omega
          have := e_mono n a s hn hs1 hsn hle'
          omega
    have := (hiter (j₀ + 1)).1
    dsimp only [g]
    omega
  have hg_Cs : ∀ x : ℤ, x % (n : ℤ) ∈ Cs → g x = x := by
    intro x ⟨k, _, hkeq⟩
    have hsub : (x - ((e n a s)^[k]) (s : ℤ)) % (n : ℤ) = 0 := by
      rw [Int.sub_emod, hkeq, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsub
    have hx_eq : x = ((e n a s)^[k]) (s : ℤ) + q * (n : ℤ) := by linarith
    dsimp only [g]
    rw [hx_eq, e_iter_add_mul_n, ← iterate_add_apply (e n a s) (j₀ + 1) k,
        show j₀ + 1 + k = k + (j₀ + 1) by omega, iterate_add_apply, he_s, e_iter_add_mul_n]
    ring
  have hg_le : ∀ x : ℤ, g x ≤ x := by
    intro x
    have hex_c : ∃ d : ℕ, (x - (d : ℤ)) % (n : ℤ) ∈ Cs := by
      let r := (x - (s : ℤ)) % (n : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
      refine ⟨r.toNat, ?_⟩
      have hmod : (x - (r.toNat : ℤ)) % (n : ℤ) = (s : ℤ) % (n : ℤ) := by
        rw [Int.toNat_of_nonneg hr0]
        have h1 : (x - (s : ℤ) - r) % (n : ℤ) = 0 := by
          rw [Int.sub_emod, show (x - (s : ℤ)) % (n : ℤ) = r from rfl, Int.emod_emod, sub_self, Int.zero_emod]
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h1
        have : x - r = (s : ℤ) + q * (n : ℤ) := by linarith
        rw [this, Int.add_mul_emod_self_right]
      rw [hmod]
      exact hCs_step 0
    let d := Nat.find hex_c
    have hd_mem : (x - (d : ℤ)) % (n : ℤ) ∈ Cs := Nat.find_spec hex_c
    have hstep : ∀ j ≤ d, g (x - ((d - j : ℕ) : ℤ)) ≤ x - ((d - j : ℕ) : ℤ) := by
      intro j hj
      induction j with
      | zero =>
        simp only [Nat.sub_zero]
        exact le_of_eq (hg_Cs _ hd_mem)
      | succ j ihj =>
        have hprev := ihj (by omega)
        have heq1 : x - ((d - (j + 1) : ℕ) : ℤ) = (x - ((d - j : ℕ) : ℤ)) + 1 := by omega
        rw [heq1]
        have hnot : (x - ((d - j : ℕ) : ℤ) + 1) % (n : ℤ) ∉ Cs := by
          rw [← heq1]
          exact Nat.find_min hex_c (by omega)
        have := hg_step_le (x - ((d - j : ℕ) : ℤ)) hnot
        omega
    simpa using hstep d le_rfl
  have hg_zero : g 0 ≤ -1 := by
    have he0 : e n a s (-1) = e n a s 0 := by
      rw [show (0 : ℤ) = (-1 : ℤ) + 1 by ring, e_succ n a s hn hs1 hsn]
      simp
    have hg0 : g 0 = g (-1) := by
      dsimp only [g]
      rw [iterate_succ_apply, iterate_succ_apply, he0]
    rw [hg0]
    exact hg_le (-1)
  have hex_L : ∃ L : ℕ, 1 ≤ L ∧ (((e n a s)^[L]) 0) % (n : ℤ) = 0 := by
    have hnot_w : ∀ k : ℕ, ∀ r ≤ t, (((e n a s)^[k + 1]) 0) % (n : ℤ) ≠ w n a s r % (n : ℤ) := by
      intro k r hr
      induction r generalizing k with
      | zero =>
        rw [iterate_succ_apply']
        exact e_ne_s_add_a_mod n a s hn hs1 hsn _
      | succ r' ihr =>
        intro heq
        have hrew : w n a s (r' + 1) = e n a s (w n a s r') := iterate_succ_apply' (e n a s) _ _
        rw [iterate_succ_apply', hrew] at heq
        have hprev := e_emod_inj n a s hn hs1 hsn heq.symm (hmin r' (by omega))
        cases k with
        | zero =>
          simp only [iterate_zero_apply, Int.zero_emod] at hprev
          exact (hmin r' (by omega)).1 hprev
        | succ k' =>
          exact ihr k' (by omega) hprev.symm
    have h0_ne_nm1 : ∀ k : ℕ, (((e n a s)^[k]) 0) % (n : ℤ) ≠ (n : ℤ) - 1 := by
      intro k
      cases k with
      | zero => simp; omega
      | succ k' => rw [← ht]; exact hnot_w k' t le_rfl
    have hn0 : (0 : ℤ) < (n : ℤ) := by omega
    have hn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    let f : Fin (n + 1) → Fin n := fun i =>
      ⟨((((e n a s)^[i.1]) 0) % (n : ℤ)).toNat, by
        have h1 := Int.emod_nonneg (((e n a s)^[i.1]) 0) hn_ne
        have h2 := Int.emod_lt_of_pos (((e n a s)^[i.1]) 0) hn0
        exact (Int.toNat_lt h1).mpr h2⟩
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hmod : (((e n a s)^[i.1]) 0) % (n : ℤ) = (((e n a s)^[j.1]) 0) % (n : ℤ) := by
      have h1 := congr_arg Fin.val hfeq
      dsimp only [f] at h1
      have hi0 := Int.emod_nonneg (((e n a s)^[i.1]) 0) hn_ne
      have hj0 := Int.emod_nonneg (((e n a s)^[j.1]) 0) hn_ne
      have h2 := congr_arg (fun z : ℕ => (z : ℤ)) h1
      rwa [Int.toNat_of_nonneg hi0, Int.toNat_of_nonneg hj0] at h2
    have hex_rep : ∃ k₁ : ℕ, ∃ k₂ : ℕ, k₁ < k₂ ∧
        (((e n a s)^[k₁]) 0) % (n : ℤ) = (((e n a s)^[k₂]) 0) % (n : ℤ) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact ⟨i.1, j.1, hlt, hmod⟩
      · exact ⟨j.1, i.1, hgt, hmod.symm⟩
    obtain ⟨k₂, hk12, hkeq⟩ := Nat.find_spec hex_rep
    generalize hk1 : Nat.find hex_rep = k₁ at hk12 hkeq
    cases k₁ with
    | zero =>
      refine ⟨k₂, by omega, ?_⟩
      simpa using hkeq.symm
    | succ k₁' =>
      by_cases h0 : (((e n a s)^[k₁']) 0) % (n : ℤ) = 0
      · cases k₁' with
        | zero =>
          have hrew : ((e n a s)^[k₂]) 0 = e n a s (((e n a s)^[k₂ - 1]) 0) := by
            conv_lhs => rw [show k₂ = (k₂ - 1) + 1 by omega]
            exact iterate_succ_apply' (e n a s) _ _
          have h1 : (((e n a s)^[k₂ - 1]) 0) % (n : ℤ) = 0 := by
            by_contra hne0
            have hne_nm1 := h0_ne_nm1 (k₂ - 1)
            rw [iterate_succ_apply', hrew] at hkeq
            have hprev := e_emod_inj n a s hn hs1 hsn hkeq.symm ⟨hne0, hne_nm1⟩
            simp only [iterate_zero_apply, Int.zero_emod] at hprev
            exact hne0 hprev
          exact ⟨k₂ - 1, by omega, h1⟩
        | succ k₁'' =>
          exact ⟨k₁'' + 1, by omega, h0⟩
      · have hrew1 : ((e n a s)^[k₁' + 1]) 0 = e n a s (((e n a s)^[k₁']) 0) :=
          iterate_succ_apply' (e n a s) _ _
        have hrew2 : ((e n a s)^[k₂]) 0 = e n a s (((e n a s)^[k₂ - 1]) 0) := by
          conv_lhs => rw [show k₂ = (k₂ - 1) + 1 by omega]
          exact iterate_succ_apply' (e n a s) _ _
        rw [hrew1, hrew2] at hkeq
        have hprev := e_emod_inj n a s hn hs1 hsn hkeq ⟨h0, h0_ne_nm1 k₁'⟩
        exact absurd ⟨k₂ - 1, by omega, hprev⟩
          (Nat.find_min hex_rep (by omega : k₁' < Nat.find hex_rep))
  obtain ⟨L, hL1, hL0⟩ := hex_L
  obtain ⟨M, hM⟩ := Int.dvd_of_emod_eq_zero hL0
  have he_0L : ((e n a s)^[L]) 0 = M * (n : ℤ) := by linarith
  have he_0_iter : ∀ q : ℕ, ((e n a s)^[q * L]) 0 = (q : ℤ) * M * (n : ℤ) := by
    intro q
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [show (q + 1) * L = q * L + L by ring, iterate_add_apply, he_0L,
          show M * (n : ℤ) = 0 + M * (n : ℤ) by ring, e_iter_add_mul_n, ihq]
      push_cast; ring
  have he_s_iter : ∀ q : ℕ, ((e n a s)^[q * (j₀ + 1)]) (s : ℤ) = (s : ℤ) + (q : ℤ) * m * (n : ℤ) := by
    intro q
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [show (q + 1) * (j₀ + 1) = q * (j₀ + 1) + (j₀ + 1) by ring,
          iterate_add_apply, he_s, e_iter_add_mul_n, ihq]
      push_cast; ring
  have hg_iter_le : ∀ q : ℕ, 1 ≤ q → (g^[q]) 0 ≤ -1 := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ihq =>
      cases q with
      | zero => simpa using hg_zero
      | succ q' =>
        rw [iterate_succ_apply']
        exact le_trans (hg_le _) (ihq (by omega))
  have hg_iter_eq : ∀ q : ℕ, (g^[q]) 0 = ((e n a s)^[q * (j₀ + 1)]) 0 - (q : ℤ) * m * (n : ℤ) := by
    intro q
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [iterate_succ_apply', ihq]
      dsimp only [g]
      have : ((e n a s)^[q * (j₀ + 1)]) 0 - (q : ℤ) * m * (n : ℤ) =
          ((e n a s)^[q * (j₀ + 1)]) 0 + (-(q : ℤ) * m) * (n : ℤ) := by ring
      rw [this, e_iter_add_mul_n, ← iterate_add_apply (e n a s) (j₀ + 1) (q * (j₀ + 1)),
          show j₀ + 1 + q * (j₀ + 1) = (q + 1) * (j₀ + 1) by ring]
      push_cast; ring
  have h1 := hg_iter_le L hL1
  rw [hg_iter_eq L, mul_comm L (j₀ + 1), he_0_iter (j₀ + 1)] at h1
  have hM_lt : ((j₀ + 1 : ℕ) : ℤ) * M < (L : ℤ) * m := by nlinarith
  have hmono_sn := e_iter_mono n a s hn hs1 hsn (L * (j₀ + 1)) (show (s : ℤ) ≤ (n : ℤ) by omega)
  rw [he_s_iter L] at hmono_sn
  have hn_eq : (n : ℤ) = 0 + 1 * (n : ℤ) := by ring
  rw [hn_eq, e_iter_add_mul_n, mul_comm L (j₀ + 1), he_0_iter (j₀ + 1)] at hmono_sn
  nlinarith

private lemma e_eq_of_emod_ne {x y : ℤ} (h : e n a s x = e n a s y)
    (hy : y % (n : ℤ) ≠ 0 ∧ y % (n : ℤ) ≠ (n : ℤ) - 1) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd ((e_eq_iff_of_lt n a s hn hs1 hsn hlt).mp h).2 hy.1
  · exact heq
  · have hpair := (e_eq_iff_of_lt n a s hn hs1 hsn hgt).mp h.symm
    have h1 : (y + 1) % (n : ℤ) = 0 := hpair.1 ▸ hpair.2
    exact absurd ((add_one_emod_zero_iff n s hn hs1 hsn y).mp h1) hy.2

/-- Core upper-bound lemma: if `seq (x, z) k ≡ w t (mod n)` and `w j % n ∉ {0, n - 1}` for `j < t`,
then `k ≤ 2 * t + 1`. -/
private lemma le_two_mul_add_one_of_hit_wt {x z : ℤ} {t k : ℕ}
    (ht_min : ∀ j < t, w n a s j % (n : ℤ) ≠ 0 ∧ w n a s j % (n : ℤ) ≠ (n : ℤ) - 1)
    (hk : seq n a s (x, z) k % (n : ℤ) = w n a s t % (n : ℤ)) :
    k ≤ 2 * t + 1 := by
  by_contra hgt
  have hge : 2 * t + 2 ≤ k := by omega
  have hsub : (w n a s t - seq n a s (x, z) k) % (n : ℤ) = 0 := by
    rw [Int.sub_emod, hk, sub_self, Int.zero_emod]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsub
  let x' := x + q * (n : ℤ)
  let z' := z + q * (n : ℤ)
  have hbase : seq n a s (x', z') k = w n a s t := by
    dsimp only [x', z']
    rw [seq_shift n a s (x, z)]; linarith
  have hback : ∀ r ≤ t, seq n a s (x', z') (k - 2 * r) = w n a s (t - r) := by
    intro r hr
    induction r with
    | zero => simpa using hbase
    | succ r ihr =>
      have hprev := ihr (by omega)
      have heq : e n a s (seq n a s (x', z') (k - 2 * (r + 1))) = e n a s (w n a s (t - (r + 1))) := by
        rw [← seq_add_two, show k - 2 * (r + 1) + 2 = k - 2 * r by omega, hprev]
        conv_lhs => rw [show t - r = (t - (r + 1)) + 1 by omega]
        exact iterate_succ_apply' (e n a s) _ _
      exact e_eq_of_emod_ne n a s hn hs1 hsn heq (ht_min (t - (r + 1)) (by omega))
  have h0 := hback t le_rfl
  simp only [Nat.sub_self] at h0
  have hpre : seq n a s (x', z') (k - 2 * t) = e n a s (seq n a s (x', z') (k - 2 * t - 2)) := by
    rw [← seq_add_two, show k - 2 * t - 2 + 2 = k - 2 * t by omega]
  rw [hpre] at h0
  exact e_ne_s_add_a_mod n a s hn hs1 hsn _ (congr_arg (· % (n : ℤ)) h0)

/-- Putting everything together: `dominant n a s = finitistic n a s`. -/
private lemma main_eq (ha : 2 ≤ a) : dominant n a s = finitistic n a s := by
  classical
  have hex_w := exists_w_hit n a s hn hs1 hsn
  let t := Nat.find hex_w
  have ht_spec : w n a s t % (n : ℤ) = 0 ∨ w n a s t % (n : ℤ) = (n : ℤ) - 1 := Nat.find_spec hex_w
  have ht_min : ∀ j < t, w n a s j % (n : ℤ) ≠ 0 ∧ w n a s j % (n : ℤ) ≠ (n : ℤ) - 1 := by
    intro j hj
    have := Nat.find_min hex_w hj
    push_neg at this
    exact this
  have hsmod : (s : ℤ) % (n : ℤ) = (s : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  rcases ht_spec with ht0 | htnm1
  · -- Case 1: w t % n = 0, so dominant = finitistic = 2 * t + 1
    have hu_even_ne : ∀ k : ℕ, 1 ≤ k → k ≤ t → u n a s (2 * k) % (n : ℤ) ≠ 0 := by
      intro k hk1 hkt
      by_cases hex_s : ∃ j < k - 1, w n a s j % (n : ℤ) = (s : ℤ) - 1
      · let j₀ := Nat.find hex_s
        have hj₀_lt : j₀ < k - 1 := (Nat.find_spec hex_s).1
        have hj₀_eq : w n a s j₀ % (n : ℤ) = (s : ℤ) - 1 := (Nat.find_spec hex_s).2
        have hj₀_min : ∀ j < j₀, w n a s j % (n : ℤ) ≠ (s : ℤ) - 1 := fun j hj => by
          by_contra h; exact Nat.find_min hex_s hj ⟨by omega, h⟩
        have hgap := u_gap_one_of_no_s n a s hn hs1 hsn (t := j₀)
          (fun j hj => ht_min j (by omega)) hj₀_min
        have hu_mod_s : u n a s (2 * (j₀ + 1)) % (n : ℤ) = (s : ℤ) % (n : ℤ) := by
          rw [show 2 * (j₀ + 1) = 2 * j₀ + 2 by omega, hgap j₀ le_rfl, u_odd,
              add_one_emod_ne n s hn hs1 hsn _ (by omega), hj₀_eq, sub_add_cancel, hsmod]
        have hper : ∀ m : ℕ, u n a s (2 * m) % (n : ℤ) = u n a s (2 * (m % (j₀ + 1))) % (n : ℤ) := by
          intro m
          have hsub : (u n a s (2 * (j₀ + 1)) - (s : ℤ)) % (n : ℤ) = 0 := by
            rw [Int.sub_emod, hu_mod_s, sub_self, Int.zero_emod]
          obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsub
          have he_s : ((e n a s)^[j₀ + 1]) (s : ℤ) = (s : ℤ) + q * (n : ℤ) := by
            have := u_even n a s (j₀ + 1); linarith
          have hdiv : m = (m / (j₀ + 1)) * (j₀ + 1) + m % (j₀ + 1) := by
            rw [mul_comm]; exact (Nat.div_add_mod m (j₀ + 1)).symm
          rw [u_even, u_even]
          conv_lhs => rw [hdiv]
          generalize m / (j₀ + 1) = p
          induction p with
          | zero => simp
          | succ p ihp =>
            rw [show (p + 1) * (j₀ + 1) + m % (j₀ + 1) = (p * (j₀ + 1) + m % (j₀ + 1)) + (j₀ + 1) by ring,
                iterate_add_apply, he_s, e_iter_add_mul_n, Int.add_mul_emod_self_right, ihp]
        rw [hper k]
        have hrem : k % (j₀ + 1) < j₀ + 1 := Nat.mod_lt k (by omega)
        cases hrc : k % (j₀ + 1) with
        | zero =>
          simp only [mul_zero, seq_zero]
          rw [hsmod]; omega
        | succ r =>
          rw [show 2 * (r + 1) = 2 * r + 2 by omega, hgap r (by omega), u_odd]
          have hwr := ht_min r (by omega)
          intro h0
          exact hwr.2 ((add_one_emod_zero_iff n s hn hs1 hsn _).mp h0)
      · push_neg at hex_s
        have hgap := u_gap_one_of_no_s n a s hn hs1 hsn (t := k - 1)
          (fun j hj => ht_min j (by omega)) hex_s
        rw [show 2 * k = 2 * (k - 1) + 2 by omega, hgap (k - 1) le_rfl, u_odd]
        have hwk := ht_min (k - 1) (by omega)
        intro h0
        exact hwk.2 ((add_one_emod_zero_iff n s hn hs1 hsn _).mp h0)
    have hdom_eq : dominant n a s = ((2 * t + 1 : ℕ) : ENat) := by
      apply le_antisymm
      · exact sInf_le ⟨2 * t + 1, rfl, by omega, by change u n a s (2 * t + 1) % (n : ℤ) = 0; rw [u_odd]; exact ht0⟩
      · apply le_sInf
        rintro d ⟨i, rfl, hi1, hmod⟩
        have hle : 2 * t + 1 ≤ i := by
          by_contra hlt
          rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact hu_even_ne k (by omega) (by omega) (by
              change u n a s (k + k) % (n : ℤ) = 0 at hmod
              rwa [show k + k = 2 * k by omega] at hmod)
          · exact (ht_min k (by omega)).1 (by
              change u n a s (2 * k + 1) % (n : ℤ) = 0 at hmod
              rwa [u_odd] at hmod)
        exact_mod_cast hle
    have hfin_le : finitistic n a s ≤ ((2 * t + 1 : ℕ) : ENat) := by
      apply sSup_le
      rintro d ⟨i, x, z, rfl, hxz, hze, hproj, hno⟩
      cases i with
      | zero => exact_mod_cast Nat.zero_le (2 * t + 1)
      | succ i' =>
        have hchar := proj_char n a s hn hs1 hsn hxz hze (by omega) hproj hno
        have hle := le_two_mul_add_one_of_hit_wt n a s hn hs1 hsn ht_min (hchar.2.trans ht0.symm)
        exact_mod_cast hle
    have hstep_pre : ∀ y : ℤ, (∀ r ≤ t, y % (n : ℤ) ≠ w n a s r % (n : ℤ)) →
        ∃ y' : ℤ, e n a s y' = y ∧ ∀ r ≤ t, y' % (n : ℤ) ≠ w n a s r % (n : ℤ) := by
      intro y hy
      obtain ⟨y₁, hy₁⟩ := e_surj_compl n a s hn hs1 hsn y (by simpa [w] using hy 0 (Nat.zero_le t))
      by_cases hhit : ∃ r ≤ t, y₁ % (n : ℤ) = w n a s r % (n : ℤ)
      · obtain ⟨r, hrt, hreq⟩ := hhit
        by_cases hrt_eq : r = t
        · subst hrt_eq
          refine ⟨y₁ - 1, ?_, ?_⟩
          · have h1 : e n a s (y₁ - 1) = e n a s y₁ := by
              rw [show y₁ = (y₁ - 1) + 1 by ring, e_succ n a s hn hs1 hsn]
              have : ((y₁ - 1) + 1) % (n : ℤ) = 0 := by rw [sub_add_cancel, hreq, ht0]
              rw [if_pos this, add_zero]; congr 1; ring
            rw [h1, hy₁]
          · intro r' hr' heq'
            have hnm1 : (y₁ - 1) % (n : ℤ) = (n : ℤ) - 1 :=
              sub_one_emod_of_zero n s hn hs1 hsn y₁ (hreq.trans ht0)
            rw [hnm1] at heq'
            by_cases hr't : r' = t
            · rw [hr't, ht0] at heq'; omega
            · exact (ht_min r' (by omega)).2 heq'.symm
        · exfalso
          have hmod_e : y % (n : ℤ) = w n a s (r + 1) % (n : ℤ) := by
            rw [← hy₁, show w n a s (r + 1) = e n a s (w n a s r) from iterate_succ_apply' (e n a s) _ _]
            exact e_emod n a s y₁ (w n a s r) hreq
          exact hy (r + 1) (by omega) hmod_e
      · push_neg at hhit
        exact ⟨y₁, hy₁, hhit⟩
    have hex_x : ∃ x : ℤ, ((e n a s)^[t]) x = w n a s t - 1 ∧
        ∀ k ≤ t, (((e n a s)^[k]) x) % (n : ℤ) ≠ 0 := by
      have hgen : ∀ d ≤ t, ∃ y : ℤ, ((e n a s)^[d]) y = w n a s t - 1 ∧
          ∀ k ≤ d, ∀ r ≤ t, (((e n a s)^[k]) y) % (n : ℤ) ≠ w n a s r % (n : ℤ) := by
        intro d hd
        induction d with
        | zero =>
          refine ⟨w n a s t - 1, rfl, fun k hk r hr heq => ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [iterate_zero_apply] at heq
          have hnm1 : (w n a s t - 1) % (n : ℤ) = (n : ℤ) - 1 :=
            sub_one_emod_of_zero n s hn hs1 hsn _ ht0
          rw [hnm1] at heq
          by_cases hrt : r = t
          · rw [hrt, ht0] at heq; omega
          · exact (ht_min r (by omega)).2 heq.symm
        | succ d ihd =>
          obtain ⟨y, hy_eq, hy_not⟩ := ihd (by omega)
          obtain ⟨y', hy'_eq, hy'_not⟩ := hstep_pre y (hy_not 0 (Nat.zero_le d))
          refine ⟨y', ?_, ?_⟩
          · rw [iterate_succ_apply, hy'_eq, hy_eq]
          · intro k hk r hr
            cases k with
            | zero => exact hy'_not r hr
            | succ k' =>
              rw [iterate_succ_apply, hy'_eq]
              exact hy_not k' (by omega) r hr
      obtain ⟨x, hx_eq, hx_not⟩ := hgen t le_rfl
      exact ⟨x, hx_eq, fun k hk h0 => hx_not k hk t le_rfl (h0.trans ht0.symm)⟩
    obtain ⟨x, hx_eq, hx_ne0⟩ := hex_x
    let z : ℤ := (s : ℤ) + (a : ℤ)
    have hxz : x < z := by
      by_contra hle
      push_neg at hle
      have := e_iter_mono n a s hn hs1 hsn t hle
      rw [hx_eq] at this
      change w n a s t ≤ w n a s t - 1 at this
      omega
    have hze : z < e n a s x := by
      by_contra hle
      push_neg at hle
      have := e_iter_mono n a s hn hs1 hsn t hle
      rw [← iterate_succ_apply (e n a s) t x, iterate_succ_apply' (e n a s) t x, hx_eq] at this
      change e n a s (w n a s t - 1) ≤ w n a s t at this
      simp only [e, endpoint] at this
      split_ifs at this <;> omega
    have hproj_t : projectiveAt n a s (x, z) (2 * t + 1) := by
      rw [projectiveAt_iff, show 2 * t + 1 + 1 = 2 * t + 2 by omega, seq_add_two,
          seq_even, seq_odd, hx_eq]
      change e n a s (w n a s t - 1) = e n a s (w n a s t)
      rw [show w n a s t = (w n a s t - 1) + 1 by ring, e_succ n a s hn hs1 hsn]
      have : ((w n a s t - 1) + 1) % (n : ℤ) = 0 := by rw [sub_add_cancel]; exact ht0
      rw [if_pos this, add_zero]; congr 1; ring
    have hno_t' : ∀ j < 2 * t + 1, ¬ projectiveAt n a s (x, z) j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ihj =>
        intro hj hproj
        cases j with
        | zero =>
          rw [projectiveAt_iff, seq_zero, seq_one] at hproj
          exact ne_of_lt hze hproj
        | succ j' =>
          have hchar := proj_char n a s hn hs1 hsn hxz (le_of_lt hze) (by omega) hproj
            (fun l hl => ihj l hl (by omega))
          rcases Nat.even_or_odd (j' + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [show j' + 1 = 2 * k by omega, seq_even] at hchar
            exact hx_ne0 k (by omega) hchar.2
          · rw [hk, seq_odd] at hchar
            exact (ht_min k (by omega)).1 hchar.2
    have hfin_ge : ((2 * t + 1 : ℕ) : ENat) ≤ finitistic n a s :=
      le_sSup ⟨2 * t + 1, x, z, rfl, hxz, le_of_lt hze, hproj_t, hno_t'⟩
    rw [hdom_eq]
    exact le_antisymm hfin_ge hfin_le
  · -- Case 2: w t % n = n - 1, so dominant = finitistic = 2 * t + 2
    have hno_s := no_s_pred_before_n_pred n a s hn hs1 hsn htnm1 ht_min
    have hgap := u_gap_one_of_no_s n a s hn hs1 hsn ht_min hno_s
    have hdom_hit : u n a s (2 * t + 2) % (n : ℤ) = 0 := by
      rw [hgap t le_rfl, u_odd, add_one_emod_zero_iff n s hn hs1 hsn]
      exact htnm1
    have hdom_min : ∀ j : ℕ, 1 ≤ j → j < 2 * t + 2 → u n a s j % (n : ℤ) ≠ 0 := by
      intro j hj1 hjlt
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk1 : 1 ≤ k := by omega
        have hklt : k - 1 < t := by omega
        rw [show k + k = 2 * (k - 1) + 2 by omega, hgap (k - 1) (by omega), u_odd]
        intro h0
        exact (ht_min (k - 1) hklt).2 ((add_one_emod_zero_iff n s hn hs1 hsn _).mp h0)
      · rw [u_odd]
        by_cases hkt : k = t
        · rw [hkt, htnm1]; omega
        · exact (ht_min k (by omega)).1
    have hdom_eq : dominant n a s = ((2 * t + 2 : ℕ) : ENat) := by
      apply le_antisymm
      · exact sInf_le ⟨2 * t + 2, rfl, by omega, hdom_hit⟩
      · apply le_sInf
        rintro d ⟨i, rfl, hi1, hmod⟩
        have hle : 2 * t + 2 ≤ i := by
          by_contra hlt
          exact hdom_min i hi1 (by omega) hmod
        exact_mod_cast hle
    have hfin_le : finitistic n a s ≤ ((2 * t + 2 : ℕ) : ENat) := by
      apply sSup_le
      rintro d ⟨i, x, z, rfl, hxz, hze, hproj, hno⟩
      cases i with
      | zero => exact_mod_cast Nat.zero_le (2 * t + 2)
      | succ i' =>
        have hchar := proj_char n a s hn hs1 hsn hxz hze (by omega) hproj hno
        have hmod_prev : seq n a s (x, z) i' % (n : ℤ) = w n a s t % (n : ℤ) := by
          rw [htnm1]
          have h1 : seq n a s (x, z) i' = seq n a s (x, z) (i' + 1) - 1 := by
            have := hchar.1; simp only [Nat.add_sub_cancel] at this; omega
          rw [h1]
          exact sub_one_emod_of_zero n s hn hs1 hsn _ hchar.2
        have hle := le_two_mul_add_one_of_hit_wt n a s hn hs1 hsn ht_min hmod_prev
        exact_mod_cast (by omega : i' + 1 ≤ 2 * t + 2)
    have hxz : (s : ℤ) < (s : ℤ) + (a : ℤ) := by omega
    have hze : (s : ℤ) + (a : ℤ) < e n a s (s : ℤ) := by
      simp only [e, endpoint, hsmod, if_neg (by omega : ¬ (s : ℤ) < (s : ℤ))]
      omega
    have hproj_u : projectiveAt n a s ((s : ℤ), (s : ℤ) + (a : ℤ)) (2 * t + 2) := by
      rw [projectiveAt_iff, show 2 * t + 2 + 1 = (2 * t + 1) + 2 by omega, seq_add_two]
      change e n a s (u n a s (2 * t + 1)) = e n a s (u n a s (2 * t + 2))
      rw [hgap t le_rfl, e_succ n a s hn hs1 hsn,
          if_pos (by rw [← hgap t le_rfl]; exact hdom_hit), add_zero]
    have hno_u : ∀ j < 2 * t + 2, ¬ projectiveAt n a s ((s : ℤ), (s : ℤ) + (a : ℤ)) j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ihj =>
        intro hj hproj
        cases j with
        | zero =>
          rw [projectiveAt_iff, seq_zero, seq_one] at hproj
          exact ne_of_lt hze hproj
        | succ j' =>
          have hchar := proj_char n a s hn hs1 hsn hxz (le_of_lt hze) (by omega) hproj
            (fun l hl => ihj l hl (by omega))
          exact hdom_min (j' + 1) (by omega) hj hchar.2
    have hfin_ge : ((2 * t + 2 : ℕ) : ENat) ≤ finitistic n a s :=
      le_sSup ⟨2 * t + 2, (s : ℤ), (s : ℤ) + (a : ℤ), rfl, hxz, le_of_lt hze, hproj_u, hno_u⟩
    rw [hdom_eq]
    exact le_antisymm hfin_ge hfin_le

end

end OMA_mo_266678_Proof

theorem OMA.solution : type_of% @OMA.S_mo_266678.main :=
  fun n a s hn ha hs1 hsn => OMA_mo_266678_Proof.main_eq n a s hn hs1 hsn ha
