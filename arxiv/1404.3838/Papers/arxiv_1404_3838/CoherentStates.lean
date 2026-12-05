module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dehghani, B. Mojaveri, "Generalized
   $su(2)$ coherent states for the Landau levels and their nonclassical properties",
   arXiv:1404.3838 (v1), https://arxiv.org/abs/1404.3838, DOI:
   https://doi.org/10.1140/epjd/e2013-40550-2. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_3838.Defs

/-!
# Generalized `su(2)` Coherent States for Landau Levels (`arXiv:1404.3838v1`)

This module formalizes the algebraic construction, overlap identities, and `f`-deformed truncated
interpretation of the generalized `su(2)` coherent states `|z⟩ᵣ` on the `(n + 1)`-dimensional
Landau level subspace `ℋₙ`:
* Positivity, Pochhammer product formula, and `₁F_{2r-2}` hypergeometric representation of the
  normalization factor `Mᵣ(|z|)` (Eqs. 13–14).
* Raising-operator series expansion of `|z⟩ᵣ` via `(K₊)^k |n, -n⟩`, reduction to standard `su(2)`
  coherent states at `r = 1` (including the Perelomov `tanh |z|` parameterization), and a
  counterexample to the off-by-one parameter list in the unexpanded Eq. (12).
* Inner product (overlapping) formulas for equal and distinct deformation parameters `r₁, r₂`,
  unit normalization `‖|z⟩ᵣ‖ = 1`, cross-`r` and restricted same-`r` non-orthogonality, and an
  antipodal orthogonality witness at `n = r = 1` (Eqs. 15a–b).
* `f`-deformed operator commutation relations (Eqs. 20a–b) and equivalence with `f`-deformed
  truncated Schwinger `su(2)` coherent states (Eqs. 19–21).
-/

namespace Papers.arxiv_1404_3838

open scoped InnerProductSpace ComplexConjugate
open RepresentationTheory.SU2.SchwingerBoson

noncomputable section

public section

/-! ### 1. Basic Properties and Hypergeometric Representation of `Mᵣ(|z|)` -/

/-- Positivity of the Pochhammer Gamma-ratio product for `1 ≤ n` and `1 ≤ r`. -/
theorem pochhammerRatio_pos {n r : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) (k : ℕ) :
    0 < pochhammerRatio n r k := by
  rw [pochhammerRatio_def]
  refine Finset.prod_pos fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  refine div_pos (Real.Gamma_pos_of_pos ?_) (Real.Gamma_pos_of_pos ?_) <;>
    exact Nat.cast_pos.mpr (by omega)

/-- Positivity of the series coefficients `c_{n,r,k}` for `k ≤ n`, `1 ≤ n`, and `1 ≤ r`. -/
theorem genCoherentCoeff_pos {n r k : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (_hk : k ≤ n) :
    0 < genCoherentCoeff n r k := by
  rw [genCoherentCoeff_def]
  refine mul_pos (pochhammerRatio_pos hn hr k) (Real.sqrt_pos.mpr (div_pos ?_ ?_))
  · exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  · exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

private lemma gamma_div_gamma_add_eq_inv_ascPochhammer {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Real.Gamma (m : ℝ) / Real.Gamma ((m + k : ℕ) : ℝ) =
      ((ascPochhammer ℝ k).eval (m : ℝ))⁻¹ := by
  have hmul : (ascPochhammer ℝ k).eval (m : ℝ) * (((m - 1).factorial : ℕ) : ℝ) =
      (((m + k - 1).factorial : ℕ) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih,
        show (m : ℝ) + (k : ℝ) = (((m + k - 1 + 1 : ℕ) : ℝ)) by
          have : m + k - 1 + 1 = m + k := by omega
          rw [this]; push_cast; ring,
        ← Nat.cast_mul, mul_comm ((m + k - 1).factorial), ← Nat.factorial_succ,
        show m + (k + 1) - 1 = m + k - 1 + 1 by omega]
  have hpoch_pos : 0 < (ascPochhammer ℝ k).eval (m : ℝ) := by
    have h1 : 0 < (((m - 1).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : 0 < (((m + k - 1).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    nlinarith
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; ring
  have hmk_eq : ((m + k : ℕ) : ℝ) = ((m + k - 1 : ℕ) : ℝ) + 1 := by
    have : m + k = (m + k - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; ring
  have hgam1 : Real.Gamma (m : ℝ) = (((m - 1).factorial : ℕ) : ℝ) := by
    rw [hm_eq, Real.Gamma_nat_eq_factorial]
  have hgam2 : Real.Gamma ((m + k : ℕ) : ℝ) = (((m + k - 1).factorial : ℕ) : ℝ) := by
    rw [hmk_eq, Real.Gamma_nat_eq_factorial]
  rw [hgam1, hgam2, ← hmul]
  field_simp [hpoch_pos.ne']

/-- Expresses `pochhammerRatio n r k` as the inverse product of ascending Pochhammer symbols. -/
theorem pochhammerRatio_eq_inv_prod_ascPochhammer {n r : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) (k : ℕ) :
    pochhammerRatio n r k =
      (∏ l ∈ Finset.Icc 1 (r - 1), (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ))⁻¹ := by
  rw [pochhammerRatio_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hm : 1 ≤ n + l - 1 := by omega
  have hadd : n + l - 1 + k = n + k + l - 1 := by omega
  simpa [hadd] using gamma_div_gamma_add_eq_inv_ascPochhammer hm k

@[simp]
theorem pochhammerRatio_zero {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : pochhammerRatio n r 0 = 1 := by
  rw [pochhammerRatio_def]
  refine Finset.prod_eq_one fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  rw [add_zero, div_self (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne']

@[simp]
theorem genCoherentCoeff_zero {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : genCoherentCoeff n r 0 = 1 := by
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  simp [genCoherentCoeff_def, pochhammerRatio_zero hn r, div_self hpos.ne']

/-- Value of the normalization function at the origin: `Mᵣ(0) = 1`. -/
theorem normConstM_zero {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : normConstM n r 0 = 1 := by
  rw [normConstM_def, Finset.sum_eq_single 0]
  · simp [hn]
  · intro k _ hk; simp [zero_pow hk]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- Positivity of `Mᵣ(x)` for `x ≥ 0`, `1 ≤ n`, and `1 ≤ r`. -/
theorem normConstM_pos {n r : ℕ} (hn : 1 ≤ n) (_hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    0 < normConstM n r x := by
  rw [normConstM_def]
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum (f := fun k ↦ (genCoherentCoeff n r k) ^ 2 * x ^ k)
    (fun k _ ↦ by positivity) h0_mem
  simp only [genCoherentCoeff_zero hn, one_pow, pow_zero, mul_one] at hle
  linarith

private lemma ascPochhammer_neg_nat_mul_factorial {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) * (((n - k).factorial : ℕ) : ℝ) =
      (-1 : ℝ) ^ k * (n.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hcast : -(n : ℝ) + (k : ℝ) = -((((n - (k + 1)) + 1 : ℕ) : ℝ)) := by
      have h1 : ((n - (k + 1) + 1 : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by
        exact_mod_cast (show n - (k + 1) + 1 + k = n by omega)
      linarith
    rw [ascPochhammer_succ_eval, hcast]
    calc
      (ascPochhammer ℝ k).eval (-(n : ℝ)) * (-(((n - (k + 1) + 1 : ℕ) : ℝ))) *
          (((n - (k + 1)).factorial : ℕ) : ℝ)
        = (-1 : ℝ) * ((ascPochhammer ℝ k).eval (-(n : ℝ)) *
            ((((n - (k + 1) + 1 : ℕ) : ℝ) * (((n - (k + 1)).factorial : ℕ) : ℝ)))) := by ring
      _ = (-1 : ℝ) * ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (((n - k).factorial : ℕ) : ℝ)) := by
            rw [← Nat.cast_mul, ← Nat.factorial_succ, ← hsub]
      _ = (-1 : ℝ) * ((-1 : ℝ) ^ k * (n.factorial : ℝ)) := by rw [ih hkn]
      _ = (-1 : ℝ) ^ (k + 1) * (n.factorial : ℝ) := by rw [pow_succ]; ring

private lemma prod_range_two_mul_div_two {α : Type*} [CommMonoid α] (g : ℕ → α) (m : ℕ) :
    (∏ j ∈ Finset.range (2 * m), g (j / 2)) = (∏ s ∈ Finset.range m, g s) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, mul_pow, sq, sq]
    ac_rfl

private lemma prod_range_eq_prod_Icc_one {α : Type*} [CommMonoid α] (g : ℕ → α) (m : ℕ) :
    (∏ s ∈ Finset.range m, g (s + 1)) = ∏ l ∈ Finset.Icc 1 m, g l := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.prod_range_succ, hIcc, Finset.prod_insert (by simp), ih, mul_comm]

private lemma prod_lowerParamsM_ascPochhammer (n r k : ℕ) :
    (∏ j : Fin (2 * (r - 1)), (ascPochhammer ℝ k).eval (lowerParamsM n r j)) =
      (∏ l ∈ Finset.Icc 1 (r - 1), (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ)) ^ 2 := by
  have h1 : (∏ j : Fin (2 * (r - 1)), (ascPochhammer ℝ k).eval (lowerParamsM n r j)) =
      ∏ j ∈ Finset.range (2 * (r - 1)), (ascPochhammer ℝ k).eval ((n + j / 2 : ℕ) : ℝ) := by
    simp_rw [lowerParamsM_def]
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (ascPochhammer ℝ k).eval ((n + j / 2 : ℕ) : ℝ))]
  rw [h1, prod_range_two_mul_div_two (fun s ↦ (ascPochhammer ℝ k).eval ((n + s : ℕ) : ℝ)),
    ← prod_range_eq_prod_Icc_one (fun l ↦ (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ))]
  congr 1

private lemma ascPochhammer_neg_nat_mul_neg_one_pow {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) * (-1 : ℝ) ^ k =
      (n.factorial : ℝ) / (((n - k).factorial : ℕ) : ℝ) := by
  have hnk_ne : (((n - k).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hnk_ne]
  calc (ascPochhammer ℝ k).eval (-(n : ℝ)) * (-1 : ℝ) ^ k * (((n - k).factorial : ℕ) : ℝ)
      = ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (((n - k).factorial : ℕ) : ℝ)) *
          (-1 : ℝ) ^ k := by ring
    _ = (-1 : ℝ) ^ k * (n.factorial : ℝ) * (-1 : ℝ) ^ k := by
          rw [ascPochhammer_neg_nat_mul_factorial hk]
    _ = (n.factorial : ℝ) * ((-1 : ℝ) * (-1 : ℝ)) ^ k := by rw [mul_pow]; ring
    _ = (n.factorial : ℝ) := by ring

private lemma genCoherentCoeff_sq_eq_generalizedCoeff {n r k : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hk : k ≤ n) :
    (genCoherentCoeff n r k) ^ 2 =
      Hypergeometric.generalizedCoeff ![-(n : ℝ)] (lowerParamsM n r) (-1) k := by
  have hnk_ne : (((n - k).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [genCoherentCoeff_def, mul_pow, Real.sq_sqrt (by positivity),
    pochhammerRatio_eq_inv_prod_ascPochhammer hn hr k, inv_pow,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Matrix.cons_val_zero,
    prod_lowerParamsM_ascPochhammer, ascPochhammer_neg_nat_mul_neg_one_pow hk]
  push_cast; field_simp [hnk_ne, hk_ne]

/-- Hypergeometric representation `Mᵣ(x) = ₁F_{2r-2}([-n]; [n, n, ..., n+r-2, n+r-2]; -x)`. -/
theorem normConstM_eq_generalizedHypergeometric {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (x : ℝ) :
    normConstM n r x = Hypergeometric.generalized ![-(n : ℝ)] (lowerParamsM n r) (-x) := by
  have hterm : Hypergeometric.terminatingGeneralized n ![-(n : ℝ)] (lowerParamsM n r) (-x) =
      Hypergeometric.generalized ![-(n : ℝ)] (lowerParamsM n r) (-x) :=
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (lowerParamsM n r) (-x) rfl
  rw [← hterm, Hypergeometric.terminatingGeneralized_def, normConstM_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [genCoherentCoeff_sq_eq_generalizedCoeff hn hr hkn,
    Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    show (-x : ℝ) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow, neg_one_mul]]
  ring

/-! ### 2. Raising-Operator Construction, `r = 1` Reduction, and Eq. (12) Discrepancy -/

/-- Raising-operator expansion of `|z⟩ᵣ` in terms of `(K₊)^k |n, -n⟩`. -/
theorem genSu2CoherentState_eq_hypergeometric_genPlus {n r : ℕ} (_hn : 1 ≤ n) (_hr : 1 ≤ r)
    (z : ℂ) :
    genSu2CoherentState n r z =
      (((normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        ∑ k ∈ Finset.range (n + 1),
          ((((pochhammerRatio n r k / (k.factorial : ℝ)) : ℝ) : ℂ) * z ^ k) •
            ((genPlus n ^ k) (landauKet n ⟨0, Nat.succ_pos n⟩)) := by
  rw [genSu2CoherentState_def]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  rw [genPlus_def, landauKet_def, schwingerPlus_pow_fockKet_zero n k.1 hkn, ← landauKet_def,
    smul_smul]
  have hk_ne : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
  have hcast : (((n.factorial * k.1.factorial : ℕ) : ℝ) / (((n - k.1).factorial : ℕ) : ℝ)) =
      ((n.factorial : ℝ) / (((n - k.1).factorial * k.1.factorial : ℕ) : ℝ)) *
        (k.1.factorial : ℝ) ^ 2 := by push_cast; field_simp [hk_ne]
  rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _), genCoherentCoeff_def,
    mul_right_comm _ (z ^ k.1), ← Complex.ofReal_mul]
  congr 2; exact congrArg Complex.ofReal (by push_cast; field_simp [hk_ne])

/-- Literal printed Eq. (12) includes an extra `l = r` factor `Γ(n + r - 1) / Γ(n + k + r - 1)`
in the Pochhammer product, yielding `1 / 6` instead of `1 / 2` at `(n, r, k) = (2, 2, 1)` and
producing a state distinct from `genSu2CoherentState 2 2 1`. -/
theorem erratum_eq12_off_by_one :
    (∏ l ∈ Finset.Icc 1 2,
      Real.Gamma ((2 + l - 1 : ℕ) : ℝ) / Real.Gamma ((2 + 1 + l - 1 : ℕ) : ℝ)) = 1 / 6 ∧
    pochhammerRatio 2 2 1 = 1 / 2 ∧
    let literalPoch : ℕ → ℝ := fun k ↦
      ∏ l ∈ Finset.Icc 1 2,
        Real.Gamma ((2 + l - 1 : ℕ) : ℝ) / Real.Gamma ((2 + k + l - 1 : ℕ) : ℝ)
    let literalCoeff : ℕ → ℝ := fun k ↦
      literalPoch k *
        Real.sqrt (((2 : ℕ).factorial : ℝ) / (((2 - k).factorial * k.factorial : ℕ) : ℝ))
    let literalNorm : ℝ := ∑ k ∈ Finset.range 3, (literalCoeff k) ^ 2
    let literalState : LandauSubspace 2 :=
      (((literalNorm ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
        ∑ k : Fin 3, ((literalCoeff k.1 : ℝ) : ℂ) • landauKet 2 k
    literalState ≠ genSu2CoherentState 2 2 1 := by
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hg3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hg4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hlit1 : (∏ l ∈ Finset.Icc 1 2,
      Real.Gamma ((2 + l - 1 : ℕ) : ℝ) / Real.Gamma ((2 + 1 + l - 1 : ℕ) : ℝ)) = 1 / 6 := by
    rw [hIcc12, Finset.prod_pair (by decide)]; norm_num [hg2, hg3, hg4]
  have hrep1 : pochhammerRatio 2 2 1 = 1 / 2 := by
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
    simp only [pochhammerRatio_def, hIcc, Finset.prod_singleton]; norm_num [hg2, hg3]
  refine ⟨hlit1, hrep1, ?_⟩
  dsimp only; intro hEq
  have h0 := congrArg (fun v : LandauSubspace 2 ↦ v 0) hEq
  have h1 := congrArg (fun v : LandauSubspace 2 ↦ v 1) hEq
  simp only [Fin.sum_univ_three, PiLp.smul_apply, PiLp.add_apply, genSu2CoherentState_apply,
    landauKet_def, fockKet_apply, one_pow, mul_one, smul_eq_mul, hIcc12, Finset.prod_pair
      (by decide : (1 : ℕ) ≠ 2)] at h0 h1
  norm_num [Fin.ext_iff, hg2, hg3, genCoherentCoeff_zero (by decide : 1 ≤ 2) 2] at h0 h1
  have hrep1_c : genCoherentCoeff 2 2 1 = (1 / 2) * Real.sqrt 2 := by
    rw [genCoherentCoeff_def, hrep1]; norm_num
  rw [hrep1_c, h0] at h1
  have hM_pos : 0 < ∑ x ∈ Finset.range 3, genCoherentCoeff 2 2 x ^ 2 := by
    simpa [normConstM_def] using normConstM_pos (n := 2) (r :=
      2) (by decide) (by decide) (sq_nonneg 1)
  have hpre_ne : (((∑ x ∈ Finset.range 3, genCoherentCoeff 2 2 x ^ 2) ^
      (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hM_pos _).ne'
  have h1_re := congrArg Complex.re (mul_left_cancel₀ hpre_ne h1)
  have h16 : ((1 / 6 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)).re = 1 / 6 * Real.sqrt 2 := by simp
  rw [h16, Complex.ofReal_re] at h1_re
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- At `r = 1`, `genSu2CoherentState n 1 z` coincides with the standard `su(2)` coherent state. -/
theorem genSu2CoherentState_r_one_eq_su2CoherentState (n : ℕ) (z : ℂ) :
    genSu2CoherentState n 1 z = su2CoherentState n z := by
  have hpoch1 (k : ℕ) : pochhammerRatio n 1 k = 1 := by simp [pochhammerRatio_def]
  have hcoeff1 {k : ℕ} (hk : k ≤ n) :
      genCoherentCoeff n 1 k = Real.sqrt (n.choose k : ℝ) := by
    rw [genCoherentCoeff_def, hpoch1, one_mul, Nat.choose_eq_factorial_div_factorial hk,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hk)
        (Nat.cast_ne_zero.mpr
          (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))]
    push_cast; rw [mul_comm ((n - k).factorial : ℝ)]
  have hnorm1 (x : ℝ) : normConstM n 1 x = (1 + x) ^ n := by
    rw [normConstM_def, add_comm 1 x, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hcoeff1 hkn, Real.sq_sqrt (Nat.cast_nonneg _), one_pow, mul_one, mul_comm]
  ext j
  rw [genSu2CoherentState_apply, su2CoherentState_apply, hnorm1, hcoeff1 (Nat.lt_succ_iff.mp j.2)]
  have h1z : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h1z.le]
  congr 2; congr 1; ring

/-- Substituting `z ↦ (tanh |z| / |z|) z` at `r = 1` yields the Perelomov `su(2)` coherent state. -/
theorem genSu2CoherentState_r_one_tanh (n : ℕ) {z : ℂ} (_hz : z ≠ 0) :
    genSu2CoherentState n 1 (((Real.tanh ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) =
      su2CoherentState n (((Real.tanh ‖z‖ / ‖z‖ : ℝ) : ℂ) * z) :=
  genSu2CoherentState_r_one_eq_su2CoherentState n _

/-! ### 3. Overlapping Formulas, Unit Normalization, and Non-Orthogonality -/

/-- Lower parameter tuple of length `r₁ + r₂ - 2` for the overlap `_{r₁}⟨z|z⟩_{r₂}`. -/
def lowerParamsOverlap (n r₁ r₂ : ℕ) : Fin (r₁ + r₂ - 2) → ℝ :=
  fun i ↦ if i.1 < r₁ - 1 then ((n + i.1 : ℕ) : ℝ) else ((n + (i.1 - (r₁ - 1)) : ℕ) : ℝ)

theorem lowerParamsOverlap_def (n r₁ r₂ : ℕ) (i : Fin (r₁ + r₂ - 2)) :
    lowerParamsOverlap n r₁ r₂ i =
      if i.1 < r₁ - 1 then ((n + i.1 : ℕ) : ℝ) else ((n + (i.1 - (r₁ - 1)) : ℕ) : ℝ) := by rfl

private lemma prod_lowerParamsOverlap_ascPochhammer {n r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (k : ℕ) :
    (∏ j : Fin (r₁ + r₂ - 2), (ascPochhammer ℝ k).eval (lowerParamsOverlap n r₁ r₂ j)) =
      (∏ l ∈ Finset.Icc 1 (r₁ - 1), (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ)) *
        (∏ l ∈ Finset.Icc 1 (r₂ - 1), (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ)) := by
  have hlen : (r₁ - 1) + (r₂ - 1) = r₁ + r₂ - 2 := by omega
  let g : ℕ → ℝ := fun m ↦ (ascPochhammer ℝ k).eval (m : ℝ)
  have h1 : (∏ j : Fin (r₁ + r₂ - 2), (ascPochhammer ℝ k).eval (lowerParamsOverlap n r₁ r₂ j)) =
      ∏ j ∈ Finset.range ((r₁ - 1) + (r₂ - 1)),
        g (if j < r₁ - 1 then n + j else n + (j - (r₁ - 1))) := by
    rw [hlen, ← Fin.prod_univ_eq_prod_range
      (fun j ↦ g (if j < r₁ - 1 then n + j else n + (j - (r₁ - 1))))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [lowerParamsOverlap_def]; dsimp only [g]; split_ifs <;> rfl
  rw [h1, Finset.prod_range_add]
  congr 1
  · rw [← prod_range_eq_prod_Icc_one (fun l ↦ (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ))]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hs) h]
    simp [g]
  · rw [← prod_range_eq_prod_Icc_one (fun l ↦ (ascPochhammer ℝ k).eval ((n + l - 1 : ℕ) : ℝ))]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hnot : ¬ ((r₁ - 1) + s < r₁ - 1) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    simp [g]

private lemma genSu2CoherentState_pref_mul {n r₁ r₂ : ℕ} (hn : 1 ≤ n) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (x₁ x₂ : ℝ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    ((normConstM n r₁ x₁) ^ (-(1 / 2 : ℝ))) * ((normConstM n r₂ x₂) ^ (-(1 / 2 : ℝ))) =
      (Real.sqrt (normConstM n r₁ x₁ * normConstM n r₂ x₂))⁻¹ := by
  have h1 : 0 ≤ normConstM n r₁ x₁ := (normConstM_pos hn hr₁ hx₁).le
  have h2 : 0 ≤ normConstM n r₂ x₂ := (normConstM_pos hn hr₂ hx₂).le
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_nonneg h1 h2), Real.mul_rpow h1 h2]

private lemma hypergeometric_ofReal_term {q : ℕ} {n k : ℕ} {b : Fin q → ℝ} {c : ℝ}
    (hc : c = Hypergeometric.generalizedCoeff ![-(n : ℝ)] b (-1) k) (w : ℂ) :
    ((c : ℝ) : ℂ) * (-w) ^ k =
      Hypergeometric.generalizedCoeff ![-(n : ℂ)] (fun i ↦ (b i : ℂ)) w k := by
  have hcast : ((c : ℝ) : ℂ) =
      Complex.ofRealHom (Hypergeometric.generalizedCoeff ![-(n : ℝ)] b (-1) k) :=
    congrArg Complex.ofRealHom hc
  rw [Hypergeometric.map_generalizedCoeff] at hcast
  have ha_eq : (Complex.ofRealHom ∘ ![-(n : ℝ)]) = ![-(n : ℂ)] := by ext i; fin_cases i; simp
  have hb_eq : (Complex.ofRealHom ∘ b) = fun i ↦ (b i : ℂ) := by ext i; simp
  rw [ha_eq, hb_eq] at hcast
  rw [hcast, Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def, map_neg,
    map_one, show (-w) ^ k = (-1 : ℂ) ^ k * w ^ k by rw [← mul_pow, neg_one_mul]]
  ring_nf
  rw [mul_comm k 2, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Overlapping inner product `_{r}⟨z₁ | z₂⟩_{r}` for the same deformation parameter `r`. -/
theorem inner_genSu2CoherentState_same_r {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z₁ z₂ : ℂ) :
    ⟪genSu2CoherentState n r z₁, genSu2CoherentState n r z₂⟫_ℂ =
      Hypergeometric.generalized ![-(n : ℂ)] (fun i ↦ (lowerParamsM n r i : ℂ))
        (-conj z₁ * z₂) /
        (((Real.sqrt (normConstM n r (‖z₁‖ ^ 2) * normConstM n r (‖z₂‖ ^ 2)) : ℝ) : ℂ)) := by
  have hpre := genSu2CoherentState_pref_mul hn hr hr (‖z₁‖ ^ 2) (‖z₂‖ ^ 2) (sq_nonneg _)
    (sq_nonneg _)
  have hinner : ⟪genSu2CoherentState n r z₁, genSu2CoherentState n r z₂⟫_ℂ =
      (((Real.sqrt (normConstM n r (‖z₁‖ ^ 2) * normConstM n r (‖z₂‖ ^ 2)) : ℝ) : ℂ))⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          ((genCoherentCoeff n r k ^ 2 : ℝ) : ℂ) * (conj z₁ * z₂) ^ k := by
    rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, genSu2CoherentState_apply n r z₁ j, genSu2CoherentState_apply n r z₂ j]
    simp only [map_mul, Complex.conj_ofReal, map_pow]
    calc ((normConstM n r (‖z₂‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((genCoherentCoeff n r j.1 : ℂ) * z₂ ^ j.1) *
          (((normConstM n r (‖z₁‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((genCoherentCoeff n r j.1 : ℂ) * (conj z₁) ^ j.1))
        = (((normConstM n r (‖z₁‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
            normConstM n r (‖z₂‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            ((genCoherentCoeff n r j.1 ^ 2 : ℂ) * (conj z₁ * z₂) ^ j.1) := by
          push_cast; rw [mul_pow]; ring
      _ = _ := by rw [hpre, Complex.ofReal_inv]; push_cast; rfl
  have hterm : Hypergeometric.terminatingGeneralized n ![-(n : ℂ)]
      (fun i ↦ (lowerParamsM n r i : ℂ)) (-conj z₁ * z₂) =
      Hypergeometric.generalized ![-(n : ℂ)]
        (fun i ↦ (lowerParamsM n r i : ℂ)) (-conj z₁ * z₂) :=
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) _ _ rfl
  rw [hinner, div_eq_inv_mul, ← hterm, Hypergeometric.terminatingGeneralized_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have ht := hypergeometric_ofReal_term (genCoherentCoeff_sq_eq_generalizedCoeff hn hr hkn)
    (-conj z₁ * z₂)
  rw [show -(-conj z₁ * z₂) = conj z₁ * z₂ by ring] at ht
  rw [← ht]

/-- Unit normalization `‖|z⟩ᵣ‖ = 1` for `1 ≤ n` and `1 ≤ r`. -/
theorem norm_genSu2CoherentState {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (z : ℂ) :
    ‖genSu2CoherentState n r z‖ = 1 := by
  have hinner := inner_genSu2CoherentState_same_r hn hr z z
  have hzz : -conj z * z = -((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [neg_mul, Complex.conj_mul', Complex.ofReal_pow]
  have hnum : Hypergeometric.generalized ![-(n : ℂ)]
      (fun i ↦ (lowerParamsM n r i : ℂ)) (-((‖z‖ ^ 2 : ℝ) : ℂ)) =
      ((normConstM n r (‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [normConstM_eq_generalizedHypergeometric hn hr (‖z‖ ^ 2)]
    have h1 := Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (m := n)
      (a := ![-(n : ℝ)]) (lowerParamsM n r) (-(‖z‖ ^ 2)) rfl
    have h2 := Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (m := n)
      (a := ![-(n : ℂ)]) (fun i ↦ (lowerParamsM n r i : ℂ)) (-((‖z‖ ^ 2 : ℝ) : ℂ)) rfl
    rw [← h1, ← h2]
    have hmap := Hypergeometric.map_terminatingGeneralized Complex.ofRealHom n
      ![-(n : ℝ)] (lowerParamsM n r) (-(‖z‖ ^ 2))
    have ha_eq : (Complex.ofRealHom ∘ ![-(n : ℝ)]) = ![-(n : ℂ)] := by ext i; fin_cases i; simp
    have hb_eq : (Complex.ofRealHom ∘ lowerParamsM n r) = fun i ↦ (lowerParamsM n r i : ℂ) := by
      ext i; simp
    rw [ha_eq, hb_eq] at hmap
    simpa using hmap.symm
  have hM_pos : 0 < normConstM n r (‖z‖ ^ 2) := normConstM_pos hn hr (sq_nonneg _)
  rw [hzz, hnum, Real.sqrt_mul_self hM_pos.le,
    div_self (Complex.ofReal_ne_zero.mpr hM_pos.ne')] at hinner
  have hsq : ‖genSu2CoherentState n r z‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]; simp
  nlinarith [norm_nonneg (genSu2CoherentState n r z)]

/-- Overlapping formula `_{r₁}⟨z | z⟩_{r₂}` for distinct deformation parameters `r₁, r₂`. -/
theorem inner_genSu2CoherentState_diff_r {n r₁ r₂ : ℕ} (hn : 1 ≤ n) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (z : ℂ) :
    ⟪genSu2CoherentState n r₁ z, genSu2CoherentState n r₂ z⟫_ℂ =
      Hypergeometric.generalized ![-(n : ℂ)] (fun i ↦ (lowerParamsOverlap n r₁ r₂ i : ℂ))
        (-((‖z‖ ^ 2 : ℝ) : ℂ)) /
        (((Real.sqrt (normConstM n r₁ (‖z‖ ^ 2) * normConstM n r₂ (‖z‖ ^ 2)) : ℝ) : ℂ)) := by
  have hpre := genSu2CoherentState_pref_mul hn hr₁ hr₂ (‖z‖ ^ 2) (‖z‖ ^ 2) (sq_nonneg _)
    (sq_nonneg _)
  have hinner : ⟪genSu2CoherentState n r₁ z, genSu2CoherentState n r₂ z⟫_ℂ =
      (((Real.sqrt (normConstM n r₁ (‖z‖ ^ 2) * normConstM n r₂ (‖z‖ ^ 2)) : ℝ) : ℂ))⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          ((genCoherentCoeff n r₁ k * genCoherentCoeff n r₂ k : ℝ) : ℂ) *
            ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k := by
    rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, genSu2CoherentState_apply n r₁ z j, genSu2CoherentState_apply n r₂ z j]
    simp only [map_mul, Complex.conj_ofReal, map_pow]
    calc ((normConstM n r₂ (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((genCoherentCoeff n r₂ j.1 : ℂ) * z ^ j.1) *
          (((normConstM n r₁ (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((genCoherentCoeff n r₁ j.1 : ℂ) * (conj z) ^ j.1))
        = (((normConstM n r₁ (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
            normConstM n r₂ (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            ((genCoherentCoeff n r₁ j.1 : ℂ) * (genCoherentCoeff n r₂ j.1 : ℂ) *
              (conj z * z) ^ j.1) := by
          push_cast; rw [mul_pow]; ring
      _ = _ := by
          rw [hpre, Complex.ofReal_inv, Complex.conj_mul', Complex.ofReal_pow]; push_cast; rfl
  have hterm : Hypergeometric.terminatingGeneralized n ![-(n : ℂ)]
      (fun i ↦ (lowerParamsOverlap n r₁ r₂ i : ℂ)) (-((‖z‖ ^ 2 : ℝ) : ℂ)) =
      Hypergeometric.generalized ![-(n : ℂ)]
        (fun i ↦ (lowerParamsOverlap n r₁ r₂ i : ℂ)) (-((‖z‖ ^ 2 : ℝ) : ℂ)) :=
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) _ _ rfl
  rw [hinner, div_eq_inv_mul, ← hterm, Hypergeometric.terminatingGeneralized_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hreal : genCoherentCoeff n r₁ k * genCoherentCoeff n r₂ k =
      Hypergeometric.generalizedCoeff ![-(n : ℝ)] (lowerParamsOverlap n r₁ r₂) (-1) k := by
    have hnk_ne : (((n - k).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [genCoherentCoeff_def, genCoherentCoeff_def,
      show pochhammerRatio n r₁ k * Real.sqrt _ * (pochhammerRatio n r₂ k * Real.sqrt _) =
        (pochhammerRatio n r₁ k * pochhammerRatio n r₂ k) * (Real.sqrt _) ^ 2 by ring,
      Real.sq_sqrt (by positivity),
      pochhammerRatio_eq_inv_prod_ascPochhammer hn hr₁ k,
      pochhammerRatio_eq_inv_prod_ascPochhammer hn hr₂ k, ← mul_inv,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Matrix.cons_val_zero,
      prod_lowerParamsOverlap_ascPochhammer hr₁ hr₂ k, ascPochhammer_neg_nat_mul_neg_one_pow hkn]
    push_cast; field_simp [hnk_ne, hk_ne]
  have ht := hypergeometric_ofReal_term hreal (-((‖z‖ ^ 2 : ℝ) : ℂ))
  rw [neg_neg] at ht
  rw [← ht]

/-- Non-orthogonality of distinct coherent states `|0⟩ᵣ` and `|z₁⟩ᵣ` (`z₁ ≠ 0`). -/
theorem genSu2CoherentState_inner_ne_zero_of_ne {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {z₁ : ℂ} (_hz₁ : z₁ ≠ 0) :
    ⟪genSu2CoherentState n r 0, genSu2CoherentState n r z₁⟫_ℂ ≠ 0 := by
  rw [inner_genSu2CoherentState_same_r hn hr 0 z₁]
  simp only [map_zero, neg_zero, zero_mul, Hypergeometric.generalized_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, normConstM_zero hn r, one_mul, one_div]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (normConstM_pos hn hr (sq_nonneg _))).ne')

/-- Non-orthogonality of generalized `su(2)` coherent states `|z⟩_{r₁}` and `|z⟩_{r₂}` with
the same complex label `z` and arbitrary deformation parameters `r₁, r₂ ≥ 1` (Eq. 15b). -/
theorem inner_genSu2CoherentState_diff_r_ne_zero {n r₁ r₂ : ℕ} (hn : 1 ≤ n) (hr₁ : 1 ≤ r₁)
    (hr₂ : 1 ≤ r₂) (z : ℂ) :
    ⟪genSu2CoherentState n r₁ z, genSu2CoherentState n r₂ z⟫_ℂ ≠ 0 := by
  have hpre : 0 < (Real.sqrt (normConstM n r₁ (‖z‖ ^ 2) * normConstM n r₂ (‖z‖ ^ 2)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (normConstM_pos hn hr₁ (sq_nonneg _))
      (normConstM_pos hn hr₂ (sq_nonneg _))))
  have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1),
      genCoherentCoeff n r₁ k * genCoherentCoeff n r₂ k * (‖z‖ ^ 2) ^ k := by
    have h0 : (0 : ℝ) < genCoherentCoeff n r₁ 0 * genCoherentCoeff n r₂ 0 * (‖z‖ ^ 2) ^ 0 := by
      simp [genCoherentCoeff_zero hn]
    have hle := Finset.single_le_sum
      (f := fun k ↦ genCoherentCoeff n r₁ k * genCoherentCoeff n r₂ k * (‖z‖ ^ 2) ^ k)
      (fun k hk ↦ mul_nonneg (mul_nonneg
        (genCoherentCoeff_pos hn hr₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le
        (genCoherentCoeff_pos hn hr₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le)
        (pow_nonneg (sq_nonneg _) _))
      (Finset.mem_range.mpr (Nat.succ_pos n))
    linarith
  have hinner : ⟪genSu2CoherentState n r₁ z, genSu2CoherentState n r₂ z⟫_ℂ =
      (((Real.sqrt (normConstM n r₁ (‖z‖ ^ 2) * normConstM n r₂ (‖z‖ ^ 2)))⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          genCoherentCoeff n r₁ k * genCoherentCoeff n r₂ k * (‖z‖ ^ 2) ^ k : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, genSu2CoherentState_apply n r₁ z j, genSu2CoherentState_apply n r₂ z j]
    simp only [map_mul, Complex.conj_ofReal, map_pow]
    have hpre_eq := genSu2CoherentState_pref_mul hn hr₁ hr₂ (‖z‖ ^ 2) (‖z‖ ^ 2) (sq_nonneg _)
      (sq_nonneg _)
    calc ((normConstM n r₂ (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((genCoherentCoeff n r₂ j.1 : ℂ) * z ^ j.1) *
          (((normConstM n r₁ (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((genCoherentCoeff n r₁ j.1 : ℂ) * (conj z) ^ j.1))
        = ((normConstM n r₁ (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
            normConstM n r₂ (‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((genCoherentCoeff n r₁ j.1 : ℂ) * (genCoherentCoeff n r₂ j.1 : ℂ) *
              (conj z * z) ^ j.1) := by
          push_cast; rw [mul_pow]; ring
      _ = _ := by
          rw [hpre_eq, Complex.conj_mul']; push_cast; rfl
  rw [hinner]
  exact Complex.ofReal_ne_zero.mpr (mul_pos hpre hsum_pos).ne'

/-- Non-orthogonality of generalized `su(2)` coherent states `|x₁⟩ᵣ` and `|x₂⟩ᵣ` for
nonnegative real labels `0 ≤ x₁, x₂` and arbitrary `r ≥ 1` (Eq. 15a). -/
theorem inner_genSu2CoherentState_same_r_ne_zero_of_nonneg {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    ⟪genSu2CoherentState n r (x₁ : ℂ), genSu2CoherentState n r (x₂ : ℂ)⟫_ℂ ≠ 0 := by
  have hpre : 0 < (Real.sqrt (normConstM n r (‖(x₁ : ℂ)‖ ^ 2) *
      normConstM n r (‖(x₂ : ℂ)‖ ^ 2)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (normConstM_pos hn hr (sq_nonneg _))
      (normConstM_pos hn hr (sq_nonneg _))))
  have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1),
      (genCoherentCoeff n r k) ^ 2 * (x₁ * x₂) ^ k := by
    have h0 : (0 : ℝ) < (genCoherentCoeff n r 0) ^ 2 * (x₁ * x₂) ^ 0 := by
      simp [genCoherentCoeff_zero hn]
    have hle := Finset.single_le_sum
      (f := fun k ↦ (genCoherentCoeff n r k) ^ 2 * (x₁ * x₂) ^ k)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg hx₁ hx₂) _))
      (Finset.mem_range.mpr (Nat.succ_pos n))
    linarith
  have hinner : ⟪genSu2CoherentState n r (x₁ : ℂ), genSu2CoherentState n r (x₂ : ℂ)⟫_ℂ =
      (((Real.sqrt (normConstM n r (‖(x₁ : ℂ)‖ ^ 2) *
          normConstM n r (‖(x₂ : ℂ)‖ ^ 2)))⁻¹ *
        ∑ k ∈ Finset.range (n + 1), (genCoherentCoeff n r k) ^ 2 * (x₁ * x₂) ^ k : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, genSu2CoherentState_apply n r (x₁ : ℂ) j,
      genSu2CoherentState_apply n r (x₂ : ℂ) j]
    simp only [map_mul, Complex.conj_ofReal, map_pow]
    have hpre_eq := genSu2CoherentState_pref_mul hn hr hr (‖(x₁ : ℂ)‖ ^ 2) (‖(x₂ : ℂ)‖ ^ 2)
      (sq_nonneg _) (sq_nonneg _)
    calc ((normConstM n r (‖(x₂ : ℂ)‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((genCoherentCoeff n r j.1 : ℂ) * (x₂ : ℂ) ^ j.1) *
          (((normConstM n r (‖(x₁ : ℂ)‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((genCoherentCoeff n r j.1 : ℂ) * (x₁ : ℂ) ^ j.1))
        = ((normConstM n r (‖(x₁ : ℂ)‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
            normConstM n r (‖(x₂ : ℂ)‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((genCoherentCoeff n r j.1 : ℂ) ^ 2 * ((x₁ : ℂ) * (x₂ : ℂ)) ^ j.1) := by
          push_cast; rw [mul_pow]; ring
      _ = _ := by rw [hpre_eq]; push_cast; rfl
  rw [hinner]
  exact Complex.ofReal_ne_zero.mpr (mul_pos hpre hsum_pos).ne'

/-- Antipodal coherent states `z₁ = 1` and `z₂ = -1` at `n = r = 1` are orthogonal
(`₁⟨1 | -1⟩₁ = 0`), witnessing that the non-orthogonality remark after Eq. (15b)
(`Text.TEX:316-317`) requires avoiding the discrete roots of `₁F_{2r-2}` for fixed `r`. -/
theorem inner_genSu2CoherentState_antipodal_eq_zero :
    (1 : ℂ) ≠ (-1 : ℂ) ∧
      ⟪genSu2CoherentState 1 1 1, genSu2CoherentState 1 1 (-1)⟫_ℂ = 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [genSu2CoherentState_r_one_eq_su2CoherentState,
    genSu2CoherentState_r_one_eq_su2CoherentState, inner_su2CoherentState]
  norm_num

/-! ### 4. `f`-Deformed Truncated Coherent States and Commutation Relations (§3.1) -/

/-- Diagonal number-operator deformation `f(Nₐ, N_b)` on `LandauSubspace n`, acting on
`|n - k, -n + 2k⟩` by multiplication with `f (n - k) k` (`Text.TEX:375-383`). -/
def deformOp (n : ℕ) (f : ℕ → ℕ → ℝ) : LandauSubspace n →ₗ[ℂ] LandauSubspace n where
  toFun u := WithLp.toLp 2 fun j : Fin (n + 1) ↦ (f (n - j.1) j.1 : ℂ) * u j
  map_add' u v := by ext j; simp [mul_add]
  map_smul' c u := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem deformOp_def (n : ℕ) (f : ℕ → ℕ → ℝ) (u : LandauSubspace n) :
    deformOp n f u = WithLp.toLp 2 fun j : Fin (n + 1) ↦ (f (n - j.1) j.1 : ℂ) * u j := by rfl

@[simp]
theorem deformOp_apply (n : ℕ) (f : ℕ → ℕ → ℝ) (u : LandauSubspace n) (j : Fin (n + 1)) :
    deformOp n f u j = (f (n - j.1) j.1 : ℂ) * u j := by rfl

theorem deformOp_landauKet (n : ℕ) (f : ℕ → ℕ → ℝ) (k : Fin (n + 1)) :
    deformOp n f (landauKet n k) = (f (n - k.1) k.1 : ℂ) • landauKet n k := by
  ext j
  simp only [deformOp_apply, landauKet_def, fockKet_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

/-- Operator commutation relation `a f(Nₐ, N_b) = f(Nₐ + 1, N_b) a` on `LandauSubspace (n + 1)`
(`Text.TEX:382`, Eq. 20a). -/
theorem opA_comp_deformOp (n : ℕ) (f : ℕ → ℕ → ℝ) :
    opA n ∘ₗ deformOp (n + 1) f =
      deformOp n (fun n_a n_b ↦ f (n_a + 1) n_b) ∘ₗ opA n := by
  ext u j
  simp only [LinearMap.comp_apply, opA_def, annihilateA_apply, deformOp_apply]
  have hsub : n + 1 - j.1 = (n - j.1) + 1 := by
    have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
    omega
  rw [hsub]; ring

/-- Operator commutation relation `b† f(Nₐ, N_b) = f(Nₐ, N_b - 1) b†` on `LandauSubspace n`
(`Text.TEX:383`, Eq. 20b). -/
theorem opBDag_comp_deformOp (n : ℕ) (f : ℕ → ℕ → ℝ) :
    opBDag n ∘ₗ deformOp n f =
      deformOp (n + 1) (fun n_a n_b ↦ f n_a (n_b - 1)) ∘ₗ opBDag n := by
  ext u j
  simp only [LinearMap.comp_apply, opBDag_def, createB_apply, deformOp_apply]
  by_cases h : 0 < j.1
  · simp only [h, ↓reduceDIte]
    have hsub : n + 1 - j.1 = n - (j.1 - 1) := by omega
    rw [hsub]; ring
  · simp [h]

/-- Combined Schwinger raising commutation relation `K₊ f(Nₐ, N_b) = f(Nₐ + 1, N_b - 1) K₊`
on `LandauSubspace n` (`Text.TEX:382-383`). -/
theorem genPlus_comp_deformOp (n : ℕ) (f : ℕ → ℕ → ℝ) :
    genPlus n ∘ₗ deformOp n f =
      deformOp n (fun n_a n_b ↦ f (n_a + 1) (n_b - 1)) ∘ₗ genPlus n := by
  ext u j
  simp only [LinearMap.comp_apply, genPlus_def, schwingerPlus_apply, deformOp_apply]
  split_ifs with h
  · have hsub : n - (j.1 - 1) = (n - j.1) + 1 := by omega
    rw [hsub]; ring
  · simp

private lemma deformedFactorial_succ {n k : ℕ} (hk : k + 1 ≤ n) (f : ℕ → ℕ → ℝ) :
    deformedFactorial n f (k + 1) = f (n - (k + 1)) (k + 1) * deformedFactorial n f k := by
  rw [deformedFactorial_def, deformedFactorial_def,
    Finset.prod_range_succ' (fun s : ℕ ↦ f (n - (k + 1) + s) (k + 1 - s)) k]
  simp only [add_zero, tsub_zero]
  have hprod : (∏ x ∈ Finset.range k, f (n - (k + 1) + (x + 1)) (k + 1 - (x + 1))) =
      ∏ s ∈ Finset.range k, f (n - k + s) (k - s) := by
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hsk : s < k := Finset.mem_range.mp hs
    have hs1 : n - (k + 1) + (s + 1) = n - k + s := by omega
    have hs2 : k + 1 - (s + 1) = k - s := by omega
    rw [hs1, hs2]
  rw [hprod, mul_comm]

/-- Iterated action of the deformed raising operator `f(Nₐ, N_b) K₊` on `|n, -n⟩`, yielding the
unshifted `f`-deformed factorial of Eq. (21) (`Text.TEX:389-393`). -/
theorem deformOp_comp_genPlus_pow_landauKet_zero (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∀ (k : ℕ) (_hk : k ≤ n),
      ((deformOp n f ∘ₗ genPlus n) ^ k) (landauKet n ⟨0, Nat.succ_pos n⟩) =
        (deformedFactorial n f k : ℂ) •
          ((genPlus n ^ k) (landauKet n ⟨0, Nat.succ_pos n⟩))
  | 0, _ => by simp [deformedFactorial_def]
  | k + 1, hk => by
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hlt : k + 1 < n + 1 := Nat.lt_succ_of_le hk
    rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply,
      deformOp_comp_genPlus_pow_landauKet_zero n f k hk_le,
      pow_succ', mul_apply_eq_comp, map_smul, map_smul, genPlus_def, landauKet_def,
      schwingerPlus_pow_fockKet_zero n k hk_le, map_smul, map_smul, schwingerPlus_fockKet]
    simp only [hlt, ↓reduceDIte, smul_smul]
    rw [map_smul, ← landauKet_def, deformOp_landauKet, smul_smul, smul_smul,
      deformedFactorial_succ hk]
    push_cast
    congr 1
    ring

/-- Truncated exponential series representation of `|z, f⟩` matching Eq. (19) and Eq. (21)
(`Text.TEX:373, 389-393`). -/
theorem deformedTruncatedState_eq_exp_series (n : ℕ) (f : ℕ → ℕ → ℝ) (z : ℂ) :
    let normC : ℝ :=
      ∑ k ∈ Finset.range (n + 1),
        (deformedFactorial n f k) ^ 2 * ((n.factorial : ℝ) / (((n -
          k).factorial * k.factorial : ℕ) : ℝ)) *
          (‖z‖ ^ 2) ^ k
    deformedTruncatedState n f z =
      ((normC ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        ∑ k ∈ Finset.range (n + 1),
          (z ^ k / (k.factorial : ℂ)) •
            ((deformOp n f ∘ₗ genPlus n) ^ k) (landauKet n ⟨0, Nat.succ_pos n⟩) := by
  rw [deformedTruncatedState_def]
  dsimp only
  conv_rhs =>
    arg 2
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      (z ^ k / (k.factorial : ℂ)) •
        ((deformOp n f ∘ₗ genPlus n) ^ k) (landauKet n ⟨0, Nat.succ_pos n⟩))]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  rw [deformOp_comp_genPlus_pow_landauKet_zero n f k.1 hkn, genPlus_def, landauKet_def,
    schwingerPlus_pow_fockKet_zero n k.1 hkn, ← landauKet_def, smul_smul, smul_smul]
  have hk_ne : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
  have hcast : (((n.factorial * k.1.factorial : ℕ) : ℝ) / (((n - k.1).factorial : ℕ) : ℝ)) =
      ((n.factorial : ℝ) / (((n - k.1).factorial * k.1.factorial : ℕ) : ℝ)) *
        (k.1.factorial : ℝ) ^ 2 := by push_cast; field_simp [hk_ne]
  rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
  congr 1
  push_cast
  have hkC_ne : (k.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1)
  field_simp [hkC_ne]

/-- At `r = 1`, the deformation function `paperDeformationFn n 1 n_a n_b` equals `1` whenever
`n_a ≤ 2 * n - 2` (`1 ≤ n`). -/
theorem paperDeformationFn_r_one {n n_a _n_b : ℕ} (hn : 1 ≤ n) (hna : n_a ≤ 2 * n - 2) :
    paperDeformationFn n 1 n_a _n_b = 1 := by
  rw [paperDeformationFn_def]
  have harg : (-(n_a : ℝ) + 2 * (n : ℝ) + (1 : ℕ) - 2) = -(n_a : ℝ) + 2 * (n : ℝ) - 1 := by
    push_cast; ring
  have hpos : 0 < -(n_a : ℝ) + 2 * (n : ℝ) - 1 := by
    have h1 : (n_a : ℝ) + 1 ≤ 2 * (n : ℝ) - 1 := by
      have : (n_a : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hna
      have h2 : ((2 * n - 2 : ℕ) : ℝ) + 2 = 2 * (n : ℝ) := by
        exact_mod_cast (show 2 * n - 2 + 2 = 2 * n by omega)
      linarith
    linarith
  rw [harg, div_self (Real.Gamma_pos_of_pos hpos).ne']

/-- Telescoping identity equating the unshifted `f`-deformed factorial with
`pochhammerRatio n r k` for all `1 ≤ n`, `1 ≤ r`, and `k ≤ n` (`Text.TEX:392-397`). -/
theorem deformedFactorial_paperDeformationFn {n r k : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hk : k ≤ n) :
    deformedFactorial n (paperDeformationFn n r) k = pochhammerRatio n r k := by
  induction k with
  | zero => simp [deformedFactorial_def, pochhammerRatio_zero hn]
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    rw [deformedFactorial_succ hk, ih hkn, mul_comm]
    have hstep_f :
        paperDeformationFn n r (n - (k + 1)) (k + 1) =
          Real.Gamma ((n + k : ℕ) : ℝ) / Real.Gamma ((n + k + r - 1 : ℕ) : ℝ) := by
      rw [paperDeformationFn_def]
      have h1 : -(((n - (k + 1) : ℕ) : ℝ)) + 2 * (n : ℝ) - 1 = ((n + k : ℕ) : ℝ) := by
        have hsub : ((n - (k + 1) : ℕ) : ℝ) + ((n + k : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
          exact_mod_cast (show n - (k + 1) + (n + k) + 1 = 2 * n by omega)
        linarith
      have h2 : -(((n - (k + 1) : ℕ) : ℝ)) + 2 * (n : ℝ) + (r : ℝ) - 2 =
          ((n + k + r - 1 : ℕ) : ℝ) := by
        have hsub : ((n - (k + 1) : ℕ) : ℝ) + ((n + k + r - 1 : ℕ) : ℝ) + 2 =
            2 * (n : ℝ) + (r : ℝ) := by
          exact_mod_cast (show n - (k + 1) + (n + k + r - 1) + 2 = 2 * n + r by omega)
        linarith
      rw [h1, h2]
    rw [hstep_f]
    rcases Nat.eq_zero_or_pos (r - 1) with hr1 | hr1
    · have hr_eq : r = 1 := by omega
      subst hr_eq
      simp only [pochhammerRatio_def, tsub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
        Finset.prod_empty, Nat.add_sub_cancel]
      rw [div_self (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne', mul_one]
    · rw [pochhammerRatio_def, pochhammerRatio_def,
        ← prod_range_eq_prod_Icc_one
          (fun l ↦ Real.Gamma ((n + l - 1 : ℕ) : ℝ) / Real.Gamma ((n + k + l - 1 : ℕ) : ℝ)),
        ← prod_range_eq_prod_Icc_one
          (fun l ↦ Real.Gamma ((n + l - 1 : ℕ) : ℝ) /
            Real.Gamma ((n + (k + 1) + l - 1 : ℕ) : ℝ))]
      have htel : ∀ m : ℕ, 1 ≤ m →
          (∏ x ∈ Finset.range m,
            (Real.Gamma ((n + (x + 1) - 1 : ℕ) : ℝ) /
              Real.Gamma ((n + k + (x + 1) - 1 : ℕ) : ℝ))) *
            (Real.Gamma ((n + k : ℕ) : ℝ) / Real.Gamma ((n + k + m : ℕ) : ℝ)) =
          ∏ x ∈ Finset.range m,
            (Real.Gamma ((n + (x + 1) - 1 : ℕ) : ℝ) /
              Real.Gamma ((n + (k + 1) + (x + 1) - 1 : ℕ) : ℝ)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          simp only [Finset.range_one, Finset.prod_singleton, zero_add]
          rw [show n + 1 - 1 = n by omega, show n + k + 1 - 1 = n + k by omega,
            show n + (k + 1) + 1 - 1 = n + k + 1 by omega]
          field_simp [(Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne']
        | succ m hm ih_m =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ,
            show n + k + (m + 1) - 1 = n + k + m by omega,
            show n + (k + 1) + (m + 1) - 1 = n + k + (m + 1) by omega]
          have hgm_ne : Real.Gamma ((n + k + m : ℕ) : ℝ) ≠ 0 :=
            (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
          rw [show (∏ x ∈ Finset.range m,
                Real.Gamma ((n + (x + 1) - 1 : ℕ) : ℝ) /
                  Real.Gamma ((n + k + (x + 1) - 1 : ℕ) : ℝ)) *
                (Real.Gamma ((n + (m + 1) - 1 : ℕ) : ℝ) / Real.Gamma ((n + k + m : ℕ) : ℝ)) *
                (Real.Gamma ((n + k : ℕ) : ℝ) / Real.Gamma ((n + k + (m + 1) : ℕ) : ℝ)) =
              ((∏ x ∈ Finset.range m,
                Real.Gamma ((n + (x + 1) - 1 : ℕ) : ℝ) /
                  Real.Gamma ((n + k + (x + 1) - 1 : ℕ) : ℝ)) *
                (Real.Gamma ((n + k : ℕ) : ℝ) / Real.Gamma ((n + k + m : ℕ) : ℝ))) *
                (Real.Gamma ((n + (m + 1) - 1 : ℕ) : ℝ) /
                  Real.Gamma ((n + k + (m + 1) : ℕ) : ℝ)) by field_simp [hgm_ne], ih_m]
      have htel_r := htel (r - 1) hr1
      rwa [show n + k + (r - 1) = n + k + r - 1 by omega] at htel_r

private lemma deformedTruncatedState_eq_genSu2_of_eq {n r : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ k ≤ n, deformedFactorial n f k = pochhammerRatio n r k) (z : ℂ) :
    deformedTruncatedState n f z = genSu2CoherentState n r z := by
  rw [deformedTruncatedState_def, genSu2CoherentState_def]
  have hnorm_eq :
      (∑ k ∈ Finset.range (n + 1), (deformedFactorial n f k) ^ 2 *
        ((n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ)) * (‖z‖ ^ 2) ^ k) =
        normConstM n r (‖z‖ ^ 2) := by
    rw [normConstM_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), genCoherentCoeff_def, mul_pow,
      Real.sq_sqrt (by positivity)]
  dsimp only; rw [hnorm_eq]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k.1 (Nat.lt_succ_iff.mp k.2), genCoherentCoeff_def]

/-- Equivalence between `|z⟩ᵣ` and the `f`-deformed truncated coherent state `|z, f⟩`
for all `1 ≤ n`, `1 ≤ r`, and `z : ℂ` (`Text.TEX:394-398`). -/
theorem genSu2CoherentState_eq_deformedTruncatedState {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (z : ℂ) :
    deformedTruncatedState n (paperDeformationFn n r) z = genSu2CoherentState n r z :=
  deformedTruncatedState_eq_genSu2_of_eq
    (fun _ hk ↦ deformedFactorial_paperDeformationFn hn hr hk) z

end
end
end Papers.arxiv_1404_3838
