module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Ryszard Deszcz, Marian
   Hotloś, Jan Jełowicki, Haradhan Kundu, "On pseudosymmetric manifolds", arXiv:1405.2181v1,
   https://arxiv.org/abs/1405.2181, DOI: https://doi.org/10.5486/PMD.2015.7057. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2181.Example55

import Papers.arxiv_1405_2181.MasterIdentity

/-!
# Example 5.5 Curvature Identities and Quadratic Kulkarni–Nomizu Relations (`arXiv:1405.2181v1`)

Formalizes the quasi-Einstein representation, curvature-derivation identities (`R · R`, `R · C`,
`R · S`, `C · S`, `C · C`, `C · R`, `R · C - C · R`), and the corrected quadratic Kulkarni–Nomizu
relations (`S ∧ S - κ g ∧ S + (κ²/4) g ∧ g = 0` and the `L₁, L₂, L₃, L₄` dependency) for
Example 5.5 (`main.tex`, lines 798–827) under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply wedgeEndo wedgeEndo_apply
  wedgeEndoBilin wedgeEndoBilin_apply)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 0. Pure Integer Tables for `su(2)` Algebraic Decomposition and Derivations -/

private def skewPairI (a b p₁ q₁ p₂ q₂ : Fin 5) (s₂ : ℤ) : ℤ :=
  if a = p₁ ∧ b = q₁ then 1 else if a = q₁ ∧ b = p₁ then -1
  else if a = p₂ ∧ b = q₂ then s₂ else if a = q₂ ∧ b = p₂ then -s₂ else 0

private def kdI (a b : Fin 5) : ℤ := if a = b then 1 else 0
private def p2I (a b : Fin 5) : ℤ := if a = 2 ∧ b = 2 then 1 else 0
private def g0I (a b : Fin 5) : ℤ := if a = b ∧ a ≠ 2 then 1 else 0
private def knI (A B : Fin 5 → Fin 5 → ℤ) (a b c d : Fin 5) : ℤ :=
  A a d * B b c + A b c * B a d - A a c * B b d - A b d * B a c
private def sig1I (a b : Fin 5) : ℤ := skewPairI a b 0 1 3 4 1
private def sig2I (a b : Fin 5) : ℤ := skewPairI a b 0 3 1 4 (-1)
private def sig3I (a b : Fin 5) : ℤ := skewPairI a b 0 4 1 3 1
private def tau1I (a b : Fin 5) : ℤ := skewPairI a b 0 1 3 4 (-1)
private def tau2I (a b : Fin 5) : ℤ := skewPairI a b 0 3 1 4 1
private def tau3I (a b : Fin 5) : ℤ := skewPairI a b 0 4 1 3 (-1)
private def ricciI (b c : Fin 5) : ℤ := if b = c then (if b = 2 then -4 else 2) else 0
private def weylI (a b c d : Fin 5) : ℤ :=
  sig1I a b * sig1I c d - 2 * sig2I a b * sig2I c d + sig3I a b * sig3I c d
private def riemannI (a b c d : Fin 5) : ℤ :=
  (knI kdI kdI a b c d) / 2 - 2 * knI kdI p2I a b c d + weylI a b c d
private def derivI (M B : Fin 5 → Fin 5 → ℤ) (a b : Fin 5) : ℤ :=
  -∑ m : Fin 5, (M a m * B m b + M b m * B a m)
private def su2Mat : Fin 4 → Fin 5 → Fin 5 → ℤ := ![sig2I, tau1I, tau2I, tau3I]
private def su2W : Fin 4 → ℝ := ![3, 1, 1, 1]

private theorem weylI_eq : ∀ a b c d : Fin 5,
    6 * riemannI a b c d - 2 * knI kdI ricciI a b c d +
      knI kdI kdI a b c d = 6 * weylI a b c d := by decide

private theorem riemann_decompI_eq : ∀ x y z d : Fin 5,
    riemannI x y z d = -(kdI y z * kdI x d - kdI x z * kdI y d) -
      (3 * sig2I x y * sig2I z d + tau1I x y * tau1I z d +
        tau2I x y * tau2I z d + tau3I x y * tau3I z d) := by decide

private theorem weyl_decompI_eq : ∀ x y z d : Fin 5,
    weylI x y z d = -2 * (g0I y z * g0I x d - g0I x z * g0I y d) -
      (3 * sig2I x y * sig2I z d + tau1I x y * tau1I z d +
        tau2I x y * tau2I z d + tau3I x y * tau3I z d) := by decide

private theorem riemann_sub_weylI_eq : ∀ a b c d : Fin 5,
    2 * (riemannI a b c d - weylI a b c d) =
      knI (fun p q ↦ g0I p q - p2I p q) (fun p q ↦ g0I p q - p2I p q) a b c d := by decide

private theorem derivI_su2_g0_p2 : ∀ (k : Fin 4) (a b : Fin 5),
    derivI (su2Mat k) g0I a b = 0 ∧ derivI (su2Mat k) p2I a b = 0 := by decide

private theorem derivI_sig2_sigs : ∀ a b : Fin 5,
    derivI sig2I sig2I a b = 0 ∧ derivI sig2I sig1I a b = -2 * sig3I a b ∧
    derivI sig2I sig3I a b = 2 * sig1I a b := by decide

private theorem derivI_tau_sigs : ∀ (k : Fin 4), k ≠ 0 → ∀ a b : Fin 5,
    derivI (su2Mat k) sig1I a b = 0 ∧ derivI (su2Mat k) sig2I a b = 0 ∧
      derivI (su2Mat k) sig3I a b = 0 := by decide

noncomputable section

private theorem kdI_cast (a b : Fin 5) :
    (if a = b then (1 : ℝ) else 0) = (kdI a b : ℝ) := by
  rw [kdI]; split_ifs <;> simp

private theorem sig1I_cast (a b : Fin 5) :
    (if a = 0 ∧ b = 1 then (1 : ℝ) else if a = 1 ∧ b = 0 then -1
      else if a = 3 ∧ b = 4 then 1 else if a = 4 ∧ b = 3 then -1 else 0) = (sig1I a b : ℝ) := by
  simp only [sig1I, skewPairI]; split_ifs <;> norm_num

private theorem sig2I_cast (a b : Fin 5) :
    (if a = 0 ∧ b = 3 then (1 : ℝ) else if a = 3 ∧ b = 0 then -1
      else if a = 1 ∧ b = 4 then -1 else if a = 4 ∧ b = 1 then 1 else 0) = (sig2I a b : ℝ) := by
  simp only [sig2I, skewPairI]; split_ifs <;> norm_num

private theorem sig3I_cast (a b : Fin 5) :
    (if a = 0 ∧ b = 4 then (1 : ℝ) else if a = 4 ∧ b = 0 then -1
      else if a = 1 ∧ b = 3 then 1 else if a = 3 ∧ b = 1 then -1 else 0) = (sig3I a b : ℝ) := by
  simp only [sig3I, skewPairI]; split_ifs <;> norm_num

private theorem ricci55_eq_I (ρ : ℝ) (b c : Fin 5) :
    ricci55 ρ b c = (ρ ^ 2 / 4) * (ricciI b c : ℝ) := by
  rw [ricci55_apply, ricciI]; fin_cases b <;> fin_cases c <;> simp <;> ring

private theorem weyl55_eq_I (ρ : ℝ) (a b c d : Fin 5) :
    weyl55 ρ a b c d = (ρ ^ 2 / 4) * (weylI a b c d : ℝ) := by
  rw [weyl55_apply, sig1I_cast a b, sig1I_cast c d, sig2I_cast a b, sig2I_cast c d,
    sig3I_cast a b, sig3I_cast c d, weylI]
  push_cast; ring

private theorem riemann55_eq_I (ρ : ℝ) (a b c d : Fin 5) :
    riemann55 ρ a b c d = (ρ ^ 2 / 4) * (riemannI a b c d : ℝ) := by
  rw [riemann55_apply, weyl55_eq_I, ricci55_eq_I, ricci55_eq_I, ricci55_eq_I, ricci55_eq_I,
    kdI_cast a d, kdI_cast b c, kdI_cast a c, kdI_cast b d]
  have hw := congrArg (Int.cast : ℤ → ℝ) (weylI_eq a b c d)
  have hkn1 : (knI kdI ricciI a b c d : ℝ) =
      (kdI a d : ℝ) * (ricciI b c : ℝ) + (kdI b c : ℝ) * (ricciI a d : ℝ) -
      (kdI a c : ℝ) * (ricciI b d : ℝ) - (kdI b d : ℝ) * (ricciI a c : ℝ) := by
    simp only [knI]; push_cast; ring
  have hkn2 : (knI kdI kdI a b c d : ℝ) =
      2 * ((kdI a d : ℝ) * (kdI b c : ℝ) - (kdI a c : ℝ) * (kdI b d : ℝ)) := by
    simp only [knI]; push_cast; ring
  push_cast at hw; rw [hkn1, hkn2] at hw
  linear_combination -(ρ ^ 2 / 24 : ℝ) * hw

/-! ### 1. Quasi-Einstein Representation and Quadratic Ricci Relations -/

private def fBilin (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (M : Fin 5 → Fin 5 → ℤ) :
    BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∑ a : Fin 5, ∑ b : Fin 5, (M a b : ℝ) * f55Proj U ρ a x u * f55Proj U ρ b x v)
    (fun _ _ _ ↦ by simp_rw [map_add, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c u v ↦ by simp_rw [map_smul, smul_eq_mul, Finset.mul_sum]; refine
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
    (fun _ _ _ ↦ by simp_rw [map_add, mul_add, Finset.sum_add_distrib])
    (fun c u v ↦ by simp_rw [map_smul, smul_eq_mul, Finset.mul_sum]; refine
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)

@[simp] private theorem fBilin_apply_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (M : Fin 5 → Fin 5 → ℤ) (a b : Fin 5) :
    fBilin U ρ x M (f55 U ρ a x) (f55 U ρ b x) = (M a b : ℝ) := by
  change ∑ p : Fin 5, ∑ q : Fin 5,
    (M p q : ℝ) * f55Proj U ρ p x (f55 U ρ a x) * f55Proj U ρ q x (f55 U ρ b x) = (M a b : ℝ)
  simp [f55Proj_f55 U hρ]

private theorem p2Bilin_apply (U : Opens (Eucl 5)) (ρ : ℝ) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    fBilin U ρ x p2I u v = f55Proj U ρ 2 x u * f55Proj U ρ 2 x v := by
  change ∑ a : Fin 5, ∑ b : Fin 5, (p2I a b : ℝ) * f55Proj U ρ a x u * f55Proj U ρ b x v = _
  simp [p2I, Fin.sum_univ_five]

private theorem paperRicci_eq_p2_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    paperRicci (lc55 U ρ hρ) x =
      (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 2) • (metric55 U ρ hρ x).toBilinForm -
        (3 * paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 2) • fBilin U ρ x p2I := by
  refine bilinForm_ext_f55 U hρ fun a b ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul, paperRicci_f55 U hρ, ricci55_apply, paperScalar_55 U hρ,
    metric55_apply_f55 U hρ, fBilin_apply_f55 U hρ, p2I]
  fin_cases a <;> fin_cases b <;> first | (norm_num; done) | (norm_num; ring)

/-- `(S - (κ/2) g) ∧ (S - (κ/2) g) = 0` everywhere on `U` (`main.tex` line 798). -/
theorem kulkarniNomizu_ricci_sub_half_scalar_eq_zero_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x : U) :
    kulkarniNomizu
        (paperRicci (lc55 U ρ hρ) x -
          (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 2) •
            (metric55 U ρ hρ x).toBilinForm)
        (paperRicci (lc55 U ρ hρ) x -
          (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 2) •
            (metric55 U ρ hρ x).toBilinForm) = 0 := by
  ext u v w z
  simp only [paperRicci_eq_p2_55 U hρ x, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, LinearMap.zero_apply, smul_eq_mul,
    kulkarniNomizu_apply, p2Bilin_apply]
  ring

/-- Quasi-Einstein representation `S = (κ/2) g - (3κ/2) η ⊗ η` (`main.tex` lines 801–802). -/
theorem paperRicci_eq_quasiEinstein_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    paperRicci (lc55 U ρ hρ) x u v =
      (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 2) * metric55 U ρ hρ x u v -
        (3 * paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 2) *
          (evalOneForm (eta55 U ρ) x u * evalOneForm (eta55 U ρ) x v) := by
  have h := congrArg (fun B : BilinForm ℝ _ ↦ B u v) (paperRicci_eq_p2_55 U hρ x)
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul, p2Bilin_apply, evalOneForm_eta55_eq, neg_mul, mul_neg, neg_neg] using h

/-! ### 2. `su(2)` Curvature Decomposition and Derivation Identities -/

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl
  · omega


private def bilinSqML {V : Type*} [AddCommGroup V] [Module ℝ V] (B : BilinForm ℝ V) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ V) ℝ where
  toFun w := B (w 0) (w 1) * B (w 2) (w 3)
  map_update_add' w i x y := by
    have h01 : (0 : Fin 4) ≠ 1 := Fin.ne_of_val_ne (by omega)
    have h02 : (0 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by omega)
    have h03 : (0 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by omega)
    have h12 : (1 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by omega)
    have h13 : (1 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by omega)
    have h23 : (2 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by omega)
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h01.symm,
        Function.update_of_ne h02, Function.update_of_ne h02.symm, Function.update_of_ne h03,
        Function.update_of_ne h03.symm, Function.update_of_ne h12, Function.update_of_ne h12.symm,
        Function.update_of_ne h13, Function.update_of_ne h13.symm, Function.update_of_ne h23,
        Function.update_of_ne h23.symm, map_add, LinearMap.add_apply] <;> ring
  map_update_smul' w i c x := by
    have h01 : (0 : Fin 4) ≠ 1 := Fin.ne_of_val_ne (by omega)
    have h02 : (0 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by omega)
    have h03 : (0 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by omega)
    have h12 : (1 : Fin 4) ≠ 2 := Fin.ne_of_val_ne (by omega)
    have h13 : (1 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by omega)
    have h23 : (2 : Fin 4) ≠ 3 := Fin.ne_of_val_ne (by omega)
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h01.symm,
        Function.update_of_ne h02, Function.update_of_ne h02.symm, Function.update_of_ne h03,
        Function.update_of_ne h03.symm, Function.update_of_ne h12, Function.update_of_ne h12.symm,
        Function.update_of_ne h13, Function.update_of_ne h13.symm, Function.update_of_ne h23,
        Function.update_of_ne h23.symm, map_smul, LinearMap.smul_apply, RingHom.id_apply,
        smul_eq_mul] <;> ring

@[simp] private theorem bilinSqML_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (w : Fin 4 → V) : bilinSqML B w = B (w 0) (w 1) * B (w 2) (w 3) := rfl

private theorem endoActML_bilinSqML {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (B : BilinForm ℝ V) (w : Fin 4 → V) :
    endoActML A (bilinSqML B) w =
      endoDeriv02 A B (w 0) (w 1) * B (w 2) (w 3) +
        B (w 0) (w 1) * endoDeriv02 A B (w 2) (w 3) := by
  simp [endoActML_apply, Fin.sum_univ_four, endoDeriv02_apply, bilinSqML]; ring

@[simp] private theorem bilinToML_zero {V : Type*} [AddCommGroup V] [Module ℝ V] :
    bilinToML (0 : BilinForm ℝ V) = 0 := by ext; simp

private theorem endoActML_bilinToML {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] V) (B : BilinForm ℝ V) :
    endoActML A (bilinToML B) = bilinToML (endoDeriv02 A B) := by
  ext w
  simp only [endoActML_apply, Fin.sum_univ_two, bilinToML_apply, endoDeriv02_apply,
    Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

private theorem endoActML_sum_left {V ι : Type*} {k : ℕ} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (A : ι → V →ₗ[ℝ] V) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML (∑ i ∈ s, A i) T = ∑ i ∈ s, endoActML (A i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h hi => simp [Finset.sum_insert h, endoActML_add_left, hi]

private def fEndo (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (M : Fin 5 → Fin 5 → ℤ) :
    TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x where
  toFun z := ∑ a : Fin 5, ∑ b : Fin 5, ((M a b : ℝ) * f55Proj U ρ a x z) • f55 U ρ b x
  map_add' u v := by simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [smul_smul]; congr 1; ring

@[simp] private theorem fEndo_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (M : Fin 5 → Fin 5 → ℤ) (a : Fin 5) :
    fEndo U ρ x M (f55 U ρ a x) = ∑ b : Fin 5, (M a b : ℝ) • f55 U ρ b x := by
  change ∑ p : Fin 5, ∑ b : Fin 5, ((M p b : ℝ) * f55Proj U ρ p x (f55 U ρ a x)) •
    f55 U ρ b x = _
  rw [Finset.sum_comm]; simp [f55Proj_f55 U hρ]

private theorem endoDeriv02_fEndo_fBilin (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (M B : Fin 5 → Fin 5 → ℤ) :
    endoDeriv02 (fEndo U ρ x M) (fBilin U ρ x B) = fBilin U ρ x (derivI M B) := by
  refine bilinForm_ext_f55 U hρ fun a b ↦ ?_
  simp only [endoDeriv02_apply, fEndo_f55 U hρ, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, fBilin_apply_f55 U hρ, derivI]
  push_cast; rw [Finset.sum_add_distrib, neg_add, sub_eq_add_neg]

private theorem isSymm_fBilin (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (M : Fin 5 → Fin 5 → ℤ)
    (hM : ∀ a b, M a b = M b a) : (fBilin U ρ x M).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  change ∑ a : Fin 5, ∑ b : Fin 5, (M a b : ℝ) * f55Proj U ρ a x u * f55Proj U ρ b x v =
    ∑ a : Fin 5, ∑ b : Fin 5, (M a b : ℝ) * f55Proj U ρ a x v * f55Proj U ρ b x u
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hM a b]; ring

private theorem metric55_eq_g0_add_p2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    (metric55 U ρ hρ x).toBilinForm = fBilin U ρ x g0I + fBilin U ρ x p2I := by
  refine bilinForm_ext_f55 U hρ fun a b ↦ ?_
  simp only [LinearMap.add_apply, ContinuousLinearMap.toBilinForm_apply, metric55_apply_f55 U hρ,
    fBilin_apply_f55 U hρ, g0I, p2I]
  fin_cases a <;> fin_cases b <;> norm_num

private theorem paperRicci_eq_g0_sub_p2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    paperRicci (lc55 U ρ hρ) x =
      (ρ ^ 2 / 2 : ℝ) • fBilin U ρ x g0I - (ρ ^ 2 : ℝ) • fBilin U ρ x p2I := by
  rw [paperRicci_eq_p2_55 U hρ x, paperScalar_55 U hρ, metric55_eq_g0_add_p2 U hρ x]
  ext u v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem paperRicciSq_eq_g0_add_p2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    paperRicciSq (metric55 U ρ hρ) (lc55 U ρ hρ) x =
      (ρ ^ 4 / 4 : ℝ) • fBilin U ρ x g0I + (ρ ^ 4 : ℝ) • fBilin U ρ x p2I := by
  refine bilinForm_ext_f55 U hρ fun a b ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, paperRicciSq_f55 U hρ,
    fBilin_apply_f55 U hρ, g0I, p2I]
  fin_cases a <;> fin_cases b <;> simp

private theorem weyl04_eq_sig (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x =
      (ρ ^ 2 / 4 : ℝ) •
        (bilinSqML (fBilin U ρ x sig1I) - (2 : ℝ) • bilinSqML (fBilin U ρ x sig2I) +
          bilinSqML (fBilin U ρ x sig3I)) := by
  refine multilinearMap_fin4_ext_f55 U hρ fun a b c d ↦ ?_
  simp [fBilin_apply_f55 U hρ, weyl04_f55 U hρ, weyl55_eq_I, weylI]; ring

private theorem riemann04_sub_weyl04_eq (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x - weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x =
      (ρ ^ 2 / 8 : ℝ) •
        quadToML (kulkarniNomizu (fBilin U ρ x g0I - fBilin U ρ x p2I)
          (fBilin U ρ x g0I - fBilin U ρ x p2I)) := by
  refine multilinearMap_fin4_ext_f55 U hρ fun a b c d ↦ ?_
  simp [kulkarniNomizu_apply, fBilin_apply_f55 U hρ, paperRiemann04_f55 U hρ,
    weyl04_f55 U hρ, riemann55_eq_I, weyl55_eq_I]
  have h := congrArg (Int.cast : ℤ → ℝ) (riemann_sub_weylI_eq a b c d)
  push_cast [knI] at h; linear_combination (ρ ^ 2 / 8 : ℝ) * h

private theorem endoActML_quadToML_kulkarniNomizu_eq_zero {V : Type*} [AddCommGroup V]
    [Module ℝ V] (E : V →ₗ[ℝ] V) (A : BilinForm ℝ V) (hA : endoDeriv02 E A = 0) :
    endoActML E (quadToML (kulkarniNomizu A A)) = 0 := by
  have hB (u v : V) : A (E u) v = -A u (E v) := by
    have h := congrArg (fun T : BilinForm ℝ V ↦ T u v) hA
    rw [endoDeriv02_apply, LinearMap.zero_apply, LinearMap.zero_apply] at h
    linarith
  ext w
  rw [endoActML_apply, Fin.sum_univ_four, _root_.zero_apply]
  have hs (k : Fin 4) (z : V) : Function.update w k z k = z := Function.update_self k z w
  have hn (k j : Fin 4) (h : k ≠ j) (z : V) : Function.update w j z k = w k :=
    Function.update_of_ne h z w
  simp only [quadToML_apply, kulkarniNomizu_apply, hs,
    hn 0 1 (by decide), hn 0 2 (by decide), hn 0 3 (by decide),
    hn 1 0 (by decide), hn 1 2 (by decide), hn 1 3 (by decide),
    hn 2 0 (by decide), hn 2 1 (by decide), hn 2 3 (by decide),
    hn 3 0 (by decide), hn 3 1 (by decide), hn 3 2 (by decide), hB]
  ring

private theorem endoActML_riemann_sub_weyl_of_g0_p2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (x : U) (E : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x)
    (hg0 : endoDeriv02 E (fBilin U ρ x g0I) = 0)
    (hp2 : endoDeriv02 E (fBilin U ρ x p2I) = 0) :
    endoActML E (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x -
      weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) = 0 := by
  have hsub : endoDeriv02 E (fBilin U ρ x g0I - fBilin U ρ x p2I) = 0 := by
    rw [endoDeriv02_sub_right, hg0, hp2, sub_self]
  rw [riemann04_sub_weyl04_eq U hρ x, endoActML_smul_right,
    endoActML_quadToML_kulkarniNomizu_eq_zero E _ hsub, smul_zero]

private theorem endoActML_riemann_of_weyl_g0_p2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (E : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x)
    (hC : endoActML E (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) = 0)
    (hg0 : endoDeriv02 E (fBilin U ρ x g0I) = 0)
    (hp2 : endoDeriv02 E (fBilin U ρ x p2I) = 0) :
    endoActML E (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) = 0 := by
  have h := endoActML_riemann_sub_weyl_of_g0_p2 U hρ x E hg0 hp2
  rw [endoActML_sub_right, hC] at h
  ext w
  have hw := DFunLike.congr_fun h w
  simpa only [_root_.sub_apply, _root_.zero_apply, sub_zero] using hw

private theorem su2_endo_annihilates (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (k : Fin 4) :
    endoDeriv02 (fEndo U ρ x (su2Mat k)) (fBilin U ρ x g0I) = 0 ∧
    endoDeriv02 (fEndo U ρ x (su2Mat k)) (fBilin U ρ x p2I) = 0 ∧
    endoActML (fEndo U ρ x (su2Mat k)) (bilinToML (paperRicci (lc55 U ρ hρ) x)) = 0 ∧
    endoActML (fEndo U ρ x (su2Mat k)) (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) = 0 ∧
    endoActML (fEndo U ρ x (su2Mat k)) (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) = 0 := by
  let E := fEndo U ρ x (su2Mat k)
  have h0 (B : Fin 5 → Fin 5 → ℤ) (hB : ∀ a b, derivI (su2Mat k) B a b = 0) :
      endoDeriv02 E (fBilin U ρ x B) = 0 := by
    rw [endoDeriv02_fEndo_fBilin U hρ x (su2Mat k) B]
    refine bilinForm_ext_f55 U hρ fun a b ↦ ?_; simp [fBilin_apply_f55 U hρ, hB a b]
  have hg0 : endoDeriv02 E (fBilin U ρ x g0I) = 0 :=
    h0 g0I fun a b ↦ (derivI_su2_g0_p2 k a b).1
  have hp2 : endoDeriv02 E (fBilin U ρ x p2I) = 0 :=
    h0 p2I fun a b ↦ (derivI_su2_g0_p2 k a b).2
  have hS : endoActML E (bilinToML (paperRicci (lc55 U ρ hρ) x)) = 0 := by
    rw [endoActML_bilinToML, paperRicci_eq_g0_sub_p2 U hρ x, endoDeriv02_sub_right,
      endoDeriv02_smul_right, endoDeriv02_smul_right, hg0, hp2, smul_zero, smul_zero, sub_self,
      bilinToML_zero]
  have hC : endoActML E (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) = 0 := by
    ext w; rw [weyl04_eq_sig U hρ x]
    simp only [endoActML_smul_right, endoActML_add_right, endoActML_sub_right, _root_.zero_apply,
      _root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul, endoActML_bilinSqML]
    by_cases hk : k = 0
    · subst hk
      have hs1 : endoDeriv02 E (fBilin U ρ x sig1I) = (-2 : ℝ) • fBilin U ρ x sig3I := by
        rw [show E = fEndo U ρ x (su2Mat 0) from rfl,
          endoDeriv02_fEndo_fBilin U hρ x (su2Mat 0) sig1I]
        refine bilinForm_ext_f55 U hρ fun a b ↦ ?_
        simp [fBilin_apply_f55 U hρ, su2Mat, (derivI_sig2_sigs a b).2.1]
      have hs2 : endoDeriv02 E (fBilin U ρ x sig2I) = 0 :=
        h0 sig2I fun a b ↦ (derivI_sig2_sigs a b).1
      have hs3 : endoDeriv02 E (fBilin U ρ x sig3I) = (2 : ℝ) • fBilin U ρ x sig1I := by
        rw [show E = fEndo U ρ x (su2Mat 0) from rfl,
          endoDeriv02_fEndo_fBilin U hρ x (su2Mat 0) sig3I]
        refine bilinForm_ext_f55 U hρ fun a b ↦ ?_
        simp [fBilin_apply_f55 U hρ, su2Mat, (derivI_sig2_sigs a b).2.2]
      rw [hs1, hs2, hs3]
      simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, zero_mul, mul_zero,
        add_zero, sub_zero]; ring
    · have hs1 := h0 sig1I fun a b ↦ (derivI_tau_sigs k hk a b).1
      have hs2 := h0 sig2I fun a b ↦ (derivI_tau_sigs k hk a b).2.1
      have hs3 := h0 sig3I fun a b ↦ (derivI_tau_sigs k hk a b).2.2
      rw [hs1, hs2, hs3]
      simp only [LinearMap.zero_apply, zero_mul, mul_zero, add_zero, sub_zero]
  exact ⟨hg0, hp2, hS, hC, endoActML_riemann_of_weyl_g0_p2 U hρ x E hC hg0 hp2⟩

private theorem trilin_f55_ext (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) {x : U}
    {L₁ L₂ : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x}
    (h : ∀ a b c d : Fin 5,
      metric55 U ρ hρ x (L₁ (f55 U ρ a x) (f55 U ρ b x) (f55 U ρ c x)) (f55 U ρ d x) =
      metric55 U ρ hρ x (L₂ (f55 U ρ a x) (f55 U ρ b x) (f55 U ρ c x)) (f55 U ρ d x)) :
    L₁ = L₂ := by
  refine (f55Basis U hρ x).ext fun a ↦ (f55Basis U hρ x).ext fun b ↦
    (f55Basis U hρ x).ext fun c ↦ ?_
  simp only [f55Basis_apply]
  refine sub_eq_zero.mp (((metric55 U ρ hρ).nondegenerate x).1 _ fun v ↦ ?_)
  rw [← sum_f55Proj_smul_f55 U hρ x v, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  simp only [ContinuousLinearMap.toBilinForm_apply, map_sub, LinearMap.sub_apply, map_smul,
    smul_eq_mul, h a b c d, sub_self, mul_zero]

private def pi0 (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x :=
  LinearMap.id - (f55Proj U ρ 2 x).toLinearMap.smulRight (f55 U ρ 2 x)

private theorem pi0_apply (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (u : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    pi0 U ρ x u = u - f55Proj U ρ 2 x u • f55 U ρ 2 x := rfl

private theorem fBilin_eq_zero_of_row2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    {M : Fin 5 → Fin 5 → ℤ} (h2 : ∀ b, M 2 b = 0) (v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    fBilin U ρ x M (f55 U ρ 2 x) v = 0 := by
  change ∑ a : Fin 5, ∑ b : Fin 5,
    (M a b : ℝ) * f55Proj U ρ a x (f55 U ρ 2 x) * f55Proj U ρ b x v = 0
  simp [f55Proj_f55 U hρ, h2]

private theorem fBilin_eq_zero_of_col2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    {M : Fin 5 → Fin 5 → ℤ} (h2 : ∀ a, M a 2 = 0) (u : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    fBilin U ρ x M u (f55 U ρ 2 x) = 0 := by
  change ∑ a : Fin 5, ∑ b : Fin 5,
    (M a b : ℝ) * f55Proj U ρ a x u * f55Proj U ρ b x (f55 U ρ 2 x) = 0
  simp [f55Proj_f55 U hρ, h2]

private theorem metric55_pi0_eq_g0 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    (metric55 U ρ hρ x).toBilinForm (pi0 U ρ x u) v = fBilin U ρ x g0I u v := by
  rw [metric55_eq_g0_add_p2 U hρ x, LinearMap.add_apply, pi0_apply, map_sub, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    p2Bilin_apply, p2Bilin_apply, f55Proj_f55 U hρ]
  have h02 : fBilin U ρ x g0I (f55 U ρ 2 x) v = 0 :=
    fBilin_eq_zero_of_row2 U hρ x (fun b ↦ by simp [g0I]) v
  simp only [h02, ↓reduceIte, mul_zero, sub_zero]; ring

private theorem metric55_pi0_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (a b : Fin 5) :
    metric55 U ρ hρ x (pi0 U ρ x (f55 U ρ a x)) (f55 U ρ b x) = (g0I a b : ℝ) := by
  rw [pi0_apply, f55Proj_f55 U hρ]
  fin_cases a <;> fin_cases b <;> simp [g0I, metric55_apply_f55 U hρ]

private def frameDecomp13 (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (c : ℝ)
    (P : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x)
    (gB : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x)) :
    TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ c • gB.wedgeEndo (P X) (P Y) -
      ∑ k : Fin 4, ((su2W k * ρ ^ 2 / 4) * fBilin U ρ x (su2Mat k) X Y) •
        fEndo U ρ x (su2Mat k))
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, gB.wedgeEndo_add_left, smul_add, mul_add,
        add_smul, Finset.sum_add_distrib]
      abel)
    (fun r X Y ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, gB.wedgeEndo_smul_left,
        Finset.smul_sum, smul_sub, smul_smul]
      congr 1; · module
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring)
    (fun _ _ _ ↦ by
      simp only [map_add, gB.wedgeEndo_add_right, smul_add, mul_add, add_smul,
        Finset.sum_add_distrib]
      abel)
    (fun r X Y ↦ by
      simp only [map_smul, smul_eq_mul, gB.wedgeEndo_smul_right, Finset.smul_sum, smul_sub,
        smul_smul]
      congr 1; · module
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring)

private theorem frameDecomp13_apply (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (c : ℝ)
    (P : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x)
    (gB : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x)) (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    frameDecomp13 U ρ x c P gB X Y =
      c • gB.wedgeEndo (P X) (P Y) -
        ∑ k : Fin 4, ((su2W k * ρ ^ 2 / 4) * fBilin U ρ x (su2Mat k) X Y) •
          fEndo U ρ x (su2Mat k) := rfl

private theorem metric55_fEndo_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (M : Fin 5 → Fin 5 → ℤ) (a d : Fin 5) :
    metric55 U ρ hρ x (fEndo U ρ x M (f55 U ρ a x)) (f55 U ρ d x) = (M a d : ℝ) := by
  rw [fEndo_f55 U hρ, map_sum]; simp [metric55_apply_f55 U hρ]

private theorem riemann_eq_decomp_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    paperRiemann (lc55 U ρ hρ) x =
      frameDecomp13 U ρ x (-(ρ ^ 2 / 4 : ℝ)) LinearMap.id (metric55 U ρ hρ x).toBilinForm := by
  refine trilin_f55_ext U hρ fun a b c d ↦ ?_
  have hL : metric55 U ρ hρ x
      (paperRiemann (lc55 U ρ hρ) x (f55 U ρ a x) (f55 U ρ b x) (f55 U ρ c x))
      (f55 U ρ d x) = riemann55 ρ a b c d := by
    simpa [paperRiemann04_apply] using paperRiemann04_f55 U hρ x a b c d
  rw [hL, riemann55_eq_I, frameDecomp13_apply]
  simp only [Fin.sum_univ_four, su2W, su2Mat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_add, map_smul, ContinuousLinearMap.toBilinForm_apply, wedgeEndo_apply,
    _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    metric55_apply_f55 U hρ, metric55_fEndo_f55 U hρ, fBilin_apply_f55 U hρ]
  have h := congrArg (Int.cast : ℤ → ℝ) (riemann_decompI_eq a b c d)
  push_cast [kdI] at h; linear_combination (ρ ^ 2 / 4 : ℝ) * h

private theorem weyl13_eq_decomp_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x =
      frameDecomp13 U ρ x (-(ρ ^ 2 / 2 : ℝ)) (pi0 U ρ x) (metric55 U ρ hρ x).toBilinForm := by
  refine trilin_f55_ext U hρ fun a b c d ↦ ?_
  have hL : metric55 U ρ hρ x
      (weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x (f55 U ρ a x) (f55 U ρ b x) (f55 U ρ c x))
      (f55 U ρ d x) = weyl55 ρ a b c d := by
    have hl := lower13_weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x
      ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x]
    rwa [lower13_apply, weyl04_f55 U hρ] at hl
  rw [hL, weyl55_eq_I, frameDecomp13_apply]
  simp only [Fin.sum_univ_four, su2W, su2Mat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_sub, map_add, map_smul, ContinuousLinearMap.toBilinForm_apply, wedgeEndo_apply,
    _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    metric55_pi0_f55 U hρ, metric55_fEndo_f55 U hρ, fBilin_apply_f55 U hρ]
  have h := congrArg (Int.cast : ℤ → ℝ) (weyl_decompI_eq a b c d)
  push_cast at h; linear_combination (ρ ^ 2 / 4 : ℝ) * h

private theorem curvatureActML_frameDecomp13 (U : Opens (Eucl 5)) (ρ : ℝ) (x : U) (c : ℝ)
    (P : TangentSpace 𝓘(ℝ, Eucl 5) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Eucl 5) x)
    (gB : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl 5) x))
    {k : ℕ} (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, Eucl 5) x) ℝ)
    (hsu2 : ∀ i : Fin 4, endoActML (fEndo U ρ x (su2Mat i)) T = 0)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (frameDecomp13 U ρ x c P gB) T X Y =
      c • endoActML (gB.wedgeEndo (P X) (P Y)) T := by
  rw [curvatureActML_def, frameDecomp13_apply, endoActML_sub_left, endoActML_smul_left,
    endoActML_sum_left]
  have hz : ∑ i : Fin 4, endoActML
      (((su2W i * ρ ^ 2 / 4) * fBilin U ρ x (su2Mat i) X Y) • fEndo U ρ x (su2Mat i)) T = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [endoActML_smul_left, hsu2 i, smul_zero]
  rw [hz, sub_zero]

private theorem curvatureActML_riemann_of_su2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    {k : ℕ} (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, Eucl 5) x) ℝ)
    (hsu2 : ∀ i : Fin 4, endoActML (fEndo U ρ x (su2Mat i)) T = 0)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (paperRiemann (lc55 U ρ hρ) x) T X Y =
      -(paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 4) •
        tachibanaML (metric55 U ρ hρ x).toBilinForm T X Y := by
  rw [riemann_eq_decomp_55 U hρ x, curvatureActML_frameDecomp13 U ρ x _ _ _ _ hsu2,
    LinearMap.id_apply, LinearMap.id_apply, paperScalar_55 U hρ, tachibanaML_def]

/-- `R · R = -(κ/4) Q(g, R)` (`main.tex` line 804). -/
theorem curvatureActML_riemann_riemann_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (paperRiemann (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y =
      -(paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 4) •
        tachibanaML (metric55 U ρ hρ x).toBilinForm
          (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y :=
  curvatureActML_riemann_of_su2 U hρ x _ (fun i ↦ (su2_endo_annihilates U hρ x i).2.2.2.2) X Y

/-- `R · C = -(κ/4) Q(g, C)` everywhere on `U`. -/
theorem curvatureActML_riemann_weyl_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (paperRiemann (lc55 U ρ hρ) x)
        (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y =
      -(paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 4) •
        tachibanaML (metric55 U ρ hρ x).toBilinForm
          (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y :=
  curvatureActML_riemann_of_su2 U hρ x _ (fun i ↦ (su2_endo_annihilates U hρ x i).2.2.2.1) X Y

/-- `R · S = -(κ/4) Q(g, S)` everywhere on `U`. -/
theorem curvatureActML_riemann_ricci_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (paperRiemann (lc55 U ρ hρ) x)
        (bilinToML (paperRicci (lc55 U ρ hρ) x)) X Y =
      -(paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 4) •
        tachibanaML (metric55 U ρ hρ x).toBilinForm
          (bilinToML (paperRicci (lc55 U ρ hρ) x)) X Y :=
  curvatureActML_riemann_of_su2 U hρ x _ (fun i ↦ (su2_endo_annihilates U hρ x i).2.2.1) X Y

private theorem endoDeriv02_wedge_pi0_g0 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    endoDeriv02 ((metric55 U ρ hρ x).toBilinForm.wedgeEndo (pi0 U ρ x X) (pi0 U ρ x Y))
        (fBilin U ρ x g0I) = 0 ∧
      endoDeriv02 ((metric55 U ρ hρ x).toBilinForm.wedgeEndo (pi0 U ρ x X) (pi0 U ρ x Y))
        (fBilin U ρ x p2I) = 0 := by
  let W0 := (metric55 U ρ hρ x).toBilinForm.wedgeEndo (pi0 U ρ x X) (pi0 U ρ x Y)
  have h2_pi0 (v : TangentSpace 𝓘(ℝ, Eucl 5) x) : f55Proj U ρ 2 x (pi0 U ρ x v) = 0 := by
    rw [pi0_apply, map_sub, map_smul, smul_eq_mul, f55Proj_f55 U hρ]; simp
  have h2_W0 (u : TangentSpace 𝓘(ℝ, Eucl 5) x) : f55Proj U ρ 2 x (W0 u) = 0 := by
    simp only [W0, wedgeEndo_apply, map_sub, map_smul, smul_eq_mul, h2_pi0, mul_zero, sub_self]
  have hp2 : endoDeriv02 W0 (fBilin U ρ x p2I) = 0 := by
    ext u v; rw [endoDeriv02_apply]; simp [p2Bilin_apply, h2_W0]
  have hg0_W0 (u v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      fBilin U ρ x g0I (W0 u) v = (metric55 U ρ hρ x).toBilinForm (W0 u) v := by
    have hpi : pi0 U ρ x (W0 u) = W0 u := by rw [pi0_apply, h2_W0, zero_smul, sub_zero]
    rw [← metric55_pi0_eq_g0 U hρ x (W0 u) v, hpi]
  have hsym : (fBilin U ρ x g0I).IsSymm := isSymm_fBilin U ρ x g0I (by decide)
  have hg0 : endoDeriv02 W0 (fBilin U ρ x g0I) = 0 := by
    refine LinearMap.endoDeriv02_eq_zero_of_skew fun u v ↦ ?_
    rw [hg0_W0 u v, hsym.eq u (W0 v), hg0_W0 v u]
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [(metric55 U ρ hρ).apply_comm x (W0 v) u]
    simpa only [ContinuousLinearMap.toBilinForm_apply] using
      (⟨fun a b ↦ (metric55 U ρ hρ).apply_comm x a b⟩ :
        (metric55 U ρ hρ x).toBilinForm.IsSymm).wedgeEndo_skew (pi0 U ρ x X) (pi0 U ρ x Y) u v
  exact ⟨hg0, hp2⟩

/-- `C · S = 0` (`main.tex` line 806). -/
theorem curvatureActML_weyl_ricci_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        (bilinToML (paperRicci (lc55 U ρ hρ) x)) X Y = 0 := by
  rw [weyl13_eq_decomp_55 U hρ x, curvatureActML_frameDecomp13 U ρ x _ _ _ _
    (fun i ↦ (su2_endo_annihilates U hρ x i).2.2.1)]
  obtain ⟨hg0, hp2⟩ := endoDeriv02_wedge_pi0_g0 U hρ x X Y
  rw [endoActML_bilinToML, paperRicci_eq_g0_sub_p2 U hρ x, endoDeriv02_sub_right,
    endoDeriv02_smul_right, endoDeriv02_smul_right, hg0, hp2, smul_zero, smul_zero, sub_self,
    bilinToML_zero, smul_zero]

/-- `C · C = C · R` (`main.tex` line 807). -/
theorem curvatureActML_weyl_weyl_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y =
      curvatureActML (weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y := by
  have hsub : curvatureActML (weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
      (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x -
        weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y = 0 := by
    rw [weyl13_eq_decomp_55 U hρ x, curvatureActML_frameDecomp13 U ρ x _ _ _ _ (fun i ↦ by
      have hs := su2_endo_annihilates U hρ x i
      rw [endoActML_sub_right, hs.2.2.2.2, hs.2.2.2.1, sub_self])]
    obtain ⟨hg0, hp2⟩ := endoDeriv02_wedge_pi0_g0 U hρ x X Y
    rw [endoActML_riemann_sub_weyl_of_g0_p2 U hρ x _ hg0 hp2, smul_zero]
  rw [curvatureActML_sub_right] at hsub; exact (sub_eq_zero.mp hsub).symm

private theorem endoDeriv02_W0_eq_g0_of_zero2 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) (M : Fin 5 → Fin 5 → ℤ)
    (hr2 : ∀ b, M 2 b = 0) (hc2 : ∀ a, M a 2 = 0) :
    endoDeriv02 ((metric55 U ρ hρ x).toBilinForm.wedgeEndo (pi0 U ρ x X) (pi0 U ρ x Y))
        (fBilin U ρ x M) =
      endoDeriv02 ((fBilin U ρ x g0I).wedgeEndo X Y) (fBilin U ρ x M) := by
  have hpiL (u v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      fBilin U ρ x M (pi0 U ρ x u) v = fBilin U ρ x M u v := by
    rw [pi0_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      fBilin_eq_zero_of_row2 U hρ x hr2 v, smul_zero, sub_zero]
  have hpiR (u v : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      fBilin U ρ x M u (pi0 U ρ x v) = fBilin U ρ x M u v := by
    rw [pi0_apply, map_sub, map_smul, fBilin_eq_zero_of_col2 U hρ x hc2 u, smul_zero, sub_zero]
  ext u v
  simp only [endoDeriv02_apply, wedgeEndo_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, metric55_pi0_eq_g0 U hρ x, hpiL, hpiR]

/-- `C · R = -(1/3) Q(S, C) - (κ/3) Q(g, C)` (`main.tex` line 805). -/
theorem curvatureActML_weyl_riemann_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y =
      -(1 / 3 : ℝ) • tachibanaML (paperRicci (lc55 U ρ hρ) x)
          (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y -
        (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 3) •
          tachibanaML (metric55 U ρ hρ x).toBilinForm
            (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y := by
  rw [← curvatureActML_weyl_weyl_55 U hρ x X Y, weyl13_eq_decomp_55 U hρ x,
    curvatureActML_frameDecomp13 U ρ x _ _ _ _ (fun i ↦ (su2_endo_annihilates U hρ x i).2.2.2.1)]
  have heq :
      endoActML ((metric55 U ρ hρ x).toBilinForm.wedgeEndo (pi0 U ρ x X) (pi0 U ρ x Y))
          (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) =
        tachibanaML (fBilin U ρ x g0I) (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y := by
    have h1 := endoDeriv02_W0_eq_g0_of_zero2 U hρ x X Y sig1I (by decide) (by decide)
    have h2 := endoDeriv02_W0_eq_g0_of_zero2 U hρ x X Y sig2I (by decide) (by decide)
    have h3 := endoDeriv02_W0_eq_g0_of_zero2 U hρ x X Y sig3I (by decide) (by decide)
    ext w; rw [tachibanaML_def, weyl04_eq_sig U hρ x]
    simp only [endoActML_smul_right, endoActML_add_right, endoActML_sub_right, _root_.smul_apply,
      _root_.add_apply, _root_.sub_apply, smul_eq_mul, endoActML_bilinSqML, h1, h2, h3]
  have hlin : -(ρ ^ 2 / 2 : ℝ) • fBilin U ρ x g0I =
      -(1 / 3 : ℝ) • paperRicci (lc55 U ρ hρ) x -
        (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 3) •
          (metric55 U ρ hρ x).toBilinForm := by
    rw [paperRicci_eq_g0_sub_p2 U hρ x, paperScalar_55 U hρ, metric55_eq_g0_add_p2 U hρ x]
    ext u v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [heq, ← tachibanaML_smul_left, hlin, tachibanaML_sub_left, tachibanaML_smul_left,
    tachibanaML_smul_left]

/-- `R · C - C · R = (1/3) Q(S, R) + (κ/12) Q(g, R)` (`main.tex` line 808). -/
theorem curvatureActML_riemann_weyl_sub_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (X Y : TangentSpace 𝓘(ℝ, Eucl 5) x) :
    curvatureActML (paperRiemann (lc55 U ρ hρ) x)
          (weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y -
        curvatureActML (weyl13 (metric55 U ρ hρ) (lc55 U ρ hρ) x)
          (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y =
      (1 / 3 : ℝ) • tachibanaML (paperRicci (lc55 U ρ hρ) x)
          (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y +
        (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 12) •
          tachibanaML (metric55 U ρ hρ x).toBilinForm
            (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y := by
  have hlin : (1 / 3 : ℝ) • paperRicci (lc55 U ρ hρ) x +
      (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 12) •
        (metric55 U ρ hρ x).toBilinForm =
      (ρ ^ 2 / 4 : ℝ) • (fBilin U ρ x g0I - fBilin U ρ x p2I) := by
    rw [paperRicci_eq_g0_sub_p2 U hρ x, paperScalar_55 U hρ, metric55_eq_g0_add_p2 U hρ x]
    ext u v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hdiff :
      tachibanaML ((1 / 3 : ℝ) • paperRicci (lc55 U ρ hρ) x +
        (paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x / 12) •
          (metric55 U ρ hρ x).toBilinForm)
        (paperRiemann04 (metric55 U ρ hρ) (lc55 U ρ hρ) x -
          weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x) X Y = 0 := by
    rw [hlin, tachibanaML_smul_left, riemann04_sub_weyl04_eq U hρ x, tachibanaML_smul_right,
      tachibanaML_kulkarniNomizu_self ((isSymm_fBilin U ρ x g0I (by decide)).sub
        (isSymm_fBilin U ρ x p2I (by decide))), smul_zero, smul_zero]
  rw [tachibanaML_sub_right, tachibanaML_add_left, tachibanaML_smul_left, tachibanaML_smul_left,
    tachibanaML_add_left, tachibanaML_smul_left, tachibanaML_smul_left] at hdiff
  rw [curvatureActML_riemann_weyl_55 U hρ x X Y, curvatureActML_weyl_riemann_55 U hρ x X Y]
  ext w; have hev := DFunLike.congr_fun hdiff w
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
    smul_eq_mul, paperScalar_55 U hρ] at hev ⊢
  linarith

/-! ### 3. Corrected Quadratic Kulkarni–Nomizu Dependency Relations -/

/-- Quadratic Ricci relation `S ∧ S - κ g ∧ S + (κ²/4) g ∧ g = 0` (corrected from `main.tex`
line 821, which omitted the factor `2` in `g ∧ S`). -/
theorem kulkarniNomizu_ricci_ricci_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    let κ := paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x
    let gB := (metric55 U ρ hρ x).toBilinForm
    let S := paperRicci (lc55 U ρ hρ) x
    kulkarniNomizu S S - κ • kulkarniNomizu gB S + (κ ^ 2 / 4) • kulkarniNomizu gB gB = 0 := by
  ext u v w z
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_eq_mul, paperScalar_55 U hρ, metric55_eq_g0_add_p2 U hρ x, paperRicci_eq_g0_sub_p2 U hρ x,
    kulkarniNomizu_apply, p2Bilin_apply]
  ring

/-- Corrected generalized-Roter Kulkarni–Nomizu dependency relation (`main.tex` lines 825–826). -/
theorem kulkarniNomizu_genRoter_dependency_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U)
    (L₁ L₂ L₃ L₄ : ℝ) :
    let κ := paperScalar (metric55 U ρ hρ) (lc55 U ρ hρ) x
    let gB := (metric55 U ρ hρ x).toBilinForm
    let S := paperRicci (lc55 U ρ hρ) x
    let S2 := paperRicciSq (metric55 U ρ hρ) (lc55 U ρ hρ) x
    L₁ • kulkarniNomizu S S + L₂ • kulkarniNomizu S S2 + L₃ • kulkarniNomizu gB S +
      L₄ • kulkarniNomizu gB S2 -
      (3 / 4 * L₃ * κ + 1 / 2 * L₁ * κ ^ 2 + 1 / 8 * L₄ * κ ^ 2 + 1 / 8 * L₂ * κ ^ 3) •
        kulkarniNomizu gB gB +
      (4 / κ ^ 3 * L₃ + 4 / κ ^ 2 * L₁ - 2 / κ ^ 2 * L₄) • kulkarniNomizu S2 S2 = 0 := by
  have hκ : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  ext u v w z
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_eq_mul, paperScalar_55 U hρ, metric55_eq_g0_add_p2 U hρ x, paperRicci_eq_g0_sub_p2 U hρ x,
    paperRicciSq_eq_g0_add_p2 U hρ x, kulkarniNomizu_apply, p2Bilin_apply]
  field_simp [hκ]; ring

end

end Papers.arxiv_1405_2181
