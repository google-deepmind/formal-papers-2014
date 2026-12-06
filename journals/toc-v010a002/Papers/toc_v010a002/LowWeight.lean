module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import Papers.toc_v010a002.LowWeightRegular
public import Papers.toc_v010a002.Regularity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Weight Approximators for Arbitrary Low-Degree PTFs (Section 4.2 & Theorem 1.2)

Combines Theorem 1.1 (`Papers.toc_v010a002.Regularity`) and Lemma 4.1
(`Papers.toc_v010a002.LowWeightRegular`) via recursive decision-tree polynomial composition to
prove Theorem 1.2 of Diakonikolas–Servedio–Tan–Wan (`toc-v010a002`) strictly under standard Lean
axioms.
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset
open scoped BigOperators

section Theorem12

/-! ### Section 4.2: Combining leaf approximators along a decision tree -/

/-- `HasIntCoeffs` is closed under addition. -/
theorem hasIntCoeffs_add {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : (ι → Bool) → ℝ}
    (hp : HasIntCoeffs p) (hq : HasIntCoeffs q) : HasIntCoeffs (p + q) := fun S ↦ by
  obtain ⟨zp, hzp⟩ := hp S
  obtain ⟨zq, hzq⟩ := hq S
  refine ⟨zp + zq, ?_⟩
  change fourierCoeff (fun x ↦ p x + q x) S = _
  rw [fourierCoeff_add, hzp, hzq, Int.cast_add]

/-- `HasIntCoeffs` is closed under pointwise multiplication (`chi S * chi T = chi (symmDiff S T)`).
-/
theorem hasIntCoeffs_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : (ι → Bool) → ℝ}
    (hp : HasIntCoeffs p) (hq : HasIntCoeffs q) : HasIntCoeffs (fun x ↦ p x * q x) := by
  classical
  choose zp hzp using hp
  choose zq hzq using hq
  intro T
  refine ⟨∑ S : Finset ι, ∑ R : Finset ι with symmDiff S R = T, zp S * zq R, ?_⟩
  have hexp : (fun x ↦ p x * q x) = fun x ↦ ∑ U : Finset ι,
      (∑ S : Finset ι, ∑ R : Finset ι with symmDiff S R = U, (zp S : ℝ) * (zq R : ℝ)) *
        chi ℝ U x := by
    funext x
    rw [← sum_fourierCoeff_mul_chi p x, ← sum_fourierCoeff_mul_chi q x, Finset.sum_mul_sum]
    have hterm : ∀ S R : Finset ι,
        fourierCoeff p S * chi ℝ S x * (fourierCoeff q R * chi ℝ R x) =
        ((zp S : ℝ) * (zq R : ℝ)) * chi ℝ (symmDiff S R) x := fun S R ↦ by
      rw [hzp S, hzq R]
      have hchi : chi ℝ S x * chi ℝ R x = chi ℝ (symmDiff S R) x := chi_mul_chi S R x
      calc (zp S : ℝ) * chi ℝ S x * ((zq R : ℝ) * chi ℝ R x)
          = ((zp S : ℝ) * (zq R : ℝ)) * (chi ℝ S x * chi ℝ R x) := by ring
        _ = ((zp S : ℝ) * (zq R : ℝ)) * chi ℝ (symmDiff S R) x := by rw [hchi]
    simp_rw [hterm]
    have hgroup : ∀ S : Finset ι,
        ∑ R : Finset ι, ((zp S : ℝ) * (zq R : ℝ)) * chi ℝ (symmDiff S R) x =
        ∑ U : Finset ι,
          (∑ R : Finset ι with symmDiff S R = U, (zp S : ℝ) * (zq R : ℝ)) * chi ℝ U x := by
      intro S
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun R ↦ symmDiff S R) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      rw [(Finset.mem_filter.1 hR).2]
    simp_rw [hgroup]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [← Finset.sum_mul]
  rw [hexp, fourierCoeff_sum_mul_chi]
  push_cast
  rfl

/-- Combine leaf polynomials along a decision tree `t`: at internal node `i`, multiply the
`false`-branch by `(1 + signVal (x i))` and the `true`-branch by `(1 - signVal (x i))`. -/
@[expose] noncomputable def combineTree {ι : Type*} (qLeaf : PTFLeaf ι → (ι → Bool) → ℝ) :
    DecisionTree ι (PTFLeaf ι) → (ι → Bool) → ℝ
  | .leaf L => qLeaf L
  | .node i t₀ t₁ => fun x ↦
      (1 + signVal (x i)) * combineTree qLeaf t₀ x +
      (1 - signVal (x i)) * combineTree qLeaf t₁ x

/-- Predicate asserting a property `P` holds for every leaf of a decision tree. -/
@[expose] def AllLeaves {ι β : Type*} (P : β → Prop) : DecisionTree ι β → Prop
  | .leaf b => P b
  | .node _ t₀ t₁ => AllLeaves P t₀ ∧ AllLeaves P t₁

/-- Degree bound for `combineTree`: if every leaf polynomial has degree `≤ d`, then
`combineTree qLeaf t` has degree `≤ d + t.depth`. -/
private theorem combineTree_mem_lowDegree {ι : Type*} [Finite ι] {d : ℕ}
    {qLeaf : PTFLeaf ι → (ι → Bool) → ℝ} {t : DecisionTree ι (PTFLeaf ι)}
    (hdeg : AllLeaves (fun L ↦ qLeaf L ∈ lowDegree ℝ ι d) t) :
    combineTree qLeaf t ∈ lowDegree ℝ ι (d + t.depth) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  induction t with
  | leaf L => simpa [combineTree, DecisionTree.depth, AllLeaves] using hdeg
  | node i t₀ t₁ ih₀ ih₁ =>
    have hchi : (fun x : ι → Bool ↦ signVal (x i)) = chi ℝ {i} := by
      funext x; simp [chi]; cases x i <;> simp [signVal]
    have hchi_deg : chi ℝ ({i} : Finset ι) ∈ lowDegree ℝ ι 1 := by
      rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
      intro S hS
      have hne : ({i} : Finset ι) ≠ S := by intro h; subst h; simp at hS
      rw [fourierCoeff_chi, ite_eq_right hne]
    have h1p : (fun x : ι → Bool ↦ 1 + signVal (x i)) ∈ lowDegree ℝ ι 1 := by
      have heq : (fun x : ι → Bool ↦ 1 + signVal (x i)) = (fun _ ↦ (1 : ℝ)) + chi ℝ {i} := by
        funext x; simp only [Pi.add_apply]; rw [← hchi]
      rw [heq]; exact Submodule.add_mem _ (const_mem_lowDegree 1 1) hchi_deg
    have h1m : (fun x : ι → Bool ↦ 1 - signVal (x i)) ∈ lowDegree ℝ ι 1 := by
      have heq : (fun x : ι → Bool ↦ 1 - signVal (x i)) = (fun _ ↦ (1 : ℝ)) - chi ℝ {i} := by
        funext x; simp only [Pi.sub_apply]; rw [← hchi]
      rw [heq]; exact Submodule.sub_mem _ (const_mem_lowDegree 1 1) hchi_deg
    have ht0 := mul_mem_lowDegree h1p (ih₀ hdeg.1)
    have ht1 := mul_mem_lowDegree h1m (ih₁ hdeg.2)
    have hle0 : 1 + (d + t₀.depth) ≤ d + (DecisionTree.node i t₀ t₁).depth := by
      simp only [DecisionTree.depth]; omega
    have hle1 : 1 + (d + t₁.depth) ≤ d + (DecisionTree.node i t₀ t₁).depth := by
      simp only [DecisionTree.depth]; omega
    exact Submodule.add_mem _ (lowDegree_mono hle0 ht0) (lowDegree_mono hle1 ht1)

/-- Integer coefficients are preserved by `combineTree`. -/
private theorem hasIntCoeffs_combineTree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {qLeaf : PTFLeaf ι → (ι → Bool) → ℝ} {t : DecisionTree ι (PTFLeaf ι)}
    (hint : AllLeaves (fun L ↦ HasIntCoeffs (qLeaf L)) t) :
    HasIntCoeffs (combineTree qLeaf t) := by
  induction t with
  | leaf L => exact hint
  | node i t₀ t₁ ih₀ ih₁ =>
    have hchi : (fun x : ι → Bool ↦ signVal (x i)) = chi ℝ {i} := by
      funext x; simp [chi]; cases x i <;> simp [signVal]
    have h1p : HasIntCoeffs (fun x : ι → Bool ↦ 1 + signVal (x i)) := by
      intro S
      have heq : (fun x : ι → Bool ↦ 1 + signVal (x i)) = fun x ↦ (1 : ℝ) + chi ℝ {i} x := by
        funext x; rw [← hchi]
      rw [heq, fourierCoeff_add, fourierCoeff_const, fourierCoeff_chi]
      by_cases h1 : S = ∅
      · subst h1; refine ⟨1, ?_⟩; simp
      · by_cases h2 : ({i} : Finset ι) = S
        · subst h2; refine ⟨1, ?_⟩; simp [h1]
        · refine ⟨0, ?_⟩; simp [h1, h2]
    have h1m : HasIntCoeffs (fun x : ι → Bool ↦ 1 - signVal (x i)) := by
      intro S
      have heq : (fun x : ι → Bool ↦ 1 - signVal (x i)) = fun x ↦ (1 : ℝ) - chi ℝ {i} x := by
        funext x; rw [← hchi]
      rw [heq, fourierCoeff_sub, fourierCoeff_const, fourierCoeff_chi]
      by_cases h1 : S = ∅
      · subst h1; refine ⟨1, ?_⟩; simp
      · by_cases h2 : ({i} : Finset ι) = S
        · subst h2; refine ⟨-1, ?_⟩; simp [h1]
        · refine ⟨0, ?_⟩; simp [h1, h2]
    exact hasIntCoeffs_add (hasIntCoeffs_mul h1p (ih₀ hint.1))
      (hasIntCoeffs_mul h1m (ih₁ hint.2))

/-- Weight bound for `combineTree`: by Parseval and orthogonality of `(1 + x_i)` and `(1 - x_i)`,
`polyWeight (combineTree qLeaf t) ≤ 8 ^ t.depth * W` (hence `≤ 2 ^ (4 * t.depth) * W`). -/
private theorem polyWeight_combineTree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {qLeaf : PTFLeaf ι → (ι → Bool) → ℝ} {W : ℝ} (hW : 0 ≤ W)
    {t : DecisionTree ι (PTFLeaf ι)}
    (hw : AllLeaves (fun L ↦ polyWeight (qLeaf L) ≤ W) t) :
    polyWeight (combineTree qLeaf t) ≤ (8 : ℝ) ^ t.depth * W := by
  induction t with
  | leaf L => simpa [combineTree, DecisionTree.depth, AllLeaves] using hw
  | node i t₀ t₁ ih₀ ih₁ =>
    have hpw : ∀ g : (ι → Bool) → ℝ, polyWeight g = 𝔼 x, g x ^ 2 := polyWeight_eq_expect_sq
    rw [hpw]
    have hpt : ∀ x : ι → Bool,
        combineTree qLeaf (.node i t₀ t₁) x ^ 2 ≤
          4 * combineTree qLeaf t₀ x ^ 2 + 4 * combineTree qLeaf t₁ x ^ 2 := by
      intro x
      dsimp [combineTree]
      cases x i <;> simp [signVal_false, signVal_true]
      · nlinarith [sq_nonneg (combineTree qLeaf t₁ x)]
      · nlinarith [sq_nonneg (combineTree qLeaf t₀ x)]
    have hexp : (𝔼 x : ι → Bool, combineTree qLeaf (.node i t₀ t₁) x ^ 2) ≤
        4 * polyWeight (combineTree qLeaf t₀) + 4 * polyWeight (combineTree qLeaf t₁) := by
      calc 𝔼 x : ι → Bool, combineTree qLeaf (.node i t₀ t₁) x ^ 2
          ≤ 𝔼 x : ι → Bool, (4 * combineTree qLeaf t₀ x ^ 2 + 4 * combineTree qLeaf t₁ x ^ 2) :=
            expect_le_expect fun x _ ↦ hpt x
        _ = 4 * (𝔼 x, combineTree qLeaf t₀ x ^ 2) + 4 * (𝔼 x, combineTree qLeaf t₁ x ^ 2) := by
            rw [expect_add_distrib, ← mul_expect, ← mul_expect]
        _ = 4 * polyWeight (combineTree qLeaf t₀) + 4 * polyWeight (combineTree qLeaf t₁) := by
            rw [← hpw, ← hpw]
    have hd0 : (8 : ℝ) ^ t₀.depth ≤ (8 : ℝ) ^ max t₀.depth t₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hd1 : (8 : ℝ) ^ t₁.depth ≤ (8 : ℝ) ^ max t₀.depth t₁.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have h0 := (ih₀ hw.1).trans (mul_le_mul_of_nonneg_right hd0 hW)
    have h1 := (ih₁ hw.2).trans (mul_le_mul_of_nonneg_right hd1 hW)
    rw [DecisionTree.depth, pow_succ]
    linarith

/-- Splitting an expectation over the uniform Boolean cube on coordinate `i`:
`𝔼 x, g x = (𝔼 x, g (update x i false) + 𝔼 x, g (update x i true)) / 2`. -/
private theorem expect_split_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (g : (ι → Bool) → ℝ) :
    (𝔼 x : ι → Bool, g x) =
      ((𝔼 x : ι → Bool, g (Function.update x i false)) +
        (𝔼 x : ι → Bool, g (Function.update x i true))) / 2 := by
  let flip (x : ι → Bool) : ι → Bool := Function.update x i (!x i)
  have hflip_inv : Function.Involutive flip := fun x ↦ by
    funext j; by_cases hj : j = i <;> simp [flip, hj]
  have havg : (𝔼 x : ι → Bool, g x) =
      𝔼 x : ι → Bool, (g x + g (flip x)) / 2 := by
    have h1 : 𝔼 x : ι → Bool, g (flip x) = 𝔼 x : ι → Bool, g x :=
      Fintype.expect_equiv hflip_inv.toPerm (fun x ↦ g (flip x)) g fun _ ↦ rfl
    rw [← expect_div, expect_add_distrib, h1]
    ring
  rw [havg, ← expect_div, ← expect_add_distrib]
  congr 1
  refine expect_congr rfl fun x _ ↦ ?_
  cases hxi : x i
  · have h1 : Function.update x i false = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [hj]
    have h2 : Function.update x i true = flip x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [flip, hxi]
      · simp [flip, hj]
    rw [h1, h2]
  · have h1 : Function.update x i true = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hxi]
      · simp [hj]
    have h2 : Function.update x i false = flip x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [flip, hxi]
      · simp [flip, hj]
    rw [h1, h2, add_comm]

/-- If `fourierCoeff q T = 0` whenever `T ∩ S ≠ ∅`, then `q` ignores coordinates in `S`. -/
private theorem restrictPoly_eq_self_of_fourierCoeff_disjoint {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (S : Finset ι) (ρ : ι → Bool) {q : (ι → Bool) → ℝ}
    (hq : ∀ T : Finset ι, ¬ Disjoint T S → fourierCoeff q T = 0) (x : ι → Bool) :
    q (Sᶜ.piecewise x ρ) = q x := by
  rw [← sum_fourierCoeff_mul_chi q (Sᶜ.piecewise x ρ), ← sum_fourierCoeff_mul_chi q x]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hd : Disjoint T S
  · congr 1
    unfold chi
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiS : i ∉ S := Finset.disjoint_left.1 hd hi
    have hiSc : i ∈ Sᶜ := Finset.mem_compl.2 hiS
    simp [Finset.piecewise, hiSc]
  · rw [hq T hd, zero_mul, zero_mul]

/-- **Theorem 1.2** (`paper.md:496`, explicit form): for every `d ≥ 1`, every degree-`d` PTF
`f : (Fin n → Bool) → Bool`, and every `ε > 0`, let `τ = tau41 d (ε / 2)` and
`D = depthBound d τ`. Then there exists an integer-coefficient polynomial `q` of degree
`≤ d + D` and weight
`polyWeight q ≤ 2 ^ (4 * D) * (max n 1) ^ d * (constW41 * (2 * d) / ε) ^ (18 * d)`
such that `ptfDist f (signRound q) ≤ ε`. -/
theorem theorem_1_2 {n d : ℕ} (hd : 1 ≤ d) {f : (Fin n → Bool) → Bool} (hf : IsPTF d f)
    {ε : ℝ} (hε0 : 0 < ε) :
    let τ := tau41 d (ε / 2)
    let D := depthBound d τ
    ∃ q : (Fin n → Bool) → ℝ,
      q ∈ lowDegree ℝ (Fin n) (d + D) ∧
      HasIntCoeffs q ∧
      polyWeight q ≤ (2 : ℝ) ^ (4 * D) * (max (n : ℝ) 1) ^ d *
        (constW41 * (2 * (d : ℝ)) / ε) ^ (18 * d) ∧
      ptfDist f (signRound q) ≤ ε := by
  classical
  intro τ D
  by_cases hε1 : 1 < ε
  · refine ⟨0, Submodule.zero_mem _, fun S ↦ ⟨0, by simp [fourierCoeff]⟩, ?_, ?_⟩
    · rw [show (0 : (Fin n → Bool) → ℝ) = fun _ ↦ 0 from rfl, polyWeight_const]
      have hcw : 0 ≤ constW41 := le_trans zero_le_one constW41_ge_one
      norm_num
      positivity
    · exact (ptfDist_le_one _ _).trans hε1.le
  push Not at hε1
  obtain ⟨p₀, hp₀_deg, hp₀_rep⟩ := hf
  have hp₀_mem : p₀ ∈ lowDegree ℝ (Fin n) d :=
    mem_lowDegree_iff_fourierCoeff_eq_zero.2 fun S hS ↦
      hp₀_deg S (by simp [not_le.2 hS])
  have hrep₀ : RepresentsPTF p₀ f := fun x ↦ by
    have h := hp₀_rep x
    unfold signRound
    cases hf : f x
    · rw [hf, signVal_false, one_mul] at h
      simp [not_lt.2 h.le]
    · rw [hf, signVal_true, neg_one_mul, neg_pos] at h
      simp [h]
  have hε2_pos : 0 < ε / 2 := by linarith
  have hε2_le1 : ε / 2 ≤ 1 := by linarith
  have hτ0 : 0 < τ := tau41_pos hd hε2_pos
  have hτ1 : τ ≤ 1 := tau41_le_one hd hε2_pos hε2_le1
  have hτ_le_half : τ ≤ ε / 2 := tau41_le_self hd hε2_pos hε2_le1
  -- Invoke Theorem 1.1 with parameter `τ`.
  obtain ⟨T, hvalid, hallDeg, hdepth, hgood_mass⟩ := theorem_1_1 hd hτ0 hp₀_mem hrep₀
  let Wleaf : ℝ := (max (n : ℝ) 1) ^ d * (constW41 * (2 * (d : ℝ)) / ε) ^ (18 * d)
  have hWleaf_ge1 : 1 ≤ Wleaf := by
    dsimp [Wleaf]
    have h1 : (1 : ℝ) ≤ max (n : ℝ) 1 := le_max_right _ _
    have h2 : (1 : ℝ) ≤ constW41 * (2 * (d : ℝ)) / ε := by
      rw [one_le_div hε0]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
      nlinarith [constW41_ge_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
  have hWleaf_nn : 0 ≤ Wleaf := le_trans zero_le_one hWleaf_ge1
  -- Build a leaf approximator for ANY `PTFLeaf (Fin n)`.
  have hex_q : ∀ L : PTFLeaf (Fin n), ∃ qL : (Fin n → Bool) → ℝ,
      qL ∈ lowDegree ℝ (Fin n) d ∧
      HasIntCoeffs qL ∧
      (∀ S : Finset (Fin n), S ≠ ∅ → fourierCoeff L.poly S = 0 → fourierCoeff qL S = 0) ∧
      polyWeight qL ≤ Wleaf ∧
      (L.poly ∈ lowDegree ℝ (Fin n) d → RepresentsPTF L.poly L.func → IsGoodLeaf τ L →
        ptfDist L.func (signRound qL) ≤ ε / 2) := by
    intro L
    by_cases hcond : L.poly ∈ lowDegree ℝ (Fin n) d ∧ RepresentsPTF L.poly L.func ∧ IsGoodLeaf τ L
    · obtain ⟨hLdeg, hLrep, hLgood⟩ := hcond
      rcases hLgood with hreg | hclose
      · -- `τ`-regular leaf polynomial `L.poly`.
        rcases (variance_nonneg L.poly).eq_or_lt with hv0 | hvpos
        · let c : Bool := signRound L.poly (fun _ ↦ false)
          let qL : (Fin n → Bool) → ℝ := fun _ ↦ if c then -1 else 1
          refine ⟨qL, const_mem_lowDegree _ _, ?_, ?_, ?_, fun _ _ _ ↦ ?_⟩
          · intro S
            by_cases hS : S = ∅
            · subst hS; exact ⟨if c then -1 else 1,
              by dsimp [qL]; rw [fourierCoeff_const, ite_eq_left rfl]; split_ifs <;> simp⟩
            · exact ⟨0, by dsimp [qL]; rw [fourierCoeff_const, ite_eq_right hS]; simp⟩
          · intro S hS _; dsimp [qL]; rw [fourierCoeff_const, ite_eq_right hS]
          · have hw : polyWeight qL = 1 := by
              dsimp [qL]; rw [polyWeight_const]; split_ifs <;> norm_num
            rw [hw]; exact hWleaf_ge1
          · have hp_const : ∀ x, L.poly x = L.poly (fun _ ↦ false) := by
              have hsq : 𝔼 x, (L.poly x - 𝔼 y, L.poly y) ^ 2 = 0 := hv0.symm
              have hall := (Fintype.expect_eq_zero_iff_of_nonneg fun _ ↦ sq_nonneg _).1 hsq
              intro x
              have h1 : L.poly x - 𝔼 y, L.poly y = 0 := sq_eq_zero_iff.1 (congrFun hall x)
              have h2 : L.poly (fun _ ↦ false) - 𝔼 y, L.poly y = 0 :=
                sq_eq_zero_iff.1 (congrFun hall (fun _ ↦ false))
              linarith
            have heq : L.func = signRound qL := by
              funext x
              have h1 : signRound L.poly x = L.func x := hLrep x
              have h2 : signRound L.poly x = c := by simp [c, signRound_apply, hp_const x]
              have h3 : signRound qL x = c := by dsimp [qL]; cases c <;> simp
              rw [← h1, h2, h3]
            rw [heq, ptfDist_self]; positivity
        · let s : ℝ := √(variance L.poly)
          have hs_pos : 0 < s := Real.sqrt_pos.2 hvpos
          let p1 : (Fin n → Bool) → ℝ := fun x ↦ s⁻¹ * L.poly x
          have hp1_deg : p1 ∈ lowDegree ℝ (Fin n) d := Submodule.smul_mem _ s⁻¹ hLdeg
          have hp1_var : variance p1 = 1 := by
            dsimp [p1]; rw [variance_const_mul, inv_pow, Real.sq_sqrt hvpos.le,
              inv_mul_cancel₀ hvpos.ne']
          have hp1_reg : IsRegular τ p1 := (isRegular_const_mul (inv_ne_zero hs_pos.ne')).2 hreg
          have hsign_p1 : signRound p1 = L.func := by
            funext x
            rw [← hLrep x]
            dsimp [p1]
            exact decide_eq_decide.2 (mul_neg_iff.trans (by
              have hinv : 0 < s⁻¹ := inv_pos.2 hs_pos
              constructor
              · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
                · exact hneg
                · linarith
              · intro hneg; exact Or.inl ⟨hinv, hneg⟩))
          obtain ⟨qL, hqL_deg, hqL_int, _, hqL_zero, hqL_w, hqL_dist⟩ :=
            lemma_4_1 hd hε2_pos hε2_le1 hp1_deg hp1_var hp1_reg
          rw [hsign_p1] at hqL_dist
          refine ⟨qL, hqL_deg, hqL_int, ?_, ?_, fun _ _ _ ↦ hqL_dist⟩
          · intro S hS h0
            refine hqL_zero S hS ?_
            dsimp [p1]; rw [fourierCoeff_const_mul, h0, mul_zero]
          · refine hqL_w.trans ?_
            dsimp [Wleaf]
            have hdiv : constW41 * (d : ℝ) / (ε / 2) = constW41 * (2 * (d : ℝ)) / ε := by ring
            rw [hdiv]
            have hnle : (n : ℝ) ^ d ≤ (max (n : ℝ) 1) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_left _ _) d
            have hcw : 0 ≤ constW41 := le_trans zero_le_one constW41_ge_one
            exact mul_le_mul_of_nonneg_right hnle (by positivity)
      · -- `τ`-close to a constant `c`.
        obtain ⟨c, hc⟩ := hclose
        let qL : (Fin n → Bool) → ℝ := fun _ ↦ if c then -1 else 1
        refine ⟨qL, const_mem_lowDegree _ _, ?_, ?_, ?_, fun _ _ _ ↦ ?_⟩
        · intro S
          by_cases hS : S = ∅
          · subst hS; exact ⟨if c then -1 else 1,
            by dsimp [qL]; rw [fourierCoeff_const, ite_eq_left rfl]; split_ifs <;> simp⟩
          · exact ⟨0, by dsimp [qL]; rw [fourierCoeff_const, ite_eq_right hS]; simp⟩
        · intro S hS _; dsimp [qL]; rw [fourierCoeff_const, ite_eq_right hS]
        · have hw : polyWeight qL = 1 := by
            dsimp [qL]; rw [polyWeight_const]; split_ifs <;> norm_num
          rw [hw]; exact hWleaf_ge1
        · have hsign : signRound qL = fun _ ↦ c := by
            funext x; dsimp [qL]; cases c <;> simp
          rw [hsign]
          exact hc.trans hτ_le_half
    · -- Bad or out-of-tree leaf: constant `1`.
      let qL : (Fin n → Bool) → ℝ := fun _ ↦ 1
      refine ⟨qL, const_mem_lowDegree _ _, ?_, ?_, ?_, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hcond⟩
      · intro S
        by_cases hS : S = ∅
        · subst hS; exact ⟨1, by simp [qL]⟩
        · exact ⟨0, by simp [qL, fourierCoeff_const, hS]⟩
      · intro S hS _; simp [qL, fourierCoeff_const, hS]
      · have hw : polyWeight qL = 1 := by
          dsimp [qL]; rw [polyWeight_const]; norm_num
        rw [hw]; exact hWleaf_ge1
  choose qLeaf hqLeaf_deg hqLeaf_int hqLeaf_zero hqLeaf_w hqLeaf_dist using hex_q
  let Q : (Fin n → Bool) → ℝ := combineTree qLeaf T
  have hall_prop : ∀ {P : PTFLeaf (Fin n) →
    Prop} (h : ∀ L, P L) (t : DecisionTree (Fin n) (PTFLeaf (Fin n))),
      AllLeaves P t := fun h t ↦ by
    induction t with
    | leaf L => exact h L
    | node _ _ _ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  -- For every leaf `L` of a valid tree, `L.poly = restrictPoly p₀ L.fixedVars ρ'`, so `qLeaf L`
  -- ignores `L.fixedVars`.
  have hvalid_indep : ∀ {S : Finset (Fin n)} {ρ : Fin n →
    Bool} {t : DecisionTree (Fin n) (PTFLeaf (Fin n))},
      ValidPTFTreeFrom p₀ f S ρ t →
      AllLeaves (fun L ↦ ∀ ρ' x, qLeaf L (L.fixedVarsᶜ.piecewise x ρ') = qLeaf L x) t := by
    intro S ρ t hv
    induction t generalizing S ρ with
    | leaf L =>
      obtain ⟨hS, hpoly, _⟩ := hv
      intro ρ' x
      refine restrictPoly_eq_self_of_fourierCoeff_disjoint L.fixedVars ρ' (fun U hU ↦ ?_) x
      have hUne : U ≠ ∅ := by intro h0; subst h0; exact hU (Finset.disjoint_empty_left _)
      refine hqLeaf_zero L U hUne ?_
      rw [hpoly]
      exact fourierCoeff_restrictPoly_of_not_subset
        (by rwa [Finset.subset_compl_iff_disjoint_right, ← hS]) ρ
    | node i t₀ t₁ ih₀ ih₁ =>
      exact ⟨ih₀ hv.2.1, ih₁ hv.2.2⟩
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · exact lowDegree_mono (Nat.add_le_add_left hdepth d)
      (combineTree_mem_lowDegree (hall_prop hqLeaf_deg T))
  · exact hasIntCoeffs_combineTree (hall_prop hqLeaf_int T)
  · have h8 := polyWeight_combineTree_le hWleaf_nn (hall_prop hqLeaf_w T)
    have hpow : (8 : ℝ) ^ T.depth ≤ (2 : ℝ) ^ (4 * D) := by
      calc (8 : ℝ) ^ T.depth = ((2 : ℝ) ^ 3) ^ T.depth := by norm_num
        _ = (2 : ℝ) ^ (3 * T.depth) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (4 * D) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [mul_assoc]
    exact h8.trans (mul_le_mul_of_nonneg_right hpow hWleaf_nn)
  · -- Prove error bound by structural induction on `t` using `hvalid_indep`.
    have hgen : ∀ {S : Finset (Fin n)} {ρ : Fin n →
      Bool} {t : DecisionTree (Fin n) (PTFLeaf (Fin n))},
        ValidPTFTreeFrom p₀ f S ρ t →
        AllLeavesLowDegree d t →
        AllLeaves (fun L ↦ ∀ ρ' x, qLeaf L (L.fixedVarsᶜ.piecewise x ρ') = qLeaf L x) t →
        ptfDist (restrictBool f S ρ) (signRound (restrictPoly (combineTree qLeaf t) S ρ)) ≤
          (ε / 2) * leafProb (IsGoodLeaf τ) t + leafProb (fun L ↦ ¬ IsGoodLeaf τ L) t := by
      intro S ρ t hv hd_t hi_t
      induction t generalizing S ρ with
      | leaf L =>
        obtain ⟨hS, _, hfunc⟩ := hv
        subst hS
        have hrest : restrictPoly (combineTree qLeaf (.leaf L)) L.fixedVars ρ = qLeaf L := by
          funext x; exact hi_t ρ x
        rw [hrest, ← hfunc]
        by_cases hg : IsGoodLeaf τ L
        · rw [leafProb_leaf_of_pos hg,
            leafProb_leaf_of_neg (P := fun L ↦ ¬ IsGoodLeaf τ L) (not_not.2 hg), mul_one, add_zero]
          exact hqLeaf_dist L hd_t.1 hd_t.2 hg
        · rw [leafProb_leaf_of_neg hg,
            leafProb_leaf_of_pos (P := fun L ↦ ¬ IsGoodLeaf τ L) hg, mul_zero, zero_add]
          rw [ptfDist_eq_dens]; exact_mod_cast dens_le_one
      | node i t₀ t₁ ih₀ ih₁ =>
        obtain ⟨hi, h0, h1⟩ := hv
        have hsplit_dist : ptfDist (restrictBool f S ρ)
              (signRound (restrictPoly (combineTree qLeaf (.node i t₀ t₁)) S ρ)) =
            (ptfDist (restrictBool f (insert i S) (Function.update ρ i false))
                (signRound (restrictPoly (combineTree qLeaf t₀) (insert i S)
                  (Function.update ρ i false))) +
              ptfDist (restrictBool f (insert i S) (Function.update ρ i true))
                (signRound (restrictPoly (combineTree qLeaf t₁) (insert i S)
                  (Function.update ρ i true)))) / 2 := by
          rw [ptfDist_eq_expect, ptfDist_eq_expect, ptfDist_eq_expect, expect_split_coord i]
          congr 1; congr 1
          · refine expect_congr rfl fun x _ ↦ ?_
            have hpw : Sᶜ.piecewise (Function.update x i false) ρ =
                (insert i S)ᶜ.piecewise x (Function.update ρ i false) := by
              funext j
              by_cases hji : j = i
              · subst hji; simp [Finset.piecewise, hi]
              · by_cases hjS : j ∈ S <;> simp [Finset.piecewise, hjS, hji]
            have hval : (Sᶜ.piecewise (Function.update x i false) ρ) i = false := by
              simp [Finset.piecewise, hi]
            have hsign : signRound (restrictPoly (combineTree qLeaf (.node i t₀ t₁)) S ρ)
                  (Function.update x i false) =
                signRound (restrictPoly (combineTree qLeaf t₀) (insert i S)
                  (Function.update ρ i false)) x := by
              simp only [signRound_apply, restrictPoly_apply, combineTree, hval, signVal_false]
              rw [hpw]
              have h2 : (1 + (1 : ℝ)) * combineTree qLeaf t₀
                    ((insert i S)ᶜ.piecewise x (Function.update ρ i false)) +
                  (1 - 1) * combineTree qLeaf t₁
                    ((insert i S)ᶜ.piecewise x (Function.update ρ i false)) =
                  2 * combineTree qLeaf t₀
                    ((insert i S)ᶜ.piecewise x (Function.update ρ i false)) := by ring
              rw [h2]
              exact decide_eq_decide.2 (by constructor <;> intro h <;> linarith)
            have hfb : restrictBool f S ρ (Function.update x i false) =
                restrictBool f (insert i S) (Function.update ρ i false) x := by
              simp only [restrictBool_apply, hpw]
            rw [hsign, hfb]
          · refine expect_congr rfl fun x _ ↦ ?_
            have hpw : Sᶜ.piecewise (Function.update x i true) ρ =
                (insert i S)ᶜ.piecewise x (Function.update ρ i true) := by
              funext j
              by_cases hji : j = i
              · subst hji; simp [Finset.piecewise, hi]
              · by_cases hjS : j ∈ S <;> simp [Finset.piecewise, hjS, hji]
            have hval : (Sᶜ.piecewise (Function.update x i true) ρ) i = true := by
              simp [Finset.piecewise, hi]
            have hsign : signRound (restrictPoly (combineTree qLeaf (.node i t₀ t₁)) S ρ)
                  (Function.update x i true) =
                signRound (restrictPoly (combineTree qLeaf t₁) (insert i S)
                  (Function.update ρ i true)) x := by
              simp only [signRound_apply, restrictPoly_apply, combineTree, hval, signVal_true]
              rw [hpw]
              have h2 : (1 + (-1 : ℝ)) * combineTree qLeaf t₀
                    ((insert i S)ᶜ.piecewise x (Function.update ρ i true)) +
                  (1 - -1) * combineTree qLeaf t₁
                    ((insert i S)ᶜ.piecewise x (Function.update ρ i true)) =
                  2 * combineTree qLeaf t₁
                    ((insert i S)ᶜ.piecewise x (Function.update ρ i true)) := by ring
              rw [h2]
              exact decide_eq_decide.2 (by constructor <;> intro h <;> linarith)
            have hfb : restrictBool f S ρ (Function.update x i true) =
                restrictBool f (insert i S) (Function.update ρ i true) x := by
              simp only [restrictBool_apply, hpw]
            rw [hsign, hfb]
        rw [hsplit_dist]
        have hle0 := ih₀ h0 hd_t.1 hi_t.1
        have hle1 := ih₁ h1 hd_t.2 hi_t.2
        rw [leafProb_node, leafProb_node]
        linarith
    have hroot := hgen hvalid hallDeg (hvalid_indep hvalid)
    rw [restrictBool_empty, restrictPoly_empty] at hroot
    have hcomp := leafProb_add_leafProb_not (IsGoodLeaf τ) T
    have hgood_le1 : leafProb (IsGoodLeaf τ) T ≤ 1 := leafProb_le_one _ _
    have hbad_leτ : leafProb (fun L ↦ ¬ IsGoodLeaf τ L) T ≤ τ := by linarith
    nlinarith

end Theorem12

end Papers.toc_v010a002
