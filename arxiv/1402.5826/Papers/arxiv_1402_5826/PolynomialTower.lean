module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_1402_5826.MonomialFactor

import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.GradedAlgebra.Radical
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial-Extension Tower Ideals, Exact Sequences, and Homogeneous Prime Avoidance

Polynomial-extension tower algebra for `R = MvPolynomial τ K` and `S = MvPolynomial (Option τ) K`,
graded Nakayama finiteness, and homogeneous prime avoidance under standard Lean axioms.

## Main declarations

- Coefficient extraction and tower ideals: `Papers.arxiv_1402_5826.polyEmbedR`,
  `Papers.arxiv_1402_5826.polyCoeff`, `Papers.arxiv_1402_5826.polyTowerIdeal`,
  `Papers.arxiv_1402_5826.polyTowerExtIdeal`,
  `Papers.arxiv_1402_5826.mem_polyTowerIdeal_iff`,
  `Papers.arxiv_1402_5826.polyTowerIdeal_inf_span_X_pow_mul`,
  `Papers.arxiv_1402_5826.span_X_pow_inf_polyTowerExtIdeal`.
- Exact sequence and quotient depth: `Papers.arxiv_1402_5826.polyTowerInl`,
  `Papers.arxiv_1402_5826.polyTowerExtFactorEquivOfEq`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_polyTowerExtFactor_of_eq`,
  `Papers.arxiv_1402_5826.polyTowerQuotient`, `Papers.arxiv_1402_5826.polyTowerSnd`,
  `Papers.arxiv_1402_5826.exact_polyTowerInl_polyTowerSnd`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_polyTowerQuotient`.
- Graded Nakayama finiteness and homogeneous prime avoidance:
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_monomialFactor_le_natCard`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_monomialFactor_lt_top`,
  `Papers.arxiv_1402_5826.exists_homogeneous_mem_coordVarIdeal_notMem_primes`.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`), supporting Lemma 2
(lines 236–270).
-/

public section
namespace Papers.arxiv_1402_5826
open CategoryTheory MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
universe u v
/-! ### 1. Coefficient extraction along `MvPolynomial.optionEquivLeft` -/
/-- Canonical ring homomorphism embedding `MvPolynomial τ K` into `MvPolynomial (Option τ) K`. -/
noncomputable def polyEmbedR (K : Type u) (τ : Type v) [CommSemiring K] :
    MvPolynomial τ K →+* MvPolynomial (Option τ) K := (rename (some : τ → Option τ)).toRingHom
/-- Definitional unfolding of `Papers.arxiv_1402_5826.polyEmbedR`. -/
lemma polyEmbedR_def (K : Type u) (τ : Type v) [CommSemiring K] :
    polyEmbedR K τ = (rename (some : τ → Option τ)).toRingHom := by rfl
/-- Pointwise evaluation of `polyEmbedR` as `MvPolynomial.rename some`. -/
@[simp, grind =] theorem polyEmbedR_apply (K : Type u) (τ : Type v) [CommSemiring K]
    (r : MvPolynomial τ K) : polyEmbedR K τ r = rename (some : τ → Option τ) r := by rfl
section PolyCoeffSemiring
variable {K : Type u} {τ : Type v} [CommSemiring K]
private lemma optionEquivLeft_rename_some (r : MvPolynomial τ K) :
    optionEquivLeft K τ (rename (some : τ → Option τ) r) = Polynomial.C r := by
  apply (optionEquivLeft K τ).symm.injective; simp [optionEquivLeft_symm_apply]
/-- The coefficient of `X none ^ m` in `p : MvPolynomial (Option τ) K` via `optionEquivLeft`. -/
noncomputable def polyCoeff (m : ℕ) (p : MvPolynomial (Option τ) K) : MvPolynomial τ K :=
  (optionEquivLeft K τ p).coeff m
/-- Definitional unfolding of `Papers.arxiv_1402_5826.polyCoeff`. -/
lemma polyCoeff_def (m : ℕ) (p : MvPolynomial (Option τ) K) :
    polyCoeff m p = (optionEquivLeft K τ p).coeff m := by rfl
/-- `polyCoeff m 0 = 0`. -/
@[simp, grind =] theorem polyCoeff_zero (m : ℕ) :
    polyCoeff m (0 : MvPolynomial (Option τ) K) = 0 := by simp [polyCoeff_def]
/-- `polyCoeff m` preserves addition. -/
@[simp, grind =] theorem polyCoeff_add (m : ℕ) (p q : MvPolynomial (Option τ) K) :
    polyCoeff m (p + q) = polyCoeff m p + polyCoeff m q := by simp [polyCoeff_def]
/-- Two polynomials in `MvPolynomial (Option τ) K` are equal iff all `polyCoeff m` agree. -/
theorem polyCoeff_ext_iff {p q : MvPolynomial (Option τ) K} :
    p = q ↔ ∀ m : ℕ, polyCoeff m p = polyCoeff m q := by
  rw [← (optionEquivLeft K τ).injective.eq_iff, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  rfl
/-- `polyCoeff m` on `rename some r` equals `r` at `m = 0` and `0` otherwise. -/
@[simp, grind =] theorem polyCoeff_rename_some (m : ℕ) (r : MvPolynomial τ K) :
    polyCoeff m (rename (some : τ → Option τ) r) = if m = 0 then r else 0 := by
  rw [polyCoeff_def, optionEquivLeft_rename_some, Polynomial.coeff_C]
/-- `polyCoeff m` is linear under left multiplication by `rename some r`. -/
@[simp, grind =] theorem polyCoeff_rename_some_mul (m : ℕ) (r : MvPolynomial τ K)
    (p : MvPolynomial (Option τ) K) :
    polyCoeff m (rename (some : τ → Option τ) r * p) = r * polyCoeff m p := by
  rw [polyCoeff_def, map_mul, optionEquivLeft_rename_some, Polynomial.coeff_C_mul]; rfl
/-- `polyCoeff m` shifts degree by `k` under left multiplication by `X none ^ k`. -/
@[simp, grind =] theorem polyCoeff_X_none_pow_mul (k m : ℕ) (p : MvPolynomial (Option τ) K) :
    polyCoeff m (X (none : Option τ) ^ k * p) = if m < k then 0 else polyCoeff (m - k) p := by
  rw [polyCoeff_def, map_mul, map_pow, optionEquivLeft_X_none, Polynomial.coeff_X_pow_mul']
  split_ifs <;> first | rfl | omega
/-- Finite-support expansion of `p : MvPolynomial (Option τ) K` in powers of `X none`. -/
theorem sum_X_none_pow_mul_rename_polyCoeff (p : MvPolynomial (Option τ) K) :
    ∑ m ∈ (optionEquivLeft K τ p).support,
      X (none : Option τ) ^ m * rename (some : τ → Option τ) (polyCoeff m p) = p := by
  apply (optionEquivLeft K τ).injective; rw [map_sum]
  conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow (optionEquivLeft K τ p)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_pow, optionEquivLeft_X_none, optionEquivLeft_rename_some, mul_comm,
    polyCoeff_def]
/-- `polyCoeff m` commutes with finite sums. -/
@[simp] theorem polyCoeff_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Option τ) K) :
    polyCoeff m (∑ i ∈ s, f i) = ∑ i ∈ s, polyCoeff m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => rw [Finset.sum_insert ha, polyCoeff_add, ih, Finset.sum_insert ha]
/-- Left multiplication by `X none ^ k` is injective on `MvPolynomial (Option τ) K`. -/
theorem mul_X_none_pow_injective (k : ℕ) :
    Function.Injective (fun p : MvPolynomial (Option τ) K ↦ X (none : Option τ) ^ k * p) := by
  intro p q hpq; rw [polyCoeff_ext_iff] at hpq ⊢
  exact fun m ↦ by simpa [Nat.add_sub_cancel] using hpq (m + k)
end PolyCoeffSemiring
/-! ### 2. Truncated and extended polynomial-tower ideals -/
section TowerIdeals
variable {K : Type u} {τ : Type v} [CommRing K]
/-- `polyCoeff m` commutes with negation. -/
@[simp, grind =] theorem polyCoeff_neg (m : ℕ) (p : MvPolynomial (Option τ) K) :
    polyCoeff m (-p) = -polyCoeff m p := by simp [polyCoeff_def]
/-- `polyCoeff m` commutes with subtraction. -/
@[simp, grind =] theorem polyCoeff_sub (m : ℕ) (p q : MvPolynomial (Option τ) K) :
    polyCoeff m (p - q) = polyCoeff m p - polyCoeff m q := by simp [polyCoeff_def]
/-- Truncated polynomial-tower ideal $\sum_{i=0}^e x_n^i I_i S$ in `MvPolynomial (Option τ) K`. -/
noncomputable def polyTowerIdeal (e : ℕ) (I : ℕ → Ideal (MvPolynomial τ K)) :
    Ideal (MvPolynomial (Option τ) K) := ∑ i ∈ Finset.range (e + 1),
  Ideal.span {X (none : Option τ) ^ i} * Ideal.map (rename (some : τ → Option τ)) (I i)
/-- Definitional unfolding of `Papers.arxiv_1402_5826.polyTowerIdeal`. -/
lemma polyTowerIdeal_def (e : ℕ) (I : ℕ → Ideal (MvPolynomial τ K)) : polyTowerIdeal e I =
    ∑ i ∈ Finset.range (e + 1),
    Ideal.span {X (none : Option τ) ^ i} * Ideal.map (rename (some : τ → Option τ)) (I i) := by rfl
/-- Extended polynomial-tower ideal $T_k = \sum_{i=0}^e x_n^i I_i S + x_n^k J$. -/
noncomputable def polyTowerExtIdeal (e k : ℕ) (I : ℕ → Ideal (MvPolynomial τ K))
    (J : Ideal (MvPolynomial (Option τ) K)) : Ideal (MvPolynomial (Option τ) K) :=
  polyTowerIdeal e I ⊔ Ideal.span {X (none : Option τ) ^ k} * J
/-- Definitional unfolding of `Papers.arxiv_1402_5826.polyTowerExtIdeal`. -/
lemma polyTowerExtIdeal_def (e k : ℕ) (I : ℕ → Ideal (MvPolynomial τ K))
    (J : Ideal (MvPolynomial (Option τ) K)) : polyTowerExtIdeal e k I J =
      polyTowerIdeal e I ⊔ Ideal.span {X (none : Option τ) ^ k} * J := by rfl
private lemma ideal_sum_le_iff {ι R₀ : Type*} [CommSemiring R₀] {s : Finset ι}
    {F : ι → Ideal R₀} {L : Ideal R₀} : ∑ i ∈ s, F i ≤ L ↔ ∀ i ∈ s, F i ≤ L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup, sup_le_iff, ih, Finset.forall_mem_insert]
private lemma summand_le_polyTowerIdeal (e : ℕ) (I : ℕ → Ideal (MvPolynomial τ K))
    {i : ℕ} (hi : i ∈ Finset.range (e + 1)) :
    Ideal.span {X (none : Option τ) ^ i} * Ideal.map (rename (some : τ → Option τ)) (I i) ≤
      polyTowerIdeal e I :=
  (ideal_sum_le_iff (L := polyTowerIdeal e I)).mp (polyTowerIdeal_def e I).symm.le i hi
private noncomputable def coeffTowerIdeal (e : ℕ) (I : ℕ → Ideal (MvPolynomial τ K))
    (hI : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j) : Ideal (MvPolynomial (Option τ) K) where
  carrier := {p | ∀ m : ℕ, polyCoeff m p ∈ I (min m e)}; zero_mem' m := by simp
  add_mem' {p q} hp hq m := by rw [polyCoeff_add]; exact (I (min m e)).add_mem (hp m) (hq m)
  smul_mem' q {p} hp m := by
    change polyCoeff m (q * p) ∈ I (min m e); rw [polyCoeff_def, map_mul, Polynomial.coeff_mul]
    exact (I (min m e)).sum_mem fun ab hab ↦ (I (min m e)).mul_mem_left _
      (hI (min_le_min (by have := Finset.mem_antidiagonal.mp hab; omega) le_rfl)
        (min_le_right m e) (hp ab.2))
private lemma term_mem_polyTowerIdeal {e : ℕ} {I : ℕ → Ideal (MvPolynomial τ K)}
    (m : ℕ) {r : MvPolynomial τ K} (hr : r ∈ I (min m e)) :
    X (none : Option τ) ^ m * rename (some : τ → Option τ) r ∈ polyTowerIdeal e I := by
  by_cases hme : m ≤ e
  · exact summand_le_polyTowerIdeal e I (Finset.mem_range.mpr (by omega))
      (Ideal.mul_mem_mul (Ideal.subset_span rfl)
        (Ideal.mem_map_of_mem _ ((Nat.min_eq_left hme) ▸ hr)))
  · rw [show (X (none : Option τ) : MvPolynomial (Option τ) K) ^ m = X none ^ (m - e) * X none ^ e
        by rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_assoc]
    exact Ideal.mul_mem_left _ _ (summand_le_polyTowerIdeal e I (Finset.mem_range.mpr (by omega))
      (Ideal.mul_mem_mul (Ideal.subset_span rfl)
        (Ideal.mem_map_of_mem _ ((Nat.min_eq_right (by omega : e ≤ m)) ▸ hr))))
/-- Coefficient characterization of `polyTowerIdeal e I` for a monotone sequence `I_0 ≤ ⋯ ≤ I_e`. -/
theorem mem_polyTowerIdeal_iff {e : ℕ} {I : ℕ → Ideal (MvPolynomial τ K)}
    (hI : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j) {p : MvPolynomial (Option τ) K} :
    p ∈ polyTowerIdeal e I ↔ ∀ m : ℕ, polyCoeff m p ∈ I (min m e) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · suffices hle : polyTowerIdeal e I ≤ coeffTowerIdeal e I hI from hle hp
    rw [polyTowerIdeal_def, ideal_sum_le_iff]; intro i hi
    have hie : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Ideal.map, Ideal.span_mul_span, Ideal.span_le]; rintro _ ⟨_, rfl, _, ⟨r, hr, rfl⟩, rfl⟩ m
    rw [polyCoeff_X_none_pow_mul, polyCoeff_rename_some]; split_ifs with h₁ h₂
    · exact (I (min m e)).zero_mem
    · obtain rfl : m = i := by omega
      simpa [Nat.min_eq_left hie] using hr
    · exact (I (min m e)).zero_mem
  · rw [← sum_X_none_pow_mul_rename_polyCoeff p]
    exact (polyTowerIdeal e I).sum_mem fun m _ ↦ term_mem_polyTowerIdeal m (hp m)
/-- Monotonicity of `polyTowerIdeal e` in the ideal tower `I`. -/
theorem polyTowerIdeal_mono {e : ℕ} {U I : ℕ → Ideal (MvPolynomial τ K)}
    (hUI : ∀ i ≤ e, U i ≤ I i) : polyTowerIdeal e U ≤ polyTowerIdeal e I := by
  rw [polyTowerIdeal_def, ideal_sum_le_iff]; exact fun i hi ↦ (Ideal.mul_mono_right
    (Ideal.map_mono (hUI i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))).trans
    (summand_le_polyTowerIdeal e I hi)
/-- Congruence of `polyTowerIdeal e` when two towers agree on `0, …, e`. -/
theorem polyTowerIdeal_congr {e : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    (hIU : ∀ i ≤ e, I i = U i) : polyTowerIdeal e I = polyTowerIdeal e U :=
  le_antisymm (polyTowerIdeal_mono fun i hi ↦ (hIU i hi).le)
    (polyTowerIdeal_mono fun i hi ↦ (hIU i hi).ge)
/-- Monotonicity of `polyTowerExtIdeal e k` in `(I, J)`. -/
theorem polyTowerExtIdeal_mono {e k : ℕ} {U I : ℕ → Ideal (MvPolynomial τ K)}
    {V J : Ideal (MvPolynomial (Option τ) K)} (hUI : ∀ i ≤ e, U i ≤ I i) (hVJ : V ≤ J) :
    polyTowerExtIdeal e k U V ≤ polyTowerExtIdeal e k I J := by
  rw [polyTowerExtIdeal_def, polyTowerExtIdeal_def]
  exact sup_le_sup (polyTowerIdeal_mono hUI) (Ideal.mul_mono_right hVJ)
/-- If `I` is monotone up to `e` and `I e` maps into `J`, then `polyTowerIdeal e I ≤ J`. -/
theorem polyTowerIdeal_le_of_map_le {e : ℕ} {I : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)} (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j)
    (hIeJ : Ideal.map (rename (some : τ → Option τ)) (I e) ≤ J) : polyTowerIdeal e I ≤ J := by
  rw [polyTowerIdeal_def, ideal_sum_le_iff]; exact fun i hi ↦ Ideal.mul_le_right.trans
    ((Ideal.map_mono (hI_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) le_rfl)).trans hIeJ)
private lemma isHomogeneous_span_X_none_pow (i : ℕ) :
    (Ideal.span {X (none : Option τ) ^ i} : Ideal (MvPolynomial (Option τ) K)).IsHomogeneous
      (homogeneousSubmodule (Option τ) K) := Ideal.homogeneous_span _ _ fun _ hx ↦ hx ▸
  ⟨i, by simpa using (isHomogeneous_X K (none : Option τ)).pow i⟩
private lemma isHomogeneous_map_rename_some {L : Ideal (MvPolynomial τ K)}
    (hL : L.IsHomogeneous (homogeneousSubmodule τ K)) :
    (Ideal.map (rename (some : τ → Option τ)) L).IsHomogeneous
      (homogeneousSubmodule (Option τ) K) := by
  obtain ⟨S, hL_eq⟩ := (Ideal.IsHomogeneous.iff_exists _ L).mp hL
  rw [hL_eq, Ideal.map_span]; refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨_, ⟨⟨g, ⟨d, hg⟩⟩, -, rfl⟩, rfl⟩; exact ⟨d, hg.rename_isHomogeneous⟩
/-- Homogeneity of `polyTowerIdeal e I` when each `I i` (`i ≤ e`) is homogeneous. -/
theorem isHomogeneous_polyTowerIdeal {e : ℕ} {I : ℕ → Ideal (MvPolynomial τ K)}
    (hI : ∀ i ≤ e, (I i).IsHomogeneous (homogeneousSubmodule τ K)) :
    (polyTowerIdeal e I).IsHomogeneous (homogeneousSubmodule (Option τ) K) := by
  rw [polyTowerIdeal_def]; refine Finset.sum_induction_nonempty _ _
    (fun A B hA hB ↦ by rw [Submodule.add_eq_sup]; exact hA.sup hB)
    Finset.nonempty_range_add_one fun i hi ↦ (isHomogeneous_span_X_none_pow i).mul
      (isHomogeneous_map_rename_some (hI i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
/-- Homogeneity of `polyTowerExtIdeal e k I J` when each `I i` (`i ≤ e`) and `J` are homogeneous. -/
theorem isHomogeneous_polyTowerExtIdeal {e k : ℕ} {I : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)}
    (hI : ∀ i ≤ e, (I i).IsHomogeneous (homogeneousSubmodule τ K))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Option τ) K)) :
    (polyTowerExtIdeal e k I J).IsHomogeneous (homogeneousSubmodule (Option τ) K) := by
  rw [polyTowerExtIdeal_def]
  exact (isHomogeneous_polyTowerIdeal hI).sup ((isHomogeneous_span_X_none_pow k).mul hJ)
private lemma X_none_pow_mul_mem_span_mul_iff (k : ℕ)
    (V : Ideal (MvPolynomial (Option τ) K)) (p : MvPolynomial (Option τ) K) :
    X (none : Option τ) ^ k * p ∈ Ideal.span {X (none : Option τ) ^ k} * V ↔ p ∈ V := by
  rw [Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨v, hv, heq⟩ ↦ (mul_X_none_pow_injective k heq.symm) ▸ hv, fun hp ↦ ⟨p, hp, rfl⟩⟩
/-- High-degree intersection `polyTowerIdeal e I ⊓ (X none ^ k * V) = X none ^ k * (I_e S ⊓ V)`. -/
theorem polyTowerIdeal_inf_span_X_pow_mul {e k : ℕ} {I : ℕ → Ideal (MvPolynomial τ K)}
    {V : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j) :
    polyTowerIdeal e I ⊓ (Ideal.span {X (none : Option τ) ^ k} * V) =
      Ideal.span {X (none : Option τ) ^ k} *
        (Ideal.map (rename (some : τ → Option τ)) (I e) ⊓ V) := by
  refine le_antisymm (fun p hp ↦ ?_) (le_inf ?_ (Ideal.mul_mono_right inf_le_right))
  · rcases Submodule.mem_inf.mp hp with ⟨hpI, hpV⟩
    obtain ⟨q, hqV, rfl⟩ := Ideal.mem_span_singleton_mul.mp hpV
    refine Ideal.mul_mem_mul (Ideal.subset_span rfl) ⟨?_, hqV⟩
    rw [← sum_X_none_pow_mul_rename_polyCoeff q]
    refine Submodule.sum_mem _ fun m _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
    have hm := (mem_polyTowerIdeal_iff hI_mono).mp hpI (m + k)
    rwa [Nat.min_eq_right (by omega), polyCoeff_X_none_pow_mul,
      ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel] at hm
  · refine (Ideal.mul_mono_right inf_le_left).trans
      ((Ideal.mul_mono_left (Ideal.span_le.mpr ?_)).trans
        (summand_le_polyTowerIdeal e I (Finset.mem_range.mpr (by omega))))
    rintro _ rfl; exact Ideal.mem_span_singleton.mpr
      ⟨X none ^ (k - e), by rw [← pow_add, Nat.add_sub_of_le hk.le]⟩
/-- High-degree intersection `polyTowerIdeal e I ⊓ (X none ^ k) = X none ^ k * I_e S` (`e < k`). -/
theorem polyTowerIdeal_inf_span_X_pow {e k : ℕ} {I : ℕ → Ideal (MvPolynomial τ K)}
    (hk : e < k) (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j) :
    polyTowerIdeal e I ⊓ Ideal.span {X (none : Option τ) ^ k} =
      Ideal.span {X (none : Option τ) ^ k} * Ideal.map (rename (some : τ → Option τ)) (I e) := by
  simpa [Ideal.mul_top] using polyTowerIdeal_inf_span_X_pow_mul (V := ⊤) hk hI_mono
/-- High-degree intersection `(X none ^ k) ⊓ polyTowerExtIdeal e k U V = X none ^ k * V`. -/
theorem span_X_pow_inf_polyTowerExtIdeal {e k : ℕ} {U : ℕ → Ideal (MvPolynomial τ K)}
    {V : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hUeV : Ideal.map (rename (some : τ → Option τ)) (U e) ≤ V) :
    Ideal.span {X (none : Option τ) ^ k} ⊓ polyTowerExtIdeal e k U V =
      Ideal.span {X (none : Option τ) ^ k} * V := by
  rw [polyTowerExtIdeal_def, inf_comm, sup_comm, sup_inf_assoc_of_le _ Ideal.mul_le_left,
    polyTowerIdeal_inf_span_X_pow hk hU_mono, sup_eq_left.mpr (Ideal.mul_mono_right hUeV)]
/-- High-degree intersection `(X none ^ k * J) ⊓ polyTowerExtIdeal e k U V = X none ^ k * V`. -/
theorem span_X_pow_mul_inf_polyTowerExtIdeal {e k : ℕ} {U : ℕ → Ideal (MvPolynomial τ K)}
    {J V : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hUeV : Ideal.map (rename (some : τ → Option τ)) (U e) ≤ V) (hVJ : V ≤ J) :
    (Ideal.span {X (none : Option τ) ^ k} * J) ⊓ polyTowerExtIdeal e k U V =
      Ideal.span {X (none : Option τ) ^ k} * V :=
  le_antisymm ((inf_le_inf_right _ Ideal.mul_le_left).trans
      (span_X_pow_inf_polyTowerExtIdeal hk hU_mono hUeV).le)
    (le_inf (Ideal.mul_mono_right hVJ) (by rw [polyTowerExtIdeal_def]; exact le_sup_right))
/-- Modular intersection of `polyTowerIdeal e I` with `polyTowerIdeal e U ⊔ X none ^ k * J`. -/
theorem polyTowerIdeal_inf_sup_span_X_pow_mul {e k : ℕ}
    {I U : ℕ → Ideal (MvPolynomial τ K)} {J : Ideal (MvPolynomial (Option τ) K)}
    (hk : e < k) (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j) (hUI : ∀ i ≤ e, U i ≤ I i)
    (hIeJ : Ideal.map (rename (some : τ → Option τ)) (I e) ≤ J) :
    polyTowerIdeal e I ⊓ (polyTowerIdeal e U ⊔ Ideal.span {X (none : Option τ) ^ k} * J) =
      polyTowerIdeal e U ⊔
        Ideal.span {X (none : Option τ) ^ k} * Ideal.map (rename (some : τ → Option τ)) (I e) := by
  rw [inf_comm, sup_inf_assoc_of_le _ (polyTowerIdeal_mono hUI), inf_comm,
    polyTowerIdeal_inf_span_X_pow_mul hk hI_mono, inf_eq_left.mpr hIeJ]
/-- Multiplication by `X none ^ k` maps `J` into `polyTowerExtIdeal e k I J`. -/
theorem X_none_pow_mul_mem_polyTowerExtIdeal (e k : ℕ) (I : ℕ → Ideal (MvPolynomial τ K))
    {J : Ideal (MvPolynomial (Option τ) K)} {x : MvPolynomial (Option τ) K} (hx : x ∈ J) :
    X (none : Option τ) ^ k * x ∈ polyTowerExtIdeal e k I J := by
  rw [polyTowerExtIdeal_def]
  exact Submodule.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span rfl) hx)
/-- Canonical linear map `J / V → T_k / W_k` given by multiplication by `X none ^ k`. -/
noncomputable def polyTowerInl (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    (J V : Ideal (MvPolynomial (Option τ) K)) :
    MonomialFactor K (Option τ) J V →ₗ[MvPolynomial (Option τ) K]
      MonomialFactor K (Option τ) (polyTowerExtIdeal e k I J) (polyTowerExtIdeal e k U V) :=
  let raw : ↥J →ₗ[MvPolynomial (Option τ) K] ↥(polyTowerExtIdeal e k I J) :=
    { toFun := fun j ↦
        ⟨X (none : Option τ) ^ k * j.1, X_none_pow_mul_mem_polyTowerExtIdeal e k I j.2⟩
      map_add' := fun j₁ j₂ ↦ Subtype.ext (mul_add _ j₁.1 j₂.1)
      map_smul' := fun s j ↦ Subtype.ext (by
        change X none ^ k * (s * j.1) = s * (X none ^ k * j.1); ring) }
  Submodule.liftQ _ ((Submodule.mkQ _).comp raw) fun j hj ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact X_none_pow_mul_mem_polyTowerExtIdeal e k U (Submodule.mem_comap.mp hj)
/-- Evaluation of `polyTowerInl` on a quotient class `Submodule.Quotient.mk j`. -/
@[simp, grind =] theorem polyTowerInl_apply (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    (J V : Ideal (MvPolynomial (Option τ) K)) (j : ↥J) :
    polyTowerInl e k I U J V (Submodule.Quotient.mk j) = Submodule.Quotient.mk
      ⟨X (none : Option τ) ^ k * j.1, X_none_pow_mul_mem_polyTowerExtIdeal e k I j.2⟩ := by rfl
/-- Injectivity of `polyTowerInl` when `e < k`, `U` is monotone, and `U_e S ≤ V`. -/
theorem polyTowerInl_injective {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J V : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hUeV : Ideal.map (rename (some : τ → Option τ)) (U e) ≤ V) :
    Function.Injective (polyTowerInl e k I U J V) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq; induction q using Submodule.Quotient.induction_on with | H j =>
  rw [LinearMap.mem_ker, polyTowerInl_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap] at hq
  have hmem : X (none : Option τ) ^ k * j.1 ∈
      Ideal.span {X (none : Option τ) ^ k} ⊓ polyTowerExtIdeal e k U V :=
    ⟨Ideal.mul_mem_right j.1 _ (Ideal.subset_span rfl), hq⟩
  rw [span_X_pow_inf_polyTowerExtIdeal hk hU_mono hUeV, X_none_pow_mul_mem_span_mul_iff] at hmem
  rwa [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
private lemma exists_polyTowerInl_eq {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J V : Ideal (MvPolynomial (Option τ) K)} (p : ↥(polyTowerExtIdeal e k I J))
    (hp : p.1 ∈ polyTowerIdeal e U ⊔ Ideal.span {X (none : Option τ) ^ k} * J) :
    ∃ q, polyTowerInl e k I U J V q = Submodule.Quotient.mk p := by
  rcases Submodule.mem_sup.mp hp with ⟨u, hu, z, hz, hp_eq⟩
  obtain ⟨j, hj, rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
  refine ⟨Submodule.Quotient.mk ⟨j, hj⟩, ?_⟩
  rw [polyTowerInl_apply, Submodule.Quotient.eq, Submodule.mem_comap]
  change X none ^ k * j - p.1 ∈ polyTowerExtIdeal e k U V; change u + X none ^ k * j = p.1 at hp_eq
  rw [show X (none : Option τ) ^ k * j - p.1 = -u by rw [← hp_eq]; ring, polyTowerExtIdeal_def]
  exact Submodule.neg_mem _ (Submodule.mem_sup_left hu)
/-- Surjectivity of `polyTowerInl` when `I i = U i` for all `i ≤ e`. -/
theorem polyTowerInl_surjective_of_eq {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J V : Ideal (MvPolynomial (Option τ) K)} (hIU : ∀ i ≤ e, I i = U i) :
    Function.Surjective (polyTowerInl e k I U J V) := fun q ↦ by
  induction q using Submodule.Quotient.induction_on with | H p =>
  exact exists_polyTowerInl_eq p
    (by rcases p with ⟨p, hp⟩; rwa [polyTowerExtIdeal_def, polyTowerIdeal_congr hIU] at hp)
/-- Base-case linear equivalence `T_k / W_k ≃ₗ J / V` when `e < k`, `U_e S ≤ V`, and `I = U`. -/
noncomputable def polyTowerExtFactorEquivOfEq {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J V : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hUeV : Ideal.map (rename (some : τ → Option τ)) (U e) ≤ V) (hIU : ∀ i ≤ e, I i = U i) :
    MonomialFactor K (Option τ) (polyTowerExtIdeal e k I J) (polyTowerExtIdeal e k U V)
      ≃ₗ[MvPolynomial (Option τ) K] MonomialFactor K (Option τ) J V :=
  (LinearEquiv.ofBijective (polyTowerInl e k I U J V)
    ⟨polyTowerInl_injective hk hU_mono hUeV, polyTowerInl_surjective_of_eq hIU⟩).symm
/-- Action of `(polyTowerExtFactorEquivOfEq ...).symm` as `polyTowerInl`. -/
@[simp] theorem polyTowerExtFactorEquivOfEq_symm_apply {e k : ℕ}
    {I U : ℕ → Ideal (MvPolynomial τ K)} {J V : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hUeV : Ideal.map (rename (some : τ → Option τ)) (U e) ≤ V) (hIU : ∀ i ≤ e, I i = U i)
    (q : MonomialFactor K (Option τ) J V) :
    (polyTowerExtFactorEquivOfEq hk hU_mono hUeV hIU).symm q = polyTowerInl e k I U J V q := by rfl
/-- Graded depth congruence `depth(T_k / W_k) = depth(J / V)` when `I i = U i` (`i ≤ e`). -/
theorem mvPolyGradedDepth_polyTowerExtFactor_of_eq {e k : ℕ}
    {I U : ℕ → Ideal (MvPolynomial τ K)} {J V : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hUeV : Ideal.map (rename (some : τ → Option τ)) (U e) ≤ V) (hIU : ∀ i ≤ e, I i = U i) :
    mvPolyGradedDepth K (Option τ)
        (MonomialFactor K (Option τ) (polyTowerExtIdeal e k I J) (polyTowerExtIdeal e k U V)) =
      mvPolyGradedDepth K (Option τ) (MonomialFactor K (Option τ) J V) :=
  mvPolyGradedDepth_congr (polyTowerExtFactorEquivOfEq hk hU_mono hUeV hIU)
variable (K τ) in
/-- Auxiliary quotient module $H_k = T_k / (U S + x_n^k J)$ of the polynomial-tower sequence. -/
abbrev polyTowerQuotient (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    (J : Ideal (MvPolynomial (Option τ) K)) : Type (max u v) :=
  MonomialFactor K (Option τ) (polyTowerExtIdeal e k I J)
    (polyTowerIdeal e U ⊔ Ideal.span {X (none : Option τ) ^ k} * J)
variable (K τ) in
/-- Definitional unfolding of `Papers.arxiv_1402_5826.polyTowerQuotient`. -/
lemma polyTowerQuotient_def (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    (J : Ideal (MvPolynomial (Option τ) K)) : polyTowerQuotient K τ e k I U J =
      MonomialFactor K (Option τ) (polyTowerExtIdeal e k I J)
        (polyTowerIdeal e U ⊔ Ideal.span {X (none : Option τ) ^ k} * J) := by rfl
private lemma polyTowerExtIdeal_le_sup {e k : ℕ} {U : ℕ → Ideal (MvPolynomial τ K)}
    {J V : Ideal (MvPolynomial (Option τ) K)} (hVJ : V ≤ J) :
    polyTowerExtIdeal e k U V ≤ polyTowerIdeal e U ⊔ Ideal.span {X (none : Option τ) ^ k} * J := by
  rw [polyTowerExtIdeal_def]; exact sup_le_sup_left (Ideal.mul_mono_right hVJ) _
/-- Canonical linear surjection `T_k / W_k → H_k` when `V ≤ J`. -/
noncomputable def polyTowerSnd (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    {J V : Ideal (MvPolynomial (Option τ) K)} (hVJ : V ≤ J) :
    MonomialFactor K (Option τ) (polyTowerExtIdeal e k I J) (polyTowerExtIdeal e k U V) →ₗ[
      MvPolynomial (Option τ) K] polyTowerQuotient K τ e k I U J :=
  Submodule.factor (Submodule.comap_mono (polyTowerExtIdeal_le_sup hVJ))
/-- Evaluation of `polyTowerSnd` on `Submodule.Quotient.mk p`. -/
@[simp, grind =] theorem polyTowerSnd_apply (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    {J V : Ideal (MvPolynomial (Option τ) K)} (hVJ : V ≤ J) (p : ↥(polyTowerExtIdeal e k I J)) :
    polyTowerSnd e k I U hVJ (Submodule.Quotient.mk p) = Submodule.Quotient.mk p := by rfl
/-- `polyTowerSnd` is surjective whenever `V ≤ J`. -/
theorem polyTowerSnd_surjective (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    {J V : Ideal (MvPolynomial (Option τ) K)} (hVJ : V ≤ J) :
    Function.Surjective (polyTowerSnd e k I U hVJ) :=
  Submodule.factor_surjective (Submodule.comap_mono (polyTowerExtIdeal_le_sup hVJ))
/-- Exactness of `J / V →[polyTowerInl] T_k / W_k →[polyTowerSnd] H_k` at `T_k / W_k`. -/
theorem exact_polyTowerInl_polyTowerSnd (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    {J V : Ideal (MvPolynomial (Option τ) K)} (hVJ : V ≤ J) :
    Function.Exact (polyTowerInl e k I U J V) (polyTowerSnd e k I U hVJ) := by
  rw [LinearMap.exact_iff]; ext q; induction q using Submodule.Quotient.induction_on with | H p =>
  rw [LinearMap.mem_ker, polyTowerSnd_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    LinearMap.mem_range]; refine ⟨exists_polyTowerInl_eq p, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
  induction q₀ using Submodule.Quotient.induction_on with | H j =>
  rw [polyTowerInl_apply, Submodule.Quotient.eq, Submodule.mem_comap] at hq₀
  change X none ^ k * j.1 - p.1 ∈ polyTowerExtIdeal e k U V at hq₀
  simpa [sub_sub_cancel] using Submodule.sub_mem _
    (Submodule.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span rfl) j.2))
    (polyTowerExtIdeal_le_sup (U := U) hVJ hq₀)
/-- `X none ^ k` annihilates `polyTowerQuotient K τ e k I U J` when `I` is monotone, `I_e S ≤ J`. -/
theorem X_none_pow_smul_polyTowerQuotient_eq_zero {e k : ℕ}
    {I U : ℕ → Ideal (MvPolynomial τ K)} {J : Ideal (MvPolynomial (Option τ) K)}
    (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j)
    (hIeJ : Ideal.map (rename (some : τ → Option τ)) (I e) ≤ J)
    (x : polyTowerQuotient K τ e k I U J) :
    (X (none : Option τ) ^ k : MvPolynomial (Option τ) K) • x = 0 := by
  induction x using Submodule.Quotient.induction_on with | H p =>
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  have hle : polyTowerExtIdeal e k I J ≤ J := by
    rw [polyTowerExtIdeal_def]
    exact sup_le (polyTowerIdeal_le_of_map_le hI_mono hIeJ) Ideal.mul_le_right
  exact Submodule.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span rfl) (hle p.2))
/-! ### 2b. `R`-module product decomposition and graded depth of `polyTowerQuotient` -/
variable (K τ) in
private def PolyTowerRMod (e k : ℕ) (I U : ℕ → Ideal (MvPolynomial τ K))
    (J : Ideal (MvPolynomial (Option τ) K)) : Type (max u v) := polyTowerQuotient K τ e k I U J
private noncomputable instance instAddGroupRMod {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)} : AddCommGroup (PolyTowerRMod K τ e k I U J) :=
  inferInstanceAs (AddCommGroup (polyTowerQuotient K τ e k I U J))
private noncomputable instance instModSRMod {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)} :
    Module (MvPolynomial (Option τ) K) (PolyTowerRMod K τ e k I U J) :=
  inferInstanceAs (Module (MvPolynomial (Option τ) K) (polyTowerQuotient K τ e k I U J))
private noncomputable instance instModRRMod {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)} :
    Module (MvPolynomial τ K) (PolyTowerRMod K τ e k I U J) :=
  Module.compHom (polyTowerQuotient K τ e k I U J) (polyEmbedR K τ)
private noncomputable def polyTowerRModEquivS {e k : ℕ}
    {I U : ℕ → Ideal (MvPolynomial τ K)} {J : Ideal (MvPolynomial (Option τ) K)} :
    PolyTowerRMod K τ e k I U J ≃ₗ[MvPolynomial (Option τ) K] polyTowerQuotient K τ e k I U J :=
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private lemma polyCoeff_mem_of_mem_sup_span_X_pow {e k : ℕ} {L : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)} (hL_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → L i ≤ L j)
    {p : MvPolynomial (Option τ) K}
    (hp : p ∈ polyTowerIdeal e L ⊔ Ideal.span {X (none : Option τ) ^ k} * J) (m : Fin k) :
    polyCoeff m.1 p ∈ L (min m.1 e) := by
  rcases Submodule.mem_sup.mp hp with ⟨u, hu, z, hz, rfl⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mul_le_left hz)
  rw [polyCoeff_add, polyCoeff_X_none_pow_mul, ite_eq_left_iff.mpr fun h ↦ absurd m.2 h, add_zero]
  exact (mem_polyTowerIdeal_iff hL_mono).mp hu m.1
private lemma mem_sup_span_X_pow_iff_of_mem_ext {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hIeJ : Ideal.map (rename (some : τ → Option τ)) (I e) ≤ J)
    {p : MvPolynomial (Option τ) K} (hp : p ∈ polyTowerExtIdeal e k I J) :
    p ∈ polyTowerIdeal e U ⊔ Ideal.span {X (none : Option τ) ^ k} * J ↔
      ∀ m : Fin k, polyCoeff m.1 p ∈ U (min m.1 e) := by
  refine ⟨polyCoeff_mem_of_mem_sup_span_X_pow hU_mono, fun hcoeff ↦ ?_⟩
  rw [polyTowerExtIdeal_def] at hp; rcases Submodule.mem_sup.mp hp with ⟨a, ha, z, hz, rfl⟩
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right hz)
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mul_le_left hz)
  rw [← sum_X_none_pow_mul_rename_polyCoeff a]; refine Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases hmk : m < k
  · have hpa := hcoeff ⟨m, hmk⟩
    rw [polyCoeff_add, polyCoeff_X_none_pow_mul, ite_eq_left_iff.mpr (by omega), add_zero] at hpa
    exact Submodule.mem_sup_left (term_mem_polyTowerIdeal m hpa)
  · have hpe : polyCoeff m a ∈ I e := by
      simpa [Nat.min_eq_right (by omega : e ≤ m)] using (mem_polyTowerIdeal_iff hI_mono).mp ha m
    rw [show (X (none : Option τ) : MvPolynomial (Option τ) K) ^ m =
        X none ^ k * X none ^ (m - k) by rw [← pow_add, Nat.add_sub_of_le (by omega)], mul_assoc]
    exact Submodule.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span rfl)
      (Ideal.mul_mem_left _ _ (hIeJ (Ideal.mem_map_of_mem _ hpe))))
private noncomputable def polyTowerRModEquivPi {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)}
    {J : Ideal (MvPolynomial (Option τ) K)} (hk : e < k)
    (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hIeJ : Ideal.map (rename (some : τ → Option τ)) (I e) ≤ J) :
    PolyTowerRMod K τ e k I U J ≃ₗ[MvPolynomial τ K]
      ((m : Fin k) → MonomialFactor K τ (I (min m.1 e)) (U (min m.1 e))) := by
  let P := (m : Fin k) → MonomialFactor K τ (I (min m.1 e)) (U (min m.1 e))
  let raw : ↥(polyTowerExtIdeal e k I J) → P := fun ⟨p, hp⟩ m ↦ Submodule.Quotient.mk
    ⟨polyCoeff m.1 p,
      polyCoeff_mem_of_mem_sup_span_X_pow (J := J) hI_mono (by rwa [polyTowerExtIdeal_def] at hp) m⟩
  let desc : polyTowerQuotient K τ e k I U J → P :=
    Quotient.lift raw fun p q hpq ↦ funext fun m ↦ by
      have hmem : p.1 - q.1 ∈ polyTowerIdeal e U ⊔ Ideal.span {X (none : Option τ) ^ k} * J := by
        simpa [Submodule.mem_comap] using (Submodule.quotientRel_def _).mp hpq
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      change polyCoeff m.1 p.1 - polyCoeff m.1 q.1 ∈ U (min m.1 e); rw [← polyCoeff_sub]
      exact (mem_sup_span_X_pow_iff_of_mem_ext hk hI_mono hU_mono hIeJ
        ((polyTowerExtIdeal e k I J).sub_mem p.2 q.2)).mp hmem m
  let φ : PolyTowerRMod K τ e k I U J →ₗ[MvPolynomial τ K] P :=
    { toFun := desc
      map_add' := fun x y ↦ by
        induction x using Submodule.Quotient.induction_on with | H a =>
        induction y using Submodule.Quotient.induction_on with | H b =>
        funext m; change raw (a + b) m = raw a m + raw b m; rw [← Submodule.Quotient.mk_add]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (polyCoeff_add m.1 a.1 b.1))
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        induction x using Submodule.Quotient.induction_on with | H a =>
        funext m; change raw (rename some r • a) m = r • raw a m; rw [← Submodule.Quotient.mk_smul]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (polyCoeff_rename_some_mul m.1 r a.1)) }
  refine LinearEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩
  · induction x using Submodule.Quotient.induction_on with | H w₁ =>
    induction y using Submodule.Quotient.induction_on with | H w₂ =>
    change raw w₁ = raw w₂ at hxy
    have hcoeff : ∀ m : Fin k, polyCoeff m.1 (w₁.1 - w₂.1) ∈ U (min m.1 e) := fun m ↦ by
      have hm := congrFun hxy m; rw [Submodule.Quotient.eq, Submodule.mem_comap] at hm
      change polyCoeff m.1 w₁.1 - polyCoeff m.1 w₂.1 ∈ U (min m.1 e) at hm; rwa [polyCoeff_sub]
    change (Submodule.Quotient.mk w₁ : polyTowerQuotient K τ e k I U J) = Submodule.Quotient.mk w₂
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    exact (mem_sup_span_X_pow_iff_of_mem_ext hk hI_mono hU_mono hIeJ
      ((polyTowerExtIdeal e k I J).sub_mem w₁.2 w₂.2)).mpr hcoeff
  · choose r hr using fun m : Fin k ↦ Submodule.Quotient.mk_surjective _ (g m)
    let p : MvPolynomial (Option τ) K :=
      ∑ m : Fin k, X (none : Option τ) ^ m.1 * rename (some : τ → Option τ) (r m).1
    have hp : p ∈ polyTowerExtIdeal e k I J := by
      rw [polyTowerExtIdeal_def]; exact Submodule.mem_sup_left
        (Submodule.sum_mem _ fun m _ ↦ term_mem_polyTowerIdeal m.1 (r m).2)
    refine ⟨(Submodule.Quotient.mk ⟨p, hp⟩ : polyTowerQuotient K τ e k I U J), funext fun m₀ ↦ ?_⟩
    have hpcoeff : polyCoeff m₀.1 p = (r m₀).1 := by
      simp only [p, polyCoeff_sum, polyCoeff_X_none_pow_mul, polyCoeff_rename_some]
      rw [Finset.sum_eq_single m₀]; · simp
      · intro m _ hm; split_ifs with h₁ h₂ <;> first | rfl | exact absurd (Fin.ext (by omega)) hm
      · intro hnot; exact absurd (Finset.mem_univ m₀) hnot
    change Submodule.Quotient.mk ⟨polyCoeff m₀.1 p, _⟩ = g m₀
    rw [← hr m₀]; exact congrArg Submodule.Quotient.mk (Subtype.ext hpcoeff)
end TowerIdeals
/-! ### 3. Quotient depth, Graded Nakayama finiteness, and homogeneous prime avoidance -/
section FieldAndPrimeAvoidance
/-- Over a field `K` and finite `τ` (`e < k`, `I, U` monotone, `I_e S ≤ J`), the graded depth of
`polyTowerQuotient` equals `⨅ i : Fin (e + 1), mvPolyGradedDepth K τ (I i / U i)`. -/
theorem mvPolyGradedDepth_polyTowerQuotient {K : Type u} {τ : Type v} [Field K] [Finite τ]
    {e k : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)} {J : Ideal (MvPolynomial (Option τ) K)}
    (hk : e < k) (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j)
    (hIeJ : Ideal.map (rename (some : τ → Option τ)) (I e) ≤ J) :
    mvPolyGradedDepth K (Option τ) (polyTowerQuotient K τ e k I U J) =
      ⨅ i : Fin (e + 1), mvPolyGradedDepth K τ (MonomialFactor K τ (I i.1) (U i.1)) := by
  let mapR := polyEmbedR K τ; let 𝔪R := coordVarIdeal K (Set.univ : Set τ)
  let H := polyTowerQuotient K τ e k I U J
  have hdepth_S_eq : (𝔪R.map mapR).depth (ModuleCat.of (MvPolynomial (Option τ) K) H) =
      mvPolyGradedDepth K (Option τ) H := by
    rw [mvPolyGradedDepth_def, Ideal.depth_eq_iInf_zeroLocus_inter_support,
      Ideal.depth_eq_iInf_zeroLocus_inter_support]
    suffices PrimeSpectrum.zeroLocus (𝔪R.map mapR : Set (MvPolynomial (Option τ) K)) ∩
        Module.support (MvPolynomial (Option τ) K) H = PrimeSpectrum.zeroLocus
          (coordVarIdeal K (Set.univ : Set (Option τ)) : Set (MvPolynomial (Option τ) K)) ∩
        Module.support (MvPolynomial (Option τ) K) H by rw [this]
    ext P; simp only [Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    refine ⟨fun ⟨hP_map, hP_supp⟩ ↦ ⟨?_, hP_supp⟩, fun ⟨hP_S, hP_supp⟩ ↦ ⟨?_, hP_supp⟩⟩
    · rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨o, -, rfl⟩; cases o with
      | some i =>
        have hmem := hP_map (Ideal.mem_map_of_mem mapR
          (by dsimp only [𝔪R]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨i, trivial, rfl⟩))
        change rename (some : τ → Option τ) (X i) ∈ P.asIdeal at hmem; rwa [rename_X] at hmem
      | none =>
        by_contra hxnone
        have hsub : Subsingleton (LocalizedModule P.asIdeal.primeCompl H) :=
          LocalizedModule.subsingleton_iff.mpr fun m ↦
            ⟨(X (none : Option τ) ^ k : MvPolynomial (Option τ) K),
              fun hpow ↦ hxnone (P.isPrime.mem_of_pow_mem k hpow),
              X_none_pow_smul_polyTowerQuotient_eq_zero hI_mono hIeJ m⟩
        exact @not_subsingleton _ (Module.mem_support_iff.mp hP_supp) hsub
    · dsimp only [𝔪R]; rw [Ideal.map_le_iff_le_comap, coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩; change rename (some : τ → Option τ) (X i) ∈ P.asIdeal; rw [rename_X]
      exact hP_S (by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨some i, trivial, rfl⟩)
  let alg : Algebra (MvPolynomial τ K) (MvPolynomial (Option τ) K) := mapR.toAlgebra
  let F : Fin k → Type (max u v) := fun m ↦ MonomialFactor K τ (I (min m.1 e)) (U (min m.1 e))
  let instModPi : Module (MvPolynomial τ K) ((m : Fin k) → F m) := Pi.module (Fin k) F _
  refine (hdepth_S_eq.symm.trans ((Ideal.depth_eq_of_linearEquiv _ polyTowerRModEquivS).symm.trans
    ((@Ideal.depth_restrictScalars_eq_map (MvPolynomial τ K) (MvPolynomial (Option τ) K)
        (PolyTowerRMod K τ e k I U J) _ _ _ alg _ _ _ _ _
        ⟨fun r s x ↦ mul_smul (rename some r) s x⟩
        (Module.Finite.equiv (polyTowerRModEquivS (K := K) (τ := τ) (e := e) (k := k)
          (I := I) (U := U) (J := J)).symm) 𝔪R).symm.trans
      ((@Ideal.depth_eq_of_linearEquiv (MvPolynomial τ K) _ _ _
          (PolyTowerRMod K τ e k I U J) ((m : Fin k) → F m) _ _ _ instModPi 𝔪R
          (polyTowerRModEquivPi hk hI_mono hU_mono hIeJ)).trans (Ideal.depth_pi 𝔪R F))))).trans
    (le_antisymm (le_iInf fun i ↦ ?_) (le_iInf fun m ↦ ?_))
  · refine (iInf_le _ (⟨i.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp i.2) hk⟩ : Fin k)).trans_eq ?_
    dsimp only [F, 𝔪R]; rw [Nat.min_eq_left (Nat.lt_succ_iff.mp i.2), mvPolyGradedDepth_def]
  · exact (iInf_le _ (⟨min m.1 e, Nat.lt_succ_of_le (Nat.min_le_right m.1 e)⟩ :
      Fin (e + 1))).trans_eq (by simp only [F, 𝔪R, mvPolyGradedDepth_def])
/-- Graded Nakayama bound: for homogeneous ideals `I, U` with `¬ I ≤ U`, `depth(I / U) ≤ |τ|`. -/
theorem mvPolyGradedDepth_monomialFactor_le_natCard {K : Type u} {τ : Type v}
    [Field K] [Finite τ] {I U : Ideal (MvPolynomial τ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule τ K))
    (hU : U.IsHomogeneous (homogeneousSubmodule τ K)) (hUI : ¬ I ≤ U) :
    mvPolyGradedDepth K τ (MonomialFactor K τ I U) ≤ Nat.card τ := by
  classical
  let R := MvPolynomial τ K; let 𝔪 := coordVarIdeal K (Set.univ : Set τ)
  let M := MonomialFactor K τ I U; obtain ⟨p₀, hp₀I, hp₀U⟩ := Set.not_subset.mp hUI
  have hex : ∃ d : ℕ, ∃ q : R, q ∈ I ∧ q ∉ U ∧ q.IsHomogeneous d := by
    by_contra hnot; apply hp₀U; change p₀ ∈ U; rw [mem_iff_homogeneousComponent_mem hU]
    exact fun d ↦ of_not_not fun hdU ↦ hnot ⟨d, homogeneousComponent d p₀,
      homogeneousComponent_mem_of_mem hI hp₀I d, hdU, homogeneousComponent_isHomogeneous d p₀⟩
  let d₀ := Nat.find hex; obtain ⟨q₀, hq₀I, hq₀U, hq₀_hom⟩ := Nat.find_spec hex
  have hmin : ∀ c < d₀, ∀ g : R, g ∈ I → g.IsHomogeneous c → g ∈ U :=
    fun c hc g hgI hg_hom ↦ of_not_not fun hgU ↦ Nat.find_min hex hc ⟨g, hgI, hgU, hg_hom⟩
  have hcomp_memU : ∀ z ∈ (𝔪 * I : Ideal R), homogeneousComponent d₀ z ∈ U := fun z hz ↦ by
    refine Submodule.mul_induction_on hz (fun m hm g hg ↦ ?_)
      (fun _ _ hz₁ hz₂ ↦ by rw [map_add]; exact U.add_mem hz₁ hz₂)
    rw [← sum_homogeneousComponent (φ := g), Finset.mul_sum, map_sum]; refine U.sum_mem fun c _ ↦ ?_
    have hgc_hom := homogeneousComponent_isHomogeneous c g
    rw [hgc_hom.homogeneousComponent_mul_right m d₀]; split_ifs with hcd
    · rcases eq_or_lt_of_le hcd with rfl | hlt
      · rw [Nat.sub_self, homogeneousComponent_zero,
          mem_coordVarIdeal_univ_iff_coeff_zero.mp hm, map_zero, zero_mul]; exact U.zero_mem
      · exact U.mul_mem_left _ (hmin c hlt _ (homogeneousComponent_mem_of_mem hI hg c) hgc_hom)
    · exact U.zero_mem
  have hsmul_lt : 𝔪 • (⊤ : Submodule R M) < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hle : 𝔪 • (⊤ : Submodule R M) ≤
        Submodule.map (Submodule.mkQ _) (Submodule.comap I.subtype (𝔪 * I ⊔ U)) := by
      rw [Submodule.smul_le]; intro m hm x _
      induction x using Submodule.Quotient.induction_on with | H g =>
      exact ⟨m • g, Submodule.mem_sup_left (Ideal.mul_mem_mul hm g.2), rfl⟩
    obtain ⟨w, hw_mem, hw_eq⟩ := hle (by rw [htop]; trivial :
      (Submodule.Quotient.mk ⟨q₀, hq₀I⟩ : M) ∈ 𝔪 • (⊤ : Submodule R M))
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap] at hw_eq
    have hq₀_mem : q₀ ∈ (𝔪 * I : Ideal R) ⊔ U := by
      simpa [sub_sub_cancel] using Submodule.sub_mem _
        (Submodule.mem_comap.mp hw_mem) (Submodule.mem_sup_right hw_eq)
    rcases Submodule.mem_sup.mp hq₀_mem with ⟨z, hz, u, hu, hq_eq⟩
    apply hq₀U; rw [← homogeneousComponent_eq_self hq₀_hom, ← hq_eq, map_add]
    exact U.add_mem (hcomp_memU z hz) (homogeneousComponent_mem_of_mem hU hu d₀)
  rw [mvPolyGradedDepth_def, Ideal.depth_eq_sSup_length_isRegular 𝔪 (ModuleCat.of R M) hsmul_lt]
  refine sSup_le ?_; rintro _ ⟨rs, hreg, -, rfl⟩
  have hdimR : ringKrullDim R = (Nat.card τ : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      (RingHom.id R) Function.injective_id
      (fun x ↦ ⟨Polynomial.X - Polynomial.C x, Polynomial.monic_X_sub_C x, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self x⟩)
  exact WithBot.coe_le_coe.mp
    (hreg.length_le_supportDim.trans ((Module.supportDim_le_ringKrullDim R M).trans_eq hdimR))
/-- Graded Nakayama finiteness: for homogeneous ideals `I, U` with `¬ I ≤ U`, `depth(I / U) < ⊤`. -/
theorem mvPolyGradedDepth_monomialFactor_lt_top_of_not_le {K : Type u} {τ : Type v}
    [Field K] [Finite τ] {I U : Ideal (MvPolynomial τ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule τ K))
    (hU : U.IsHomogeneous (homogeneousSubmodule τ K)) (hUI : ¬ I ≤ U) :
    mvPolyGradedDepth K τ (MonomialFactor K τ I U) < ⊤ :=
  (mvPolyGradedDepth_monomialFactor_le_natCard hI hU hUI).trans_lt (ENat.natCast_lt_top _)
/-- Graded Nakayama finiteness: for homogeneous ideals `U < I`, `depth(I / U) < ⊤`. -/
theorem mvPolyGradedDepth_monomialFactor_lt_top {K : Type u} {τ : Type v}
    [Field K] [Finite τ] {I U : Ideal (MvPolynomial τ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule τ K))
    (hU : U.IsHomogeneous (homogeneousSubmodule τ K)) (hUI : U < I) :
    mvPolyGradedDepth K τ (MonomialFactor K τ I U) < ⊤ :=
  mvPolyGradedDepth_monomialFactor_lt_top_of_not_le hI hU hUI.not_ge
/-- Homogeneous prime avoidance for finite families of primes not containing `coordVarIdeal`. -/
theorem exists_homogeneous_mem_coordVarIdeal_notMem_primes {K : Type u} {τ : Type v}
    [CommRing K] [Nonempty τ] (𝒜 : Finset (Ideal (MvPolynomial τ K))) (hprime : ∀ P ∈ 𝒜, P.IsPrime)
    (hnotle : ∀ P ∈ 𝒜, ¬ coordVarIdeal K (Set.univ : Set τ) ≤ P) :
    ∃ f : MvPolynomial τ K, (∃ d : ℕ, 1 ≤ d ∧ f.IsHomogeneous d) ∧
      f ∈ coordVarIdeal K (Set.univ : Set τ) ∧ ∀ P ∈ 𝒜, f ∉ P := by
  classical
  let R := MvPolynomial τ K; let ℋ := homogeneousSubmodule τ K
  let 𝔪 := coordVarIdeal K (Set.univ : Set τ)
  let ℬ : Finset (Ideal R) := 𝒜.image fun P ↦ (P.homogeneousCore ℋ).toIdeal
  let 𝒞 : Finset (Ideal R) := ℬ.filter fun Q ↦ Maximal (· ∈ ℬ) Q
  suffices key : ∀ (𝒟 : Finset (Ideal R)),
      (∀ Q ∈ 𝒟, Q.IsHomogeneous ℋ ∧ Q.IsPrime ∧ ¬ 𝔪 ≤ Q) →
      (∀ Q₁ ∈ 𝒟, ∀ Q₂ ∈ 𝒟, Q₁ ≤ Q₂ → Q₁ = Q₂) →
      ∃ f : R, (∃ d : ℕ, 1 ≤ d ∧ f.IsHomogeneous d) ∧ f ∈ 𝔪 ∧ ∀ Q ∈ 𝒟, f ∉ Q by
    obtain ⟨f, ⟨d, hd, hf_hom⟩, hf_𝔪, hf_𝒞⟩ := key 𝒞
      (fun Q hQ ↦ by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (Finset.filter_subset _ ℬ hQ)
        exact ⟨HomogeneousIdeal.isHomogeneous _, (hprime P hP).homogeneousCore,
          fun hle ↦ hnotle P hP (hle.trans (Ideal.toIdeal_homogeneousCore_le ℋ P))⟩)
      (fun _ hQ₁ _ hQ₂ hle ↦ (Finset.mem_filter.mp hQ₁).2.eq_of_le (Finset.mem_filter.mp hQ₂).1 hle)
    refine ⟨f, ⟨d, hd, hf_hom⟩, hf_𝔪, fun P hP hfP ↦ ?_⟩
    obtain ⟨Q', hQ'_le, hQ'_max⟩ := Finset.exists_le_maximal ℬ (Finset.mem_image_of_mem _ hP)
    exact hf_𝒞 Q' (Finset.mem_filter.mpr ⟨hQ'_max.prop, hQ'_max⟩)
      (hQ'_le (Ideal.mem_homogeneousCore_of_homogeneous_of_mem (𝒜 := ℋ) ⟨d, hf_hom⟩ hfP))
  intro 𝒟; induction 𝒟 using Finset.induction_on with
  | empty =>
    intro _ _; obtain ⟨i⟩ := ‹Nonempty τ›
    refine ⟨X i, ⟨1, le_rfl, isHomogeneous_X K i⟩, ?_, by simp⟩
    rw [show 𝔪 = Ideal.span (X '' (Set.univ : Set τ)) from coordVarIdeal_def K Set.univ]
    exact Ideal.subset_span ⟨i, Set.mem_univ i, rfl⟩
  | @insert Q₀ S hQ₀_notMem ih =>
    intro h_prop h_incomp
    obtain ⟨a, ⟨da, hda, ha_hom⟩, ha_𝔪, ha_S⟩ := ih
      (fun Q hQ ↦ h_prop Q (Finset.mem_insert_of_mem hQ))
      (fun _ h₁ _ h₂ ↦ h_incomp _ (Finset.mem_insert_of_mem h₁) _ (Finset.mem_insert_of_mem h₂))
    by_cases ha_Q₀ : a ∉ Q₀
    · refine ⟨a, ⟨da, hda, ha_hom⟩, ha_𝔪, fun Q hQ ↦ ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQS <;> [exact ha_Q₀; exact ha_S Q hQS]
    · push Not at ha_Q₀; let B : Ideal R := 𝔪 * ∏ Q ∈ S, Q
      rcases h_prop Q₀ (Finset.mem_insert_self Q₀ S) with ⟨hQ₀_hom, hQ₀_prime, hQ₀_notle⟩
      have hB_hom : B.IsHomogeneous ℋ :=
        (isMonomialIdeal_coordVarIdeal K (Set.univ : Set τ)).isHomogeneous.mul
          (Finset.prod_induction (id : Ideal R → Ideal R) (fun I : Ideal R ↦ I.IsHomogeneous ℋ)
            (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
            ((Ideal.one_eq_top (R := R)).symm ▸ Ideal.IsHomogeneous.top ℋ)
            fun Q hQ ↦ (h_prop Q (Finset.mem_insert_of_mem hQ)).1)
      have hB_notle : ¬ B ≤ Q₀ := fun hle ↦ by
        rcases hQ₀_prime.mul_le.mp hle with h𝔪_le | hprod_le
        · exact hQ₀_notle h𝔪_le
        · obtain ⟨Q, hQ, hQQ₀⟩ := hQ₀_prime.prod_le.mp hprod_le
          exact hQ₀_notMem ((h_incomp Q (Finset.mem_insert_of_mem hQ) Q₀
            (Finset.mem_insert_self Q₀ S) hQQ₀) ▸ hQ)
      obtain ⟨x, hxB, hxQ₀⟩ := Set.not_subset.mp hB_notle
      obtain ⟨db, hdb_notMem⟩ : ∃ db : ℕ, homogeneousComponent db x ∉ Q₀ := by
        by_contra! hall; exact hxQ₀ ((mem_iff_homogeneousComponent_mem hQ₀_hom x).mpr hall)
      let b := homogeneousComponent db x
      have hbB : b ∈ B := homogeneousComponent_mem_of_mem hB_hom hxB db
      have hb_hom : b.IsHomogeneous db := homogeneousComponent_isHomogeneous db x
      have hb_𝔪 : b ∈ 𝔪 := Ideal.mul_le_left hbB
      have hdb_pos : 1 ≤ db := by
        rcases eq_or_ne db 0 with rfl | hdb
        · have hc0 : b.coeff 0 = 0 := mem_coordVarIdeal_univ_iff_coeff_zero.mp hb_𝔪
          have hbx : b.coeff 0 = x.coeff 0 := by
            change (homogeneousComponent 0 x).coeff 0 = _; rw [homogeneousComponent_zero]; simp
          rw [homogeneousComponent_zero, ← hbx, hc0, map_zero] at hdb_notMem
          exact absurd Q₀.zero_mem hdb_notMem
        · omega
      refine ⟨a ^ db + b ^ da, ⟨da * db, Nat.mul_pos (by omega) (by omega),
          (ha_hom.pow db).add (mul_comm db da ▸ hb_hom.pow da)⟩,
        𝔪.add_mem (Ideal.pow_mem_of_mem 𝔪 ha_𝔪 db (by omega))
          (Ideal.pow_mem_of_mem 𝔪 hb_𝔪 da (by omega)), fun Q hQ hsum ↦ ?_⟩
      rcases Finset.mem_insert.mp hQ with hQQ₀ | hQS
      · rw [hQQ₀] at hsum
        exact hdb_notMem (hQ₀_prime.mem_of_pow_mem da (by
          simpa [add_sub_cancel_left] using
            Q₀.sub_mem hsum (Ideal.pow_mem_of_mem Q₀ ha_Q₀ db (by omega))))
      · have hb_Q : b ∈ Q := (Ideal.prod_le_inf.trans (Finset.inf_le hQS)) (Ideal.mul_le_right hbB)
        exact ha_S Q hQS ((h_prop Q (Finset.mem_insert_of_mem hQS)).2.1.mem_of_pow_mem db (by
          simpa [add_sub_cancel_right] using
            Q.sub_mem hsum (Ideal.pow_mem_of_mem Q hb_Q da (by omega))))
end FieldAndPrimeAvoidance
end Papers.arxiv_1402_5826
