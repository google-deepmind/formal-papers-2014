module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Dual immaculate creation
   operators and a dendriform algebra structure on the quasisymmetric functions",
   arXiv:1410.0079v10, https://arxiv.org/abs/1410.0079, DOI:
   https://doi.org/10.4153/CJM-2016-018-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.NoncommSymmetricFunction.QuasisymmetricSeries
public import PaperLib.RingTheory.RotaBaxter.Dendriform

/-!
# Restricted-Product Operations on Formal Power Series

Formalizes monomial support extrema (`minSupp`, `maxSupp`) and the six restricted-product
operations (`prec`, `succeq`, `preceq`, `succ`, `belgthor`, `tvimadur`) on `MvPowerSeries ℕ+ R`
from Section 3 (`sect.dendri`) of Darij Grinberg, *"Dual immaculate creation operators and a
dendriform algebra structure on the quasisymmetric functions"* (`arXiv:1410.0079v10`), including
Definition `def.Dless`, Remark `rmk.dendri`, Definition `def.belgthor`, Proposition 3.4
(`prop.belgthor.assoc`), and the Remark `rmk.dendri` / `verlong` dendriform algebra structures
under standard Lean axioms.

## Main declarations

- Monomial support extrema: `minSupp`, `maxSupp`.
- Restricted products on `MvPowerSeries ℕ+ R`: `prec`, `succeq`, `preceq`, `succ`, `belgthor`,
  `tvimadur`, continuity, uniqueness, `mvPowerSeriesDendriformLt`, `mvPowerSeriesDendriformLe`,
  and associativity/unitality of `belgthor` and `tvimadur`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset
open scoped MvPowerSeries.WithPiTopology

/-! ### 1. Monomial Support Extrema on `ℕ+ →₀ ℕ` -/

section SupportExtrema

/-- Minimum index in the support of `m : ℕ+ →₀ ℕ`, with `minSupp 0 = ⊤`. -/
noncomputable def minSupp (m : ℕ+ →₀ ℕ) : ℕ∞ := m.support.inf fun i ↦ (i.val : ℕ∞)
theorem minSupp_def (m : ℕ+ →₀ ℕ) : minSupp m = m.support.inf fun i ↦ (i.val : ℕ∞) := by
  rw [minSupp]
@[simp, grind =] theorem minSupp_zero : minSupp 0 = ⊤ := by simp [minSupp_def]
@[simp, grind =] theorem minSupp_eq_top_iff {m : ℕ+ →₀ ℕ} : minSupp m = ⊤ ↔ m = 0 := by
  rw [minSupp_def, Finset.inf_eq_top_iff]
  exact ⟨fun h ↦ Finsupp.support_eq_empty.mp (eq_empty_iff_forall_notMem.mpr fun i hi ↦
    ENat.natCast_ne_top i.val (h i hi)), fun h i hi ↦ by simp [h] at hi⟩
theorem one_le_minSupp (m : ℕ+ →₀ ℕ) : (1 : ℕ∞) ≤ minSupp m :=
  (minSupp_def m).symm ▸ Finset.le_inf_iff.mpr fun i _ ↦ by exact_mod_cast i.pos
theorem pos_minSupp (m : ℕ+ →₀ ℕ) : 0 < minSupp m :=
  lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (one_le_minSupp m)
@[simp, grind =] theorem minSupp_single {i : ℕ+} {c : ℕ} (hc : c ≠ 0) :
    minSupp (Finsupp.single i c) = i.val := by simp [minSupp_def, Finsupp.support_single i hc]
private lemma support_add_pnat (m₁ m₂ : ℕ+ →₀ ℕ) :
    (m₁ + m₂).support = m₁.support ∪ m₂.support := by
  ext i; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, mem_union]; omega
@[simp, grind =] theorem minSupp_add (m₁ m₂ : ℕ+ →₀ ℕ) :
    minSupp (m₁ + m₂) = min (minSupp m₁) (minSupp m₂) := by
  rw [minSupp_def, minSupp_def, minSupp_def, support_add_pnat, Finset.inf_union]
theorem le_minSupp_iff {a : ℕ∞} {m : ℕ+ →₀ ℕ} :
    a ≤ minSupp m ↔ ∀ i ∈ m.support, a ≤ (i.val : ℕ∞) := (minSupp_def m).symm ▸ Finset.le_inf_iff
theorem minSupp_lt_iff {m : ℕ+ →₀ ℕ} {a : ℕ∞} :
    minSupp m < a ↔ ∃ i ∈ m.support, (i.val : ℕ∞) < a := by
  by_cases hm : m = 0; · subst hm; simp
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf m.support
    (Finsupp.support_nonempty_iff.mpr hm) fun i ↦ (i.val : ℕ∞)
  rw [minSupp_def, hmin]
  exact ⟨fun h ↦ ⟨i₀, hi₀, h⟩, fun ⟨i, hi, hia⟩ ↦ lt_of_le_of_lt (hmin ▸ Finset.inf_le hi) hia⟩
theorem minSupp_le_iff {m : ℕ+ →₀ ℕ} {a : ℕ∞} :
    minSupp m ≤ a ↔ a = ⊤ ∨ ∃ i ∈ m.support, (i.val : ℕ∞) ≤ a := by
  by_cases hm : m = 0; · subst hm; simp
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf m.support
    (Finsupp.support_nonempty_iff.mpr hm) fun i ↦ (i.val : ℕ∞)
  rw [minSupp_def, hmin]
  exact ⟨fun h ↦ Or.inr ⟨i₀, hi₀, h⟩,
    fun h ↦ h.elim (· ▸ le_top) fun ⟨i, hi, hia⟩ ↦ le_trans (hmin ▸ Finset.inf_le hi) hia⟩
theorem minSupp_lt_minSupp_iff (m₁ m₂ : ℕ+ →₀ ℕ) :
    minSupp m₁ < minSupp m₂ ↔ ∃ i ∈ m₁.support, ∀ j ∈ m₂.support, i < j := by
  rw [minSupp_lt_iff]
  refine ⟨fun ⟨i, hi, hi2⟩ ↦ ⟨i, hi, fun j hj ↦ (PNat.coe_lt_coe i j).mp
    (ENat.natCast_lt_natCast.mp (lt_of_lt_of_le hi2 (le_minSupp_iff.mp le_rfl j hj)))⟩,
    fun ⟨i, hi, hij⟩ ↦ ⟨i, hi, ?_⟩⟩
  by_cases hm2 : m₂ = 0; · subst hm2; simp
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf m₂.support
    (Finsupp.support_nonempty_iff.mpr hm2) fun j ↦ (j.val : ℕ∞)
  rw [minSupp_def, hmin]
  exact ENat.natCast_lt_natCast.mpr ((PNat.coe_lt_coe i j₀).mpr (hij j₀ hj₀))

/-- Maximum index in the support of `m : ℕ+ →₀ ℕ`, with `maxSupp 0 = 0`. -/
noncomputable def maxSupp (m : ℕ+ →₀ ℕ) : ℕ∞ := ((m.support.sup PNat.val : ℕ) : ℕ∞)
theorem maxSupp_def (m : ℕ+ →₀ ℕ) :
    maxSupp m = ((m.support.sup PNat.val : ℕ) : ℕ∞) := by rw [maxSupp]
@[simp, grind =] theorem maxSupp_zero : maxSupp 0 = 0 := by simp [maxSupp_def]
@[simp, grind =] theorem maxSupp_eq_zero_iff {m : ℕ+ →₀ ℕ} : maxSupp m = 0 ↔ m = 0 := by
  rw [maxSupp_def, Nat.cast_eq_zero, show (0 : ℕ) = ⊥ from rfl, Finset.sup_eq_bot_iff]
  exact ⟨fun h ↦ Finsupp.support_eq_empty.mp (eq_empty_iff_forall_notMem.mpr fun i hi ↦
    i.pos.ne' (h i hi)), fun h i hi ↦ by simp [h] at hi⟩
theorem maxSupp_lt_top (m : ℕ+ →₀ ℕ) : maxSupp m < ⊤ := ENat.natCast_lt_top _
@[simp, grind =] theorem maxSupp_single {i : ℕ+} {c : ℕ} (hc : c ≠ 0) :
    maxSupp (Finsupp.single i c) = i.val := by simp [maxSupp_def, Finsupp.support_single i hc]
@[simp, grind =] theorem maxSupp_add (m₁ m₂ : ℕ+ →₀ ℕ) :
    maxSupp (m₁ + m₂) = max (maxSupp m₁) (maxSupp m₂) := by
  rw [maxSupp_def, maxSupp_def, maxSupp_def, support_add_pnat, Finset.sup_union]
  change ((m₁.support.sup PNat.val ⊔ m₂.support.sup PNat.val : ℕ) : ℕ∞) = _
  rcases le_total (m₁.support.sup PNat.val) (m₂.support.sup PNat.val) with h | h
  · rw [sup_eq_right.mpr h, max_eq_right (ENat.natCast_le_natCast.mpr h)]
  · rw [sup_eq_left.mpr h, max_eq_left (ENat.natCast_le_natCast.mpr h)]
theorem maxSupp_le_iff {m : ℕ+ →₀ ℕ} {a : ℕ∞} :
    maxSupp m ≤ a ↔ ∀ i ∈ m.support, (i.val : ℕ∞) ≤ a := by
  rw [maxSupp_def]; cases a with | top => simp | coe n => simp [Finset.sup_le_iff]
theorem maxSupp_le_minSupp_iff (m₁ m₂ : ℕ+ →₀ ℕ) :
    maxSupp m₁ ≤ minSupp m₂ ↔ ∀ i ∈ m₁.support, ∀ j ∈ m₂.support, i ≤ j := by
  rw [maxSupp_le_iff]; simp_rw [le_minSupp_iff, ENat.natCast_le_natCast, PNat.coe_le_coe]
theorem maxSupp_lt_minSupp_iff (m₁ m₂ : ℕ+ →₀ ℕ) :
    maxSupp m₁ < minSupp m₂ ↔ ∀ i ∈ m₁.support, ∀ j ∈ m₂.support, i < j := by
  by_cases hm1 : m₁ = 0; · subst hm1; simp [pos_minSupp]
  by_cases hm2 : m₂ = 0; · subst hm2; simp [maxSupp_lt_top]
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf m₂.support
    (Finsupp.support_nonempty_iff.mpr hm2) fun j ↦ (j.val : ℕ∞)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup m₁.support
    (Finsupp.support_nonempty_iff.mpr hm1) PNat.val
  refine ⟨fun h i hi j hj ↦ (PNat.coe_lt_coe i j).mp (ENat.natCast_lt_natCast.mp
    (lt_of_le_of_lt (maxSupp_le_iff.mp le_rfl i hi)
      (lt_of_lt_of_le h (le_minSupp_iff.mp le_rfl j hj)))), fun h ↦ ?_⟩
  rw [minSupp_def, hmin, maxSupp_def, ENat.natCast_lt_natCast, hmax]
  exact (PNat.coe_lt_coe i₀ j₀).mp (h i₀ hi₀ j₀ hj₀)

end SupportExtrema

/-! ### 2. Six Restricted-Product Operations on `MvPowerSeries ℕ+ R` -/

section MvPowerSeriesRestricted

private noncomputable def restrictMul (R : Type*) [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P] :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
  LinearMap.mk₂ R
    (fun f g q ↦ ∑ p ∈ Finset.antidiagonal q,
      if P p.1 p.2 then MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0)
    (fun f₁ f₂ g ↦ MvPowerSeries.ext fun q ↦ by
      simp only [MvPowerSeries.coeff_apply]
      change (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
        MvPowerSeries.coeff p.1 (f₁ + f₂) * MvPowerSeries.coeff p.2 g else 0) =
        (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
          MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 g else 0) +
        (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
          MvPowerSeries.coeff p.1 f₂ * MvPowerSeries.coeff p.2 g else 0)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add]; split_ifs <;> simp [add_mul])
    (fun c f g ↦ MvPowerSeries.ext fun q ↦ by
      simp only [MvPowerSeries.coeff_apply]
      change (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
        MvPowerSeries.coeff p.1 (c • f) * MvPowerSeries.coeff p.2 g else 0) =
        c • ∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_smul, smul_eq_mul]; split_ifs <;> simp [mul_assoc])
    (fun f g₁ g₂ ↦ MvPowerSeries.ext fun q ↦ by
      simp only [MvPowerSeries.coeff_apply]
      change (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 (g₁ + g₂) else 0) =
        (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g₁ else 0) +
        (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g₂ else 0)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add]; split_ifs <;> simp [mul_add])
    (fun c f g ↦ MvPowerSeries.ext fun q ↦ by
      simp only [MvPowerSeries.coeff_apply]
      change (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 (c • g) else 0) =
        c • ∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_smul, smul_eq_mul]; split_ifs <;> simp [mul_left_comm])

private lemma coeff_restrictMul {R : Type*} [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P]
    (f g : MvPowerSeries ℕ+ R) (q : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff q (restrictMul R P f g) = ∑ p ∈ Finset.antidiagonal q,
      if P p.1 p.2 then MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := rfl

private lemma monomial_restrictMul_monomial {R : Type*} [CommSemiring R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P] (m n : ℕ+ →₀ ℕ) (a b : R) :
    restrictMul R P (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) =
      if P m n then MvPowerSeries.monomial (m + n) (a * b) else 0 := by
  classical ext q; rw [coeff_restrictMul]
  by_cases hq : q = m + n
  · subst hq; rw [Finset.sum_eq_single (m, n)]
    · split_ifs <;> simp [MvPowerSeries.coeff_monomial_same]
    · intro p _ hne
      by_cases hp1 : p.1 = m
      · have hp2 : p.2 ≠ n := fun h ↦ hne (Prod.ext hp1 h)
        rw [MvPowerSeries.coeff_monomial_ne hp2, mul_zero, ite_self]
      · rw [MvPowerSeries.coeff_monomial_ne hp1, zero_mul, ite_self]
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) h
  · have hzero : (∑ p ∈ Finset.antidiagonal q, if P p.1 p.2 then
        MvPowerSeries.coeff p.1 (MvPowerSeries.monomial m a) *
          MvPowerSeries.coeff p.2 (MvPowerSeries.monomial n b) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases hp1 : p.1 = m
      · have hp2 : p.2 ≠ n :=
          fun h ↦ hq ((Finset.mem_antidiagonal.mp hp).symm.trans (by rw [hp1, h]))
        rw [MvPowerSeries.coeff_monomial_ne hp2, mul_zero, ite_self]
      · rw [MvPowerSeries.coeff_monomial_ne hp1, zero_mul, ite_self]
    rw [hzero]
    by_cases hP : P m n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h), MvPowerSeries.coeff_monomial_ne hq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP), map_zero]

private lemma continuous_restrictMul {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousMul R] (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P] :
    Continuous (fun p : MvPowerSeries ℕ+ R × MvPowerSeries ℕ+ R ↦ restrictMul R P p.1 p.2) :=
  continuous_pi fun q ↦ continuous_finsetSum (Finset.antidiagonal q) fun r _ ↦ by
    by_cases hr : P r.1 r.2
    · simp only [hr, ↓reduceIte]
      exact ((MvPowerSeries.WithPiTopology.continuous_coeff R r.1).comp continuous_fst).mul
        ((MvPowerSeries.WithPiTopology.continuous_coeff R r.2).comp continuous_snd)
    · simp only [hr, ↓reduceIte]; exact continuous_const

private lemma hasSum_restrictMul_left {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P] (f g : MvPowerSeries ℕ+ R) :
    HasSum (fun m : ℕ+ →₀ ℕ ↦
      restrictMul R P (MvPowerSeries.monomial m (MvPowerSeries.coeff m f)) g)
      (restrictMul R P f g) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro q
  have hsum : (∑ m ∈ (Finset.antidiagonal q).image Prod.fst, MvPowerSeries.coeff q
      (restrictMul R P (MvPowerSeries.monomial m (MvPowerSeries.coeff m f)) g)) =
      MvPowerSeries.coeff q (restrictMul R P f g) := by
    simp_rw [coeff_restrictMul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ (Finset.sum_eq_single p.1 (fun m _ hm ↦ by
      rw [MvPowerSeries.coeff_monomial_ne hm.symm, zero_mul, ite_self]) (fun h ↦
      absurd (mem_image_of_mem _ hp) h)).trans (by rw [MvPowerSeries.coeff_monomial_same])
  rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_; rw [coeff_restrictMul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hne : p.1 ≠ m := fun h ↦ hm (h ▸ mem_image_of_mem _ hp)
  rw [MvPowerSeries.coeff_monomial_ne hne, zero_mul, ite_self]

private lemma hasSum_restrictMul_right {R : Type*} [CommSemiring R] [TopologicalSpace R]
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P] (f g : MvPowerSeries ℕ+ R) :
    HasSum (fun n : ℕ+ →₀ ℕ ↦
      restrictMul R P f (MvPowerSeries.monomial n (MvPowerSeries.coeff n g)))
      (restrictMul R P f g) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro q
  have hsum : (∑ n ∈ (Finset.antidiagonal q).image Prod.snd, MvPowerSeries.coeff q
      (restrictMul R P f (MvPowerSeries.monomial n (MvPowerSeries.coeff n g)))) =
      MvPowerSeries.coeff q (restrictMul R P f g) := by
    simp_rw [coeff_restrictMul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ (Finset.sum_eq_single p.2 (fun n _ hn ↦ by
      rw [MvPowerSeries.coeff_monomial_ne hn.symm, mul_zero, ite_self]) (fun h ↦
      absurd (mem_image_of_mem _ hp) h)).trans (by rw [MvPowerSeries.coeff_monomial_same])
  rw [← hsum]; refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_; rw [coeff_restrictMul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hne : p.2 ≠ n := fun h ↦ hn (h ▸ mem_image_of_mem _ hp)
  rw [MvPowerSeries.coeff_monomial_ne hne, mul_zero, ite_self]

private lemma eq_restrictMul_of_continuous_of_monomial {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [T2Space R] (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ m n : ℕ+ →₀ ℕ, op (MvPowerSeries.monomial m 1) (MvPowerSeries.monomial n 1) =
      if P m n then MvPowerSeries.monomial (m + n) 1 else 0) :
    op = restrictMul R P := by
  refine LinearMap.ext₂ fun f q ↦ ?_
  have hmon_gen (m n : ℕ+ →₀ ℕ) (a b : R) :
      op (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) =
      restrictMul R P (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) := by
    have hsm (u : ℕ+ →₀ ℕ) (c : R) :
        MvPowerSeries.monomial u c = c • MvPowerSeries.monomial (R := R) u 1 := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hsm m a, hsm n b]; simp only [map_smul, LinearMap.smul_apply]
    rw [hmon m n, monomial_restrictMul_monomial, mul_one]
  have hleft (m : ℕ+ →₀ ℕ) (a : R) (g : MvPowerSeries ℕ+ R) :
      op (MvPowerSeries.monomial m a) g = restrictMul R P (MvPowerSeries.monomial m a) g := by
    have h1 := (MvPowerSeries.WithPiTopology.hasSum_of_monomials_self g).map
      (op (MvPowerSeries.monomial m a)).toAddMonoidHom (hcontR _)
    simp_rw [Function.comp_def, LinearMap.toAddMonoidHom_coe, hmon_gen] at h1
    exact h1.unique (hasSum_restrictMul_right P _ g)
  have h1 := (MvPowerSeries.WithPiTopology.hasSum_of_monomials_self f).map
    (op.flip q).toAddMonoidHom (hcontL q)
  simp_rw [Function.comp_def, LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, hleft] at h1
  exact h1.unique (hasSum_restrictMul_left P f q)

section SixOperations

variable (R : Type*) [CommSemiring R]

/-- Left restricted product `f ≺ g` (`minSupp m < minSupp n`, Definition `def.Dless`). -/
noncomputable def prec :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R := by
  classical exact restrictMul R fun m n ↦ minSupp m < minSupp n

/-- Right dendriform restricted product `f succeq g` (`minSupp n ≤ minSupp m`). -/
noncomputable def succeq :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R := by
  classical exact restrictMul R fun m n ↦ minSupp n ≤ minSupp m

/-- Weak-inequality left restricted product `f ≼ g` (`minSupp m ≤ minSupp n`). -/
noncomputable def preceq :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R := by
  classical exact restrictMul R fun m n ↦ minSupp m ≤ minSupp n

/-- Strict-opposite restricted product `f ≻ g` (`minSupp n < minSupp m`). -/
noncomputable def succ :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R := by
  classical exact restrictMul R fun m n ↦ minSupp n < minSupp m

/-- Non-overlapping weak restricted product `belgthor` (`maxSupp m ≤ minSupp n`). -/
noncomputable def belgthor :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R := by
  classical exact restrictMul R fun m n ↦ maxSupp m ≤ minSupp n

/-- Non-overlapping strict restricted product `tvimadur` (`maxSupp m < minSupp n`). -/
noncomputable def tvimadur :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R := by
  classical exact restrictMul R fun m n ↦ maxSupp m < minSupp n

variable {R}

private lemma restrictMul_ext_eq {P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop} (d₁ d₂ : DecidableRel P)
    (f g : MvPowerSeries ℕ+ R) :
    @restrictMul R _ P d₁ f g = fun q ↦ ∑ p ∈ Finset.antidiagonal q,
      @ite R (P p.1 p.2) (d₂ p.1 p.2)
        (MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g) 0 := by
  ext q; rw [coeff_restrictMul]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : P p.1 p.2 <;> simp [hp]

theorem prec_def (f g : MvPowerSeries ℕ+ R) :
    prec R f g = fun q ↦ ∑ p ∈ Finset.antidiagonal q, if minSupp p.1 < minSupp p.2 then
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := restrictMul_ext_eq _ _ f g
theorem succeq_def (f g : MvPowerSeries ℕ+ R) :
    succeq R f g = fun q ↦ ∑ p ∈ Finset.antidiagonal q, if minSupp p.2 ≤ minSupp p.1 then
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := restrictMul_ext_eq _ _ f g
theorem preceq_def (f g : MvPowerSeries ℕ+ R) :
    preceq R f g = fun q ↦ ∑ p ∈ Finset.antidiagonal q, if minSupp p.1 ≤ minSupp p.2 then
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := restrictMul_ext_eq _ _ f g
theorem succ_def (f g : MvPowerSeries ℕ+ R) :
    succ R f g = fun q ↦ ∑ p ∈ Finset.antidiagonal q, if minSupp p.2 < minSupp p.1 then
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := restrictMul_ext_eq _ _ f g
theorem belgthor_def (f g : MvPowerSeries ℕ+ R) :
    belgthor R f g = fun q ↦ ∑ p ∈ Finset.antidiagonal q, if maxSupp p.1 ≤ minSupp p.2 then
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := restrictMul_ext_eq _ _ f g
theorem tvimadur_def (f g : MvPowerSeries ℕ+ R) :
    tvimadur R f g = fun q ↦ ∑ p ∈ Finset.antidiagonal q, if maxSupp p.1 < minSupp p.2 then
      MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := restrictMul_ext_eq _ _ f g

@[simp, grind =] theorem coeff_prec (f g : MvPowerSeries ℕ+ R) (q : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff q (prec R f g) = ∑ p ∈ Finset.antidiagonal q,
      if minSupp p.1 < minSupp p.2 then
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := by rw [prec_def]; rfl
@[simp, grind =] theorem coeff_succeq (f g : MvPowerSeries ℕ+ R) (q : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff q (succeq R f g) = ∑ p ∈ Finset.antidiagonal q,
      if minSupp p.2 ≤ minSupp p.1 then
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := by rw [succeq_def]; rfl
@[simp, grind =] theorem coeff_preceq (f g : MvPowerSeries ℕ+ R) (q : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff q (preceq R f g) = ∑ p ∈ Finset.antidiagonal q,
      if minSupp p.1 ≤ minSupp p.2 then
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := by rw [preceq_def]; rfl
@[simp, grind =] theorem coeff_succ (f g : MvPowerSeries ℕ+ R) (q : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff q (succ R f g) = ∑ p ∈ Finset.antidiagonal q,
      if minSupp p.2 < minSupp p.1 then
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := by rw [succ_def]; rfl
@[simp, grind =] theorem coeff_belgthor (f g : MvPowerSeries ℕ+ R) (q : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff q (belgthor R f g) = ∑ p ∈ Finset.antidiagonal q,
      if maxSupp p.1 ≤ minSupp p.2 then
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := by
  rw [belgthor_def]; rfl
@[simp, grind =] theorem coeff_tvimadur (f g : MvPowerSeries ℕ+ R) (q : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff q (tvimadur R f g) = ∑ p ∈ Finset.antidiagonal q,
      if maxSupp p.1 < minSupp p.2 then
        MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0 := by
  rw [tvimadur_def]; rfl

theorem monomial_prec_monomial (m n : ℕ+ →₀ ℕ) (a b : R) :
    prec R (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) =
      if minSupp m < minSupp n then MvPowerSeries.monomial (m + n) (a * b) else 0 := by
  classical simpa [prec] using monomial_restrictMul_monomial (R := R) _ m n a b
theorem monomial_succeq_monomial (m n : ℕ+ →₀ ℕ) (a b : R) :
    succeq R (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) =
      if minSupp n ≤ minSupp m then MvPowerSeries.monomial (m + n) (a * b) else 0 := by
  classical simpa [succeq] using monomial_restrictMul_monomial (R := R) _ m n a b
theorem monomial_preceq_monomial (m n : ℕ+ →₀ ℕ) (a b : R) :
    preceq R (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) =
      if minSupp m ≤ minSupp n then MvPowerSeries.monomial (m + n) (a * b) else 0 := by
  classical simpa [preceq] using monomial_restrictMul_monomial (R := R) _ m n a b
theorem monomial_succ_monomial (m n : ℕ+ →₀ ℕ) (a b : R) :
    succ R (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) =
      if minSupp n < minSupp m then MvPowerSeries.monomial (m + n) (a * b) else 0 := by
  classical simpa [succ] using monomial_restrictMul_monomial (R := R) _ m n a b
theorem monomial_belgthor_monomial (m n : ℕ+ →₀ ℕ) (a b : R) :
    belgthor R (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) =
      if maxSupp m ≤ minSupp n then MvPowerSeries.monomial (m + n) (a * b) else 0 := by
  classical simpa [belgthor] using monomial_restrictMul_monomial (R := R) _ m n a b
theorem monomial_tvimadur_monomial (m n : ℕ+ →₀ ℕ) (a b : R) :
    tvimadur R (MvPowerSeries.monomial m a) (MvPowerSeries.monomial n b) =
      if maxSupp m < minSupp n then MvPowerSeries.monomial (m + n) (a * b) else 0 := by
  classical simpa [tvimadur] using monomial_restrictMul_monomial (R := R) _ m n a b

theorem one_prec_monomial (n : ℕ+ →₀ ℕ) (b : R) :
    prec R 1 (MvPowerSeries.monomial n b) = 0 := by
  rw [← map_one MvPowerSeries.C, ← MvPowerSeries.monomial_zero_eq_C_apply,
    monomial_prec_monomial]; simp
theorem monomial_prec_one {m : ℕ+ →₀ ℕ} (hm : m ≠ 0) (a : R) :
    prec R (MvPowerSeries.monomial m a) 1 = MvPowerSeries.monomial m a := by
  rw [← map_one MvPowerSeries.C, ← MvPowerSeries.monomial_zero_eq_C_apply, monomial_prec_monomial]
  have hlt : minSupp m < minSupp 0 :=
    minSupp_zero ▸ lt_top_iff_ne_top.mpr fun h ↦ hm (minSupp_eq_top_iff.mp h)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), add_zero, mul_one]
theorem monomial_preceq_one (m : ℕ+ →₀ ℕ) (a : R) :
    preceq R (MvPowerSeries.monomial m a) 1 = MvPowerSeries.monomial m a := by
  rw [← map_one MvPowerSeries.C, ← MvPowerSeries.monomial_zero_eq_C_apply,
    monomial_preceq_monomial]; simp [le_top]
theorem one_preceq_monomial {n : ℕ+ →₀ ℕ} (hn : n ≠ 0) (b : R) :
    preceq R 1 (MvPowerSeries.monomial n b) = 0 := by
  rw [← map_one MvPowerSeries.C, ← MvPowerSeries.monomial_zero_eq_C_apply,
    monomial_preceq_monomial]
  have hnot : ¬ (minSupp 0 ≤ minSupp n) :=
    fun h ↦ hn (minSupp_eq_top_iff.mp (top_le_iff.mp (minSupp_zero ▸ h)))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

theorem continuous_prec [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : MvPowerSeries ℕ+ R × MvPowerSeries ℕ+ R ↦ prec R p.1 p.2) := by
  classical exact continuous_restrictMul _
theorem continuous_succeq [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : MvPowerSeries ℕ+ R × MvPowerSeries ℕ+ R ↦ succeq R p.1 p.2) := by
  classical exact continuous_restrictMul _
theorem continuous_preceq [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : MvPowerSeries ℕ+ R × MvPowerSeries ℕ+ R ↦ preceq R p.1 p.2) := by
  classical exact continuous_restrictMul _
theorem continuous_succ [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : MvPowerSeries ℕ+ R × MvPowerSeries ℕ+ R ↦ succ R p.1 p.2) := by
  classical exact continuous_restrictMul _
theorem continuous_belgthor [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : MvPowerSeries ℕ+ R × MvPowerSeries ℕ+ R ↦ belgthor R p.1 p.2) := by
  classical exact continuous_restrictMul _
theorem continuous_tvimadur [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : MvPowerSeries ℕ+ R × MvPowerSeries ℕ+ R ↦ tvimadur R p.1 p.2) := by
  classical exact continuous_restrictMul _

theorem eq_prec_of_continuous [TopologicalSpace R] [T2Space R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ m n : ℕ+ →₀ ℕ, op (MvPowerSeries.monomial m 1) (MvPowerSeries.monomial n 1) =
      if minSupp m < minSupp n then MvPowerSeries.monomial (m + n) 1 else 0) :
    op = prec R := by
  classical exact eq_restrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon
theorem eq_succeq_of_continuous [TopologicalSpace R] [T2Space R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ m n : ℕ+ →₀ ℕ, op (MvPowerSeries.monomial m 1) (MvPowerSeries.monomial n 1) =
      if minSupp n ≤ minSupp m then MvPowerSeries.monomial (m + n) 1 else 0) :
    op = succeq R := by
  classical exact eq_restrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon
theorem eq_preceq_of_continuous [TopologicalSpace R] [T2Space R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ m n : ℕ+ →₀ ℕ, op (MvPowerSeries.monomial m 1) (MvPowerSeries.monomial n 1) =
      if minSupp m ≤ minSupp n then MvPowerSeries.monomial (m + n) 1 else 0) :
    op = preceq R := by
  classical exact eq_restrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon
theorem eq_succ_of_continuous [TopologicalSpace R] [T2Space R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ m n : ℕ+ →₀ ℕ, op (MvPowerSeries.monomial m 1) (MvPowerSeries.monomial n 1) =
      if minSupp n < minSupp m then MvPowerSeries.monomial (m + n) 1 else 0) :
    op = succ R := by
  classical exact eq_restrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon
theorem eq_belgthor_of_continuous [TopologicalSpace R] [T2Space R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ m n : ℕ+ →₀ ℕ, op (MvPowerSeries.monomial m 1) (MvPowerSeries.monomial n 1) =
      if maxSupp m ≤ minSupp n then MvPowerSeries.monomial (m + n) 1 else 0) :
    op = belgthor R := by
  classical exact eq_restrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon
theorem eq_tvimadur_of_continuous [TopologicalSpace R] [T2Space R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hcontL : ∀ g, Continuous (fun f ↦ op f g)) (hcontR : ∀ f, Continuous (fun g ↦ op f g))
    (hmon : ∀ m n : ℕ+ →₀ ℕ, op (MvPowerSeries.monomial m 1) (MvPowerSeries.monomial n 1) =
      if maxSupp m < minSupp n then MvPowerSeries.monomial (m + n) 1 else 0) :
    op = tvimadur R := by
  classical exact eq_restrictMul_of_continuous_of_monomial _ op hcontL hcontR hmon

theorem preceq_eq_flip_succeq (a b : MvPowerSeries ℕ+ R) : preceq R a b = succeq R b a := by
  ext q; rw [coeff_preceq, coeff_succeq]
  exact Finset.sum_equiv (Equiv.prodComm _ _)
    (fun p ↦ by simp [Finset.mem_antidiagonal, add_comm]) fun _ _ ↦ by simp [mul_comm]
theorem succ_eq_flip_prec (a b : MvPowerSeries ℕ+ R) : succ R a b = prec R b a := by
  ext q; rw [coeff_succ, coeff_prec]
  exact Finset.sum_equiv (Equiv.prodComm _ _)
    (fun p ↦ by simp [Finset.mem_antidiagonal, add_comm]) fun _ _ ↦ by simp [mul_comm]
theorem prec_add_succeq (a b : MvPowerSeries ℕ+ R) : prec R a b + succeq R a b = a * b := by
  classical ext q
  rw [map_add, coeff_prec, coeff_succeq, MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rcases lt_or_ge (minSupp p.1) (minSupp p.2) with h | h <;>
      simp [h, not_le_of_gt, not_lt_of_ge]
theorem preceq_add_succ (a b : MvPowerSeries ℕ+ R) : preceq R a b + succ R a b = a * b := by
  rw [preceq_eq_flip_succeq, succ_eq_flip_prec, add_comm, prec_add_succeq, mul_comm]

private lemma restrictMul_left_right_eq
    (P₁ Q₁ P₂ Q₂ : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop)
    [DecidableRel P₁] [DecidableRel Q₁] [DecidableRel P₂] [DecidableRel Q₂]
    (hcond : ∀ u v w : ℕ+ →₀ ℕ, (Q₁ u v ∧ P₁ (u + v) w) ↔ (Q₂ v w ∧ P₂ u (v + w)))
    (a b c : MvPowerSeries ℕ+ R) :
    restrictMul R P₁ (restrictMul R Q₁ a b) c = restrictMul R P₂ a (restrictMul R Q₂ b c) := by
  ext q; simp_rw [coeff_restrictMul]
  have hL (p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) :
      (if P₁ p.1 p.2 then (∑ r ∈ Finset.antidiagonal p.1,
        if Q₁ r.1 r.2 then MvPowerSeries.coeff r.1 a * MvPowerSeries.coeff r.2 b else 0) *
          MvPowerSeries.coeff p.2 c else 0) =
      ∑ r ∈ Finset.antidiagonal p.1, if Q₁ r.1 r.2 ∧ P₁ (r.1 + r.2) p.2 then
        MvPowerSeries.coeff r.1 a * MvPowerSeries.coeff r.2 b *
          MvPowerSeries.coeff p.2 c else 0 := by
    by_cases hP : P₁ p.1 p.2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h), Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_antidiagonal.mp hr]; by_cases hQ : Q₁ r.1 r.2 <;> simp [hQ, hP]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]
      exact (Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦
        absurd ((Finset.mem_antidiagonal.mp hr).symm ▸ h.2) hP).symm
  have hR (p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) :
      (if P₂ p.1 p.2 then MvPowerSeries.coeff p.1 a * (∑ r ∈ Finset.antidiagonal p.2,
        if Q₂ r.1 r.2 then MvPowerSeries.coeff r.1 b * MvPowerSeries.coeff r.2 c else 0) else 0) =
      ∑ r ∈ Finset.antidiagonal p.2, if Q₂ r.1 r.2 ∧ P₂ p.1 (r.1 + r.2) then
        MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff r.1 b *
          MvPowerSeries.coeff r.2 c else 0 := by
    by_cases hP : P₂ p.1 p.2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hP h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_antidiagonal.mp hr]; by_cases hQ : Q₂ r.1 r.2 <;> simp [hQ, hP, mul_assoc]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]
      exact (Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦
        absurd ((Finset.mem_antidiagonal.mp hr).symm ▸ h.2) hP).symm
  simp_rw [hL, hR, Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x hx ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by rw [← add_assoc, hx.2, hx.1], trivial⟩)
    (fun ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ hx ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ hy h ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
      obtain rfl : x3 = y3 := congrArg (fun z : Σ _ : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ), _ ↦ z.1.1) h
      obtain rfl : x4 = y4 := congrArg (fun z : Σ _ : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ), _ ↦ z.2.1) h
      obtain rfl : x2 = y2 := congrArg (fun z : Σ _ : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ), _ ↦ z.2.2) h
      rw [← hx.2, hy.2])
    (fun ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ hy ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
      exact ⟨⟨(y1 + y3, y4), (y1, y3)⟩, by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
        exact ⟨by rw [add_assoc, hy.2, hy.1], trivial⟩, by simp [hy.2]⟩)
    fun x _ ↦ by simp only [hcond x.2.1 x.2.2 x.1.2]

private lemma restrictMul_one_left (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P]
    (h0 : ∀ m : ℕ+ →₀ ℕ, P 0 m) (a : MvPowerSeries ℕ+ R) : restrictMul R P 1 a = a := by
  classical ext q; rw [coeff_restrictMul, Finset.sum_eq_single (0, q)]
  · simp [h0 q, MvPowerSeries.coeff_one]
  · intro p hp hne
    have h1 : p.1 ≠ 0 :=
      fun h ↦ hne (Prod.ext h (by simpa [h] using Finset.mem_antidiagonal.mp hp))
    simp [MvPowerSeries.coeff_one, h1]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add q)) h

private lemma restrictMul_one_right (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P]
    (h0 : ∀ m : ℕ+ →₀ ℕ, P m 0) (a : MvPowerSeries ℕ+ R) : restrictMul R P a 1 = a := by
  classical ext q; rw [coeff_restrictMul, Finset.sum_eq_single (q, 0)]
  · simp [h0 q, MvPowerSeries.coeff_one]
  · intro p hp hne
    have h2 : p.2 ≠ 0 :=
      fun h ↦ hne (Prod.ext (by simpa [h] using Finset.mem_antidiagonal.mp hp) h)
    simp [MvPowerSeries.coeff_one, h2]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero q)) h

private lemma restrictMul_true_eq_mul (a b : MvPowerSeries ℕ+ R) :
    restrictMul R (fun _ _ ↦ True) a b = a * b := by
  classical ext q; rw [coeff_restrictMul, MvPowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

theorem prec_prec (a b c : MvPowerSeries ℕ+ R) : prec R (prec R a b) c = prec R a (b * c) := by
  classical rw [← restrictMul_true_eq_mul b c]
  refine restrictMul_left_right_eq _ _ _ (fun _ _ ↦ True) (fun u v w ↦ ?_) a b c
  simp only [minSupp_add, true_and, lt_min_iff, min_lt_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.elim id (lt_trans h1)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩⟩
theorem succeq_prec (a b c : MvPowerSeries ℕ+ R) :
    prec R (succeq R a b) c = succeq R a (prec R b c) := by
  classical refine restrictMul_left_right_eq _ _ _ _ (fun u v w ↦ ?_) a b c
  simp only [minSupp_add, min_lt_iff, min_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.elim (lt_of_le_of_lt h1) id, Or.inl h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2.elim id (le_trans (le_of_lt h1)), Or.inr h1⟩⟩
theorem succeq_succeq (a b c : MvPowerSeries ℕ+ R) :
    succeq R a (succeq R b c) = succeq R (a * b) c := by
  classical rw [← restrictMul_true_eq_mul a b]; symm
  refine restrictMul_left_right_eq _ (fun _ _ ↦ True) _ _ (fun u v w ↦ ?_) a b c
  simp only [minSupp_add, true_and, le_min_iff, min_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, Or.inr h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.elim (le_trans h1) id, h1⟩⟩
theorem preceq_preceq (a b c : MvPowerSeries ℕ+ R) :
    preceq R (preceq R a b) c = preceq R a (b * c) := by
  classical rw [← restrictMul_true_eq_mul b c]
  refine restrictMul_left_right_eq _ _ _ (fun _ _ ↦ True) (fun u v w ↦ ?_) a b c
  simp only [minSupp_add, true_and, le_min_iff, min_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.elim id (le_trans h1)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩⟩
theorem succ_preceq (a b c : MvPowerSeries ℕ+ R) :
    preceq R (succ R a b) c = succ R a (preceq R b c) := by
  classical refine restrictMul_left_right_eq _ _ _ _ (fun u v w ↦ ?_) a b c
  simp only [minSupp_add, min_lt_iff, min_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.elim (fun h ↦ le_of_lt (lt_of_lt_of_le h1 h)) id, Or.inl h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2.elim id (lt_of_le_of_lt h1), Or.inr h1⟩⟩
theorem succ_succ (a b c : MvPowerSeries ℕ+ R) :
    succ R a (succ R b c) = succ R (a * b) c := by
  classical rw [← restrictMul_true_eq_mul a b]; symm
  refine restrictMul_left_right_eq _ (fun _ _ ↦ True) _ _ (fun u v w ↦ ?_) a b c
  simp only [minSupp_add, true_and, lt_min_iff, min_lt_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, Or.inr h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.elim (lt_trans h1) id, h1⟩⟩

variable (R) in
/-- Dendriform algebra structure `(≺, ⪰)` on `MvPowerSeries ℕ+ R` (Remark `rmk.dendri`). -/
noncomputable def mvPowerSeriesDendriformLt : DendriformAlgebra R (MvPowerSeries ℕ+ R) where
  prec := prec R; succ := succeq R
  prec_prec' x y z := by rw [prec_add_succeq, prec_prec]
  prec_succ' := succeq_prec
  succ_succ' x y z := by rw [prec_add_succeq, succeq_succeq]
@[simp] theorem mvPowerSeriesDendriformLt_prec (x y : MvPowerSeries ℕ+ R) :
    (mvPowerSeriesDendriformLt R).prec x y = prec R x y := by rw [mvPowerSeriesDendriformLt]
@[simp] theorem mvPowerSeriesDendriformLt_succ (x y : MvPowerSeries ℕ+ R) :
    (mvPowerSeriesDendriformLt R).succ x y = succeq R x y := by rw [mvPowerSeriesDendriformLt]
theorem mvPowerSeriesDendriformLt_totalMul (x y : MvPowerSeries ℕ+ R) :
    (mvPowerSeriesDendriformLt R).totalMul x y = x * y := by
  rw [DendriformAlgebra.totalMul_apply, mvPowerSeriesDendriformLt_prec,
    mvPowerSeriesDendriformLt_succ, prec_add_succeq]

variable (R) in
/-- Dendriform algebra structure `(≼, ≻)` on `MvPowerSeries ℕ+ R` (Remark `rmk.dendri`). -/
noncomputable def mvPowerSeriesDendriformLe : DendriformAlgebra R (MvPowerSeries ℕ+ R) where
  prec := preceq R; succ := succ R
  prec_prec' x y z := by rw [preceq_add_succ, preceq_preceq]
  prec_succ' := succ_preceq
  succ_succ' x y z := by rw [preceq_add_succ, succ_succ]
@[simp] theorem mvPowerSeriesDendriformLe_prec (x y : MvPowerSeries ℕ+ R) :
    (mvPowerSeriesDendriformLe R).prec x y = preceq R x y := by rw [mvPowerSeriesDendriformLe]
@[simp] theorem mvPowerSeriesDendriformLe_succ (x y : MvPowerSeries ℕ+ R) :
    (mvPowerSeriesDendriformLe R).succ x y = succ R x y := by rw [mvPowerSeriesDendriformLe]
theorem mvPowerSeriesDendriformLe_totalMul (x y : MvPowerSeries ℕ+ R) :
    (mvPowerSeriesDendriformLe R).totalMul x y = x * y := by
  rw [DendriformAlgebra.totalMul_apply, mvPowerSeriesDendriformLe_prec,
    mvPowerSeriesDendriformLe_succ, preceq_add_succ]

/-- Associativity of `belgthor` on `MvPowerSeries ℕ+ R` (Proposition 3.4). -/
theorem belgthor_assoc (a b c : MvPowerSeries ℕ+ R) :
    belgthor R (belgthor R a b) c = belgthor R a (belgthor R b c) := by
  classical refine restrictMul_left_right_eq _ _ _ _ (fun u v w ↦ ?_) a b c
  simp only [maxSupp_add, minSupp_add, max_le_iff, le_min_iff]; tauto
/-- Left unitality of `belgthor` on `MvPowerSeries ℕ+ R` (Proposition 3.4). -/
@[simp] theorem one_belgthor (a : MvPowerSeries ℕ+ R) : belgthor R 1 a = a := by
  classical exact restrictMul_one_left (fun u v ↦ maxSupp u ≤ minSupp v) (fun m ↦ by simp) a
/-- Right unitality of `belgthor` on `MvPowerSeries ℕ+ R` (Proposition 3.4). -/
@[simp] theorem belgthor_one (a : MvPowerSeries ℕ+ R) : belgthor R a 1 = a := by
  classical exact restrictMul_one_right (fun u v ↦ maxSupp u ≤ minSupp v) (fun _ ↦ by simp) a
/-- Associativity of `tvimadur` on `MvPowerSeries ℕ+ R`. -/
theorem tvimadur_assoc (a b c : MvPowerSeries ℕ+ R) :
    tvimadur R (tvimadur R a b) c = tvimadur R a (tvimadur R b c) := by
  classical refine restrictMul_left_right_eq _ _ _ _ (fun u v w ↦ ?_) a b c
  simp only [maxSupp_add, minSupp_add, max_lt_iff, lt_min_iff]; tauto
/-- Left unitality of `tvimadur` on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem one_tvimadur (a : MvPowerSeries ℕ+ R) : tvimadur R 1 a = a := by
  classical
  exact restrictMul_one_left (fun u v ↦ maxSupp u < minSupp v) (fun m ↦ by simp [pos_minSupp]) a
/-- Right unitality of `tvimadur` on `MvPowerSeries ℕ+ R`. -/
@[simp] theorem tvimadur_one (a : MvPowerSeries ℕ+ R) : tvimadur R a 1 = a := by
  classical
  exact restrictMul_one_right (fun u v ↦ maxSupp u < minSupp v)
    (fun _ ↦ by simp [maxSupp_lt_top]) a

end SixOperations

end MvPowerSeriesRestricted

end Papers.arxiv_1410_0079
