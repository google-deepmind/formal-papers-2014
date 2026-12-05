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

public import Papers.arxiv_1410_0079.QSymClosure
public import PaperLib.Combinatorics.NoncommSymmetricFunction.ImmaculateTableau
public import PaperLib.Combinatorics.NoncommSymmetricFunction.HopfAlgebra

/-!
# Dual Immaculate Quasisymmetric Functions and Dendriform Creation

Formalizes Section 4 (`sect.dualimmac`) of Darij Grinberg, *"Dual immaculate creation operators
and a dendriform algebra structure on the quasisymmetric functions"* (`arXiv:1410.0079v10`), under
standard Lean axioms:

- Definition 4.2 (`def.dualimmac`) and Proposition 4.3 (`prop.dualimmac.equiv`):
  `dualImmaculateSeries`, `dualImmaculateSeries_eq_sum_kostka_le_lex`, the bridge
  `dualImmaculateSeries_eq_qsymEquivSeries` to `NSym.dualImmaculate`, and duality
  `nsymQSymSeriesPairing_immaculateComp_dualImmaculateSeries`.
- Tableau monomials, standardization, and Lemma `lem.dualImm.trivia` (a)–(c):
  `tableauMonomial`, `enumFinsetOrderIso`, `tableauImage`, `tableauStd`,
  `existsUnique_strictMono_bijection_finset`, `tableauStd_hasContent`,
  `qsymMonomial_eq_hasSum_tableauMonomial_fiber`.
- Proposition 4.4 (`prop.dualImm`): `hasSum_tableauMonomial_dualImmaculateSeries`.
- Corollaries 4.6 and 4.7 (`cor.dualImm.dend`, `cor.dualImm.dend.explicit`):
  `dualImmaculateSeries_cons` and `dualImmaculateSeries_eq_foldr_prec`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset
open scoped MvPowerSeries.WithPiTopology

/-! ### 1. Bridging `NSym.dualImmaculate` into `NSym.QSymSeries R` -/

section DualImmaculateSeries

/-- Dual immaculate quasisymmetric power series `𝔖*_α ∈ NSym.QSymSeries R` (Definition 4.2,
`def.dualimmac`), defined as `∑_{|β| = |α|} K_{α, β} M_β`. -/
noncomputable def dualImmaculateSeries (R : Type*) [CommSemiring R] (α : List ℕ+) :
    NSym.QSymSeries R :=
  ∑ β ∈ NSym.compsOfWeight (NSym.compWeight α),
    (NSym.immaculateKostka α β : R) • NSym.qsymMonomial R β

theorem dualImmaculateSeries_def (R : Type*) [CommSemiring R] (α : List ℕ+) :
    dualImmaculateSeries R α = ∑ β ∈ NSym.compsOfWeight (NSym.compWeight α),
      (NSym.immaculateKostka α β : R) • NSym.qsymMonomial R β := by
  rw [dualImmaculateSeries]

/-- Explicit monomial expansion of `dualImmaculateSeries R α` (Definition 4.2). -/
theorem dualImmaculateSeries_eq_sum_kostka (R : Type*) [CommSemiring R] (α : List ℕ+) :
    dualImmaculateSeries R α = ∑ β ∈ NSym.compsOfWeight (NSym.compWeight α),
      (NSym.immaculateKostka α β : R) • NSym.qsymMonomial R β :=
  dualImmaculateSeries_def R α

/-- Equivalence with the BBSSZ lexicographically bounded definition (Proposition 4.3,
`prop.dualimmac.equiv`). -/
theorem dualImmaculateSeries_eq_sum_kostka_le_lex (R : Type*) [CommSemiring R] (α : List ℕ+) :
    dualImmaculateSeries R α =
      ∑ β ∈ (NSym.compsOfWeight (NSym.compWeight α)).filter (fun β ↦ ¬ List.Lex (· < ·) α β),
        (NSym.immaculateKostka α β : R) • NSym.qsymMonomial R β := by
  rw [dualImmaculateSeries_def, ← Finset.sum_filter_add_sum_filter_not
    (s := NSym.compsOfWeight (NSym.compWeight α)) (p := fun β ↦ ¬ List.Lex (· < ·) α β)]
  have hzero : (∑ β ∈ (NSym.compsOfWeight (NSym.compWeight α)).filter
      (fun β ↦ ¬¬ List.Lex (· < ·) α β),
        (NSym.immaculateKostka α β : R) • NSym.qsymMonomial R β) = 0 :=
    Finset.sum_eq_zero fun β hβ ↦ by
      have hlex : List.Lex (· < ·) α β := not_not.mp (Finset.mem_filter.mp hβ).2
      rw [NSym.immaculateKostka_eq_zero_of_lt_lex hlex, Nat.cast_zero, zero_smul]
  rw [hzero, add_zero]

/-- Bridge identifying `dualImmaculateSeries R α` with
`NSym.qsymEquivSeries R (NSym.dualImmaculate α)` over any commutative ring `R`. -/
theorem dualImmaculateSeries_eq_qsymEquivSeries (R : Type*) [CommRing R] (α : List ℕ+) :
    dualImmaculateSeries R α = NSym.qsymEquivSeries R (NSym.dualImmaculate α) := by
  rw [dualImmaculateSeries_def, NSym.dualImmaculate_eq_sum_immaculateKostka_monomialQSym, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, NSym.qsymEquivSeries_monomialQSym]

/-- Duality between `NSym.immaculateComp` and `dualImmaculateSeries` under
`NSym.nsymQSymSeriesPairing`. -/
@[simp]
theorem nsymQSymSeriesPairing_immaculateComp_dualImmaculateSeries (R : Type*) [CommRing R]
    (α β : List ℕ+) :
    NSym.nsymQSymSeriesPairing R (NSym.immaculateComp α) (dualImmaculateSeries R β) =
      if α = β then 1 else 0 := by
  rw [dualImmaculateSeries_eq_qsymEquivSeries, NSym.nsymQSymSeriesPairing_apply,
    LinearEquiv.symm_apply_apply, NSym.nsymQSymPairing_immaculateComp_dualImmaculate]

/-- Value of `dualImmaculateSeries` on the empty composition `[]`. -/
@[simp]
theorem dualImmaculateSeries_nil (R : Type*) [CommSemiring R] :
    dualImmaculateSeries R [] = 1 := by
  rw [dualImmaculateSeries_def, NSym.compWeight_nil, NSym.compsOfWeight_zero,
    Finset.sum_singleton, NSym.immaculateKostka_self, Nat.cast_one, one_smul,
    NSym.qsymMonomial_nil]

end DualImmaculateSeries

/-! ### 2. Tableau Monomials, Standardization, and `lem.dualImm.trivia` -/

section TableauStandardization

/-- Tableau monomial `x_T = ∏_{c ∈ Y(α)} x_{T(c)}` attached to an immaculate tableau `T`. -/
noncomputable def tableauMonomial (R : Type*) [CommSemiring R] {α : List ℕ+}
    (T : NSym.ImmaculateTableau α) : MvPowerSeries ℕ+ R :=
  ∏ c : NSym.immaculateDiagram α, MvPowerSeries.X (T c)

theorem tableauMonomial_def (R : Type*) [CommSemiring R] {α : List ℕ+}
    (T : NSym.ImmaculateTableau α) :
    tableauMonomial R T = ∏ c : NSym.immaculateDiagram α, MvPowerSeries.X (T c) := by
  rw [tableauMonomial]

/-- Identification `x_T = monomial (tableauWeight T) 1` in `MvPowerSeries ℕ+ R`. -/
theorem tableauMonomial_eq_monomial_tableauWeight (R : Type*) [CommSemiring R] {α : List ℕ+}
    (T : NSym.ImmaculateTableau α) :
    tableauMonomial R T = MvPowerSeries.monomial (NSym.tableauWeight T) 1 := by
  classical
  let g : NSym.immaculateDiagram α → MvPowerSeries ℕ+ R := fun c ↦ MvPowerSeries.X (T c)
  have hfib : tableauMonomial R T =
      ∏ k ∈ (Finset.univ.image T), ∏ _c ∈ Finset.univ.filter (T · = k),
        MvPowerSeries.X k := by
    rw [tableauMonomial_def, ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ.image T)
      (g := T) (f := g) (fun c _ ↦ Finset.mem_image_of_mem T (Finset.mem_univ c))]
    refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun c hc ↦ ?_
    simp only [g, (Finset.mem_filter.mp hc).2]
  have hprod_single : ∀ s : Finset ℕ+,
      (∏ k ∈ s, (MvPowerSeries.X k : MvPowerSeries ℕ+ R) ^ (NSym.tableauWeight T k)) =
      MvPowerSeries.monomial (∑ k ∈ s, Finsupp.single k (NSym.tableauWeight T k)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_eq_C_apply]
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_pow_eq,
          MvPowerSeries.monomial_mul_monomial, one_mul]
  have hsupp : (NSym.tableauWeight T).support ⊆ Finset.univ.image T := fun k hk ↦ by
    have hkpos : 0 < (Finset.univ.filter fun c : NSym.immaculateDiagram α ↦ T c = k).card := by
      rw [← NSym.tableauWeight_apply T k]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hkpos
    exact (Finset.mem_filter.mp hc).2 ▸ Finset.mem_image_of_mem T (Finset.mem_univ c)
  have hsum_w : ∑ k ∈ Finset.univ.image T, Finsupp.single k (NSym.tableauWeight T k) =
      NSym.tableauWeight T := by
    ext x
    rw [Finsupp.finsetSum_apply]
    by_cases hx : x ∈ Finset.univ.image T
    · rw [Finset.sum_eq_single x (fun k _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
        (fun h ↦ absurd hx h), Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun k hk ↦ Finsupp.single_eq_of_ne (fun h : x = k ↦ hx (h ▸ hk))]
      exact (Finsupp.notMem_support_iff.mp (fun h ↦ hx (hsupp h))).symm
  rw [hfib]
  simp only [Finset.prod_const, ← NSym.tableauWeight_apply]
  rw [hprod_single, hsum_w]

/-- Set of distinct entries `T(Y(α))` appearing in an immaculate tableau `T`. -/
def tableauImage {α : List ℕ+} (T : NSym.ImmaculateTableau α) : Finset ℕ+ :=
  Finset.univ.image T

theorem tableauImage_def {α : List ℕ+} (T : NSym.ImmaculateTableau α) :
    tableauImage T = Finset.univ.image T := by rw [tableauImage]

@[simp, grind =]
theorem mem_tableauImage_iff {α : List ℕ+} (T : NSym.ImmaculateTableau α) (x : ℕ+) :
    x ∈ tableauImage T ↔ ∃ c : NSym.immaculateDiagram α, T c = x := by
  simp [tableauImage_def]

/-- Increasing order-isomorphism `r_I : Fin I.card ≃o I` (0-indexed version of
`{1, ..., |I|} ≃ I` in Lemma `lem.dualImm.trivia` (a)). -/
def enumFinsetOrderIso (I : Finset ℕ+) : Fin I.card ≃o I :=
  I.orderIsoOfFin rfl

theorem enumFinsetOrderIso_def (I : Finset ℕ+) :
    enumFinsetOrderIso I = I.orderIsoOfFin rfl := by rw [enumFinsetOrderIso]

/-- Lemma `lem.dualImm.trivia` (a): unique strictly increasing bijection `Fin I.card ≃ I`. -/
theorem existsUnique_strictMono_bijection_finset (I : Finset ℕ+) :
    ∃! f : Fin I.card ≃ I, StrictMono (fun k ↦ (f k : ℕ+)) := by
  let f₀ : Fin I.card ≃ I := (enumFinsetOrderIso I).toEquiv
  have hf₀_strict : StrictMono (fun k ↦ (f₀ k : ℕ+)) := fun a b hab ↦
    (enumFinsetOrderIso I).strictMono hab
  refine ⟨f₀, hf₀_strict, fun f hf ↦ ?_⟩
  let fEmb : Fin I.card ↪o ℕ+ := OrderEmbedding.ofStrictMono (fun k ↦ (f k : ℕ+)) hf
  have heq : fEmb = I.orderEmbOfFin rfl :=
    I.orderEmbOfFin_unique' rfl fun k ↦ (f k).2
  ext k
  have h1 := congrArg (fun g : Fin I.card ↪o ℕ+ ↦ g k) heq
  change (f k : ℕ+) = (I.orderEmbOfFin rfl k) at h1
  rw [← Finset.coe_orderIsoOfFin_apply I rfl k] at h1
  exact h1

private def orderIsoToPNat {I : Finset ℕ+} (x : I) : ℕ+ :=
  ⟨((enumFinsetOrderIso I).symm x).val + 1, Nat.succ_pos _⟩

private lemma orderIsoToPNat_strictMono (I : Finset ℕ+) :
    StrictMono (orderIsoToPNat (I := I)) := fun a b hab ↦ by
  change ((enumFinsetOrderIso I).symm a).val + 1 < ((enumFinsetOrderIso I).symm b).val + 1
  exact Nat.add_lt_add_right ((enumFinsetOrderIso I).symm.strictMono hab) 1

/-- Standardization `r_{T(Y(α))}^{-1} ∘ T` of an immaculate tableau `T` (Lemma `lem.dualImm.trivia`
(b)). -/
def tableauStd {α : List ℕ+} (T : NSym.ImmaculateTableau α) : NSym.ImmaculateTableau α where
  toFun c := orderIsoToPNat ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩
  firstCol_strictMono' _ _ h₁ h₂ hi :=
    orderIsoToPNat_strictMono (tableauImage T) (T.firstCol_strictMono h₁ h₂ hi)
  row_mono' _ _ _ h₁ h₂ hj :=
    (orderIsoToPNat_strictMono (tableauImage T)).monotone (T.row_mono h₁ h₂ hj)

@[simp, grind =]
theorem tableauStd_apply {α : List ℕ+} (T : NSym.ImmaculateTableau α)
    (c : NSym.immaculateDiagram α) :
    tableauStd T c = ⟨((enumFinsetOrderIso (tableauImage T)).symm
      ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩).val + 1, Nat.succ_pos _⟩ := by
  rfl

private def tableauContentList {α : List ℕ+} (T : NSym.ImmaculateTableau α) : List ℕ+ :=
  List.ofFn fun i : Fin (tableauImage T).card ↦
    (⟨(Finset.univ.filter fun c : NSym.immaculateDiagram α ↦
      T c = (enumFinsetOrderIso (tableauImage T) i).1).card, by
      obtain ⟨c, hc⟩ := (mem_tableauImage_iff T _).mp (enumFinsetOrderIso (tableauImage T) i).2
      exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩⟩ : ℕ+)

private lemma length_tableauContentList {α : List ℕ+} (T : NSym.ImmaculateTableau α) :
    (tableauContentList T).length = (tableauImage T).card :=
  List.length_ofFn

private lemma tableauStd_hasContent_self {α : List ℕ+} (T : NSym.ImmaculateTableau α) :
    NSym.HasContent (tableauStd T) (tableauContentList T) := by
  rw [NSym.hasContent_iff]
  intro k
  rw [NSym.tableauWeight_apply]
  have hlen : (tableauContentList T).length = (tableauImage T).card := length_tableauContentList T
  by_cases hk : k.val - 1 < (tableauContentList T).length
  · have hk' : k.val - 1 < (tableauImage T).card := hlen ▸ hk
    rw [dite_eq_left hk]
    have hget : ((tableauContentList T).get ⟨k.val - 1, hk⟩).val =
        (Finset.univ.filter fun c : NSym.immaculateDiagram α ↦
          T c = (enumFinsetOrderIso (tableauImage T) ⟨k.val - 1, hk'⟩).1).card := by
      have hof : (tableauContentList T).get ⟨k.val - 1, hk⟩ =
          (List.ofFn fun i : Fin (tableauImage T).card ↦
            (⟨(Finset.univ.filter fun c : NSym.immaculateDiagram α ↦
              T c = (enumFinsetOrderIso (tableauImage T) i).1).card, by
              obtain ⟨c, hc⟩ :=
                (mem_tableauImage_iff T _).mp (enumFinsetOrderIso (tableauImage T) i).2
              exact Finset.card_pos.mpr
                ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩⟩ : ℕ+)).get
            ⟨k.val - 1, by simpa [hlen] using hk⟩ := by
        congr 1
      rw [hof, List.get_ofFn]; rfl
    rw [hget]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tableauStd_apply]
    constructor
    · intro heq
      have hval : ((enumFinsetOrderIso (tableauImage T)).symm
          ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩).val + 1 = k.val :=
        congrArg PNat.val heq
      have hidx : (enumFinsetOrderIso (tableauImage T)).symm
          ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩ = ⟨k.val - 1, hk'⟩ :=
        Fin.ext (by change _ = k.val - 1; have := k.pos; omega)
      exact congrArg Subtype.val ((enumFinsetOrderIso (tableauImage T)).symm_apply_eq.mp hidx)
    · intro hTc
      have hsub : (⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩ : tableauImage T) =
          enumFinsetOrderIso (tableauImage T) ⟨k.val - 1, hk'⟩ := Subtype.ext hTc
      rw [hsub, (enumFinsetOrderIso (tableauImage T)).symm_apply_apply]
      exact PNat.eq (Nat.sub_add_cancel k.pos)
  · rw [dite_eq_right hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have hval : ((enumFinsetOrderIso (tableauImage T)).symm
        ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩).val + 1 = k.val :=
      congrArg PNat.val hc
    have hlt := ((enumFinsetOrderIso (tableauImage T)).symm
      ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩).isLt
    exact hk (by omega)

private lemma hasContent_unique {α β₁ β₂ : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (h₁ : NSym.HasContent Q β₁) (h₂ : NSym.HasContent Q β₂) : β₁ = β₂ := by
  have h1' := NSym.hasContent_iff.mp h₁
  have h2' := NSym.hasContent_iff.mp h₂
  have hlen : β₁.length = β₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hk := h1' ⟨β₁.length + 1, Nat.succ_pos _⟩
      have hk2 := h2' ⟨β₁.length + 1, Nat.succ_pos _⟩
      rw [hk, dite_eq_right (by simp), dite_eq_left (by simpa using h)] at hk2
      exact (β₂.get ⟨β₁.length, h⟩).pos.ne' hk2.symm
    · have hk := h1' ⟨β₂.length + 1, Nat.succ_pos _⟩
      have hk2 := h2' ⟨β₂.length + 1, Nat.succ_pos _⟩
      rw [hk, dite_eq_left (by simpa using h), dite_eq_right (by simp)] at hk2
      exact (β₁.get ⟨β₂.length, h⟩).pos.ne' hk2
  refine List.ext_get hlen fun i hi₁ hi₂ ↦ PNat.eq ?_
  have hk1 := h1' ⟨i + 1, Nat.succ_pos i⟩
  have hk2 := h2' ⟨i + 1, Nat.succ_pos i⟩
  rw [hk1, dite_eq_left (by simpa using hi₁), dite_eq_left (by simpa using hi₂)] at hk2
  exact hk2

/-- Lemma `lem.dualImm.trivia` (b): for every `T : NSym.ImmaculateTableau α`, `tableauStd T` has
a unique content `β : List ℕ+` (with `NSym.compWeight β = NSym.compWeight α`). -/
theorem tableauStd_hasContent {α : List ℕ+} (T : NSym.ImmaculateTableau α) :
    ∃! β : List ℕ+, NSym.HasContent (tableauStd T) β ∧
      NSym.compWeight β = NSym.compWeight α := by
  have hT := tableauStd_hasContent_self T
  refine ⟨tableauContentList T, ⟨hT, (NSym.compWeight_eq_of_hasContent hT).symm⟩,
    fun β ⟨hβ, _⟩ ↦ hasContent_unique hβ hT⟩

/-- The unique content composition `β` of `tableauStd T`. -/
noncomputable def tableauContent {α : List ℕ+} (T : NSym.ImmaculateTableau α) : List ℕ+ :=
  tableauContentList T

theorem tableauContent_hasContent {α : List ℕ+} (T : NSym.ImmaculateTableau α) :
    NSym.HasContent (tableauStd T) (tableauContent T) :=
  tableauStd_hasContent_self T

theorem compWeight_tableauContent {α : List ℕ+} (T : NSym.ImmaculateTableau α) :
    NSym.compWeight (tableauContent T) = NSym.compWeight α :=
  (NSym.compWeight_eq_of_hasContent (tableauContent_hasContent T)).symm

private lemma tableauImage_eq_of_hasContent {α β : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (hQ : NSym.HasContent Q β) :
    tableauImage Q = (Finset.range β.length).image Nat.succPNat := by
  ext x
  simp only [mem_tableauImage_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(Q c).val - 1, NSym.apply_val_sub_one_lt_of_hasContent hQ c,
      PNat.eq (by rw [Nat.succPNat_coe]; exact Nat.sub_add_cancel (Q c).pos)⟩
  · rintro ⟨j, hj, rfl⟩
    have hpos : 0 < NSym.tableauWeight Q j.succPNat := by
      rw [NSym.hasContent_iff.mp hQ j.succPNat]
      have hj' : j.succPNat.val - 1 < β.length := by rw [Nat.succPNat_coe]; exact hj
      rw [dite_eq_left hj']
      exact (β.get ⟨j.succPNat.val - 1, hj'⟩).pos
    rw [NSym.tableauWeight_apply, Finset.card_pos] at hpos
    obtain ⟨c, hc⟩ := hpos
    exact ⟨c, (Finset.mem_filter.mp hc).2⟩

private lemma card_tableauImage_of_hasContent {α β : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (hQ : NSym.HasContent Q β) : (tableauImage Q).card = β.length := by
  rw [tableauImage_eq_of_hasContent hQ, Finset.card_image_of_injective _ Nat.succPNat_injective,
    Finset.card_range]

private def reindexTableau {α β : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (hQ : NSym.HasContent Q β) (g : Fin β.length ↪o ℕ+) : NSym.ImmaculateTableau α :=
  let e : ℕ+ → ℕ+ := fun x ↦ if hx : x.val - 1 < β.length then g ⟨x.val - 1, hx⟩ else x
  have he : ∀ ⦃c₁ c₂ : NSym.immaculateDiagram α⦄, Q c₁ < Q c₂ → e (Q c₁) < e (Q c₂) :=
    fun c₁ c₂ hlt ↦ by
      have h1 := NSym.apply_val_sub_one_lt_of_hasContent hQ c₁
      have h2 := NSym.apply_val_sub_one_lt_of_hasContent hQ c₂
      dsimp only [e]; rw [dite_eq_left h1, dite_eq_left h2]
      exact g.strictMono (Fin.lt_def.mpr (by
        change (Q c₁).val - 1 < (Q c₂).val - 1
        have := (Q c₁).pos; have := (Q c₂).pos; have : (Q c₁).val < (Q c₂).val := hlt; omega))
  ⟨fun c ↦ e (Q c), fun _ _ h₁ h₂ hi ↦ he (Q.firstCol_strictMono h₁ h₂ hi),
    fun _ _ _ h₁ h₂ hj ↦ (lt_or_eq_of_le (Q.row_mono h₁ h₂ hj)).elim
      (fun h ↦ (he h).le) (fun h ↦ by rw [h])⟩

private lemma reindexTableau_apply {α β : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (hQ : NSym.HasContent Q β) (g : Fin β.length ↪o ℕ+) (c : NSym.immaculateDiagram α) :
    reindexTableau hQ g c = g ⟨(Q c).val - 1, NSym.apply_val_sub_one_lt_of_hasContent hQ c⟩ := by
  change (if hx : (Q c).val - 1 < β.length then g ⟨(Q c).val - 1, hx⟩ else Q c) = _
  exact dite_eq_left (NSym.apply_val_sub_one_lt_of_hasContent hQ c)

private lemma tableauStd_reindexTableau {α β : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (hQ : NSym.HasContent Q β) (g : Fin β.length ↪o ℕ+) :
    tableauStd (reindexTableau hQ g) = Q ∧
      NSym.tableauWeight (reindexTableau hQ g) =
        ∑ k : Fin β.length, Finsupp.single (g k) β[k.val].val := by
  set T := reindexTableau hQ g
  have himgT : tableauImage T = Finset.univ.image g := by
    ext y
    simp only [mem_tableauImage_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨⟨(Q c).val - 1, NSym.apply_val_sub_one_lt_of_hasContent hQ c⟩,
        (reindexTableau_apply hQ g c).symm⟩
    · rintro ⟨k, rfl⟩
      have hx : k.val.succPNat ∈ tableauImage Q := by
        rw [tableauImage_eq_of_hasContent hQ]
        exact Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩
      obtain ⟨c, hc⟩ := (mem_tableauImage_iff Q _).mp hx
      refine ⟨c, ?_⟩
      rw [reindexTableau_apply]
      exact congrArg g (Fin.ext (by simp [hc]))
  have hcardT : (tableauImage T).card = β.length := by
    rw [himgT, Finset.card_image_of_injective _ g.injective, Finset.card_fin]
  have hg_emb : g = (tableauImage T).orderEmbOfFin hcardT :=
    (tableauImage T).orderEmbOfFin_unique' hcardT fun k ↦ by
      rw [himgT]; exact Finset.mem_image_of_mem g (Finset.mem_univ k)
  refine ⟨?_, ?_⟩
  · ext c
    have hc := NSym.apply_val_sub_one_lt_of_hasContent hQ c
    have hTc : T c = g ⟨(Q c).val - 1, hc⟩ := reindexTableau_apply hQ g c
    have hcoe : (enumFinsetOrderIso (tableauImage T)
        ⟨(Q c).val - 1, hcardT.symm ▸ hc⟩).1 = T c := by
      rw [enumFinsetOrderIso_def, Finset.coe_orderIsoOfFin_apply, hTc]
      have hcast := congrArg (fun f : Fin β.length ↪o ℕ+ ↦ f ⟨(Q c).val - 1, hc⟩) hg_emb
      rw [hcast, Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]
      simp
    have hsub : (⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩ : tableauImage T) =
        enumFinsetOrderIso (tableauImage T) ⟨(Q c).val - 1, hcardT.symm ▸ hc⟩ :=
      Subtype.ext hcoe.symm
    rw [NSym.ImmaculateTableau.toFun_eq_coe, NSym.ImmaculateTableau.toFun_eq_coe]
    apply PNat.eq
    rw [tableauStd_apply, hsub, (enumFinsetOrderIso (tableauImage T)).symm_apply_apply, PNat.mk_coe]
    exact Nat.sub_add_cancel (Q c).pos
  · ext y
    rw [NSym.tableauWeight_apply, Finsupp.finsetSum_apply]
    by_cases hy : ∃ k : Fin β.length, g k = y
    · obtain ⟨k, rfl⟩ := hy
      rw [Finset.sum_eq_single k (fun j _ hj ↦ Finsupp.single_eq_of_ne (g.injective.ne hj.symm))
        (fun h ↦ absurd (Finset.mem_univ k) h), Finsupp.single_eq_same]
      have hcard_Q := NSym.hasContent_iff.mp hQ k.val.succPNat
      have hk' : k.val.succPNat.val - 1 < β.length := by rw [Nat.succPNat_coe]; exact k.isLt
      rw [dite_eq_left hk'] at hcard_Q
      have hget : (β.get ⟨k.val.succPNat.val - 1, hk'⟩).val = β[k.val].val := by
        rw [List.get_eq_getElem]; congr 1
      rw [NSym.tableauWeight_apply, hget] at hcard_Q
      refine Eq.trans ?_ hcard_Q
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, reindexTableau_apply,
        g.injective.eq_iff, Fin.ext_iff, ← PNat.coe_inj, Nat.succPNat_coe]
      have := (Q c).pos; omega
    · have hsum0 : (∑ k : Fin β.length, Finsupp.single (g k) β[k.val].val y) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun h ↦ hy ⟨k, h.symm⟩
      rw [hsum0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hc
      rw [reindexTableau_apply] at hc
      exact hy ⟨⟨(Q c).val - 1, NSym.apply_val_sub_one_lt_of_hasContent hQ c⟩, hc⟩

private noncomputable def tableauOrderEmb {α β : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (hQ : NSym.HasContent Q β) (T : NSym.ImmaculateTableau α) (hT : tableauStd T = Q) :
    Fin β.length ↪o ℕ+ :=
  have hcard : (tableauImage T).card = β.length := by
    have heq : (tableauContentList T).length = β.length := by
      rw [hasContent_unique (tableauStd_hasContent_self T) (hT ▸ hQ)]
    rwa [length_tableauContentList] at heq
  OrderEmbedding.ofStrictMono
    (fun k ↦ (enumFinsetOrderIso (tableauImage T) ⟨k.val, hcard.symm ▸ k.isLt⟩).1)
    fun a b hab ↦ (enumFinsetOrderIso (tableauImage T)).strictMono (Fin.lt_def.mpr hab)

private lemma tableauWeight_eq_sum_tableauOrderEmb {α β : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (hQ : NSym.HasContent Q β) (T : NSym.ImmaculateTableau α) (hT : tableauStd T = Q) :
    NSym.tableauWeight T =
      ∑ k : Fin β.length, Finsupp.single (tableauOrderEmb hQ T hT k) β[k.val].val := by
  let g := tableauOrderEmb hQ T hT
  have hcard : (tableauImage T).card = β.length := by
    have heq : (tableauContentList T).length = β.length := by
      rw [hasContent_unique (tableauStd_hasContent_self T) (hT ▸ hQ)]
    rwa [length_tableauContentList] at heq
  ext y; rw [Finsupp.finsetSum_apply]
  by_cases hy : y ∈ tableauImage T
  · let i₀ := (enumFinsetOrderIso (tableauImage T)).symm ⟨y, hy⟩
    let k : Fin β.length := ⟨i₀.val, hcard ▸ i₀.isLt⟩
    have hgk : g k = y := by
      change (enumFinsetOrderIso (tableauImage T) ⟨i₀.val, _⟩).1 = y
      have hidx : (⟨i₀.val, by omega⟩ : Fin (tableauImage T).card) = i₀ := Fin.ext rfl
      rw [hidx, (enumFinsetOrderIso (tableauImage T)).apply_symm_apply]
    change NSym.tableauWeight T y = ∑ j : Fin β.length, Finsupp.single (g j) β[j.val].val y
    rw [Finset.sum_eq_single k (fun j _ hj ↦ Finsupp.single_eq_of_ne (by
        intro (h : y = g j); exact hj (g.injective (h.symm.trans hgk.symm))))
      (fun h ↦ absurd (Finset.mem_univ k) h), ← hgk, Finsupp.single_eq_same]
    have hQstd := NSym.hasContent_iff.mp hQ k.val.succPNat
    have hk' : k.val.succPNat.val - 1 < β.length := by rw [Nat.succPNat_coe]; exact k.isLt
    rw [dite_eq_left hk', ← hT, NSym.tableauWeight_apply] at hQstd
    rw [NSym.tableauWeight_apply]
    have hget : (β.get ⟨k.val.succPNat.val - 1, hk'⟩).val = β[k.val].val := by
      rw [List.get_eq_getElem]; congr 1
    rw [hget] at hQstd
    refine Eq.trans ?_ hQstd
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tableauStd_apply, hgk]
    constructor
    · intro hc
      have hsub : (⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩ : tableauImage T) =
          ⟨y, hy⟩ := Subtype.ext hc
      rw [hsub]
      exact PNat.eq (by change i₀.val + 1 = k.val.succPNat.val; rw [Nat.succPNat_coe])
    · intro hval
      have hv := congrArg PNat.val hval
      rw [PNat.mk_coe, Nat.succPNat_coe] at hv
      have hidx : (enumFinsetOrderIso (tableauImage T)).symm
          ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩ = i₀ :=
        Fin.ext (by have hk0 : k.val = i₀.val := rfl; omega)
      have heq := (enumFinsetOrderIso (tableauImage T)).symm_apply_eq.mp hidx
      rw [(enumFinsetOrderIso (tableauImage T)).apply_symm_apply] at heq
      exact congrArg Subtype.val heq
  · have hsum0 : (∑ k : Fin β.length, Finsupp.single (g k) β[k.val].val y) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun heq ↦
        hy (heq ▸ (enumFinsetOrderIso (tableauImage T) _).2)
    have h0 : NSym.tableauWeight T y = 0 := by
      rw [NSym.tableauWeight_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _ hc; exact hy ((mem_tableauImage_iff T y).mpr ⟨c, hc⟩)
    rw [h0, hsum0]

/-- Lemma `lem.dualImm.trivia` (c) (`pf.dualImm.M`): for any `Q : NSym.ImmaculateTableau α` with
`NSym.HasContent Q β`, `∑_{std(T) = Q} x_T = M_β`. -/
theorem qsymMonomial_eq_hasSum_tableauMonomial_fiber (R : Type*) [CommSemiring R]
    [TopologicalSpace R] {α β : List ℕ+} {Q : NSym.ImmaculateTableau α}
    (hQ : NSym.HasContent Q β) :
    HasSum (fun T : {T : NSym.ImmaculateTableau α // tableauStd T = Q} ↦ tableauMonomial R T.1)
      (NSym.qsymMonomial R β : MvPowerSeries ℕ+ R) := by
  classical
  simp_rw [tableauMonomial_eq_monomial_tableauWeight]
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m
  simp_rw [MvPowerSeries.coeff_monomial, NSym.coeff_qsymMonomial]
  have himp (T : {T : NSym.ImmaculateTableau α // tableauStd T = Q}) :
      NSym.tableauWeight T.1 = m → NSym.parikhComp m = β := by
    intro hTm; subst hTm
    rw [tableauWeight_eq_sum_tableauOrderEmb hQ T.1 T.2, NSym.parikhComp_sum_single]
  by_cases hm : NSym.parikhComp m = β
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    obtain ⟨g, hgm, hg_uniq⟩ := NSym.existsUnique_orderEmb_of_parikhComp_eq hm
    obtain ⟨hstd0, hw0⟩ := tableauStd_reindexTableau hQ g
    have hTm0 : NSym.tableauWeight (reindexTableau hQ g) = m := hw0.trans hgm.symm
    let T₀' : {T : NSym.ImmaculateTableau α // tableauStd T = Q} := ⟨reindexTableau hQ g, hstd0⟩
    have huniq : ∀ T : {T : NSym.ImmaculateTableau α // tableauStd T = Q},
        NSym.tableauWeight T.1 = m → T = T₀' := fun T hTm ↦ by
      apply Subtype.ext; ext c
      have hgT_eq : tableauOrderEmb hQ T.1 T.2 = g :=
        hg_uniq _ (hTm.symm.trans (tableauWeight_eq_sum_tableauOrderEmb hQ T.1 T.2))
      have hcQ := NSym.apply_val_sub_one_lt_of_hasContent hQ c
      have hcard : (tableauImage T.1).card = β.length := by
        have heq : (tableauContentList T.1).length = β.length := by
          rw [hasContent_unique (tableauStd_hasContent_self T.1) (T.2 ▸ hQ)]
        rwa [length_tableauContentList] at heq
      have hstd_c : ((enumFinsetOrderIso (tableauImage T.1)).symm
          ⟨T.1 c, (mem_tableauImage_iff T.1 (T.1 c)).mpr ⟨c, rfl⟩⟩).val = (Q c).val - 1 := by
        have hv := congrArg PNat.val (DFunLike.congr_fun T.2 c)
        rw [tableauStd_apply, PNat.mk_coe] at hv; omega
      have hTc : T.1 c = tableauOrderEmb hQ T.1 T.2 ⟨(Q c).val - 1, hcQ⟩ := by
        have hidx : (enumFinsetOrderIso (tableauImage T.1)).symm
            ⟨T.1 c, (mem_tableauImage_iff T.1 (T.1 c)).mpr ⟨c, rfl⟩⟩ =
            ⟨(Q c).val - 1, hcard.symm ▸ hcQ⟩ := Fin.ext hstd_c
        exact (congrArg Subtype.val ((enumFinsetOrderIso (tableauImage T.1)).symm_apply_eq.mp hidx))
      have hT0c : T₀'.1 c = g ⟨(Q c).val - 1, hcQ⟩ := reindexTableau_apply hQ g c
      rw [NSym.ImmaculateTableau.toFun_eq_coe, NSym.ImmaculateTableau.toFun_eq_coe, hTc, hT0c,
        hgT_eq]
    convert hasSum_single (f := fun T : {T : NSym.ImmaculateTableau α // tableauStd T = Q} ↦
      if m = NSym.tableauWeight T.1 then (1 : R) else 0) T₀'
      (fun T hne ↦ ite_eq_right_iff.mpr fun (h : m = NSym.tableauWeight T.1) ↦
        absurd (huniq T h.symm) hne) using 1
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hTm0.symm h).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm,
      show (fun T : {T : NSym.ImmaculateTableau α // tableauStd T = Q} ↦
        if m = NSym.tableauWeight T.1 then (1 : R) else 0) = fun _ ↦ (0 : R) from
        funext fun T ↦ ite_eq_right_iff.mpr fun (h : m = NSym.tableauWeight T.1) ↦
          absurd (himp T h.symm) hm]
    exact hasSum_zero

end TableauStandardization

/-! ### 3. Proposition 4.4 (`prop.dualImm`) and Corollaries 4.6–4.7 -/

section GeneratingFunctionAndCreation

private lemma coeff_dualImmaculateSeries_eq_card (R : Type*) [CommSemiring R]
    (α : List ℕ+) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff (R := R) m (dualImmaculateSeries R α : MvPowerSeries ℕ+ R) =
      (Fintype.card
        {T : NSym.ImmaculateTableau α // NSym.HasContent T (NSym.parikhComp m)} : R) := by
  classical
  rw [dualImmaculateSeries_def, AddSubmonoidClass.coe_finsetSum, map_sum]
  simp_rw [Subalgebra.coe_smul, map_smul, NSym.coeff_qsymMonomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases hm : NSym.compWeight (NSym.parikhComp m) = NSym.compWeight α
  · have hmem : NSym.parikhComp m ∈ NSym.compsOfWeight (NSym.compWeight α) :=
      NSym.mem_compsOfWeight_iff.mpr hm
    rw [Finset.sum_eq_single (NSym.parikhComp m)
      (fun β _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
      (fun h ↦ absurd hmem h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      NSym.immaculateKostka_def]
  · rw [Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun (h : NSym.parikhComp m = β) ↦
        absurd (h ▸ NSym.mem_compsOfWeight_iff.mp hβ) hm]
    have h0 : Fintype.card
        {T : NSym.ImmaculateTableau α // NSym.HasContent T (NSym.parikhComp m)} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun Q ↦ hm (NSym.compWeight_eq_of_hasContent Q.2).symm⟩
    rw [h0, Nat.cast_zero]

private noncomputable def tableauWeightEquiv (α : List ℕ+) (m : ℕ+ →₀ ℕ) :
    {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = m} ≃
      {Q : NSym.ImmaculateTableau α // NSym.HasContent Q (NSym.parikhComp m)} := by
  classical
  let hex := NSym.existsUnique_orderEmb_of_parikhComp_eq (m := m) rfl
  let g := hex.choose
  have hgm : m = ∑ k : Fin (NSym.parikhComp m).length,
      Finsupp.single (g k) (NSym.parikhComp m)[k.val].val := hex.choose_spec.1
  have hg_uniq := hex.choose_spec.2
  refine
    { toFun := fun ⟨T, hTm⟩ ↦ ⟨tableauStd T, ?_⟩
      invFun := fun ⟨Q, hQ⟩ ↦
        ⟨reindexTableau hQ g, (tableauStd_reindexTableau hQ g).2.trans hgm.symm⟩
      left_inv := fun ⟨T, hTm⟩ ↦ ?_
      right_inv := fun ⟨Q, hQ⟩ ↦ Subtype.ext (tableauStd_reindexTableau hQ g).1 }
  · have hT := tableauStd_hasContent_self T
    have hpar : NSym.parikhComp m = tableauContentList T := by
      rw [← hTm, tableauWeight_eq_sum_tableauOrderEmb hT T rfl, NSym.parikhComp_sum_single]
    rwa [hpar]
  · apply Subtype.ext
    have hQ : NSym.HasContent (tableauStd T) (NSym.parikhComp m) := by
      have hT := tableauStd_hasContent_self T
      have hpar : NSym.parikhComp m = tableauContentList T := by
        rw [← hTm, tableauWeight_eq_sum_tableauOrderEmb hT T rfl, NSym.parikhComp_sum_single]
      rwa [hpar]
    have hgT : tableauOrderEmb hQ T rfl = g :=
      hg_uniq _ (hTm.symm.trans (tableauWeight_eq_sum_tableauOrderEmb hQ T rfl))
    ext c
    have hcQ := NSym.apply_val_sub_one_lt_of_hasContent hQ c
    have hcard : (tableauImage T).card = (NSym.parikhComp m).length := by
      have heq : (tableauContentList T).length = (NSym.parikhComp m).length := by
        rw [hasContent_unique (tableauStd_hasContent_self T) hQ]
      rwa [length_tableauContentList] at heq
    have hstd_c : ((enumFinsetOrderIso (tableauImage T)).symm
        ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩).val = (tableauStd T c).val - 1 := by
      rw [tableauStd_apply, PNat.mk_coe]; omega
    have hTc : T c = tableauOrderEmb hQ T rfl ⟨(tableauStd T c).val - 1, hcQ⟩ := by
      have hidx : (enumFinsetOrderIso (tableauImage T)).symm
          ⟨T c, (mem_tableauImage_iff T (T c)).mpr ⟨c, rfl⟩⟩ =
          ⟨(tableauStd T c).val - 1, hcard.symm ▸ hcQ⟩ := Fin.ext hstd_c
      exact congrArg Subtype.val ((enumFinsetOrderIso (tableauImage T)).symm_apply_eq.mp hidx)
    rw [NSym.ImmaculateTableau.toFun_eq_coe, NSym.ImmaculateTableau.toFun_eq_coe,
      reindexTableau_apply, hTc, hgT]

/-- Proposition 4.4 (`prop.dualImm`): `𝔖*_α = ∑_{T : ImmaculateTableau α} x_T` in
`MvPowerSeries ℕ+ R`. -/
theorem hasSum_tableauMonomial_dualImmaculateSeries (R : Type*) [CommSemiring R]
    [TopologicalSpace R] (α : List ℕ+) :
    HasSum (fun T : NSym.ImmaculateTableau α ↦ tableauMonomial R T)
      (dualImmaculateSeries R α : MvPowerSeries ℕ+ R) := by
  classical
  simp_rw [tableauMonomial_eq_monomial_tableauWeight]
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m
  simp_rw [MvPowerSeries.coeff_monomial]
  have _ : Fintype {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = m} :=
    Fintype.ofEquiv _ (tableauWeightEquiv α m).symm
  let S : Finset (NSym.ImmaculateTableau α) :=
    (Finset.univ : Finset {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = m}).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hS : ∀ T : NSym.ImmaculateTableau α, T ∉ S →
      (if m = NSym.tableauWeight T then (1 : R) else 0) = 0 := fun T hT ↦
    ite_eq_right_iff.mpr fun hm ↦
      absurd (Finset.mem_map.mpr
        ⟨(⟨T, hm.symm⟩ : {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = m}),
          Finset.mem_univ _, rfl⟩) hT
  have hsum_S : ∑ T ∈ S, (if m = NSym.tableauWeight T then (1 : R) else 0) =
      MvPowerSeries.coeff (R := R) m (dualImmaculateSeries R α : MvPowerSeries ℕ+ R) := by
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h1 : ∀ x : {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = m},
        (if m = NSym.tableauWeight x.1 then (1 : R) else 0) = 1 :=
      fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd x.2.symm h
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [coeff_dualImmaculateSeries_eq_card, Fintype.card_congr (tableauWeightEquiv α m)]
  rw [← hsum_S]
  exact hasSum_sum_of_ne_finset_zero hS

private lemma minSupp_tableauWeight_eq {α : List ℕ+} (T : NSym.ImmaculateTableau α) :
    minSupp (NSym.tableauWeight T) =
      (Finset.univ : Finset (NSym.immaculateDiagram α)).inf fun c ↦ ((T c).val : ℕ∞) := by
  classical
  rw [minSupp_def]
  have hsupp : (NSym.tableauWeight T).support = Finset.univ.image T := by
    ext k
    simp only [Finsupp.mem_support_iff, NSym.tableauWeight_apply, Finset.mem_image,
      Finset.mem_univ, true_and, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      not_forall, not_not]
    exact ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, trivial, hc⟩⟩
  rw [hsupp, Finset.inf_image]
  rfl

private lemma minSupp_rowWeight_lt_tableauWeight_iff (a : ℕ+) (α : List ℕ+)
    (r : {r : Fin a.val → ℕ+ // Monotone r}) (T : NSym.ImmaculateTableau α) :
    minSupp (∑ k : Fin a.val, Finsupp.single (r.1 k) 1) < minSupp (NSym.tableauWeight T) ↔
      ∀ c : NSym.immaculateDiagram α, r.1 ⟨0, a.pos⟩ < T c := by
  classical
  have hmin_r : minSupp (∑ k : Fin a.val, Finsupp.single (r.1 k) 1) = (r.1 ⟨0, a.pos⟩).val := by
    rw [minSupp_def]
    have hsupp : (∑ k : Fin a.val, Finsupp.single (r.1 k) 1).support = Finset.univ.image r.1 := by
      ext x
      simp only [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hne
        by_contra hnot
        refine hne (Finset.sum_eq_zero fun k _ ↦
          Finsupp.single_eq_of_ne fun (heq : x = r.1 k) ↦ hnot ⟨k, heq.symm⟩)
      · rintro ⟨k, rfl⟩
        exact ne_of_gt (lt_of_lt_of_le (by simp : 0 < Finsupp.single (r.1 k) 1 (r.1 k))
          (Finset.single_le_sum (f := fun j : Fin a.val ↦ Finsupp.single (r.1 j) 1 (r.1 k))
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ k)))
    rw [hsupp, Finset.inf_image]
    refine le_antisymm (Finset.inf_le (Finset.mem_univ (⟨0, a.pos⟩ : Fin a.val)))
      (Finset.le_inf fun k _ ↦ ENat.natCast_le_natCast.mpr (r.2 (Fin.zero_le k)))
  rw [hmin_r, minSupp_tableauWeight_eq]
  by_cases hα : Nonempty (NSym.immaculateDiagram α)
  · have hne : (Finset.univ : Finset (NSym.immaculateDiagram α)).Nonempty :=
      Finset.univ_nonempty_iff.mpr hα
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_inf Finset.univ hne fun c ↦ ((T c).val : ℕ∞)
    rw [hc₀]
    constructor
    · intro hlt c
      have hle : ((T c₀).val : ℕ∞) ≤ ((T c).val : ℕ∞) := hc₀ ▸ Finset.inf_le (Finset.mem_univ c)
      exact (PNat.coe_lt_coe _ _).mp (ENat.natCast_lt_natCast.mp (lt_of_lt_of_le hlt hle))
    · intro hall
      exact ENat.natCast_lt_natCast.mpr ((PNat.coe_lt_coe _ _).mpr (hall c₀))
  · have hemp : (Finset.univ : Finset (NSym.immaculateDiagram α)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hα)
    rw [hemp, Finset.inf_empty]
    exact ⟨fun _ c ↦ absurd ⟨c⟩ hα, fun _ ↦ ENat.natCast_lt_top _⟩

private def localConsEquiv (a : ℕ+) (α : List ℕ+) :
    NSym.ImmaculateTableau (a :: α) ≃
      {p : {r : Fin a.val → ℕ+ // Monotone r} × NSym.ImmaculateTableau α //
        ∀ c : NSym.immaculateDiagram α, p.1.1 ⟨0, a.pos⟩ < p.2 c} where
  toFun T :=
    ⟨(⟨fun j ↦ T ⟨(0, j.val), NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.zero_lt_succ _, j.2⟩⟩,
        fun _ _ hj ↦ T.row_mono _ _ hj⟩,
      ⟨fun c ↦ T ⟨(c.1.1 + 1, c.1.2), by
          obtain ⟨hi, hj⟩ := NSym.mem_immaculateDiagram_iff.mp c.2
          exact NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.succ_lt_succ hi, by simpa using hj⟩⟩,
        fun _ _ _ _ hi ↦ T.firstCol_strictMono _ _ (Nat.succ_lt_succ hi),
        fun _ _ _ _ _ hj ↦ T.row_mono _ _ hj⟩),
      fun c ↦ NSym.topLeft_lt_of_row_pos T
        (NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.zero_lt_succ _, a.pos⟩)
        (c := ⟨(c.1.1 + 1, c.1.2), by
          obtain ⟨hi, hj⟩ := NSym.mem_immaculateDiagram_iff.mp c.2
          exact NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.succ_lt_succ hi, by simpa using hj⟩⟩)
        (Nat.zero_lt_succ _)⟩
  invFun p :=
    ⟨fun ⟨⟨i, j⟩, hij⟩ ↦ match i, hij with
      | 0, h => p.1.1.1 ⟨j, (NSym.mem_immaculateDiagram_iff.mp h).2⟩
      | i + 1, h => p.1.2 ⟨(i, j), by
          obtain ⟨hi, hj⟩ := NSym.mem_immaculateDiagram_iff.mp h
          exact NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.lt_of_succ_lt_succ hi, by simpa using hj⟩⟩,
      fun i₁ i₂ _ h₂ hi ↦ by
        cases i₁ <;> cases i₂
        · exact absurd hi (Nat.lt_irrefl 0)
        · exact p.2 ⟨(_, 0), by
            obtain ⟨hi', hj'⟩ := NSym.mem_immaculateDiagram_iff.mp h₂
            exact NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.lt_of_succ_lt_succ hi', by simp⟩⟩
        · exact absurd hi (Nat.not_lt_zero _)
        · exact p.1.2.firstCol_strictMono _ _ (Nat.lt_of_succ_lt_succ hi),
      fun i _ _ _ _ hj ↦ by
        cases i
        · exact p.1.1.2 hj
        · exact p.1.2.row_mono _ _ hj⟩
  left_inv T := by ext ⟨⟨i, _⟩, _⟩; cases i <;> rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ by ext1; ext1 <;> [ext; ext ⟨⟨_, _⟩, _⟩] <;> rfl

private lemma tableauWeight_localConsEquiv (a : ℕ+) (α : List ℕ+)
    (Q : NSym.ImmaculateTableau (a :: α)) :
    NSym.tableauWeight Q =
      (∑ k : Fin a.val, Finsupp.single ((localConsEquiv a α Q).1.1.1 k) 1) +
        NSym.tableauWeight (localConsEquiv a α Q).1.2 := by
  classical
  set p := localConsEquiv a α Q
  ext x
  rw [NSym.tableauWeight_apply, Finsupp.add_apply, Finsupp.finsetSum_apply,
    NSym.tableauWeight_apply]
  have hpart : (Finset.univ.filter fun c : NSym.immaculateDiagram (a :: α) ↦ Q c = x) =
      (Finset.univ.filter fun c : NSym.immaculateDiagram (a :: α) ↦ Q c = x ∧ c.1.1 = 0) ∪
      (Finset.univ.filter fun c : NSym.immaculateDiagram (a :: α) ↦ Q c = x ∧ 0 < c.1.1) := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hQ; rcases Nat.eq_zero_or_pos c.1.1 with h | h
      · exact Or.inl ⟨hQ, h⟩
      · exact Or.inr ⟨hQ, h⟩
    · rintro (⟨hQ, _⟩ | ⟨hQ, _⟩) <;> exact hQ
  have hdisj : Disjoint
      (Finset.univ.filter fun c : NSym.immaculateDiagram (a :: α) ↦ Q c = x ∧ c.1.1 = 0)
      (Finset.univ.filter fun c : NSym.immaculateDiagram (a :: α) ↦ Q c = x ∧ 0 < c.1.1) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · have hbij : (Finset.univ.filter fun c : NSym.immaculateDiagram (a :: α) ↦
        Q c = x ∧ c.1.1 = 0).card =
        (Finset.univ.filter fun k : Fin a.val ↦ p.1.1.1 k = x).card := by
      refine Finset.card_bij (fun c hc ↦ ⟨c.1.2, ?_⟩) ?_ ?_ ?_
      · obtain ⟨_, hj⟩ := NSym.mem_immaculateDiagram_iff.mp c.2
        have hc0 := (Finset.mem_filter.mp hc).2.2
        simp only [hc0] at hj; exact hj
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        have hc0 : c.1.1 = 0 := hc.2
        have hmem0 : (0, c.1.2) ∈ NSym.immaculateDiagram (a :: α) := by
          obtain ⟨_, hj⟩ := NSym.mem_immaculateDiagram_iff.mp c.2
          simp only [hc0] at hj
          exact NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.zero_lt_succ _, hj⟩
        change Q ⟨(0, c.1.2), hmem0⟩ = x
        have hce : (⟨(0, c.1.2), hmem0⟩ : NSym.immaculateDiagram (a :: α)) = c :=
          Subtype.ext (Prod.ext hc0.symm rfl)
        rw [hce, hc.1]
      · intro c₁ hc₁ c₂ hc₂ heq
        have hc₁0 := (Finset.mem_filter.mp hc₁).2.2
        have hc₂0 := (Finset.mem_filter.mp hc₂).2.2
        exact Subtype.ext (Prod.ext (hc₁0.trans hc₂0.symm) (congrArg Fin.val heq))
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨⟨(0, k.val), NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.zero_lt_succ _, k.isLt⟩⟩,
          ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hk
    rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkx : p.1.1.1 k = x
    · simp [hkx]
    · simp [hkx, Finsupp.single_eq_of_ne (Ne.symm hkx)]
  · refine Finset.card_bij (fun c hc ↦ ⟨(c.1.1 - 1, c.1.2), ?_⟩) ?_ ?_ ?_
    · obtain ⟨hi, hj⟩ := NSym.mem_immaculateDiagram_iff.mp c.2
      have hpos := (Finset.mem_filter.mp hc).2.2
      refine NSym.mem_immaculateDiagram_iff.mpr ⟨by simp at hi; omega, ?_⟩
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨i', hi'⟩
      simpa [hi'] using hj
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hmem1 : (c.1.1 - 1 + 1, c.1.2) ∈ NSym.immaculateDiagram (a :: α) := by
        rw [Nat.sub_add_cancel hc.2]; exact c.2
      change Q ⟨(c.1.1 - 1 + 1, c.1.2), hmem1⟩ = x
      have hce : (⟨(c.1.1 - 1 + 1, c.1.2), hmem1⟩ : NSym.immaculateDiagram (a :: α)) = c :=
        Subtype.ext (Prod.ext (Nat.sub_add_cancel hc.2) rfl)
      rw [hce, hc.1]
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2.2
      have h2 := (Finset.mem_filter.mp hc₂).2.2
      have hfst := congrArg (fun z : NSym.immaculateDiagram α ↦ z.1.1) heq
      have hsnd := congrArg (fun z : NSym.immaculateDiagram α ↦ z.1.2) heq
      exact Subtype.ext (Prod.ext (by dsimp at hfst; omega) hsnd)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      obtain ⟨hi, hj⟩ := NSym.mem_immaculateDiagram_iff.mp d.2
      have hmem : (d.1.1 + 1, d.1.2) ∈ NSym.immaculateDiagram (a :: α) :=
        NSym.mem_immaculateDiagram_iff.mpr ⟨Nat.succ_lt_succ hi, by simpa using hj⟩
      refine ⟨⟨(d.1.1 + 1, d.1.2), hmem⟩, ?_, Subtype.ext (Prod.ext (Nat.add_sub_cancel _ 1) rfl)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hd, Nat.succ_pos _⟩

private lemma toMultiset_sum_single_one {n : ℕ} (f : Fin n → ℕ+) :
    (∑ k : Fin n, Finsupp.single (f k) 1).toMultiset = (List.ofFn f : Multiset ℕ+) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.ofFn_succ, ← Multiset.cons_coe, Fin.sum_univ_succ, map_add,
        Finsupp.toMultiset_single, one_smul, ih (fun k ↦ f k.succ), Multiset.singleton_add]

private lemma toMultiset_card_eq_monomialDeg (m : ℕ+ →₀ ℕ) :
    m.toMultiset.card = NSym.monomialDeg m := by
  rw [Finsupp.card_toMultiset, NSym.monomialDeg_def, Finsupp.sum]; rfl

private lemma monomialDeg_sum_single_one (a : ℕ+) (r : Fin a.val → ℕ+) :
    NSym.monomialDeg (∑ k : Fin a.val, Finsupp.single (r k) 1) = a.val := by
  rw [← toMultiset_card_eq_monomialDeg, toMultiset_sum_single_one, Multiset.coe_card,
    List.length_ofFn]

private noncomputable def rowMonomial (a : ℕ+) (r : Fin a.val → ℕ+) : ℕ+ →₀ ℕ :=
  ∑ k : Fin a.val, Finsupp.single (r k) 1

private lemma existsUnique_monotone_of_monomialDeg (a : ℕ+) (u : ℕ+ →₀ ℕ)
    (hu : NSym.monomialDeg u = a.val) :
    ∃! r : {r : Fin a.val → ℕ+ // Monotone r}, rowMonomial a r.1 = u := by
  let l := u.toMultiset.sort (· ≤ ·)
  have hlen : l.length = a.val := by
    rw [Multiset.length_sort, toMultiset_card_eq_monomialDeg]; exact hu
  let r₀ : {r : Fin a.val → ℕ+ // Monotone r} :=
    ⟨fun k ↦ l[k.val]'(hlen.symm ▸ k.isLt), fun i j hij ↦
      (Multiset.pairwise_sort u.toMultiset (· ≤ ·)).rel_get_of_le
        (a := ⟨i.val, hlen.symm ▸ i.isLt⟩) (b := ⟨j.val, hlen.symm ▸ j.isLt⟩)
        (Fin.le_def.mpr hij)⟩
  have hr₀_sum : rowMonomial a r₀.1 = u := by
    apply Multiset.toFinsupp.symm.injective
    change (∑ k : Fin a.val, Finsupp.single (r₀.1 k) 1).toMultiset = u.toMultiset
    rw [toMultiset_sum_single_one]
    have hlist : List.ofFn r₀.1 = l :=
      List.ext_get (by simp [hlen]) fun i _ _ ↦ by simp [r₀]
    rw [hlist, Multiset.sort_eq]
  refine ⟨r₀, hr₀_sum, fun r hr ↦ Subtype.ext (funext fun k ↦ ?_)⟩
  have hlist_r : List.ofFn r.1 = l := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) ?_
      (Multiset.pairwise_sort u.toMultiset (· ≤ ·)) ?_
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact r.2 (Fin.le_def.mpr (le_of_lt hij))
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← hr, rowMonomial, toMultiset_sum_single_one]
  have hkl : k.val < l.length := hlen.symm ▸ k.isLt
  have hget := congrArg (fun xs : List ℕ+ ↦ xs[k.val]?) hlist_r
  rw [List.getElem?_ofFn, dite_eq_left k.isLt, List.getElem?_eq_getElem hkl] at hget
  exact Option.some.inj hget

private noncomputable def rowTupleOfDeg (a : ℕ+) (u : ℕ+ →₀ ℕ)
    (hu : NSym.monomialDeg u = a.val) : {r : Fin a.val → ℕ+ // Monotone r} :=
  (existsUnique_monotone_of_monomialDeg a u hu).choose

private lemma rowMonomial_rowTupleOfDeg (a : ℕ+) (u : ℕ+ →₀ ℕ)
    (hu : NSym.monomialDeg u = a.val) :
    rowMonomial a (rowTupleOfDeg a u hu).1 = u :=
  (existsUnique_monotone_of_monomialDeg a u hu).choose_spec.1

private lemma rowTupleOfDeg_rowMonomial (a : ℕ+) (r : {r : Fin a.val → ℕ+ // Monotone r})
    (hu : NSym.monomialDeg (rowMonomial a r.1) = a.val) :
    rowTupleOfDeg a (rowMonomial a r.1) hu = r :=
  ((existsUnique_monotone_of_monomialDeg a (rowMonomial a r.1) hu).choose_spec.2 r rfl).symm

private noncomputable def consAntidiagonal (a : ℕ+) (q : ℕ+ →₀ ℕ) :
    Finset ((ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) :=
  (Finset.antidiagonal q).filter fun p ↦ minSupp p.1 < minSupp p.2 ∧ NSym.monomialDeg p.1 = a.val

private noncomputable def consFiberToFun (a : ℕ+) (α : List ℕ+) (q : ℕ+ →₀ ℕ)
    (x : {Q : NSym.ImmaculateTableau (a :: α) // NSym.tableauWeight Q = q}) :
    Σ p : consAntidiagonal a q,
      {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.1.2} :=
  let p := localConsEquiv a α x.1
  let u := rowMonomial a p.1.1.1
  let v := NSym.tableauWeight p.1.2
  have huv : u + v = q := (tableauWeight_localConsEquiv a α x.1).symm.trans x.2
  have hdeg : NSym.monomialDeg u = a.val := monomialDeg_sum_single_one a p.1.1.1
  have hlt : minSupp u < minSupp v :=
    (minSupp_rowWeight_lt_tableauWeight_iff a α p.1.1 p.1.2).mpr p.2
  ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr huv, hlt, hdeg⟩⟩, ⟨p.1.2, rfl⟩⟩

private noncomputable def consFiberInvFun (a : ℕ+) (α : List ℕ+) (q : ℕ+ →₀ ℕ)
    (y : Σ p : consAntidiagonal a q,
      {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.1.2}) :
    {Q : NSym.ImmaculateTableau (a :: α) // NSym.tableauWeight Q = q} :=
  let hp := Finset.mem_filter.mp y.1.2
  let hr := rowTupleOfDeg a y.1.1.1 hp.2.2
  have hru : rowMonomial a hr.1 = y.1.1.1 := rowMonomial_rowTupleOfDeg a y.1.1.1 hp.2.2
  have hlt : ∀ c : NSym.immaculateDiagram α, hr.1 ⟨0, a.pos⟩ < y.2.1 c :=
    (minSupp_rowWeight_lt_tableauWeight_iff a α hr y.2.1).mp
      (by change minSupp (rowMonomial a hr.1) < _; rw [hru, y.2.2]; exact hp.2.1)
  ⟨(localConsEquiv a α).symm ⟨(hr, y.2.1), hlt⟩, by
    rw [tableauWeight_localConsEquiv, (localConsEquiv a α).apply_symm_apply]
    change rowMonomial a hr.1 + NSym.tableauWeight y.2.1 = q
    rw [hru, y.2.2]
    exact Finset.mem_antidiagonal.mp hp.1⟩

private lemma consFiber_left_inv (a : ℕ+) (α : List ℕ+) (q : ℕ+ →₀ ℕ)
    (x : {Q : NSym.ImmaculateTableau (a :: α) // NSym.tableauWeight Q = q}) :
    consFiberInvFun a α q (consFiberToFun a α q x) = x := by
  rcases x with ⟨Q, hQq⟩
  apply Subtype.ext
  let y := consFiberToFun a α q ⟨Q, hQq⟩
  have heq : y.1.1.1 = rowMonomial a (localConsEquiv a α Q).1.1.1 := rfl
  have hhr : rowTupleOfDeg a y.1.1.1 (Finset.mem_filter.mp y.1.2).2.2 =
      (localConsEquiv a α Q).1.1 :=
    ((existsUnique_monotone_of_monomialDeg a y.1.1.1
      (Finset.mem_filter.mp y.1.2).2.2).choose_spec.2
        (localConsEquiv a α Q).1.1 heq.symm).symm
  have hy2 : y.2.1 = (localConsEquiv a α Q).1.2 := rfl
  have hinner : (consFiberInvFun a α q y).1 =
      (localConsEquiv a α).symm (localConsEquiv a α Q) :=
    congrArg (localConsEquiv a α).symm (Subtype.ext (Prod.ext hhr hy2))
  exact hinner.trans ((localConsEquiv a α).symm_apply_apply Q)

private lemma consFiber_right_inv (a : ℕ+) (α : List ℕ+) (q : ℕ+ →₀ ℕ)
    (y : Σ p : consAntidiagonal a q,
      {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.1.2}) :
    consFiberToFun a α q (consFiberInvFun a α q y) = y := by
  rcases y with ⟨⟨⟨u, v⟩, hp⟩, ⟨T, hTv⟩⟩
  have hp' := Finset.mem_filter.mp hp
  let hr := rowTupleOfDeg a u hp'.2.2
  have hru : rowMonomial a hr.1 = u := rowMonomial_rowTupleOfDeg a u hp'.2.2
  have hlt : ∀ c : NSym.immaculateDiagram α, hr.1 ⟨0, a.pos⟩ < T c :=
    (minSupp_rowWeight_lt_tableauWeight_iff a α hr T).mp
      (by change minSupp (rowMonomial a hr.1) < _; rw [hru, hTv]; exact hp'.2.1)
  let Q' := (localConsEquiv a α).symm ⟨(hr, T), hlt⟩
  have happly : localConsEquiv a α Q' = ⟨(hr, T), hlt⟩ :=
    (localConsEquiv a α).apply_symm_apply ⟨(hr, T), hlt⟩
  have hfst_val : (rowMonomial a (localConsEquiv a α Q').1.1.1,
      NSym.tableauWeight (localConsEquiv a α Q').1.2) = (u, v) := by
    rw [happly]; exact Prod.ext hru hTv
  have hsnd_val : (localConsEquiv a α Q').1.2 = T := by rw [happly]
  have hfst : (consFiberToFun a α q (consFiberInvFun a α q ⟨⟨(u, v), hp⟩, ⟨T, hTv⟩⟩)).1 =
      ⟨(u, v), hp⟩ := Subtype.ext hfst_val
  refine Sigma.ext hfst ?_
  have hsnd_eq : (consFiberToFun a α q (consFiberInvFun a α q ⟨⟨(u, v), hp⟩, ⟨T, hTv⟩⟩)).2.1 =
      T := hsnd_val
  exact (Subtype.heq_iff_coe_eq (fun _ ↦ by
    have := congrArg (fun x : consAntidiagonal a q ↦ x.1.2) hfst
    simp only [this])).mpr hsnd_eq

private noncomputable def consFiberEquiv (a : ℕ+) (α : List ℕ+) (q : ℕ+ →₀ ℕ) :
    {Q : NSym.ImmaculateTableau (a :: α) // NSym.tableauWeight Q = q} ≃
      Σ p : consAntidiagonal a q,
        {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.1.2} where
  toFun := consFiberToFun a α q
  invFun := consFiberInvFun a α q
  left_inv := consFiber_left_inv a α q
  right_inv := consFiber_right_inv a α q

/-- Corollary 4.6 (`cor.dualImm.dend`): for any `a : ℕ+` and composition `α`,
`𝔖*_{a :: α} = h_a ≺ 𝔖*_α`. -/
theorem dualImmaculateSeries_cons (R : Type*) [CommSemiring R] (a : ℕ+) (α : List ℕ+) :
    dualImmaculateSeries R (a :: α) =
      qsymPrec R (NSym.completeHomogQSym R a.val) (dualImmaculateSeries R α) := by
  classical
  ext q
  rw [coe_qsymPrec, coeff_prec]
  have _ : Fintype {Q : NSym.ImmaculateTableau (a :: α) // NSym.tableauWeight Q = q} :=
    Fintype.ofEquiv _ (tableauWeightEquiv (a :: α) q).symm
  have _ : ∀ p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ),
      Fintype {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.2} :=
    fun p ↦ Fintype.ofEquiv _ (tableauWeightEquiv α p.2).symm
  have hLHS : MvPowerSeries.coeff (R := R) q
      (dualImmaculateSeries R (a :: α) : MvPowerSeries ℕ+ R) =
      (Fintype.card {Q : NSym.ImmaculateTableau (a :: α) // NSym.tableauWeight Q = q} : R) := by
    rw [coeff_dualImmaculateSeries_eq_card, Fintype.card_congr (tableauWeightEquiv (a :: α) q)]
  have hRHS_term (p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) :
      MvPowerSeries.coeff (R := R) p.1 (NSym.completeHomogQSym R a.val : MvPowerSeries ℕ+ R) *
        MvPowerSeries.coeff (R := R) p.2 (dualImmaculateSeries R α : MvPowerSeries ℕ+ R) =
      (if NSym.monomialDeg p.1 = a.val then 1 else 0) *
        (Fintype.card {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.2} : R) := by
    rw [NSym.coeff_completeHomogQSym, coeff_dualImmaculateSeries_eq_card,
      Fintype.card_congr (tableauWeightEquiv α p.2)]
  rw [hLHS]
  simp_rw [hRHS_term]
  have hcard_eq : Fintype.card {Q : NSym.ImmaculateTableau (a :: α) // NSym.tableauWeight Q = q} =
      ∑ p ∈ Finset.antidiagonal q,
        if minSupp p.1 < minSupp p.2 then
          (if NSym.monomialDeg p.1 = a.val then 1 else 0) *
            Fintype.card {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.2}
        else 0 := by
    have hsum_S : (∑ p ∈ Finset.antidiagonal q, if minSupp p.1 < minSupp p.2 then
          (if NSym.monomialDeg p.1 = a.val then 1 else 0) *
            Fintype.card {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.2}
        else 0) =
        ∑ p ∈ consAntidiagonal a q,
          Fintype.card {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.2} := by
      rw [consAntidiagonal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : minSupp p.1 < minSupp p.2 <;> by_cases h2 : NSym.monomialDeg p.1 = a.val <;>
        simp [h1, h2]
    rw [hsum_S, Fintype.card_congr (consFiberEquiv a α q), Fintype.card_sigma]
    exact Finset.sum_coe_sort (consAntidiagonal a q) (fun p ↦
      Fintype.card {T : NSym.ImmaculateTableau α // NSym.tableauWeight T = p.2})
  rw [hcard_eq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : minSupp p.1 < minSupp p.2 <;> by_cases h2 : NSym.monomialDeg p.1 = a.val <;>
    simp [h1, h2]

/-- Corollary 4.7 (`cor.dualImm.dend.explicit`):
`𝔖*_α = h_{α_1} ≺ (h_{α_2} ≺ (⋯ ≺ (h_{α_ℓ} ≺ 1) ⋯))`. -/
theorem dualImmaculateSeries_eq_foldr_prec (R : Type*) [CommSemiring R] (α : List ℕ+) :
    dualImmaculateSeries R α =
      α.foldr (fun a acc ↦ qsymPrec R (NSym.completeHomogQSym R a.val) acc) 1 := by
  induction α with
  | nil => simp
  | cons a t ih =>
      rw [List.foldr_cons, ← ih, dualImmaculateSeries_cons]

end GeneratingFunctionAndCreation

end Papers.arxiv_1410_0079
