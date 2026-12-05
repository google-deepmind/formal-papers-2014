module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kartzow, "The field of the Reals
   and the Random Graph are not Finite-Word Ordinal-Automatic", arXiv:1410.5197,
   https://arxiv.org/abs/1410.5197. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_5197.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

/-!
# Ordinal Support Neighborhoods `U_m` and Cardinality Bounds

Formalizes the Section 4 support neighborhoods `U_m(β)`, `U_m(X, δ)`, and `U_m^i(X, δ)`, the
coefficient/truncation summaries `c_m`, `d_m`, and Lemma `lem:BoundsOnU` (`main.tex:615-667`),
including:
- `boundsOnU_literal_counterexample`: Case-1 counterexample showing that the literal RHS
  `(c_m(X ∪ {α}) + i·m)^{m+1} · (i·m + 1) · d_m(X ∪ {α})` in `main.tex:655-656` omits `+ 1` for
  zero coefficients (at `m = 1, i = 1, X = ∅, α = ω₁ · 2`, literal RHS is `4` while `|U_1| ≥ 8`).
- `ordNbhdIter_finite` and `card_ordNbhdIter_le`: sharp repaired bound
  `|U_m^i(X, α)| ≤ (c_m(X ∪ {α}) + i·m + 1)^{m+1} · (i·m + 1) · d_m(X ∪ {α})`.
- `finite_words_supp_subset` and `ncard_words_supp_subset_le`: cardinality bound
  `|{w ∈ Γ^{(α)} | supp(w) ⊆ S}| ≤ |Γ|^{|S|}` for any finite set `S` of ordinals.
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v

public section

/-! ### Definitions (`main.tex:615-649`) -/

/-- The support neighborhood `U_m(β)` of an ordinal `β` (`main.tex:623-633`). -/
def ordNbhd (m : ℕ) (β : Ordinal.{u}) : Set Ordinal.{u} :=
  {γ |
    γ = β ∨
    (ordTrunc γ m = ordTrunc β m ∧
      ∃ k ≤ m, ordCoeff γ k ≠ ordCoeff β k ∧
        (∀ j, k < j → j ≤ m → ordCoeff γ j = ordCoeff β j) ∧
        ordCoeff γ k ≤ ordCoeff β k + m ∧
        ∀ i < k, ordCoeff γ i ≤ m) ∨
    (∃ c : ℕ, 1 ≤ c ∧ c ≤ m ∧
      ordTrunc γ m = ordTrunc β m + Ordinal.omega.{u} 1 * c ∧
      ∀ i ≤ m, ordCoeff γ i ≤ m)}

/-- The support neighborhood `U_m(X, δ) = (⋃_{γ ∈ X ∪ {0, δ}} U_m(γ)) ∩ δ` (`main.tex:634-635`). -/
def ordNbhdSet (m : ℕ) (X : Set Ordinal.{u}) (δ : Ordinal.{u}) : Set Ordinal.{u} :=
  (⋃ γ ∈ X ∪ {0, δ}, ordNbhd m γ) ∩ Iio δ

/-- Iterated support neighborhoods `U_m^i(X, δ)` (`main.tex:636-637`):
`U_m^0(X, δ) = X`, `U_m^1(X, δ) = U_m(X, δ)`, `U_m^{i+1}(X, δ) = U_m(U_m^i(X, δ), δ)`. -/
def ordNbhdIter (m : ℕ) : ℕ → Set Ordinal.{u} → Ordinal.{u} → Set Ordinal.{u}
  | 0, X, _ => X
  | i + 1, X, δ => ordNbhdSet m (ordNbhdIter m i X δ) δ

/-- Maximum `ω^i`-coefficient `c_m(β) = max_{i ≤ m} n_i` (`main.tex:646`). -/
noncomputable def ordMaxCoeff (m : ℕ) (β : Ordinal.{u}) : ℕ :=
  (Finset.range (m + 1)).sup (ordCoeff β)

/-- Maximum `ω^i`-coefficient `c_m(X) = max_{γ ∈ X} c_m(γ)` over a finite set (`main.tex:647`). -/
noncomputable def ordMaxCoeffFinset (m : ℕ) (X : Finset Ordinal.{u}) : ℕ :=
  X.sup (ordMaxCoeff m)

/-- Number of distinct `ω^{m+1}`-truncations `d_m(X) = |{γ_{\sim m} | γ ∈ X ∪ {0}}|`
(`main.tex:648`). -/
noncomputable def ordTruncCard (m : ℕ) (X : Finset Ordinal.{u}) : ℕ :=
  ((insert (0 : Ordinal.{u}) X).image (fun γ => ordTrunc γ m)).card

/-! ### Basic Semantic API -/

theorem mem_ordNbhd_iff {m : ℕ} {β γ : Ordinal.{u}} :
    γ ∈ ordNbhd m β ↔
      γ = β ∨
      (ordTrunc γ m = ordTrunc β m ∧
        ∃ k ≤ m, ordCoeff γ k ≠ ordCoeff β k ∧
          (∀ j, k < j → j ≤ m → ordCoeff γ j = ordCoeff β j) ∧
          ordCoeff γ k ≤ ordCoeff β k + m ∧
          ∀ i < k, ordCoeff γ i ≤ m) ∨
      (∃ c : ℕ, 1 ≤ c ∧ c ≤ m ∧
        ordTrunc γ m = ordTrunc β m + Ordinal.omega.{u} 1 * c ∧
        ∀ i ≤ m, ordCoeff γ i ≤ m) := by
  rfl

theorem mem_ordNbhdSet_iff {m : ℕ} {X : Set Ordinal.{u}} {δ γ : Ordinal.{u}} :
    γ ∈ ordNbhdSet m X δ ↔ (∃ β ∈ X ∪ {0, δ}, γ ∈ ordNbhd m β) ∧ γ < δ := by
  simp [ordNbhdSet]

theorem ordNbhdIter_zero (m : ℕ) (X : Set Ordinal.{u}) (δ : Ordinal.{u}) :
    ordNbhdIter m 0 X δ = X := by rfl

theorem ordNbhdIter_one (m : ℕ) (X : Set Ordinal.{u}) (δ : Ordinal.{u}) :
    ordNbhdIter m 1 X δ = ordNbhdSet m X δ := by rfl

theorem ordNbhdIter_succ (m i : ℕ) (X : Set Ordinal.{u}) (δ : Ordinal.{u}) :
    ordNbhdIter m (i + 1) X δ = ordNbhdSet m (ordNbhdIter m i X δ) δ := by rfl

theorem self_mem_ordNbhd (m : ℕ) (β : Ordinal.{u}) : β ∈ ordNbhd m β :=
  Or.inl rfl

theorem ordNbhdSet_mono {m : ℕ} {X Y : Set Ordinal.{u}} (hXY : X ⊆ Y) (δ : Ordinal.{u}) :
    ordNbhdSet m X δ ⊆ ordNbhdSet m Y δ := by
  intro γ hγ
  rw [mem_ordNbhdSet_iff] at hγ ⊢
  obtain ⟨⟨β, hβ, hγβ⟩, hlt⟩ := hγ
  refine ⟨⟨β, ?_, hγβ⟩, hlt⟩
  rcases hβ with hβX | hβ0
  · exact Or.inl (hXY hβX)
  · exact Or.inr hβ0

theorem subset_ordNbhdSet {m : ℕ} {X : Set Ordinal.{u}} {δ : Ordinal.{u}} (hX : X ⊆ Iio δ) :
    X ⊆ ordNbhdSet m X δ := by
  intro β hβ
  exact mem_ordNbhdSet_iff.mpr ⟨⟨β, Or.inl hβ, self_mem_ordNbhd m β⟩, hX hβ⟩

theorem ordNbhdSet_subset_Iio (m : ℕ) (X : Set Ordinal.{u}) (δ : Ordinal.{u}) :
    ordNbhdSet m X δ ⊆ Iio δ :=
  fun _ h => (mem_ordNbhdSet_iff.mp h).2

theorem ordNbhdIter_subset_Iio {m i : ℕ} (hi : 1 ≤ i) (X : Set Ordinal.{u}) (δ : Ordinal.{u}) :
    ordNbhdIter m i X δ ⊆ Iio δ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  exact ordNbhdSet_subset_Iio m _ δ

theorem ordNbhdIter_mono {m i : ℕ} {X Y : Set Ordinal.{u}} (hXY : X ⊆ Y) (δ : Ordinal.{u}) :
    ordNbhdIter m i X δ ⊆ ordNbhdIter m i Y δ := by
  induction i with
  | zero => exact hXY
  | succ i ih => exact ordNbhdSet_mono ih δ

theorem ordNbhdIter_le_step {m i : ℕ} (hi : 1 ≤ i) (X : Set Ordinal.{u}) (δ : Ordinal.{u}) :
    ordNbhdIter m i X δ ⊆ ordNbhdIter m (i + 1) X δ :=
  subset_ordNbhdSet (ordNbhdIter_subset_Iio hi X δ)

theorem ordCoeff_le_ordMaxCoeff {m i : ℕ} (hi : i ≤ m) (β : Ordinal.{u}) :
    ordCoeff β i ≤ ordMaxCoeff m β :=
  Finset.le_sup (f := ordCoeff β) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem ordMaxCoeff_zero (m : ℕ) : ordMaxCoeff m (0 : Ordinal.{u}) = 0 := by
  unfold ordMaxCoeff
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun i _ => ?_
  rw [ordCoeff_zero]

theorem ordMaxCoeff_le_ordMaxCoeffFinset {m : ℕ} {X : Finset Ordinal.{u}} {β : Ordinal.{u}}
    (hβ : β ∈ X) : ordMaxCoeff m β ≤ ordMaxCoeffFinset m X :=
  Finset.le_sup (f := ordMaxCoeff m) hβ

theorem ordTruncCard_pos (m : ℕ) (X : Finset Ordinal.{u}) : 0 < ordTruncCard m X := by
  unfold ordTruncCard
  exact Finset.card_pos.mpr
    ⟨ordTrunc 0 m, Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩⟩

/-! ### Repaired Lemma `lem:BoundsOnU` (`main.tex:651-667`) -/

/-- Structural characterization of `U_m^i(X, α)`: every element has truncation
`β_{\sim m} + ω₁ · k` (`0 ≤ k ≤ i · m`, `β ∈ X ∪ {0, α}`) and all `ω^j`-coefficients (`j ≤ m`)
bounded by `c_m(X ∪ {α}) + i · m`. -/
theorem mem_ordNbhdIter_spec {m i : ℕ} {X : Finset Ordinal.{u}} {α γ : Ordinal.{u}}
    (hγ : γ ∈ ordNbhdIter m i (X : Set Ordinal.{u}) α) :
    (∃ β ∈ (X : Set Ordinal.{u}) ∪ {0, α}, ∃ k ≤ i * m,
      ordTrunc γ m = ordTrunc β m + Ordinal.omega.{u} 1 * k) ∧
    (∀ j ≤ m, ordCoeff γ j ≤ ordMaxCoeffFinset m (insert α X) + i * m) := by
  induction i generalizing γ with
  | zero =>
    have hγX : γ ∈ X := hγ
    refine ⟨⟨γ, Or.inl hγX, 0, Nat.zero_le _, by simp⟩, fun j hj => ?_⟩
    simpa using (ordCoeff_le_ordMaxCoeff hj γ).trans
      (ordMaxCoeff_le_ordMaxCoeffFinset (Finset.mem_insert_of_mem hγX))
  | succ i ih =>
    rw [ordNbhdIter_succ, mem_ordNbhdSet_iff] at hγ
    obtain ⟨⟨η, hη, hγη⟩, _⟩ := hγ
    have hη_spec :
        (∃ β ∈ (X : Set Ordinal.{u}) ∪ {0, α}, ∃ k₀ ≤ i * m,
          ordTrunc η m = ordTrunc β m + Ordinal.omega.{u} 1 * k₀) ∧
        (∀ j ≤ m, ordCoeff η j ≤ ordMaxCoeffFinset m (insert α X) + i * m) := by
      rcases hη with hηi | hη0α
      · exact ih hηi
      · refine ⟨⟨η, Or.inr hη0α, 0, Nat.zero_le _, by simp⟩, fun j hj => ?_⟩
        rcases hη0α with hη0 | hηα
        · rw [hη0, ordCoeff_zero]; exact Nat.zero_le _
        · rw [Set.mem_singleton_iff] at hηα
          rw [hηα]
          exact ((ordCoeff_le_ordMaxCoeff hj α).trans
            (ordMaxCoeff_le_ordMaxCoeffFinset (Finset.mem_insert_self α X))).trans
            (Nat.le_add_right _ _)
    obtain ⟨⟨β, hβ, k₀, hk₀, hη_trunc⟩, hη_coeff⟩ := hη_spec
    have hstep_le : i * m ≤ (i + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_right _ _
    have hstep_eq : ordMaxCoeffFinset m (insert α X) + i * m + m =
        ordMaxCoeffFinset m (insert α X) + (i + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rcases mem_ordNbhd_iff.mp hγη with rfl | ⟨htr, k, hkm, _, hgt_eq, hle_k, hlt_le⟩ |
        ⟨c, _, hcm, htr, hle_all⟩
    · exact ⟨⟨β, hβ, k₀, hk₀.trans hstep_le, hη_trunc⟩,
        fun j hj => (hη_coeff j hj).trans (Nat.add_le_add_left hstep_le _)⟩
    · refine ⟨⟨β, hβ, k₀, hk₀.trans hstep_le, htr.trans hη_trunc⟩, fun j hj => ?_⟩
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · calc ordCoeff γ j ≤ m := hlt_le j hjk
          _ ≤ ordMaxCoeffFinset m (insert α X) + i * m + m := Nat.le_add_left _ _
          _ = ordMaxCoeffFinset m (insert α X) + (i + 1) * m := hstep_eq
      · calc ordCoeff γ j ≤ ordCoeff η j + m := hle_k
          _ ≤ ordMaxCoeffFinset m (insert α X) + i * m + m :=
            Nat.add_le_add_right (hη_coeff j hj) m
          _ = ordMaxCoeffFinset m (insert α X) + (i + 1) * m := hstep_eq
      · rw [hgt_eq j hkj hj]
        exact (hη_coeff j hj).trans (Nat.add_le_add_left hstep_le _)
    · refine ⟨⟨β, hβ, k₀ + c, ?_, ?_⟩, fun j hj => ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hk₀ hcm
      · rw [htr, hη_trunc, add_assoc, Nat.cast_add, mul_add]
      · calc ordCoeff γ j ≤ m := hle_all j hj
          _ ≤ ordMaxCoeffFinset m (insert α X) + i * m + m := Nat.le_add_left _ _
          _ = ordMaxCoeffFinset m (insert α X) + (i + 1) * m := hstep_eq

/-- Every iterated neighborhood `U_m^i(X, α)` of a finite set `X` is finite. -/
theorem ordNbhdIter_finite (m i : ℕ) (X : Finset Ordinal.{u}) (α : Ordinal.{u}) :
    (ordNbhdIter m i (X : Set Ordinal.{u}) α).Finite := by
  classical
  set c := ordMaxCoeffFinset m (insert α X)
  let B : Finset Ordinal.{u} :=
    (insert (0 : Ordinal.{u}) (insert α X)).image (fun β => ordTrunc β m)
  let K : Finset ℕ := Finset.range (i * m + 1)
  let C : Finset (Fin (m + 1) → ℕ) :=
    Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (c + i * m + 1)
  let f : Ordinal.{u} × ℕ × (Fin (m + 1) → ℕ) → Ordinal.{u} := fun t =>
    (t.1 + Ordinal.omega.{u} 1 * t.2.1) +
      ordPoly (fun j => if h : j ≤ m then t.2.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0) m
  have hsub : ordNbhdIter m i (X : Set Ordinal.{u}) α ⊆
      ((B ×ˢ (K ×ˢ C)).image f : Set Ordinal.{u}) := by
    intro γ hγ
    obtain ⟨⟨β, hβ, k, hk, htr⟩, hcoeff⟩ := mem_ordNbhdIter_spec hγ
    rw [Finset.mem_coe, Finset.mem_image]
    let l : Fin (m + 1) → ℕ := fun j => ordCoeff γ j.1
    refine ⟨(ordTrunc β m, k, l), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨β, ?_, rfl⟩
        rcases hβ with hβX | (rfl | rfl)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hβX)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      · exact Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hcoeff j.1 (Nat.le_of_lt_succ j.2)))
    · dsimp only [f]
      rw [← htr]
      have hpoly : ordPoly.{u}
          (fun j => if h : j ≤ m then l ⟨j, Nat.lt_succ_of_le h⟩ else 0) m =
          ordPoly.{u} (ordCoeff γ) m := by
        rw [ordPoly_eq_iff]
        intro j hj; simp [hj, l]
      rw [hpoly, ordTrunc_add_ordPoly]
  exact ((B ×ˢ (K ×ˢ C)).image f).finite_toSet.subset hsub

/-- **Repaired Lemma `lem:BoundsOnU`** (`main.tex:651-667`): for any finite set of ordinals `X`
and `m, i : ℕ`,
`|U_m^i(X, α)| ≤ (c_m(X ∪ {α}) + i·m + 1)^{m+1} · (i·m + 1) · d_m(X ∪ {α})`.
(This sharpens the literal bound in `main.tex:655-656` by adding `+ 1` for the zero value of each
coefficient `0 ≤ l_j ≤ c_m + i·m`; see `boundsOnU_literal_counterexample`.) -/
theorem card_ordNbhdIter_le (m i : ℕ) (X : Finset Ordinal.{u}) (α : Ordinal.{u}) :
    (ordNbhdIter m i (X : Set Ordinal.{u}) α).ncard ≤
      (ordMaxCoeffFinset m (insert α X) + i * m + 1) ^ (m + 1) *
        (i * m + 1) * ordTruncCard m (insert α X) := by
  classical
  set c := ordMaxCoeffFinset m (insert α X)
  let B : Finset Ordinal.{u} :=
    (insert (0 : Ordinal.{u}) (insert α X)).image (fun β => ordTrunc β m)
  let K : Finset ℕ := Finset.range (i * m + 1)
  let C : Finset (Fin (m + 1) → ℕ) :=
    Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (c + i * m + 1)
  let f : Ordinal.{u} × ℕ × (Fin (m + 1) → ℕ) → Ordinal.{u} := fun t =>
    (t.1 + Ordinal.omega.{u} 1 * t.2.1) +
      ordPoly (fun j => if h : j ≤ m then t.2.2 ⟨j, Nat.lt_succ_of_le h⟩ else 0) m
  have hsub : ordNbhdIter m i (X : Set Ordinal.{u}) α ⊆
      ((B ×ˢ (K ×ˢ C)).image f : Set Ordinal.{u}) := by
    intro γ hγ
    obtain ⟨⟨β, hβ, k, hk, htr⟩, hcoeff⟩ := mem_ordNbhdIter_spec hγ
    rw [Finset.mem_coe, Finset.mem_image]
    let l : Fin (m + 1) → ℕ := fun j => ordCoeff γ j.1
    refine ⟨(ordTrunc β m, k, l), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨β, ?_, rfl⟩
        rcases hβ with hβX | (rfl | rfl)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hβX)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      · exact Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hcoeff j.1 (Nat.le_of_lt_succ j.2)))
    · dsimp only [f]
      rw [← htr]
      have hpoly : ordPoly.{u}
          (fun j => if h : j ≤ m then l ⟨j, Nat.lt_succ_of_le h⟩ else 0) m =
          ordPoly.{u} (ordCoeff γ) m := by
        rw [ordPoly_eq_iff]
        intro j hj; simp [hj, l]
      rw [hpoly, ordTrunc_add_ordPoly]
  calc (ordNbhdIter m i (X : Set Ordinal.{u}) α).ncard
      ≤ (((B ×ˢ (K ×ˢ C)).image f : Finset Ordinal.{u}) : Set Ordinal.{u}).ncard :=
        Set.ncard_le_ncard hsub ((B ×ˢ (K ×ˢ C)).image f).finite_toSet
    _ = ((B ×ˢ (K ×ˢ C)).image f).card := Set.ncard_coe_finset _
    _ ≤ (B ×ˢ (K ×ˢ C)).card := Finset.card_image_le
    _ = B.card * (K.card * C.card) := by rw [Finset.card_product, Finset.card_product]
    _ = ordTruncCard m (insert α X) * ((i * m + 1) * (c + i * m + 1) ^ (m + 1)) := by
        have hC : C.card = (c + i * m + 1) ^ (m + 1) := by
          simp [C, Fintype.card_piFinset]
        rw [hC, Finset.card_range]; rfl
    _ = (c + i * m + 1) ^ (m + 1) * (i * m + 1) * ordTruncCard m (insert α X) := by
        rw [mul_comm (ordTruncCard m (insert α X)), mul_comm (i * m + 1)]

/-! ### Case-1 Counterexample to the Literal Bound in `lem:BoundsOnU` (`main.tex:655-656`) -/

private theorem ordCoeff_omega1_mul (c : ℕ) (j : ℕ) :
    ordCoeff (Ordinal.omega.{u} 1 * c) j = 0 := by
  have hpoly0 : ordPoly.{u} (fun _ => 0) j = 0 := by
    induction j with
    | zero => simp [ordPoly_zero]
    | succ k ih => simp [ordPoly_succ, ih]
  obtain ⟨q, hq⟩ := omegaPow_dvd_omega1.{u} (j + 1)
  have h0 := ordCoeff_of_decomp (q := q * c) (c := fun _ => 0) (n := j) le_rfl
  rw [hpoly0, add_zero, ← mul_assoc, ← hq] at h0
  exact h0

/-- **Case-1 counterexample to literal `lem:BoundsOnU` (`main.tex:655-656`)**:
for `m = 1`, `i = 1`, `X = ∅`, and `α = ω₁ · 2`, the literal RHS
`(c_1({α}) + 1·1)^{1+1} · (1·1 + 1) · d_1({α})` equals `4`, while `U_1^1(∅, ω₁ · 2)` contains
at least `8` distinct ordinals (`{0, 1, ω, ω+1, ω₁, ω₁+1, ω₁+ω, ω₁+ω+1}`). -/
theorem boundsOnU_literal_counterexample :
    let m := 1
    let i := 1
    let X : Finset Ordinal.{u} := ∅
    let α : Ordinal.{u} := Ordinal.omega.{u} 1 * 2
    (ordMaxCoeffFinset m (insert α X) + i * m) ^ (m + 1) * (i * m + 1) *
      ordTruncCard m (insert α X) = 4 ∧
    8 ≤ (ordNbhdIter m i (X : Set Ordinal.{u}) α).ncard ∧
    ¬ ((ordNbhdIter m i (X : Set Ordinal.{u}) α).ncard ≤
      (ordMaxCoeffFinset m (insert α X) + i * m) ^ (m + 1) * (i * m + 1) *
        ordTruncCard m (insert α X)) := by
  classical
  dsimp only
  set α : Ordinal.{u} := Ordinal.omega.{u} 1 * 2
  have hcα : ordMaxCoeff 1 α = 0 := by
    unfold ordMaxCoeff
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun j _ => ?_
    have h2 : α = Ordinal.omega.{u} 1 * ((2 : ℕ) : Ordinal.{u}) := by
      simp [α]
    rw [h2, ordCoeff_omega1_mul]
  have hc : ordMaxCoeffFinset 1 (insert α (∅ : Finset Ordinal.{u})) = 0 := by
    simp [ordMaxCoeffFinset, hcα]
  have htr0 : ordTrunc (0 : Ordinal.{u}) 1 = 0 := by
    exact ordTrunc_of_dvd ⟨0, by simp⟩
  have htrα : ordTrunc α 1 = α := by
    have h2 : α = Ordinal.omega.{u} 1 * ((2 : ℕ) : Ordinal.{u}) := by simp [α]
    rw [h2]; exact ordTrunc_omega1_mul 2 1
  have h0_ne_α : (0 : Ordinal.{u}) ≠ α := by
    have hpos : (0 : Ordinal.{u}) < α := by
      have h1 : (0 : Ordinal.{u}) < Ordinal.omega.{u} 1 :=
        Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one
      have h2 : (0 : Ordinal.{u}) < (2 : Ordinal.{u}) := zero_lt_two
      simpa [mul_zero] using mul_lt_mul_of_pos_left h2 h1
    exact hpos.ne
  have hd : ordTruncCard 1 (insert α (∅ : Finset Ordinal.{u})) = 2 := by
    unfold ordTruncCard
    have himg : ((insert (0 : Ordinal.{u}) (insert α (∅ : Finset Ordinal.{u}))).image
        (fun γ => ordTrunc γ 1)) = {0, α} := by
      ext x; simp [htr0, htrα]
    rw [himg, Finset.card_pair h0_ne_α]
  have hrhs : (ordMaxCoeffFinset 1 (insert α (∅ : Finset Ordinal.{u})) + 1 * 1) ^ (1 + 1) *
      (1 * 1 + 1) * ordTruncCard 1 (insert α (∅ : Finset Ordinal.{u})) = 4 := by
    rw [hc, hd]
    rfl
  -- Construct 8 distinct elements of `U_1^1(∅, ω₁ * 2)` indexed by `Fin 2 × Fin 2 × Fin 2`.
  let g : Fin 2 × Fin 2 × Fin 2 → Ordinal.{u} := fun t =>
    Ordinal.omega.{u} 1 * (t.1.1 : Ordinal.{u}) +
      ordPoly (fun j => if j = 1 then t.2.1.1 else if j = 0 then t.2.2.1 else 0) 1
  have hg_trunc : ∀ t, ordTrunc (g t) 1 = Ordinal.omega.{u} 1 * (t.1.1 : Ordinal.{u}) := by
    intro t
    have hdvd := omegaPow_dvd_omega1.{u} 2
    obtain ⟨q, hq⟩ := hdvd
    have heq : Ordinal.omega.{u} 1 * (t.1.1 : Ordinal.{u}) =
        Ordinal.omega0 ^ ((1 + 1 : ℕ) : Ordinal.{u}) * (q * (t.1.1 : Ordinal.{u})) := by
      rw [← mul_assoc, ← hq]
    dsimp only [g]
    rw [heq, ordTrunc_add_lt (ordPoly_lt _ 1)]
  have hg_c1 : ∀ t, ordCoeff (g t) 1 = t.2.1.1 := by
    intro t
    obtain ⟨q, hq⟩ := omegaPow_dvd_omega1.{u} 2
    have heq : Ordinal.omega.{u} 1 * (t.1.1 : Ordinal.{u}) =
        Ordinal.omega0 ^ ((1 + 1 : ℕ) : Ordinal.{u}) * (q * (t.1.1 : Ordinal.{u})) := by
      rw [← mul_assoc, ← hq]
    dsimp only [g]
    rw [heq, ordCoeff_of_decomp (i := 1) le_rfl]
    simp
  have hg_c0 : ∀ t, ordCoeff (g t) 0 = t.2.2.1 := by
    intro t
    obtain ⟨q, hq⟩ := omegaPow_dvd_omega1.{u} 2
    have heq : Ordinal.omega.{u} 1 * (t.1.1 : Ordinal.{u}) =
        Ordinal.omega0 ^ ((1 + 1 : ℕ) : Ordinal.{u}) * (q * (t.1.1 : Ordinal.{u})) := by
      rw [← mul_assoc, ← hq]
    dsimp only [g]
    rw [heq, ordCoeff_of_decomp (i := 0) (Nat.zero_le 1)]
    simp
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    have ht := hg_trunc t₁ ▸ hg_trunc t₂ ▸ congrArg (fun x => ordTrunc x 1) h
    have h1 := hg_c1 t₁ ▸ hg_c1 t₂ ▸ congrArg (fun x => ordCoeff x 1) h
    have h0 := hg_c0 t₁ ▸ hg_c0 t₂ ▸ congrArg (fun x => ordCoeff x 0) h
    have ht1 : t₁.1 = t₂.1 := by
      apply Fin.ext
      have hpos : (0 : Ordinal.{u}) < Ordinal.omega.{u} 1 :=
        Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one
      have hcast : (t₁.1.1 : Ordinal.{u}) = (t₂.1.1 : Ordinal.{u}) := by
        rcases lt_trichotomy (t₁.1.1 : Ordinal.{u}) (t₂.1.1 : Ordinal.{u}) with hlt | heq | hgt
        · exact absurd ht (mul_lt_mul_of_pos_left hlt hpos).ne
        · exact heq
        · exact absurd ht.symm (mul_lt_mul_of_pos_left hgt hpos).ne
      exact Nat.cast_injective hcast
    exact Prod.ext ht1 (Prod.ext (Fin.ext h1) (Fin.ext h0))
  have hg_mem : ∀ t, g t ∈ ordNbhdIter 1 1 ((∅ : Finset Ordinal.{u}) : Set Ordinal.{u}) α := by
    intro t
    rw [ordNbhdIter_one, mem_ordNbhdSet_iff]
    refine ⟨⟨0, Or.inr (Or.inl rfl), ?_⟩, ?_⟩
    · rw [mem_ordNbhd_iff]
      rcases Fin.eq_zero_or_eq_succ t.1 with ht0 | ⟨z, hz⟩
      · have ht10 : t.1.1 = 0 := by rw [ht0]; rfl
        by_cases h1 : t.2.1.1 = 0
        · by_cases h0 : t.2.2.1 = 0
          · left
            dsimp only [g]
            simp [ht10, h1, h0, ordPoly_succ, ordPoly_zero]
          · right; left
            refine ⟨by rw [hg_trunc, htr0, ht10]; simp, 0, Nat.zero_le 1, ?_, ?_, ?_, ?_⟩
            · rw [hg_c0, ordCoeff_zero]; exact h0
            · intro j hj1 hj2
              have hj_eq : j = 1 := by omega
              subst hj_eq; rw [hg_c1, ordCoeff_zero, h1]
            · rw [hg_c0, ordCoeff_zero]; omega
            · intro i hi; omega
        · right; left
          refine ⟨by rw [hg_trunc, htr0, ht10]; simp, 1, le_rfl, ?_, ?_, ?_, ?_⟩
          · rw [hg_c1, ordCoeff_zero]; exact h1
          · intro j hj1 hj2; omega
          · rw [hg_c1, ordCoeff_zero]; omega
          · intro i hi
            have hi0 : i = 0 := by omega
            subst hi0; rw [hg_c0]; omega
      · have ht11 : t.1.1 = 1 := by
          have := t.1.2; rw [hz]; simp [Fin.eq_zero z]
        right; right
        refine ⟨1, le_rfl, le_rfl, ?_, ?_⟩
        · rw [hg_trunc, htr0, ht11, zero_add]
        · intro i hi
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
          · rw [hg_c0]; omega
          · rw [hg_c1]; omega
    · dsimp only [g, α]
      have hpoly_lt : ordPoly.{u}
          (fun j => if j = 1 then t.2.1.1 else if j = 0 then t.2.2.1 else 0) 1 <
          Ordinal.omega.{u} 1 :=
        (ordPoly_lt _ 1).trans (omegaPow_lt_omega1 2)
      have ht1_le : (t.1.1 : Ordinal.{u}) ≤ 1 := by
        have : t.1.1 ≤ 1 := by omega
        exact_mod_cast this
      calc Ordinal.omega.{u} 1 * (t.1.1 : Ordinal.{u}) +
            ordPoly (fun j => if j = 1 then t.2.1.1 else if j = 0 then t.2.2.1 else 0) 1
          < Ordinal.omega.{u} 1 * (t.1.1 : Ordinal.{u}) + Ordinal.omega.{u} 1 :=
            add_lt_add_right hpoly_lt _
        _ = Ordinal.omega.{u} 1 * ((t.1.1 : Ordinal.{u}) + 1) := by rw [mul_add_one]
        _ ≤ Ordinal.omega.{u} 1 * (1 + 1) :=
            mul_le_mul_right (add_le_add_left ht1_le 1) (Ordinal.omega.{u} 1)
        _ = Ordinal.omega.{u} 1 * 2 := by rw [one_add_one_eq_two]
  have h8 : 8 ≤ (ordNbhdIter 1 1 ((∅ : Finset Ordinal.{u}) : Set Ordinal.{u}) α).ncard := by
    let S : Finset Ordinal.{u} := Finset.univ.image g
    have hSsub : (S : Set Ordinal.{u}) ⊆
        ordNbhdIter 1 1 ((∅ : Finset Ordinal.{u}) : Set Ordinal.{u}) α := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact hg_mem t
    have hScard : S.card = 8 := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
      decide
    calc 8 = S.card := hScard.symm
      _ = (S : Set Ordinal.{u}).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ (ordNbhdIter 1 1 ((∅ : Finset Ordinal.{u}) : Set Ordinal.{u}) α).ncard :=
        Set.ncard_le_ncard hSsub (ordNbhdIter_finite 1 1 ∅ α)
  exact ⟨hrhs, h8, by omega⟩

/-! ### Cardinality Bound on Words with Support in a Finite Set `S` -/

/-- The set of finite-support `(α)`-words over a finite alphabet `Γ` whose support is contained in
a finite set `S` is finite. -/
theorem finite_words_supp_subset {α : Ordinal.{u}} {Γ : Type v} [Finite Γ] [Inhabited Γ]
    {S : Set Ordinal.{u}} (hS : S.Finite) :
    {w : FinOrdinalWord α Γ | (w.supp : Set Ordinal.{u}) ⊆ S}.Finite := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let Sf : Finset Ordinal.{u} := hS.toFinset
  let f : FinOrdinalWord α Γ → (Sf → Γ) := fun w x =>
    if h : x.1 < α then w.toFun ⟨x.1, h⟩ else default
  have hinj : Set.InjOn f {w : FinOrdinalWord α Γ | (w.supp : Set Ordinal.{u}) ⊆ S} := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    ext ⟨β, hβ⟩
    by_cases hβS : β ∈ S
    · have hβSf : β ∈ Sf := hS.mem_toFinset.mpr hβS
      have h1 := congrFun hfeq ⟨β, hβSf⟩
      have hβlt : β < α := mem_Iio.mp hβ
      simpa [f, hβlt] using h1
    · have h1 : β ∉ w₁.supp := fun h => hβS (hw₁ h)
      have h2 : β ∉ w₂.supp := fun h => hβS (hw₂ h)
      rw [w₁.apply_eq_default_of_not_mem_supp h1, w₂.apply_eq_default_of_not_mem_supp h2]
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

/-- Cardinality bound on finite-support `(α)`-words supported in a finite set `S`:
`|{w ∈ Γ^{(α)} | supp(w) ⊆ S}| ≤ |Γ|^{|S|}`. -/
theorem ncard_words_supp_subset_le {α : Ordinal.{u}} {Γ : Type v} [Fintype Γ] [Inhabited Γ]
    {S : Set Ordinal.{u}} (hS : S.Finite) :
    {w : FinOrdinalWord α Γ | (w.supp : Set Ordinal.{u}) ⊆ S}.ncard ≤
      (Fintype.card Γ) ^ S.ncard := by
  classical
  let Sf : Finset Ordinal.{u} := hS.toFinset
  let W : Set (FinOrdinalWord α Γ) := {w | (w.supp : Set Ordinal.{u}) ⊆ S}
  have hW : W.Finite := finite_words_supp_subset hS
  let f : FinOrdinalWord α Γ → (Sf → Γ) := fun w x =>
    if h : x.1 < α then w.toFun ⟨x.1, h⟩ else default
  have hinj : Set.InjOn f W := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    ext ⟨β, hβ⟩
    by_cases hβS : β ∈ S
    · have hβSf : β ∈ Sf := hS.mem_toFinset.mpr hβS
      have h1 := congrFun hfeq ⟨β, hβSf⟩
      have hβlt : β < α := mem_Iio.mp hβ
      simpa [f, hβlt] using h1
    · have h1 : β ∉ w₁.supp := fun h => hβS (hw₁ h)
      have h2 : β ∉ w₂.supp := fun h => hβS (hw₂ h)
      rw [w₁.apply_eq_default_of_not_mem_supp h1, w₂.apply_eq_default_of_not_mem_supp h2]
  have hcard_S : Sf.card = S.ncard := by
    rw [← Set.ncard_coe_finset Sf]
    congr 1
    ext x; exact hS.mem_toFinset
  have hcard_W : hW.toFinset.card = W.ncard := by
    rw [← Set.ncard_coe_finset hW.toFinset]
    congr 1
    ext x; exact hW.mem_toFinset
  have hle : hW.toFinset.card ≤ (Finset.univ : Finset (Sf → Γ)).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
    intro w₁ hw₁ w₂ hw₂ hfeq
    exact hinj (hW.mem_toFinset.mp hw₁) (hW.mem_toFinset.mp hw₂) hfeq
  calc W.ncard = hW.toFinset.card := hcard_W.symm
    _ ≤ (Finset.univ : Finset (Sf → Γ)).card := hle
    _ = Fintype.card (Sf → Γ) := Finset.card_univ
    _ = (Fintype.card Γ) ^ Sf.card := by simp
    _ = (Fintype.card Γ) ^ S.ncard := by rw [hcard_S]

end

end Papers.arxiv_1410_5197
