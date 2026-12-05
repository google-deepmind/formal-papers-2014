module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fern Y. Hunt, "Optimal Spread in Network
   Consensus Models", arXiv:1401.6963, https://arxiv.org/abs/1401.6963. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1401_6963.GreedoidClosure

/-!
# Elemental Curvature and the Quality–Effort Trade-Off

This module formalizes Section 4 (`\label{S:curve}`) of Fern Y. Hunt's
*Optimal Spread in Network Consensus Models* (`arXiv:1401.6963`):

* **Marginal rank increase (`marginalRank`, eq. `E:rankincr`)**: `\rho_j(A) = \rho(A \cup \{j\}) -
  \rho(A)`, with nonnegativity, diminishing returns on nonempty sets (from submodularity of
  `\rho`), and the sharp bound `\rho_j(S) < 1` whenever `\rho(S) > 0`.
* **Elemental curvature (`IsElementalCurvatureOn`, `elementalCurvatureOn`, eq. `E:curvature`)**:
  `\kappa = \max \{\rho_i(S \cup \{j\}) / \rho_i(S)\}`, proved to bound marginal ratios on any
  family of nonempty sets (including `L_{\nu, C}`) and to satisfy `\kappa \le 1` for `rankFn`.
* **Telescoping difference and curvature rank bound (eqs. `E:setdiff`, `E:rankineq`,
  `E:ranklower`)**: for `S \subseteq T` with `T \setminus S = \{j_1, \dots, j_r\}`,
  `\rho(T) - \rho(S) = \sum_{t=1}^r \rho_{j_t}(S \cup \{j_1, \dots, j_{t-1}\}) \le
  \sum_{t=1}^r \kappa^{t-1} \rho_{j_t}(S)`, giving `\rho(S) \ge 1 - \gamma \sum_{t=1}^r
  \kappa^{t-1}` when `\rho(T) = 1`.
* **Quality–effort trade-off (eq. `E:rank&nu` and `m(\nu) = C - r(\nu)`)**: exact equivalence
  between `1 - \gamma \sum_{t=0}^{C - m - 1} \kappa^t \ge \nu` and `m \ge C - r(\nu)`,
  sufficient seed size for guaranteed quality `\nu`, and the converse upper bound on guaranteed
  `\nu` given `m`.

All proofs rely solely on standard Lean axioms.
-/

public section

open Finset
open Cslib.Probability Cslib.Probability.MarkovChain
open scoped BigOperators

namespace Papers.arxiv_1401_6963

/-! ### 1. Marginal Rank Increase and Elemental Curvature (eqs. `E:rankincr`, `E:curvature`) -/

section MarginalAndCurvature

variable {V : Type*} [DecidableEq V]

/-- **Eq. (`E:rankincr`, Section 4)**: marginal increase `\rho_j(A) = \rho(A \cup \{j\}) - \rho(A)`
of a set function `\rho` upon adding element `j`. -/
def marginalRank (ρ : Finset V → ℝ) (j : V) (A : Finset V) : ℝ :=
  ρ (insert j A) - ρ A

/-- Formula for `marginalRank`. -/
theorem marginalRank_apply (ρ : Finset V → ℝ) (j : V) (A : Finset V) :
    marginalRank ρ j A = ρ (insert j A) - ρ A := by
  rfl

/-- A nonnegative real `\kappa` is an **elemental curvature bound** for `\rho` on a family `ℱ` if
`\rho_i(S \cup \{j\}) \le \kappa \cdot \rho_i(S)` for all `S ∈ ℱ` and distinct `i, j ∉ S`. -/
@[expose] def IsElementalCurvatureOn (ρ : Finset V → ℝ) (ℱ : Set (Finset V)) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∀ ⦃S : Finset V⦄, S ∈ ℱ → ∀ ⦃i j : V⦄, i ≠ j → i ∉ S → j ∉ S →
    marginalRank ρ i (insert j S) ≤ κ * marginalRank ρ i S

/-- Restricting the family shrinks the requirement of `IsElementalCurvatureOn`. -/
theorem IsElementalCurvatureOn.mono {ρ : Finset V → ℝ} {ℱ 𝒢 : Set (Finset V)} {κ : ℝ}
    (h : IsElementalCurvatureOn ρ 𝒢 κ) (hsub : ℱ ⊆ 𝒢) :
    IsElementalCurvatureOn ρ ℱ κ :=
  ⟨h.1, fun _ hS ↦ h.2 (hsub hS)⟩

/-- **Elemental curvature `\kappa` (eq. `E:curvature`, Section 4)**: maximum of
`\rho_i(S \cup \{j\}) / \rho_i(S)` over `S ∈ ℱ`, distinct `i, j ∉ S` with `\rho_i(S) > 0`
(and `0` if no such triple has positive denominator). -/
noncomputable def elementalCurvatureOn [Fintype V] (ρ : Finset V → ℝ)
    (ℱ : Finset (Finset V)) : ℝ :=
  let triples := (ℱ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t : Finset V × V × V ↦
    t.2.1 ≠ t.2.2 ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1 ∧ 0 < marginalRank ρ t.2.1 t.1
  if h : triples.Nonempty then
    max 0 (triples.sup' h fun t ↦
      marginalRank ρ t.2.1 (insert t.2.2 t.1) / marginalRank ρ t.2.1 t.1)
  else 0

/-- `elementalCurvatureOn` is always nonnegative. -/
theorem elementalCurvatureOn_nonneg [Fintype V] (ρ : Finset V → ℝ) (ℱ : Finset (Finset V)) :
    0 ≤ elementalCurvatureOn ρ ℱ := by
  unfold elementalCurvatureOn
  dsimp only
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

variable [Fintype V]

/-- Marginal rank increase of `rankFn` is nonnegative on nonempty subsets. -/
theorem marginalRank_rankFn_nonneg {P : MarkovChain V} (hP : IsIrreducible P) {C : ℕ}
    (hgap : fMin P C < fMax P C) {A : Finset V} (hA : A.Nonempty) (j : V) :
    0 ≤ marginalRank (rankFn P C) j A :=
  sub_nonneg.mpr (rankFn_mono_of_nonempty hP hgap hA (Finset.subset_insert j A))

/-- Diminishing returns (submodularity in marginal form): for nonempty `S` and `i, j ∉ S`,
`\rho_i(S \cup \{j\}) \le \rho_i(S)`. -/
theorem marginalRank_rankFn_insert_le {P : MarkovChain V} (hP : IsIrreducible P) {C : ℕ}
    (hgap : fMin P C < fMax P C) {S : Finset V} (hS : S.Nonempty) {i j : V} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∉ S) :
    marginalRank (rankFn P C) i (insert j S) ≤ marginalRank (rankFn P C) i S := by
  have hinter : insert i S ∩ insert j S = S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, rfl | hx'⟩
      · exact absurd rfl hij
      · exact hx'
      · exact hx
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  have hunion : insert i S ∪ insert j S = insert i (insert j S) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hsub := rankFn_submodular_of_inter_nonempty hP hgap (A := insert i S) (B := insert j S)
    (hinter.symm ▸ hS)
  rw [hunion, hinter] at hsub
  unfold marginalRank
  linarith

/-- Strict upper bound `\rho_j(S) < 1` whenever `\rho(S) > 0` and `|S \cup \{j\}| \le C`
(sharp condition for the remark in Section 4). -/
theorem marginalRank_rankFn_lt_one_of_pos (P : MarkovChain V) {C : ℕ}
    (hgap : fMin P C < fMax P C) {S : Finset V} (hpos : 0 < rankFn P C S) {j : V}
    (hcard : (insert j S).card ≤ C) :
    marginalRank (rankFn P C) j S < 1 := by
  have hle1 : rankFn P C (insert j S) ≤ 1 :=
    rankFn_le_one P hgap (mem_nonemptySubsetsLe.mpr ⟨Finset.insert_nonempty j S, hcard⟩)
  unfold marginalRank
  linarith

/-- For any family `ℱ` of nonempty subsets (such as `L_{\nu, C}`), `elementalCurvatureOn`
is a valid elemental curvature bound for `rankFn P C` on `ℱ`. -/
theorem isElementalCurvatureOn_rankFn {P : MarkovChain V} (hP : IsIrreducible P) {C : ℕ}
    (hgap : fMin P C < fMax P C) {ℱ : Finset (Finset V)} (hℱ : ∀ S ∈ ℱ, S.Nonempty) :
    IsElementalCurvatureOn (rankFn P C) (ℱ : Set (Finset V))
      (elementalCurvatureOn (rankFn P C) ℱ) := by
  refine ⟨elementalCurvatureOn_nonneg _ _, fun S hS i j hij hi hj ↦ ?_⟩
  have hSne : S.Nonempty := hℱ S hS
  have hm_nonneg : 0 ≤ marginalRank (rankFn P C) i S :=
    marginalRank_rankFn_nonneg hP hgap hSne i
  rcases hm_nonneg.eq_or_lt with hzero | hpos
  · have hle0 : marginalRank (rankFn P C) i (insert j S) ≤ 0 :=
      (marginalRank_rankFn_insert_le hP hgap hSne hij hi hj).trans_eq hzero.symm
    rw [← hzero, mul_zero]
    exact hle0
  · let triples := (ℱ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t : Finset V × V × V ↦
      t.2.1 ≠ t.2.2 ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1 ∧ 0 < marginalRank (rankFn P C) t.2.1 t.1
    have ht_mem : (S, (i, j)) ∈ triples := by
      simp [triples, Finset.mem_coe.mp hS, hij, hi, hj, hpos]
    have hne : triples.Nonempty := ⟨(S, (i, j)), ht_mem⟩
    have hdiv_le : marginalRank (rankFn P C) i (insert j S) / marginalRank (rankFn P C) i S ≤
        elementalCurvatureOn (rankFn P C) ℱ := by
      unfold elementalCurvatureOn
      dsimp only
      rw [dite_eq_left hne]
      exact (Finset.le_sup' (f := fun t : Finset V × V × V ↦
        marginalRank (rankFn P C) t.2.1 (insert t.2.2 t.1) / marginalRank (rankFn P C) t.2.1 t.1)
        ht_mem).trans (le_max_right _ _)
    exact (div_le_iff₀ hpos).mp hdiv_le

/-- By submodularity of `rankFn` on nonempty sets, its elemental curvature on any family `ℱ` of
nonempty sets is at most `1`. -/
theorem elementalCurvatureOn_rankFn_le_one {P : MarkovChain V} (hP : IsIrreducible P) {C : ℕ}
    (hgap : fMin P C < fMax P C) {ℱ : Finset (Finset V)} (hℱ : ∀ S ∈ ℱ, S.Nonempty) :
    elementalCurvatureOn (rankFn P C) ℱ ≤ 1 := by
  unfold elementalCurvatureOn
  dsimp only
  split_ifs with hne
  · refine max_le zero_le_one (Finset.sup'_le hne _ fun t ht ↦ ?_)
    have ht' := Finset.mem_filter.mp ht
    have hSmem : t.1 ∈ ℱ := (Finset.mem_product.mp ht'.1).1
    obtain ⟨hij, hi, hj, hpos⟩ := ht'.2
    exact (div_le_one hpos).mpr (marginalRank_rankFn_insert_le hP hgap (hℱ t.1 hSmem) hij hi hj)
  · exact zero_le_one

end MarginalAndCurvature

/-! ### 2. Telescoping Identity, Curvature Bound,
  and Rank Lower Bound (eqs. `E:setdiff`–`E:ranklower`) -/

section RankBounds

variable {V : Type*} [DecidableEq V]

/-- Partial union `S ∪ {e 0, …, e (k - 1)}` along an enumeration `e : Fin r ↪ V` of `T \ S`. -/
def prefixUnion (S : Finset V) {r : ℕ} (e : Fin r ↪ V) (k : ℕ) : Finset V :=
  S ∪ (Finset.univ.filter fun t : Fin r ↦ (t : ℕ) < k).map e

/-- Empty prefix union equals `S`. -/
@[simp]
theorem prefixUnion_zero (S : Finset V) {r : ℕ} (e : Fin r ↪ V) :
    prefixUnion S e 0 = S := by
  simp [prefixUnion]

/-- Full prefix union along an enumeration of `T \ S` equals `T`. -/
theorem prefixUnion_full {S T : Finset V} (hST : S ⊆ T) {r : ℕ} {e : Fin r ↪ V}
    (he : Finset.univ.map e = T \ S) :
    prefixUnion S e r = T := by
  have hfilt : (Finset.univ.filter fun t : Fin r ↦ (t : ℕ) < r) = Finset.univ := by
    ext t
    simp
  rw [prefixUnion, hfilt, he, Finset.union_sdiff_of_subset hST]

/-- One-step recursion for `prefixUnion`. -/
theorem prefixUnion_succ (S : Finset V) {r : ℕ} (e : Fin r ↪ V) {k : ℕ} (hk : k < r) :
    prefixUnion S e (k + 1) = insert (e ⟨k, hk⟩) (prefixUnion S e k) := by
  ext x
  simp only [prefixUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hxS | ⟨t, ht, rfl⟩)
    · exact Or.inr (Or.inl hxS)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · exact Or.inr (Or.inr ⟨t, hlt, rfl⟩)
      · left
        exact congrArg e (Fin.ext heq)
  · rintro (rfl | hxS | ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
    · exact Or.inl hxS
    · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, rfl⟩

/-- **Eq. (`E:setdiff`, Section 4)**: telescoping representation of `\rho(T) - \rho(S)` along any
enumeration `e : Fin r ↪ V` of `T \ S`. -/
theorem rank_sub_eq_sum_marginalRank (ρ : Finset V → ℝ) {S T : Finset V} (hST : S ⊆ T)
    {r : ℕ} {e : Fin r ↪ V} (he : Finset.univ.map e = T \ S) :
    ρ T - ρ S = ∑ t : Fin r, marginalRank ρ (e t) (prefixUnion S e t.1) := by
  suffices h : ∀ k, k ≤ r →
      ρ (prefixUnion S e k) - ρ S =
        ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ (t : ℕ) < k),
          marginalRank ρ (e t) (prefixUnion S e t.1) by
    have hfull := h r le_rfl
    have hfilt : (Finset.univ.filter fun t : Fin r ↦ (t : ℕ) < r) = Finset.univ := by
      ext t
      simp
    rw [prefixUnion_full hST he, hfilt] at hfull
    exact hfull
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hlt : k < r := Nat.lt_of_succ_le hk
    have hfilt_eq : Finset.univ.filter (fun t : Fin r ↦ (t : ℕ) < k + 1) =
        insert ⟨k, hlt⟩ (Finset.univ.filter fun t : Fin r ↦ (t : ℕ) < k) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hlt⟩ : Fin r) ∉ Finset.univ.filter (fun t : Fin r ↦ (t : ℕ) < k) := by
      simp
    rw [hfilt_eq, Finset.sum_insert hnot, ← ih (Nat.le_of_succ_le hk), prefixUnion_succ S e hlt]
    unfold marginalRank
    ring

private lemma marginalRank_prefixUnion_le {ρ : Finset V → ℝ} {S T : Finset V} (hST : S ⊆ T)
    {r : ℕ} {e : Fin r ↪ V} (he : Finset.univ.map e = T \ S) {κ : ℝ}
    (hcurv : IsElementalCurvatureOn ρ {X : Finset V | S ⊆ X ∧ X ⊂ T} κ)
    (t : Fin r) :
    ∀ k ≤ t.1, marginalRank ρ (e t) (prefixUnion S e k) ≤ κ ^ k * marginalRank ρ (e t) S := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk_lt_t : k < t.1 := Nat.lt_of_succ_le hk
    have hk_lt_r : k < r := lt_trans hk_lt_t t.2
    let u : Fin r := ⟨k, hk_lt_r⟩
    have htu : e t ≠ e u := fun h ↦ by
      have : t = u := e.injective h
      have : t.1 = k := congrArg Fin.val this
      omega
    have hmem_sdiff : ∀ s : Fin r, e s ∈ T \ S := fun s ↦ by
      rw [← he]
      exact Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩
    have het_notMem : e t ∉ prefixUnion S e k := by
      simp only [prefixUnion, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_exists, not_and]
      refine ⟨(Finset.mem_sdiff.mp (hmem_sdiff t)).2, fun s hs hst ↦ ?_⟩
      have : s = t := e.injective hst
      subst this
      omega
    have heu_notMem : e u ∉ prefixUnion S e k := by
      simp only [prefixUnion, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_exists, not_and]
      refine ⟨(Finset.mem_sdiff.mp (hmem_sdiff u)).2, fun s hs hsu ↦ ?_⟩
      have : s = u := e.injective hsu
      subst this
      simp [u] at hs
    have hX_sub_T : prefixUnion S e k ⊆ T := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxmap
      · exact hST hxS
      · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hxmap
        exact (Finset.mem_sdiff.mp (hmem_sdiff s)).1
    have hX_ssub_T : prefixUnion S e k ⊂ T :=
      Finset.ssubset_iff_of_subset hX_sub_T |>.mpr
        ⟨e t, (Finset.mem_sdiff.mp (hmem_sdiff t)).1, het_notMem⟩
    have hX_in : prefixUnion S e k ∈ {X : Finset V | S ⊆ X ∧ X ⊂ T} :=
      ⟨Finset.subset_union_left, hX_ssub_T⟩
    rw [prefixUnion_succ S e hk_lt_r]
    calc marginalRank ρ (e t) (insert (e u) (prefixUnion S e k))
        ≤ κ * marginalRank ρ (e t) (prefixUnion S e k) :=
          hcurv.2 hX_in htu het_notMem heu_notMem
      _ ≤ κ * (κ ^ k * marginalRank ρ (e t) S) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hcurv.1
      _ = κ ^ (k + 1) * marginalRank ρ (e t) S := by
          rw [pow_succ']
          ring

/-- **Eq. (`E:rankineq`, Section 4)**: elemental curvature upper bound
`\rho(T) - \rho(S) \le \sum_{t=1}^r \kappa^{t-1} \rho_{j_t}(S)`. -/
theorem rank_sub_le_sum_pow_mul_marginalRank {ρ : Finset V → ℝ} {S T : Finset V} (hST : S ⊆ T)
    {r : ℕ} {e : Fin r ↪ V} (he : Finset.univ.map e = T \ S) {κ : ℝ}
    (hcurv : IsElementalCurvatureOn ρ {X : Finset V | S ⊆ X ∧ X ⊂ T} κ) :
    ρ T - ρ S ≤ ∑ t : Fin r, κ ^ (t : ℕ) * marginalRank ρ (e t) S := by
  rw [rank_sub_eq_sum_marginalRank ρ hST he]
  exact Finset.sum_le_sum fun t _ ↦ marginalRank_prefixUnion_le hST he hcurv t t.1 le_rfl

/-- **Eq. (`E:rankineq`) specialized to `L_{\nu, C}`**: if `S ∈ L_{\nu, C}`, `S ⊆ T`, and
`|T| ≤ C`, then every intermediate set between `S` and `T` lies in `L_{\nu, C}`, so the
curvature bound holds with `κ = elementalCurvatureOn (rankFn P C) (nearOptimalClass P ν C)`. -/
theorem rankFn_sub_le_of_mem_nearOptimalClass [Fintype V] {P : MarkovChain V}
    (hP : IsIrreducible P) {ν : ℝ} {C : ℕ} (hgap : fMin P C < fMax P C) {S T : Finset V}
    (hS : S ∈ nearOptimalClass P ν C) (hST : S ⊆ T) (hTC : T.card ≤ C) {r : ℕ}
    {e : Fin r ↪ V} (he : Finset.univ.map e = T \ S) :
    rankFn P C T - rankFn P C S ≤
      ∑ t : Fin r, (elementalCurvatureOn (rankFn P C) (nearOptimalClass P ν C)) ^ (t : ℕ) *
        marginalRank (rankFn P C) (e t) S := by
  have hcurv_L := isElementalCurvatureOn_rankFn hP hgap (ℱ := nearOptimalClass P ν C)
    fun X hX ↦ (mem_nearOptimalClass.mp hX).1
  have hsub : {X : Finset V | S ⊆ X ∧ X ⊂ T} ⊆ (nearOptimalClass P ν C : Set (Finset V)) := by
    intro X ⟨hSX, hXT⟩
    exact superset_mem_nearOptimalClass hP hgap hS hSX
      ((Finset.card_le_card hXT.subset).trans hTC)
  exact rank_sub_le_sum_pow_mul_marginalRank hST he (hcurv_L.mono hsub)

/-- **Eq. (`E:ranklower`, Section 4)**: if `\rho(T) = 1`, `S ⊆ T`, `\rho` has elemental curvature
bound `\kappa` on intermediate sets, and `\rho_x(S) ≤ \gamma` for all `x ∈ T \ S`, then
`\rho(S) ≥ 1 - \gamma \sum_{t=0}^{|T \setminus S| - 1} \kappa^t`. -/
theorem rank_ge_one_sub_mul_geom_sum {ρ : Finset V → ℝ} {S T : Finset V} (hST : S ⊆ T)
    (hT : ρ T = 1) {κ γ : ℝ}
    (hcurv : IsElementalCurvatureOn ρ {X : Finset V | S ⊆ X ∧ X ⊂ T} κ)
    (hγ : ∀ x ∈ T \ S, marginalRank ρ x S ≤ γ) :
    1 - γ * ∑ t ∈ Finset.range (T \ S).card, κ ^ t ≤ ρ S := by
  let equiv := (T \ S).equivFin.symm
  let e : Fin (T \ S).card ↪ V :=
    ⟨fun i ↦ (equiv i).1, fun i j hij ↦ equiv.injective (Subtype.ext hij)⟩
  have he : Finset.univ.map e = T \ S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (equiv i).2
    · intro hx
      refine ⟨(T \ S).equivFin ⟨x, hx⟩, ?_⟩
      change (equiv ((T \ S).equivFin ⟨x, hx⟩)).1 = x
      simp [equiv]
  have hbound := rank_sub_le_sum_pow_mul_marginalRank hST he hcurv
  have hstep : ∑ t : Fin (T \ S).card, κ ^ (t : ℕ) * marginalRank ρ (e t) S ≤
      γ * ∑ t ∈ Finset.range (T \ S).card, κ ^ t := by
    calc ∑ t : Fin (T \ S).card, κ ^ (t : ℕ) * marginalRank ρ (e t) S
        ≤ ∑ t : Fin (T \ S).card, κ ^ (t : ℕ) * γ :=
          Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (hγ (e t) (equiv t).2) (pow_nonneg hcurv.1 _)
      _ = γ * ∑ t : Fin (T \ S).card, κ ^ (t : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
      _ = γ * ∑ t ∈ Finset.range (T \ S).card, κ ^ t := by
          rw [Fin.sum_univ_eq_sum_range]
  linarith

end RankBounds

/-! ### 3. Quality–Effort Trade-Off (eq. `E:rank&nu` and `m(\nu) = C - r(\nu)`) -/

section QualityTradeoff

/-- The guaranteed quality lower bound `1 - \gamma \sum_{t=0}^{r - 1} \kappa^t` on the left-hand
side of eq. (`E:rank&nu`). -/
def qualityLowerBound (γ κ : ℝ) (r : ℕ) : ℝ :=
  1 - γ * ∑ t ∈ Finset.range r, κ ^ t

/-- At gap `r = 0`, `qualityLowerBound γ κ 0 = 1`. -/
@[simp]
theorem qualityLowerBound_zero (γ κ : ℝ) : qualityLowerBound γ κ 0 = 1 := by
  simp [qualityLowerBound]

/-- `qualityLowerBound` is antitone in the gap `r` whenever `0 ≤ \gamma` and `0 ≤ \kappa`. -/
theorem qualityLowerBound_anti {γ κ : ℝ} (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    qualityLowerBound γ κ r₂ ≤ qualityLowerBound γ κ r₁ := by
  unfold qualityLowerBound
  have hsum : ∑ t ∈ Finset.range r₁, κ ^ t ≤ ∑ t ∈ Finset.range r₂, κ ^ t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun t _ _ ↦ pow_nonneg hκ t
  have hmul : γ * ∑ t ∈ Finset.range r₁, κ ^ t ≤ γ * ∑ t ∈ Finset.range r₂, κ ^ t :=
    mul_le_mul_of_nonneg_left hsum hγ
  linarith

/-- `r(\nu)` (Section 4): the largest integer `r \le C` such that
`1 - \gamma \sum_{t=0}^{r - 1} \kappa^t \ge \nu` (eq. `E:rank&nu`). -/
noncomputable def maxGapForQuality (C : ℕ) (γ κ ν : ℝ) : ℕ :=
  let s := (Finset.range (C + 1)).filter fun r ↦ ν ≤ qualityLowerBound γ κ r
  if h : s.Nonempty then s.max' h else 0

/-- `m(\nu) = C - r(\nu)` (Section 4): minimum seed-set cardinality required to guarantee quality
`\nu` via the curvature bound. -/
noncomputable def minSizeForQuality (C : ℕ) (γ κ ν : ℝ) : ℕ :=
  C - maxGapForQuality C γ κ ν

/-- `r(\nu) ≤ C`. -/
theorem maxGapForQuality_le (C : ℕ) (γ κ ν : ℝ) : maxGapForQuality C γ κ ν ≤ C := by
  unfold maxGapForQuality
  dsimp only
  split_ifs with hne
  · have hmem := Finset.max'_mem _ hne
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
  · exact Nat.zero_le C

/-- For `\nu ≤ 1`, `r(\nu)` satisfies eq. (`E:rank&nu`). -/
theorem qualityLowerBound_maxGapForQuality (C : ℕ) (γ κ : ℝ) {ν : ℝ} (hν : ν ≤ 1) :
    ν ≤ qualityLowerBound γ κ (maxGapForQuality C γ κ ν) := by
  let s := (Finset.range (C + 1)).filter fun r ↦ ν ≤ qualityLowerBound γ κ r
  have h0 : 0 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos C), by simpa using hν⟩
  have hne : s.Nonempty := ⟨0, h0⟩
  have hmem : s.max' hne ∈ s := Finset.max'_mem s hne
  simpa [maxGapForQuality, s, hne] using (Finset.mem_filter.mp hmem).2

/-- Exact characterization of `r(\nu)`: for `r ≤ C`, `r ≤ r(\nu)` if and only if
`1 - \gamma \sum_{t=0}^{r - 1} \kappa^t \ge \nu`. -/
theorem le_maxGapForQuality_iff {C r : ℕ} {γ κ ν : ℝ} (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hν : ν ≤ 1) (hrC : r ≤ C) :
    r ≤ maxGapForQuality C γ κ ν ↔ ν ≤ qualityLowerBound γ κ r := by
  constructor
  · intro hr
    exact (qualityLowerBound_maxGapForQuality C γ κ hν).trans (qualityLowerBound_anti hγ hκ hr)
  · intro hq
    let s := (Finset.range (C + 1)).filter fun j ↦ ν ≤ qualityLowerBound γ κ j
    have hr_mem : r ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrC), hq⟩
    have hne : s.Nonempty := ⟨r, hr_mem⟩
    simpa [maxGapForQuality, s, hne] using Finset.le_max' s r hr_mem

/-- **Quality-to-size trade-off equivalence (Section 4)**: for `m ≤ C`, `m ≥ m(\nu) = C - r(\nu)`
if and only if `1 - \gamma \sum_{t=0}^{C - m - 1} \kappa^t \ge \nu` (eq. `E:rank&nu`). -/
theorem minSizeForQuality_le_iff {C m : ℕ} {γ κ ν : ℝ} (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hν : ν ≤ 1) (hmC : m ≤ C) :
    minSizeForQuality C γ κ ν ≤ m ↔ ν ≤ qualityLowerBound γ κ (C - m) := by
  rw [minSizeForQuality, ← le_maxGapForQuality_iff hγ hκ hν (Nat.sub_le C m)]
  have hle := maxGapForQuality_le C γ κ ν
  omega

/-- **Sufficient seed size for quality `\nu` (Section 4)**: if `S ⊆ T` with `|T| = C`,
`\rho(T) = 1`, `\rho` has elemental curvature bound `\kappa`, marginal increments at `S` are at
most `\gamma`, and `|S| ≥ m(\nu) = C - r(\nu)`, then `\rho(S) ≥ \nu`. -/
theorem rank_ge_of_minSizeForQuality_le {V : Type*} [DecidableEq V] {ρ : Finset V → ℝ}
    {S T : Finset V} {C : ℕ} {γ κ ν : ℝ} (hST : S ⊆ T) (hTC : T.card = C) (hT : ρ T = 1)
    (hcurv : IsElementalCurvatureOn ρ {X : Finset V | S ⊆ X ∧ X ⊂ T} κ)
    (hγ0 : 0 ≤ γ) (hγ : ∀ x ∈ T \ S, marginalRank ρ x S ≤ γ) (hν : ν ≤ 1)
    (hm : minSizeForQuality C γ κ ν ≤ S.card) :
    ν ≤ ρ S := by
  have hSC : S.card ≤ C := hTC ▸ Finset.card_le_card hST
  have hq : ν ≤ qualityLowerBound γ κ (C - S.card) :=
    (minSizeForQuality_le_iff hγ0 hcurv.1 hν hSC).mp hm
  have hcard_sdiff : (T \ S).card = C - S.card := by
    rw [Finset.card_sdiff_of_subset hST, hTC]
  have hlow := rank_ge_one_sub_mul_geom_sum hST hT hcurv hγ
  rw [hcard_sdiff] at hlow
  exact hq.trans hlow

/-- **Converse effort-to-quality trade-off (Section 4)**: given seed size `m ≤ C` and gap
`r = C - m`, `qualityLowerBound γ κ (C - m)` is the maximum value of `\nu` satisfying eq.
(`E:rank&nu`), and every `\nu` guaranteed by eq. (`E:rank&nu`) is bounded above by it. -/
theorem isGreatest_guaranteedQuality (C m : ℕ) (γ κ : ℝ) :
    IsGreatest {ν : ℝ | ν ≤ qualityLowerBound γ κ (C - m)} (qualityLowerBound γ κ (C - m)) := by
  refine ⟨?_, fun _ hν ↦ hν⟩
  simp

end QualityTradeoff

end Papers.arxiv_1401_6963
