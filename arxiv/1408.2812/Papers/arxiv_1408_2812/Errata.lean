module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wrochna, "Homomorphism
   Reconfiguration via Homotopy", arXiv:1408.2812 (v2), https://arxiv.org/abs/1408.2812, DOI:
   https://doi.org/10.1137/17m1122578. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Groupoid
public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.PrimitiveRoot
public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Conjugacy
public import Papers.arxiv_1408_2812.Defs

import Mathlib.Tactic.FinCases

/-!
# Primitive Roots in the Footnote 1 Looped-Target Extension (`arXiv:1408.2812v2`)

Analyzes the max-exponent primitive-root definition in Section 7 (`homoReconf.tex:698–707`,
Fact 7.3) in both the loopless standing setting (`homoReconf.tex:170`) and the Footnote 1
loops-allowed generalization (`homoReconf.tex:134`).

In the loopless setting of Section 2 (`homoReconf.tex:170`), every nontrivial closed reduced walk
has reduced core of length at least `2`, so the max-exponent definition `HasPaperMaxExponentRoot`
coincides verbatim with minimal-length `LoopGraph.IsPrimitiveRoot`
(`hasPaperMaxExponentRoot_iff_isPrimitiveRoot_of_two_le_core`). In the Footnote 1 loops-allowed
generalization (`LoopGraph` with `HasMonochromaticNeighborhood`), order-`2` torsion elements with
core length `1` satisfy `C ^ (2 * k + 1) = C` and admit no maximum natural exponent (witnessed on
`K_3 → K_2^∘`), whereas `LoopGraph.IsPrimitiveRoot` restores existence, uniqueness, and Fact 7.3
uniformly across all `LoopGraph`s.

## Main declarations

- `IsPaperMaxExponent`, `HasPaperMaxExponentRoot`, `hasPaperMaxExponentRoot_iff_pos_forall`,
  `pow_odd_eq_self_of_sq_eq_one`, `not_isPaperMaxExponent_of_sq_eq_one`,
  `not_hasPaperMaxExponentRoot_of_core_length_one` (in `Papers.arxiv_1408_2812`).
- `errataTriangleWalk`, `errataConstZeroHom`, `errataSurjHom`, `errata_standing_hypotheses`,
  `errataConstImage`, `no_paperMaxExponent_k2OneLoop`, `primitiveRoot_errataConstImage`,
  `errataSurjImage`, `no_paperMaxExponent_errataSurjImage`, `primitiveRoot_errataSurjImage`.
- `hasPaperMaxExponentRoot_iff_isPrimitiveRoot_of_two_le_core`,
  `repaired_primitiveRoot_characterization`, `fact_commuteRoot_repaired`,
  `fact_commuteRoot_of_isPrimitiveRoot`, `pi1_k2OneLoop_zero_cases`,
  `pi1_k2OneLoop_one_cases`, `commute_k2OneLoop_witness`.

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812v2`, March 2017):
  Footnote 1 (line 134, loops-allowed MNP generalization), Section 2 (line 170, loopless standing
  hypotheses), Section 7 (line 698, max-exponent primitive root; lines 702–707, Fact 7.3,
  `\label{fact:commuteRoot}`).
-/

public section

namespace Papers.arxiv_1408_2812

open PaperLib SimpleGraph LoopGraph

section MaxExponentDefinition

variable {V : Type*} {H : LoopGraph V} {v : V}

/-- Literal exponent-maximizing root relation (`homoReconf.tex:698`): `C = R ^ n` and every
representation `C = R' ^ m` satisfies `m ≤ n`. -/
def IsPaperMaxExponent (C : Pi1 H v) (n : ℕ) (R : Pi1 H v) : Prop :=
  C = R ^ n ∧ ∀ (R' : Pi1 H v) (m : ℕ), C = R' ^ m → m ≤ n

theorem isPaperMaxExponent_def (C : Pi1 H v) (n : ℕ) (R : Pi1 H v) : IsPaperMaxExponent C n R =
    (C = R ^ n ∧ ∀ (R' : Pi1 H v) (m : ℕ), C = R' ^ m → m ≤ n) := by rfl

@[simp, grind =] theorem isPaperMaxExponent_iff {C : Pi1 H v} {n : ℕ} {R : Pi1 H v} :
    IsPaperMaxExponent C n R ↔
      C = R ^ n ∧ ∀ (R' : Pi1 H v) (m : ℕ), C = R' ^ m → m ≤ n := by rfl

/-- Naive exponent-maximizing primitive-root predicate (`homoReconf.tex:698`): some `n : ℕ`
witnesses `IsPaperMaxExponent C n R`. -/
def HasPaperMaxExponentRoot (C R : Pi1 H v) : Prop := ∃ n : ℕ, IsPaperMaxExponent C n R

theorem hasPaperMaxExponentRoot_def (C R : Pi1 H v) :
    HasPaperMaxExponentRoot C R = ∃ n : ℕ, IsPaperMaxExponent C n R := by rfl

@[simp, grind =] theorem hasPaperMaxExponentRoot_iff {C R : Pi1 H v} :
    HasPaperMaxExponentRoot C R ↔
      ∃ n : ℕ, C = R ^ n ∧ ∀ (R' : Pi1 H v) (m : ℕ), C = R' ^ m → m ≤ n := by rfl

/-- Any element admitting a max-exponent root is nontrivial. -/
theorem IsPaperMaxExponent.ne_one {C R : Pi1 H v} {n : ℕ} (h : IsPaperMaxExponent C n R) :
    C ≠ 1 := by rintro rfl; have := h.2 1 (n + 1) (by simp); omega

/-- Any maximizing exponent witnessing `IsPaperMaxExponent C n R` is at least `1`. -/
theorem IsPaperMaxExponent.one_le {C R : Pi1 H v} {n : ℕ} (h : IsPaperMaxExponent C n R) :
    1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ h.ne_one (by simpa [hn0] using h.1)

/-- Equivalence between `HasPaperMaxExponentRoot C R` and the positive-exponent form requiring
`1 ≤ n` and `1 ≤ m` across all decompositions `C = R ^ n`. -/
theorem hasPaperMaxExponentRoot_iff_pos_forall {C R : Pi1 H v} : HasPaperMaxExponentRoot C R ↔
    (∃ n : ℕ, 1 ≤ n ∧ C = R ^ n) ∧
      ∀ (R' : Pi1 H v) (m : ℕ), 1 ≤ m → C = R' ^ m → ∀ n : ℕ, C = R ^ n → m ≤ n := by
  constructor
  · rintro ⟨n, hn⟩; refine ⟨⟨n, hn.one_le, hn.1⟩, fun R' m _ hR'm n' hRn' ↦ ?_⟩
    by_cases hne : n' = n
    · subst hne; exact hn.2 R' m hR'm
    · have hle : n' ≤ n := hn.2 R n' hRn'
      have hmul : R ^ n' * 1 = R ^ n' * R ^ (n - n') := by
        rw [mul_one, ← pow_add, show n' + (n - n') = n by omega, ← hn.1, hRn']
      have := hn.2 R (n + (n - n'))
        (by rw [pow_add, (mul_left_cancel hmul).symm, mul_one, ← hn.1]); omega
  · rintro ⟨⟨n, _, hRn⟩, hmax⟩
    have hC : C ≠ 1 := by rintro rfl; have := hmax 1 (n + 1) (by omega) (by simp) n hRn; omega
    refine ⟨n, hRn, fun R' m hR'm ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm <;>
      [exact (hC (by simpa using hR'm)).elim; exact hmax R' m hm hR'm n hRn]

/-- Every odd natural power of an element satisfying `C * C = 1` equals `C`. -/
theorem pow_odd_eq_self_of_sq_eq_one {C : Pi1 H v} (hsq : C * C = 1) :
    ∀ k : ℕ, C ^ (2 * k + 1) = C
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add,
      pow_odd_eq_self_of_sq_eq_one hsq k, sq, hsq, mul_one]

/-- No element satisfying `C * C = 1` admits a max-exponent root `(n, R)`. -/
theorem not_isPaperMaxExponent_of_sq_eq_one {C : Pi1 H v} (hsq : C * C = 1) (n : ℕ)
    (R : Pi1 H v) : ¬IsPaperMaxExponent C n R := fun hmax ↦ by
  have := hmax.2 C (2 * n + 1) (pow_odd_eq_self_of_sq_eq_one hsq n).symm; omega

/-- No element satisfying `C * C = 1` satisfies `HasPaperMaxExponentRoot C R`. -/
theorem not_hasPaperMaxExponentRoot_of_sq_eq_one {C : Pi1 H v} (hsq : C * C = 1) (R : Pi1 H v) :
    ¬HasPaperMaxExponentRoot C R := fun ⟨n, hn⟩ ↦ not_isPaperMaxExponent_of_sq_eq_one hsq n R hn

/-- Any element with reduced core length `1` satisfies `C * C = 1` and admits no max-exponent
root. -/
theorem not_hasPaperMaxExponentRoot_of_core_length_one {C : Pi1 H v}
    (h1 : (C.walk.reducedCore C.isReduced).length = 1) : C * C = 1 ∧
      (∀ n R, ¬IsPaperMaxExponent C n R) ∧ ∀ R, ¬HasPaperMaxExponentRoot C R :=
  have hsq : C * C = 1 := by
    rw [← sq]; simpa using Pi1.pow_eq_one_or_self_of_core_length_one h1 2
  ⟨hsq, not_isPaperMaxExponent_of_sq_eq_one hsq, not_hasPaperMaxExponentRoot_of_sq_eq_one hsq⟩

end MaxExponentDefinition

section IntendedDomainCounterexample

private lemma k2OneLoop_adj_iff (a b : Fin 2) : k2OneLoop.Adj a b ↔ a = 0 ∨ b = 0 := Iff.rfl
private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma core_len_one_of_loop_decomp {v y : Fin 2} (C : Pi1 k2OneLoop v)
    {s : k2OneLoop.Walk v y} {h : k2OneLoop.Adj y y}
    (hde : C.walk = s.append ((LoopGraph.Walk.cons h .nil).append s.reverse)) :
    (C.walk.reducedCore C.isReduced).length = 1 :=
  (congrArg (fun d : Σ w, k2OneLoop.Walk v w × k2OneLoop.Walk w w ↦ d.2.2.length)
    (LoopGraph.Walk.reducedCore_decomp_unique C.isReduced
      ⟨LoopGraph.Walk.isReduced_cons_nil h, Or.inl (by simp)⟩ hde)).symm

/-- The oriented `3`-cycle `0 → 1 → 2 → 0` in `⊤ : SimpleGraph (Fin 3)`. -/
def errataTriangleWalk : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 0) (by decide) .nil))

/-- Constant homomorphism `toLoopHom (⊤ : SimpleGraph (Fin 3)) k2OneLoop` to `0`. -/
@[expose] def errataConstZeroHom : toLoopHom (⊤ : SimpleGraph (Fin 3)) k2OneLoop :=
  ⟨fun _ ↦ 0, fun _ _ _ ↦ Or.inl rfl⟩

@[simp, grind =] theorem errataConstZeroHom_apply (v : Fin 3) :
    errataConstZeroHom v = 0 := by rfl

/-- Surjective homomorphism `toLoopHom (⊤ : SimpleGraph (Fin 3)) k2OneLoop`
(`0 ↦ 1`, `1,2 ↦ 0`). -/
@[expose] def errataSurjHom : toLoopHom (⊤ : SimpleGraph (Fin 3)) k2OneLoop where
  toFun v := if v = 0 then 1 else 0
  map_rel' {u v} huv := by
    have hne : u ≠ v := (toLoopGraph_adj (⊤ : SimpleGraph (Fin 3)) u v).mp huv
    rw [k2OneLoop_adj_iff]; fin_cases u <;> fin_cases v <;> simp_all

@[simp, grind =] theorem errataSurjHom_apply (v : Fin 3) :
    errataSurjHom v = if v = 0 then 1 else 0 := by rfl

/-- Positive witness: `completeThree` is connected, non-bipartite, and satisfies MNP. -/
theorem completeThree_witness :
    completeThree.Connected ∧ ¬completeThree.IsBipartite ∧
      completeThree.HasMonochromaticNeighborhood := by
  refine ⟨⟨⟨0⟩, fun u v ↦ ?_⟩, ?_, ?_⟩
  · by_cases huv : u = v
    · subst huv; exact ⟨.nil⟩
    · exact ⟨.cons huv .nil⟩
  · rw [isBipartite_iff_forall_closed_even]; push Not
    have h01 : completeThree.Adj 0 1 := show (0 : Fin 3) ≠ 1 by decide
    have h12 : completeThree.Adj 1 2 := show (1 : Fin 3) ≠ 2 by decide
    have h20 : completeThree.Adj 2 0 := show (2 : Fin 3) ≠ 0 by decide
    have hodd : Odd (LoopGraph.Walk.cons h01 (.cons h12 (.cons h20 .nil))).length := by
      rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons,
        LoopGraph.Walk.length_nil]
      decide
    exact ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), hodd⟩
  · rw [hasMonochromaticNeighborhood_iff]; intro a b c d hab hac hbc had hbd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all [completeThree, LoopGraph.Adj, SimpleGraph.toLoopGraph]

/-- Positive MNP witness with self-loop: `k2OneLoop` is connected, not loopless, non-bipartite,
and satisfies MNP. -/
theorem k2OneLoop_witness :
    k2OneLoop.Connected ∧ ¬k2OneLoop.IsLoopless ∧ ¬k2OneLoop.IsBipartite ∧
      k2OneLoop.HasMonochromaticNeighborhood := by
  refine ⟨⟨⟨0⟩, fun u v ↦ ?_⟩, fun hl ↦ hl 0 (Or.inl rfl), ?_, ?_⟩
  · fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨.cons (Or.inl rfl) .nil⟩
    · exact ⟨.cons (Or.inr rfl) .nil⟩
    · exact ⟨.cons (Or.inr rfl) (.cons (Or.inl rfl) .nil)⟩
  · intro hb; exact hb.isLoopless 0 (Or.inl rfl)
  · rw [hasMonochromaticNeighborhood_iff]; intro a b c d hab hac hbc had hbd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all [k2OneLoop, LoopGraph.Adj]

/-- Every standing hypothesis of the Footnote 1 looped-target extension (`homoReconf.tex:134, 170`)
holds for `G := (⊤ : SimpleGraph (Fin 3))` and `H := k2OneLoop`, plus `Surjective errataSurjHom`. -/
theorem errata_standing_hypotheses :
    let G : SimpleGraph (Fin 3) := ⊤
    Finite (Fin 3) ∧ Finite (Fin 2) ∧ G.Connected ∧ (∀ v : Fin 3, ¬G.Adj v v) ∧
      (toLoopGraph G).IsLoopless ∧ (∃ u v : Fin 3, G.Adj u v) ∧ ¬(toLoopGraph G).IsBipartite ∧
      k2OneLoop.Connected ∧ k2OneLoop.HasEdge ∧ k2OneLoop.HasMonochromaticNeighborhood ∧
      ¬k2OneLoop.IsLoopless ∧ Function.Surjective errataSurjHom :=
  ⟨inferInstance, inferInstance, SimpleGraph.connected_toLoopGraph_iff.mp completeThree_witness.1,
    fun v ↦ (⊤ : SimpleGraph (Fin 3)).loopless.irrefl v,
    toLoopGraph_isLoopless (⊤ : SimpleGraph (Fin 3)), ⟨0, 1, by decide⟩,
    completeThree_witness.2.1, k2OneLoop_witness.1, ⟨0, 1, Or.inl rfl⟩,
    k2OneLoop_witness.2.2.2, k2OneLoop_witness.2.1,
    fun y ↦ by rcases fin2_cases y with rfl | rfl <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]⟩

/-- Reduced image of `errataTriangleWalk` under `errataConstZeroHom` in `Pi1 k2OneLoop 0`. -/
noncomputable def errataConstImage : Pi1 k2OneLoop 0 :=
  ReducedWalk.ofWalk (u := 0) (v := 0) (mapWalk errataConstZeroHom errataTriangleWalk)

theorem errataConstImage_def : errataConstImage =
    ReducedWalk.ofWalk (u := 0) (v := 0) (mapWalk errataConstZeroHom errataTriangleWalk) := by rfl

/-- `errataConstImage` reduces to the single self-loop `0 → 0` in `Pi1 k2OneLoop 0`. -/
theorem errataConstImage_eq_singleLoop (h00 : k2OneLoop.Adj 0 0) :
    errataConstImage = ReducedWalk.singleLoop h00 := by
  apply ReducedWalk.ext
  have hw : errataConstImage.walk = (mapWalk errataConstZeroHom errataTriangleWalk).reduce :=
    ReducedWalk.walk_ofWalk _
  rw [hw, errataTriangleWalk, mapWalk_cons, mapWalk_cons, mapWalk_cons, mapWalk_nil]
  change (LoopGraph.Walk.cons h00 (.cons h00 (.cons h00 .nil))).reduce = _
  rw [ReducedWalk.walk_singleLoop, LoopGraph.Walk.reduce_cons_cancel h00 (.cons h00 .nil),
    LoopGraph.Walk.reduce_cons_nil]

/-- `errataConstImage` is nontrivial and squares to `1`. -/
theorem errataConstImage_ne_one_and_sq :
    errataConstImage ≠ 1 ∧ errataConstImage * errataConstImage = 1 := by
  have h00 : k2OneLoop.Adj 0 0 := Or.inl rfl
  rw [errataConstImage_eq_singleLoop h00]
  exact ⟨ReducedWalk.singleLoop_ne_one h00, ReducedWalk.singleLoop_mul_self h00⟩

/-- Torsion obstruction to the max-exponent primitive-root definition (`homoReconf.tex:698`) in the
Footnote 1 looped-target extension for `errataConstImage`. -/
theorem no_paperMaxExponent_k2OneLoop :
    (∀ k : ℕ, errataConstImage ^ (2 * k + 1) = errataConstImage) ∧
      (∀ (n : ℕ) (R : Pi1 k2OneLoop 0), ¬IsPaperMaxExponent errataConstImage n R) ∧
      (∀ R : Pi1 k2OneLoop 0, ¬HasPaperMaxExponentRoot errataConstImage R) :=
  have hsq := errataConstImage_ne_one_and_sq.2
  ⟨pow_odd_eq_self_of_sq_eq_one hsq, not_isPaperMaxExponent_of_sq_eq_one hsq,
    not_hasPaperMaxExponentRoot_of_sq_eq_one hsq⟩

/-- Under `LoopGraph.IsPrimitiveRoot`, `errataConstImage` has unique primitive root itself. -/
theorem primitiveRoot_errataConstImage :
    (∃! R : Pi1 k2OneLoop 0, IsPrimitiveRoot errataConstImage R) ∧
      primitiveRoot errataConstImage = errataConstImage ∧
      errataConstImage = primitiveRoot errataConstImage ^ 1 ∧
      errataConstImage * errataConstImage = 1 := by
  obtain ⟨hne, hsq⟩ := errataConstImage_ne_one_and_sq; have h00 : k2OneLoop.Adj 0 0 := Or.inl rfl
  have hprim := primitiveRoot_eq_self_of_core_length_one hne
    (core_len_one_of_loop_decomp errataConstImage (s := .nil) (h := h00)
      (by rw [errataConstImage_eq_singleLoop h00, ReducedWalk.walk_singleLoop]; rfl))
  exact ⟨existsUnique_primitiveRoot hne, hprim, by rw [hprim, pow_one], hsq⟩

/-- Reduced image of `errataTriangleWalk` under `errataSurjHom` in `Pi1 k2OneLoop 1`. -/
noncomputable def errataSurjImage : Pi1 k2OneLoop 1 :=
  ReducedWalk.ofWalk (u := 1) (v := 1) (mapWalk errataSurjHom errataTriangleWalk)

theorem errataSurjImage_def : errataSurjImage =
    ReducedWalk.ofWalk (u := 1) (v := 1) (mapWalk errataSurjHom errataTriangleWalk) := by rfl

private lemma errataSurjImage_walk_eq (h10 : k2OneLoop.Adj 1 0) (h00 : k2OneLoop.Adj 0 0)
    (h01 : k2OneLoop.Adj 0 1) :
    errataSurjImage.walk = .cons h10 (.cons h00 (.cons h01 .nil)) := by
  have hred : (mapWalk errataSurjHom errataTriangleWalk).IsReduced := by
    rw [errataTriangleWalk, mapWalk_cons, mapWalk_cons, mapWalk_cons, mapWalk_nil]
    change (LoopGraph.Walk.cons h10 (.cons h00 (.cons h01 .nil))).IsReduced
    exact (LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
      (LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
        LoopGraph.Walk.isReduced_cons_nil _⟩⟩
  rw [show errataSurjImage.walk = _ from (ReducedWalk.walk_ofWalk _).trans
      (LoopGraph.Walk.reduce_eq_self_of_isReduced hred),
    errataTriangleWalk, mapWalk_cons, mapWalk_cons, mapWalk_cons, mapWalk_nil]; rfl

/-- `errataSurjImage` equals the reduced length-`3`, non-cyclically-reduced walk
`(1 → 0) ‖ (0 → 0) ‖ (0 → 1)` with core length `1` and order `2`. -/
theorem errataSurjImage_props :
    (mapWalk errataSurjHom errataTriangleWalk).IsReduced ∧
      errataSurjImage.walk = mapWalk errataSurjHom errataTriangleWalk ∧
      errataSurjImage.walk.length = 3 ∧ errataSurjImage ≠ 1 ∧
      ¬errataSurjImage.walk.IsCyclicallyReduced ∧
      (errataSurjImage.walk.reducedCore errataSurjImage.isReduced).length = 1 ∧
      errataSurjImage * errataSurjImage = 1 := by
  have h10 : k2OneLoop.Adj 1 0 := Or.inr rfl
  have hwalk_eq := errataSurjImage_walk_eq h10 (Or.inl rfl) (Or.inl rfl)
  have hred : (mapWalk errataSurjHom errataTriangleWalk).IsReduced := by
    rw [errataTriangleWalk, mapWalk_cons, mapWalk_cons, mapWalk_cons, mapWalk_nil]
    exact hwalk_eq ▸ errataSurjImage.isReduced
  have hlen : errataSurjImage.walk.length = 3 := by rw [hwalk_eq]; rfl
  have hne : errataSurjImage ≠ 1 := fun h1 ↦ by
    have := congrArg (fun x : Pi1 k2OneLoop 1 ↦ x.walk.length) h1; simp [hlen] at this
  have hncr : ¬errataSurjImage.walk.IsCyclicallyReduced := by
    rw [LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le]
    rintro ⟨_, hnil | ⟨_, hne_ends⟩⟩
    · simp [hnil] at hlen
    · exact hne_ends (by rw [hwalk_eq]; rfl)
  have hcore := core_len_one_of_loop_decomp errataSurjImage (s := .cons h10 .nil)
    (h := Or.inl rfl) (by rw [hwalk_eq]; rfl)
  exact ⟨hred, (ReducedWalk.walk_ofWalk _).trans
    (LoopGraph.Walk.reduce_eq_self_of_isReduced hred), hlen, hne, hncr, hcore,
    (not_hasPaperMaxExponentRoot_of_core_length_one hcore).1⟩

/-- Torsion obstruction to the max-exponent primitive-root definition (`homoReconf.tex:698`) in the
Footnote 1 looped-target extension for the non-cyclically-reduced surjective image
`errataSurjImage`. -/
theorem no_paperMaxExponent_errataSurjImage :
    (∀ k : ℕ, errataSurjImage ^ (2 * k + 1) = errataSurjImage) ∧
      (∀ (n : ℕ) (R : Pi1 k2OneLoop 1), ¬IsPaperMaxExponent errataSurjImage n R) ∧
      (∀ R : Pi1 k2OneLoop 1, ¬HasPaperMaxExponentRoot errataSurjImage R) :=
  have hsq := errataSurjImage_props.2.2.2.2.2.2
  ⟨pow_odd_eq_self_of_sq_eq_one hsq, not_isPaperMaxExponent_of_sq_eq_one hsq,
    not_hasPaperMaxExponentRoot_of_sq_eq_one hsq⟩

/-- Under `LoopGraph.IsPrimitiveRoot`, `errataSurjImage` has unique primitive root itself. -/
theorem primitiveRoot_errataSurjImage :
    (∃! R : Pi1 k2OneLoop 1, IsPrimitiveRoot errataSurjImage R) ∧
      primitiveRoot errataSurjImage = errataSurjImage ∧
      errataSurjImage = primitiveRoot errataSurjImage ^ 1 ∧
      errataSurjImage * errataSurjImage = 1 := by
  obtain ⟨_, _, _, hne, _, hcore, hsq⟩ := errataSurjImage_props
  have hprim := primitiveRoot_eq_self_of_core_length_one hne hcore
  exact ⟨existsUnique_primitiveRoot hne, hprim, by rw [hprim, pow_one], hsq⟩

end IntendedDomainCounterexample

section RepairedPrimitiveRoot

variable {V : Type*} {H : LoopGraph V} {v : V}

private lemma ne_one_of_two_le_core_len {C : Pi1 H v}
    (h2 : 2 ≤ (C.walk.reducedCore C.isReduced).length) : C ≠ 1 := by
  rintro rfl; have h := congrArg LoopGraph.Walk.length
    (LoopGraph.Walk.eq_reducedCore_decomp (1 : Pi1 H v).isReduced); simp at h; omega

private lemma pow_inj_of_two_le_core {R : Pi1 H v}
    (h2 : 2 ≤ (R.walk.reducedCore R.isReduced).length) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (heq : R ^ a = R ^ b) : a = b := by
  have h := congrArg (fun x : Pi1 H v ↦ x.walk.length) heq
  rw [LoopGraph.Walk.pow_walk_of_two_le_core h2 ha,
    LoopGraph.Walk.pow_walk_of_two_le_core h2 hb] at h
  simp only [LoopGraph.Walk.length_append, LoopGraph.Walk.length_pow,
    LoopGraph.Walk.length_reverse] at h
  have hmul : a * (R.walk.reducedCore R.isReduced).length =
      b * (R.walk.reducedCore R.isReduced).length := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- Whenever the reduced core of `C` has length at least `2`, `HasPaperMaxExponentRoot`
coincides with `LoopGraph.IsPrimitiveRoot`. -/
theorem hasPaperMaxExponentRoot_iff_isPrimitiveRoot_of_two_le_core {C R : Pi1 H v}
    (h2 : 2 ≤ (C.walk.reducedCore C.isReduced).length) :
    HasPaperMaxExponentRoot C R ↔ IsPrimitiveRoot C R := by
  have hC : C ≠ 1 := ne_one_of_two_le_core_len h2
  obtain ⟨k₀, hk₀, hC_pow⟩ := exists_pow_primitiveRoot hC
  have hmax_R₀ : IsPaperMaxExponent C k₀ (primitiveRoot C) := by
    refine ⟨hC_pow, fun R' m hR'm ↦ ?_⟩
    have hm : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ hC (by simpa [hm0] using hR'm)
    obtain ⟨t, ht, hR'⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq hC hm hR'm
    rw [pow_inj_of_two_le_core (core_two_le_primitiveRoot h2) hk₀ (Nat.mul_pos ht hm)
      ((hC_pow.symm.trans hR'm).trans (by rw [hR', pow_mul]))]
    exact Nat.le_mul_of_pos_left m ht
  constructor
  · rintro ⟨n, hn⟩; obtain ⟨t, ht, hR⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq hC hn.one_le hn.1
    have hle := hn.2 (primitiveRoot C) (t * n) (hn.1.trans (by rw [hR, pow_mul]))
    have hn1 := hn.one_le; have ht1 : t = 1 := by nlinarith
    rw [hR, ht1, pow_one]; exact isPrimitiveRoot_primitiveRoot hC
  · intro hR; rw [hR.eq hC]; exact ⟨k₀, hmax_R₀⟩

/-- Repaired primitive-root characterization for nontrivial `C : Pi1 H v`, splitting into
length-`1` order-`2` torsion cores and length-`≥ 2` max-exponent cores. -/
theorem repaired_primitiveRoot_characterization {C : Pi1 H v} (hC : C ≠ 1) :
    (∃! R : Pi1 H v, IsPrimitiveRoot C R) ∧ (∃ k : ℕ, 1 ≤ k ∧ C = primitiveRoot C ^ k) ∧
      (((C.walk.reducedCore C.isReduced).length = 1 ∧
          primitiveRoot C = C ∧ C * C = 1 ∧ ∀ R, ¬HasPaperMaxExponentRoot C R) ∨
        (2 ≤ (C.walk.reducedCore C.isReduced).length ∧
          HasPaperMaxExponentRoot C (primitiveRoot C))) := by
  refine ⟨existsUnique_primitiveRoot hC, exists_pow_primitiveRoot hC, ?_⟩
  rcases LoopGraph.Walk.core_length_one_or_two_le hC with h1 | h2
  · have hnot := not_hasPaperMaxExponentRoot_of_core_length_one h1
    exact Or.inl ⟨h1, primitiveRoot_eq_self_of_core_length_one hC h1, hnot.1, hnot.2.2⟩
  · exact Or.inr ⟨h2, (hasPaperMaxExponentRoot_iff_isPrimitiveRoot_of_two_le_core h2).mpr
      (isPrimitiveRoot_primitiveRoot hC)⟩

/-- Minimal-length commutation criterion (Fact 7.3, `homoReconf.tex:702–707`,
`\label{fact:commuteRoot}`): two closed reduced walks commute iff one is trivial or their
minimal-length primitive roots coincide up to inversion. -/
theorem fact_commuteRoot_repaired (C₁ C₂ : Pi1 H v) :
    C₁ * C₂ = C₂ * C₁ ↔ C₁ = 1 ∨ C₂ = 1 ∨ primitiveRoot C₁ = primitiveRoot C₂ ∨
      primitiveRoot C₁ = (primitiveRoot C₂)⁻¹ ∨ primitiveRoot C₂ = (primitiveRoot C₁)⁻¹ := by
  rw [Pi1.commute_iff]; refine ⟨by rintro (h | h | h | h) <;> tauto, ?_⟩
  rintro (h | h | h | h | h) <;> first | tauto |
    exact Or.inr (Or.inr (Or.inr (inv_eq_iff_eq_inv.mp h.symm)))

/-- Commutation criterion phrased directly via `IsPrimitiveRoot` witnesses for nontrivial
elements `C₁, C₂ : Pi1 H v`. -/
theorem fact_commuteRoot_of_isPrimitiveRoot {C₁ C₂ R₁ R₂ : Pi1 H v} (hC₁ : C₁ ≠ 1) (hC₂ : C₂ ≠ 1)
    (hR₁ : IsPrimitiveRoot C₁ R₁) (hR₂ : IsPrimitiveRoot C₂ R₂) :
    C₁ * C₂ = C₂ * C₁ ↔ R₁ = R₂ ∨ R₁ = R₂⁻¹ ∨ R₂ = R₁⁻¹ := by
  rw [fact_commuteRoot_repaired, hR₁.eq hC₁, hR₂.eq hC₂]; simp [hC₁, hC₂]

end RepairedPrimitiveRoot

section CommutationWitness

private lemma k2OneLoop_adj_one_eq {x : Fin 2} (h : k2OneLoop.Adj 1 x) : x = 0 := by
  rw [k2OneLoop_adj_iff] at h; exact h.resolve_left (by decide)

/-- Every element of `Pi1 k2OneLoop 0` equals `1` or `errataConstImage`. -/
theorem pi1_k2OneLoop_zero_cases (C : Pi1 k2OneLoop 0) : C = 1 ∨ C = errataConstImage := by
  have hred := C.isReduced
  cases hw : C.walk with
  | nil => exact Or.inl (ReducedWalk.ext hw)
  | @cons _ x _ h p =>
    rw [hw] at hred; rcases fin2_cases x with rfl | rfl
    · cases p with
      | nil => exact Or.inr <| ReducedWalk.ext <|
          hw.trans (congrArg ReducedWalk.walk (errataConstImage_eq_singleLoop h)).symm
      | @cons _ y _ h₂ q =>
        obtain ⟨h0y, hred2⟩ := (LoopGraph.Walk.isReduced_cons_cons_iff h h₂ q).mp hred
        rcases fin2_cases y with rfl | rfl
        · exact (h0y rfl).elim
        · cases q with | @cons _ _ _ h₃ q' => exact (((LoopGraph.Walk.isReduced_cons_cons_iff
            h₂ h₃ q').mp hred2).1 (k2OneLoop_adj_one_eq h₃).symm).elim
    · cases p with | @cons _ _ _ h₂ q => exact (((LoopGraph.Walk.isReduced_cons_cons_iff
        h h₂ q).mp hred).1 (k2OneLoop_adj_one_eq h₂).symm).elim

/-- Every element of `Pi1 k2OneLoop 1` equals `1` or `errataSurjImage`. -/
theorem pi1_k2OneLoop_one_cases (C : Pi1 k2OneLoop 1) : C = 1 ∨ C = errataSurjImage := by
  have h10 : k2OneLoop.Adj 1 0 := Or.inr rfl; have h00 : k2OneLoop.Adj 0 0 := Or.inl rfl
  let s : ReducedWalk k2OneLoop 1 0 := ReducedWalk.mk (LoopGraph.Walk.isReduced_cons_nil h10)
  have hC : s.mul ((s.inv.mul (C.mul s)).mul s.inv) = C := by
    simp only [ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id]
    rw [← ReducedWalk.mul_assoc s, ReducedWalk.mul_inv, ReducedWalk.id_mul]
  rcases pi1_k2OneLoop_zero_cases (s.inv.mul (C.mul s)) with h | h
  · exact Or.inl (by rw [← hC, h, Pi1.one_eq, ReducedWalk.id_mul, ReducedWalk.mul_inv]; rfl)
  · right; rw [← hC, h, ← ReducedWalk.ofWalk_walk errataSurjImage]
    have h1 : s.mul (errataConstImage.mul s.inv) = (ReducedWalk.ofWalk s.walk).mul
        ((ReducedWalk.ofWalk errataConstImage.walk).mul (ReducedWalk.ofWalk s.walk.reverse)) :=
      by simp [ReducedWalk.ofWalk_reverse]
    rw [h1, ← ReducedWalk.ofWalk_append, ← ReducedWalk.ofWalk_append,
      errataConstImage_eq_singleLoop h00, ReducedWalk.walk_singleLoop,
      errataSurjImage_walk_eq h10 h00 (Or.inl rfl)]; rfl

/-- Verification of `LoopGraph.Pi1.commute_iff` (`fact:commuteRoot`) on `k2OneLoop` at both
basepoints `0` and `1`. -/
theorem commute_k2OneLoop_witness :
    (∀ C₁ C₂ : Pi1 k2OneLoop 0, C₁ * C₂ = C₂ * C₁ ↔ C₁ = 1 ∨ C₂ = 1 ∨
      primitiveRoot C₁ = primitiveRoot C₂ ∨ primitiveRoot C₁ = (primitiveRoot C₂)⁻¹) ∧
      (∀ C₁ C₂ : Pi1 k2OneLoop 1, C₁ * C₂ = C₂ * C₁ ↔ C₁ = 1 ∨ C₂ = 1 ∨
        primitiveRoot C₁ = primitiveRoot C₂ ∨ primitiveRoot C₁ = (primitiveRoot C₂)⁻¹) ∧
      primitiveRoot errataConstImage = (primitiveRoot errataConstImage)⁻¹ ∧
      primitiveRoot errataSurjImage = (primitiveRoot errataSurjImage)⁻¹ ∧
      (∀ C₁ C₂ : Pi1 k2OneLoop 0, C₁ * C₂ = C₂ * C₁) ∧
      (∀ C₁ C₂ : Pi1 k2OneLoop 1, C₁ * C₂ = C₂ * C₁) := by
  refine ⟨Pi1.commute_iff, Pi1.commute_iff,
    by rw [primitiveRoot_errataConstImage.2.1]
       exact (inv_eq_of_mul_eq_one_left errataConstImage_ne_one_and_sq.2).symm,
    by rw [primitiveRoot_errataSurjImage.2.1]
       exact (inv_eq_of_mul_eq_one_left errataSurjImage_props.2.2.2.2.2.2).symm,
    fun C₁ C₂ ↦ ?_, fun C₁ C₂ ↦ ?_⟩
  · rcases pi1_k2OneLoop_zero_cases C₁ with rfl | rfl <;>
      rcases pi1_k2OneLoop_zero_cases C₂ with rfl | rfl <;> simp
  · rcases pi1_k2OneLoop_one_cases C₁ with rfl | rfl <;>
      rcases pi1_k2OneLoop_one_cases C₂ with rfl | rfl <;> simp

end CommutationWitness

end Papers.arxiv_1408_2812

end
