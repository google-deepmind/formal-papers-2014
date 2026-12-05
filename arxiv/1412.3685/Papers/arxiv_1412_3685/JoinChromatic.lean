module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, C. A. Glass, Kamilla
   Rekvényi, and R. U. Schumacher, "Acyclic orientations and poly-Bernoulli numbers",
   arXiv:1412.3685v3, https://arxiv.org/abs/1412.3685 (submitted 2014, revised 2022).
   Original paper copyright (c) 2014–2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chromatic Polynomial of Graph Joins and Complete Bipartite Graphs

This module formalizes Section 4.3 (Theorem 4.7, Corollary 4.8, and Corollary 4.9) of Cameron,
Glass, Rekvényi, and Schumacher, *"Acyclic orientations and poly-Bernoulli numbers"*
(`arXiv:1412.3685v3`):

1. **Exact-color counts $P_G^*(q)$ and Inclusion–Exclusion (`exactChromaticCount`)**:
   Defines `exactChromaticCount G q` as the number of surjective proper `Fin q`-colorings of `G`,
   proves the image-subset decomposition $P_G(q) = \sum_{r=0}^q \binom{q}{r} P_G^*(r)$, and
   deduces Inclusion–Exclusion $P_G^*(q) = \sum_{s=0}^q (-1)^{q - s} \binom{q}{s} P_G(s)$ (with
   $s = 0$ dropping out whenever `Nonempty V`).
2. **Asymmetric and symmetric graph-join chromatic polynomial formulas (Theorem 4.7)**:
   Proves the asymmetric join formula
   $P_{G + H}(q) = \sum_{r=0}^q \binom{q}{r} P_G^*(r) P_H(q - r)$ on PaperLib's canonical complete
   graph join `SimpleGraph.join`, and deduces Theorem 4.7:
   $$P_{G + H}(q) = \sum_{s + t \le q} (-1)^{q - s - t} \frac{q!}{s!\, t!\, (q - s - t)!}
     P_G(s) P_H(t).$$
3. **Falling-factorial forms for joins and complete bipartite graphs (Corollaries 4.8 and 4.9)**:
   - `eval_chromaticPolynomial_join_descFactorial` formalizes Corollary 4.8 in its repaired
     falling-factorial form with explicit summation bound $s + t \le q$, paired with
     `corollary4_8_literal_typo_counterexample` witnessing that the literal `\binom{q}{s + 1}`
     print at `main.tex:674` evaluates to `1 ≠ 2` on $K_{2, 1}$ at $q = 2$.
   - `completeBipartiteGraphIsoJoinBot` and
     `eval_chromaticPolynomial_completeBipartiteGraph_descFactorial` formalize Corollary 4.9 for
     $P_{K_{m, n}}(q)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1412.3685v3`):

- Section 4.3 preliminaries ($P_G^*(q)$, Inclusion–Exclusion, asymmetric join formula):
  `exactChromaticCount`, `exactChromaticCount_def`,
  `eval_chromaticPolynomial_eq_sum_choose_exactChromaticCount`,
  `exactChromaticCount_eq_sum_alternating`, `exactChromaticCount_eq_sum_alternating_Icc`,
  `eval_chromaticPolynomial_join_asymmetric`.
- Section 4.3, Theorem 4.7: `eval_chromaticPolynomial_join_int`, `eval_chromaticPolynomial_join`.
- Section 4.3, Corollary 4.8: `eval_chromaticPolynomial_join_descFactorial`,
  `corollary4_8_literal_typo_counterexample`.
- Section 4.3, Corollary 4.9: `completeBipartiteGraphIsoJoinBot`,
  `eval_chromaticPolynomial_completeBipartiteGraph_descFactorial`.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_1412_3685

/-! ### 1. Exact-color count $P_G^*(q)$ and Inclusion–Exclusion -/

section ExactColorings

/-- The number $P_G^*(q)$ of proper `Fin q`-colorings of a simple graph `G` using all `q` colors
(i.e., surjective proper `Fin q`-colorings). -/
@[expose] noncomputable def exactChromaticCount {V : Type*} (G : SimpleGraph V) (q : ℕ) : ℕ :=
  Nat.card {C : G.Coloring (Fin q) // Surjective C}

/-- Definitional expansion of `exactChromaticCount`. -/
theorem exactChromaticCount_def {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    exactChromaticCount G q = Nat.card {C : G.Coloring (Fin q) // Surjective C} :=
  rfl

/-- `Fintype.card` characterization of `exactChromaticCount` on finite vertex types. -/
theorem exactChromaticCount_eq_fintype_card {V : Type*} (G : SimpleGraph V) (q : ℕ)
    [Fintype {C : G.Coloring (Fin q) // Surjective C}] :
    exactChromaticCount G q = Fintype.card {C : G.Coloring (Fin q) // Surjective C} := by
  rw [exactChromaticCount_def, Nat.card_eq_fintype_card]

/-- Canonical bijection decomposing `G.Coloring (Fin q)` by the image color subset
`S : Finset (Fin q)` into surjective colorings on `Fin S.card`. -/
private noncomputable def coloringEquivSigmaSurj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) :
    G.Coloring (Fin q) ≃
      Σ S : Finset (Fin q), {C : G.Coloring (Fin S.card) // Surjective C} := by
  classical
  let eS (S : Finset (Fin q)) : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine
    { toFun := fun C ↦
        let S := Finset.univ.image C
        ⟨S,
          ⟨Coloring.mk
            (fun v ↦ eS S ⟨C v, Finset.mem_image_of_mem C (Finset.mem_univ v)⟩)
            fun {u v} huv heq ↦
              C.valid huv (congrArg Subtype.val ((eS S).injective heq)),
            fun j ↦ by
              obtain ⟨v, -, hv⟩ := Finset.mem_image.mp ((eS S).symm j).2
              refine ⟨v, ?_⟩
              have hsub : (⟨C v, Finset.mem_image_of_mem C (Finset.mem_univ v)⟩ : S) =
                  (eS S).symm j := Subtype.ext hv
              change eS S ⟨C v, Finset.mem_image_of_mem C (Finset.mem_univ v)⟩ = j
              rw [hsub, Equiv.apply_symm_apply]⟩⟩
      invFun := fun ⟨S, ⟨C', _⟩⟩ ↦
        Coloring.mk (fun v ↦ ((eS S).symm (C' v)).1) fun {u v} huv heq ↦
          C'.valid huv ((eS S).symm.injective (Subtype.ext heq))
      left_inv := fun C ↦ DFunLike.ext _ _ fun v ↦ by
        change (((eS (Finset.univ.image C)).symm
          (eS (Finset.univ.image C) ⟨C v, _⟩)).1) = C v
        rw [Equiv.symm_apply_apply]
      right_inv := fun ⟨S, ⟨C', hsurj⟩⟩ ↦ by
        have himg : Finset.univ.image (fun v : V ↦ ((eS S).symm (C' v)).1) = S := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ ((eS S).symm (C' v)).2, fun hc ↦ ?_⟩
          obtain ⟨v, hv⟩ := hsurj (eS S ⟨c, hc⟩)
          refine ⟨v, ?_⟩
          rw [hv, Equiv.symm_apply_apply]
        have hmk : ∀ (T : Finset (Fin q)) (hTS : T = S)
            (D : G.Coloring (Fin T.card)) (hDs : Surjective D)
            (hD : ∀ v : V, ((eS T).symm (D v)).1 = ((eS S).symm (C' v)).1),
            (⟨T, ⟨D, hDs⟩⟩ :
              Σ S : Finset (Fin q), {C : G.Coloring (Fin S.card) // Surjective C}) =
              ⟨S, ⟨C', hsurj⟩⟩ := by
          rintro T rfl D _ hD
          congr 1
          exact Subtype.ext (DFunLike.ext _ _ fun v ↦
            (eS T).symm.injective (Subtype.ext (hD v)))
        refine hmk _ himg _ _ fun v ↦ ?_
        change (((eS _).symm ((eS _) ⟨((eS S).symm (C' v)).1, _⟩)).1) = _
        rw [Equiv.symm_apply_apply] }

/-- Image-subset decomposition of the chromatic polynomial at `q : ℕ`:
`P_G(q) = ∑ r ∈ range (q + 1), q.choose r * P_G*(r)`. -/
theorem eval_chromaticPolynomial_eq_sum_choose_exactChromaticCount {V : Type*} [Finite V]
    (G : SimpleGraph V) (q : ℕ) :
    G.chromaticPolynomial.eval (q : ℤ) =
      ∑ r ∈ Finset.range (q + 1), (q.choose r : ℤ) * (exactChromaticCount G r : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [eval_chromaticPolynomial_natCast]
  have hcard : Fintype.card (G.Coloring (Fin q)) =
      ∑ r ∈ Finset.range (q + 1), q.choose r * exactChromaticCount G r := by
    rw [Fintype.card_congr (coloringEquivSigmaSurj G q), Fintype.card_sigma]
    simp_rw [← exactChromaticCount_eq_fintype_card]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (q + 1))
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ S)))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) ↦ S.card = r),
        exactChromaticCount G S.card =
        (Finset.univ.filter (fun S : Finset (Fin q) ↦ S.card = r)).card *
          exactChromaticCount G r := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_filter.mp hS).2]
    rw [hconst]
    have hfilt : (Finset.univ.filter (fun S : Finset (Fin q) ↦ S.card = r)) =
        (Finset.univ : Finset (Fin q)).powersetCard r := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  push_cast
  rfl

/-- Alternating binomial sum identity: `∑ j ∈ range (m + 1), (-1)^(m - j) * m.choose j =
if m = 0 then 1 else 0`. -/
private lemma alternating_sum_choose (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - j) * (m.choose j : ℤ) =
      if m = 0 then 1 else 0 := by
  have h := add_pow (1 : ℤ) (-1 : ℤ) m
  have h0 : (1 + (-1 : ℤ)) ^ m = if m = 0 then 1 else 0 := by
    rw [add_neg_cancel, zero_pow_eq]
  rw [h0] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, one_mul]

/-- **Inclusion–Exclusion for exact-color counts $P_G^*(q)$ (`main.tex:629–630`)**:
for every finite simple graph `G` and `q : ℕ`,
`P_G*(q) = ∑ s ∈ range (q + 1), (-1)^(q - s) * q.choose s * P_G(s)`. -/
theorem exactChromaticCount_eq_sum_alternating {V : Type*} [Finite V] (G : SimpleGraph V)
    (q : ℕ) :
    (exactChromaticCount G q : ℤ) =
      ∑ s ∈ Finset.range (q + 1),
        (-1 : ℤ) ^ (q - s) * (q.choose s : ℤ) * G.chromaticPolynomial.eval (s : ℤ) := by
  simp_rw [eval_chromaticPolynomial_eq_sum_choose_exactChromaticCount, Finset.mul_sum]
  let f : ℕ → ℕ → ℤ := fun s r ↦
    (-1 : ℤ) ^ (q - s) * (q.choose s : ℤ) * ((s.choose r : ℤ) * (exactChromaticCount G r : ℤ))
  have hswap :
      ∑ s ∈ Finset.range (q + 1), ∑ r ∈ Finset.range (s + 1), f s r =
        ∑ r ∈ Finset.range (q + 1), ∑ s ∈ Finset.Icc r q, f s r := by
    have h1 : ∀ s ∈ Finset.range (q + 1),
        ∑ r ∈ Finset.range (s + 1), f s r =
          ∑ r ∈ Finset.range (q + 1), if r ≤ s then f s r else 0 := fun s hs ↦ by
      have hs' := Finset.mem_range.mp hs
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [Finset.mem_range, Finset.mem_filter]; omega
    have h2 : ∀ r ∈ Finset.range (q + 1),
        ∑ s ∈ Finset.Icc r q, f s r =
          ∑ s ∈ Finset.range (q + 1), if r ≤ s then f s r else 0 := fun r hr ↦ by
      have hr' := Finset.mem_range.mp hr
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  change (exactChromaticCount G q : ℤ) =
    ∑ s ∈ Finset.range (q + 1), ∑ r ∈ Finset.range (s + 1), f s r
  rw [hswap]
  have hinner : ∀ r ∈ Finset.range (q + 1),
      ∑ s ∈ Finset.Icc r q, f s r =
        if r = q then (exactChromaticCount G q : ℤ) else 0 := by
    intro r hr
    have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hbij : ∑ s ∈ Finset.Icc r q, f s r =
        ((q.choose r : ℤ) * (exactChromaticCount G r : ℤ)) *
          ∑ j ∈ Finset.range (q - r + 1), (-1 : ℤ) ^ (q - r - j) * ((q - r).choose j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (· - r)
        (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hs; omega))
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂; dsimp only at h; omega)
        (fun j hj ↦ ⟨r + j, by
          rw [Finset.mem_coe, Finset.mem_range] at hj
          rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
        (fun s hs ↦ by
          rw [Finset.mem_Icc] at hs
          dsimp only [f]
          have hsub : q - s = q - r - (s - r) := by omega
          have hcm : (q.choose s : ℤ) * (s.choose r : ℤ) =
              (q.choose r : ℤ) * ((q - r).choose (s - r) : ℤ) := by
            have hnat : q.choose s * s.choose r = q.choose r * (q - r).choose (s - r) :=
              Nat.choose_mul (n := q) hs.1
            exact_mod_cast hnat
          rw [hsub]
          calc
            (-1 : ℤ) ^ (q - r - (s - r)) * (q.choose s : ℤ) *
                ((s.choose r : ℤ) * (exactChromaticCount G r : ℤ))
                = (-1 : ℤ) ^ (q - r - (s - r)) * ((q.choose s : ℤ) * (s.choose r : ℤ)) *
                    (exactChromaticCount G r : ℤ) := by ring
            _ = (-1 : ℤ) ^ (q - r - (s - r)) *
                  ((q.choose r : ℤ) * ((q - r).choose (s - r) : ℤ)) *
                  (exactChromaticCount G r : ℤ) := by rw [hcm]
            _ = (q.choose r : ℤ) * (exactChromaticCount G r : ℤ) *
                  ((-1 : ℤ) ^ (q - r - (s - r)) * ((q - r).choose (s - r) : ℤ)) := by ring)
    rw [hbij, alternating_sum_choose]
    by_cases hreq : r = q
    · subst hreq; simp
    · have hne : q - r ≠ 0 := by omega
      simp [hne, hreq]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- Inclusion–Exclusion with lower summation index `s = 1` (`main.tex:629`), valid whenever `V` is
nonempty (so `P_G(0) = 0`). -/
theorem exactChromaticCount_eq_sum_alternating_Icc {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (q : ℕ) :
    (exactChromaticCount G q : ℤ) =
      ∑ s ∈ Finset.Icc 1 q,
        (-1 : ℤ) ^ (q - s) * (q.choose s : ℤ) * G.chromaticPolynomial.eval (s : ℤ) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [exactChromaticCount_eq_sum_alternating]
  have hzero : G.chromaticPolynomial.eval (0 : ℤ) = 0 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, eval_chromaticPolynomial_natCast]
    have : IsEmpty (G.Coloring (Fin 0)) := ⟨fun C ↦ IsEmpty.false (C (Classical.arbitrary V))⟩
    simp
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, hzero, mul_zero, add_zero]
  refine Finset.sum_nbij (· + 1)
    (fun s hs ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hs; omega⟩)
    (fun s₁ _ s₂ _ h ↦ by dsimp only at h; omega)
    (fun s hs ↦ ⟨s - 1, by
      rw [Finset.mem_coe, Finset.mem_Icc] at hs
      rw [Finset.mem_coe, Finset.mem_range]; omega, by
      rw [Finset.mem_coe, Finset.mem_Icc] at hs; dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

end ExactColorings

/-! ### 2. Chromatic polynomial of graph joins (Theorem 4.7 and Corollaries 4.8–4.9) -/

section JoinChromatic

/-- Canonical bijection decomposing `(G.join H).Coloring (Fin q)` by the color subset `S` used on
`G`, leaving the disjoint complement `Sᶜ` of size `q - S.card` for `H`. -/
private noncomputable def joinColoringEquivSigma {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (q : ℕ) :
    (G.join H).Coloring (Fin q) ≃
      Σ S : Finset (Fin q),
        {C₁ : G.Coloring (Fin S.card) // Surjective C₁} × H.Coloring (Fin (q - S.card)) := by
  classical
  let eS (S : Finset (Fin q)) : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eSc (S : Finset (Fin q)) : (Sᶜ : Finset (Fin q)) ≃ Fin (q - S.card) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])
  refine
    { toFun := fun C ↦
        let S := Finset.univ.image (fun u : V ↦ C (Sum.inl u))
        ⟨S,
          ⟨Coloring.mk
            (fun u ↦ eS S ⟨C (Sum.inl u), Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
            fun {u₁ u₂} huv heq ↦
              C.valid (join_adj_inl.mpr huv)
                (congrArg Subtype.val ((eS S).injective heq)),
            fun j ↦ by
              obtain ⟨u, -, hu⟩ := Finset.mem_image.mp ((eS S).symm j).2
              refine ⟨u, ?_⟩
              have hsub : (⟨C (Sum.inl u), Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ : S) =
                  (eS S).symm j := Subtype.ext hu
              change eS S ⟨C (Sum.inl u), Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ = j
              rw [hsub, Equiv.apply_symm_apply]⟩,
          Coloring.mk
            (fun w ↦ eSc S ⟨C (Sum.inr w), by
              rw [Finset.mem_compl]
              intro hmem
              obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hmem
              exact C.valid (join_adj_inl_inr u w) hu⟩)
            fun {w₁ w₂} hw heq ↦
              C.valid (join_adj_inr.mpr hw)
                (congrArg Subtype.val ((eSc S).injective heq))⟩
      invFun := fun ⟨S, ⟨C₁, _⟩, C₂⟩ ↦
        Coloring.mk
          (Sum.elim (fun u ↦ ((eS S).symm (C₁ u)).1) (fun w ↦ ((eSc S).symm (C₂ w)).1))
          fun {x y} hxy heq ↦ by
            rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
            · exact C₁.valid (join_adj_inl.mp hxy) ((eS S).symm.injective (Subtype.ext heq))
            · dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
              have h1 : ((eS S).symm (C₁ u₁)).1 ∈ S := ((eS S).symm (C₁ u₁)).2
              have h2 : ((eSc S).symm (C₂ w₂)).1 ∉ S :=
                Finset.mem_compl.mp ((eSc S).symm (C₂ w₂)).2
              exact h2 (heq ▸ h1)
            · dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
              have h1 : ((eS S).symm (C₁ u₂)).1 ∈ S := ((eS S).symm (C₁ u₂)).2
              have h2 : ((eSc S).symm (C₂ w₁)).1 ∉ S :=
                Finset.mem_compl.mp ((eSc S).symm (C₂ w₁)).2
              exact h2 (heq.symm ▸ h1)
            · exact C₂.valid (join_adj_inr.mp hxy) ((eSc S).symm.injective (Subtype.ext heq))
      left_inv := fun C ↦ DFunLike.ext _ _ fun x ↦ by
        rcases x with u | w
        · change (((eS _).symm ((eS _) ⟨C (Sum.inl u), _⟩)).1) = C (Sum.inl u)
          rw [Equiv.symm_apply_apply]
        · change (((eSc _).symm ((eSc _) ⟨C (Sum.inr w), _⟩)).1) = C (Sum.inr w)
          rw [Equiv.symm_apply_apply]
      right_inv := fun ⟨S, ⟨C₁, hsurj⟩, C₂⟩ ↦ by
        have himg : Finset.univ.image (fun u : V ↦ ((eS S).symm (C₁ u)).1) = S := by
          ext c
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ((eS S).symm (C₁ u)).2, fun hc ↦ ?_⟩
          obtain ⟨u, hu⟩ := hsurj (eS S ⟨c, hc⟩)
          refine ⟨u, ?_⟩
          rw [hu, Equiv.symm_apply_apply]
        have hmk : ∀ (T : Finset (Fin q)) (hTS : T = S)
            (D₁ : G.Coloring (Fin T.card)) (hD₁s : Surjective D₁)
            (D₂ : H.Coloring (Fin (q - T.card)))
            (h1 : ∀ u : V, ((eS T).symm (D₁ u)).1 = ((eS S).symm (C₁ u)).1)
            (h2 : ∀ w : W, ((eSc T).symm (D₂ w)).1 = ((eSc S).symm (C₂ w)).1),
            (⟨T, ⟨D₁, hD₁s⟩, D₂⟩ :
              Σ S : Finset (Fin q),
                {C₁ : G.Coloring (Fin S.card) // Surjective C₁} ×
                  H.Coloring (Fin (q - S.card))) =
              ⟨S, ⟨C₁, hsurj⟩, C₂⟩ := by
          rintro T rfl D₁ _ D₂ h1 h2
          congr 1
          exact Prod.ext
            (Subtype.ext (DFunLike.ext _ _ fun u ↦ (eS T).symm.injective (Subtype.ext (h1 u))))
            (DFunLike.ext _ _ fun w ↦ (eSc T).symm.injective (Subtype.ext (h2 w)))
        refine hmk _ himg _ _ _ (fun u ↦ ?_) (fun w ↦ ?_)
        · change (((eS _).symm ((eS _) ⟨((eS S).symm (C₁ u)).1, _⟩)).1) = _
          rw [Equiv.symm_apply_apply]
        · change (((eSc _).symm ((eSc _) ⟨((eSc S).symm (C₂ w)).1, _⟩)).1) = _
          rw [Equiv.symm_apply_apply] }

/-- Asymmetric graph-join chromatic polynomial formula (`main.tex:638`):
`P_{G + H}(q) = ∑ r ∈ range (q + 1), q.choose r * P_G*(r) * P_H(q - r)`. -/
theorem eval_chromaticPolynomial_join_asymmetric {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (q : ℕ) :
    (G.join H).chromaticPolynomial.eval (q : ℤ) =
      ∑ r ∈ Finset.range (q + 1),
        (q.choose r : ℤ) * (exactChromaticCount G r : ℤ) *
          H.chromaticPolynomial.eval ((q - r : ℕ) : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  rw [eval_chromaticPolynomial_natCast]
  have hcard : Fintype.card ((G.join H).Coloring (Fin q)) =
      ∑ r ∈ Finset.range (q + 1),
        q.choose r * exactChromaticCount G r * Fintype.card (H.Coloring (Fin (q - r))) := by
    rw [Fintype.card_congr (joinColoringEquivSigma G H q), Fintype.card_sigma]
    simp_rw [Fintype.card_prod, ← exactChromaticCount_eq_fintype_card]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (q + 1))
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ S)))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) ↦ S.card = r),
        exactChromaticCount G S.card * Fintype.card (H.Coloring (Fin (q - S.card))) =
        (Finset.univ.filter (fun S : Finset (Fin q) ↦ S.card = r)).card *
          (exactChromaticCount G r * Fintype.card (H.Coloring (Fin (q - r)))) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_filter.mp hS).2]
    rw [hconst, ← mul_assoc]
    have hfilt : (Finset.univ.filter (fun S : Finset (Fin q) ↦ S.card = r)) =
        (Finset.univ : Finset (Fin q)).powersetCard r := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [eval_chromaticPolynomial_natCast]
  push_cast
  rfl

/-- Trinomial factorial divisibility and identity: for `s + t ≤ q`,
`s! * t! * (q - s - t)! * (q.choose (q - t) * (q - t).choose s) = q!`. -/
private lemma trinomial_mul_eq_factorial {q s t : ℕ} (hst : s + t ≤ q) :
    s.factorial * t.factorial * (q - s - t).factorial *
        (q.choose (q - t) * (q - t).choose s) = q.factorial := by
  have h1 : q.choose (q - t) * (q - t).factorial * t.factorial = q.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : q - t ≤ q)
    rwa [show q - (q - t) = t by omega] at h
  have h2 : (q - t).choose s * s.factorial * (q - s - t).factorial = (q - t).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ q - t)
    rwa [show q - t - s = q - s - t by omega] at h
  calc
    s.factorial * t.factorial * (q - s - t).factorial *
        (q.choose (q - t) * (q - t).choose s)
        = q.choose (q - t) * ((q - t).choose s * s.factorial * (q - s - t).factorial) *
            t.factorial := by ring
    _ = q.choose (q - t) * (q - t).factorial * t.factorial := by rw [h2]
    _ = q.factorial := h1

/-- Exact `ℕ` trinomial quotient identity: for `s + t ≤ q`,
`q.choose (q - t) * (q - t).choose s = q! / (s! * t! * (q - s - t)!)`. -/
private lemma choose_mul_choose_eq_trinomial {q s t : ℕ} (hst : s + t ≤ q) :
    q.choose (q - t) * (q - t).choose s =
      q.factorial / (s.factorial * t.factorial * (q - s - t).factorial) := by
  have hpos : 0 < s.factorial * t.factorial * (q - s - t).factorial := by positivity
  rw [← trinomial_mul_eq_factorial hst, Nat.mul_div_right _ hpos]

/-- Falling-factorial identity: for `k ≤ q`, `q.descFactorial k * (q - k)! = q!`. -/
private lemma descFactorial_mul_factorial_sub {q k : ℕ} (hk : k ≤ q) :
    q.descFactorial k * (q - k).factorial = q.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hne : q - k ≠ 0 := by omega
    have hsub : q - (k + 1) = q - k - 1 := by omega
    rw [hsub]
    calc (q - k) * q.descFactorial k * (q - k - 1).factorial
        = q.descFactorial k * ((q - k) * (q - k - 1).factorial) := by ring
      _ = q.descFactorial k * (q - k).factorial := by rw [Nat.mul_factorial_pred hne]
      _ = q.factorial := ih (by omega)

/-- **Theorem 4.7 (Symmetric trinomial formula for `P_{G + H}(q)`, integer form)**:
for all finite simple graphs `G`, `H` and `q : ℕ`,
`P_{G + H}(q) = ∑ s ∈ range (q + 1), ∑ t ∈ range (q + 1 - s),
  (-1)^(q - s - t) * (q! / (s! * t! * (q - s - t)!)) * P_G(s) * P_H(t)`. -/
theorem eval_chromaticPolynomial_join_int {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (q : ℕ) :
    (G.join H).chromaticPolynomial.eval (q : ℤ) =
      ∑ s ∈ Finset.range (q + 1), ∑ t ∈ Finset.range (q + 1 - s),
        (-1 : ℤ) ^ (q - s - t) *
          ((q.factorial / (s.factorial * t.factorial * (q - s - t).factorial) : ℕ) : ℤ) *
          G.chromaticPolynomial.eval (s : ℤ) * H.chromaticPolynomial.eval (t : ℤ) := by
  rw [eval_chromaticPolynomial_join_asymmetric]
  simp_rw [exactChromaticCount_eq_sum_alternating, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_range_reflect
    (fun r ↦ ∑ s ∈ Finset.range (r + 1),
      (q.choose r : ℤ) * ((-1 : ℤ) ^ (r - s) * (r.choose s : ℤ) *
        G.chromaticPolynomial.eval (s : ℤ)) * H.chromaticPolynomial.eval ((q - r : ℕ) : ℤ))
    (q + 1)]
  have href : ∀ t ∈ Finset.range (q + 1),
      ∑ s ∈ Finset.range (q + 1 - 1 - t + 1),
        (q.choose (q + 1 - 1 - t) : ℤ) *
          ((-1 : ℤ) ^ (q + 1 - 1 - t - s) * ((q + 1 - 1 - t).choose s : ℤ) *
            G.chromaticPolynomial.eval (s : ℤ)) *
          H.chromaticPolynomial.eval ((q - (q + 1 - 1 - t) : ℕ) : ℤ) =
      ∑ s ∈ Finset.range (q + 1),
        if s + t ≤ q then
          (-1 : ℤ) ^ (q - s - t) *
            ((q.factorial / (s.factorial * t.factorial * (q - s - t).factorial) : ℕ) : ℤ) *
            G.chromaticPolynomial.eval (s : ℤ) * H.chromaticPolynomial.eval (t : ℤ)
        else 0 := by
    intro t ht
    have htq : t ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hqt : q + 1 - 1 - t = q - t := by omega
    have hqq : q - (q - t) = t := by omega
    rw [hqt, hqq, ← Finset.sum_filter]
    have hfilt : (Finset.range (q + 1)).filter (fun s ↦ s + t ≤ q) =
        Finset.range (q - t + 1) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s + t ≤ q := by rw [Finset.mem_range] at hs; omega
    have hsub : q - t - s = q - s - t := by omega
    have htr : (q.choose (q - t) : ℤ) * ((q - t).choose s : ℤ) =
        ((q.factorial / (s.factorial * t.factorial * (q - s - t).factorial) : ℕ) : ℤ) := by
      exact_mod_cast choose_mul_choose_eq_trinomial hst
    rw [hsub]
    calc
      (q.choose (q - t) : ℤ) *
          ((-1 : ℤ) ^ (q - s - t) * ((q - t).choose s : ℤ) *
            G.chromaticPolynomial.eval (s : ℤ)) * H.chromaticPolynomial.eval (t : ℤ)
          = (-1 : ℤ) ^ (q - s - t) * ((q.choose (q - t) : ℤ) * ((q - t).choose s : ℤ)) *
              G.chromaticPolynomial.eval (s : ℤ) * H.chromaticPolynomial.eval (t : ℤ) := by ring
      _ = (-1 : ℤ) ^ (q - s - t) *
            ((q.factorial / (s.factorial * t.factorial * (q - s - t).factorial) : ℕ) : ℤ) *
            G.chromaticPolynomial.eval (s : ℤ) * H.chromaticPolynomial.eval (t : ℤ) := by rw [htr]
  rw [Finset.sum_congr rfl href, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp only [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_range.mp hs; omega

/-- **Theorem 4.7 (Symmetric trinomial formula for `P_{G + H}(q)`, rational fraction form)**:
for all finite simple graphs `G`, `H` and `q : ℕ`,
`P_{G + H}(q) = ∑_{s + t ≤ q} (-1)^(q - s - t) * (q! / (s! * t! * (q - s - t)!)) *
  P_G(s) * P_H(t)`. -/
theorem eval_chromaticPolynomial_join {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (q : ℕ) :
    (((G.join H).chromaticPolynomial.eval (q : ℤ) : ℤ) : ℚ) =
      ∑ s ∈ Finset.range (q + 1), ∑ t ∈ Finset.range (q + 1 - s),
        (-1 : ℚ) ^ (q - s - t) *
          ((q.factorial : ℚ) /
            ((s.factorial : ℚ) * (t.factorial : ℚ) * ((q - s - t).factorial : ℚ))) *
          ((G.chromaticPolynomial.eval (s : ℤ) : ℤ) : ℚ) *
          ((H.chromaticPolynomial.eval (t : ℤ) : ℤ) : ℚ) := by
  rw [eval_chromaticPolynomial_join_int, Int.cast_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hst : s + t ≤ q := by
    rw [Finset.mem_range] at hs ht; omega
  have hdiv : (s.factorial * t.factorial * (q - s - t).factorial) ∣ q.factorial :=
    ⟨q.choose (q - t) * (q - t).choose s, (trinomial_mul_eq_factorial hst).symm⟩
  have hq : ((q.factorial / (s.factorial * t.factorial * (q - s - t).factorial) : ℕ) : ℚ) =
      (q.factorial : ℚ) /
        ((s.factorial : ℚ) * (t.factorial : ℚ) * ((q - s - t).factorial : ℚ)) := by
    rw [Nat.cast_div hdiv (by positivity)]
    push_cast
    rfl
  rw [hq]

/-- **Corollary 4.8 (repaired falling-factorial form with explicit `s + t ≤ q` range)**:
for all finite simple graphs `G`, `H` and `q : ℕ`,
`P_{G + H}(q) = (-1)^q * ∑_{s + t ≤ q} (q)_{s + t} * ((-1)^s / s!) * P_G(s) *
  ((-1)^t / t!) * P_H(t)`. -/
theorem eval_chromaticPolynomial_join_descFactorial {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (q : ℕ) :
    (((G.join H).chromaticPolynomial.eval (q : ℤ) : ℤ) : ℚ) =
      (-1 : ℚ) ^ q * ∑ s ∈ Finset.range (q + 1), ∑ t ∈ Finset.range (q + 1 - s),
        (Nat.descFactorial q (s + t) : ℚ) *
          (((-1 : ℚ) ^ s / (s.factorial : ℚ)) *
            ((G.chromaticPolynomial.eval (s : ℤ) : ℤ) : ℚ)) *
          (((-1 : ℚ) ^ t / (t.factorial : ℚ)) *
            ((H.chromaticPolynomial.eval (t : ℤ) : ℤ) : ℚ)) := by
  rw [eval_chromaticPolynomial_join, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hst : s + t ≤ q := by rw [Finset.mem_range] at hs ht; omega
  have hdesc : (Nat.descFactorial q (s + t) : ℚ) * ((q - s - t).factorial : ℚ) =
      (q.factorial : ℚ) := by
    have hnat : q.descFactorial (s + t) * (q - (s + t)).factorial = q.factorial :=
      descFactorial_mul_factorial_sub hst
    have hsub : q - (s + t) = q - s - t := by omega
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hsign : (-1 : ℚ) ^ (q - s - t) = (-1 : ℚ) ^ q * (-1 : ℚ) ^ s * (-1 : ℚ) ^ t := by
    have h1 : (-1 : ℚ) ^ (q - s - t) * (-1 : ℚ) ^ (s + t) = (-1 : ℚ) ^ q := by
      rw [← pow_add, show q - s - t + (s + t) = q by omega]
    have h2 : (-1 : ℚ) ^ (s + t) * (-1 : ℚ) ^ (s + t) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ℚ) ^ (q - s - t)
          = (-1 : ℚ) ^ (q - s - t) *
              ((-1 : ℚ) ^ (s + t) * (-1 : ℚ) ^ (s + t)) := by rw [h2, mul_one]
      _ = ((-1 : ℚ) ^ (q - s - t) * (-1 : ℚ) ^ (s + t)) * (-1 : ℚ) ^ (s + t) := by ring
      _ = (-1 : ℚ) ^ q * (-1 : ℚ) ^ (s + t) := by rw [h1]
      _ = (-1 : ℚ) ^ q * (-1 : ℚ) ^ s * (-1 : ℚ) ^ t := by rw [pow_add]; ring
  have hs_ne : (s.factorial : ℚ) ≠ 0 := by positivity
  have ht_ne : (t.factorial : ℚ) ≠ 0 := by positivity
  have hqst_ne : ((q - s - t).factorial : ℚ) ≠ 0 := by positivity
  rw [hsign, ← hdesc]
  field_simp

/-- Disproof of the literal `\binom{q}{s + 1}` misprint in Corollary 4.8 (`main.tex:674`) at
`G = ⊥ : SimpleGraph (Fin 2)`, `H = ⊥ : SimpleGraph (Fin 1)` (so `G + H ≃g K_{2, 1}`), `q = 2`:
the literal sum evaluates to `1` whereas `P_{K_{2, 1}}(2) = 2` (and likewise with `\binom{q}{s + t}`
in place of `(q)_{s + t}`, since `s + 1 = s + t = 2` on the unique nonzero summand `(1, 1)`). -/
theorem corollary4_8_literal_typo_counterexample :
    let G : SimpleGraph (Fin 2) := ⊥
    let H : SimpleGraph (Fin 1) := ⊥
    let q : ℕ := 2
    let literalRhs : ℚ :=
      (-1 : ℚ) ^ q * ∑ s ∈ Finset.range (q + 1), ∑ t ∈ Finset.range (q + 1 - s),
        (q.choose (s + 1) : ℚ) *
          (((-1 : ℚ) ^ s / (s.factorial : ℚ)) *
            ((G.chromaticPolynomial.eval (s : ℤ) : ℤ) : ℚ)) *
          (((-1 : ℚ) ^ t / (t.factorial : ℚ)) *
            ((H.chromaticPolynomial.eval (t : ℤ) : ℤ) : ℚ))
    literalRhs = 1 ∧ (((G.join H).chromaticPolynomial.eval (q : ℤ) : ℤ) : ℚ) = 2 ∧
      literalRhs ≠ (((G.join H).chromaticPolynomial.eval (q : ℤ) : ℤ) : ℚ) := by
  dsimp only
  have hbot2 : ∀ s : ℕ, (((⊥ : SimpleGraph (Fin 2)).chromaticPolynomial.eval (s : ℤ) : ℤ) : ℚ) =
      (s : ℚ) ^ 2 := fun s ↦ by
    rw [chromaticPolynomial_bot, Fintype.card_fin, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast; rfl
  have hbot1 : ∀ t : ℕ, (((⊥ : SimpleGraph (Fin 1)).chromaticPolynomial.eval (t : ℤ) : ℤ) : ℚ) =
      (t : ℚ) ^ 1 := fun t ↦ by
    rw [chromaticPolynomial_bot, Fintype.card_fin, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast; rfl
  have hlit :
      (-1 : ℚ) ^ (2 : ℕ) * ∑ s ∈ Finset.range 3, ∑ t ∈ Finset.range (3 - s),
        ((2 : ℕ).choose (s + 1) : ℚ) *
          (((-1 : ℚ) ^ s / (s.factorial : ℚ)) *
            (((⊥ : SimpleGraph (Fin 2)).chromaticPolynomial.eval (s : ℤ) : ℤ) : ℚ)) *
          (((-1 : ℚ) ^ t / (t.factorial : ℚ)) *
            (((⊥ : SimpleGraph (Fin 1)).chromaticPolynomial.eval (t : ℤ) : ℤ) : ℚ)) = 1 := by
    simp_rw [hbot2, hbot1]
    norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial]
  have htrue :
      ((((⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 1))).chromaticPolynomial.eval
        ((2 : ℕ) : ℤ) : ℤ) : ℚ) = 2 := by
    rw [eval_chromaticPolynomial_join_descFactorial]
    simp_rw [hbot2, hbot1]
    norm_num [Finset.sum_range_succ, Nat.descFactorial, Nat.factorial]
  exact ⟨hlit, htrue, by rw [hlit, htrue]; norm_num⟩

/-- Canonical graph isomorphism identifying `completeBipartiteGraph α β` with the complete join
`(⊥ : SimpleGraph α).join (⊥ : SimpleGraph β)` of two edgeless graphs. -/
def completeBipartiteGraphIsoJoinBot (α β : Type*) :
    completeBipartiteGraph α β ≃g (⊥ : SimpleGraph α).join (⊥ : SimpleGraph β) where
  toEquiv := Equiv.refl (α ⊕ β)
  map_rel_iff' {x y} := by rcases x with a | b <;> rcases y with a' | b' <;> simp

/-- **Corollary 4.9 (Chromatic polynomial of complete bipartite graphs $K_{m, n}$)**:
for all `m n q : ℕ`,
`P_{K_{m, n}}(q) = (-1)^q * ∑_{s + t ≤ q} (q)_{s + t} * ((-1)^s * s^m / s!) *
  ((-1)^t * t^n / t!)`. -/
theorem eval_chromaticPolynomial_completeBipartiteGraph_descFactorial (m n q : ℕ) :
    (((completeBipartiteGraph (Fin m) (Fin n)).chromaticPolynomial.eval (q : ℤ) : ℤ) : ℚ) =
      (-1 : ℚ) ^ q * ∑ s ∈ Finset.range (q + 1), ∑ t ∈ Finset.range (q + 1 - s),
        (Nat.descFactorial q (s + t) : ℚ) *
          (((-1 : ℚ) ^ s * (s : ℚ) ^ m) / (s.factorial : ℚ)) *
          (((-1 : ℚ) ^ t * (t : ℚ) ^ n) / (t.factorial : ℚ)) := by
  rw [(completeBipartiteGraphIsoJoinBot (Fin m) (Fin n)).chromaticPolynomial_eq,
    eval_chromaticPolynomial_join_descFactorial]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [chromaticPolynomial_bot, chromaticPolynomial_bot, Fintype.card_fin, Fintype.card_fin,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  ring

end JoinChromatic

end Papers.arxiv_1412_3685
