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

public import Papers.arxiv_1408_2812.PolySCS
import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Conjugacy

/-!
# Correctness Specification of the Uniform Polynomial-Time SCS Solver (Fact 7.2 & Lemma 7.5)

Proves `scsMode_spec` and `topoValidDecider_spec`, establishing that the uniform (varying-`H`)
polynomial-time procedures `scsMode`, `scsWitnessBits`, `scsRootBits`, `topoValidDecider`, and
`topoValidWitnessBits` exactly decide Fact 7.2 and all four `TopoValidClass` cases (`0 = empty`,
`1 = singleton`, `2 = coset`, `3 = all`) on `compSubgraph I.graph.2 q`, together with
connected-`G` bridge corollaries (`isTopologicallyValid_compSubgraph_iff`,
`scsMode_spec_of_connected`, `topoValidDecider_spec_of_connected`).

## Main declarations

- `Papers.arxiv_1408_2812.hasTargetWalkBool_eq_true_iff`,
  `Papers.arxiv_1408_2812.targetWalkWitnessBits_spec`
- `Papers.arxiv_1408_2812.scsMode_spec`,
  `Papers.arxiv_1408_2812.isTopologicallyValid_compSubgraph_iff`,
  `Papers.arxiv_1408_2812.scsMode_spec_of_connected`
- `Papers.arxiv_1408_2812.topoValidDecider_spec`,
  `Papers.arxiv_1408_2812.topoValidDecider_spec_of_connected`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 7, lines 679–799 (Fact 7.2 `\label{fact:topoEquivAlgo}`, Lemma 7.4
  `\label{lem:cycleTopoValid}`, and Lemma 7.5 `\label{lem:topoValidEnumeration}`).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph

section SCSSpecHelpers
private lemma add_mul_lt_mul {u n v m : ℕ} (hu : u < n) (hv : v < m) : u * m + v < n * m := by
  have := Nat.mul_le_mul_right m hu; rw [Nat.add_one_mul] at this; omega
private lemma mul_add_div_eq {u v m : ℕ} (hv : v < m) : (u * m + v) / m = u := by
  rw [mul_comm u m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
private lemma mul_add_mod_eq {u v m : ℕ} (hv : v < m) : (u * m + v) % m = v := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
private lemma encodeHWalk_eqRec_splitAt {nH : ℕ} {H : LoopGraph (Fin nH)} {x y : Fin nH}
    (c : Pi1 H x) (k : ℕ) (hy : (c.walk.splitAt k).1 = y) :
    encodeHWalk (hy ▸ ReducedWalk.mk (c.isReduced.splitAt_fst k)).walk =
      encodeHWalk (c.walk.splitAt k).2.1 := by
  cases hy; rfl
private lemma encodeHWalk_eqRec_start {nH : ℕ} {H : LoopGraph (Fin nH)} {x y z : Fin nH}
    (h : x = y) (w : ReducedWalk H x z) : encodeHWalk (h ▸ w).walk = encodeHWalk w.walk := by
  cases h; rfl
private lemma length_eqRec_splitAt {V : Type*} {H : LoopGraph V} {x y : V}
    (c : Pi1 H x) (k : ℕ) (hy : (c.walk.splitAt k).1 = y) :
    (hy ▸ ReducedWalk.mk (c.isReduced.splitAt_fst k)).walk.length =
      (c.walk.splitAt k).2.1.length := by
  cases hy; rfl
private lemma core_one_le_of_ne_one {V : Type*} {H : LoopGraph V} {x : V} {r : Pi1 H x}
    (hr : r ≠ 1) : 1 ≤ (r.walk.reducedCore r.isReduced).length := by
  rcases LoopGraph.Walk.core_length_one_or_two_le hr with h1 | h2 <;> omega
private lemma hm1 {V : Type*} {H : LoopGraph V} {x y z : V} (s : ReducedWalk H x y)
    (r : ReducedWalk H y z) : s.inv.mul (s.mul r) = r := by
  rw [← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]
private lemma hm2 {V : Type*} {H : LoopGraph V} {x y z : V} (s : ReducedWalk H x y)
    (r : ReducedWalk H x z) : s.mul (s.inv.mul r) = r := by
  rw [← ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.id_mul]
private lemma eq_inv_mul_iff_mul_eq {V : Type*} {H : LoopGraph V} {a b : V} {u : Pi1 H a}
    {v : Pi1 H b} {Q : ReducedWalk H a b} : v = Q.inv.mul (u.mul Q) ↔ u.mul Q = Q.mul v :=
  ⟨fun hv ↦ by rw [hv, ← ReducedWalk.mul_assoc Q Q.inv, ReducedWalk.mul_inv, ReducedWalk.id_mul],
    fun h ↦ by rw [h, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]⟩
private lemma conj_zpow_mul_eq {V : Type*} {H : LoopGraph V} {a b : V} {R A : Pi1 H a}
    {P : ReducedWalk H a b} {z : ℤ} (hA : A = R ^ z) (n : ℤ) :
    P.inv.mul (A.mul P) = ((R ^ n).mul P).inv.mul (A.mul ((R ^ n).mul P)) := by
  have hc : (R ^ n).inv.mul (A.mul (R ^ n)) = A := by
    rw [← Pi1.mul_eq, ← Pi1.inv_eq, ← Pi1.mul_eq, hA, ← zpow_add, add_comm z n, zpow_add,
      ← mul_assoc, inv_mul_cancel, one_mul]
  rw [ReducedWalk.inv_mul_rev]
  calc P.inv.mul (A.mul P)
    _ = P.inv.mul (((R ^ n).inv.mul (A.mul (R ^ n))).mul P) := by rw [hc]
    _ = (P.inv.mul (R ^ n).inv).mul (A.mul ((R ^ n).mul P)) := by
      simp only [ReducedWalk.mul_assoc]
private lemma core_decomp_pi1 {V : Type*} {H : LoopGraph V} {x : V} (r : Pi1 H x) :
    let su := ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced r.isReduced)
    let cu : Pi1 H (r.walk.reducedCoreVertex r.isReduced) :=
      ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore r.isReduced).1
    r = su.mul (cu.mul su.inv) := ReducedWalk.ext <| by
  rw [ReducedWalk.walk_mul, ReducedWalk.walk_mul, LoopGraph.Walk.reduce_append_right,
    ReducedWalk.walk_mk, ReducedWalk.walk_mk, ReducedWalk.walk_inv, ReducedWalk.walk_mk,
    ← LoopGraph.Walk.eq_reducedCore_decomp r.isReduced,
    LoopGraph.Walk.reduce_eq_self_of_isReduced r.isReduced]
private lemma pi1_len1_sq {V : Type*} {H : LoopGraph V} {x : V} {c : Pi1 H x}
    (hc : c.walk.length = 1) : c * c = 1 := by
  cases hcw : c.walk with
  | nil => simp [hcw] at hc
  | cons h r => cases r with
    | cons _ _ => simp [hcw] at hc
    | nil =>
      rw [show c = ReducedWalk.singleLoop h from ReducedWalk.ext
        (hcw.trans (ReducedWalk.walk_singleLoop h).symm), ReducedWalk.singleLoop_mul_self]
private lemma cy_of_core_two {V : Type*} {H : LoopGraph V} {x : V} {c : Pi1 H x}
    (hc : c.walk.IsReducedCore) (h2 : 2 ≤ c.walk.length) :
    c.walk.IsCyclicallyReduced ∧ c * c ≠ 1 := by
  have hcy := hc.isCyclicallyReduced_of_two_le h2; refine ⟨hcy, fun hsq ↦ ?_⟩
  have hlen := congrArg (fun z : Pi1 H x ↦ z.walk.length) hsq
  rw [Pi1.mul_eq, ReducedWalk.walk_mul, LoopGraph.Walk.reduce_eq_self_of_isReduced hcy.2,
    LoopGraph.Walk.length_append, Pi1.walk_one, LoopGraph.Walk.length_nil] at hlen; omega
private lemma loop_conj_witness_eq {nH : ℕ} {H : LoopGraph (Fin nH)} {x₀ x₁ y₀ y₁ : Fin nH}
    (h : y₀ = y₁) (c : Pi1 H y₀) (su : ReducedWalk H x₀ y₀) (sv : ReducedWalk H x₁ y₁)
    (Q' : ReducedWalk H y₀ y₁) (Q : ReducedWalk H x₀ x₁)
    (hQ : Q = su.mul (Q'.mul sv.inv)) (hcases : Q' = h ▸ (1 : Pi1 H y₀) ∨ Q' = h ▸ c) :
    ∃ svInv : ReducedWalk H y₀ x₁, encodeHWalk svInv.walk = encodeHWalk sv.inv.walk ∧
      ((Q' = h ▸ (1 : Pi1 H y₀) ∧ Q = su.mul svInv) ∨
        (Q' = h ▸ c ∧ Q = su.mul (c.mul svInv))) := by
  subst h; rcases hcases with rfl | rfl
  · exact ⟨sv.inv, rfl, Or.inl ⟨rfl, by simpa [Pi1.one_eq] using hQ⟩⟩
  · exact ⟨sv.inv, rfl, Or.inr ⟨rfl, hQ⟩⟩
end SCSSpecHelpers

private lemma nonTriv_exists_validIdx (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    (q : Fin I.graph.1) {e₀ : ℕ} (he₀_eq : scsFirstNeOneEdge I q.1 = e₀)
    (he₀_lt : e₀ < I.graph.1 * I.graph.1) (hact₀ : activeEdgeBool I q.1 e₀ = true)
    (hne₀ : hWalkIsIdBits I.target.1 (stepLoopAlphaBits I q.1 e₀) = false)
    (Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩))
    (hQ : IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
      (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q) :
    ∃ idx < scsCandBound I q.1, scsIsValidCand I q.1 idx = true := by
  let nH := I.target.1; let H := I.target.2
  let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
  let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
  obtain ⟨_, _, hadj₀, _, _, hAu₀, hBv₀⟩ :=
    activeEdge_exists_compStepLoop I q hα hβ he₀_lt hact₀
  let C₀ := compStepLoop I q hadj₀
  let u₀ : Pi1 H (αq root) := ReducedWalk.ofWalk (mapWalk αq C₀)
  let v₀ : Pi1 H (βq root) := ReducedWalk.ofWalk (mapWalk βq C₀)
  have hu₀_bits : stepLoopAlphaBits I q.1 e₀ = encodeHWalk u₀.walk := hAu₀
  have hv₀_bits : stepLoopBetaBits I q.1 e₀ = encodeHWalk v₀.walk := hBv₀
  have hu₀_ne : u₀ ≠ 1 := fun h1 ↦ by
    have := (hWalkIsIdBits_encodeHWalk u₀).mpr h1; rw [← hu₀_bits, hne₀] at this; cases this
  have hsol₀ : u₀.mul Q = Q.mul v₀ :=
    eq_inv_mul_iff_mul_eq.mp ((isTopologicallyValid_iff.mp hQ) C₀)
  have hv₀_ne : v₀ ≠ 1 := fun h1 ↦ hu₀_ne <| by
    rw [h1, Pi1.one_eq, ReducedWalk.mul_id] at hsol₀
    exact ReducedWalk.mul_right_cancel Q (hsol₀.trans (ReducedWalk.id_mul Q).symm)
  have hv₀_bits_f : hWalkIsIdBits nH (stepLoopBetaBits I q.1 e₀) = false :=
    Bool.eq_false_iff.mpr fun ht ↦ hv₀_ne ((hWalkIsIdBits_encodeHWalk v₀).mp (hv₀_bits ▸ ht))
  let yu := u₀.walk.reducedCoreVertex u₀.isReduced
  let yv := v₀.walk.reducedCoreVertex v₀.isReduced
  let su := ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced u₀.isReduced)
  let cu : Pi1 H yu := ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore u₀.isReduced).1
  let sv := ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced v₀.isReduced)
  let cv : Pi1 H yv := ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore v₀.isReduced).1
  obtain ⟨_, hsu_b, hcu_b⟩ := hWalkCore_decomp_encodeHWalk u₀
  obtain ⟨_, hsv_b, hcv_b⟩ := hWalkCore_decomp_encodeHWalk v₀
  have hsu_eq : hWalkCoreStemBits nH (stepLoopAlphaBits I q.1 e₀) = encodeHWalk su.walk :=
    hu₀_bits ▸ hsu_b
  have hcu_eq : hWalkCoreBits nH (stepLoopAlphaBits I q.1 e₀) = encodeHWalk cu.walk :=
    hu₀_bits ▸ hcu_b
  have hsv_eq : hWalkCoreStemBits nH (stepLoopBetaBits I q.1 e₀) = encodeHWalk sv.walk :=
    hv₀_bits ▸ hsv_b
  have hcv_eq : hWalkCoreBits nH (stepLoopBetaBits I q.1 e₀) = encodeHWalk cv.walk :=
    hv₀_bits ▸ hcv_b
  have hcu_len_b : hWalkLenBits nH (hWalkCoreBits nH (stepLoopAlphaBits I q.1 e₀)) =
      cu.walk.length := by rw [hcu_eq, hWalkLenBits_encodeHWalk]
  have hcv_len_b : hWalkLenBits nH (hWalkCoreBits nH (stepLoopBetaBits I q.1 e₀)) =
      cv.walk.length := by rw [hcv_eq, hWalkLenBits_encodeHWalk]
  have hcu_core : cu.walk.IsReducedCore := LoopGraph.Walk.reducedCore_isReducedCore u₀.isReduced
  have hcv_core : cv.walk.IsReducedCore := LoopGraph.Walk.reducedCore_isReducedCore v₀.isReduced
  have hu₀_de : u₀ = su.mul (cu.mul su.inv) := core_decomp_pi1 u₀
  have hv₀_de : v₀ = sv.mul (cv.mul sv.inv) := core_decomp_pi1 v₀
  have hcu_ne : cu ≠ 1 := fun h1 ↦ hu₀_ne (by simp [hu₀_de, h1, Pi1.one_eq])
  have hcv_ne : cv ≠ 1 := fun h1 ↦ hv₀_ne (by simp [hv₀_de, h1, Pi1.one_eq])
  let Q' := su.inv.mul (Q.mul sv)
  have hQ_eq : Q = su.mul (Q'.mul sv.inv) := by
    simp only [Q', ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id, hm2]
  have hconj : cu.mul Q' = Q'.mul cv := by
    have hs := hsol₀; rw [hu₀_de, hv₀_de] at hs
    have h1 := congrArg (fun z ↦ su.inv.mul (z.mul sv)) hs
    simpa only [Q', ReducedWalk.mul_assoc, hm1 su, ReducedWalk.inv_mul,
      ReducedWalk.mul_id] using h1
  rcases LoopGraph.Walk.core_length_one_or_two_le hu₀_ne with hcu1 | hcu2
  · change cu.walk.length = 1 at hcu1
    have hcv_sq : cv * cv = 1 := ReducedWalk.mul_left_cancel Q' <| by
      rw [Pi1.mul_eq, ← ReducedWalk.mul_assoc, ← hconj, ReducedWalk.mul_assoc, ← hconj,
        ← ReducedWalk.mul_assoc, ← Pi1.mul_eq, pi1_len1_sq hcu1, Pi1.one_eq, ReducedWalk.id_mul]
      exact (ReducedWalk.mul_id Q').symm
    have hcv1 : cv.walk.length = 1 :=
      (LoopGraph.Walk.core_length_one_or_two_le hv₀_ne).resolve_right fun h2 ↦
        (cy_of_core_two hcv_core h2).2 hcv_sq
    obtain ⟨hy, _, hQ'_cases⟩ := LoopGraph.loop_conj_cases cu cv hcu1 hcv1 Q' hconj
    have hstart : listBoolEq (hWalkStartBits nH (encodeHWalk cu.walk))
        (hWalkStartBits nH (encodeHWalk cv.walk)) = true := by
      rw [listBoolEq_eq_true_iff, hWalkStartBits_encodeHWalk, hWalkStartBits_encodeHWalk, hy]
    have hsv_r : hWalkRevBits nH (encodeHWalk sv.walk) = encodeHWalk sv.inv.walk := by
      rw [hWalkRevBits_encodeHWalk, ReducedWalk.walk_inv]
    obtain ⟨svInv, hsv_inv_b, hQ_01⟩ :=
      loop_conj_witness_eq hy cu su sv Q' Q hQ_eq hQ'_cases
    rcases hQ_01 with ⟨_, hQ0⟩ | ⟨_, hQ1⟩
    · refine ⟨0, ?_, ?_⟩
      · rw [scsCandBound_def, he₀_eq]; change _ < if decide (hWalkLenBits nH _ = 1) then _ else _
        rw [hcu_len_b, hcu1]; simp
      · have hcand0 : scsCandAt I q.1 0 = encodeHWalk Q.walk := by
          rw [scsCandAt_def]; dsimp only; rw [he₀_eq]
          change (if decide (hWalkLenBits nH _ = 1) then _ else _) = _
          rw [hcu_len_b, hcu1]; simp only [decide_true, ↓reduceIte]
          rw [hsu_eq, hsv_eq, hsv_r, ← hsv_inv_b, hWalkMulBits_encodeHWalk, hQ0]
        rw [scsIsValidCand_def]; dsimp only; rw [he₀_eq]
        change (decide (e₀ < _) && !(hWalkIsIdBits nH _) &&
          (if decide (hWalkLenBits nH _ = 1) then _ else _) && _) = true
        rw [hcu_len_b, hcv_len_b, hcu1, hcv1, hcu_eq, hcv_eq,
          show decide (1 = 1) = true from rfl, decide_eq_true he₀_lt, hv₀_bits_f, hstart, hcand0,
          (isSimulConjSolBits_eq_true_iff I hα hβ q Q).mpr hQ]
        rfl
    · refine ⟨1, ?_, ?_⟩
      · rw [scsCandBound_def, he₀_eq]; change _ < if decide (hWalkLenBits nH _ = 1) then _ else _
        rw [hcu_len_b, hcu1]; simp
      · have hcand1 : scsCandAt I q.1 1 = encodeHWalk Q.walk := by
          rw [scsCandAt_def]; dsimp only; rw [he₀_eq]
          change (if decide (hWalkLenBits nH _ = 1) then _ else _) = _
          rw [hcu_len_b, hcu1]
          simp only [decide_true, show decide (1 = 0) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          rw [hsu_eq, hcu_eq, hsv_eq, hsv_r, ← hsv_inv_b, hWalkMulBits_encodeHWalk,
            hWalkMulBits_encodeHWalk, hQ1]
        rw [scsIsValidCand_def]; dsimp only; rw [he₀_eq]
        change (decide (e₀ < _) && !(hWalkIsIdBits nH _) &&
          (if decide (hWalkLenBits nH _ = 1) then _ else _) && _) = true
        rw [hcu_len_b, hcv_len_b, hcu1, hcv1, hcu_eq, hcv_eq,
          show decide (1 = 1) = true from rfl, decide_eq_true he₀_lt, hv₀_bits_f, hstart, hcand1,
          (isSimulConjSolBits_eq_true_iff I hα hβ q Q).mpr hQ]
        rfl
  · change 2 ≤ cu.walk.length at hcu2
    have hcu_cy : cu.walk.IsCyclicallyReduced := hcu_core.isCyclicallyReduced_of_two_le hcu2
    have hcv2 : 2 ≤ cv.walk.length :=
      (LoopGraph.Walk.core_length_one_or_two_le hv₀_ne).resolve_left fun hcv1 ↦
        (cy_of_core_two hcu_core hcu2).2 <| ReducedWalk.mul_right_cancel Q' <| by
          change cv.walk.length = 1 at hcv1
          rw [Pi1.mul_eq, ReducedWalk.mul_assoc, hconj, ← ReducedWalk.mul_assoc, hconj,
            ReducedWalk.mul_assoc, ← Pi1.mul_eq, pi1_len1_sq hcv1, Pi1.one_eq, ReducedWalk.mul_id]
          exact (ReducedWalk.id_mul Q').symm
    obtain ⟨n, k, hk, hk_lt, hQ'_form⟩ := LoopGraph.conj_cyclicallyReduced_structure hcu_cy
      (hcv_core.isCyclicallyReduced_of_two_le hcv2) hcu2 hconj
    let p : ReducedWalk H yu yv := hk ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst k)
    have hcu_ne1 : cu.walk.length ≠ 1 := by omega
    have hpref_b : hWalkPrefixBits nH (encodeHWalk cu.walk) k = encodeHWalk p.walk := by
      rw [hWalkPrefixBits_encodeHWalk cu.walk hk_lt.le, ← encodeHWalk_eqRec_splitAt cu k hk]
    have hend_b : listBoolEq (hWalkEndBits nH (hWalkPrefixBits nH (encodeHWalk cu.walk) k))
        (hWalkStartBits nH (encodeHWalk cv.walk)) = true := by
      rw [hpref_b, listBoolEq_eq_true_iff, hWalkEndBits_encodeHWalk, hWalkStartBits_encodeHWalk]
    have hsv_r : hWalkRevBits nH (encodeHWalk sv.walk) = encodeHWalk sv.inv.walk := by
      rw [hWalkRevBits_encodeHWalk, ReducedWalk.walk_inv]
    by_cases he₁ : scsFirstNonCommEdge I q.1 = I.graph.1 * I.graph.1
    · have hcomm : ∀ (eIdx : ℕ), eIdx < I.graph.1 * I.graph.1 →
          activeEdgeBool I q.1 eIdx = true → ∀ (A : Pi1 H (αq root)),
          stepLoopAlphaBits I q.1 eIdx = encodeHWalk A.walk → A * u₀ = u₀ * A := by
        intro eIdx he hact A hAb
        have hft := (firstTrueIdx_eq_bound_iff _ _ (I, q.1)).mp
          (scsFirstNonCommEdge_def I q.1 ▸ he₁) eIdx he
        dsimp only at hft; rw [hact, Bool.true_and, Bool.not_eq_false'] at hft
        rw [he₀_eq, hAu₀, hAb, hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk,
          listBoolEq_eq_true_iff] at hft
        exact ReducedWalk.ext (eq_of_heq (encodeHWalk_injective hft).2.2)
      let Q₀ : ReducedWalk H (αq root) (βq root) := su.mul (p.mul sv.inv)
      have hQ₀_eq : Q₀ = (u₀ ^ (-n)).mul Q := by
        have hu_zn : u₀ ^ (-n) = su.mul ((cu ^ (-n) : Pi1 H yu).mul su.inv) := by
          conv_lhs => rw [hu₀_de]; exact LoopGraph.Pi1.conj_zpow su cu (-n)
        rw [hu_zn, hQ_eq, hQ'_form]; dsimp only [Q₀]; simp only [ReducedWalk.mul_assoc]
        rw [hm1 su, ← ReducedWalk.mul_assoc (cu ^ (-n)), ← Pi1.mul_eq, ← zpow_add,
          neg_add_cancel, zpow_zero, Pi1.one_eq, ReducedWalk.id_mul]
      have hQ₀_valid : IsTopologicallyValid (compSubgraph I.graph.2 q) H αq βq root Q₀ := by
        rw [isTopologicallyValid_iff_fundamentalCycles (bfsTree_le I q) (bfsTree_isTree I q)]
        intro e
        have he_adj : (compSubgraph I.graph.2 q).Adj e.1.out.1 e.1.out.2 :=
          coTree_le (compSubgraph I.graph.2 q) (bfsTree I q)
            ((mem_edgeSet _).mp (by rw [Sym2.mk_fst_out_snd_out]; exact e.2))
        have hbits := stepLoop_bits_eq I q hα hβ he_adj
        rw [compStepLoop_eq_rootedFundamentalCycle I q e he_adj] at hbits
        have hco := hcomm _ hbits.1 hbits.2.1 _ hbits.2.2.1
        have hQe := eq_inv_mul_iff_mul_eq.mp ((isTopologicallyValid_iff.mp hQ)
          (SimpleGraph.rootedFundamentalCycle (bfsTree_le I q) (bfsTree_isTree I q) root e))
        exact eq_inv_mul_iff_mul_eq.mpr <| by
          rw [hQ₀_eq, ← ReducedWalk.mul_assoc, ← Pi1.mul_eq, Commute.zpow_right hco (-n),
            Pi1.mul_eq, ReducedWalk.mul_assoc, hQe, ← ReducedWalk.mul_assoc]
      have hcandk : scsCandAt I q.1 k = encodeHWalk Q₀.walk := by
        rw [scsCandAt_def]; dsimp only; rw [he₀_eq]
        change (if decide (hWalkLenBits nH _ = 1) then _ else _) = _
        rw [hcu_len_b, decide_eq_false hcu_ne1]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true he₁]
        rw [hsu_eq, hcu_eq, hpref_b, hsv_eq, hsv_r, hWalkMulBits_encodeHWalk,
          hWalkMulBits_encodeHWalk]
      refine ⟨k, ?_, ?_⟩
      · rw [scsCandBound_def]; dsimp only; rw [he₀_eq]
        dsimp only [nH] at hcu_len_b
        simpa [hcu_len_b, hcu_ne1, he₁] using hk_lt
      · rw [scsIsValidCand_def]; dsimp only; rw [he₀_eq]
        change (decide (e₀ < _) && !(hWalkIsIdBits nH _) &&
          (if decide (hWalkLenBits nH _ = 1) then _ else _) && _) = true
        rw [hcu_len_b, hcv_len_b, hcu_eq, hcv_eq, decide_eq_false hcu_ne1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_eq_of_lt hk_lt, hend_b, hcandk, decide_eq_true he₀_lt, hv₀_bits_f,
          decide_eq_true hcv2, (isSimulConjSolBits_eq_true_iff I hα hβ q Q₀).mpr hQ₀_valid]
        rfl
    · have hspec₁ := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦
          p.1.graph.1 * p.1.graph.1)
        (P := fun r ↦ activeEdgeBool r.1.1 r.1.2 r.2 &&
          !(listBoolEq (hWalkMulBits r.1.1.target.1 (stepLoopAlphaBits r.1.1 r.1.2 r.2)
              (stepLoopAlphaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2)))
            (hWalkMulBits r.1.1.target.1
              (stepLoopAlphaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2))
              (stepLoopAlphaBits r.1.1 r.1.2 r.2))))
        (x := (I, q.1)) (by
          by_contra hnone
          exact he₁ ((scsFirstNonCommEdge_def I q.1).trans
            ((firstTrueIdx_eq_bound_iff _ _ (I, q.1)).mpr fun i hi ↦
              Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, hi, ht⟩)))
      let e₁ := scsFirstNonCommEdge I q.1
      have he₁_lt : e₁ < I.graph.1 * I.graph.1 := by
        simpa [e₁, scsFirstNonCommEdge_def] using hspec₁.1
      have hnc_b := hspec₁.2.1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc_b
      obtain ⟨_, _, hadj₁, _, _, hAu₁, hBv₁⟩ :=
        activeEdge_exists_compStepLoop I q hα hβ he₁_lt
          (by simpa [e₁, scsFirstNonCommEdge_def] using hnc_b.1)
      let C₁ := compStepLoop I q hadj₁
      let u₁ : Pi1 H (αq root) := ReducedWalk.ofWalk (mapWalk αq C₁)
      let v₁ : Pi1 H (βq root) := ReducedWalk.ofWalk (mapWalk βq C₁)
      have hnc_u : u₁ * u₀ ≠ u₀ * u₁ := fun hc ↦ by
        have hcb : listBoolEq (hWalkMulBits nH (stepLoopAlphaBits I q.1 e₁)
            (stepLoopAlphaBits I q.1 (scsFirstNeOneEdge I q.1)))
          (hWalkMulBits nH (stepLoopAlphaBits I q.1 (scsFirstNeOneEdge I q.1))
            (stepLoopAlphaBits I q.1 e₁)) = false := by
          simpa [e₁, scsFirstNonCommEdge_def] using hnc_b.2
        rw [he₀_eq, hAu₁, hAu₀, hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk,
          ← Pi1.mul_eq, ← Pi1.mul_eq] at hcb
        change listBoolEq (encodeHWalk (u₁ * u₀).walk) (encodeHWalk (u₀ * u₁).walk) = false at hcb
        rw [hc] at hcb
        exact Bool.false_ne_true (hcb.symm.trans ((listBoolEq_eq_true_iff _ _).mpr rfl))
      let A := su.inv.mul (u₁.mul su); let B := sv.inv.mul (v₁.mul sv)
      have hnc_A : A * cu ≠ cu * A := fun hc ↦ hnc_u <| by
        have h1 := congrArg (fun z : Pi1 H yu ↦ su.mul (z.mul su.inv)) hc
        simp only [A, Pi1.mul_eq, ReducedWalk.mul_assoc, hm2, ReducedWalk.mul_inv,
          ReducedWalk.mul_id] at h1
        rw [Pi1.mul_eq, Pi1.mul_eq, hu₀_de]; simpa only [ReducedWalk.mul_assoc] using h1
      have hconj_AB : (cu ^ n).inv.mul (A.mul (cu ^ n)) = p.mul (B.mul p.inv) := by
        have hsol₁ := eq_inv_mul_iff_mul_eq.mp ((isTopologicallyValid_iff.mp hQ) C₁)
        rw [hQ_eq, hQ'_form] at hsol₁
        have h1 := congrArg (fun z ↦ (su.mul (cu ^ n)).inv.mul (z.mul (sv.mul p.inv))) hsol₁
        change _ = _ at h1; simpa only [cu, p, A, B, ReducedWalk.inv_mul_rev,
          ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.mul_id, hm1] using h1
      have hn_bnd := LoopGraph.zpow_conj_natAbs_le_of_eq hcu_cy hcu2 hnc_A hconj_AB
      have hp_lt : p.walk.length < cu.walk.length := by
        rw [length_eqRec_splitAt cu k hk, LoopGraph.Walk.length_splitAt_fst]
        exact (Nat.min_le_left _ _).trans_lt hk_lt
      have hM_eq : scsShiftM I q.1 = A.walk.length + B.walk.length + cu.walk.length + 1 := by
        rw [scsShiftM_def]; dsimp only
        rw [he₀_eq, show scsFirstNonCommEdge I q.1 = e₁ from rfl]
        change hWalkLenBits nH _ + hWalkLenBits nH _ + hWalkLenBits nH _ + 1 = _
        rw [hsu_eq, hsv_eq, hcu_eq, hAu₁, hBv₁, hWalkRevBits_encodeHWalk su.walk,
          ← ReducedWalk.walk_inv su, hWalkRevBits_encodeHWalk sv.walk, ← ReducedWalk.walk_inv sv,
          hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk,
          hWalkMulBits_encodeHWalk, hWalkLenBits_encodeHWalk, hWalkLenBits_encodeHWalk,
          hWalkLenBits_encodeHWalk]
      let M := scsShiftM I q.1
      have hn_le_M : n.natAbs ≤ M := by omega
      let i := (n + M).toNat
      have hi_lt : i < 2 * M + 1 := by omega
      have hi_eq : (i : ℤ) - M = n := by omega
      let idx := i * cu.walk.length + k
      have hidx_lt : idx < scsCandBound I q.1 := by
        rw [scsCandBound_def]; dsimp only; rw [he₀_eq]
        change idx < if decide (hWalkLenBits nH _ = 1) then _ else _
        rw [hcu_len_b, decide_eq_false hcu_ne1, decide_eq_false he₁]
        exact add_mul_lt_mul hi_lt hk_lt
      have hidx_div : idx / cu.walk.length = i := mul_add_div_eq hk_lt
      have hidx_mod : idx % cu.walk.length = k := mul_add_mod_eq hk_lt
      have hcand_idx : scsCandAt I q.1 idx = encodeHWalk Q.walk := by
        rw [scsCandAt_def]; dsimp only; rw [he₀_eq]
        change (if decide (hWalkLenBits nH _ = 1) then _ else _) = _
        rw [hcu_len_b, decide_eq_false hcu_ne1, decide_eq_false he₁]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hidx_div, hidx_mod, hsu_eq, hcu_eq, hsv_eq, hsv_r,
          hWalkZPowDiffBits_encodeHWalk cu i M, hi_eq, hpref_b,
          hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk,
          ← hQ'_form, ← hQ_eq]
      refine ⟨idx, hidx_lt, ?_⟩
      rw [scsIsValidCand_def]; dsimp only; rw [he₀_eq]
      change (decide (e₀ < _) && !(hWalkIsIdBits nH _) &&
        (if decide (hWalkLenBits nH _ = 1) then _ else _) && _) = true
      rw [hcu_len_b, hcv_len_b, hcu_eq, hcv_eq, decide_eq_false hcu_ne1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hidx_mod, hend_b, hcand_idx, decide_eq_true he₀_lt, hv₀_bits_f,
        decide_eq_true hcv2, (isSimulConjSolBits_eq_true_iff I hα hβ q Q).mpr hQ]
      rfl

private lemma validIdx_extract_witness (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    (q : Fin I.graph.1) {e₀ : ℕ} (he₀_eq : scsFirstNeOneEdge I q.1 = e₀)
    (he₀_lt : e₀ < I.graph.1 * I.graph.1) (hact₀ : activeEdgeBool I q.1 e₀ = true)
    (hne₀ : hWalkIsIdBits I.target.1 (stepLoopAlphaBits I q.1 e₀) = false)
    {idx : ℕ} (hidx_lt : idx < scsCandBound I q.1) (hval : scsIsValidCand I q.1 idx = true) :
    ∃ P : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
        (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
      scsCandAt I q.1 idx = encodeHWalk P.walk ∧
      IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
        (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ P := by
  let nH := I.target.1; let H := I.target.2
  let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
  let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
  obtain ⟨_, _, hadj₀, _, _, hAu₀, hBv₀⟩ :=
    activeEdge_exists_compStepLoop I q hα hβ he₀_lt hact₀
  let u₀ : Pi1 H (αq root) := ReducedWalk.ofWalk (mapWalk αq (compStepLoop I q hadj₀))
  let v₀ : Pi1 H (βq root) := ReducedWalk.ofWalk (mapWalk βq (compStepLoop I q hadj₀))
  have hu₀_bits : stepLoopAlphaBits I q.1 e₀ = encodeHWalk u₀.walk := hAu₀
  have hv₀_bits : stepLoopBetaBits I q.1 e₀ = encodeHWalk v₀.walk := hBv₀
  have hu₀_ne : u₀ ≠ 1 := fun h1 ↦ by
    have := (hWalkIsIdBits_encodeHWalk u₀).mpr h1; rw [← hu₀_bits, hne₀] at this; cases this
  let yu := u₀.walk.reducedCoreVertex u₀.isReduced
  let yv := v₀.walk.reducedCoreVertex v₀.isReduced
  let su := ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced u₀.isReduced)
  let cu : Pi1 H yu := ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore u₀.isReduced).1
  let sv := ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced v₀.isReduced)
  let cv : Pi1 H yv := ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore v₀.isReduced).1
  obtain ⟨_, hsu_b, hcu_b⟩ := hWalkCore_decomp_encodeHWalk u₀
  obtain ⟨_, hsv_b, hcv_b⟩ := hWalkCore_decomp_encodeHWalk v₀
  have hsu_eq : hWalkCoreStemBits nH (stepLoopAlphaBits I q.1 e₀) = encodeHWalk su.walk :=
    hu₀_bits ▸ hsu_b
  have hcu_eq : hWalkCoreBits nH (stepLoopAlphaBits I q.1 e₀) = encodeHWalk cu.walk :=
    hu₀_bits ▸ hcu_b
  have hsv_eq : hWalkCoreStemBits nH (stepLoopBetaBits I q.1 e₀) = encodeHWalk sv.walk :=
    hv₀_bits ▸ hsv_b
  have hcv_eq : hWalkCoreBits nH (stepLoopBetaBits I q.1 e₀) = encodeHWalk cv.walk :=
    hv₀_bits ▸ hcv_b
  have hcu_len_b : hWalkLenBits nH (hWalkCoreBits nH (stepLoopAlphaBits I q.1 e₀)) =
      cu.walk.length := by rw [hcu_eq, hWalkLenBits_encodeHWalk]
  have hsv_r : hWalkRevBits nH (encodeHWalk sv.walk) = encodeHWalk sv.inv.walk := by
    rw [hWalkRevBits_encodeHWalk, ReducedWalk.walk_inv]
  rw [scsIsValidCand_def] at hval; dsimp only at hval; rw [he₀_eq] at hval
  change (decide (e₀ < _) && !(hWalkIsIdBits nH _) &&
    (if decide (hWalkLenBits nH _ = 1) then _ else _) && _) = true at hval
  rw [hcu_len_b, hcu_eq, hcv_eq] at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨_, _⟩, hep⟩, hsol⟩
  by_cases hcu1 : cu.walk.length = 1
  · simp only [hcu1, decide_true, ↓reduceIte, Bool.and_eq_true, listBoolEq_eq_true_iff] at hep
    rw [hWalkStartBits_encodeHWalk, hWalkStartBits_encodeHWalk] at hep
    have hy : yu = yv := encodeHVertex_injective nH hep.2
    let svInv : ReducedWalk H yu (βq root) := hy.symm ▸ sv.inv
    have hsv_inv_b : encodeHWalk svInv.walk = encodeHWalk sv.inv.walk :=
      encodeHWalk_eqRec_start hy.symm sv.inv
    let P : ReducedWalk H (αq root) (βq root) :=
      if idx = 0 then su.mul svInv else su.mul (cu.mul svInv)
    have hP_b : scsCandAt I q.1 idx = encodeHWalk P.walk := by
      rw [scsCandAt_def]; dsimp only [P]; rw [he₀_eq]
      change (if decide (hWalkLenBits nH _ = 1) then _ else _) = _
      rw [hcu_len_b, hcu1, show decide (1 = 1) = true from rfl]
      by_cases h0 : idx = 0
      · simp only [h0, decide_true, ↓reduceIte]
        rw [hsu_eq, hsv_eq, hsv_r, ← hsv_inv_b, hWalkMulBits_encodeHWalk]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hsu_eq, hcu_eq, hsv_eq, hsv_r, ← hsv_inv_b, hWalkMulBits_encodeHWalk,
          hWalkMulBits_encodeHWalk]
    exact ⟨P, hP_b, (isSimulConjSolBits_eq_true_iff I hα hβ q P).mp (hP_b ▸ hsol)⟩
  · have hcu2 : 2 ≤ cu.walk.length := by
      have := core_one_le_of_ne_one hu₀_ne; change 1 ≤ cu.walk.length at this; omega
    have hcu_pos : 0 < cu.walk.length := by omega
    have hk_lt : idx % cu.walk.length < cu.walk.length := Nat.mod_lt _ hcu_pos
    rw [decide_eq_false hcu1] at hep
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, listBoolEq_eq_true_iff] at hep
    rw [hWalkPrefixBits_encodeHWalk cu.walk hk_lt.le,
      hWalkEndBits_encodeHWalk, hWalkStartBits_encodeHWalk] at hep
    have hy : (cu.walk.splitAt (idx % cu.walk.length)).1 = yv := encodeHVertex_injective nH hep.2
    let p : ReducedWalk H yu yv :=
      hy ▸ ReducedWalk.mk (cu.isReduced.splitAt_fst (idx % cu.walk.length))
    have hpref_b : hWalkPrefixBits nH (encodeHWalk cu.walk) (idx % cu.walk.length) =
        encodeHWalk p.walk := by
      rw [hWalkPrefixBits_encodeHWalk cu.walk hk_lt.le,
        ← encodeHWalk_eqRec_splitAt cu (idx % cu.walk.length) hy]
    by_cases he₁ : scsFirstNonCommEdge I q.1 = I.graph.1 * I.graph.1
    · have hidx_eq : idx % cu.walk.length = idx := by
        rw [scsCandBound_def] at hidx_lt; dsimp only at hidx_lt; rw [he₀_eq] at hidx_lt
        change idx < if decide (hWalkLenBits nH _ = 1) then _ else _ at hidx_lt
        rw [hcu_len_b, decide_eq_false hcu1, decide_eq_true he₁] at hidx_lt
        exact Nat.mod_eq_of_lt hidx_lt
      let P : ReducedWalk H (αq root) (βq root) := su.mul (p.mul sv.inv)
      have hP_b : scsCandAt I q.1 idx = encodeHWalk P.walk := by
        rw [scsCandAt_def]; dsimp only [P]; rw [he₀_eq]
        change (if decide (hWalkLenBits nH _ = 1) then _ else _) = _
        rw [hcu_len_b, decide_eq_false hcu1]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true he₁]
        rw [hsu_eq, hcu_eq, ← hidx_eq, hpref_b, hsv_eq, hsv_r, hWalkMulBits_encodeHWalk,
          hWalkMulBits_encodeHWalk]
      exact ⟨P, hP_b, (isSimulConjSolBits_eq_true_iff I hα hβ q P).mp (hP_b ▸ hsol)⟩
    · let M := scsShiftM I q.1; let i := idx / cu.walk.length
      let P : ReducedWalk H (αq root) (βq root) :=
        su.mul (((cu ^ ((i : ℤ) - M)).mul p).mul sv.inv)
      have hP_b : scsCandAt I q.1 idx = encodeHWalk P.walk := by
        rw [scsCandAt_def]; dsimp only [P]; rw [he₀_eq]
        change (if decide (hWalkLenBits nH _ = 1) then _ else _) = _
        rw [hcu_len_b, decide_eq_false hcu1]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false he₁]
        rw [hsu_eq, hcu_eq, hsv_eq, hsv_r, hWalkZPowDiffBits_encodeHWalk cu i M, hpref_b,
          hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk]
      exact ⟨P, hP_b, (isSimulConjSolBits_eq_true_iff I hα hβ q P).mp (hP_b ▸ hsol)⟩

private lemma encodeHWalk_eqRec_rw_endpoints {nH : ℕ} {H : LoopGraph (Fin nH)} {a a' b b' : Fin nH}
    (ha : a = a') (hb : b = b') (P : ReducedWalk H a b) :
    encodeHWalk (ha ▸ hb ▸ P : ReducedWalk H a' b').walk = encodeHWalk P.walk := by
  cases ha; cases hb; rfl

/-- Exact reachability equivalence for `hasTargetWalkBool`: `I.alpha q` and `I.beta q` are joined
by a walk in `I.target` iff `hasTargetWalkBool I q.1 = true`. -/
theorem hasTargetWalkBool_eq_true_iff (I : HomReconfInstance) (q : Fin I.graph.1) :
    hasTargetWalkBool I q.1 = true ↔ I.target.2.Reachable (I.alpha q) (I.beta q) := by
  rw [hasTargetWalkBool_def, alphaColorIdx_eq I q, betaColorIdx_eq I q]
  exact targetReachableBool_eq_true_iff I (I.alpha q) (I.beta q)

/-- Witness extraction for Case `3`: whenever `I.target.2.Reachable (I.alpha q) (I.beta q)`,
`targetWalkWitnessBits I q.1` encodes a reduced walk in `I.target` from `I.alpha q` to
`I.beta q`. -/
theorem targetWalkWitnessBits_spec (I : HomReconfInstance) (q : Fin I.graph.1)
    (hr : I.target.2.Reachable (I.alpha q) (I.beta q)) :
    ∃ P : ReducedWalk I.target.2 (I.alpha q) (I.beta q),
      targetWalkWitnessBits I q.1 = encodeHWalk P.walk := by
  obtain ⟨w, _, hw_b⟩ := targetBfsWalkBits_spec I hr
  refine ⟨ReducedWalk.ofWalk w, ?_⟩
  rw [targetWalkWitnessBits_def, alphaColorIdx_eq I q, betaColorIdx_eq I q, hw_b,
    hWalkReduceBits_encodeHWalk, ReducedWalk.walk_ofWalk]

/-- **Main SCS solver specification (`scsMode_spec`)**: `scsMode I q.1` matches all four
`TopoValidClass` cases for `compSubgraph I.graph.2 q`, providing exact `(I.target.1 + 1)`-bit
witness `P` in cases `1`, `2`, `3` and primitive root `R` in case `2`. -/
theorem scsMode_spec (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1) :
    scsMode I q.1 ≤ 3 ∧
    (scsMode I q.1 = 0 →
      ∀ Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
        (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
      ¬IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
        (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q) ∧
    (scsMode I q.1 = 1 →
      ∃ P : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
        (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
      scsWitnessBits I q.1 = encodeHWalk P.walk ∧
      ∀ Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
          (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
        IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q ↔ Q = P) ∧
    (scsMode I q.1 = 2 →
      ∃ (R : Pi1 I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩))
        (P : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
          (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩)),
      R ≠ 1 ∧ scsRootBits I q.1 = encodeHWalk R.walk ∧
      scsWitnessBits I q.1 = encodeHWalk P.walk ∧
      ∀ Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
          (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
        IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q ↔
          ∃ n : ℤ, Q = (R ^ n).mul P) ∧
    (scsMode I q.1 = 3 →
      (∃ P : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
          (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
        scsWitnessBits I q.1 = encodeHWalk P.walk ∧
        IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ P) ∧
      ∀ Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
        (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
      IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
        (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q) := by
  let nH := I.target.1; let H := I.target.2
  let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
  let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
  let N := I.graph.1 * I.graph.1
  by_cases he₀ : scsFirstNeOneEdge I q.1 = N
  · have hallA : ∀ eIdx < N, activeEdgeBool I q.1 eIdx = true →
        hWalkIsIdBits nH (stepLoopAlphaBits I q.1 eIdx) = true := fun eIdx he hact ↦ by
      have hf := (firstTrueIdx_eq_bound_iff _ _ (I, q.1)).mp
        (scsFirstNeOneEdge_def I q.1 ▸ he₀) eIdx he
      dsimp only at hf; rw [hact, Bool.true_and, Bool.not_eq_false'] at hf; exact hf
    have hevA : ∀ e : ((compSubgraph I.graph.2 q).coTree (bfsTree I q)).edgeSet,
        ReducedWalk.ofWalk (mapWalk αq
          (SimpleGraph.rootedFundamentalCycle (bfsTree_le I q) (bfsTree_isTree I q) root e)) =
          1 := fun e ↦ by
      have he_adj : (compSubgraph I.graph.2 q).Adj e.1.out.1 e.1.out.2 :=
        coTree_le (compSubgraph I.graph.2 q) (bfsTree I q)
          ((mem_edgeSet _).mp (by rw [Sym2.mk_fst_out_snd_out]; exact e.2))
      have hb := stepLoop_bits_eq I q hα hβ he_adj
      rw [compStepLoop_eq_rootedFundamentalCycle I q e he_adj] at hb
      have hid := hallA _ hb.1 hb.2.1
      rw [hb.2.2.1] at hid; exact (hWalkIsIdBits_encodeHWalk _).mp hid
    by_cases hbeta : scsAllBetaId I q.1 = true
    · have hevB : ∀ e : ((compSubgraph I.graph.2 q).coTree (bfsTree I q)).edgeSet,
          ReducedWalk.ofWalk (mapWalk βq
            (SimpleGraph.rootedFundamentalCycle (bfsTree_le I q) (bfsTree_isTree I q) root e)) =
            1 := fun e ↦ by
        have he_adj : (compSubgraph I.graph.2 q).Adj e.1.out.1 e.1.out.2 :=
          coTree_le (compSubgraph I.graph.2 q) (bfsTree I q)
            ((mem_edgeSet _).mp (by rw [Sym2.mk_fst_out_snd_out]; exact e.2))
        have hb := stepLoop_bits_eq I q hα hβ he_adj
        rw [compStepLoop_eq_rootedFundamentalCycle I q e he_adj] at hb
        have hbeta' := scsAllBetaId_def I q.1 ▸ hbeta
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hbeta'
        have hid := (hbeta' _ hb.1).resolve_left (by simp [hb.2.1])
        rw [hb.2.2.2] at hid; exact (hWalkIsIdBits_encodeHWalk _).mp hid
      by_cases hshort : hasTargetWalkBool I q.1 = true
      · have hmode : scsMode I q.1 = 3 := by
          rw [scsMode_def]; dsimp only; rw [decide_eq_true he₀, hbeta, hshort]; rfl
        have hallQ : ∀ Q : ReducedWalk H (αq root) (βq root),
            IsTopologicallyValid (compSubgraph I.graph.2 q) H αq βq root Q := fun Q ↦ by
          rw [isTopologicallyValid_iff_fundamentalCycles (bfsTree_le I q) (bfsTree_isTree I q)]
          intro e; rw [hevA e, hevB e, Pi1.one_eq, Pi1.one_eq, ReducedWalk.id_mul,
            ReducedWalk.inv_mul]
        have hαq : I.alpha q = αq root := by simp [αq, root]
        have hβq : I.beta q = βq root := by simp [βq, root]
        obtain ⟨P₀, hP₀_b⟩ :=
          targetWalkWitnessBits_spec I q ((hasTargetWalkBool_eq_true_iff I q).mp hshort)
        let P : ReducedWalk H (αq root) (βq root) := hαq ▸ hβq ▸ P₀
        have hPw : scsWitnessBits I q.1 = encodeHWalk P.walk := by
          rw [scsWitnessBits_def, decide_eq_true he₀, hP₀_b]
          simp only [↓reduceIte]
          exact (encodeHWalk_eqRec_rw_endpoints hαq hβq P₀).symm
        exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun _ ↦ ⟨⟨P, hPw, hallQ P⟩, hallQ⟩⟩
      · have hsf : hasTargetWalkBool I q.1 = false := Bool.eq_false_iff.mpr hshort
        have hmode : scsMode I q.1 = 0 := by
          rw [scsMode_def]; dsimp only; rw [decide_eq_true he₀, hbeta, hsf]; rfl
        have hαq : I.alpha q = αq root := by simp [αq, root]
        have hβq : I.beta q = βq root := by simp [βq, root]
        refine ⟨by omega, fun _ Q _ ↦ ?_, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        exact hshort ((hasTargetWalkBool_eq_true_iff I q).mpr ⟨hαq.symm ▸ hβq.symm ▸ Q.walk⟩)
    · have hmode : scsMode I q.1 = 0 := by
        rw [scsMode_def]; dsimp only; rw [decide_eq_true he₀, Bool.eq_false_iff.mpr hbeta]; rfl
      refine ⟨by omega, fun _ Q hQ ↦ ?_, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
      have hbeta' := scsAllBetaId_def I q.1 ▸ hbeta
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', not_forall, not_or] at hbeta'
      obtain ⟨eIdx, he_lt, hact_n, hnotB⟩ := hbeta'
      have hact : activeEdgeBool I q.1 eIdx = true := Bool.eq_true_of_not_eq_false hact_n
      obtain ⟨_, _, hadj, _, _, hAu, hBv⟩ :=
        activeEdge_exists_compStepLoop I q hα hβ he_lt hact
      have hA1 : ReducedWalk.ofWalk (mapWalk αq (compStepLoop I q hadj)) = 1 :=
        (hWalkIsIdBits_encodeHWalk _).mp (hAu ▸ hallA eIdx he_lt hact)
      have hQ_eq := eq_inv_mul_iff_mul_eq.mp
        ((isTopologicallyValid_iff.mp hQ) (compStepLoop I q hadj))
      rw [hA1, Pi1.one_eq, ReducedWalk.id_mul] at hQ_eq
      have hB1 : ReducedWalk.ofWalk (mapWalk βq (compStepLoop I q hadj)) = 1 :=
        (ReducedWalk.mul_left_cancel Q ((ReducedWalk.mul_id Q).trans hQ_eq)).symm
      exact hnotB (hBv ▸ (hWalkIsIdBits_encodeHWalk _).mpr hB1)
  · have hsp₀ := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦
        p.1.graph.1 * p.1.graph.1)
      (P := fun r ↦ activeEdgeBool r.1.1 r.1.2 r.2 &&
        !(hWalkIsIdBits r.1.1.target.1 (stepLoopAlphaBits r.1.1 r.1.2 r.2)))
      (x := (I, q.1)) (by
        by_contra hnone
        exact he₀ ((scsFirstNeOneEdge_def I q.1).trans
          ((firstTrueIdx_eq_bound_iff _ _ (I, q.1)).mpr fun i hi ↦
            Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, hi, ht⟩)))
    let e₀ := scsFirstNeOneEdge I q.1
    have he₀_lt : e₀ < N := by simpa [e₀, scsFirstNeOneEdge_def] using hsp₀.1
    have hp₀ := hsp₀.2.1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp₀
    have hp₀_1 : activeEdgeBool I q.1 e₀ = true := by simpa [e₀, scsFirstNeOneEdge_def] using hp₀.1
    have hp₀_2 : hWalkIsIdBits nH (stepLoopAlphaBits I q.1 e₀) = false := by
      simpa [e₀, scsFirstNeOneEdge_def] using hp₀.2
    obtain ⟨_, _, hadj₀, _, _, hAu₀, _⟩ :=
      activeEdge_exists_compStepLoop I q hα hβ he₀_lt hp₀_1
    let C₀ := compStepLoop I q hadj₀
    let u₀ : Pi1 H (αq root) := ReducedWalk.ofWalk (mapWalk αq C₀)
    have hu₀_ne : u₀ ≠ 1 := fun h1 ↦ by
      have := (hWalkIsIdBits_encodeHWalk u₀).mpr h1; rw [← hAu₀, hp₀_2] at this; cases this
    by_cases hfound : scsFirstValidIdx I q.1 < scsCandBound I q.1
    · have hexV : ∃ i < scsCandBound I q.1, scsIsValidCand I q.1 i = true := by
        by_contra hnone
        have heq := (firstTrueIdx_eq_bound_iff (fun p : HomReconfInstance × ℕ ↦
            scsCandBound p.1 p.2) (fun r ↦ scsIsValidCand r.1.1 r.1.2 r.2) (I, q.1)).mpr
          fun i hi ↦ Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, hi, ht⟩
        rw [← scsFirstValidIdx_def] at heq; exact (Nat.ne_of_lt hfound) heq
      have hspV := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦
          scsCandBound p.1 p.2) (P := fun r ↦ scsIsValidCand r.1.1 r.1.2 r.2)
        (x := (I, q.1)) hexV
      have hspV1 : scsFirstValidIdx I q.1 < scsCandBound I q.1 := hfound
      have hspV2 : scsIsValidCand I q.1 (scsFirstValidIdx I q.1) = true := by
        simpa [scsFirstValidIdx_def] using hspV.2.1
      obtain ⟨P, hP_b, hP_val⟩ := validIdx_extract_witness I hα hβ q rfl he₀_lt hp₀_1 hp₀_2
        hspV1 hspV2
      have hPw_b : scsWitnessBits I q.1 = encodeHWalk P.walk := by
        rw [scsWitnessBits_def, decide_eq_false he₀]; exact hP_b
      by_cases he₁ : scsFirstNonCommEdge I q.1 = N
      · have hmode : scsMode I q.1 = 2 := by
          rw [scsMode_def]; dsimp only
          rw [decide_eq_false he₀, decide_eq_true hfound, decide_eq_true he₁]; rfl
        let R := primitiveRoot u₀
        have hR_ne : R ≠ 1 := primitiveRoot_ne_one hu₀_ne
        have hR_b : scsRootBits I q.1 = encodeHWalk R.walk := by
          rw [scsRootBits_def, show scsFirstNeOneEdge I q.1 = e₀ from rfl, hAu₀,
            hWalkPrimRootBits_encodeHWalk]
        have hcomm : ∀ (eIdx : ℕ), eIdx < N → activeEdgeBool I q.1 eIdx = true →
            ∀ (A : Pi1 H (αq root)),
            stepLoopAlphaBits I q.1 eIdx = encodeHWalk A.walk → A * u₀ = u₀ * A :=
          fun eIdx he hact A hAb ↦ by
            have hf := (firstTrueIdx_eq_bound_iff _ _ (I, q.1)).mp
              (scsFirstNonCommEdge_def I q.1 ▸ he₁) eIdx he
            dsimp only at hf; rw [hact, Bool.true_and, Bool.not_eq_false'] at hf
            rw [hAb, show scsFirstNeOneEdge I q.1 = e₀ from rfl, hAu₀,
              hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk, listBoolEq_eq_true_iff] at hf
            exact ReducedWalk.ext (eq_of_heq (encodeHWalk_injective hf).2.2)
        refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦
            ⟨R, P, hR_ne, hR_b, hPw_b, fun Q ↦ ?_⟩, fun h ↦ by omega⟩
        refine ⟨fun hQ ↦ (isTopologicallyValid_iff_zpow_primitiveRoot hP_val Q).mp hQ C₀ hu₀_ne,
          fun ⟨n, hn⟩ ↦ ?_⟩
        rw [hn, isTopologicallyValid_iff_fundamentalCycles (bfsTree_le I q) (bfsTree_isTree I q)]
        intro e
        have he_adj : (compSubgraph I.graph.2 q).Adj e.1.out.1 e.1.out.2 :=
          coTree_le (compSubgraph I.graph.2 q) (bfsTree I q)
            ((mem_edgeSet _).mp (by rw [Sym2.mk_fst_out_snd_out]; exact e.2))
        have hb := stepLoop_bits_eq I q hα hβ he_adj
        rw [compStepLoop_eq_rootedFundamentalCycle I q e he_adj] at hb
        obtain ⟨z, hz⟩ := Pi1.commute_eq_zpow_of_commute hu₀_ne
          (hcomm _ hb.1 hb.2.1 _ hb.2.2.1).symm
        rw [(isTopologicallyValid_iff_fundamentalCycles (bfsTree_le I q) (bfsTree_isTree I q)
          αq βq root P).mp hP_val e]
        exact conj_zpow_mul_eq hz n
      · have hmode : scsMode I q.1 = 1 := by
          rw [scsMode_def]; dsimp only
          rw [decide_eq_false he₀, decide_eq_true hfound, decide_eq_false he₁]; rfl
        have hsp₁ := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦
              p.1.graph.1 * p.1.graph.1)
          (P := fun r ↦ activeEdgeBool r.1.1 r.1.2 r.2 &&
            !(listBoolEq (hWalkMulBits r.1.1.target.1 (stepLoopAlphaBits r.1.1 r.1.2 r.2)
                (stepLoopAlphaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2)))
              (hWalkMulBits r.1.1.target.1
                (stepLoopAlphaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2))
                (stepLoopAlphaBits r.1.1 r.1.2 r.2))))
          (x := (I, q.1)) (by
            by_contra hnone
            exact he₁ ((scsFirstNonCommEdge_def I q.1).trans
              ((firstTrueIdx_eq_bound_iff _ _ (I, q.1)).mpr fun i hi ↦
                Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, hi, ht⟩)))
        have hp₁ := hsp₁.2.1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp₁
        obtain ⟨_, _, hadj₁, _, _, hAu₁, _⟩ :=
          activeEdge_exists_compStepLoop I q hα hβ hsp₁.1 hp₁.1
        let C₁ := compStepLoop I q hadj₁
        let u₁ : Pi1 H (αq root) := ReducedWalk.ofWalk (mapWalk αq C₁)
        have hnc : u₀ * u₁ ≠ u₁ * u₀ := fun hc ↦ by
          have hcb := hp₁.2; rw [show scsFirstNeOneEdge I q.1 = e₀ from rfl, hAu₁, hAu₀,
            hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk, ← Pi1.mul_eq, ← Pi1.mul_eq] at hcb
          change listBoolEq (encodeHWalk (u₁ * u₀).walk)
            (encodeHWalk (u₀ * u₁).walk) = false at hcb
          rw [hc] at hcb
          exact Bool.false_ne_true (hcb.symm.trans ((listBoolEq_eq_true_iff _ _).mpr rfl))
        have hu₁_ne : u₁ ≠ 1 := fun h1 ↦ hnc (by rw [h1, mul_one, one_mul])
        refine ⟨by omega, fun h ↦ by omega, fun _ ↦ ⟨P, hPw_b, fun Q ↦ ?_⟩,
          fun h ↦ by omega, fun h ↦ by omega⟩
        refine ⟨fun hQ ↦ ?_, fun hQP ↦ hQP ▸ hP_val⟩
        obtain ⟨n₀, hn₀⟩ := (isTopologicallyValid_iff_zpow_primitiveRoot hP_val Q).mp hQ C₀ hu₀_ne
        obtain ⟨n₁, hn₁⟩ := (isTopologicallyValid_iff_zpow_primitiveRoot hP_val Q).mp hQ C₁ hu₁_ne
        rw [hn₀, Pi1.zpow_eq_one_of_zpow_eq_of_not_commute hnc
          (ReducedWalk.mul_right_cancel P (hn₀.symm.trans hn₁)), Pi1.one_eq, ReducedWalk.id_mul]
    · have hmode : scsMode I q.1 = 0 := by
        rw [scsMode_def]; dsimp only; rw [decide_eq_false he₀, decide_eq_false hfound]; rfl
      refine ⟨by omega, fun _ Q hQ ↦ ?_, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
      obtain ⟨idx, hlt, hval⟩ := nonTriv_exists_validIdx I hα hβ q rfl he₀_lt hp₀_1 hp₀_2 Q hQ
      have hf := (firstTrueIdx_eq_bound_iff (fun p : HomReconfInstance × ℕ ↦
          scsCandBound p.1 p.2) (fun r ↦ scsIsValidCand r.1.1 r.1.2 r.2) (I, q.1)).mp
        (by
          by_contra hne
          have hspec := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦
              scsCandBound p.1 p.2) (P := fun r ↦ scsIsValidCand r.1.1 r.1.2 r.2)
            (x := (I, q.1)) ⟨idx, hlt, hval⟩
          rw [← scsFirstValidIdx_def] at hspec; exact hfound hspec.1) idx hlt
      rw [hf] at hval; cases hval

/-- **Fact 7.2 specification on `compSubgraph I.graph.2 q`**: `topoValidDecider I q.1` decides
existence of a topologically valid walk `Q`, and when true, `topoValidWitnessBits I q.1`
encodes such a valid walk `Q`. -/
theorem topoValidDecider_spec (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1) :
    (topoValidDecider I q.1 = true ↔
      ∃ Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
          (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
        IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q) ∧
    (topoValidDecider I q.1 = true →
      ∃ Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
          (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
        topoValidWitnessBits I q.1 = encodeHWalk Q.walk ∧
        IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q) := by
  obtain ⟨hle, h0, h1, h2, h3⟩ := scsMode_spec I hα hβ q
  have hdec : topoValidDecider I q.1 = true ↔ scsMode I q.1 ≠ 0 := by
    rw [topoValidDecider_def, decide_eq_true_eq]
  have hwit : scsMode I q.1 ≠ 0 →
      ∃ Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
          (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
        topoValidWitnessBits I q.1 = encodeHWalk Q.walk ∧
        IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q := by
    intro hne
    rcases Nat.lt_or_eq_of_le hle with hm3 | hm3
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm3) with hm2 | hm2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm2) with hm1 | hm1
        · exact (hne (by omega)).elim
        · obtain ⟨P, hPb, hPv⟩ := h1 hm1
          exact ⟨P, (topoValidWitnessBits_def I q.1).trans hPb, (hPv P).mpr rfl⟩
      · obtain ⟨R, P, _, _, hPb, hRPv⟩ := h2 hm2
        exact ⟨P, (topoValidWitnessBits_def I q.1).trans hPb,
          (hRPv P).mpr ⟨0, by simp [Pi1.one_eq]⟩⟩
    · obtain ⟨⟨P, hPb, hPv⟩, _⟩ := h3 hm3
      exact ⟨P, (topoValidWitnessBits_def I q.1).trans hPb, hPv⟩
  refine ⟨⟨fun ht ↦ let ⟨Q, _, hQv⟩ := hwit (hdec.mp ht); ⟨Q, hQv⟩, fun ⟨Q, hQ⟩ ↦ hdec.mpr ?_⟩,
    fun ht ↦ hwit (hdec.mp ht)⟩
  intro hz
  exact h0 hz Q hQ

section ConnectedBridge
private def compToWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {q : Fin nG} :
    ∀ {u v : CompVertex G q}, (compSubgraph G q).Walk u v → G.Walk u.1 v.1
  | _, _, .nil => .nil
  | u, _, .cons (v := m) h w => .cons (show G.Adj u.1 m.1 from h) (compToWalk w)

private def walkToComp {nG : ℕ} {G : SimpleGraph (Fin nG)} {q : Fin nG}
    (hconn : G.Connected) : ∀ {u v : Fin nG}, G.Walk u v →
      (compSubgraph G q).Walk ⟨u, hconn q u⟩ ⟨v, hconn q v⟩
  | _, _, .nil => .nil
  | u, _, .cons (v := m) h w =>
    .cons (show (compSubgraph G q).Adj ⟨u, hconn q u⟩ ⟨m, hconn q m⟩ from h)
      (walkToComp hconn w)

private lemma mapWalk_compToWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}
    (α : toLoopHom G H) {q : Fin nG} {u v : CompVertex G q} (w : (compSubgraph G q).Walk u v) :
    mapWalk α (compToWalk w) = mapWalk (restrictHom α q) w := by
  induction w with
  | nil => simp only [compToWalk, mapWalk_nil]; rfl
  | @cons u m _ h p ih =>
    have h' : G.Adj u.1 m.1 := h
    change mapWalk α (.cons h' (compToWalk p)) = mapWalk (restrictHom α q) (.cons h p)
    rw [mapWalk_cons, mapWalk_cons, ih]; rfl

private lemma mapWalk_walkToComp {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}
    (α : toLoopHom G H) {q : Fin nG} (hconn : G.Connected) {u v : Fin nG} (w : G.Walk u v) :
    mapWalk (restrictHom α q) (walkToComp hconn w) = mapWalk α w := by
  induction w with
  | nil => simp only [walkToComp, mapWalk_nil]; rfl
  | cons _ _ ih => simp only [walkToComp, mapWalk_cons]; rw [ih]; rfl

/-- Topological validity on `compSubgraph G q` agrees with topological validity on `G` itself
whenever `G` is connected. -/
theorem isTopologicallyValid_compSubgraph_iff {nG : ℕ} {G : SimpleGraph (Fin nG)}
    (hconn : G.Connected) {W : Type*} {H : LoopGraph W} (α β : toLoopHom G H)
    (q : Fin nG) (Q : ReducedWalk H (α q) (β q)) :
    IsTopologicallyValid (compSubgraph G q) H (restrictHom α q) (restrictHom β q) ⟨q, .refl q⟩ Q ↔
      IsTopologicallyValid G H α β q Q := by
  let Q' : ReducedWalk H (restrictHom α q ⟨q, .refl q⟩) (restrictHom β q ⟨q, .refl q⟩) := Q
  change IsTopologicallyValid (compSubgraph G q) H (restrictHom α q) (restrictHom β q)
      ⟨q, .refl q⟩ Q' ↔ IsTopologicallyValid G H α β q Q
  rw [isTopologicallyValid_iff (Q := Q'), isTopologicallyValid_iff (Q := Q)]
  refine ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · have hC := h (walkToComp hconn C)
    rwa [mapWalk_walkToComp, mapWalk_walkToComp] at hC
  · have hC := h (compToWalk C)
    rwa [mapWalk_compToWalk, mapWalk_compToWalk] at hC

/-- **Lemma 7.5 connected-`G` specification**: when `I.graph.2` is connected, `scsMode I q.1`
classifies `IsTopologicallyValid I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q` directly on
`I.graph.2`, with `scsWitnessBits I q.1` in cases `1, 2, 3` and `scsRootBits I q.1` in case `2`. -/
theorem scsMode_spec_of_connected (I : HomReconfInstance)
    (hconn : I.graph.2.Connected) (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1) :
    scsMode I q.1 ≤ 3 ∧
    (scsMode I q.1 = 0 →
      ∀ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
      ¬IsTopologicallyValid I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q Q) ∧
    (scsMode I q.1 = 1 →
      ∃ P : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
      scsWitnessBits I q.1 = encodeHWalk P.walk ∧
      ∀ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
        IsTopologicallyValid I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q Q ↔ Q = P) ∧
    (scsMode I q.1 = 2 →
      ∃ (R : Pi1 I.target.2 (hα.toLoopHom q))
        (P : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q)),
      R ≠ 1 ∧ scsRootBits I q.1 = encodeHWalk R.walk ∧
      scsWitnessBits I q.1 = encodeHWalk P.walk ∧
      ∀ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
        IsTopologicallyValid I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q Q ↔
          ∃ n : ℤ, Q = (R ^ n).mul P) ∧
    (scsMode I q.1 = 3 →
      (∃ P : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
        scsWitnessBits I q.1 = encodeHWalk P.walk ∧
        IsTopologicallyValid I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q P) ∧
      ∀ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
      IsTopologicallyValid I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q Q) := by
  obtain ⟨hle, h0, h1, h2, h3⟩ := scsMode_spec I hα hβ q
  let iv := isTopologicallyValid_compSubgraph_iff hconn hα.toLoopHom hβ.toLoopHom q
  refine ⟨hle, fun hm Q ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · exact (iv Q).not.mp (h0 hm Q)
  · obtain ⟨P, hPb, hPv⟩ := h1 hm
    exact ⟨P, hPb, fun Q ↦ (iv Q).symm.trans (hPv Q)⟩
  · obtain ⟨R, P, hR1, hRb, hPb, hRPv⟩ := h2 hm
    exact ⟨R, P, hR1, hRb, hPb, fun Q ↦ (iv Q).symm.trans (hRPv Q)⟩
  · obtain ⟨⟨P, hPb, hPv⟩, hall⟩ := h3 hm
    exact ⟨⟨P, hPb, (iv P).mp hPv⟩, fun Q ↦ (iv Q).mp (hall Q)⟩

/-- **Fact 7.2 (`fact:topoEquivAlgo`) connected-`G` specification**: when `I.graph.2` is connected,
`topoValidDecider I q.1` decides topological validity existence in uniform polynomial time and
`topoValidWitnessBits I q.1` encodes a valid walk `Q` whenever one exists. -/
theorem topoValidDecider_spec_of_connected (I : HomReconfInstance)
    (hconn : I.graph.2.Connected)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1) :
    (topoValidDecider I q.1 = true ↔
      ∃ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
        IsTopologicallyValid I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q Q) ∧
    (topoValidDecider I q.1 = true →
      ∃ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
        topoValidWitnessBits I q.1 = encodeHWalk Q.walk ∧
        IsTopologicallyValid I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q Q) := by
  obtain ⟨hdec, hwit⟩ := topoValidDecider_spec I hα hβ q
  let iv := isTopologicallyValid_compSubgraph_iff hconn hα.toLoopHom hβ.toLoopHom q
  refine ⟨hdec.trans ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q, (iv Q).mp hQ⟩, fun ⟨Q, hQ⟩ ↦ ⟨Q, (iv Q).mpr hQ⟩⟩,
    fun ht ↦ let ⟨Q, hQb, hQ⟩ := hwit ht; ⟨Q, hQb, (iv Q).mp hQ⟩⟩
end ConnectedBridge

end Papers.arxiv_1408_2812
end
