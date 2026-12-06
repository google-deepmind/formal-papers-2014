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

public import Papers.arxiv_1408_2812.PolyWalkAlg
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Fundamental-Cycle Step Loops and Conjugacy Checking

Constructs uniform (varying-`H`) polynomial-time (`ComputableInPolyTime`) step-loop extraction and
simultaneous conjugacy verification on connected components `compSubgraph I.graph.2 q` relative to
`bfsTree I q`:

1. **Active-edge step loops (`activeEdgeBool`, `stepLoopAlphaBits`, `stepLoopBetaBits`,
   `compStepLoop`)**: extracts the reduced `(I.target.1 + 1)`-bit $\alpha$- and $\beta$-images of
   all oriented step loops $(T_u) \cdot (u \to v) \cdot (T_v)^{-1}$, covering every co-tree
   fundamental cycle of `(compSubgraph I.graph.2 q).coTree (bfsTree I q)`.
2. **Simultaneous conjugacy checking (`isSimulConjSolBits`, `isSimulConjSolBits_eq_true_iff`)**:
   checks whether an `(I.target.1 + 1)`-bit reduced walk `QBits` satisfies every step-loop
   equation, characterizing `IsTopologicallyValid`.

## Main declarations

- `Papers.arxiv_1408_2812.activeEdgeBool`, `Papers.arxiv_1408_2812.stepLoopAlphaBits`,
  `Papers.arxiv_1408_2812.stepLoopBetaBits`, `Papers.arxiv_1408_2812.compStepLoop`
- `Papers.arxiv_1408_2812.compStepLoop_eq_rootedFundamentalCycle`,
  `Papers.arxiv_1408_2812.stepLoop_bits_eq`,
  `Papers.arxiv_1408_2812.activeEdge_exists_compStepLoop`
- `Papers.arxiv_1408_2812.isSimulConjSolBits`,
  `Papers.arxiv_1408_2812.computableInPolyTime_isSimulConjSolBits`,
  `Papers.arxiv_1408_2812.isSimulConjSolBits_eq_true_iff`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 7, lines 671–695 (Fact 7.1, `\label{fact:fundCycle}`, and Fact 7.2,
  `\label{fact:topoEquivAlgo}`).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalStepLoopHelpers
private abbrev LB : List Bool → List Bool := id
private abbrev UU := unaryUnit
private abbrev EB := encodeBool
private abbrev EP := @encodeProdList
private abbrev CP {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ
section
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CP (EP ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CP (EP ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma papp {f g : α → List Bool} (h₁ : CP ea LB f) (h₂ : CP ea LB g) :
    CP ea LB (fun x ↦ f x ++ g x) := (h₁.prodMk h₂).comp computableInPolyTime_list_append
private lemma pmul {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x * g x) := (h₁.prodMk h₂).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x / g x) := (h₁.prodMk h₂).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x % g x) := (h₁.prodMk h₂).comp computableInPolyTime_mod_unary
private lemma plistEq {f g : α → List Bool} (h₁ : CP ea LB f) (h₂ : CP ea LB g) :
    CP ea EB (fun x ↦ listBoolEq (f x) (g x)) :=
  (h₁.prodMk h₂).comp computableInPolyTime_listBoolEq
end
private lemma add_mul_lt_mul {u n v m : ℕ} (hu : u < n) (hv : v < m) : u * m + v < n * m := by
  have := Nat.mul_le_mul_right m hu; rw [Nat.add_one_mul] at this; omega
private lemma mul_add_div_eq {u v m : ℕ} (hv : v < m) : (u * m + v) / m = u := by
  rw [mul_comm u m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
private lemma mul_add_mod_eq {u v m : ℕ} (hv : v < m) : (u * m + v) % m = v := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
private lemma encodeHWalk_append_cons {nH : ℕ} {H : LoopGraph (Fin nH)} {a b c d : Fin nH}
    (p : H.Walk a b) (e : H.Adj b c) (r : H.Walk c d) :
    encodeHWalk (p.append (.cons e r)) = encodeHWalk p ++ encodeHWalk r := by
  rw [encodeHWalk_append, encodeHWalk_cons, List.drop_left' (length_encodeHVertex nH b)]
private lemma eq_inv_mul_iff_mul_eq {V : Type*} {H : LoopGraph V} {a b : V} {u : Pi1 H a}
    {v : Pi1 H b} {Q : ReducedWalk H a b} : v = Q.inv.mul (u.mul Q) ↔ u.mul Q = Q.mul v :=
  ⟨fun hv ↦ by rw [hv, ← ReducedWalk.mul_assoc Q Q.inv, ReducedWalk.mul_inv, ReducedWalk.id_mul],
    fun h ↦ by rw [h, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]⟩
end LocalStepLoopHelpers

section StepLoops
/-- Boolean test whether oriented pair `eIdx = u * nG + v` is reachable from `q` in `I.graph`. -/
noncomputable def activeEdgeBool (I : HomReconfInstance) (q eIdx : ℕ) : Bool :=
  let n := I.graph.1
  bfsVisited (bfsTableOfInstance I q) n (eIdx / n) && adjBool I (eIdx / n) (eIdx % n)

/-- `(I.target.1 + 1)`-bit reduced `alpha`-image of the step loop indexed by `eIdx`. -/
noncomputable def stepLoopAlphaBits (I : HomReconfInstance) (q eIdx : ℕ) : List Bool :=
  let n := I.graph.1; let nH := I.target.1
  hWalkReduceBits nH
    (bfsTreeWalkAlphaBits I q (eIdx / n) ++ hWalkRevBits nH (bfsTreeWalkAlphaBits I q (eIdx % n)))

/-- `(I.target.1 + 1)`-bit reduced `beta`-image of the step loop indexed by `eIdx`. -/
noncomputable def stepLoopBetaBits (I : HomReconfInstance) (q eIdx : ℕ) : List Bool :=
  let n := I.graph.1; let nH := I.target.1
  hWalkReduceBits nH
    (bfsTreeWalkBetaBits I q (eIdx / n) ++ hWalkRevBits nH (bfsTreeWalkBetaBits I q (eIdx % n)))

theorem computableInPolyTime_activeEdgeBool : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) unaryUnit) encodeBool
    (fun p ↦ activeEdgeBool p.1.1 p.1.2 p.2) := by
  let enc := EP (EP encodeHomReconf UU) UU
  have hI : CP enc encodeHomReconf (fun p ↦ p.1.1) := pfst.comp pfst
  have hq : CP enc UU (fun p ↦ p.1.2) := pfst.comp psnd
  have hn : CP enc UU (fun p ↦ p.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have htbl := (hI.prodMk hq).comp computableInPolyTime_bfsTableOfInstance
  have hu := pdiv psnd hn; have hv := pmod psnd hn
  exact (((htbl.prodMk (hn.prodMk hu)).comp computableInPolyTime_bfsVisited).and
    ((hI.prodMk (hu.prodMk hv)).comp computableInPolyTime_adjBool)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_stepLoopAlphaBits : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) unaryUnit) id
    (fun p ↦ stepLoopAlphaBits p.1.1 p.1.2 p.2) := by
  let enc := EP (EP encodeHomReconf UU) UU
  have hI : CP enc encodeHomReconf (fun p ↦ p.1.1) := pfst.comp pfst
  have hq : CP enc UU (fun p ↦ p.1.2) := pfst.comp psnd
  have hn : CP enc UU (fun p ↦ p.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hnH : CP enc UU (fun p ↦ p.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hwu := (hI.prodMk (hq.prodMk (pdiv psnd hn))).comp computableInPolyTime_bfsTreeWalkAlphaBits
  have hwv := (hnH.prodMk ((hI.prodMk (hq.prodMk (pmod psnd hn))).comp
    computableInPolyTime_bfsTreeWalkAlphaBits)).comp computableInPolyTime_hWalkRevBits
  exact ((hnH.prodMk (papp hwu hwv)).comp computableInPolyTime_hWalkReduceBits).of_eq fun _ ↦ rfl

theorem computableInPolyTime_stepLoopBetaBits : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) unaryUnit) id
    (fun p ↦ stepLoopBetaBits p.1.1 p.1.2 p.2) := by
  let enc := EP (EP encodeHomReconf UU) UU
  have hI : CP enc encodeHomReconf (fun p ↦ p.1.1) := pfst.comp pfst
  have hq : CP enc UU (fun p ↦ p.1.2) := pfst.comp psnd
  have hn : CP enc UU (fun p ↦ p.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hnH : CP enc UU (fun p ↦ p.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hwu := (hI.prodMk (hq.prodMk (pdiv psnd hn))).comp computableInPolyTime_bfsTreeWalkBetaBits
  have hwv := (hnH.prodMk ((hI.prodMk (hq.prodMk (pmod psnd hn))).comp
    computableInPolyTime_bfsTreeWalkBetaBits)).comp computableInPolyTime_hWalkRevBits
  exact ((hnH.prodMk (papp hwu hwv)).comp computableInPolyTime_hWalkReduceBits).of_eq fun _ ↦ rfl

/-- Step loop in `compSubgraph I.graph.2 q` formed from `bfsTree` paths to `u, v` and `(u, v)`. -/
@[expose] noncomputable def compStepLoop (I : HomReconfInstance) (q : Fin I.graph.1)
    {u v : CompVertex I.graph.2 q} (hadj : (compSubgraph I.graph.2 q).Adj u v) :
    (compSubgraph I.graph.2 q).Walk ⟨q, .refl q⟩ ⟨q, .refl q⟩ :=
  (((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ u).mapLe (bfsTree_le I q)).append
    (.cons hadj (((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).mapLe (bfsTree_le I q)).reverse)

lemma compStepLoop_eq_rootedFundamentalCycle (I : HomReconfInstance)
    (q : Fin I.graph.1) (e : ((compSubgraph I.graph.2 q).coTree (bfsTree I q)).edgeSet)
    (hadj : (compSubgraph I.graph.2 q).Adj e.1.out.1 e.1.out.2 :=
      coTree_le (compSubgraph I.graph.2 q) (bfsTree I q)
        ((mem_edgeSet _).mp (by rw [Sym2.mk_fst_out_snd_out]; exact e.2))) :
    compStepLoop I q hadj =
      SimpleGraph.rootedFundamentalCycle (bfsTree_le I q) (bfsTree_isTree I q) ⟨q, .refl q⟩ e := rfl

theorem stepLoop_bits_eq (I : HomReconfInstance)
    (q : Fin I.graph.1) (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    {u v : CompVertex I.graph.2 q} (hadj : (compSubgraph I.graph.2 q).Adj u v) :
    let eIdx := u.1.1 * I.graph.1 + v.1.1
    eIdx < I.graph.1 * I.graph.1 ∧ activeEdgeBool I q.1 eIdx = true ∧
      stepLoopAlphaBits I q.1 eIdx = encodeHWalk (ReducedWalk.ofWalk
        (mapWalk (restrictHom hα.toLoopHom q) (compStepLoop I q hadj))).walk ∧
      stepLoopBetaBits I q.1 eIdx = encodeHWalk (ReducedWalk.ofWalk
        (mapWalk (restrictHom hβ.toLoopHom q) (compStepLoop I q hadj))).walk := by
  have he : u.1.1 * I.graph.1 + v.1.1 < I.graph.1 * I.graph.1 := add_mul_lt_mul u.1.2 v.1.2
  have hdiv : (u.1.1 * I.graph.1 + v.1.1) / I.graph.1 = u.1.1 := mul_add_div_eq v.1.2
  have hmod : (u.1.1 * I.graph.1 + v.1.1) % I.graph.1 = v.1.1 := mul_add_mod_eq v.1.2
  have hvis : bfsVisited (bfsTableOfInstance I q.1) I.graph.1 u.1.1 = true :=
    (bfsVisited_eq_true_iff_reachable I q u.1).mpr u.2
  have hadj_b : adjBool I u.1.1 v.1.1 = true := (adjBool_eq_true_iff I u.1.2 v.1.2).mpr hadj
  refine ⟨he, by simp [activeEdgeBool, hdiv, hmod, hvis, hadj_b], ?_, ?_⟩
  · dsimp only [stepLoopAlphaBits]; rw [hdiv, hmod]
    rw [bfsTreeWalkAlphaBits_eq I q hα u, bfsTreeWalkAlphaBits_eq I q hα v]
    rw [hWalkRevBits_encodeHWalk]
    simp only [compStepLoop, mapWalk_append, mapWalk_cons, mapWalk_reverse]
    rw [← encodeHWalk_append_cons, hWalkReduceBits_encodeHWalk, ReducedWalk.walk_ofWalk]
  · dsimp only [stepLoopBetaBits]; rw [hdiv, hmod]
    rw [bfsTreeWalkBetaBits_eq I q hβ u, bfsTreeWalkBetaBits_eq I q hβ v]
    rw [hWalkRevBits_encodeHWalk]
    simp only [compStepLoop, mapWalk_append, mapWalk_cons, mapWalk_reverse]
    rw [← encodeHWalk_append_cons, hWalkReduceBits_encodeHWalk, ReducedWalk.walk_ofWalk]

theorem activeEdge_exists_compStepLoop (I : HomReconfInstance)
    (q : Fin I.graph.1) (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) {eIdx : ℕ} (he : eIdx < I.graph.1 * I.graph.1)
    (hact : activeEdgeBool I q.1 eIdx = true) :
    ∃ (u v : CompVertex I.graph.2 q) (hadj : (compSubgraph I.graph.2 q).Adj u v),
      u.1.1 = eIdx / I.graph.1 ∧ v.1.1 = eIdx % I.graph.1 ∧
      stepLoopAlphaBits I q.1 eIdx = encodeHWalk (ReducedWalk.ofWalk
        (mapWalk (restrictHom hα.toLoopHom q) (compStepLoop I q hadj))).walk ∧
      stepLoopBetaBits I q.1 eIdx = encodeHWalk (ReducedWalk.ofWalk
        (mapWalk (restrictHom hβ.toLoopHom q) (compStepLoop I q hadj))).walk := by
  have hpos : 0 < I.graph.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at he
  have hu_lt : eIdx / I.graph.1 < I.graph.1 := Nat.div_lt_of_lt_mul he
  have hv_lt : eIdx % I.graph.1 < I.graph.1 := Nat.mod_lt _ hpos
  simp only [activeEdgeBool, Bool.and_eq_true] at hact
  have hru := (bfsVisited_eq_true_iff_reachable I q ⟨_, hu_lt⟩).mp hact.1
  have hadj : I.graph.2.Adj ⟨eIdx / I.graph.1, hu_lt⟩ ⟨eIdx % I.graph.1, hv_lt⟩ :=
    (adjBool_eq_true_iff I hu_lt hv_lt).mp hact.2
  let u : CompVertex I.graph.2 q := ⟨⟨eIdx / I.graph.1, hu_lt⟩, hru⟩
  let v : CompVertex I.graph.2 q := ⟨⟨eIdx % I.graph.1, hv_lt⟩, hru.trans hadj.reachable⟩
  have hbits := stepLoop_bits_eq I q hα hβ (u := u) (v := v) hadj
  have heq : u.1.1 * I.graph.1 + v.1.1 = eIdx := by
    dsimp only [u, v]; rw [mul_comm]; exact Nat.div_add_mod eIdx I.graph.1
  rw [heq] at hbits
  exact ⟨u, v, hadj, rfl, rfl, hbits.2.2.1, hbits.2.2.2⟩
end StepLoops

section SimulConjCheck
/-- Boolean test whether `QBits` satisfies every active step-loop conjugacy equation at `q`. -/
noncomputable def isSimulConjSolBits (I : HomReconfInstance) (q : ℕ) (QBits : List Bool) : Bool :=
  let nH := I.target.1
  (List.range (I.graph.1 * I.graph.1)).all fun eIdx ↦
    !activeEdgeBool I q eIdx ||
      listBoolEq (hWalkMulBits nH (stepLoopAlphaBits I q eIdx) QBits)
        (hWalkMulBits nH QBits (stepLoopBetaBits I q eIdx))

theorem computableInPolyTime_isSimulConjSolBits : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) (id : List Bool → List Bool))
    encodeBool (fun p ↦ isSimulConjSolBits p.1.1 p.1.2 p.2) := by
  let enc := EP (EP encodeHomReconf UU) LB; let encI := EP enc UU
  have hI : CP encI encodeHomReconf (fun r ↦ r.1.1.1) := (pfst.comp pfst).comp pfst
  have hq : CP encI UU (fun r ↦ r.1.1.2) := (pfst.comp pfst).comp psnd
  have hQ : CP encI LB (fun r ↦ r.1.2) := pfst.comp psnd
  have hnH : CP encI UU (fun r ↦ r.1.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hn : CP enc UU (fun p ↦ p.1.1.graph.1) :=
    (pfst.comp pfst).comp computableInPolyTime_vertexCount
  have hAct := ((hI.prodMk hq).prodMk psnd).comp computableInPolyTime_activeEdgeBool
  have hA := ((hI.prodMk hq).prodMk psnd).comp computableInPolyTime_stepLoopAlphaBits
  have hB := ((hI.prodMk hq).prodMk psnd).comp computableInPolyTime_stepLoopBetaBits
  have hMul1 := (hnH.prodMk (hA.prodMk hQ)).comp computableInPolyTime_hWalkMulBits
  have hMul2 := (hnH.prodMk (hQ.prodMk hB)).comp computableInPolyTime_hWalkMulBits
  exact ((pmul hn hn).forall_lt (hAct.not.or (plistEq hMul1 hMul2))).of_eq fun _ ↦ rfl

theorem isSimulConjSolBits_eq_true_iff (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    (Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩)) :
    isSimulConjSolBits I q.1 (encodeHWalk Q.walk) = true ↔
      IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
        (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q := by
  simp only [isSimulConjSolBits, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', listBoolEq_eq_true_iff]
  rw [isTopologicallyValid_iff_fundamentalCycles (bfsTree_le I q) (bfsTree_isTree I q)]
  constructor
  · intro hall e
    have he_adj : (compSubgraph I.graph.2 q).Adj e.1.out.1 e.1.out.2 :=
      coTree_le (compSubgraph I.graph.2 q) (bfsTree I q)
        ((mem_edgeSet _).mp (by rw [Sym2.mk_fst_out_snd_out]; exact e.2))
    have hbits := stepLoop_bits_eq I q hα hβ he_adj
    rw [compStepLoop_eq_rootedFundamentalCycle I q e he_adj] at hbits
    have heq := (hall _ hbits.1).resolve_left (by simp [hbits.2.1])
    rw [hbits.2.2.1, hbits.2.2.2, hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk] at heq
    exact eq_inv_mul_iff_mul_eq.mpr
      (ReducedWalk.ext (eq_of_heq (encodeHWalk_injective heq).2.2))
  · intro hvalid eIdx he_lt
    by_cases hact : activeEdgeBool I q.1 eIdx = true
    · obtain ⟨u, v, hadj, _, _, hA, hB⟩ :=
        activeEdge_exists_compStepLoop I q hα hβ he_lt hact
      have htv : IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q :=
        (isTopologicallyValid_iff_fundamentalCycles (bfsTree_le I q) (bfsTree_isTree I q)
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q).mpr hvalid
      have hloop := eq_inv_mul_iff_mul_eq.mp
        ((isTopologicallyValid_iff.mp htv) (compStepLoop I q hadj))
      right; rw [hA, hB, hWalkMulBits_encodeHWalk, hWalkMulBits_encodeHWalk, hloop]
    · exact Or.inl (Bool.eq_false_iff.mpr hact)
end SimulConjCheck

end Papers.arxiv_1408_2812
end
