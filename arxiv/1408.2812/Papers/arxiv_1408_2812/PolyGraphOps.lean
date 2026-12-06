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

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_1408_2812.Defs
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Graph, BFS, Binary-Comparison, and Walk Primitives

Uniform (varying-target `H` and varying-source `G`) `ComputableInPolyTime` primitives on
`List Bool` over `Turing.FinTM2` for `HomReconfInstance`, `TightWalkInstance`, and
`ShortestHomReconfInstance` (`arXiv:1408.2812` v2, `homoReconf.tex`):

1. **Uniform instance decoding, MNP/loopless checking, and homomorphism checking (`targetBits`,
   `graphBits`, `mapBits`, `adjBool`, `alphaColorBool`, `betaColorBool`, `finGraphAdjBool`,
   `hAdjBool`, `isMnpBool`, `isLooplessBool`, `isHomColoringBool`)**.
2. **Bounded Horner binary comparison (`natOfBits`, `boundedNatOfBits`,
   `computableInPolyTime_le_binaryNat`, `computableInPolyTime_unaryLeBinaryNat`)**.
3. **List slicing and transitive-closure reachability (`listBoolSlice`, `listBoolEq`, `EdgeWalk`,
   `reachMat`, `nonEmptyReachMat`)**.
4. **Synchronous BFS spanning forest (`bfsParentTable`, `bfsVisited`, `bfsParent`,
   `bfsTableOfInstance`)**.
5. **Dynamic-`nH` delimited `(nH + 1)`-bit `H`-walk stack reduction (`encodeHVertex`, `encodeHWalk`,
   `hWalkRevBits`, `hWalkConcatBits`, `hWalkReduceBits`)**.

## Main declarations

- `Papers.arxiv_1408_2812.targetBits`, `Papers.arxiv_1408_2812.graphBits`,
  `Papers.arxiv_1408_2812.mapBits`, `Papers.arxiv_1408_2812.adjBool`,
  `Papers.arxiv_1408_2812.alphaColorBool`, `Papers.arxiv_1408_2812.betaColorBool`,
  `Papers.arxiv_1408_2812.hAdjBool`, `Papers.arxiv_1408_2812.isMnpBool`,
  `Papers.arxiv_1408_2812.isLooplessBool`, `Papers.arxiv_1408_2812.isHomColoringBool`
- `Papers.arxiv_1408_2812.boundedNatOfBits`,
  `Papers.arxiv_1408_2812.computableInPolyTime_unaryLeBinaryNat`
- `Papers.arxiv_1408_2812.reachMat`, `Papers.arxiv_1408_2812.nonEmptyReachMat`,
  `Papers.arxiv_1408_2812.bfsParentTable`, `Papers.arxiv_1408_2812.bfsTableOfInstance`
- `Papers.arxiv_1408_2812.encodeHWalk`, `Papers.arxiv_1408_2812.hWalkRevBits`,
  `Papers.arxiv_1408_2812.hWalkConcatBits`, `Papers.arxiv_1408_2812.hWalkReduceBits`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 2, lines 170–185 (uniform input model with `H` on input), Section 3, lines 250–265
  (walk reduction), Section 5, line 481 (Lemma 5.3 dart digraph), Section 7, lines 671–682
  (Facts 7.1–7.2 spanning-tree fundamental cycles), and Section 8, lines 813–863 (Theorem 8.1,
  Corollary 8.2, Theorem 8.3).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability
section PolyCombinators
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
private lemma pconst [Finite αΓ] (b : β) : CP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma pfilterMap [Finite αΓ] [Finite βΓ] (p : αΓ → Option βΓ) {f : α → β}
    (h : ∀ x, eb (f x) = (ea x).filterMap p) : CP ea eb f :=
  (computableInPolyTime_filterMap p).reencode h
private lemma plen {f : α → List Bool} (h : CP ea LB f) : CP ea UU (fun x ↦ (f x).length) :=
  h.comp (computableInPolyTime_length LB)
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CP ea LB f) (hg : CP ea UU g) :
    CP ea EB (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma papp {f g : α → List Bool} (h₁ : CP ea LB f) (h₂ : CP ea LB g) :
    CP ea LB (fun x ↦ f x ++ g x) := (h₁.prodMk h₂).comp computableInPolyTime_list_append
private lemma padd {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x + g x) := (h₁.prodMk h₂).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x * g x) := (h₁.prodMk h₂).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x - g x) := (h₁.prodMk h₂).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x / g x) := (h₁.prodMk h₂).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x % g x) := (h₁.prodMk h₂).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x ≤ g x)) := (h₁.prodMk h₂).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x < g x)) := (h₁.prodMk h₂).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
end
private lemma getD_eq_getElem {γ : Type*} {L : List γ} {i : ℕ} (d : γ) (h : i < L.length) :
    L.getD i d = L[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
private lemma listBool_ext_getD {L₁ L₂ : List Bool} (hlen : L₁.length = L₂.length)
    (hget : ∀ i < L₁.length, L₁.getD i false = L₂.getD i false) : L₁ = L₂ :=
  List.ext_getElem hlen fun i h₁ h₂ ↦ by
    rw [← getD_eq_getElem false h₁, ← getD_eq_getElem false h₂]; exact hget i h₁
private lemma getD_map_range {γ : Type*} (d : γ) (n : ℕ) (f : ℕ → γ) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by rw [getD_eq_getElem _ (by simp [hi])]; simp
private lemma add_mul_lt_mul {u n v m : ℕ} (hu : u < n) (hv : v < m) : u * m + v < n * m := by
  have := Nat.mul_le_mul_right m hu; rw [Nat.add_one_mul] at this; omega
private lemma mul_add_div_eq {u v m : ℕ} (hv : v < m) : (u * m + v) / m = u := by
  rw [mul_comm u m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
private lemma mul_add_mod_eq {u v m : ℕ} (hv : v < m) : (u * m + v) % m = v := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
private lemma getD_flatMap_eq {α : Type*} (w : ℕ) (f : α → List Bool)
    (hf : ∀ a, (f a).length = w) : ∀ (L : List α) {i j : ℕ} (hi : i < L.length), j < w →
    (L.flatMap f).getD (i * w + j) false = (f (L[i]'hi)).getD j false
  | [], _, _, hi, _ => (nomatch hi)
  | _ :: _, 0, _, _, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
    exact List.getD_append _ _ false _ (by rw [hf]; exact hj)
  | _ :: as, i + 1, j, hi, hj => by
    rw [List.flatMap_cons, List.getD_append_right _ _ false _
      (by rw [hf, Nat.add_one_mul]; omega), hf, show (i + 1) * w + j - w = i * w + j by
        rw [Nat.add_one_mul]; omega]
    exact getD_flatMap_eq w f hf as (Nat.lt_of_succ_lt_succ hi) hj
end PolyCombinators

section InstanceDecoding
private def tagHRTarget : HomReconfAlpha → Option Bool := Sum.getLeft?
private def tagHRGraph : HomReconfAlpha → Option Bool := fun a ↦ a.getRight?.bind Sum.getLeft?
private def tagHRMaps : HomReconfAlpha → Option Bool := fun a ↦ a.getRight?.bind Sum.getRight?

/-- Row-major adjacency bitstring of `I.target` in a `HomReconfInstance`. -/
noncomputable def targetBits (I : HomReconfInstance) : List Bool :=
  LoopGraph.encodeFinGraph I.target
theorem targetBits_def (I : HomReconfInstance) :
    targetBits I = LoopGraph.encodeFinGraph I.target := by rfl
@[simp] lemma length_targetBits (I : HomReconfInstance) :
    (targetBits I).length = I.target.1 * I.target.1 := LoopGraph.length_encodeFinGraph I.target
theorem computableInPolyTime_targetBits :
    ComputableInPolyTime encodeHomReconf id targetBits := pfilterMap tagHRTarget fun _ ↦ by
  simp [encodeHomReconf_def, targetBits, tagHRTarget, List.filterMap_append, List.filterMap_map,
    Function.comp_def]
theorem computableInPolyTime_targetCount :
    ComputableInPolyTime encodeHomReconf unaryUnit (fun I : HomReconfInstance ↦ I.target.1) :=
  ((plen computableInPolyTime_targetBits).comp computableInPolyTime_isqrt_unary).of_eq fun _ ↦ by
    dsimp only [Function.comp_apply]; rw [length_targetBits, Nat.sqrt_eq]

/-- Row-major adjacency bitstring of `I.graph` in a `HomReconfInstance`. -/
noncomputable def graphBits (I : HomReconfInstance) : List Bool :=
  SimpleGraph.encodeFinGraph I.graph
theorem graphBits_def (I : HomReconfInstance) :
    graphBits I = SimpleGraph.encodeFinGraph I.graph := by rfl
@[simp] lemma length_graphBits (I : HomReconfInstance) :
    (graphBits I).length = I.graph.1 * I.graph.1 := SimpleGraph.length_encodeFinGraph I.graph
theorem computableInPolyTime_graphBits :
    ComputableInPolyTime encodeHomReconf id graphBits := pfilterMap tagHRGraph fun _ ↦ by
  simp [encodeHomReconf_def, graphBits, tagHRGraph, List.filterMap_append, List.filterMap_map,
    Function.comp_def]
theorem computableInPolyTime_vertexCount :
    ComputableInPolyTime encodeHomReconf unaryUnit (fun I : HomReconfInstance ↦ I.graph.1) :=
  ((plen computableInPolyTime_graphBits).comp computableInPolyTime_isqrt_unary).of_eq fun _ ↦ by
    dsimp only [Function.comp_apply]; rw [length_graphBits, Nat.sqrt_eq]

/-- Concatenated one-hot bitstrings of `I.alpha` and `I.beta`. -/
def mapBits (I : HomReconfInstance) : List Bool :=
  encodeColorMap I.alpha ++ encodeColorMap I.beta
theorem mapBits_def (I : HomReconfInstance) :
    mapBits I = encodeColorMap I.alpha ++ encodeColorMap I.beta := by rfl
@[simp] lemma length_mapBits (I : HomReconfInstance) :
    (mapBits I).length = 2 * (I.graph.1 * I.target.1) := by simp [mapBits, two_mul]
theorem computableInPolyTime_mapBits :
    ComputableInPolyTime encodeHomReconf id mapBits := pfilterMap tagHRMaps fun _ ↦ by
  simp [encodeHomReconf_def, mapBits, tagHRMaps, List.filterMap_append, List.filterMap_map,
    Function.comp_def]

/-- Embed a `TightWalkInstance` `(H, G, α)` into `HomReconfInstance` as `(H, G, α, α)`. -/
abbrev TightWalkInstance.toHomReconfInstance (J : TightWalkInstance) : HomReconfInstance :=
  ⟨J.target, J.graph, J.alpha, J.alpha⟩

theorem computableInPolyTime_toHomReconfInstance :
    ComputableInPolyTime encodeTightWalkInstance encodeHomReconf
      TightWalkInstance.toHomReconfInstance := by
  let idA : List HomReconfAlpha → List HomReconfAlpha := id
  have ht : CP idA LB (List.filterMap tagHRTarget) := computableInPolyTime_filterMap tagHRTarget
  have hg : CP idA LB (List.filterMap tagHRGraph) := computableInPolyTime_filterMap tagHRGraph
  have ha : CP idA LB (List.filterMap tagHRMaps) := computableInPolyTime_filterMap tagHRMaps
  have htM : CP idA idA (fun L ↦ (L.filterMap tagHRTarget).map Sum.inl) :=
    ht.comp (computableInPolyTime_map Sum.inl)
  have hgM : CP idA idA (fun L ↦ (L.filterMap tagHRGraph).map (Sum.inr ∘ Sum.inl)) :=
    hg.comp (computableInPolyTime_map (Sum.inr ∘ Sum.inl))
  have haM : CP idA idA
      (fun L ↦ (L.filterMap tagHRMaps ++ L.filterMap tagHRMaps).map (Sum.inr ∘ Sum.inr)) :=
    (papp ha ha).comp (computableInPolyTime_map (Sum.inr ∘ Sum.inr))
  have happ : CP (EP idA idA) idA (fun q ↦ q.1 ++ q.2) :=
    (computableInPolyTime_map (Sum.elim id id : HomReconfAlpha ⊕ HomReconfAlpha →
      HomReconfAlpha)).reencode fun ⟨_, _⟩ ↦ by simp [idA, encodeProdList_def, Function.comp_def]
  have hall : CP idA idA (fun L ↦
      (L.filterMap tagHRTarget).map Sum.inl ++
        ((L.filterMap tagHRGraph).map (Sum.inr ∘ Sum.inl) ++
          (L.filterMap tagHRMaps ++ L.filterMap tagHRMaps).map (Sum.inr ∘ Sum.inr))) :=
    (htM.prodMk ((hgM.prodMk haM).comp happ)).comp happ
  exact hall.reencode fun J ↦ by
    rw [encodeHomReconf_def, encodeTightWalkInstance_def]
    simp [TightWalkInstance.toHomReconfInstance, tagHRTarget, tagHRGraph, tagHRMaps,
      List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- Adjacency bit lookup `(I, u, v) ↦ graphBits[u * nG + v]` on `HomReconfInstance`. -/
noncomputable def adjBool (I : HomReconfInstance) (u v : ℕ) : Bool :=
  (graphBits I).getD (u * I.graph.1 + v) false
theorem adjBool_def (I : HomReconfInstance) (u v : ℕ) :
    adjBool I u v = (graphBits I).getD (u * I.graph.1 + v) false := by rfl
theorem adjBool_eq_true_iff (I : HomReconfInstance) {u v : ℕ}
    (hu : u < I.graph.1) (hv : v < I.graph.1) :
    adjBool I u v = true ↔ I.graph.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical rw [adjBool, graphBits, SimpleGraph.encodeFinGraph_def, getD_flatMap_eq I.graph.1 _
    (fun _ ↦ by simp) (List.finRange I.graph.1) (by simpa) hv, getD_eq_getElem _ (by simpa)]; simp
theorem computableInPolyTime_adjBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) encodeBool
    (fun p ↦ adjBool p.1 p.2.1 p.2.2) :=
  (pgetD (pfst.comp computableInPolyTime_graphBits) (padd (pmul (psnd.comp pfst)
    (pfst.comp computableInPolyTime_vertexCount)) (psnd.comp psnd))).of_eq fun _ ↦ rfl

/-- One-hot lookup for `I.alpha` at vertex `u` and color `c`. -/
def alphaColorBool (I : HomReconfInstance) (u c : ℕ) : Bool :=
  (mapBits I).getD (u * I.target.1 + c) false
theorem alphaColorBool_def (I : HomReconfInstance) (u c : ℕ) :
    alphaColorBool I u c = (mapBits I).getD (u * I.target.1 + c) false := by rfl
/-- One-hot lookup for `I.beta` at vertex `u` and color `c`. -/
def betaColorBool (I : HomReconfInstance) (u c : ℕ) : Bool :=
  (mapBits I).getD (I.graph.1 * I.target.1 + (u * I.target.1 + c)) false
theorem betaColorBool_def (I : HomReconfInstance) (u c : ℕ) :
    betaColorBool I u c =
      (mapBits I).getD (I.graph.1 * I.target.1 + (u * I.target.1 + c)) false := by rfl
private lemma getD_encodeColorMap {nV nH : ℕ} (f : Fin nV → Fin nH) (u : Fin nV) (c : Fin nH) :
    (encodeColorMap f).getD (u.1 * nH + c.1) false = true ↔ f u = c := by
  rw [getD_eq_getElem _ (by rw [length_encodeColorMap]; exact add_mul_lt_mul u.2 c.2),
    encodeColorMap_getElem f u c, decide_eq_true_eq]
theorem alphaColorBool_eq_true_iff (I : HomReconfInstance) {u c : ℕ}
    (hu : u < I.graph.1) (hc : c < I.target.1) :
    alphaColorBool I u c = true ↔ I.alpha ⟨u, hu⟩ = ⟨c, hc⟩ := by
  rw [alphaColorBool, mapBits, List.getD_append _ _ false _
    (by rw [length_encodeColorMap]; exact add_mul_lt_mul hu hc)]
  exact getD_encodeColorMap I.alpha ⟨u, hu⟩ ⟨c, hc⟩
theorem betaColorBool_eq_true_iff (I : HomReconfInstance) {u c : ℕ}
    (hu : u < I.graph.1) (hc : c < I.target.1) :
    betaColorBool I u c = true ↔ I.beta ⟨u, hu⟩ = ⟨c, hc⟩ := by
  rw [betaColorBool, mapBits, List.getD_append_right _ _ false _
      (by rw [length_encodeColorMap]; omega), length_encodeColorMap, Nat.add_sub_cancel_left]
  exact getD_encodeColorMap I.beta ⟨u, hu⟩ ⟨c, hc⟩
theorem computableInPolyTime_alphaColorBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) encodeBool
    (fun p ↦ alphaColorBool p.1 p.2.1 p.2.2) :=
  (pgetD (pfst.comp computableInPolyTime_mapBits)
    (padd (pmul (psnd.comp pfst) (pfst.comp computableInPolyTime_targetCount))
      (psnd.comp psnd))).of_eq fun _ ↦ rfl
theorem computableInPolyTime_betaColorBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) encodeBool
    (fun p ↦ betaColorBool p.1 p.2.1 p.2.2) :=
  (pgetD (pfst.comp computableInPolyTime_mapBits)
    (padd (pmul (pfst.comp computableInPolyTime_vertexCount)
      (pfst.comp computableInPolyTime_targetCount))
      (padd (pmul (psnd.comp pfst) (pfst.comp computableInPolyTime_targetCount))
        (psnd.comp psnd)))).of_eq fun _ ↦ rfl

/-- Bounds-guarded adjacency test in the runtime target graph `I.target` of `HomReconfInstance`. -/
noncomputable def hAdjBool (I : HomReconfInstance) (a b : ℕ) : Bool :=
  decide (a < I.target.1) && decide (b < I.target.1) &&
    (targetBits I).getD (a * I.target.1 + b) false
theorem hAdjBool_def (I : HomReconfInstance) (a b : ℕ) :
    hAdjBool I a b =
      (decide (a < I.target.1) && decide (b < I.target.1) &&
        (targetBits I).getD (a * I.target.1 + b) false) := by rfl
theorem hAdjBool_eq_true_iff (I : HomReconfInstance) (a b : ℕ) :
    hAdjBool I a b = true ↔ ∃ (ha : a < I.target.1) (hb : b < I.target.1),
      I.target.2.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [hAdjBool, targetBits, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨ha, hb⟩, h⟩ ↦ ⟨ha, hb, ?_⟩, fun ⟨ha, hb, hadj⟩ ↦ ⟨⟨ha, hb⟩, ?_⟩⟩
  · simpa [mul_add_div_eq hb, mul_add_mod_eq hb] using
      (LoopGraph.getD_encodeFinGraph_eq I.target (add_mul_lt_mul ha hb)).mp h
  · rw [LoopGraph.getD_encodeFinGraph_eq I.target (add_mul_lt_mul ha hb)]
    simpa [mul_add_div_eq hb, mul_add_mod_eq hb] using hadj
theorem computableInPolyTime_hAdjBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) encodeBool
    (fun p ↦ hAdjBool p.1 p.2.1 p.2.2) := by
  let enc := EP encodeHomReconf (EP UU UU)
  have hnH : CP enc UU (fun p ↦ p.1.target.1) := pfst.comp computableInPolyTime_targetCount
  have ha : CP enc UU (fun p ↦ p.2.1) := psnd.comp pfst
  have hb : CP enc UU (fun p ↦ p.2.2) := psnd.comp psnd
  exact (((plt ha hnH).and (plt hb hnH)).and
    (pgetD (pfst.comp computableInPolyTime_targetBits) (padd (pmul ha hnH) hb))).of_eq fun _ ↦ rfl

/-- Uniform polynomial-time checker for the monochromatic neighborhood property on `I.target`. -/
noncomputable def isMnpBool (I : HomReconfInstance) : Bool :=
  (List.range I.target.1).all fun a ↦ (List.range I.target.1).all fun b ↦
    decide (a = b) || (List.range I.target.1).all fun c ↦ (List.range I.target.1).all fun d ↦
      !(hAdjBool I a c && hAdjBool I b c && hAdjBool I a d && hAdjBool I b d) || decide (c = d)

theorem isMnpBool_eq_true_iff (I : HomReconfInstance) :
    isMnpBool I = true ↔ I.target.2.HasMonochromaticNeighborhood := by
  rw [LoopGraph.hasMonochromaticNeighborhood_iff]
  simp only [isMnpBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · intro h a b c d hab hac hbc had hbd
    have h1 := (h a.1 a.2 b.1 b.2).resolve_left (Fin.val_ne_of_ne hab) c.1 c.2 d.1 d.2
    have hadj : hAdjBool I a.1 c.1 = true ∧ hAdjBool I b.1 c.1 = true ∧
        hAdjBool I a.1 d.1 = true ∧ hAdjBool I b.1 d.1 = true :=
      ⟨(hAdjBool_eq_true_iff I a.1 c.1).mpr ⟨a.2, c.2, hac⟩,
       (hAdjBool_eq_true_iff I b.1 c.1).mpr ⟨b.2, c.2, hbc⟩,
       (hAdjBool_eq_true_iff I a.1 d.1).mpr ⟨a.2, d.2, had⟩,
       (hAdjBool_eq_true_iff I b.1 d.1).mpr ⟨b.2, d.2, hbd⟩⟩
    exact Fin.ext (h1.resolve_left (by simp [hadj]))
  · intro h a ha b hb
    by_cases hab : a = b
    · exact Or.inl hab
    · right; intro c hc d hd
      by_cases h4 : hAdjBool I a c && hAdjBool I b c && hAdjBool I a d && hAdjBool I b d = true
      · right
        simp only [Bool.and_eq_true] at h4
        have hac := ((hAdjBool_eq_true_iff I a c).mp h4.1.1.1).2.2
        have hbc := ((hAdjBool_eq_true_iff I b c).mp h4.1.1.2).2.2
        have had := ((hAdjBool_eq_true_iff I a d).mp h4.1.2).2.2
        have hbd := ((hAdjBool_eq_true_iff I b d).mp h4.2).2.2
        exact congrArg Fin.val (h (fun e ↦ hab (congrArg Fin.val e)) hac hbc had hbd)
      · exact Or.inl (Bool.eq_false_iff.mpr h4)

theorem computableInPolyTime_isMnpBool :
    ComputableInPolyTime encodeHomReconf encodeBool isMnpBool := by
  let e1 := EP encodeHomReconf UU
  let e2 := EP e1 UU
  let e3 := EP e2 UU
  let e4 := EP e3 UU
  have hI4 : CP e4 encodeHomReconf (fun q ↦ q.1.1.1.1) := pfst.comp (pfst.comp (pfst.comp pfst))
  have ha4 : CP e4 UU (fun q ↦ q.1.1.1.2) := pfst.comp (pfst.comp (pfst.comp psnd))
  have hb4 : CP e4 UU (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hc4 : CP e4 UU (fun q ↦ q.1.2) := pfst.comp psnd
  have hd4 : CP e4 UU (fun q ↦ q.2) := psnd
  have h4 : CP e4 EB (fun q ↦ !(hAdjBool q.1.1.1.1 q.1.1.1.2 q.1.2 &&
      hAdjBool q.1.1.1.1 q.1.1.2 q.1.2 && hAdjBool q.1.1.1.1 q.1.1.1.2 q.2 &&
      hAdjBool q.1.1.1.1 q.1.1.2 q.2) || decide (q.1.2 = q.2)) :=
    ((((((hI4.prodMk (ha4.prodMk hc4)).comp computableInPolyTime_hAdjBool).and
      ((hI4.prodMk (hb4.prodMk hc4)).comp computableInPolyTime_hAdjBool)).and
      ((hI4.prodMk (ha4.prodMk hd4)).comp computableInPolyTime_hAdjBool)).and
      ((hI4.prodMk (hb4.prodMk hd4)).comp computableInPolyTime_hAdjBool)).not).or (peq hc4 hd4)
  have hnH0 := computableInPolyTime_targetCount
  have hnH1 : CP e1 UU (fun q ↦ q.1.target.1) := pfst.comp hnH0
  have hnH2 : CP e2 UU (fun q ↦ q.1.1.target.1) := pfst.comp hnH1
  have hnH3 : CP e3 UU (fun q ↦ q.1.1.1.target.1) := pfst.comp hnH2
  have hinner : CP e2 EB (fun q ↦ decide (q.1.2 = q.2) ||
      (List.range q.1.1.target.1).all fun c ↦ (List.range q.1.1.target.1).all fun d ↦
        !(hAdjBool q.1.1 q.1.2 c && hAdjBool q.1.1 q.2 c &&
          hAdjBool q.1.1 q.1.2 d && hAdjBool q.1.1 q.2 d) || decide (c = d)) :=
    (peq (pfst.comp psnd) psnd).or (hnH2.forall_lt (hnH3.forall_lt h4))
  exact (hnH0.forall_lt (hnH1.forall_lt hinner)).of_eq fun _ ↦ rfl

/-- Uniform polynomial-time checker for whether `I.target` is loopless. -/
noncomputable def isLooplessBool (I : HomReconfInstance) : Bool :=
  (List.range I.target.1).all fun a ↦ !(hAdjBool I a a)

theorem isLooplessBool_eq_true_iff (I : HomReconfInstance) :
    isLooplessBool I = true ↔ I.target.2.IsLoopless := by
  rw [LoopGraph.isLoopless_iff]
  simp only [isLooplessBool, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h a haa
    have ht := (hAdjBool_eq_true_iff I a.1 a.1).mpr ⟨a.2, a.2, haa⟩
    rw [h a.1 a.2] at ht; cases ht
  · intro h a ha
    exact Bool.eq_false_iff.mpr fun ht ↦ h ⟨a, ha⟩ ((hAdjBool_eq_true_iff I a a).mp ht).2.2

theorem computableInPolyTime_isLooplessBool :
    ComputableInPolyTime encodeHomReconf encodeBool isLooplessBool :=
  (computableInPolyTime_targetCount.forall_lt
    ((pfst.prodMk (psnd.prodMk psnd)).comp computableInPolyTime_hAdjBool).not).of_eq fun _ ↦ rfl

private noncomputable def isHomMapBool (col : HomReconfInstance → ℕ → ℕ → Bool)
    (I : HomReconfInstance) : Bool :=
  (List.range I.graph.1).all fun u ↦ (List.range I.graph.1).all fun v ↦ !(adjBool I u v) ||
    (List.range I.target.1).any fun c₁ ↦ (List.range I.target.1).any fun c₂ ↦
      col I u c₁ && col I v c₂ && hAdjBool I c₁ c₂
private lemma isHomMapBool_eq_true_iff (col : HomReconfInstance → ℕ → ℕ → Bool)
    (I : HomReconfInstance) (f : Fin I.graph.1 → Fin I.target.1)
    (hcol : ∀ (u : Fin I.graph.1) (c : Fin I.target.1), col I u.1 c.1 = true ↔ f u = c) :
    isHomMapBool col I = true ↔ IsHomColoring I.graph.2 I.target.2 f := by
  simp only [isHomMapBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, Bool.and_eq_true, isHomColoring_iff]
  refine ⟨fun h u v hadj ↦ ?_, fun hf u hu v hv ↦ ?_⟩
  · rcases h u.1 u.2 v.1 v.2 with hna | ⟨c₁, hc₁, c₂, hc₂, ⟨hm₁, hm₂⟩, haH⟩
    · exact absurd ((adjBool_eq_true_iff I u.2 v.2).mpr hadj) (by simp [hna])
    · rw [(hcol u ⟨c₁, hc₁⟩).mp hm₁, (hcol v ⟨c₂, hc₂⟩).mp hm₂]
      exact ((hAdjBool_eq_true_iff I c₁ c₂).mp haH).2.2
  · by_cases hadj : adjBool I u v = true
    · exact Or.inr ⟨(f ⟨u, hu⟩).1, (f ⟨u, hu⟩).2, (f ⟨v, hv⟩).1, (f ⟨v, hv⟩).2,
        ⟨(hcol ⟨u, hu⟩ _).mpr rfl, (hcol ⟨v, hv⟩ _).mpr rfl⟩,
        (hAdjBool_eq_true_iff I _ _).mpr ⟨_, _, hf ((adjBool_eq_true_iff I hu hv).mp hadj)⟩⟩
    · exact Or.inl (Bool.eq_false_iff.mpr hadj)
private lemma computableInPolyTime_isHomMapBool {col : HomReconfInstance → ℕ → ℕ → Bool}
    (hcol : CP (EP encodeHomReconf (EP UU UU)) EB (fun p ↦ col p.1 p.2.1 p.2.2)) :
    CP encodeHomReconf EB (isHomMapBool col) := by
  let e₂ := EP (EP encodeHomReconf UU) UU; let e₃ := EP e₂ UU; let e₄ := EP e₃ UU
  have hI₂ : CP e₂ encodeHomReconf (fun q ↦ q.1.1) := pfst.comp pfst
  have hI₃ : CP e₃ encodeHomReconf (fun q ↦ q.1.1.1) := pfst.comp hI₂
  have hI₄ : CP e₄ encodeHomReconf (fun q ↦ q.1.1.1.1) := pfst.comp hI₃
  have hnH₂ : CP e₂ UU (fun q ↦ q.1.1.target.1) := hI₂.comp computableInPolyTime_targetCount
  have hnH₃ : CP e₃ UU (fun q ↦ q.1.1.1.target.1) := hI₃.comp computableInPolyTime_targetCount
  have hm2 : CP e₂ EB (fun q ↦ (List.range q.1.1.target.1).any fun c₁ ↦
      (List.range q.1.1.target.1).any fun c₂ ↦
        col q.1.1 q.1.2 c₁ && col q.1.1 q.2 c₂ && hAdjBool q.1.1 c₁ c₂) :=
    hnH₂.exists_lt (hnH₃.exists_lt ((((hI₄.prodMk
      ((pfst.comp (pfst.comp (pfst.comp psnd))).prodMk (pfst.comp psnd))).comp hcol).and
      ((hI₄.prodMk ((pfst.comp (pfst.comp psnd)).prodMk psnd)).comp hcol)).and
      ((hI₄.prodMk ((pfst.comp psnd).prodMk psnd)).comp computableInPolyTime_hAdjBool)))
  have hn := computableInPolyTime_vertexCount
  exact (hn.forall_lt ((pfst.comp hn).forall_lt ((((pfst.comp pfst).prodMk
    ((pfst.comp psnd).prodMk psnd)).comp computableInPolyTime_adjBool).not.or hm2))).of_eq
    fun _ ↦ rfl

/-- Boolean checker deciding whether both `I.alpha` and `I.beta` are valid `I.target`-colorings. -/
noncomputable def isHomColoringBool (I : HomReconfInstance) : Bool :=
  isHomMapBool alphaColorBool I && isHomMapBool betaColorBool I
theorem isHomColoringBool_eq_true_iff (I : HomReconfInstance) : isHomColoringBool I = true ↔
    IsHomColoring I.graph.2 I.target.2 I.alpha ∧ IsHomColoring I.graph.2 I.target.2 I.beta := by
  simp only [isHomColoringBool, Bool.and_eq_true, isHomMapBool_eq_true_iff alphaColorBool I
    I.alpha (fun _ _ ↦ alphaColorBool_eq_true_iff _ _ _), isHomMapBool_eq_true_iff
    betaColorBool I I.beta (fun _ _ ↦ betaColorBool_eq_true_iff _ _ _)]
theorem computableInPolyTime_isHomColoringBool :
    ComputableInPolyTime encodeHomReconf encodeBool isHomColoringBool :=
  ((computableInPolyTime_isHomMapBool computableInPolyTime_alphaColorBool).and
    (computableInPolyTime_isHomMapBool computableInPolyTime_betaColorBool)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_shortestFst : ComputableInPolyTime
    encodeShortestHomReconf encodeHomReconf
    (Prod.fst : ShortestHomReconfInstance → HomReconfInstance) := pfilterMap Sum.getLeft?
  fun _ ↦ by simp [encodeShortestHomReconf_def, List.filterMap_append, List.filterMap_map,
    Function.comp_def]
theorem computableInPolyTime_shortestTargetBits :
    ComputableInPolyTime encodeShortestHomReconf id
      (fun p : ShortestHomReconfInstance ↦ encodeBinaryNat p.2) := pfilterMap Sum.getRight?
  fun _ ↦ by simp [encodeShortestHomReconf_def, List.filterMap_append, List.filterMap_map,
    Function.comp_def]
end InstanceDecoding

section BoundedBinaryComparison
/-- Exact natural number value and capped Horner evaluation of an LSB-first bit list. -/
def natOfBits (bits : List Bool) : ℕ := bits.foldr (fun b acc ↦ 2 * acc + if b then 1 else 0) 0
@[simp] theorem natOfBits_encodeBinaryNat (ℓ : ℕ) : natOfBits (encodeBinaryNat ℓ) = ℓ := by
  rw [encodeBinaryNat_def]; induction ℓ using Nat.binaryRec with
  | zero => simp [natOfBits]
  | bit b k ih =>
    rcases eq_or_ne (Nat.bit b k) 0 with h0 | h0; · simp [h0, natOfBits]
    rw [Nat.bits_append_bit k b (by cases b <;> simp_all [Nat.bit_val])]
    simp only [natOfBits, List.foldr_cons]; rw [← natOfBits, ih]
    cases b <;> simp [Nat.bit_val, mul_comm]
/-- Capped Horner evaluation `min cap (natOfBits bits)` of an LSB-first bit list. -/
def boundedNatOfBits (bits : List Bool) (cap : ℕ) : ℕ :=
  bits.foldr (fun b acc ↦ min cap (2 * acc + if b then 1 else 0)) 0
theorem boundedNatOfBits_eq_min (bits : List Bool) (cap : ℕ) :
    boundedNatOfBits bits cap = min cap (natOfBits bits) := by
  induction bits with | nil => simp [boundedNatOfBits, natOfBits] | cons b bs ih =>
    simp only [boundedNatOfBits, natOfBits, List.foldr_cons]
    rw [← boundedNatOfBits, ← natOfBits, ih]; split_ifs <;> omega
theorem le_boundedNatOfBits_iff (bits : List Bool) {cap opt : ℕ} (hcap : opt ≤ cap) :
    opt ≤ boundedNatOfBits bits cap ↔ opt ≤ natOfBits bits := by
  rw [boundedNatOfBits_eq_min]; omega
theorem computableInPolyTime_boundedNatOfBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ boundedNatOfBits p.1 p.2) := by
  let encS := EP (EP LB UU) UU; let encC := EP encS LB
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let v := 2 * q.2.length + if q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false then 1 else 0
    List.replicate (if decide (v ≤ q.1.1.2) then v else q.1.1.2) true
  have hbits : CP encC LB (fun q ↦ q.1.1.1) := pfst.comp (pfst.comp pfst)
  have hcap : CP encC UU (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hv := padd (pmul (pconst 2) (plen psnd)) ((pgetD hbits
    (psub (psub (plen hbits) (pconst 1)) (pfst.comp psnd))).ite (pconst 1) (pconst 0))
  have hstep : CP encC LB step := (((ple hv hcap).ite hv hcap).prodMk (pconst true)).comp
    computableInPolyTime_list_replicate |>.of_eq fun _ ↦ rfl
  have hinv : ∀ (bits : List Bool) (cap k : ℕ), k ≤ bits.length →
      iterUnary step (fun _ ↦ []) (bits, cap) k =
        List.replicate (boundedNatOfBits (bits.drop (bits.length - k)) cap) true := by
    intro bits cap k hk; induction k with | zero => simp [boundedNatOfBits] | succ k ih =>
      have hk1 : bits.length - (k + 1) < bits.length := by omega
      rw [iterUnary_succ, ih (by omega)]; dsimp only [step]
      rw [List.length_replicate, show bits.length - 1 - k = bits.length - (k + 1) by omega,
        show bits.drop (bits.length - (k + 1)) = bits.getD (bits.length - (k + 1)) false ::
          bits.drop (bits.length - k) by rw [getD_eq_getElem _ hk1, List.drop_eq_getElem_cons hk1,
            show bits.length - (k + 1) + 1 = bits.length - k by omega], boundedNatOfBits]
      cases bits.getD (bits.length - (k + 1)) false <;>
        simp [boundedNatOfBits] <;> split_ifs <;> omega
  have hiter := (plen pfst).iterate_unary (pconst []) hstep Polynomial.X fun ⟨bits, cap⟩ j hj ↦ by
    rw [hinv bits cap j hj, List.length_replicate, boundedNatOfBits_eq_min]; simp
  exact (plen hiter).of_eq fun ⟨bits, cap⟩ ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv bits cap bits.length le_rfl, Nat.sub_self, List.drop_zero, List.length_replicate]
theorem computableInPolyTime_le_binaryNat :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) encodeBool
      (fun p ↦ decide (p.1 ≤ natOfBits p.2)) :=
  (ple pfst ((psnd.prodMk pfst).comp computableInPolyTime_boundedNatOfBits)).of_eq fun ⟨_, bits⟩ ↦
    Bool.eq_iff_iff.mpr (by
      simpa [Function.comp_apply, decide_eq_true_eq] using le_boundedNatOfBits_iff bits le_rfl)
theorem computableInPolyTime_unaryLeBinaryNat :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBinaryNat) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2)) :=
  ((pfst.prodMk (pfilterMap (eb := LB) (f := fun p : ℕ × ℕ ↦ encodeBinaryNat p.2) Sum.getRight?
    fun _ ↦ by simp [encodeProdList_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def])).comp computableInPolyTime_le_binaryNat).of_eq fun _ ↦ by simp
end BoundedBinaryComparison

section Reachability
/-- Extract `len` bits from `L` starting at `lo`. -/
def listBoolSlice (L : List Bool) (lo len : ℕ) : List Bool :=
  (List.range len).map fun i ↦ L.getD (lo + i) false
theorem listBoolSlice_def (L : List Bool) (lo len : ℕ) :
    listBoolSlice L lo len = (List.range len).map fun i ↦ L.getD (lo + i) false := by rfl
@[simp] lemma length_listBoolSlice (L : List Bool) (lo len : ℕ) :
    (listBoolSlice L lo len).length = len := by simp [listBoolSlice]
theorem getD_listBoolSlice (L : List Bool) (lo len i : ℕ) (hi : i < len) :
    (listBoolSlice L lo len).getD i false = L.getD (lo + i) false := by
  rw [listBoolSlice_def, getD_map_range _ _ _ hi]
theorem listBoolSlice_eq_take_drop {L : List Bool} {lo len : ℕ} (h : lo + len ≤ L.length) :
    listBoolSlice L lo len = (L.drop lo).take len :=
  listBool_ext_getD (by simp; omega) fun i hi ↦ by
    rw [length_listBoolSlice] at hi; rw [listBoolSlice, getD_map_range _ _ _ hi, getD_eq_getElem _
      (by omega), getD_eq_getElem _ (by rw [List.length_take, List.length_drop]; omega),
      List.getElem_take, List.getElem_drop]
theorem computableInPolyTime_listBoolSlice : ComputableInPolyTime
    (encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit)) id
    (fun p ↦ listBoolSlice p.1 p.2.1 p.2.2) :=
  ((psnd.comp psnd).build_bool_list
    (pgetD (pfst.comp pfst) (padd ((pfst.comp psnd).comp pfst) psnd))).of_eq fun _ ↦ rfl
private lemma pslice {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool}
    {lo len : α → ℕ} (hL : CP ea LB L) (hlo : CP ea UU lo) (hlen : CP ea UU len) :
    CP ea LB (fun x ↦ listBoolSlice (L x) (lo x) (len x)) :=
  (hL.prodMk (hlo.prodMk hlen)).comp computableInPolyTime_listBoolSlice
private lemma listBoolSlice_append_head (A B : List Bool) :
    listBoolSlice (A ++ B) 0 A.length = A := by
  rw [listBoolSlice_eq_take_drop (by simp), List.drop_zero, List.take_left]
private lemma listBoolSlice_append_tail (A B : List Bool) {n : ℕ} (hn : A.length = n) :
    listBoolSlice (A ++ B) n ((A ++ B).length - n) = B := by
  subst hn; rw [listBoolSlice_eq_take_drop (by simp), List.take_of_length_le (by simp)]; simp
private lemma listBoolSlice_append_shift {L₁ L₂ : List Bool} {lo len : ℕ} :
    listBoolSlice (L₁ ++ L₂) (L₁.length + lo) len = listBoolSlice L₂ lo len :=
  listBool_ext_getD (by simp) fun i hi ↦ by
    rw [length_listBoolSlice] at hi; rw [listBoolSlice, listBoolSlice, getD_map_range _ _ _ hi,
      getD_map_range _ _ _ hi, List.getD_append_right _ _ false _ (by omega),
      show L₁.length + lo + i - L₁.length = lo + i by omega]
/-- Boolean equality test on two `List Bool` bitstrings. -/
def listBoolEq (L₁ L₂ : List Bool) : Bool := decide (L₁.length = L₂.length) &&
  (List.range L₁.length).all fun i ↦ L₁.getD i false == L₂.getD i false
@[simp] theorem listBoolEq_eq_true_iff (L₁ L₂ : List Bool) :
    listBoolEq L₁ L₂ = true ↔ L₁ = L₂ := by
  simp only [listBoolEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq]
  exact ⟨fun ⟨hlen, hall⟩ ↦ listBool_ext_getD hlen hall, fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩⟩
theorem computableInPolyTime_listBoolEq : ComputableInPolyTime
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    encodeBool (fun p ↦ listBoolEq p.1 p.2) :=
  ((peq (plen pfst) (plen psnd)).and ((plen pfst).forall_lt
    ((pgetD (pfst.comp pfst) psnd).beq_bool (pgetD (pfst.comp psnd) psnd)))).of_eq fun _ ↦ rfl
/-- Directed walk of length `k` on `{0, ..., n - 1}` for a Boolean adjacency predicate `r`. -/
def EdgeWalk (r : ℕ → ℕ → Bool) (n u : ℕ) : ℕ → ℕ → Prop
  | v, 0 => u = v
  | v, k + 1 => ∃ w < n, EdgeWalk r n u w k ∧ r w v = true
@[simp] theorem edgeWalk_zero_iff (r : ℕ → ℕ → Bool) (n u v : ℕ) :
    EdgeWalk r n u v 0 ↔ u = v := by rfl
@[simp] theorem edgeWalk_succ_iff (r : ℕ → ℕ → Bool) (n u v k : ℕ) :
    EdgeWalk r n u v (k + 1) ↔ ∃ w < n, EdgeWalk r n u w k ∧ r w v = true := by rfl
theorem EdgeWalk.cons {r : ℕ → ℕ → Bool} {n u w v k : ℕ} (hu : u < n) (hr : r u w = true)
    (q : EdgeWalk r n w v k) : EdgeWalk r n u v (k + 1) := by
  induction k generalizing v with
  | zero => subst q; exact ⟨u, hu, rfl, hr⟩
  | succ _ ih => rcases q with ⟨y, hy, q', hrv⟩; exact ⟨y, hy, ih q', hrv⟩
theorem edgeWalk_adjBool_iff (I : HomReconfInstance) {u v : Fin I.graph.1} :
    (∃ k, EdgeWalk (fun a b ↦ adjBool I a b) I.graph.1 u.1 v.1 k) ↔ I.graph.2.Reachable u v := by
  refine ⟨fun ⟨k, p⟩ ↦ ?_, fun hr ↦ ?_⟩
  · have hfwd : ∀ (k : ℕ) {b : ℕ} (hb : b < I.graph.1),
        EdgeWalk (fun a b ↦ adjBool I a b) I.graph.1 u.1 b k → I.graph.2.Reachable u ⟨b, hb⟩ := by
      intro k; induction k with
      | zero => intro b hb p; obtain rfl : u = ⟨b, hb⟩ := Fin.ext p; exact .refl _
      | succ _ ih => intro b hb ⟨w, hw, pw, hr⟩
                     exact (ih hw pw).trans (Adj.reachable ((adjBool_eq_true_iff I hw hb).mp hr))
    exact hfwd k v.2 p
  · rcases hr with ⟨w⟩; induction w with | nil => exact ⟨0, rfl⟩ | cons hadj _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, .cons (Fin.isLt _) ((adjBool_eq_true_iff I _ _).mpr hadj) hk⟩
private def reachStep {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m : α → ℕ) (x : α)
    (mat : List Bool) : List Bool := let n := m x
  (List.range (n * n)).map fun idx ↦ mat.getD idx false ||
    (List.range n).any fun w ↦ mat.getD ((idx / n) * n + w) false && edge (x, (w, idx % n))
/-- Reflexive (`0 ≤ d ≤ m x`) all-pairs reachability matrix. -/
def reachMat {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m : α → ℕ) (x : α) : List Bool :=
  iterUnary (fun p ↦ reachStep edge m p.1.1 p.2)
    (fun y ↦ (List.range (m y * m y)).map fun idx ↦ decide (idx / m y = idx % m y)) x (m x)
/-- Non-empty (`1 ≤ d ≤ m x`) all-pairs reachability matrix for directed cycle detection. -/
def nonEmptyReachMat {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m : α → ℕ) (x : α) : List Bool :=
  iterUnary (fun p ↦ reachStep edge m p.1.1 p.2)
    (fun y ↦ (List.range (m y * m y)).map fun idx ↦ edge (y, (idx / m y, idx % m y))) x (m x - 1)
private lemma computableInPolyTime_reachIter {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {edge : α × (ℕ × ℕ) → Bool} {m steps : α → ℕ} {init : α → List Bool} (hm : CP ea UU m)
    (hsteps : CP ea UU steps) (hinit : CP ea LB init)
    (hinit_len : ∀ x, (init x).length = m x * m x) (hedge : CP (EP ea (EP UU UU)) EB edge) :
    CP ea LB (fun x ↦ iterUnary (fun p ↦ reachStep edge m p.1.1 p.2) init x (steps x)) := by
  let encS := EP (EP ea UU) LB; let encI := EP encS UU
  let step := fun p : (α × ℕ) × List Bool ↦ reachStep edge m p.1.1 p.2
  have hmI : CP encI UU (fun q ↦ m q.1.1.1) := (pfst.comp (pfst.comp pfst)).comp hm
  have hStep : CP encS LB step :=
    ((pmul ((pfst.comp pfst).comp hm) ((pfst.comp pfst).comp hm)).build_bool_list
      ((pgetD (pfst.comp psnd) psnd).or (hmI.exists_lt ((pgetD (pfst.comp (pfst.comp psnd))
        (padd (pmul (pfst.comp (pdiv psnd hmI)) (pfst.comp hmI)) psnd)).and
        (((pfst.comp (pfst.comp (pfst.comp pfst))).prodMk
          (psnd.prodMk (pfst.comp (pmod psnd hmI)))).comp hedge))))).of_eq fun _ ↦ rfl
  rcases hm.exists_output_length_poly with ⟨Bm, hBm⟩
  exact hsteps.iterate_unary hinit hStep (Bm * Bm) fun x j _ ↦ by
    have hlen : ∀ k, (iterUnary step init x k).length = m x * m x := fun k ↦ by
      cases k <;> [rw [iterUnary_zero, hinit_len]; (rw [iterUnary_succ]; simp [step, reachStep])]
    rw [hlen j, Polynomial.eval_mul]
    have hmx : m x ≤ Bm.eval (ea x).length := by simpa [length_unaryUnit] using hBm x
    exact Nat.mul_le_mul hmx hmx
theorem computableInPolyTime_reachMat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {edge : α × (ℕ × ℕ) → Bool} {m : α → ℕ} (hm : ComputableInPolyTime ea unaryUnit m)
    (hedge : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool edge) : ComputableInPolyTime ea id (reachMat edge m) :=
  (computableInPolyTime_reachIter hm hm ((pmul hm hm).build_bool_list
    (peq (pdiv psnd (pfst.comp hm)) (pmod psnd (pfst.comp hm))) |>.of_eq fun _ ↦ rfl)
    (fun _ ↦ by simp) hedge).of_eq fun _ ↦ rfl
theorem computableInPolyTime_nonEmptyReachMat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {edge : α × (ℕ × ℕ) → Bool} {m : α → ℕ} (hm : ComputableInPolyTime ea unaryUnit m)
    (hedge : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool edge) : ComputableInPolyTime ea id (nonEmptyReachMat edge m) :=
  (computableInPolyTime_reachIter hm (psub hm (pconst 1)) ((pmul hm hm).build_bool_list
    ((pfst.prodMk ((pdiv psnd (pfst.comp hm)).prodMk (pmod psnd (pfst.comp hm)))).comp hedge)
      |>.of_eq fun _ ↦ rfl) (fun _ ↦ by simp) hedge).of_eq fun _ ↦ rfl
private lemma reachIter_getD_iff {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m : α → ℕ) (x : α)
    (init : α → List Bool) (d₀ : ℕ)
    (hinit : ∀ a < m x, ∀ b < m x, (init x).getD (a * m x + b) false = true ↔
      ∃ d, d₀ ≤ d ∧ d ≤ d₀ ∧ EdgeWalk (fun c e ↦ edge (x, (c, e))) (m x) a b d) :
    ∀ k, ∀ a < m x, ∀ b < m x,
      (iterUnary (fun p ↦ reachStep edge m p.1.1 p.2) init x k).getD (a * m x + b) false = true ↔
        ∃ d, d₀ ≤ d ∧ d ≤ d₀ + k ∧ EdgeWalk (fun c e ↦ edge (x, (c, e))) (m x) a b d
  | 0, a, ha, b, hb => by simpa [iterUnary_zero] using hinit a ha b hb
  | k + 1, a, ha, b, hb => by
    rw [iterUnary_succ, reachStep, getD_map_range _ _ _ (add_mul_lt_mul ha hb), mul_add_div_eq hb,
      mul_add_mod_eq hb, Bool.or_eq_true, reachIter_getD_iff edge m x init d₀ hinit k a ha b hb,
      List.any_eq_true]; simp only [List.mem_range, Bool.and_eq_true]
    refine ⟨fun h ↦ ?_, fun ⟨d, hd1, hd2, hw⟩ ↦ ?_⟩
    · rcases h with ⟨d, hd1, _, hw⟩ | ⟨w, hw, hm, hr⟩; · exact ⟨d, hd1, by omega, hw⟩
      obtain ⟨d, _, _, pw⟩ := (reachIter_getD_iff edge m x init d₀ hinit k a ha w hw).mp hm
      exact ⟨d + 1, by omega, by omega, ⟨w, hw, pw, hr⟩⟩
    · by_cases hdk : d ≤ d₀ + k; · exact Or.inl ⟨d, hd1, hdk, hw⟩
      obtain rfl : d = (d₀ + k) + 1 := (by omega); rcases hw with ⟨w, hw, pw, hr⟩
      exact Or.inr ⟨w, hw, (reachIter_getD_iff edge m x init d₀ hinit k a ha w hw).mpr
        ⟨d₀ + k, by omega, le_rfl, pw⟩, hr⟩
theorem getD_reachMat_eq_true_iff {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m : α → ℕ) (x : α)
    {u v : ℕ} (hu : u < m x) (hv : v < m x) :
    (reachMat edge m x).getD (u * m x + v) false = true ↔
      ∃ d ≤ m x, EdgeWalk (fun a b ↦ edge (x, (a, b))) (m x) u v d := by
  simpa [reachMat] using reachIter_getD_iff edge m x _ 0 (fun a ha b hb ↦ by
    rw [getD_map_range _ _ _ (add_mul_lt_mul ha hb), mul_add_div_eq hb, mul_add_mod_eq hb,
      decide_eq_true_eq]; exact ⟨fun h ↦ ⟨0, le_rfl, le_rfl, h⟩,
      fun ⟨d, _, _, hw⟩ ↦ by obtain rfl : d = 0 := (by omega); exact hw⟩) (m x) u hu v hv
theorem getD_nonEmptyReachMat_eq_true_iff {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m : α → ℕ)
    (x : α) {u v : ℕ} (hu : u < m x) (hv : v < m x) :
    (nonEmptyReachMat edge m x).getD (u * m x + v) false = true ↔
      ∃ d, 1 ≤ d ∧ d ≤ m x ∧ EdgeWalk (fun a b ↦ edge (x, (a, b))) (m x) u v d := by
  simpa [nonEmptyReachMat, show 1 + (m x - 1) = m x by omega] using
    reachIter_getD_iff edge m x _ 1 (fun a ha b hb ↦ by
      rw [getD_map_range _ _ _ (add_mul_lt_mul ha hb), mul_add_div_eq hb, mul_add_mod_eq hb]
      exact ⟨fun h ↦ ⟨1, le_rfl, le_rfl, ⟨a, ha, rfl, h⟩⟩, fun ⟨d, _, _, hw⟩ ↦ by
        obtain rfl : d = 1 := (by omega); rcases hw with ⟨_, _, rfl, hr⟩; exact hr⟩)
      (m x - 1) u hu v hv
end Reachability

section BFS
private def bfsInit (n q : ℕ) : List Bool := (List.range (n * (n + 1))).map fun idx ↦
  decide (idx / (n + 1) = q) && (decide (idx % (n + 1) = n) || decide (idx % (n + 1) < q))
private def bfsStep {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m : α → ℕ) (x : α)
    (tbl : List Bool) : List Bool := let n := m x
  (List.range (n * (n + 1))).map fun idx ↦ let v := idx / (n + 1); let j := idx % (n + 1)
    let vis := fun u ↦ tbl.getD (u * (n + 1) + n) false && edge (x, (u, v))
    if tbl.getD (v * (n + 1) + n) false then tbl.getD idx false
    else if j = n then (List.range n).any vis
    else (List.range n).any vis && (List.range (j + 1)).all fun u ↦ !(vis u)
/-- Synchronous BFS visited/parent table of size `m x * (m x + 1)` from root `root x`. -/
def bfsParentTable {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m root : α → ℕ) (x : α) : List Bool :=
  iterUnary (fun p ↦ bfsStep edge m p.1.1 p.2) (fun y ↦ bfsInit (m y) (root y)) x (m x)
/-- Visited flag for vertex `v` in a `bfsParentTable` of size `n * (n + 1)`. -/
def bfsVisited (tbl : List Bool) (n v : ℕ) : Bool := tbl.getD (v * (n + 1) + n) false
theorem bfsVisited_def (tbl : List Bool) (n v : ℕ) :
    bfsVisited tbl n v = tbl.getD (v * (n + 1) + n) false := by rfl
theorem bfsVisited_eq_false_of_le {tbl : List Bool} {n v : ℕ}
    (h : tbl.length ≤ v * (n + 1) + n) : bfsVisited tbl n v = false := by
  rw [bfsVisited_def, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
/-- Unary-encoded BFS parent of vertex `v` in a `bfsParentTable` of size `n * (n + 1)`. -/
def bfsParent (tbl : List Bool) (n v : ℕ) : ℕ := if bfsVisited tbl n v then
  ((List.range n).filter fun j ↦ tbl.getD (v * (n + 1) + j) false).length else v
theorem bfsParent_def (tbl : List Bool) (n v : ℕ) :
    bfsParent tbl n v = (if bfsVisited tbl n v then
      ((List.range n).filter fun j ↦ tbl.getD (v * (n + 1) + j) false).length else v) := by rfl
theorem bfsParent_le (tbl : List Bool) (n v : ℕ) : bfsParent tbl n v ≤ max n v := by
  rw [bfsParent_def]; split_ifs
  · exact le_trans ((List.length_filter_le _ _).trans (by simp)) (le_max_left _ _)
  · exact le_max_right _ _
theorem computableInPolyTime_bfsVisited : ComputableInPolyTime
    (encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit))
    encodeBool (fun p ↦ bfsVisited p.1 p.2.1 p.2.2) :=
  (pgetD pfst (padd (pmul (psnd.comp psnd) (padd (psnd.comp pfst) (pconst 1)))
    (psnd.comp pfst))).of_eq fun _ ↦ rfl
theorem computableInPolyTime_bfsParent : ComputableInPolyTime
    (encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit))
    unaryUnit (fun p ↦ bfsParent p.1 p.2.1 p.2.2) :=
  (computableInPolyTime_bfsVisited.ite ((psnd.comp pfst).count_lt (pgetD (pfst.comp pfst)
    (padd (pmul (pfst.comp (psnd.comp psnd)) (padd (pfst.comp (psnd.comp pfst)) (pconst 1)))
      psnd))) (psnd.comp psnd)).of_eq fun _ ↦ rfl
theorem computableInPolyTime_bfsParentTable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {edge : α × (ℕ × ℕ) → Bool} {m root : α → ℕ} (hm : ComputableInPolyTime ea unaryUnit m)
    (hedge : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool edge) (hroot : ComputableInPolyTime ea unaryUnit root) :
    ComputableInPolyTime ea id (bfsParentTable edge m root) := by
  let encS := EP (EP ea UU) LB; let encI := EP encS UU
  let step := fun p : (α × ℕ) × List Bool ↦ bfsStep edge m p.1.1 p.2
  let init := fun y : α ↦ bfsInit (m y) (root y)
  have hmS : CP encS UU (fun p ↦ m p.1.1) := (pfst.comp pfst).comp hm
  have hmI : CP encI UU (fun q ↦ m q.1.1.1) := pfst.comp hmS
  have hm1I := padd hmI (pconst 1); have hmatI : CP encI LB (fun q ↦ q.1.2) := pfst.comp psnd
  have hvI := pdiv psnd hm1I; have hjI := pmod psnd hm1I
  have hCand := (pgetD (pfst.comp hmatI) (padd (pmul psnd (pfst.comp hm1I)) (pfst.comp hmI))).and
    (((pfst.comp (pfst.comp (pfst.comp pfst))).prodMk (psnd.prodMk (pfst.comp hvI))).comp hedge)
  have hInit : CP ea LB init := ((pmul hm (padd hm (pconst 1))).build_bool_list
    ((peq (pdiv psnd (padd (pfst.comp hm) (pconst 1))) (pfst.comp hroot)).and
      ((peq (pmod psnd (padd (pfst.comp hm) (pconst 1))) (pfst.comp hm)).or
        (plt (pmod psnd (padd (pfst.comp hm) (pconst 1))) (pfst.comp hroot))))).of_eq fun _ ↦ rfl
  have hStep : CP encS LB step :=
    ((pmul hmS (padd hmS (pconst 1))).build_bool_list
      ((pgetD hmatI (padd (pmul hvI hm1I) hmI)).ite (pgetD hmatI psnd)
        ((peq hjI hmI).ite (hmI.exists_lt hCand) ((hmI.exists_lt hCand).and
          ((padd hjI (pconst 1)).forall_lt hCand.not))))).of_eq fun _ ↦ by
      dsimp only [step, bfsStep, Function.comp_apply]; simp only [decide_eq_true_eq]
  rcases hm.exists_output_length_poly with ⟨Bm, hBm⟩
  exact (hm.iterate_unary hInit hStep (Bm * (Bm + Polynomial.C 1)) fun x j _ ↦ by
    have hlen : ∀ k, (iterUnary step init x k).length = m x * (m x + 1) := fun k ↦ by
      cases k <;> [(rw [iterUnary_zero]; simp [init, bfsInit]);
        (rw [iterUnary_succ]; simp [step, bfsStep])]
    rw [hlen j, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    have hmx : m x ≤ Bm.eval (ea x).length := by simpa [length_unaryUnit] using hBm x
    exact Nat.mul_le_mul hmx (by omega)).of_eq fun _ ↦ rfl
private lemma filter_range_lt {n u : ℕ} (hu : u ≤ n) :
    (List.range n).filter (fun j ↦ decide (j < u)) = List.range u := by
  induction n with | zero => obtain rfl : u = 0 := (by omega); rfl | succ n ih =>
    rcases eq_or_lt_of_le hu with rfl | hlt
    · exact List.filter_eq_self.mpr fun j hj ↦ decide_eq_true (List.mem_range.mp hj)
    · rw [List.range_succ, List.filter_append, ih (Nat.le_of_lt_succ hlt), List.filter_cons_of_neg
        (by simp; omega), List.filter_nil, List.append_nil]
private def BfsTableInv (r : ℕ → ℕ → Bool) (n q k : ℕ) (t : List Bool) : Prop :=
  t.length = n * (n + 1) ∧ (∀ v < n, bfsVisited t n v = true ↔ ∃ d ≤ k, EdgeWalk r n q v d) ∧
  (∀ v < n, bfsVisited t n v = true → v ≠ q → bfsParent t n v < n ∧
    r (bfsParent t n v) v = true ∧ bfsVisited t n (bfsParent t n v) = true ∧
      ∃ d < k, EdgeWalk r n q (bfsParent t n v) d ∧ ∀ d', EdgeWalk r n q v d' → d < d')
theorem bfsParentTable_spec {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m root : α → ℕ) (x : α) :
    let n := m x; let q := root x; let tbl := bfsParentTable edge m root x
    let r := fun a b ↦ edge (x, (a, b))
    tbl.length = n * (n + 1) ∧
    (∀ v < n, bfsVisited tbl n v = true ↔ ∃ d ≤ n, EdgeWalk r n q v d) ∧
    (∀ v < n, bfsVisited tbl n v = true → v ≠ q → let u := bfsParent tbl n v
      u < n ∧ r u v = true ∧ bfsVisited tbl n u = true ∧
        ∃ d < n, EdgeWalk r n q u d ∧ ∀ d', EdgeWalk r n q v d' → d < d') := by
  intro n q tbl r; let step := fun p : (α × ℕ) × List Bool ↦ bfsStep edge m p.1.1 p.2
  let init := fun y : α ↦ bfsInit (m y) (root y)
  suffices ∀ k, BfsTableInv r n q k (iterUnary step init x k) from this n
  intro k; induction k with
  | zero =>
    have hinit : ∀ v < n, bfsVisited (bfsInit n q) n v = decide (v = q) := fun v hv ↦ by
      rw [bfsVisited, bfsInit, getD_map_range _ _ _ (add_mul_lt_mul hv (Nat.lt_succ_self n)),
        mul_add_div_eq (Nat.lt_succ_self n), mul_add_mod_eq (Nat.lt_succ_self n)]; simp
    refine ⟨by rw [iterUnary_zero]; simp [init, bfsInit, n], fun v hv ↦ ?_,
      fun v hv hw hne ↦ ?_⟩
    · rw [iterUnary_zero, show init x = bfsInit n q from rfl, hinit v hv, decide_eq_true_eq]
      exact ⟨fun h ↦ h ▸ ⟨0, le_rfl, rfl⟩,
        fun ⟨d, _, hw⟩ ↦ by obtain rfl : d = 0 := (by omega); exact hw.symm⟩
    · rw [iterUnary_zero, show init x = bfsInit n q from rfl, hinit v hv, decide_eq_true_eq] at hw
      exact (hne hw).elim
  | succ k ih =>
    obtain ⟨_, hvis_ih, hpar⟩ := ih
    set t := iterUnary step init x k; set t' := iterUnary step init x (k + 1)
    have ht' : t' = bfsStep edge m x t := iterUnary_succ _ _ _ _
    have hstep : ∀ v < n, ∀ j < n + 1, t'.getD (v * (n + 1) + j) false =
        if bfsVisited t n v then t.getD (v * (n + 1) + j) false
        else if j = n then (List.range n).any fun u ↦ bfsVisited t n u && r u v
        else ((List.range n).any fun u ↦ bfsVisited t n u && r u v) &&
          (List.range (j + 1)).all fun u ↦ !(bfsVisited t n u && r u v) := fun v hv j hj ↦ by
      rw [ht', bfsStep, getD_map_range _ _ _ (add_mul_lt_mul hv hj), mul_add_div_eq hj,
        mul_add_mod_eq hj]; rfl
    have hkeep : ∀ v < n, bfsVisited t n v = true → ∀ j < n + 1,
        t'.getD (v * (n + 1) + j) false = t.getD (v * (n + 1) + j) false :=
      fun v hv hvt j hj ↦ by rw [hstep v hv j hj]; split_ifs; rfl
    have hmono : ∀ u < n, bfsVisited t n u = true → bfsVisited t' n u = true :=
      fun u hu huv ↦ by rw [bfsVisited, hkeep u hu huv n (Nat.lt_succ_self n)]; exact huv
    refine ⟨by rw [ht']; simp [bfsStep, n], fun v hv ↦ ?_, fun v hv hv_vis' hne ↦ ?_⟩
    · by_cases hv_vis : bfsVisited t n v = true
      · rw [hmono v hv hv_vis]; obtain ⟨d, _, hw⟩ := (hvis_ih v hv).mp hv_vis
        exact ⟨fun _ ↦ ⟨d, by omega, hw⟩, fun _ ↦ rfl⟩
      · rw [bfsVisited, hstep v hv n (Nat.lt_succ_self n), ite_eq_right hv_vis, ite_eq_left rfl,
          List.any_eq_true]; simp only [List.mem_range, Bool.and_eq_true]
        refine ⟨fun ⟨u, hu, huv, hruv⟩ ↦ let ⟨d, _, hw⟩ := (hvis_ih u hu).mp huv
          ⟨d + 1, by omega, ⟨u, hu, hw, hruv⟩⟩, fun ⟨d, hd, hw⟩ ↦ ?_⟩
        by_cases hdk : d ≤ k; · exact (hv_vis ((hvis_ih v hv).mpr ⟨d, hdk, hw⟩)).elim
        obtain rfl : d = k + 1 := (by omega); rcases hw with ⟨u, hu, pw, hr⟩
        exact ⟨u, hu, (hvis_ih u hu).mpr ⟨k, le_rfl, pw⟩, hr⟩
    · by_cases hv_vis : bfsVisited t n v = true
      · have hpeq : bfsParent t' n v = bfsParent t n v := by
          rw [bfsParent, bfsParent, ite_eq_left (hmono v hv hv_vis), ite_eq_left hv_vis]; congr 1
          exact List.filter_congr fun j hj ↦
            hkeep v hv hv_vis j (by have := List.mem_range.mp hj; omega)
        obtain ⟨hu, hruv, huv, d, _, pwu, hlt⟩ := hpar v hv hv_vis hne
        rw [hpeq]; exact ⟨hu, hruv, hmono _ hu huv, d, by omega, pwu, hlt⟩
      · have hex : ∃ w < n, (bfsVisited t n w && r w v) = true := by
          have hv' := hv_vis'; rw [bfsVisited, hstep v hv n (Nat.lt_succ_self n),
            ite_eq_right hv_vis, ite_eq_left rfl, List.any_eq_true] at hv'
          rcases hv' with ⟨w, hw, h12⟩; exact ⟨w, List.mem_range.mp hw, h12⟩
        classical let u := Nat.find hex; have hu_spec := Nat.find_spec hex
        have hu_min : ∀ w < u, (bfsVisited t n w && r w v) = false := fun w hw ↦
          Bool.eq_false_iff.mpr fun hpw ↦ Nat.find_min hex hw ⟨hw.trans hu_spec.1, hpw⟩
        have hpeq : bfsParent t' n v = u := by
          rw [bfsParent, ite_eq_left hv_vis', show (List.range n).filter
            (fun j ↦ t'.getD (v * (n + 1) + j) false) = (List.range n).filter
              (fun j ↦ decide (j < u)) from List.filter_congr fun j hj ↦ Bool.eq_iff_iff.mpr (by
                have hj' := List.mem_range.mp hj
                rw [hstep v hv j (by omega), ite_eq_right hv_vis, ite_eq_right hj'.ne]
                simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
                  Bool.not_eq_true', decide_eq_true_eq]
                refine ⟨fun ⟨_, hall⟩ ↦ by_contra fun hge ↦ ?_, fun _ ↦ ⟨⟨u, hu_spec.1,
                  (Bool.and_eq_true _ _).mp hu_spec.2⟩, fun w hw ↦ hu_min w (by omega)⟩⟩
                exact Bool.false_ne_true ((hall u (by omega)).symm.trans hu_spec.2)),
            filter_range_lt (Nat.le_of_lt hu_spec.1), List.length_range]
        have htu' := (Bool.and_eq_true _ _).mp hu_spec.2
        obtain ⟨d, _, pwu⟩ := (hvis_ih u hu_spec.1).mp htu'.1
        rw [hpeq]; exact ⟨hu_spec.1, htu'.2, hmono u hu_spec.1 htu'.1, d, by omega, pwu,
          fun d' pwd' ↦ by_contra fun hle ↦ hv_vis ((hvis_ih v hv).mpr ⟨d', by omega, pwd'⟩)⟩

/-- Canonical BFS table of a `HomReconfInstance` rooted at `q`. -/
noncomputable def bfsTableOfInstance (I : HomReconfInstance) (q : ℕ) : List Bool :=
  bfsParentTable (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ adjBool p.1.1 p.2.1 p.2.2)
    (fun p ↦ p.1.graph.1) Prod.snd (I, q)
theorem bfsTableOfInstance_def (I : HomReconfInstance) (q : ℕ) :
    bfsTableOfInstance I q =
      bfsParentTable (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ adjBool p.1.1 p.2.1 p.2.2)
        (fun p ↦ p.1.graph.1) Prod.snd (I, q) := by rfl
theorem computableInPolyTime_bfsTableOfInstance : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id (fun p ↦ bfsTableOfInstance p.1 p.2) :=
  (computableInPolyTime_bfsParentTable (pfst.comp computableInPolyTime_vertexCount)
    (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_adjBool) psnd).of_eq fun _ ↦ rfl
end BFS

section HWalkOps
/-- Delimited `(nH + 1)`-bit one-hot encoding of vertex `c : Fin nH`. -/
def encodeHVertex (nH : ℕ) (c : Fin nH) : List Bool :=
  true :: (List.finRange nH).map fun d ↦ decide (c = d)
theorem encodeHVertex_def (nH : ℕ) (c : Fin nH) :
    encodeHVertex nH c = (true :: (List.finRange nH).map fun d ↦ decide (c = d)) := by rfl
@[simp] lemma length_encodeHVertex (nH : ℕ) (c : Fin nH) :
    (encodeHVertex nH c).length = nH + 1 := by simp [encodeHVertex]
theorem encodeHVertex_injective (nH : ℕ) :
    Function.Injective (encodeHVertex nH) := fun _ c₂ h ↦ by
  simpa using List.map_inj_left.mp (List.cons.inj h).2 c₂ (List.mem_finRange c₂)
/-- Delimited `(nH + 1)`-bit sequence encoding of an `H`-walk `p : H.Walk u v`. -/
def encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH} (p : H.Walk u v) : List Bool :=
  p.support.flatMap (encodeHVertex nH)
theorem encodeHWalk_def {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH} (p : H.Walk u v) :
    encodeHWalk p = p.support.flatMap (encodeHVertex nH) := by rfl
@[simp] theorem encodeHWalk_nil {nH : ℕ} {H : LoopGraph (Fin nH)} (u : Fin nH) :
    encodeHWalk (.nil : H.Walk u u) = encodeHVertex nH u := by simp [encodeHWalk]
@[simp] theorem encodeHWalk_cons {nH : ℕ} {H : LoopGraph (Fin nH)} {u x v : Fin nH}
    (h : H.Adj u x) (p : H.Walk x v) :
    encodeHWalk (.cons h p) = encodeHVertex nH u ++ encodeHWalk p := by simp [encodeHWalk]
private lemma walk_support_length {V : Type*} {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.support.length = p.length + 1 := by induction p with | nil => rfl | cons _ _ ih => simp [ih]
@[simp] lemma length_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH}
    (p : H.Walk u v) : (encodeHWalk p).length = (p.length + 1) * (nH + 1) := by
  simp [encodeHWalk, List.length_flatMap, List.map_const', List.sum_replicate,
    walk_support_length]
private lemma walk_support_append {V : Type*} {H : LoopGraph V} {u v w : V}
    (p : H.Walk u v) (q : H.Walk v w) : (p.append q).support = p.support ++ q.support.tail := by
  induction p with | nil => cases q <;> rfl | cons _ _ ih => simp [ih]
@[simp] theorem encodeHWalk_append {nH : ℕ} {H : LoopGraph (Fin nH)} {u v w : Fin nH}
    (p : H.Walk u v) (q : H.Walk v w) :
    encodeHWalk (p.append q) = encodeHWalk p ++ (encodeHWalk q).drop (nH + 1) := by
  have hq : q.support = v :: q.support.tail := by cases q <;> rfl
  rw [encodeHWalk, encodeHWalk, walk_support_append, List.flatMap_append, encodeHWalk, hq,
    List.flatMap_cons, List.drop_left' (length_encodeHVertex nH v)]; rfl
theorem encodeHWalk_injective {nH : ℕ} {H : LoopGraph (Fin nH)} {u₁ v₁ u₂ v₂ : Fin nH}
    {p₁ : H.Walk u₁ v₁} {p₂ : H.Walk u₂ v₂} (h : encodeHWalk p₁ = encodeHWalk p₂) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ HEq p₁ p₂ := by
  have hlen : p₁.length = p₂.length := by
    have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos nH) (by simpa using congrArg List.length h)
    omega
  have hsup : p₁.support = p₂.support :=
    List.ext_getElem (by simp [walk_support_length, hlen]) fun i h₁ h₂ ↦
      encodeHVertex_injective nH (listBool_ext_getD (by simp) fun j hj ↦ by
        rw [length_encodeHVertex] at hj
        rw [← getD_flatMap_eq (nH + 1) _ (length_encodeHVertex nH) p₁.support h₁ hj,
          ← encodeHWalk, h, encodeHWalk,
          getD_flatMap_eq (nH + 1) _ (length_encodeHVertex nH) p₂.support h₂ hj])
  clear h; induction p₁ generalizing u₂ v₂ p₂ with
  | nil => cases p₂ with
    | nil => obtain ⟨rfl, _⟩ := List.cons.inj hsup; exact ⟨rfl, rfl, HEq.rfl⟩
    | cons _ _ => simp at hlen
  | @cons _ _ _ _ q₁ ih => cases p₂ with | nil => simp at hlen | @cons _ _ _ _ q₂ =>
      obtain ⟨rfl, hsup'⟩ := List.cons.inj hsup
      obtain ⟨rfl, rfl, hq⟩ := ih (by simp at hlen; omega) hsup'
      cases eq_of_heq hq; exact ⟨rfl, rfl, HEq.rfl⟩

/-- Walk reversal on `(nH + 1)`-bit encodings. -/
def hWalkRevBits (nH : ℕ) (L : List Bool) : List Bool := let w := nH + 1; let m := L.length / w
  (List.range L.length).map fun idx ↦ L.getD ((m - 1 - idx / w) * w + idx % w) false
theorem hWalkRevBits_def (nH : ℕ) (L : List Bool) :
    hWalkRevBits nH L =
      (let w := nH + 1; let m := L.length / w
       (List.range L.length).map fun idx ↦ L.getD ((m - 1 - idx / w) * w + idx % w) false) := by
  rfl
private lemma walk_support_reverse {V : Type*} {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.reverse.support = p.support.reverse := by induction p with | nil => rfl | cons _ _ ih =>
  rw [LoopGraph.Walk.reverse_cons, LoopGraph.Walk.concat_eq_append, walk_support_append, ih]; simp
theorem hWalkRevBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH}
    (p : H.Walk u v) : hWalkRevBits nH (encodeHWalk p) = encodeHWalk p.reverse := by
  refine listBool_ext_getD (by simp [hWalkRevBits]) fun idx h₁ ↦ ?_
  simp only [hWalkRevBits, List.length_map, List.length_range] at h₁
  have hw := Nat.succ_pos nH; have hs := walk_support_length p
  have hi := Nat.div_lt_of_lt_mul (by rwa [length_encodeHWalk, mul_comm] at h₁)
  rw [hWalkRevBits, getD_map_range _ _ _ h₁, length_encodeHWalk, Nat.mul_div_cancel _ hw,
    show p.length + 1 - 1 - idx / (nH + 1) = p.length - idx / (nH + 1) by omega, encodeHWalk,
    getD_flatMap_eq (nH + 1) _ (length_encodeHVertex nH) p.support
      (by rw [hs]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)) (Nat.mod_lt idx hw)]
  conv_rhs => rw [encodeHWalk, ← Nat.div_add_mod idx (nH + 1), mul_comm (nH + 1)]
  rw [getD_flatMap_eq (nH + 1) _ (length_encodeHVertex nH) p.reverse.support
    (by rw [walk_support_reverse, List.length_reverse, hs]; exact hi) (Nat.mod_lt idx hw)]
  congr 2; simp [walk_support_reverse, List.getElem_reverse, hs]
theorem computableInPolyTime_hWalkRevBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) id
      (fun p ↦ hWalkRevBits p.1 p.2) := by
  let enc := EP UU LB; let encI := EP enc UU
  have hw : CP encI UU (fun q ↦ q.1.1 + 1) := padd (pfst.comp pfst) (pconst 1)
  have hL : CP encI LB (fun q ↦ q.1.2) := pfst.comp psnd
  have hm : CP encI UU (fun q ↦ q.1.2.length / (q.1.1 + 1)) := pdiv (plen hL) hw
  have hidx := padd (pmul (psub (psub hm (pconst 1)) (pdiv psnd hw)) hw) (pmod psnd hw)
  exact ((plen psnd).build_bool_list (pgetD hL hidx)).of_eq fun _ ↦ by rw [hWalkRevBits_def]

/-- Walk concatenation on `(nH + 1)`-bit encodings (dropping the duplicated junction vertex). -/
def hWalkConcatBits (nH : ℕ) (L₁ L₂ : List Bool) : List Bool :=
  L₁ ++ listBoolSlice L₂ (nH + 1) (L₂.length - (nH + 1))
theorem hWalkConcatBits_def (nH : ℕ) (L₁ L₂ : List Bool) :
    hWalkConcatBits nH L₁ L₂ = L₁ ++ listBoolSlice L₂ (nH + 1) (L₂.length - (nH + 1)) := by rfl
theorem hWalkConcatBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v w : Fin nH}
    (p : H.Walk u v) (q : H.Walk v w) :
    hWalkConcatBits nH (encodeHWalk p) (encodeHWalk q) = encodeHWalk (p.append q) := by
  rw [hWalkConcatBits, listBoolSlice_eq_take_drop (by simp), List.take_of_length_le (by simp),
    encodeHWalk_append]
theorem computableInPolyTime_hWalkConcatBits : ComputableInPolyTime
    (encodeProdList unaryUnit (encodeProdList (id : List Bool → List Bool)
      (id : List Bool → List Bool)))
    id (fun p ↦ hWalkConcatBits p.1 p.2.1 p.2.2) :=
  (papp (psnd.comp pfst) (pslice (psnd.comp psnd) (padd pfst (pconst 1))
    (psub (plen (psnd.comp psnd)) (padd pfst (pconst 1))))).of_eq fun _ ↦ rfl

private def hWalkReduceStep (nH : ℕ) (L : List Bool) (k : ℕ) (st : List Bool) : List Bool :=
  let w := nH + 1; let uBits := listBoolSlice L ((L.length / w - 1 - k) * w) w
  if decide (2 * w ≤ st.length) && listBoolEq uBits (listBoolSlice st w w) then
    listBoolSlice st w (st.length - w) else uBits ++ st
/-- Stack-based backtrack reduction on `(nH + 1)`-bit `H`-walk encodings for runtime `nH`. -/
def hWalkReduceBits (nH : ℕ) (L : List Bool) : List Bool :=
  iterUnary (fun p : ((ℕ × List Bool) × ℕ) × List Bool ↦
      hWalkReduceStep p.1.1.1 p.1.1.2 p.1.2 p.2)
    (fun _ ↦ []) (nH, L) (L.length / (nH + 1))
private lemma hWalkReduceStep_cons_shift (nH : ℕ) (A B : List Bool) (hA : A.length = nH + 1)
    {k : ℕ} (hk : k < B.length / (nH + 1)) (hdiv : (nH + 1) ∣ B.length) (st : List Bool) :
    hWalkReduceStep nH (A ++ B) k st = hWalkReduceStep nH B k st := by
  rcases hdiv with ⟨m, hm⟩
  have hB : B.length / (nH + 1) = m := by rw [hm, Nat.mul_div_cancel_left _ (Nat.succ_pos nH)]
  have hlen : (A ++ B).length / (nH + 1) = m + 1 := by
    rw [List.length_append, hA, hm, add_comm, ← Nat.mul_succ,
      Nat.mul_div_cancel_left _ (Nat.succ_pos nH)]
  dsimp only [hWalkReduceStep]; rw [hlen, hB,
    show (m + 1 - 1 - k) * (nH + 1) = A.length + (m - 1 - k) * (nH + 1) by
      rw [hA, show m + 1 - 1 - k = 1 + (m - 1 - k) by rw [hB] at hk; omega, Nat.add_mul, one_mul],
    listBoolSlice_append_shift]
theorem hWalkReduceBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH}
    (p : H.Walk u v) : hWalkReduceBits nH (encodeHWalk p) = encodeHWalk p.reduce := by
  let step : ((ℕ × List Bool) × ℕ) × List Bool → List Bool :=
    fun r ↦ hWalkReduceStep r.1.1.1 r.1.1.2 r.1.2 r.2
  have hlen_p : ∀ {a b : Fin nH} (q : H.Walk a b),
      (encodeHWalk q).length / (nH + 1) = q.length + 1 := fun q ↦ by
    rw [length_encodeHWalk, Nat.mul_div_cancel _ (Nat.succ_pos nH)]
  have hcons : ∀ {a b c : Fin nH} (e : H.Adj a b) (w : H.Walk b c),
      encodeHWalk (.cons e w) = encodeHVertex nH a ++ encodeHWalk w := fun _ _ ↦ by
    simp [encodeHWalk]
  induction p with
  | nil =>
    rw [hWalkReduceBits, hlen_p, LoopGraph.Walk.length_nil, iterUnary_succ, iterUnary_zero,
      LoopGraph.Walk.reduce_nil]; dsimp only [step, hWalkReduceStep]
    rw [encodeHWalk, LoopGraph.Walk.support_nil, List.flatMap_singleton, length_encodeHVertex,
      Nat.div_self (Nat.succ_pos nH)]; simp [listBoolSlice_eq_take_drop, List.take_of_length_le]
  | @cons u x v h q ih =>
    have hrun : ∀ k ≤ q.length + 1,
        iterUnary step (fun _ ↦ []) (nH, encodeHWalk (.cons h q)) k =
          iterUnary step (fun _ ↦ []) (nH, encodeHWalk q) k := fun k hk ↦ by
      induction k with | zero => rw [iterUnary_zero, iterUnary_zero] | succ k ihk =>
        rw [iterUnary_succ, iterUnary_succ, ihk (by omega), hcons]; dsimp only [step]; exact
          hWalkReduceStep_cons_shift nH _ _ (length_encodeHVertex nH u) (by rw [hlen_p q]; omega)
            ⟨q.length + 1, by rw [length_encodeHWalk, mul_comm]⟩ _
    rw [hWalkReduceBits, hlen_p, LoopGraph.Walk.length_cons, iterUnary_succ,
      (hrun (q.length + 1) le_rfl).trans (by simpa [hWalkReduceBits, hlen_p q] using ih)]
    dsimp only [step, hWalkReduceStep]; rw [hlen_p (.cons h q), LoopGraph.Walk.length_cons,
      show q.length + 1 + 1 - 1 - (q.length + 1) = 0 by omega, Nat.zero_mul, hcons,
      ← length_encodeHVertex nH u, listBoolSlice_append_head, length_encodeHVertex,
      show (LoopGraph.Walk.cons h q).reduce = (LoopGraph.Walk.cons h q.reduce).reduce from by
        simpa using (LoopGraph.Walk.reduce_append_right (.cons h .nil) q).symm]
    cases hr : q.reduce with
    | nil => rw [LoopGraph.Walk.reduce_cons_nil, hcons]; simp [encodeHWalk, length_encodeHVertex]
    | @cons _ u' _ h' r =>
      have hu'_red : (LoopGraph.Walk.cons h' r).IsReduced := hr ▸ q.isReduced_reduce
      have hlen2 : 2 * (nH + 1) ≤ (encodeHVertex nH x ++ encodeHWalk r).length := by
        rw [List.length_append, length_encodeHVertex, length_encodeHWalk, Nat.two_mul,
          Nat.add_one_mul]; omega
      have hsl : listBoolSlice (encodeHVertex nH x ++ encodeHWalk r) (nH + 1) (nH + 1) =
          encodeHVertex nH u' := by
        have h1 := listBoolSlice_append_shift (L₁ := encodeHVertex nH x) (L₂ := encodeHWalk r)
          (lo := 0) (len := nH + 1); rw [length_encodeHVertex] at h1; rw [h1]; cases r with
        | nil => simp [encodeHWalk, listBoolSlice_eq_take_drop, List.take_of_length_le]
        | @cons _ _ _ _ r' => simpa [encodeHWalk, List.flatMap_cons, length_encodeHVertex] using
            listBoolSlice_append_head (encodeHVertex nH u') (encodeHWalk r')
      rw [hcons, hsl]; by_cases huu : u = u'
      · subst huu; simp only [decide_eq_true hlen2, Bool.true_and, listBoolEq_eq_true_iff,
          ↓reduceIte, listBoolSlice_append_tail _ _ (length_encodeHVertex nH x),
          LoopGraph.Walk.reduce_cons_cancel h r, LoopGraph.Walk.reduce_eq_self_of_isReduced
            (hu'_red.of_append_right (p := .cons h' .nil))]
      · have hne_b : listBoolEq (encodeHVertex nH u) (encodeHVertex nH u') = false :=
          Bool.eq_false_iff.mpr fun heq ↦
            huu (encodeHVertex_injective nH ((listBoolEq_eq_true_iff _ _).mp heq))
        simp only [decide_eq_true hlen2, Bool.true_and, hne_b, Bool.false_eq_true,
          LoopGraph.Walk.reduce_cons_of_ne h h' hu'_red huu, hcons]; rfl
theorem computableInPolyTime_hWalkReduceBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) id
      (fun p ↦ hWalkReduceBits p.1 p.2) := by
  let enc0 := EP UU LB; let encS := EP (EP enc0 UU) LB
  let step : ((ℕ × List Bool) × ℕ) × List Bool → List Bool :=
    fun r ↦ hWalkReduceStep r.1.1.1 r.1.1.2 r.1.2 r.2
  have hnH : CP encS UU (fun p ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
  have hw : CP encS UU (fun p ↦ p.1.1.1 + 1) := padd hnH (pconst 1)
  have hL : CP encS LB (fun p ↦ p.1.1.2) := (pfst.comp pfst).comp psnd
  have hk : CP encS UU (fun p ↦ p.1.2) := pfst.comp psnd
  have hu := pslice hL (pmul (psub (psub (pdiv (plen hL) hw) (pconst 1)) hk) hw) hw
  have hStep : CP encS LB step :=
    (((ple (pmul (pconst 2) hw) (plen psnd)).and
      ((hu.prodMk (pslice psnd hw hw)).comp computableInPolyTime_listBoolEq)).ite
      (pslice psnd hw (psub (plen psnd) hw)) (papp hu psnd)).of_eq fun _ ↦ rfl
  exact ((pdiv (plen psnd) (padd pfst (pconst 1))).iterate_unary (pconst []) hStep Polynomial.X
    fun ⟨nH, L⟩ j hj ↦ by
      have hinv : ∀ k, (iterUnary step (fun _ ↦ []) (nH, L) k).length ≤ k * (nH + 1) :=
        fun k ↦ by
          induction k with
          | zero => rw [iterUnary_zero]; simp
          | succ k ih =>
            rw [iterUnary_succ]; set st := iterUnary step (fun _ ↦ []) (nH, L) k
            dsimp only [step, hWalkReduceStep]
            split_ifs
            · simp only [length_listBoolSlice, Nat.add_one_mul]; omega
            · simp only [List.length_append, length_listBoolSlice, Nat.add_one_mul]; omega
      simp only [EP, encodeProdList_apply, LB, id_eq, length_unaryUnit,
        Polynomial.eval_X, List.length_append, List.length_map] at hj ⊢
      have hm := Nat.mul_le_mul_right (nH + 1) hj
      have hd := Nat.div_mul_le_self L.length (nH + 1)
      have hj' := hinv j
      omega).of_eq fun _ ↦ rfl
@[simp] theorem length_hWalkRevBits (nH : ℕ) (L : List Bool) :
    (hWalkRevBits nH L).length = L.length := by simp [hWalkRevBits]
theorem length_hWalkConcatBits_le (nH : ℕ) (L₁ L₂ : List Bool) :
    (hWalkConcatBits nH L₁ L₂).length ≤ L₁.length + L₂.length := by
  simp [hWalkConcatBits]
theorem length_hWalkReduceBits_le (nH : ℕ) (L : List Bool) :
    (hWalkReduceBits nH L).length ≤ L.length := by
  let w := nH + 1
  let step : ((ℕ × List Bool) × ℕ) × List Bool → List Bool :=
    fun p ↦ hWalkReduceStep p.1.1.1 p.1.1.2 p.1.2 p.2
  have hinv : ∀ k, (iterUnary step (fun _ ↦ []) (nH, L) k).length ≤ k * w := fun k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; simp
    | succ k ih =>
      rw [iterUnary_succ]; set st := iterUnary step (fun _ ↦ []) (nH, L) k
      dsimp only [step, hWalkReduceStep]
      split_ifs
      · simp only [length_listBoolSlice, Nat.add_one_mul]; dsimp only [w] at ih ⊢; omega
      · simp only [List.length_append, length_listBoolSlice, Nat.add_one_mul]
        dsimp only [w] at ih ⊢; omega
  calc (hWalkReduceBits nH L).length
    _ ≤ (L.length / w) * w := hinv (L.length / w)
    _ ≤ L.length := Nat.div_mul_le_self L.length w
end HWalkOps
end Papers.arxiv_1408_2812
end
