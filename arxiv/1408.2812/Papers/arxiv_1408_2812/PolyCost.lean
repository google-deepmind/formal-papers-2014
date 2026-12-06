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

public import Papers.arxiv_1408_2812.PolyReach
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Component Walk Cost Evaluation and Minimization

Constructs uniform (varying-`H`) polynomial-time (`ComputableInPolyTime`) evaluation and
minimization primitives for Theorem 8.3 (`shortestHomReconfLanguage_inP` and
`looplessShortestHomReconfLanguage_inP`):

1. **Bounded unary summation (`sumLT`, `computableInPolyTime_sumLT`)** via `build_flatMap_bool`.
2. **Vertex-target and component cost (`vertexTargetBits`, `compDoubleCost`,
   `compDoubleCost_encodeHWalk`)**: computes $\sum_{v \in C_q} |S_v|$ for any `(I.target.1 + 1)`-bit
   walk encoding `QBits`.
3. **Mode 2 & Mode 3 optimal component costs (`mode2MinDoubleCost`, `mode3MinDoubleCost`)**:
   implements the bounded coset exponent search (`coset_min_natAbs_bound`) and uniform
   prefix-bridge-suffix minimization via shortest same-parity walks in `I.target × K_2`
   (`allEven_opt_candidate_of_shortest` and `parityBfsWalkBits_spec`) in polynomial time.

## Main declarations

- `Papers.arxiv_1408_2812.vertexTargetBits`, `Papers.arxiv_1408_2812.compDoubleCost`,
  `Papers.arxiv_1408_2812.compDoubleCost_encodeHWalk`
- `Papers.arxiv_1408_2812.mode2MinDoubleCost`,
  `Papers.arxiv_1408_2812.mode2MinDoubleCost_spec`
- `Papers.arxiv_1408_2812.mode3MinDoubleCost`,
  `Papers.arxiv_1408_2812.mode3MinDoubleCost_spec`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 8, lines 861–892 (Theorem 8.3, uniform polynomial-time optimization over $\Pi'$ in
  cases 1, 2, 3).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalPolyCostCombinators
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
private lemma padd {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x + g x) := (h₁.prodMk h₂).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x * g x) := (h₁.prodMk h₂).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x / g x) := (h₁.prodMk h₂).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x % g x) := (h₁.prodMk h₂).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x ≤ g x)) := (h₁.prodMk h₂).comp computableInPolyTime_le_unary
private lemma prep {f : α → ℕ} {g : α → Bool} (hf : CP ea UU f) (hg : CP ea EB g) :
    CP ea LB (fun x ↦ List.replicate (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_list_replicate
end

/-- Bounded unary summation `∑ i < bound x, f (x, i)`. -/
def sumLT {α : Type} (bound : α → ℕ) (f : α × ℕ → ℕ) (x : α) : ℕ :=
  ((List.range (bound x)).map fun i ↦ f (x, i)).sum

theorem sumLT_def {α : Type} (bound : α → ℕ) (f : α × ℕ → ℕ) (x : α) :
    sumLT bound f x = ((List.range (bound x)).map fun i ↦ f (x, i)).sum := by rfl

theorem computableInPolyTime_sumLT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℕ} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (sumLT bound f) :=
  ((hbound.build_flatMap_bool (prep hf (pconst true))).comp
    (computableInPolyTime_length LB)).of_eq fun x ↦ by
    change ((List.range (bound x)).flatMap fun i ↦ List.replicate (f (x, i)) true).length =
      ((List.range (bound x)).map fun i ↦ f (x, i)).sum
    rw [List.length_flatMap]; simp

theorem sum_range_map_eq (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i.1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Fin.sum_univ_castSucc, ih]

private lemma add_mul_lt_mul {u n v m : ℕ} (hu : u < n) (hv : v < m) : u * m + v < n * m := by
  have := Nat.mul_le_mul_right m hu; rw [Nat.add_one_mul] at this; omega
private lemma mul_add_div_eq {u v m : ℕ} (hv : v < m) : (u * m + v) / m = u := by
  rw [mul_comm u m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
private lemma mul_add_mod_eq {u v m : ℕ} (hv : v < m) : (u * m + v) % m = v := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]

private lemma sg_walk_support_len {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.length = p.length + 1 := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

private lemma bfsUniquePath_length_lt (I : HomReconfInstance) (q : Fin I.graph.1)
    (v : CompVertex I.graph.2 q) :
    ((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).length < I.graph.1 := by
  classical
  let p := (bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v
  have hp : p.IsPath := (bfsTree_isTree I q).uniquePath_isPath ⟨q, .refl q⟩ v
  have hsup : p.support.length = p.length + 1 := sg_walk_support_len p
  have hnodup : p.support.length ≤ Fintype.card (CompVertex I.graph.2 q) :=
    hp.support_nodup.length_le_card
  have hcard : Fintype.card (CompVertex I.graph.2 q) ≤ I.graph.1 := by
    simpa [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : CompVertex I.graph.2 q → Fin I.graph.1)
        Subtype.val_injective
  dsimp only [p] at hsup hnodup
  omega
end LocalPolyCostCombinators

section VertexTargetAndComponentCost
/-- Reduced `(I.target.1 + 1)`-bit vertex target walk `(Av)⁻¹ · Q · (Bv)` along the BFS spanning
tree path from `q` to `v`. -/
noncomputable def vertexTargetBits (I : HomReconfInstance) (q v : ℕ) (QBits : List Bool) :
    List Bool :=
  let nH := I.target.1
  hWalkMulBits nH (hWalkRevBits nH (hWalkReduceBits nH (bfsTreeWalkAlphaBits I q v)))
    (hWalkMulBits nH QBits (hWalkReduceBits nH (bfsTreeWalkBetaBits I q v)))

theorem vertexTargetBits_def (I : HomReconfInstance) (q v : ℕ) (QBits : List Bool) :
    vertexTargetBits I q v QBits =
      hWalkMulBits I.target.1
        (hWalkRevBits I.target.1 (hWalkReduceBits I.target.1 (bfsTreeWalkAlphaBits I q v)))
        (hWalkMulBits I.target.1 QBits
          (hWalkReduceBits I.target.1 (bfsTreeWalkBetaBits I q v))) := by rfl

theorem computableInPolyTime_vertexTargetBits : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) id) id
    (fun p ↦ vertexTargetBits p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let eArg := EP encodeHomReconf (EP UU UU); let enc := EP eArg LB
  have hfst : CP enc eArg Prod.fst := pfst
  have hsnd : CP enc LB Prod.snd := psnd
  have hnH : CP enc UU (fun p ↦ p.1.1.target.1) :=
    (hfst.comp pfst).comp computableInPolyTime_targetCount
  have ha := (hnH.prodMk ((hnH.prodMk (hfst.comp computableInPolyTime_bfsTreeWalkAlphaBits)).comp
    computableInPolyTime_hWalkReduceBits)).comp computableInPolyTime_hWalkRevBits
  have hb := (hnH.prodMk (hsnd.prodMk
    ((hnH.prodMk (hfst.comp computableInPolyTime_bfsTreeWalkBetaBits)).comp
      computableInPolyTime_hWalkReduceBits))).comp computableInPolyTime_hWalkMulBits
  exact ((hnH.prodMk (ha.prodMk hb)).comp computableInPolyTime_hWalkMulBits).of_eq fun _ ↦ rfl

theorem vertexTargetBits_encodeHWalk (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    (q : Fin I.graph.1) (v : CompVertex I.graph.2 q)
    (Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩)) :
    let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
    let W := ((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).mapLe (bfsTree_le I q)
    vertexTargetBits I q.1 v.1.1 (encodeHWalk Q.walk) =
      encodeHWalk (vertexTarget αq βq W Q).walk := by
  intro αq βq W
  rw [vertexTargetBits_def, bfsTreeWalkAlphaBits_eq I q hα v, bfsTreeWalkBetaBits_eq I q hβ v,
    hWalkReduceBits_encodeHWalk, ← ReducedWalk.walk_ofWalk (mapWalk αq W),
    hWalkRevBits_encodeHWalk, ← ReducedWalk.walk_inv, hWalkReduceBits_encodeHWalk,
    ← ReducedWalk.walk_ofWalk (mapWalk βq W), hWalkMulBits_encodeHWalk,
    hWalkMulBits_encodeHWalk, vertexTarget_def]

/-- Total doubled recoloring length `∑ v ∈ C_q, |vertexTarget W_v Q|` computed in unary. -/
noncomputable def compDoubleCost (I : HomReconfInstance) (q : ℕ) (QBits : List Bool) : ℕ :=
  sumLT (fun p : (HomReconfInstance × ℕ) × List Bool ↦ p.1.1.graph.1)
    (fun r ↦ if bfsVisited (bfsTableOfInstance r.1.1.1 r.1.1.2) r.1.1.1.graph.1 r.2 then
      hWalkLenBits r.1.1.1.target.1 (vertexTargetBits r.1.1.1 r.1.1.2 r.2 r.1.2) else 0)
    ((I, q), QBits)

theorem compDoubleCost_def (I : HomReconfInstance) (q : ℕ) (QBits : List Bool) :
    compDoubleCost I q QBits =
      sumLT (fun p : (HomReconfInstance × ℕ) × List Bool ↦ p.1.1.graph.1)
        (fun r ↦ if bfsVisited (bfsTableOfInstance r.1.1.1 r.1.1.2) r.1.1.1.graph.1 r.2 then
          hWalkLenBits r.1.1.1.target.1 (vertexTargetBits r.1.1.1 r.1.1.2 r.2 r.1.2) else 0)
        ((I, q), QBits) := by rfl

theorem computableInPolyTime_compDoubleCost : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) id) unaryUnit
    (fun p ↦ compDoubleCost p.1.1 p.1.2 p.2) := by
  let eIq := EP encodeHomReconf UU; let enc0 := EP eIq LB; let encR := EP enc0 UU
  have hIq : CP encR eIq (fun r ↦ r.1.1) := (pfst : CP encR enc0 Prod.fst).comp pfst
  have hI : CP encR encodeHomReconf (fun r ↦ r.1.1.1) := hIq.comp pfst
  have hq : CP encR UU (fun r ↦ r.1.1.2) := hIq.comp psnd
  have hQ : CP encR LB (fun r ↦ r.1.2) := (pfst : CP encR enc0 Prod.fst).comp psnd
  have hv : CP encR UU (fun r ↦ r.2) := psnd
  have hn : CP encR UU (fun r ↦ r.1.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hnH : CP encR UU (fun r ↦ r.1.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have htbl : CP encR LB (fun r ↦ bfsTableOfInstance r.1.1.1 r.1.1.2) :=
    (hI.prodMk hq).comp computableInPolyTime_bfsTableOfInstance
  have hvis := (htbl.prodMk (hn.prodMk hv)).comp computableInPolyTime_bfsVisited
  have hvt := ((hI.prodMk (hq.prodMk hv)).prodMk hQ).comp computableInPolyTime_vertexTargetBits
  have hlen := (hnH.prodMk hvt).comp computableInPolyTime_hWalkLenBits
  have hbound : CP enc0 UU (fun p ↦ p.1.1.graph.1) :=
    (pfst : CP enc0 eIq Prod.fst).comp (pfst.comp computableInPolyTime_vertexCount)
  exact (computableInPolyTime_sumLT hbound (hvis.ite hlen (pconst 0))).of_eq fun _ ↦ rfl

private lemma sum_dite_compVertex {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    [Fintype { v : Fin n // P v }] (g : { v : Fin n // P v } → ℕ) :
    (∑ x : Fin n, if h : P x then g ⟨x, h⟩ else 0) = ∑ v : { v : Fin n // P v }, g v := by
  have hcon : (∑ x : Fin n, if h : P x then g ⟨x, h⟩ else 0) =
      ∑ x : Fin n, if P x then (if h : P x then g ⟨x, h⟩ else 0) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : P x <;> simp [hx]
  rw [hcon, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (v : { v : Fin n // P v }) _ ↦ v.1)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    fun v _ ↦ by simp [v.2]).symm

theorem compDoubleCost_encodeHWalk (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    (q : Fin I.graph.1) [Fintype (CompVertex I.graph.2 q)]
    (Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩)) :
    let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
    let walks : ∀ v : CompVertex I.graph.2 q, (compSubgraph I.graph.2 q).Walk ⟨q, .refl q⟩ v :=
      fun v ↦ ((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).mapLe (bfsTree_le I q)
    compDoubleCost I q.1 (encodeHWalk Q.walk) =
      ∑ v : CompVertex I.graph.2 q, (vertexTarget αq βq (walks v) Q).walk.length := by
  classical
  intro αq βq walks
  rw [compDoubleCost_def, sumLT_def, sum_range_map_eq]
  have hcong : ∀ v : Fin I.graph.1,
      (if bfsVisited (bfsTableOfInstance I q.1) I.graph.1 v.1 then
        hWalkLenBits I.target.1 (vertexTargetBits I q.1 v.1 (encodeHWalk Q.walk)) else 0) =
      if h : I.graph.2.Reachable q v then
        (vertexTarget αq βq (walks ⟨v, h⟩) Q).walk.length else 0 := fun v ↦ by
    by_cases hr : I.graph.2.Reachable q v
    · have hb := (bfsVisited_eq_true_iff_reachable I q v).mpr hr
      rw [ite_eq_left hb, dite_eq_left hr, vertexTargetBits_encodeHWalk I hα hβ q ⟨v, hr⟩ Q,
        hWalkLenBits_encodeHWalk]
    · have hb : bfsVisited (bfsTableOfInstance I q.1) I.graph.1 v.1 = false :=
        Bool.eq_false_iff.mpr fun h ↦ hr ((bfsVisited_eq_true_iff_reachable I q v).mp h)
      rw [ite_eq_right (by simp [hb]), dite_eq_right hr]
  simp_rw [hcong]
  exact sum_dite_compVertex fun v ↦ (vertexTarget αq βq (walks v) Q).walk.length

theorem even_compDoubleCost_encodeHWalk (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    (Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩)) (hQ : Even Q.walk.length) :
    Even (compDoubleCost I q.1 (encodeHWalk Q.walk)) := by
  classical
  rw [compDoubleCost_encodeHWalk I hα hβ q Q]
  exact Finset.sum_induction _ (fun m ↦ Even m) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
    fun v _ ↦ even_length_vertexTarget _ hQ

/-- Relates the sum of canonical vertex-target walk lengths on `q`'s component to
`compDoubleCost`. -/
theorem sum_canonicalVertexTarget_eq_compDoubleCost (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    [Fintype (CompVertex I.graph.2 q)]
    {Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩)}
    (hvalid : IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2
      (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q) :
    (∑ v : CompVertex I.graph.2 q,
      (canonicalVertexTarget (compSubgraph_connected I.graph.2 q)
        (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q)
        ⟨q, .refl q⟩ Q v).walk.length) =
      compDoubleCost I q.1 (encodeHWalk Q.walk) := by
  rw [compDoubleCost_encodeHWalk I hα hβ q Q]
  exact Finset.sum_congr rfl fun v _ ↦
    congrArg (fun w ↦ w.walk.length) (canonicalVertexTarget_eq_of_walk hvalid
      (((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).mapLe (bfsTree_le I q)))
end VertexTargetAndComponentCost

section Mode2Optimization
/-- Candidate doubled component cost at shifted coset exponent `(i : ℤ) - M` in Mode 2. -/
noncomputable def mode2CandCost (I : HomReconfInstance) (q i : ℕ) : ℕ :=
  let nH := I.target.1
  let P := compRealizableWitnessBits I q
  let R := compRealizableRootBits I q
  let M := compDoubleCost I q P + hWalkLenBits nH P + 1
  compDoubleCost I q (hWalkMulBits nH (hWalkZPowDiffBits nH R i M) P)

/-- Symmetric exponent bound `B₀ + |P| + 1` for coset search in Mode 2. -/
noncomputable def mode2SearchBound (I : HomReconfInstance) (q : ℕ) : ℕ :=
  let P := compRealizableWitnessBits I q
  compDoubleCost I q P + hWalkLenBits I.target.1 P + 1

private lemma cp_mode2CandCost : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) unaryUnit) unaryUnit
    (fun r ↦ mode2CandCost r.1.1 r.1.2 r.2) := by
  let enc0 := EP encodeHomReconf UU; let encR := EP enc0 UU
  have hIq : CP encR enc0 Prod.fst := pfst
  have hnH : CP encR UU (fun r ↦ r.1.1.target.1) :=
    (hIq.comp pfst).comp computableInPolyTime_targetCount
  have hP : CP encR LB (fun r ↦ compRealizableWitnessBits r.1.1 r.1.2) :=
    hIq.comp computableInPolyTime_compRealizableWitnessBits
  have hR : CP encR LB (fun r ↦ compRealizableRootBits r.1.1 r.1.2) :=
    hIq.comp computableInPolyTime_compRealizableRootBits
  have hB : CP encR UU (fun r ↦ compDoubleCost r.1.1 r.1.2
      (compRealizableWitnessBits r.1.1 r.1.2)) :=
    (hIq.prodMk hP).comp computableInPolyTime_compDoubleCost
  have hM : CP encR UU (fun r ↦ compDoubleCost r.1.1 r.1.2
      (compRealizableWitnessBits r.1.1 r.1.2) +
      hWalkLenBits r.1.1.target.1 (compRealizableWitnessBits r.1.1 r.1.2) + 1) :=
    padd (padd hB ((hnH.prodMk hP).comp computableInPolyTime_hWalkLenBits)) (pconst 1)
  have hZ := (hnH.prodMk (hR.prodMk (psnd.prodMk hM))).comp computableInPolyTime_hWalkZPowDiffBits
  have hQ := (hnH.prodMk (hZ.prodMk hP)).comp computableInPolyTime_hWalkMulBits
  exact ((hIq.prodMk hQ).comp computableInPolyTime_compDoubleCost).of_eq fun _ ↦ rfl

/-- Minimum doubled recoloring cost on component `q` in Mode 2 (`coset`), searching bounded
powers `(i : ℤ) - M` over `i < 2 * M + 1` (`coset_min_natAbs_bound`). -/
noncomputable def mode2MinDoubleCost (I : HomReconfInstance) (q : ℕ) : ℕ :=
  firstTrueIdx (fun p ↦ compDoubleCost p.1 p.2 (compRealizableWitnessBits p.1 p.2) + 1)
    (fun r ↦ (List.range (2 * mode2SearchBound r.1.1 r.1.2 + 1)).any fun i ↦
      decide (mode2CandCost r.1.1 r.1.2 i ≤ r.2)) (I, q)

theorem mode2MinDoubleCost_def (I : HomReconfInstance) (q : ℕ) :
    mode2MinDoubleCost I q =
      firstTrueIdx (fun p ↦ compDoubleCost p.1 p.2 (compRealizableWitnessBits p.1 p.2) + 1)
        (fun r ↦ (List.range (2 * mode2SearchBound r.1.1 r.1.2 + 1)).any fun i ↦
          decide (mode2CandCost r.1.1 r.1.2 i ≤ r.2)) (I, q) := by rfl

theorem computableInPolyTime_mode2MinDoubleCost :
    ComputableInPolyTime (encodeProdList encodeHomReconf unaryUnit) unaryUnit
      (fun p ↦ mode2MinDoubleCost p.1 p.2) := by
  let enc0 := EP encodeHomReconf UU; let encC := EP enc0 UU; let encI := EP encC UU
  have hP0 : CP enc0 LB (fun p ↦ compRealizableWitnessBits p.1 p.2) :=
    computableInPolyTime_compRealizableWitnessBits
  have hB0 : CP enc0 UU (fun p ↦
      compDoubleCost p.1 p.2 (compRealizableWitnessBits p.1 p.2) + 1) :=
    padd (((computableInPolyTime_id enc0).prodMk hP0).comp
      computableInPolyTime_compDoubleCost) (pconst 1)
  have hP1 : CP encC LB (fun r ↦ compRealizableWitnessBits r.1.1 r.1.2) :=
    (pfst : CP encC enc0 Prod.fst).comp hP0
  have hnH1 : CP encC UU (fun r ↦ r.1.1.target.1) :=
    ((pfst : CP encC enc0 Prod.fst).comp pfst).comp computableInPolyTime_targetCount
  have hB1 : CP encC UU (fun r ↦ compDoubleCost r.1.1 r.1.2
      (compRealizableWitnessBits r.1.1 r.1.2)) :=
    ((pfst : CP encC enc0 Prod.fst).prodMk hP1).comp computableInPolyTime_compDoubleCost
  have hM : CP encC UU (fun r ↦ 2 * mode2SearchBound r.1.1 r.1.2 + 1) :=
    padd (pmul (pconst 2)
      (padd (padd hB1 ((hnH1.prodMk hP1).comp computableInPolyTime_hWalkLenBits))
        (pconst 1))) (pconst 1)
  have hChk : CP encI EB (fun q ↦ decide (mode2CandCost q.1.1.1 q.1.1.2 q.2 ≤ q.1.2)) :=
    ple (((pfst : CP encI encC Prod.fst).comp pfst).prodMk psnd |>.comp cp_mode2CandCost)
      ((pfst : CP encI encC Prod.fst).comp psnd)
  exact (computableInPolyTime_firstTrueIdx hB0 (hM.exists_lt hChk)).of_eq fun _ ↦ rfl

private lemma pi1_sq_eq_one_or_two_le_core {V : Type*} {H : LoopGraph V} {a : V} (R : Pi1 H a) :
    R * R = 1 ∨ 2 ≤ (R.walk.reducedCore R.isReduced).length := by
  by_cases h1 : R = 1
  · exact Or.inl (by simp [h1])
  · rcases LoopGraph.Walk.core_length_one_or_two_le h1 with hc1 | hc2
    · exact Or.inl (by simpa [sq] using Pi1.pow_eq_one_or_self_of_core_length_one hc1 2)
    · exact Or.inr hc2

theorem mode2MinDoubleCost_spec (I : HomReconfInstance)
    (hmnp : I.target.2.HasMonochromaticNeighborhood)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    (hedge_q : HasCompEdge I.graph.2 q) (hm2 : compRealizableMode I q.1 = 2) :
    Even (mode2MinDoubleCost I q.1) ∧ ∀ k : ℕ,
      HasCompWalkLe I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q k ↔
        mode2MinDoubleCost I q.1 ≤ 2 * k := by
  classical
  obtain ⟨_, _, _, h2, _⟩ := compRealizableMode_spec I hmnp hα hβ q hedge_q
  obtain ⟨_, R, P, _, _, hRe, hPe, hRb, hPb, hreal⟩ := h2 hm2
  let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
  let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
  let walks : ∀ v : CompVertex I.graph.2 q, (compSubgraph I.graph.2 q).Walk root v :=
    fun v ↦ ((bfsTree_isTree I q).uniquePath root v).mapLe (bfsTree_le I q)
  have hroot : walks root = .nil := by
    change ((bfsTree_isTree I q).uniquePath root root).mapLe (bfsTree_le I q) = .nil
    rw [(bfsTree_isTree I q).uniquePath_self root]; rfl
  let B₀ := compDoubleCost I q.1 (encodeHWalk P.walk)
  let M := B₀ + P.walk.length + 1
  have hB_eq : compDoubleCost I q.1 (compRealizableWitnessBits I q.1) = B₀ := by rw [hPb]
  have hM_eq : mode2SearchBound I q.1 = M := by
    dsimp only [mode2SearchBound]; rw [hPb, hWalkLenBits_encodeHWalk]
  have hcand_eq : ∀ i : ℕ, mode2CandCost I q.1 i =
      compDoubleCost I q.1 (encodeHWalk ((R ^ ((i : ℤ) - M)).mul P).walk) := fun i ↦ by
    dsimp only [mode2CandCost]
    rw [hPb, hRb, hWalkLenBits_encodeHWalk, hWalkZPowDiffBits_encodeHWalk, hWalkMulBits_encodeHWalk]
  have hM_lt : M < 2 * M + 1 := by omega
  have hwit_base : mode2CandCost I q.1 M = B₀ := by
    rw [hcand_eq, sub_self, zpow_zero, Pi1.one_eq, ReducedWalk.id_mul]
  let pred := fun r : (HomReconfInstance × ℕ) × ℕ ↦
    (List.range (2 * mode2SearchBound r.1.1 r.1.2 + 1)).any fun i ↦
      decide (mode2CandCost r.1.1 r.1.2 i ≤ r.2)
  have hex : ∃ c < compDoubleCost I q.1 (compRealizableWitnessBits I q.1) + 1,
      pred ((I, q.1), c) = true :=
    ⟨B₀, by rw [hB_eq]; omega, List.any_eq_true.mpr ⟨M, List.mem_range.mpr (by rw [hM_eq]; omega),
      by simp [hwit_base]⟩⟩
  have hft := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦
    compDoubleCost p.1 p.2 (compRealizableWitnessBits p.1 p.2) + 1) (P := pred)
    (x := (I, q.1)) hex
  rw [← mode2MinDoubleCost_def] at hft
  set c := mode2MinDoubleCost I q.1
  have hc_lt : c < B₀ + 1 := hB_eq ▸ hft.1
  obtain ⟨i₀, hi₀_mem, hi₀_le⟩ := List.any_eq_true.mp hft.2.1
  simp only [List.mem_range, decide_eq_true_eq] at hi₀_mem hi₀_le
  have hc_eq : c = mode2CandCost I q.1 i₀ := by
    by_contra hne
    have hlt : mode2CandCost I q.1 i₀ < c := lt_of_le_of_ne hi₀_le (fun h ↦ hne h.symm)
    have htr : pred ((I, q.1), mode2CandCost I q.1 i₀) = true :=
      List.any_eq_true.mpr ⟨i₀, List.mem_range.mpr hi₀_mem, by simp⟩
    exact Bool.false_ne_true ((hft.2.2 _ hlt).symm.trans htr)
  let Q₀ := (R ^ ((i₀ : ℤ) - M)).mul P
  have hQ₀_ev : Even Q₀.walk.length := by
    rw [ReducedWalk.even_length_mul_iff]; exact ⟨fun _ ↦ hPe, fun _ ↦ even_zpow_of_even hRe _⟩
  have hc_Q₀ : c = compDoubleCost I q.1 (encodeHWalk Q₀.walk) := hc_eq.trans (hcand_eq i₀)
  refine ⟨hc_Q₀ ▸ even_compDoubleCost_encodeHWalk I hα hβ q Q₀ hQ₀_ev,
    fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
  · obtain ⟨Q, hQ_real, hQ_sum⟩ :=
      (exists_compWalk_eq_length_iff_min_dist I.graph.2 hmnp hα.toLoopHom hβ.toLoopHom q
        hedge_q k).mp hk
    let Q' : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩) := Q
    have hQ_cost : compDoubleCost I q.1 (encodeHWalk Q'.walk) ≤ 2 * k :=
      (sum_canonicalVertexTarget_eq_compDoubleCost I hα hβ q
        (isTopologicallyValid_of_isRealizable hQ_real)).symm.trans_le hQ_sum
    by_cases hleB : compDoubleCost I q.1 (encodeHWalk Q'.walk) ≤ B₀
    · obtain ⟨n, hn⟩ := (hreal Q').mp hQ_real
      have hQ_enc : encodeHWalk Q'.walk = encodeHWalk ((R ^ n).mul P).walk :=
        congrArg (fun x : ReducedWalk I.target.2 _ _ ↦ encodeHWalk x.walk) hn
      rw [hQ_enc] at hleB hQ_cost
      have hidx : ∃ i < 2 * M + 1, mode2CandCost I q.1 i ≤
          compDoubleCost I q.1 (encodeHWalk ((R ^ n).mul P).walk) := by
        rcases pi1_sq_eq_one_or_two_le_core R with hR2 | hRcore
        · rcases (coset_min_natAbs_bound R P walks hroot).1 hR2 n with h | h
          · exact ⟨M, hM_lt, by rw [hwit_base, h]⟩
          · refine ⟨M + 1, by omega, ?_⟩
            rw [hcand_eq, show ((M + 1 : ℕ) : ℤ) - M = 1 by omega, zpow_one, h]
        · rw [compDoubleCost_encodeHWalk I hα hβ q ((R ^ n).mul P)] at hleB
          have hna := (coset_min_natAbs_bound R P walks hroot).2 hRcore B₀ n hleB
          let i := Int.toNat (n + M)
          have hni : (i : ℤ) - M = n := by dsimp only [i]; omega
          exact ⟨i, by dsimp only [i]; omega, by rw [hcand_eq, hni]⟩
      obtain ⟨i, hi, hic⟩ := hidx
      by_contra hnot; push Not at hnot
      have hlt_c : compDoubleCost I q.1 (encodeHWalk ((R ^ n).mul P).walk) < c :=
        lt_of_le_of_lt hQ_cost hnot
      have htr : pred ((I, q.1), compDoubleCost I q.1 (encodeHWalk ((R ^ n).mul P).walk)) =
          true :=
        List.any_eq_true.mpr ⟨i, List.mem_range.mpr (by rw [hM_eq]; exact hi),
          decide_eq_true hic⟩
      exact Bool.false_ne_true ((hft.2.2 _ hlt_c).symm.trans htr)
    · omega
  · refine (exists_compWalk_eq_length_iff_min_dist I.graph.2 hmnp hα.toLoopHom hβ.toLoopHom q
      hedge_q k).mpr ⟨Q₀, (hreal Q₀).mpr ⟨(i₀ : ℤ) - M, rfl⟩, ?_⟩
    exact (sum_canonicalVertexTarget_eq_compDoubleCost I hα hβ q
      (isTopologicallyValid_of_isRealizable ((hreal Q₀).mpr ⟨(i₀ : ℤ) - M, rfl⟩))).trans_le
      (hc_Q₀ ▸ hk)
end Mode2Optimization

section Mode3Optimization
/-- Reduced `(I.target.1 + 1)`-bit candidate walk `P₁ · Q'' · P₂` decoded from `m < nG^4`
in Mode 3, using uniform shortest same-parity BFS `parityBfsWalkBits` on `I.target × K_2`. -/
noncomputable def mode3CandWalkBits (I : HomReconfInstance) (q m : ℕ) : List Bool :=
  let n := I.graph.1; let nH := I.target.1
  let l := m % n; let j := (m / n) % n; let w := (m / n / n) % n; let u := m / n / n / n
  let Au := hWalkReduceBits nH (bfsTreeWalkAlphaBits I q u)
  let Bw := hWalkReduceBits nH (bfsTreeWalkBetaBits I q w)
  let P₁ := hWalkPrefixBits nH Au j
  let P₂ := hWalkRevBits nH (hWalkPrefixBits nH Bw l)
  let a := hVertexIdx nH (hWalkEndBits nH P₁)
  let b := hVertexIdx nH (hWalkStartBits nH P₂)
  let Q'' := parityBfsWalkBits I a b ((j + l) % 2)
  hWalkReduceBits nH (hWalkConcatBits nH P₁ (hWalkConcatBits nH Q'' P₂))

/-- Uniform Boolean well-formedness and parity-bridge guard for Mode 3 candidate `m < nG^4`. -/
noncomputable def mode3CandValid (I : HomReconfInstance) (q m : ℕ) : Bool :=
  let n := I.graph.1; let nH := I.target.1
  let l := m % n; let j := (m / n) % n; let w := (m / n / n) % n; let u := m / n / n / n
  let tbl := bfsTableOfInstance I q
  let Au := hWalkReduceBits nH (bfsTreeWalkAlphaBits I q u)
  let Bw := hWalkReduceBits nH (bfsTreeWalkBetaBits I q w)
  let P₁ := hWalkPrefixBits nH Au j
  let P₂ := hWalkRevBits nH (hWalkPrefixBits nH Bw l)
  let a := hVertexIdx nH (hWalkEndBits nH P₁)
  let b := hVertexIdx nH (hWalkStartBits nH P₂)
  bfsVisited tbl n u && bfsVisited tbl n w &&
    decide (j ≤ hWalkLenBits nH Au) && decide (l ≤ hWalkLenBits nH Bw) &&
    hasParityWalkBool I a b ((j + l) % 2)

private lemma cp_mode3CandWalkBits : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) unaryUnit) id
    (fun r ↦ mode3CandWalkBits r.1.1 r.1.2 r.2) := by
  let enc0 := EP encodeHomReconf UU; let encR := EP enc0 UU
  have hI : CP encR encodeHomReconf (fun r ↦ r.1.1) := (pfst : CP encR enc0 Prod.fst).comp pfst
  have hq : CP encR UU (fun r ↦ r.1.2) := (pfst : CP encR enc0 Prod.fst).comp psnd
  have hn : CP encR UU (fun r ↦ r.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hnH : CP encR UU (fun r ↦ r.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hm : CP encR UU (fun r ↦ r.2) := psnd
  have hl := pmod hm hn
  have hj := pmod (pdiv hm hn) hn
  have hw := pmod (pdiv (pdiv hm hn) hn) hn
  have hu := pdiv (pdiv (pdiv hm hn) hn) hn
  have hAu := (hnH.prodMk ((hI.prodMk (hq.prodMk hu)).comp
    computableInPolyTime_bfsTreeWalkAlphaBits)).comp computableInPolyTime_hWalkReduceBits
  have hBw := (hnH.prodMk ((hI.prodMk (hq.prodMk hw)).comp
    computableInPolyTime_bfsTreeWalkBetaBits)).comp computableInPolyTime_hWalkReduceBits
  have hP₁ := (hnH.prodMk (hAu.prodMk hj)).comp computableInPolyTime_hWalkPrefixBits
  have hP₂ := (hnH.prodMk ((hnH.prodMk (hBw.prodMk hl)).comp
    computableInPolyTime_hWalkPrefixBits)).comp computableInPolyTime_hWalkRevBits
  have ha := (hnH.prodMk ((hnH.prodMk hP₁).comp computableInPolyTime_hWalkEndBits)).comp
    computableInPolyTime_hVertexIdx
  have hb := (hnH.prodMk ((hnH.prodMk hP₂).comp computableInPolyTime_hWalkStartBits)).comp
    computableInPolyTime_hVertexIdx
  have hp := pmod (padd hj hl) (pconst 2)
  have hQ'' := (hI.prodMk (ha.prodMk (hb.prodMk hp))).comp computableInPolyTime_parityBfsWalkBits
  have hQ' := (hnH.prodMk ((hnH.prodMk (hP₁.prodMk
    ((hnH.prodMk (hQ''.prodMk hP₂)).comp computableInPolyTime_hWalkConcatBits))).comp
    computableInPolyTime_hWalkConcatBits)).comp computableInPolyTime_hWalkReduceBits
  exact hQ'.of_eq fun _ ↦ rfl

private lemma cp_mode3CandValid : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) unaryUnit) encodeBool
    (fun r ↦ mode3CandValid r.1.1 r.1.2 r.2) := by
  let enc0 := EP encodeHomReconf UU; let encR := EP enc0 UU
  have hI : CP encR encodeHomReconf (fun r ↦ r.1.1) := (pfst : CP encR enc0 Prod.fst).comp pfst
  have hq : CP encR UU (fun r ↦ r.1.2) := (pfst : CP encR enc0 Prod.fst).comp psnd
  have hn : CP encR UU (fun r ↦ r.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hnH : CP encR UU (fun r ↦ r.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hm : CP encR UU (fun r ↦ r.2) := psnd
  have hl := pmod hm hn
  have hj := pmod (pdiv hm hn) hn
  have hw := pmod (pdiv (pdiv hm hn) hn) hn
  have hu := pdiv (pdiv (pdiv hm hn) hn) hn
  have htbl := (hI.prodMk hq).comp computableInPolyTime_bfsTableOfInstance
  have hvu := (htbl.prodMk (hn.prodMk hu)).comp computableInPolyTime_bfsVisited
  have hvw := (htbl.prodMk (hn.prodMk hw)).comp computableInPolyTime_bfsVisited
  have hAu := (hnH.prodMk ((hI.prodMk (hq.prodMk hu)).comp
    computableInPolyTime_bfsTreeWalkAlphaBits)).comp computableInPolyTime_hWalkReduceBits
  have hBw := (hnH.prodMk ((hI.prodMk (hq.prodMk hw)).comp
    computableInPolyTime_bfsTreeWalkBetaBits)).comp computableInPolyTime_hWalkReduceBits
  have hP₁ := (hnH.prodMk (hAu.prodMk hj)).comp computableInPolyTime_hWalkPrefixBits
  have hP₂ := (hnH.prodMk ((hnH.prodMk (hBw.prodMk hl)).comp
    computableInPolyTime_hWalkPrefixBits)).comp computableInPolyTime_hWalkRevBits
  have ha := (hnH.prodMk ((hnH.prodMk hP₁).comp computableInPolyTime_hWalkEndBits)).comp
    computableInPolyTime_hVertexIdx
  have hb := (hnH.prodMk ((hnH.prodMk hP₂).comp computableInPolyTime_hWalkStartBits)).comp
    computableInPolyTime_hVertexIdx
  have hp := pmod (padd hj hl) (pconst 2)
  have hj_le := ple hj ((hnH.prodMk hAu).comp computableInPolyTime_hWalkLenBits)
  have hl_le := ple hl ((hnH.prodMk hBw).comp computableInPolyTime_hWalkLenBits)
  have hpar := (hI.prodMk (ha.prodMk (hb.prodMk hp))).comp computableInPolyTime_hasParityWalkBool
  exact ((((hvu.and hvw).and hj_le).and hl_le).and hpar).of_eq fun _ ↦ rfl

/-- Uniform minimum doubled recoloring cost on component `q` in Mode 3 (`allEven`), minimizing
over prefix-bridge-suffix candidates `P₁ · Q'' · P₂` (`allEven_opt_candidate_of_shortest`). -/
noncomputable def mode3MinDoubleCost (I : HomReconfInstance) (q : ℕ) : ℕ :=
  firstTrueIdx (fun p ↦ p.1.graph.1 * (4 * p.1.graph.1 + 2 * p.1.target.1) + 1)
    (fun r ↦ (List.range (r.1.1.graph.1 * r.1.1.graph.1 *
        r.1.1.graph.1 * r.1.1.graph.1)).any fun m ↦
      mode3CandValid r.1.1 r.1.2 m &&
        decide (compDoubleCost r.1.1 r.1.2 (mode3CandWalkBits r.1.1 r.1.2 m) ≤ r.2))
    (I, q)

theorem mode3MinDoubleCost_def (I : HomReconfInstance) (q : ℕ) :
    mode3MinDoubleCost I q =
      firstTrueIdx (fun p ↦ p.1.graph.1 * (4 * p.1.graph.1 + 2 * p.1.target.1) + 1)
        (fun r ↦ (List.range (r.1.1.graph.1 * r.1.1.graph.1 *
            r.1.1.graph.1 * r.1.1.graph.1)).any fun m ↦
          mode3CandValid r.1.1 r.1.2 m &&
            decide (compDoubleCost r.1.1 r.1.2 (mode3CandWalkBits r.1.1 r.1.2 m) ≤ r.2))
        (I, q) := by rfl

theorem computableInPolyTime_mode3MinDoubleCost :
    ComputableInPolyTime (encodeProdList encodeHomReconf unaryUnit) unaryUnit
      (fun p ↦ mode3MinDoubleCost p.1 p.2) := by
  let enc0 := EP encodeHomReconf UU; let encC := EP enc0 UU; let encM := EP encC UU
  have hB0 : CP enc0 UU (fun p ↦ p.1.graph.1 * (4 * p.1.graph.1 + 2 * p.1.target.1) + 1) := by
    have hn := (pfst : CP enc0 encodeHomReconf Prod.fst).comp computableInPolyTime_vertexCount
    have hnH := (pfst : CP enc0 encodeHomReconf Prod.fst).comp computableInPolyTime_targetCount
    exact padd (pmul hn (padd (pmul (pconst 4) hn) (pmul (pconst 2) hnH))) (pconst 1)
  have hnC : CP encC UU (fun r ↦ r.1.1.graph.1) :=
    ((pfst : CP encC enc0 Prod.fst).comp pfst).comp computableInPolyTime_vertexCount
  have hn4 : CP encC UU (fun r ↦
      r.1.1.graph.1 * r.1.1.graph.1 * r.1.1.graph.1 * r.1.1.graph.1) :=
    pmul (pmul (pmul hnC hnC) hnC) hnC
  have hIqM : CP encM enc0 (fun q ↦ q.1.1) := (pfst : CP encM encC Prod.fst).comp pfst
  have hcM : CP encM UU (fun q ↦ q.1.2) := (pfst : CP encM encC Prod.fst).comp psnd
  have hArg : CP encM (EP enc0 UU) (fun q ↦ (q.1.1, q.2)) := hIqM.prodMk psnd
  have hVal : CP encM EB (fun q ↦ mode3CandValid q.1.1.1 q.1.1.2 q.2) :=
    hArg.comp cp_mode3CandValid
  have hCost := (hIqM.prodMk (hArg.comp cp_mode3CandWalkBits)).comp
    computableInPolyTime_compDoubleCost
  exact (computableInPolyTime_firstTrueIdx hB0
    (hn4.exists_lt (hVal.and (ple hCost hcM)))).of_eq fun _ ↦ rfl

private lemma mode3_extract_Q (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    (q : Fin I.graph.1) {m : ℕ}
    (hm : m < I.graph.1 * I.graph.1 * I.graph.1 * I.graph.1)
    (hval : mode3CandValid I q.1 m = true) :
    ∃ Q' : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
        (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
      Even Q'.walk.length ∧ mode3CandWalkBits I q.1 m = encodeHWalk Q'.walk := by
  let n := I.graph.1; let nH := I.target.1
  have hn : 0 < n := Nat.zero_lt_of_lt q.2
  let l := m % n; let j := (m / n) % n; let w := (m / n / n) % n; let u := m / n / n / n
  have hl : l < n := Nat.mod_lt m hn
  have hj : j < n := Nat.mod_lt (m / n) hn
  have hw : w < n := Nat.mod_lt (m / n / n) hn
  have hu : u < n := by
    have h1 : m / n < n * n * n := Nat.div_lt_of_lt_mul (by rwa [mul_comm n])
    have h2 : m / n / n < n * n := Nat.div_lt_of_lt_mul (by rwa [mul_comm n])
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm n])
  dsimp only [mode3CandValid] at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨⟨hvu, hvw⟩, hj_le⟩, hl_le⟩, hpar⟩
  have hru : I.graph.2.Reachable q ⟨u, hu⟩ := (bfsVisited_eq_true_iff_reachable I q ⟨u, hu⟩).mp hvu
  have hrw : I.graph.2.Reachable q ⟨w, hw⟩ := (bfsVisited_eq_true_iff_reachable I q ⟨w, hw⟩).mp hvw
  let uV : CompVertex I.graph.2 q := ⟨⟨u, hu⟩, hru⟩
  let wV : CompVertex I.graph.2 q := ⟨⟨w, hw⟩, hrw⟩
  let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
  let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
  let walks : ∀ v : CompVertex I.graph.2 q, (compSubgraph I.graph.2 q).Walk root v :=
    fun v ↦ ((bfsTree_isTree I q).uniquePath root v).mapLe (bfsTree_le I q)
  let Au := ReducedWalk.ofWalk (mapWalk αq (walks uV))
  let Bw := ReducedWalk.ofWalk (mapWalk βq (walks wV))
  have hAu_b : hWalkReduceBits nH (bfsTreeWalkAlphaBits I q.1 u) = encodeHWalk Au.walk := by
    rw [bfsTreeWalkAlphaBits_eq I q hα uV, hWalkReduceBits_encodeHWalk, ReducedWalk.walk_ofWalk]
  have hBw_b : hWalkReduceBits nH (bfsTreeWalkBetaBits I q.1 w) = encodeHWalk Bw.walk := by
    rw [bfsTreeWalkBetaBits_eq I q hβ wV, hWalkReduceBits_encodeHWalk, ReducedWalk.walk_ofWalk]
  rw [hAu_b, hWalkLenBits_encodeHWalk] at hj_le
  rw [hBw_b, hWalkLenBits_encodeHWalk] at hl_le
  let P₁ := (Au.walk.splitAt j).2.1
  let P₂_pre := (Bw.walk.splitAt l).2.1
  let P₂ := P₂_pre.reverse
  have hP₁_b : hWalkPrefixBits nH (hWalkReduceBits nH (bfsTreeWalkAlphaBits I q.1 u)) j =
      encodeHWalk P₁ := by rw [hAu_b, hWalkPrefixBits_encodeHWalk Au.walk hj_le]
  have hP₂_b : hWalkRevBits nH (hWalkPrefixBits nH (hWalkReduceBits nH
      (bfsTreeWalkBetaBits I q.1 w)) l) = encodeHWalk P₂ := by
    rw [hBw_b, hWalkPrefixBits_encodeHWalk Bw.walk hl_le, hWalkRevBits_encodeHWalk]
  have ha_eq : hVertexIdx nH (hWalkEndBits nH
      (hWalkPrefixBits nH (hWalkReduceBits nH (bfsTreeWalkAlphaBits I q.1 u)) j)) =
      ((Au.walk.splitAt j).1).1 := by
    rw [hP₁_b, hWalkEndBits_encodeHWalk, hVertexIdx_encodeHVertex]
  have hb_eq : hVertexIdx nH (hWalkStartBits nH (hWalkRevBits nH
      (hWalkPrefixBits nH (hWalkReduceBits nH (bfsTreeWalkBetaBits I q.1 w)) l))) =
      ((Bw.walk.splitAt l).1).1 := by
    rw [hP₂_b, hWalkStartBits_encodeHWalk, hVertexIdx_encodeHVertex]
  rw [ha_eq, hb_eq] at hpar
  have hex_w := (hasParityWalkBool_eq_true_iff I (Au.walk.splitAt j).1
    (Bw.walk.splitAt l).1 ((j + l) % 2)).mp hpar
  obtain ⟨Q'', _, hQ''_par, _, hQ''_b⟩ := parityBfsWalkBits_spec I hex_w
  let Q' : ReducedWalk I.target.2 (αq root) (βq root) :=
    ReducedWalk.ofWalk (P₁.append (Q''.append P₂))
  have hQ'_b : mode3CandWalkBits I q.1 m = encodeHWalk Q'.walk := by
    dsimp only [mode3CandWalkBits]
    rw [ha_eq, hb_eq, hP₁_b, hP₂_b, hQ''_b, hWalkConcatBits_encodeHWalk,
      hWalkConcatBits_encodeHWalk, hWalkReduceBits_encodeHWalk]
    exact congrArg encodeHWalk (ReducedWalk.walk_ofWalk _).symm
  have hQ'_ev : Even Q'.walk.length := by
    rw [ReducedWalk.walk_ofWalk, LoopGraph.Walk.even_length_reduce_iff,
      LoopGraph.Walk.length_append, LoopGraph.Walk.length_append,
      LoopGraph.Walk.length_reverse, LoopGraph.Walk.length_splitAt_fst,
      LoopGraph.Walk.length_splitAt_fst, min_eq_left hj_le, min_eq_left hl_le, Nat.even_iff]
    dsimp only [j, l, n] at hQ''_par ⊢; omega
  exact ⟨Q', hQ'_ev, hQ'_b⟩

private lemma mode3_pack_Q (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    (q : Fin I.graph.1)
    (Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩)) (hQ_ev : Even Q.walk.length) :
    ∃ m < I.graph.1 * I.graph.1 * I.graph.1 * I.graph.1,
      mode3CandValid I q.1 m = true ∧
      compDoubleCost I q.1 (mode3CandWalkBits I q.1 m) <
        I.graph.1 * (4 * I.graph.1 + 2 * I.target.1) + 1 ∧
      compDoubleCost I q.1 (mode3CandWalkBits I q.1 m) ≤
        compDoubleCost I q.1 (encodeHWalk Q.walk) := by
  classical
  let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
  let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
  let walks : ∀ v : CompVertex I.graph.2 q, (compSubgraph I.graph.2 q).Walk root v :=
    fun v ↦ ((bfsTree_isTree I q).uniquePath root v).mapLe (bfsTree_le I q)
  obtain ⟨u, w, j, l, hj_le, hl_le, ⟨q₀, hq₀_ev⟩, hall⟩ :=
    allEven_opt_candidate_of_shortest walks Q hQ_ev
  let n := I.graph.1; let nH := I.target.1
  have hu : u.1.1 < n := u.1.2; have hw : w.1.1 < n := w.1.2
  have hAu_lt : (ReducedWalk.ofWalk (mapWalk αq (walks u))).walk.length < n := by
    rw [ReducedWalk.walk_ofWalk]
    have h1 := (LoopGraph.Walk.length_reduce_le (mapWalk αq (walks u))).trans_eq
      (length_mapWalk αq (walks u))
    have h2 : (walks u).length = ((bfsTree_isTree I q).uniquePath root u).length := by
      simp [walks]
    have h3 : ((bfsTree_isTree I q).uniquePath root u).length < n :=
      bfsUniquePath_length_lt I q u
    omega
  have hBw_lt : (ReducedWalk.ofWalk (mapWalk βq (walks w))).walk.length < n := by
    rw [ReducedWalk.walk_ofWalk]
    have h1 := (LoopGraph.Walk.length_reduce_le (mapWalk βq (walks w))).trans_eq
      (length_mapWalk βq (walks w))
    have h2 : (walks w).length = ((bfsTree_isTree I q).uniquePath root w).length := by
      simp [walks]
    have h3 : ((bfsTree_isTree I q).uniquePath root w).length < n :=
      bfsUniquePath_length_lt I q w
    omega
  have hj : j < n := lt_of_le_of_lt hj_le hAu_lt
  have hl : l < n := lt_of_le_of_lt hl_le hBw_lt
  let m := ((u.1.1 * n + w.1.1) * n + j) * n + l
  have hm_lt : m < n * n * n * n :=
    add_mul_lt_mul (add_mul_lt_mul (add_mul_lt_mul hu hw) hj) hl
  have hml : m % n = l := mul_add_mod_eq hl
  have hmj : (m / n) % n = j := by rw [mul_add_div_eq hl]; exact mul_add_mod_eq hj
  have hmw : (m / n / n) % n = w.1.1 := by
    rw [mul_add_div_eq hl, mul_add_div_eq hj]; exact mul_add_mod_eq hw
  have hmu : m / n / n / n = u.1.1 := by
    rw [mul_add_div_eq hl, mul_add_div_eq hj, mul_add_div_eq hw]
  let Au := ReducedWalk.ofWalk (mapWalk αq (walks u))
  let Bw := ReducedWalk.ofWalk (mapWalk βq (walks w))
  let P₁ := (Au.walk.splitAt j).2.1
  let P₂ := ((Bw.walk.splitAt l).2.1).reverse
  have hq₀_par : q₀.length % 2 = ((j + l) % 2) % 2 := by
    rw [Nat.even_iff] at hq₀_ev; omega
  have hex_par : ∃ p : I.target.2.Walk (Au.walk.splitAt j).1 (Bw.walk.splitAt l).1,
      p.length % 2 = ((j + l) % 2) % 2 := ⟨q₀, hq₀_par⟩
  obtain ⟨Q'', hQ''_lt, hQ''_par, hQ''_min, hQ''_b⟩ := parityBfsWalkBits_spec I hex_par
  have hQ''_ev : Even (j + l + Q''.length) := by rw [Nat.even_iff]; omega
  have hQ''_shortest : ∀ w₀ : I.target.2.Walk (Au.walk.splitAt j).1 (Bw.walk.splitAt l).1,
      Even (j + l + w₀.length) → Q''.length ≤ w₀.length := fun w₀ hw₀ ↦
    hQ''_min w₀ (by rw [Nat.even_iff] at hw₀; omega)
  obtain ⟨_, hsum_le⟩ := hall Q'' hQ''_ev hQ''_shortest
  let Q' := ReducedWalk.ofWalk (P₁.append (Q''.append P₂))
  have hAu_b : hWalkReduceBits nH (bfsTreeWalkAlphaBits I q.1 u.1.1) = encodeHWalk Au.walk := by
    rw [bfsTreeWalkAlphaBits_eq I q hα u, hWalkReduceBits_encodeHWalk, ReducedWalk.walk_ofWalk]
  have hBw_b : hWalkReduceBits nH (bfsTreeWalkBetaBits I q.1 w.1.1) = encodeHWalk Bw.walk := by
    rw [bfsTreeWalkBetaBits_eq I q hβ w, hWalkReduceBits_encodeHWalk, ReducedWalk.walk_ofWalk]
  have hP₁_b : hWalkPrefixBits nH (encodeHWalk Au.walk) j = encodeHWalk P₁ :=
    hWalkPrefixBits_encodeHWalk Au.walk hj_le
  have hP₂_b : hWalkRevBits nH (hWalkPrefixBits nH (encodeHWalk Bw.walk) l) = encodeHWalk P₂ := by
    rw [hWalkPrefixBits_encodeHWalk Bw.walk hl_le, hWalkRevBits_encodeHWalk]
  have ha_eq : hVertexIdx nH (hWalkEndBits nH (encodeHWalk P₁)) = ((Au.walk.splitAt j).1).1 := by
    rw [hWalkEndBits_encodeHWalk, hVertexIdx_encodeHVertex]
  have hb_eq : hVertexIdx nH (hWalkStartBits nH (encodeHWalk P₂)) = ((Bw.walk.splitAt l).1).1 := by
    rw [hWalkStartBits_encodeHWalk, hVertexIdx_encodeHVertex]
  have hQ'_b : mode3CandWalkBits I q.1 m = encodeHWalk Q'.walk := by
    dsimp only [mode3CandWalkBits]
    rw [hml, hmj, hmw, hmu, hAu_b, hBw_b, hP₁_b, hP₂_b, ha_eq, hb_eq, hQ''_b,
      hWalkConcatBits_encodeHWalk, hWalkConcatBits_encodeHWalk, hWalkReduceBits_encodeHWalk]
    exact congrArg encodeHWalk (ReducedWalk.walk_ofWalk _).symm
  have hval : mode3CandValid I q.1 m = true := by
    dsimp only [mode3CandValid]
    rw [hml, hmj, hmw, hmu, hAu_b, hBw_b, hP₁_b, hP₂_b, ha_eq, hb_eq]
    have hvis_u := (bfsVisited_eq_true_iff_reachable I q u.1).mpr u.2
    have hvis_w := (bfsVisited_eq_true_iff_reachable I q w.1).mpr w.2
    have hpar_b : hasParityWalkBool I ((Au.walk.splitAt j).1).1
        ((Bw.walk.splitAt l).1).1 ((j + l) % 2) = true :=
      (hasParityWalkBool_eq_true_iff I _ _ _).mpr hex_par
    rw [hvis_u, hvis_w, hWalkLenBits_encodeHWalk, hWalkLenBits_encodeHWalk,
      decide_eq_true hj_le, decide_eq_true hl_le, hpar_b]
    rfl
  have hcost_bound : compDoubleCost I q.1 (mode3CandWalkBits I q.1 m) <
      n * (4 * n + 2 * nH) + 1 := by
    rw [hQ'_b, compDoubleCost_encodeHWalk I hα hβ q Q']
    have hQ'_len : Q'.walk.length ≤ 2 * n + 2 * nH := by
      have h1 : Q'.walk.length ≤ P₁.length + (Q''.length + P₂.length) := by
        simpa [Q', ReducedWalk.walk_ofWalk, LoopGraph.Walk.length_append] using
          LoopGraph.Walk.length_reduce_le (P₁.append (Q''.append P₂))
      have hP₁_len : P₁.length = j := by
        rw [LoopGraph.Walk.length_splitAt_fst, min_eq_left hj_le]
      have hP₂_len : P₂.length = l := by
        rw [LoopGraph.Walk.length_reverse, LoopGraph.Walk.length_splitAt_fst, min_eq_left hl_le]
      omega
    have hterm : ∀ v : CompVertex I.graph.2 q,
        (vertexTarget αq βq (walks v) Q').walk.length ≤ 4 * n + 2 * nH := fun v ↦ by
      rw [vertexTarget_def]
      let Av := ReducedWalk.ofWalk (mapWalk αq (walks v))
      let Bv := ReducedWalk.ofWalk (mapWalk βq (walks v))
      have h1 := ReducedWalk.length_mul_le Av.inv (Q'.mul Bv)
      have h2 := ReducedWalk.length_mul_le Q' Bv
      have hAv_len : Av.inv.walk.length ≤ (walks v).length := by
        dsimp only [Av]; rw [ReducedWalk.walk_inv, LoopGraph.Walk.length_reverse,
          ReducedWalk.walk_ofWalk]
        exact (LoopGraph.Walk.length_reduce_le (mapWalk αq (walks v))).trans_eq
          (length_mapWalk αq (walks v))
      have hBv_len : Bv.walk.length ≤ (walks v).length := by
        dsimp only [Bv]; rw [ReducedWalk.walk_ofWalk]
        exact (LoopGraph.Walk.length_reduce_le (mapWalk βq (walks v))).trans_eq
          (length_mapWalk βq (walks v))
      have hvp_eq : (walks v).length = ((bfsTree_isTree I q).uniquePath root v).length := by
        simp [walks]
      have hvp : ((bfsTree_isTree I q).uniquePath root v).length < n :=
        bfsUniquePath_length_lt I q v
      change (Av.inv.mul (Q'.mul Bv)).walk.length ≤ 4 * n + 2 * nH
      omega
    have hsum_le_card :
        (∑ v : CompVertex I.graph.2 q, (vertexTarget αq βq (walks v) Q').walk.length) ≤
          Fintype.card (CompVertex I.graph.2 q) * (4 * n + 2 * nH) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ (4 * n + 2 * nH) fun v _ ↦ hterm v
    have hcard : Fintype.card (CompVertex I.graph.2 q) ≤ n := by
      simpa [Fintype.card_fin] using
        Fintype.card_le_of_injective (Subtype.val : CompVertex I.graph.2 q → Fin I.graph.1)
          Subtype.val_injective
    have hmul_le := Nat.mul_le_mul_right (4 * n + 2 * nH) hcard
    exact Nat.lt_succ_of_le (hsum_le_card.trans hmul_le)
  refine ⟨m, hm_lt, hval, hcost_bound, ?_⟩
  rw [hQ'_b, compDoubleCost_encodeHWalk I hα hβ q Q', compDoubleCost_encodeHWalk I hα hβ q Q]
  exact hsum_le

theorem mode3MinDoubleCost_spec (I : HomReconfInstance)
    (hmnp : I.target.2.HasMonochromaticNeighborhood)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    (hedge_q : HasCompEdge I.graph.2 q) (hm3 : compRealizableMode I q.1 = 3) :
    Even (mode3MinDoubleCost I q.1) ∧ ∀ k : ℕ,
      HasCompWalkLe I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q k ↔
        mode3MinDoubleCost I q.1 ≤ 2 * k := by
  classical
  obtain ⟨_, _, _, _, h3⟩ := compRealizableMode_spec I hmnp hα hβ q hedge_q
  obtain ⟨_, _, hreal, Q₀, hQ₀_ev⟩ := h3 hm3
  let n := I.graph.1; let Bmax := n * (4 * n + 2 * I.target.1) + 1
  let pred := fun r : (HomReconfInstance × ℕ) × ℕ ↦
    (List.range (r.1.1.graph.1 * r.1.1.graph.1 * r.1.1.graph.1 * r.1.1.graph.1)).any fun m ↦
      mode3CandValid r.1.1 r.1.2 m &&
        decide (compDoubleCost r.1.1 r.1.2 (mode3CandWalkBits r.1.1 r.1.2 m) ≤ r.2)
  obtain ⟨m₀, hm₀, hval₀, hbnd₀, _⟩ := mode3_pack_Q I hα hβ q Q₀ hQ₀_ev
  have hex : ∃ c < Bmax, pred ((I, q.1), c) = true :=
    ⟨compDoubleCost I q.1 (mode3CandWalkBits I q.1 m₀), hbnd₀,
      List.any_eq_true.mpr ⟨m₀, List.mem_range.mpr hm₀, by simp [hval₀]⟩⟩
  have hft := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦
    p.1.graph.1 * (4 * p.1.graph.1 + 2 * p.1.target.1) + 1) (P := pred) (x := (I, q.1)) hex
  rw [← mode3MinDoubleCost_def] at hft
  set c := mode3MinDoubleCost I q.1
  obtain ⟨m_opt, hm_opt, hopt⟩ := List.any_eq_true.mp hft.2.1
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hm_opt hopt
  have hc_eq : c = compDoubleCost I q.1 (mode3CandWalkBits I q.1 m_opt) := by
    by_contra hne
    have hlt : compDoubleCost I q.1 (mode3CandWalkBits I q.1 m_opt) < c :=
      lt_of_le_of_ne hopt.2 (fun h ↦ hne h.symm)
    have htr : pred ((I, q.1), compDoubleCost I q.1 (mode3CandWalkBits I q.1 m_opt)) = true :=
      List.any_eq_true.mpr ⟨m_opt, List.mem_range.mpr hm_opt, by simp [hopt.1]⟩
    exact Bool.false_ne_true ((hft.2.2 _ hlt).symm.trans htr)
  obtain ⟨Q_opt, hQ_opt_ev, hQ_opt_b⟩ := mode3_extract_Q I hα hβ q hm_opt hopt.1
  have hc_Q : c = compDoubleCost I q.1 (encodeHWalk Q_opt.walk) := hc_eq.trans (by rw [hQ_opt_b])
  refine ⟨hc_Q ▸ even_compDoubleCost_encodeHWalk I hα hβ q Q_opt hQ_opt_ev,
    fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
  · obtain ⟨Q, hQ_real, hQ_sum⟩ :=
      (exists_compWalk_eq_length_iff_min_dist I.graph.2 hmnp hα.toLoopHom hβ.toLoopHom q
        hedge_q k).mp hk
    let Q' : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
      (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩) := Q
    have hQ_cost : compDoubleCost I q.1 (encodeHWalk Q'.walk) ≤ 2 * k :=
      (sum_canonicalVertexTarget_eq_compDoubleCost I hα hβ q
        (isTopologicallyValid_of_isRealizable hQ_real)).symm.trans_le hQ_sum
    obtain ⟨m, hm, hval, _, hle_Q⟩ :=
      mode3_pack_Q I hα hβ q Q' ((hreal Q').mp hQ_real)
    by_contra hnot; push Not at hnot
    have hlt : compDoubleCost I q.1 (mode3CandWalkBits I q.1 m) < c := by omega
    have htr : pred ((I, q.1), compDoubleCost I q.1 (mode3CandWalkBits I q.1 m)) = true :=
      List.any_eq_true.mpr ⟨m, List.mem_range.mpr hm, by simp [hval]⟩
    exact Bool.false_ne_true ((hft.2.2 _ hlt).symm.trans htr)
  · refine (exists_compWalk_eq_length_iff_min_dist I.graph.2 hmnp hα.toLoopHom hβ.toLoopHom q
      hedge_q k).mpr ⟨Q_opt, (hreal Q_opt).mpr hQ_opt_ev, ?_⟩
    exact (sum_canonicalVertexTarget_eq_compDoubleCost I hα hβ q
      (isTopologicallyValid_of_isRealizable ((hreal Q_opt).mpr hQ_opt_ev))).trans_le
      (hc_Q ▸ hk)
end Mode3Optimization

end Papers.arxiv_1408_2812
end
