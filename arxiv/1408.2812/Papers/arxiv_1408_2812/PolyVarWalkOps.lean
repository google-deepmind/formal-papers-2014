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

public import Papers.arxiv_1408_2812.PolyCost
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Encodings and Vertex-Target Operations for Theorem 6.1

Constructs prefix-free encodings and `ComputableInPolyTime` operations over `Turing.FinTM2` for
Theorem 6.1 Part 2 (`homoReconf.tex:512–513`), where both the source simple graph `G` and target
loop graph `H` vary uniformly in `x.inst : HomReconfInstance`:

1. **Input & reconfiguration-walk encodings (`CharReconfInput`, `encodeCharReconfInput`,
   `encodeCharReconfInput_injective`, `encodeReconfStepBits`, `encodeReconfWalk`,
   `encodeReconfWalk_injective`)**: pairs `(inst, q, Q)` and encodes reconfiguration sequences
   `(v_i, c_i)` with injectivity for fixed initial coloring `α`.
2. **Connected-graph vertex targets (`varVertexTargetBits`,
   `computableInPolyTime_varVertexTargetBits`, `varVertexTargetBits_encodeHWalk`)**: connects the
   uniform `vertexTargetBits` evaluator from `PolyCost` directly to `canonicalVertexTarget` on
   connected `G`.

## Main declarations

- `Papers.arxiv_1408_2812.CharReconfInput`,
  `Papers.arxiv_1408_2812.encodeCharReconfInput`,
  `Papers.arxiv_1408_2812.encodeCharReconfInput_injective`
- `Papers.arxiv_1408_2812.encodeReconfStepBits`,
  `Papers.arxiv_1408_2812.encodeReconfWalk`,
  `Papers.arxiv_1408_2812.encodeReconfWalk_injective`
- `Papers.arxiv_1408_2812.varVertexTargetBits`,
  `Papers.arxiv_1408_2812.varVertexTargetBits_encodeHWalk`,
  `Papers.arxiv_1408_2812.computableInPolyTime_varVertexTargetBits`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 6, lines 501–515 (Theorem 6.1 `\label{thm:characterization}`, uniform polynomial-time
  algorithm given `(H, G, α, β, q, Q)`).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalVarCombinators
private abbrev LB : List Bool → List Bool := id
private abbrev UU := unaryUnit
private abbrev EP := @encodeProdList
private abbrev CP {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ
section
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CP (EP ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CP (EP ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
end
end LocalVarCombinators

section InputAndWalkEncoding
/-- Tagged sum alphabet for `encodeCharReconfInput`. -/
abbrev CharReconfAlpha : Type := HomReconfAlpha ⊕ (Unit ⊕ Bool)

/-- Pure-data carrier for Theorem 6.1 Part 2: uniform `(H, G, α, β)`, root `q`, and target walk
`Q` encoded in `(inst.target.1 + 1)`-bit chunks. -/
@[ext]
structure CharReconfInput where
  /-- Uniform problem instance `(H, G, α, β)`. -/
  inst : HomReconfInstance
  /-- Base vertex index `q < inst.graph.1`. -/
  root : ℕ
  /-- `(inst.target.1 + 1)`-bit encoding of the target walk `Q` from `α q` to `β q`. -/
  walkBits : List Bool

/-- Canonical prefix-free tagged encoding of `CharReconfInput` over `CharReconfAlpha`. -/
noncomputable def encodeCharReconfInput (x : CharReconfInput) : List CharReconfAlpha :=
  encodeProdList encodeHomReconf (encodeProdList unaryUnit (id : List Bool → List Bool))
    (x.inst, (x.root, x.walkBits))

theorem encodeCharReconfInput_def (x : CharReconfInput) :
    encodeCharReconfInput x =
      encodeProdList encodeHomReconf (encodeProdList unaryUnit (id : List Bool → List Bool))
        (x.inst, (x.root, x.walkBits)) := by rfl

private lemma encodeProdList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := fun _ _ h ↦ by
  have h1 := congrArg (List.filterMap Sum.getLeft?) h
  have h2 := congrArg (List.filterMap Sum.getRight?) h
  simp only [encodeProdList_def, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Sum.getLeft?_inl, Sum.getLeft?_inr, Sum.getRight?_inl, Sum.getRight?_inr, List.filterMap_some,
    List.filterMap_none, List.append_nil, List.nil_append] at h1 h2
  exact Prod.ext (ha h1) (hb h2)

/-- `encodeCharReconfInput` is injective on `CharReconfInput`. -/
theorem encodeCharReconfInput_injective : Function.Injective encodeCharReconfInput :=
  fun _ _ h ↦ by
    have hu : Function.Injective unaryUnit := fun _ _ hab ↦ by
      simpa [length_unaryUnit] using congrArg List.length hab
    have hp := encodeProdList_inj encodeHomReconf_injective
      (encodeProdList_inj hu Function.injective_id)
      (by simpa only [encodeCharReconfInput_def] using h)
    exact CharReconfInput.ext (congrArg Prod.fst hp)
      (congrArg (Prod.fst ∘ Prod.snd) hp) (congrArg (Prod.snd ∘ Prod.snd) hp)

/-- Bitstring encoding of a single reconfiguration step: `(v, newColor)` in `nG, nH`. -/
def encodeReconfStepBits (nG nH v c : ℕ) : List Bool :=
  encodeOneHotVertex nG v ++ encodeOneHotVertex nH c
theorem encodeReconfStepBits_def (nG nH v c : ℕ) :
    encodeReconfStepBits nG nH v c = encodeOneHotVertex nG v ++ encodeOneHotVertex nH c := by rfl

@[simp] theorem length_encodeReconfStepBits (nG nH v c : ℕ) :
    (encodeReconfStepBits nG nH v c).length = nG + 1 + (nH + 1) := by
  simp [encodeReconfStepBits]

/-- Canonical bitstring encoding of a reconfiguration sequence `S : Walk α β` in
$\Hom_1(G, H)$, listing pairs `(stepVertex hstep, γ (stepVertex hstep))`. -/
noncomputable def encodeReconfWalk {nG nH : ℕ} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph (Fin nH)} :
    ∀ {α β : toLoopHom G H}, (homRecoloringGraph G H).Walk α β → List Bool
  | _, _, .nil => []
  | _, _, .cons (v := γ) hstep S =>
    let v := stepVertex hstep
    encodeReconfStepBits nG nH v.1 (γ v).1 ++ encodeReconfWalk S

@[simp] theorem encodeReconfWalk_nil {nG nH : ℕ} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph (Fin nH)} (α : toLoopHom G H) :
    encodeReconfWalk (.nil : (homRecoloringGraph G H).Walk α α) = [] := by rfl

@[simp] theorem encodeReconfWalk_cons {nG nH : ℕ} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph (Fin nH)} {α γ β : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj α γ) (S : (homRecoloringGraph G H).Walk γ β) :
    encodeReconfWalk (.cons hstep S) =
      encodeReconfStepBits nG nH (stepVertex hstep).1 (γ (stepVertex hstep)).1 ++
        encodeReconfWalk S := by rfl

private lemma stepVertex_unique_eq_hom {nG nH : ℕ} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph (Fin nH)} {α γ₁ γ₂ : toLoopHom G H}
    (h₁ : (homRecoloringGraph G H).Adj α γ₁) (h₂ : (homRecoloringGraph G H).Adj α γ₂)
    (hv : stepVertex h₁ = stepVertex h₂) (hc : γ₁ (stepVertex h₁) = γ₂ (stepVertex h₂)) :
    γ₁ = γ₂ := by
  refine LoopGraph.Hom.ext fun w ↦ ?_
  by_cases hw : w = stepVertex h₁
  · subst hw; rw [hc, hv]
  · rw [← (stepVertex_spec h₁).2 w hw, (stepVertex_spec h₂).2 w (hv ▸ hw)]

/-- Fixed initial coloring `α`, `encodeReconfWalk` uniquely determines the endpoint coloring `β`
and the entire walk `S : (homRecoloringGraph G H).Walk α β`. -/
theorem encodeReconfWalk_injective {nG nH : ℕ} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph (Fin nH)} (α : toLoopHom G H) :
    Function.Injective (fun p : Σ β : toLoopHom G H, (homRecoloringGraph G H).Walk α β ↦
      encodeReconfWalk p.2) := by
  rintro ⟨β₁, S₁⟩ ⟨β₂, S₂⟩ h
  induction S₁ generalizing β₂ with
  | nil =>
    cases S₂ with
    | nil => rfl
    | cons _ _ =>
      have hlen := congrArg List.length h
      simp only [encodeReconfWalk_nil, encodeReconfWalk_cons, List.length_append,
        length_encodeReconfStepBits, List.length_nil] at hlen
      omega
  | @cons _ γ₁ _ hstep₁ S₁' ih =>
    cases S₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp only [encodeReconfWalk_nil, encodeReconfWalk_cons, List.length_append,
        length_encodeReconfStepBits, List.length_nil] at hlen
      omega
    | @cons _ γ₂ _ hstep₂ S₂' =>
      have htake := congrArg (List.take (nG + 1 + (nH + 1))) h
      have hdrop := congrArg (List.drop (nG + 1 + (nH + 1))) h
      simp only [encodeReconfWalk_cons] at htake hdrop
      rw [List.take_left' (length_encodeReconfStepBits _ _ _ _),
        List.take_left' (length_encodeReconfStepBits _ _ _ _)] at htake
      rw [List.drop_left' (length_encodeReconfStepBits _ _ _ _),
        List.drop_left' (length_encodeReconfStepBits _ _ _ _)] at hdrop
      have hvt : encodeOneHotVertex nG (stepVertex hstep₁).1 =
          encodeOneHotVertex nG (stepVertex hstep₂).1 := by
        have ht := congrArg (List.take (nG + 1)) htake
        simpa [encodeReconfStepBits, List.take_left'] using ht
      have hct : encodeOneHotVertex nH (γ₁ (stepVertex hstep₁)).1 =
          encodeOneHotVertex nH (γ₂ (stepVertex hstep₂)).1 := by
        have hd := congrArg (List.drop (nG + 1)) htake
        simpa [encodeReconfStepBits, List.drop_left'] using hd
      rw [encodeOneHotVertex_eq, encodeOneHotVertex_eq] at hvt hct
      have hv := encodeHVertex_injective nG hvt
      have hc := encodeHVertex_injective nH hct
      have hγ : γ₁ = γ₂ := stepVertex_unique_eq_hom hstep₁ hstep₂ hv hc
      subst hγ
      have hadj_eq : hstep₁ = hstep₂ := Subsingleton.elim _ _
      subst hadj_eq
      obtain ⟨rfl, hS⟩ := Sigma.ext_iff.mp (ih β₂ S₂' hdrop)
      cases eq_of_heq hS
      rfl
end InputAndWalkEncoding

section VarPrimitivesAndVertexTarget
private def unpackCharInput (x : CharReconfInput) : HomReconfInstance × (ℕ × List Bool) :=
  (x.inst, (x.root, x.walkBits))

private lemma cp_unpackCharInput :
    ComputableInPolyTime encodeCharReconfInput
      (encodeProdList encodeHomReconf (encodeProdList unaryUnit (id : List Bool → List Bool)))
      unpackCharInput :=
  (computableInPolyTime_id _).reencode fun _ ↦ rfl

theorem computableInPolyTime_varInst :
    ComputableInPolyTime encodeCharReconfInput encodeHomReconf (fun x ↦ x.inst) :=
  (cp_unpackCharInput.comp pfst).of_eq fun _ ↦ rfl

theorem computableInPolyTime_varRoot :
    ComputableInPolyTime encodeCharReconfInput unaryUnit (fun x ↦ x.root) :=
  (cp_unpackCharInput.comp (psnd.comp pfst)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_varWalkBits :
    ComputableInPolyTime encodeCharReconfInput id (fun x ↦ x.walkBits) :=
  (cp_unpackCharInput.comp (psnd.comp psnd)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_varNH :
    ComputableInPolyTime encodeCharReconfInput unaryUnit (fun x ↦ x.inst.target.1) :=
  computableInPolyTime_varInst.comp computableInPolyTime_targetCount

theorem computableInPolyTime_varNG :
    ComputableInPolyTime encodeCharReconfInput unaryUnit (fun x ↦ x.inst.graph.1) :=
  computableInPolyTime_varInst.comp computableInPolyTime_vertexCount

/-- Reduced `(x.inst.target.1 + 1)`-bit vertex target walk at vertex `v` for input `x`. -/
noncomputable def varVertexTargetBits (x : CharReconfInput) (v : ℕ) : List Bool :=
  vertexTargetBits x.inst x.root v x.walkBits

theorem computableInPolyTime_varVertexTargetBits : ComputableInPolyTime
    (encodeProdList encodeCharReconfInput unaryUnit) id
    (fun p ↦ varVertexTargetBits p.1 p.2) := by
  let enc := EP encodeCharReconfInput UU
  have hI : CP enc encodeHomReconf (fun p ↦ p.1.inst) := pfst.comp computableInPolyTime_varInst
  have hq : CP enc UU (fun p ↦ p.1.root) := pfst.comp computableInPolyTime_varRoot
  have hQ : CP enc LB (fun p ↦ p.1.walkBits) := pfst.comp computableInPolyTime_varWalkBits
  exact (((hI.prodMk (hq.prodMk psnd)).prodMk hQ).comp
    computableInPolyTime_vertexTargetBits).of_eq fun _ ↦ rfl

private def vcompToWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {q : Fin nG} :
    ∀ {u v : CompVertex G q}, (compSubgraph G q).Walk u v → G.Walk u.1 v.1
  | _, _, .nil => .nil
  | u, _, .cons (v := m) h w => .cons (show G.Adj u.1 m.1 from h) (vcompToWalk w)

private lemma length_vcompToWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {q : Fin nG}
    {u v : CompVertex G q} (w : (compSubgraph G q).Walk u v) :
    (vcompToWalk w).length = w.length := by
  induction w with | nil => rfl | cons _ _ ih => simp [vcompToWalk, ih]

private lemma mapWalk_vcompToWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}
    (α : toLoopHom G H) {q : Fin nG} {u v : CompVertex G q} (w : (compSubgraph G q).Walk u v) :
    mapWalk α (vcompToWalk w) = mapWalk (restrictHom α q) w := by
  induction w with
  | nil => simp only [vcompToWalk, mapWalk_nil]; rfl
  | @cons u m _ h p ih =>
    have h' : G.Adj u.1 m.1 := h
    change mapWalk α (.cons h' (vcompToWalk p)) = mapWalk (restrictHom α q) (.cons h p)
    rw [mapWalk_cons, mapWalk_cons, ih]; rfl

private lemma sg_walk_support_len {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.length = p.length + 1 := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

/-- Exact encoding and length bound for `varVertexTargetBits x v.1` under topological validity. -/
theorem varVertexTargetBits_encodeHWalk (x : CharReconfInput) (hq : x.root < x.inst.graph.1)
    (hconn : x.inst.graph.2.Connected)
    (hα : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.alpha)
    (hβ : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.beta)
    (Q : ReducedWalk x.inst.target.2 (hα.toLoopHom ⟨x.root, hq⟩) (hβ.toLoopHom ⟨x.root, hq⟩))
    (hxw : x.walkBits = encodeHWalk Q.walk)
    (hvalid : IsTopologicallyValid x.inst.graph.2 x.inst.target.2 hα.toLoopHom hβ.toLoopHom
      ⟨x.root, hq⟩ Q) (v : Fin x.inst.graph.1) :
    varVertexTargetBits x v.1 =
      encodeHWalk (canonicalVertexTarget hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q v).walk ∧
    (canonicalVertexTarget hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q v).walk.length <
      2 * x.inst.graph.1 + Q.walk.length := by
  classical
  let q : Fin x.inst.graph.1 := ⟨x.root, hq⟩
  let vC : CompVertex x.inst.graph.2 q := ⟨v, hconn q v⟩
  let pTree := (bfsTree_isTree x.inst q).uniquePath ⟨q, .refl q⟩ vC
  let Wc := pTree.mapLe (bfsTree_le x.inst q)
  let W : x.inst.graph.2.Walk q v := vcompToWalk Wc
  have hp_lt : pTree.length < x.inst.graph.1 := by
    have hsup := sg_walk_support_len pTree
    have hnodup : pTree.support.length ≤ Fintype.card (CompVertex x.inst.graph.2 q) :=
      ((bfsTree_isTree x.inst q).uniquePath_isPath ⟨q, .refl q⟩ vC).support_nodup.length_le_card
    have hcard : Fintype.card (CompVertex x.inst.graph.2 q) ≤ x.inst.graph.1 := by
      simpa [Fintype.card_fin] using
        Fintype.card_le_of_injective
          (Subtype.val : CompVertex x.inst.graph.2 q → Fin x.inst.graph.1)
          Subtype.val_injective
    omega
  have hW_lt : W.length < x.inst.graph.1 := by
    rw [show W = vcompToWalk Wc from rfl, length_vcompToWalk]; simpa [Wc] using hp_lt
  have hcan := canonicalVertexTarget_eq_of_walk (hconn := hconn) hvalid W
  refine ⟨?_, ?_⟩
  · have hvt := vertexTargetBits_encodeHWalk x.inst hα hβ q vC Q
    rw [varVertexTargetBits, hxw]
    refine hvt.trans ?_
    have h1 := vertexTarget_def (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) Wc Q
    have h2 := vertexTarget_def hα.toLoopHom hβ.toLoopHom W Q
    rw [hcan, h1, h2]
    have ha : mapWalk (restrictHom hα.toLoopHom q) Wc = mapWalk hα.toLoopHom W :=
      (mapWalk_vcompToWalk hα.toLoopHom Wc).symm
    have hb : mapWalk (restrictHom hβ.toLoopHom q) Wc = mapWalk hβ.toLoopHom W :=
      (mapWalk_vcompToWalk hβ.toLoopHom Wc).symm
    change encodeHWalk (((ReducedWalk.ofWalk (mapWalk (restrictHom hα.toLoopHom q) Wc)).inv.mul
      (Q.mul (ReducedWalk.ofWalk (mapWalk (restrictHom hβ.toLoopHom q) Wc)))).walk) = _
    rw [ha, hb]
    rfl
  · rw [hcan, vertexTarget_def]
    have h1 := ReducedWalk.length_mul_le (ReducedWalk.ofWalk (mapWalk hα.toLoopHom W)).inv
      (Q.mul (ReducedWalk.ofWalk (mapWalk hβ.toLoopHom W)))
    have h2 := ReducedWalk.length_mul_le Q (ReducedWalk.ofWalk (mapWalk hβ.toLoopHom W))
    rw [ReducedWalk.walk_inv, LoopGraph.Walk.length_reverse] at h1
    rw [ReducedWalk.walk_ofWalk] at h1 h2
    have hlα := (LoopGraph.Walk.length_reduce_le (mapWalk hα.toLoopHom W)).trans
      (by simp only [length_mapWalk]; exact le_rfl)
    have hlβ := (LoopGraph.Walk.length_reduce_le (mapWalk hβ.toLoopHom W)).trans
      (by simp only [length_mapWalk]; exact le_rfl)
    omega
end VarPrimitivesAndVertexTarget

end Papers.arxiv_1408_2812
end
