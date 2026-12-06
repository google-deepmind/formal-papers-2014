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

public import Papers.arxiv_1408_2812.PolyGraphOps
public import Papers.arxiv_1408_2812.ComponentDecomp
public import Papers.arxiv_1408_2812.Enumeration
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time BFS Spanning Tree and Root-to-Vertex Walk Primitives

Constructs uniform (varying-`H`, varying-`G`) polynomial-time computable (`ComputableInPolyTime`)
primitives over `Turing.FinTM2` needed to instantiate Lemma 7.5, Theorem 8.1, Corollary 8.2, and
Theorem 8.3 on `HomReconfInstance`:

1. **Component-root & edge predicates (`isCompRootBool`, `hasCompEdgeBool`)**: exact Boolean
   checkers matching `IsCompRoot` and `HasCompEdge` via `bfsVisited`.
2. **BFS spanning tree & geodesic walks (`bfsTree`, `bfsTree_isTree`, `bfsIterParent`,
   `bfsAncestor`, `bfsDist`, `bfsTreeWalkAlphaBits`, `bfsTreeWalkBetaBits`)**: certifies that
   the BFS parent relation from `PolyGraphOps` forms a spanning tree of `compSubgraph I.graph.2 q`
   and extracts `(I.target.1 + 1)`-bit `alpha`- and `beta`-images of `hT.uniquePath root v`.

## Main declarations

- `Papers.arxiv_1408_2812.firstTrueIdx`, `Papers.arxiv_1408_2812.encodeHVertexAlphaBits`,
  `Papers.arxiv_1408_2812.encodeHVertexBetaBits`, `Papers.arxiv_1408_2812.sameColorBool`
- `Papers.arxiv_1408_2812.bfsVisited_eq_true_iff_reachable`,
  `Papers.arxiv_1408_2812.isCompRootBool`, `Papers.arxiv_1408_2812.hasCompEdgeBool`
- `Papers.arxiv_1408_2812.bfsTree`, `Papers.arxiv_1408_2812.bfsTree_le`,
  `Papers.arxiv_1408_2812.bfsTree_isTree`, `Papers.arxiv_1408_2812.bfsTreeWalkAlphaBits`,
  `Papers.arxiv_1408_2812.bfsTreeWalkBetaBits`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 2, lines 170–188 (component reduction) and Section 7, lines 671–682 (BFS spanning tree).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalPolyCombinators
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
private lemma plen {f : α → List Bool} (h : CP ea LB f) : CP ea UU (fun x ↦ (f x).length) :=
  h.comp (computableInPolyTime_length LB)
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : CP ea EB f) (hg : CP ea LB g) :
    CP ea LB (fun x ↦ f x :: g x) := (hf.prodMk hg).comp computableInPolyTime_list_cons
private lemma padd {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x + g x) := (h₁.prodMk h₂).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x - g x) := (h₁.prodMk h₂).comp computableInPolyTime_sub_unary
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
private lemma prep {f : α → ℕ} {g : α → Bool} (hf : CP ea UU f) (hg : CP ea EB g) :
    CP ea LB (fun x ↦ List.replicate (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_list_replicate
end
/-- Smallest `i < bound x` satisfying `P (x, i) = true` (returns `bound x` if none exists). -/
def firstTrueIdx {α : Type} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α) : ℕ :=
  ((List.range (bound x)).filter fun q ↦ !((List.range (q + 1)).any fun i ↦ P (x, i))).length
theorem firstTrueIdx_eq_bound_iff {α : Type} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α) :
    firstTrueIdx bound P x = bound x ↔ ∀ i < bound x, P (x, i) = false := by
  dsimp only [firstTrueIdx]; constructor
  · intro h i hi; by_contra hne; have ht := Bool.eq_true_of_not_eq_false hne
    have hsub : List.Subset ((List.range (bound x)).filter fun q ↦
        !((List.range (q + 1)).any fun j ↦ P (x, j))) (List.range (bound x)) :=
      fun _ hz ↦ List.mem_of_mem_filter hz
    have hnot : i ∉ (List.range (bound x)).filter fun q ↦
        !((List.range (q + 1)).any fun j ↦ P (x, j)) := by
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
        Bool.not_eq_true, not_and, not_forall, Bool.not_eq_false]
      exact fun _ ↦ ⟨i, Nat.lt_succ_of_le le_rfl, ht⟩
    classical
    have hnd := (List.nodup_range (n := bound x)).filter
      (fun q ↦ !((List.range (q + 1)).any fun j ↦ P (x, j)))
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hz)),
        fun heq ↦ hnot (List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr
          (List.mem_range.mpr hi)))⟩)
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (List.nodup_range),
      List.length_range] at hlt
    omega
  · intro hall
    rw [List.filter_eq_self.mpr (fun q hq ↦ by
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.not_eq_true]
      intro i hi; exact hall i (by have := List.mem_range.mp hq; omega)), List.length_range]
theorem firstTrueIdx_spec {α : Type} {bound : α → ℕ} {P : α × ℕ → Bool} {x : α}
    (hex : ∃ i < bound x, P (x, i) = true) :
    firstTrueIdx bound P x < bound x ∧ P (x, firstTrueIdx bound P x) = true ∧
      ∀ j < firstTrueIdx bound P x, P (x, j) = false := by
  classical
  let i₀ := Nat.find hex; have hi₀ := Nat.find_spec hex
  have hmin : ∀ j < i₀, P (x, j) = false := fun j hj ↦
    Bool.eq_false_iff.mpr fun h ↦ Nat.find_min hex hj ⟨hj.trans hi₀.1, h⟩
  have hflt : ((List.range (bound x)).filter fun q ↦
      !((List.range (q + 1)).any fun i ↦ P (x, i))) = List.range i₀ := by
    have hsplit : bound x = i₀ + (bound x - i₀) := (Nat.add_sub_cancel' hi₀.1.le).symm
    rw [hsplit, List.range_add, List.filter_append, List.filter_eq_self.mpr (fun q hq ↦ by
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.not_eq_true]
      intro j hj; exact hmin j (by have := List.mem_range.mp hq; omega))]
    have hnil : (List.map (fun y ↦ i₀ + y) (List.range (bound x - i₀))).filter
        (fun q ↦ !((List.range (q + 1)).any fun i ↦ P (x, i))) = [] :=
      List.filter_eq_nil_iff.mpr fun q hq ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_range,
          Order.lt_add_one_iff, Bool.not_eq_true, not_forall, Bool.not_eq_false]
        exact ⟨i₀, by omega, hi₀.2⟩
    rw [hnil, List.append_nil]
  have heq : firstTrueIdx bound P x = i₀ := by rw [firstTrueIdx, hflt, List.length_range]
  rw [heq]; exact ⟨hi₀.1, hi₀.2, hmin⟩
theorem computableInPolyTime_firstTrueIdx {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (firstTrueIdx bound P) := by
  have hQ : CP (EP ea UU) EB (fun q : α × ℕ ↦ !((List.range (q.2 + 1)).any fun i ↦ P (q.1, i))) :=
    ((psnd.comp computableInPolyTime_succ_unary).exists_lt
      (((pfst.comp pfst).prodMk psnd).comp hP)).not
  exact (hbound.count_lt hQ).of_eq fun _ ↦ rfl

/-- Delimited `(I.target.1 + 1)`-bit one-hot chunk for `I.alpha u`. -/
def encodeHVertexAlphaBits (I : HomReconfInstance) (u : ℕ) : List Bool :=
  true :: (List.range I.target.1).map fun c ↦ alphaColorBool I u c
theorem encodeHVertexAlphaBits_def (I : HomReconfInstance) (u : ℕ) :
    encodeHVertexAlphaBits I u =
      true :: (List.range I.target.1).map fun c ↦ alphaColorBool I u c := by rfl
/-- Delimited `(I.target.1 + 1)`-bit one-hot chunk for `I.beta u`. -/
def encodeHVertexBetaBits (I : HomReconfInstance) (u : ℕ) : List Bool :=
  true :: (List.range I.target.1).map fun c ↦ betaColorBool I u c
theorem encodeHVertexBetaBits_def (I : HomReconfInstance) (u : ℕ) :
    encodeHVertexBetaBits I u =
      true :: (List.range I.target.1).map fun c ↦ betaColorBool I u c := by rfl
private lemma map_finRange_eq_range_map (n : ℕ) (g : ℕ → Bool) :
    (List.finRange n).map (fun d ↦ g d.1) = (List.range n).map g :=
  List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
theorem encodeHVertexAlphaBits_eq (I : HomReconfInstance) (u : Fin I.graph.1) :
    encodeHVertexAlphaBits I u.1 = encodeHVertex I.target.1 (I.alpha u) := by
  rw [encodeHVertexAlphaBits, encodeHVertex_def]; congr 1
  rw [← map_finRange_eq_range_map]; refine List.map_congr_left fun c _ ↦ ?_
  exact Bool.eq_iff_iff.mpr ((alphaColorBool_eq_true_iff I u.2 c.2).trans (by simp))
theorem encodeHVertexBetaBits_eq (I : HomReconfInstance) (u : Fin I.graph.1) :
    encodeHVertexBetaBits I u.1 = encodeHVertex I.target.1 (I.beta u) := by
  rw [encodeHVertexBetaBits, encodeHVertex_def]; congr 1
  rw [← map_finRange_eq_range_map]; refine List.map_congr_left fun c _ ↦ ?_
  exact Bool.eq_iff_iff.mpr ((betaColorBool_eq_true_iff I u.2 c.2).trans (by simp))
theorem computableInPolyTime_encodeHVertexAlphaBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id
    (fun p ↦ encodeHVertexAlphaBits p.1 p.2) :=
  (pcons (pconst true) ((pfst.comp computableInPolyTime_targetCount).build_bool_list
    (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
      computableInPolyTime_alphaColorBool))).of_eq fun _ ↦ rfl
theorem computableInPolyTime_encodeHVertexBetaBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id
    (fun p ↦ encodeHVertexBetaBits p.1 p.2) :=
  (pcons (pconst true) ((pfst.comp computableInPolyTime_targetCount).build_bool_list
    (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
      computableInPolyTime_betaColorBool))).of_eq fun _ ↦ rfl

/-- Boolean equality test `I.alpha u = I.beta u` for `u < I.graph.1`. -/
def sameColorBool (I : HomReconfInstance) (u : ℕ) : Bool :=
  (List.range I.target.1).all fun c ↦ alphaColorBool I u c == betaColorBool I u c
theorem sameColorBool_eq_true_iff (I : HomReconfInstance) (u : Fin I.graph.1) :
    sameColorBool I u.1 = true ↔ I.alpha u = I.beta u := by
  simp only [sameColorBool, List.all_eq_true, List.mem_range, beq_iff_eq]; constructor
  · intro h; apply Fin.ext; by_contra hne
    have ha := (alphaColorBool_eq_true_iff I u.2 (I.alpha u).2).mpr rfl
    have hb := (h (I.alpha u).1 (I.alpha u).2).symm.trans ha
    exact hne (congrArg Fin.val ((betaColorBool_eq_true_iff I u.2 (I.alpha u).2).mp hb).symm)
  · intro heq c hc; exact Bool.eq_iff_iff.mpr <|
      (alphaColorBool_eq_true_iff I u.2 hc).trans
        (heq ▸ (betaColorBool_eq_true_iff I u.2 hc).symm)
theorem computableInPolyTime_sameColorBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) encodeBool (fun p ↦ sameColorBool p.1 p.2) :=
  ((pfst.comp computableInPolyTime_targetCount).forall_lt
    ((((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
      computableInPolyTime_alphaColorBool).beq_bool
    (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
      computableInPolyTime_betaColorBool))).of_eq fun _ ↦ rfl
end LocalPolyCombinators

section BFSRootAndTree
private lemma walk_support_length_sg {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.length = p.length + 1 := by induction p with | nil => rfl | cons _ _ ih => simp [ih]
private lemma edgeWalk_of_walk (I : HomReconfInstance) {q : Fin I.graph.1} :
    ∀ {v : Fin I.graph.1} (w : I.graph.2.Walk q v),
      EdgeWalk (fun a b ↦ adjBool I a b) I.graph.1 q.1 v.1 w.length
  | _, .nil => (edgeWalk_zero_iff _ _ _ _).mpr rfl
  | _, .cons (v := x) hadj p => by
    have hr := (adjBool_eq_true_iff I q.2 x.2).mpr hadj
    suffices hs : ∀ {a b : Fin I.graph.1} (q₀ : I.graph.2.Walk a b) {k : ℕ},
        EdgeWalk (fun c d ↦ adjBool I c d) I.graph.1 q.1 a.1 k →
        EdgeWalk (fun c d ↦ adjBool I c d) I.graph.1 q.1 b.1 (k + q₀.length) by
      simpa [Nat.add_comm] using hs p ((edgeWalk_succ_iff _ _ _ _ _).mpr
        ⟨q.1, q.2, (edgeWalk_zero_iff _ _ _ _).mpr rfl, hr⟩)
    intro a b q₀; induction q₀ with
    | nil => intro k hk; simpa using hk
    | @cons a₁ a₂ _ hadj' q' ih =>
      intro k hk
      have hk1 : EdgeWalk (fun c d ↦ adjBool I c d) I.graph.1 q.1 a₂.1 (k + 1) :=
        (edgeWalk_succ_iff _ _ _ _ _).mpr
          ⟨a₁.1, a₁.2, hk, (adjBool_eq_true_iff I a₁.2 a₂.2).mpr hadj'⟩
      simpa [Nat.add_assoc, Nat.add_comm] using ih hk1
private lemma reachable_iff_bounded_edgeWalk (I : HomReconfInstance)
    (q v : Fin I.graph.1) :
    I.graph.2.Reachable q v ↔
      ∃ d < I.graph.1, EdgeWalk (fun a b ↦ adjBool I a b) I.graph.1 q.1 v.1 d := by
  constructor
  · rintro ⟨w⟩; obtain ⟨p, hp⟩ := w.toPath
    have hlen : p.support.length ≤ I.graph.1 := by simpa using hp.support_nodup.length_le_card
    have hw := walk_support_length_sg p
    exact ⟨p.length, by omega, edgeWalk_of_walk I p⟩
  · rintro ⟨d, _, hd⟩; exact (edgeWalk_adjBool_iff I).mp ⟨d, hd⟩
/-- `bfsVisited` in `bfsTableOfInstance I q.1` exactly decides reachability from `q` in `G`. -/
theorem bfsVisited_eq_true_iff_reachable (I : HomReconfInstance)
    (q v : Fin I.graph.1) :
    bfsVisited (bfsTableOfInstance I q.1) I.graph.1 v.1 = true ↔ I.graph.2.Reachable q v := by
  have hspec := bfsParentTable_spec
    (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ adjBool p.1.1 p.2.1 p.2.2)
    (fun p ↦ p.1.graph.1) Prod.snd (I, q.1)
  dsimp only at hspec; rw [← bfsTableOfInstance_def] at hspec; rw [hspec.2.1 v.1 v.2]
  exact ⟨fun ⟨d, _, hw⟩ ↦ (edgeWalk_adjBool_iff I).mp ⟨d, hw⟩, fun hr ↦
    let ⟨d, hd, hw⟩ := (reachable_iff_bounded_edgeWalk I q v).mp hr; ⟨d, hd.le, hw⟩⟩
/-- Boolean checker deciding `IsCompRoot I.graph.2 q`. -/
noncomputable def isCompRootBool (I : HomReconfInstance) (q : ℕ) : Bool :=
  (List.range q).all fun u ↦ !(bfsVisited (bfsTableOfInstance I q) I.graph.1 u)
theorem isCompRootBool_eq_true_iff (I : HomReconfInstance) (q : Fin I.graph.1) :
    isCompRootBool I q.1 = true ↔ IsCompRoot I.graph.2 q := by
  simp only [isCompRootBool, List.all_eq_true, List.mem_range, Bool.not_eq_true', isCompRoot_iff]
  refine ⟨fun h u hu hr ↦ ?_, fun h u hu ↦ Bool.eq_false_iff.mpr fun hb ↦
    h ⟨u, hu.trans q.2⟩ hu ((bfsVisited_eq_true_iff_reachable I q ⟨u, hu.trans q.2⟩).mp hb)⟩
  have hb := (bfsVisited_eq_true_iff_reachable I q u).mpr hr; rw [h u.1 hu] at hb; cases hb
theorem computableInPolyTime_isCompRootBool :
    ComputableInPolyTime (encodeProdList encodeHomReconf unaryUnit) encodeBool
      (fun p ↦ isCompRootBool p.1 p.2) := by
  have htbl : CP (EP (EP encodeHomReconf UU) UU) LB (fun r ↦ bfsTableOfInstance r.1.1 r.1.2) :=
    pfst.comp computableInPolyTime_bfsTableOfInstance
  have hn : CP (EP (EP encodeHomReconf UU) UU) UU (fun r ↦ r.1.1.graph.1) :=
    (pfst.comp pfst).comp computableInPolyTime_vertexCount
  exact (psnd.forall_lt ((htbl.prodMk (hn.prodMk psnd)).comp
    computableInPolyTime_bfsVisited).not).of_eq fun _ ↦ rfl
/-- Boolean checker deciding `HasCompEdge I.graph.2 q`. -/
noncomputable def hasCompEdgeBool (I : HomReconfInstance) (q : ℕ) : Bool :=
  (List.range I.graph.1).any fun v ↦ adjBool I q v
theorem hasCompEdgeBool_eq_true_iff (I : HomReconfInstance) (q : Fin I.graph.1) :
    hasCompEdgeBool I q.1 = true ↔ HasCompEdge I.graph.2 q := by
  simp only [hasCompEdgeBool, List.any_eq_true, List.mem_range, hasCompEdge_iff]
  exact ⟨fun ⟨v, hv, hadj⟩ ↦ ⟨⟨v, hv⟩, (adjBool_eq_true_iff I q.2 hv).mp hadj⟩,
    fun ⟨v, hadj⟩ ↦ ⟨v.1, v.2, (adjBool_eq_true_iff I q.2 v.2).mpr hadj⟩⟩
theorem computableInPolyTime_hasCompEdgeBool :
    ComputableInPolyTime (encodeProdList encodeHomReconf unaryUnit) encodeBool
      (fun p ↦ hasCompEdgeBool p.1 p.2) :=
  ((pfst.comp computableInPolyTime_vertexCount).forall_lt
    (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
      computableInPolyTime_adjBool).not).not.of_eq fun p ↦ by
    dsimp only [hasCompEdgeBool, Function.comp_apply]
    induction p.1.graph.1 with | zero => rfl | succ k ih => simp [List.range_succ, ih]

/-- Root-guarded BFS parent: returns `q` at `q` and `bfsParent tbl n v` otherwise. -/
def bfsSafeParent (tbl : List Bool) (n q v : ℕ) : ℕ :=
  if v = q then q else bfsParent tbl n v
theorem bfsSafeParent_def (tbl : List Bool) (n q v : ℕ) :
    bfsSafeParent tbl n q v = (if v = q then q else bfsParent tbl n v) := by rfl
/-- Spanning tree graph induced by the BFS parent table on `CompVertex I.graph.2 q`. -/
noncomputable def bfsTree (I : HomReconfInstance) (q : Fin I.graph.1) :
    SimpleGraph (CompVertex I.graph.2 q) where
  Adj x y :=
    (x.1 ≠ q ∧ bfsParent (bfsTableOfInstance I q.1) I.graph.1 x.1.1 = y.1.1) ∨
    (y.1 ≠ q ∧ bfsParent (bfsTableOfInstance I q.1) I.graph.1 y.1.1 = x.1.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x hx ↦ by
    have hspec := bfsParentTable_spec
      (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ adjBool p.1.1 p.2.1 p.2.2)
      (fun p ↦ p.1.graph.1) Prod.snd (I, q.1)
    dsimp only at hspec; rw [← bfsTableOfInstance_def] at hspec
    have hvis := (bfsVisited_eq_true_iff_reachable I q x.1).mpr x.2
    rcases hx with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
      · have hp := hspec.2.2 x.1.1 x.1.2 hvis (Fin.val_ne_of_ne hne)
        have hadj := (adjBool_eq_true_iff I hp.1 x.1.2).mp hp.2.1
        have hu_eq : (⟨bfsParent (bfsTableOfInstance I q.1) I.graph.1 x.1.1, hp.1⟩ :
            Fin I.graph.1) = x.1 := Fin.ext heq
        rw [hu_eq] at hadj; exact I.graph.2.loopless.irrefl x.1 hadj⟩
private lemma bfsParent_props (I : HomReconfInstance) (q : Fin I.graph.1)
    {x : CompVertex I.graph.2 q} (hx : x.1 ≠ q) :
    let tbl := bfsTableOfInstance I q.1; let u := bfsParent tbl I.graph.1 x.1.1
    u < I.graph.1 ∧ adjBool I u x.1.1 = true ∧ bfsVisited tbl I.graph.1 u = true ∧
      ∃ d < I.graph.1, EdgeWalk (fun a b ↦ adjBool I a b) I.graph.1 q.1 u d ∧
        ∀ d', EdgeWalk (fun a b ↦ adjBool I a b) I.graph.1 q.1 x.1.1 d' → d < d' := by
  have hspec := bfsParentTable_spec
    (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ adjBool p.1.1 p.2.1 p.2.2)
    (fun p ↦ p.1.graph.1) Prod.snd (I, q.1)
  dsimp only at hspec; rw [← bfsTableOfInstance_def] at hspec
  exact hspec.2.2 x.1.1 x.1.2 ((bfsVisited_eq_true_iff_reachable I q x.1).mpr x.2)
    (Fin.val_ne_of_ne hx)
private noncomputable def bfsParentVertex (I : HomReconfInstance)
    (q : Fin I.graph.1) {x : CompVertex I.graph.2 q} (hx : x.1 ≠ q) :
    CompVertex I.graph.2 q :=
  let hp := bfsParent_props I q hx
  ⟨⟨bfsParent (bfsTableOfInstance I q.1) I.graph.1 x.1.1, hp.1⟩,
    (bfsVisited_eq_true_iff_reachable I q ⟨_, hp.1⟩).mp hp.2.2.1⟩
private noncomputable def bfsMinDist (I : HomReconfInstance)
    (q : Fin I.graph.1) (x : CompVertex I.graph.2 q) : ℕ :=
  let _ := Classical.propDecidable
  Nat.find ((reachable_iff_bounded_edgeWalk I q x.1).mp x.2)
private lemma bfsMinDist_spec (I : HomReconfInstance) (q : Fin I.graph.1)
    (x : CompVertex I.graph.2 q) :
    bfsMinDist I q x < I.graph.1 ∧
      EdgeWalk (fun a b ↦ adjBool I a b) I.graph.1 q.1 x.1.1 (bfsMinDist I q x) := by
  let _ := Classical.propDecidable
  exact Nat.find_spec ((reachable_iff_bounded_edgeWalk I q x.1).mp x.2)
private lemma bfsMinDist_parent_lt (I : HomReconfInstance) (q : Fin I.graph.1)
    {x : CompVertex I.graph.2 q} (hx : x.1 ≠ q) :
    bfsMinDist I q (bfsParentVertex I q hx) < bfsMinDist I q x := by
  let _ := Classical.propDecidable
  obtain ⟨_, _, _, d, hd_lt_n, hd_w, hd_lt⟩ := bfsParent_props I q hx
  have hle : bfsMinDist I q (bfsParentVertex I q hx) ≤ d :=
    Nat.find_min' _ ⟨hd_lt_n, hd_w⟩
  exact lt_of_le_of_lt hle (hd_lt (bfsMinDist I q x) (bfsMinDist_spec I q x).2)
private lemma bfsTree_adj_parent (I : HomReconfInstance) (q : Fin I.graph.1)
    {x : CompVertex I.graph.2 q} (hx : x.1 ≠ q) :
    (bfsTree I q).Adj (bfsParentVertex I q hx) x := Or.inr ⟨hx, rfl⟩
theorem bfsTree_le (I : HomReconfInstance) (q : Fin I.graph.1) :
    bfsTree I q ≤ compSubgraph I.graph.2 q := by
  intro x y hxy; rcases hxy with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
  · have hp := bfsParent_props I q hx
    have hadj := (adjBool_eq_true_iff I hp.1 x.1.2).mp hp.2.1
    rw [show (⟨bfsParent (bfsTableOfInstance I q.1) I.graph.1 x.1.1, hp.1⟩ : Fin I.graph.1) = y.1
      from Fin.ext hpx] at hadj
    exact hadj.symm
  · have hp := bfsParent_props I q hy
    have hadj := (adjBool_eq_true_iff I hp.1 y.1.2).mp hp.2.1
    rw [show (⟨bfsParent (bfsTableOfInstance I q.1) I.graph.1 y.1.1, hp.1⟩ : Fin I.graph.1) = x.1
      from Fin.ext hpy] at hadj
    exact hadj
private lemma bfsTree_reachable_aux (I : HomReconfInstance) (q : Fin I.graph.1) :
    ∀ n : ℕ, ∀ x : CompVertex I.graph.2 q, bfsMinDist I q x ≤ n →
      (bfsTree I q).Reachable ⟨q, .refl q⟩ x
  | 0, x, hx => by
    have h0 : bfsMinDist I q x = 0 := by omega
    have hw := (bfsMinDist_spec I q x).2; rw [h0, edgeWalk_zero_iff] at hw
    obtain rfl : x = ⟨q, .refl q⟩ := Subtype.ext (Fin.ext hw.symm); exact .refl _
  | n + 1, x, hx => by
    by_cases hxq : x.1 = q
    · obtain rfl : x = ⟨q, .refl q⟩ := Subtype.ext hxq; exact .refl _
    · have hlt := bfsMinDist_parent_lt I q hxq
      exact (bfsTree_reachable_aux I q n (bfsParentVertex I q hxq) (by omega)).trans
        (bfsTree_adj_parent I q hxq).reachable
theorem bfsTree_isTree (I : HomReconfInstance) (q : Fin I.graph.1) :
    (bfsTree I q).IsTree := by
  classical
  have hconn : (bfsTree I q).Connected :=
    { preconnected := fun u v ↦
        (bfsTree_reachable_aux I q (bfsMinDist I q u) u le_rfl).symm.trans
          (bfsTree_reachable_aux I q (bfsMinDist I q v) v le_rfl)
      nonempty := ⟨⟨q, .refl q⟩⟩ }
  rw [isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
  let f : {x : CompVertex I.graph.2 q // x ≠ root} → (bfsTree I q).edgeFinset := fun x ↦
    ⟨s(x.1, bfsParentVertex I q (fun h ↦ x.2 (Subtype.ext h))),
      mem_edgeFinset.mpr ((bfsTree_adj_parent I q (fun h ↦ x.2 (Subtype.ext h))).symm)⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    have h1 : x₁.1 ≠ q := fun heq ↦ x₁.2 (Subtype.ext heq)
    have h2 : x₂.1 ≠ q := fun heq ↦ x₂.2 (Subtype.ext heq)
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨heq, _⟩ | ⟨heq₁, heq₂⟩
    · exact Subtype.ext heq
    · have hd₁ := bfsMinDist_parent_lt I q h1; have hd₂ := bfsMinDist_parent_lt I q h2
      rw [← heq₁] at hd₂; rw [heq₂] at hd₁; omega
  have hf_surj : Function.Surjective f := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.inductionOn with | _ u v =>
      rcases mem_edgeFinset.mp he with ⟨hu, hpu⟩ | ⟨hv, hpv⟩
      · have hu' : u ≠ root := fun h ↦ hu (congrArg Subtype.val h : u.1 = q)
        refine ⟨⟨u, hu'⟩, Subtype.ext ?_⟩
        change s(u, bfsParentVertex I q fun h ↦ hu' (Subtype.ext h)) = s(u, v)
        rw [show bfsParentVertex I q (fun h ↦ hu' (Subtype.ext h)) = v from
          Subtype.ext (Fin.ext hpu)]
      · have hv' : v ≠ root := fun h ↦ hv (congrArg Subtype.val h : v.1 = q)
        refine ⟨⟨v, hv'⟩, Subtype.ext ?_⟩
        change s(v, bfsParentVertex I q fun h ↦ hv' (Subtype.ext h)) = s(u, v)
        rw [show bfsParentVertex I q (fun h ↦ hv' (Subtype.ext h)) = u from
          Subtype.ext (Fin.ext hpv), Sym2.eq_swap]
  have hcard := Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
  rw [Fintype.card_coe] at hcard
  have hsub := Fintype.card_subtype_compl (fun x : CompVertex I.graph.2 q ↦ x = root)
  change Fintype.card { x : CompVertex I.graph.2 q // x ≠ root } =
    Fintype.card (CompVertex I.graph.2 q) - Fintype.card { x // x = root } at hsub
  simp only [Fintype.card_unique] at hsub
  have hpos : 0 < Fintype.card (CompVertex I.graph.2 q) := Fintype.card_pos_iff.mpr ⟨root⟩
  omega

/-- `k`-fold iterated `bfsSafeParent` from `v` toward `q`. -/
def bfsIterParent (tbl : List Bool) (n q v : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 => bfsSafeParent tbl n q (bfsIterParent tbl n q v k)
theorem bfsIterParent_zero (tbl : List Bool) (n q v : ℕ) :
    bfsIterParent tbl n q v 0 = v := by rfl
theorem bfsIterParent_succ (tbl : List Bool) (n q v k : ℕ) :
    bfsIterParent tbl n q v (k + 1) = bfsSafeParent tbl n q (bfsIterParent tbl n q v k) := by rfl
/-- Polynomial-time `k`-th ancestor lookup along `bfsSafeParent` via unary-state `iterUnary`. -/
def bfsAncestor (tbl : List Bool) (n q v k : ℕ) : ℕ :=
  (iterUnary (fun p ↦ List.replicate (bfsSafeParent p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.2.length)
      true) (fun _ ↦ List.replicate v true) ((tbl, (n, q)), v) k).length
theorem bfsAncestor_eq (tbl : List Bool) (n q v k : ℕ) :
    bfsAncestor tbl n q v k = bfsIterParent tbl n q v k := by
  dsimp only [bfsAncestor]; induction k with
  | zero => simp [bfsIterParent]
  | succ k ih => rw [iterUnary_succ, List.length_replicate, bfsIterParent, ih]
/-- Polynomial-time BFS tree distance (number of iterations before hitting `q`). -/
def bfsDist (tbl : List Bool) (n q v : ℕ) : ℕ :=
  ((List.range n).filter fun k ↦ decide (bfsAncestor tbl n q v k ≠ q)).length
theorem bfsDist_def (tbl : List Bool) (n q v : ℕ) :
    bfsDist tbl n q v =
      ((List.range n).filter fun k ↦ decide (bfsAncestor tbl n q v k ≠ q)).length := by rfl
theorem computableInPolyTime_bfsAncestor : ComputableInPolyTime
    (encodeProdList (encodeProdList (id : List Bool → List Bool)
      (encodeProdList unaryUnit unaryUnit)) (encodeProdList unaryUnit unaryUnit))
    unaryUnit (fun p ↦ bfsAncestor p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let encFull := EP (EP LB (EP UU UU)) (EP UU UU); let encI := EP (EP encFull UU) LB
  let step : ((((List Bool × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × List Bool) → List Bool := fun p ↦
    List.replicate (bfsSafeParent p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.2.length) true
  have hxI : CP encI (EP LB (EP UU UU)) (fun p ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
  have htblI : CP encI LB (fun p ↦ p.1.1.1.1) := hxI.comp pfst
  have hnI : CP encI UU (fun p ↦ p.1.1.1.2.1) := hxI.comp (psnd.comp pfst)
  have hqI : CP encI UU (fun p ↦ p.1.1.1.2.2) := hxI.comp (psnd.comp psnd)
  have hcur : CP encI UU (fun p ↦ p.2.length) := plen psnd
  have hpar := (htblI.prodMk (hnI.prodMk hcur)).comp computableInPolyTime_bfsParent
  have hStep : CP encI LB step :=
    (prep ((peq hcur hqI).ite hqI hpar) (pconst true)).of_eq fun _ ↦ by
      simp [step, bfsSafeParent]
  have hsteps : CP encFull UU (fun x ↦ x.2.2) := psnd.comp psnd
  have hiter := hsteps.iterate_unary
    (prep (psnd.comp pfst) (pconst true)) hStep (Polynomial.X + Polynomial.C 1) fun x j _ ↦ by
      have hlen : ∀ k, (iterUnary step (fun a ↦ List.replicate a.2.1 true) x k).length ≤
          x.2.1 + x.1.2.1 + x.1.2.2 := fun k ↦ by
        induction k with
        | zero => simp; omega
        | succ k ih =>
          rw [iterUnary_succ, List.length_replicate]
          set st := iterUnary step (fun a ↦ List.replicate a.2.1 true) x k
          dsimp only [step, bfsSafeParent]
          split_ifs
          · omega
          · exact (bfsParent_le _ _ _).trans (max_le (by omega) (by omega))
      refine (hlen j).trans ?_
      dsimp only [encFull]
      simp only [length_encodeProdList, length_unaryUnit, id_eq, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]; omega
  exact (plen hiter).of_eq fun p ↦ by
    dsimp only [Function.comp_apply, bfsAncestor]
    have hinv : ∀ k, iterUnary step (fun a ↦ List.replicate a.2.1 true) p k =
        iterUnary (fun q ↦ List.replicate
            (bfsSafeParent q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.2.length) true)
          (fun _ ↦ List.replicate p.2.1 true) (p.1, p.2.1) k := fun k ↦ by
      induction k with
      | zero => rw [iterUnary_zero, iterUnary_zero]
      | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]
    rw [hinv p.2.2]
theorem computableInPolyTime_bfsDist : ComputableInPolyTime
    (encodeProdList (encodeProdList (id : List Bool → List Bool)
      (encodeProdList unaryUnit unaryUnit)) unaryUnit) unaryUnit
    (fun p ↦ bfsDist p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  (((pfst.comp psnd).comp pfst).count_lt ((peq
    (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
      computableInPolyTime_bfsAncestor)
    (((pfst.comp pfst).comp psnd).comp psnd)).not)).of_eq fun _ ↦ rfl

private lemma bfsIterParent_spec (I : HomReconfInstance) (q : Fin I.graph.1) :
    ∀ n : ℕ, ∀ x : CompVertex I.graph.2 q, bfsMinDist I q x ≤ n →
      ∃ m < I.graph.1, m ≤ bfsMinDist I q x ∧
        (∀ j < m, bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 x.1.1 j ≠ q.1) ∧
        (∀ j, m ≤ j → bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 x.1.1 j = q.1) ∧
        ∃ p : (bfsTree I q).Walk ⟨q, .refl q⟩ x, p.IsPath ∧ p.length = m ∧
          (∀ z ∈ p.support, bfsMinDist I q z ≤ bfsMinDist I q x) ∧
          ∀ i ≤ m, ∃ hi : i < p.support.length,
            (p.support[i]'hi).1.1 =
              bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 x.1.1 (m - i)
  | 0, x, hx => by
    have h0 : bfsMinDist I q x = 0 := by omega
    have hw := (bfsMinDist_spec I q x).2; rw [h0, edgeWalk_zero_iff] at hw
    obtain rfl : x = ⟨q, .refl q⟩ := Subtype.ext (Fin.ext hw.symm)
    have hfix : ∀ j, bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 q.1 j = q.1 :=
      fun j ↦ by induction j with
      | zero => rfl
      | succ j ih => rw [bfsIterParent, ih, bfsSafeParent, ite_eq_left rfl]
    refine ⟨0, Nat.zero_lt_of_lt q.2, Nat.zero_le _, fun _ hj ↦ by omega, fun j _ ↦ hfix j,
      .nil, .nil, rfl, fun z hz ↦ by
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz; exact le_rfl,
      fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    exact ⟨by simp, by simp [hfix]⟩
  | n + 1, x, hx => by
    by_cases hxq : x.1 = q
    · obtain rfl : x = ⟨q, .refl q⟩ := Subtype.ext hxq
      have hfix : ∀ j, bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 q.1 j = q.1 :=
        fun j ↦ by induction j with
        | zero => rfl
        | succ j ih => rw [bfsIterParent, ih, bfsSafeParent, ite_eq_left rfl]
      refine ⟨0, Nat.zero_lt_of_lt q.2, Nat.zero_le _, fun _ hj ↦ by omega, fun j _ ↦ hfix j,
        .nil, .nil, rfl, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz; exact le_rfl,
        fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := by omega
      exact ⟨by simp, by simp [hfix]⟩
    · let y := bfsParentVertex I q hxq
      have hlt : bfsMinDist I q y < bfsMinDist I q x := bfsMinDist_parent_lt I q hxq
      have hmin_x := (bfsMinDist_spec I q x).1
      obtain ⟨m, _, hm_le_y, hne_y, heq_y, p, hp_path, hp_len, hp_dist, hp_sup⟩ :=
        bfsIterParent_spec I q n y (Nat.le_of_lt_succ (hlt.trans_le hx))
      have hstep1 : bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 x.1.1 1 = y.1.1 := by
        rw [bfsIterParent, bfsIterParent, bfsSafeParent, ite_eq_right (Fin.val_ne_of_ne hxq)]; rfl
      have hshift : ∀ j, bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 x.1.1 (j + 1) =
          bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 y.1.1 j := fun j ↦ by
        induction j with
        | zero => exact hstep1
        | succ j ih => rw [bfsIterParent, ih, bfsIterParent]
      have hx_nmem : x ∉ p.support := fun hmem ↦ by have := hp_dist x hmem; omega
      let p' := p.concat (bfsTree_adj_parent I q hxq)
      have hp'_path : p'.IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
        exact ⟨hp_path.support_nodup, List.nodup_singleton x,
          fun z hz w hw heq ↦ hx_nmem ((heq.trans (List.mem_singleton.mp hw)) ▸ hz)⟩
      refine ⟨m + 1, by omega, by omega, fun j hj ↦ ?_, fun j hj ↦ ?_, p', hp'_path,
        by simp [p', hp_len], fun z hz ↦ ?_, fun i hi ↦ ?_⟩
      · cases j with
        | zero => exact Fin.val_ne_of_ne hxq
        | succ j => rw [hshift j]; exact hne_y j (by omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [show m + 1 + k = (m + k) + 1 by omega, hshift]; exact heq_y (m + k) (by omega)
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact (hp_dist z hz).trans hlt.le
        · exact le_rfl
      · have hsup_len : p.support.length = m + 1 := by rw [walk_support_length_sg, hp_len]
        have hi_lt : i < p'.support.length := by
          rw [walk_support_length_sg, SimpleGraph.Walk.length_concat, hp_len]; omega
        refine ⟨hi_lt, ?_⟩
        simp only [p', Walk.support_concat]
        by_cases him : i ≤ m
        · rw [List.getElem_append_left (by omega)]
          obtain ⟨hi', hval⟩ := hp_sup i him
          rw [hval, show m + 1 - i = (m - i) + 1 by omega, hshift]
        · obtain rfl : i = m + 1 := by omega
          rw [List.getElem_append_right (by omega)]
          simp; rfl

private lemma bfsDist_eq (I : HomReconfInstance) (q : Fin I.graph.1)
    {x : CompVertex I.graph.2 q} {m : ℕ} (hm : m < I.graph.1)
    (hne : ∀ j < m, bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 x.1.1 j ≠ q.1)
    (heq : ∀ j, m ≤ j →
      bfsIterParent (bfsTableOfInstance I q.1) I.graph.1 q.1 x.1.1 j = q.1) :
    bfsDist (bfsTableOfInstance I q.1) I.graph.1 q.1 x.1.1 = m := by
  dsimp only [bfsDist]; simp_rw [bfsAncestor_eq]
  have hsplit : I.graph.1 = m + (I.graph.1 - m) := (Nat.add_sub_cancel' hm.le).symm
  rw [show List.range I.graph.1 = List.range (m + (I.graph.1 - m)) from congrArg List.range hsplit,
    List.range_add, List.filter_append]
  rw [List.filter_eq_self.mpr fun j hj ↦ by
      simp [hne j (List.mem_range.mp hj)],
    List.filter_eq_nil_iff.mpr fun j hj ↦ by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hj
      simp [heq (m + y) (by omega)],
    List.append_nil, List.length_range]

/-- `(I.target.1 + 1)`-bit encoding of `alpha(uniquePath q v)` along `bfsTree`. -/
noncomputable def bfsTreeWalkAlphaBits (I : HomReconfInstance) (q v : ℕ) : List Bool :=
  let tbl := bfsTableOfInstance I q; let n := I.graph.1; let d := bfsDist tbl n q v
  (List.range (d + 1)).flatMap fun i ↦ encodeHVertexAlphaBits I (bfsAncestor tbl n q v (d - i))
/-- `(I.target.1 + 1)`-bit encoding of `beta(uniquePath q v)` along `bfsTree`. -/
noncomputable def bfsTreeWalkBetaBits (I : HomReconfInstance) (q v : ℕ) : List Bool :=
  let tbl := bfsTableOfInstance I q; let n := I.graph.1; let d := bfsDist tbl n q v
  (List.range (d + 1)).flatMap fun i ↦ encodeHVertexBetaBits I (bfsAncestor tbl n q v (d - i))

private lemma support_mapWalk {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}
    (g : toLoopHom G H) {u v : V} :
    ∀ p : G.Walk u v, (mapWalk g p).support = p.support.map g
  | .nil => by rw [mapWalk_nil, LoopGraph.Walk.support_nil, SimpleGraph.Walk.support_nil,
      List.map_singleton]
  | .cons h p => by
    rw [mapWalk_cons, LoopGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons,
      support_mapWalk g p]
private lemma support_mapWalk_mapLe {I : HomReconfInstance} {q : Fin I.graph.1}
    (f : toLoopHom I.graph.2 I.target.2)
    (hTG : bfsTree I q ≤ compSubgraph I.graph.2 q) {u v : CompVertex I.graph.2 q}
    (p : (bfsTree I q).Walk u v) :
    (mapWalk (restrictHom f q) (p.mapLe hTG)).support = p.support.map (fun x ↦ f x.1) := by
  rw [support_mapWalk, Walk.support_mapLe_eq_support]
  refine List.map_congr_left fun x _ ↦ restrictHom_apply f q x
private lemma range_map_eq_list_map {α β : Type*} (h : ℕ → β) (g : α → β) :
    ∀ (L : List α), (∀ i (hi : i < L.length), h i = g (L[i]'hi)) →
      (List.range L.length).map h = L.map g
  | [], _ => rfl
  | a :: as, hall => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map]
    congr 1
    · exact hall 0 (by simp)
    · exact range_map_eq_list_map (fun i ↦ h (i + 1)) g as fun i hi ↦
        hall (i + 1) (Nat.succ_lt_succ hi)
private lemma list_flatMap_eq_flatten_map {α β : Type*} (L : List α) (f : α → List β) :
    L.flatMap f = (L.map f).flatten := by
  induction L with | nil => rfl | cons a as ih => simp [ih]
theorem bfsTreeWalkAlphaBits_eq (I : HomReconfInstance)
    (q : Fin I.graph.1) (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (v : CompVertex I.graph.2 q) :
    bfsTreeWalkAlphaBits I q.1 v.1.1 =
      encodeHWalk (mapWalk (restrictHom hα.toLoopHom q)
        (((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).mapLe (bfsTree_le I q))) := by
  obtain ⟨m, hm, _, hne, heq, p, hp_path, hp_len, _, hp_sup⟩ :=
    bfsIterParent_spec I q (bfsMinDist I q v) v le_rfl
  rw [← (bfsTree_isTree I q).uniquePath_eq_of_isPath hp_path]
  have hd : bfsDist (bfsTableOfInstance I q.1) I.graph.1 q.1 v.1.1 = m :=
    bfsDist_eq I q hm hne heq
  rw [bfsTreeWalkAlphaBits, hd, encodeHWalk_def,
    support_mapWalk_mapLe hα.toLoopHom (bfsTree_le I q) p, List.flatMap_map,
    list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map]
  have hsup_len : p.support.length = m + 1 := by rw [walk_support_length_sg, hp_len]
  rw [← hsup_len]; congr 1; apply range_map_eq_list_map
  intro i hi; obtain ⟨hi', hval⟩ := hp_sup i (by omega)
  rw [bfsAncestor_eq, ← hval, encodeHVertexAlphaBits_eq I (p.support[i]'hi').1]
  simp only [IsHomColoring.toLoopHom_apply]
theorem bfsTreeWalkBetaBits_eq (I : HomReconfInstance)
    (q : Fin I.graph.1) (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    (v : CompVertex I.graph.2 q) :
    bfsTreeWalkBetaBits I q.1 v.1.1 =
      encodeHWalk (mapWalk (restrictHom hβ.toLoopHom q)
        (((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).mapLe (bfsTree_le I q))) := by
  obtain ⟨m, hm, _, hne, heq, p, hp_path, hp_len, _, hp_sup⟩ :=
    bfsIterParent_spec I q (bfsMinDist I q v) v le_rfl
  rw [← (bfsTree_isTree I q).uniquePath_eq_of_isPath hp_path]
  have hd : bfsDist (bfsTableOfInstance I q.1) I.graph.1 q.1 v.1.1 = m :=
    bfsDist_eq I q hm hne heq
  rw [bfsTreeWalkBetaBits, hd, encodeHWalk_def,
    support_mapWalk_mapLe hβ.toLoopHom (bfsTree_le I q) p, List.flatMap_map,
    list_flatMap_eq_flatten_map, list_flatMap_eq_flatten_map]
  have hsup_len : p.support.length = m + 1 := by rw [walk_support_length_sg, hp_len]
  rw [← hsup_len]; congr 1; apply range_map_eq_list_map
  intro i hi; obtain ⟨hi', hval⟩ := hp_sup i (by omega)
  rw [bfsAncestor_eq, ← hval, encodeHVertexBetaBits_eq I (p.support[i]'hi').1]
  simp only [IsHomColoring.toLoopHom_apply]
theorem computableInPolyTime_bfsTreeWalkAlphaBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) id
    (fun p ↦ bfsTreeWalkAlphaBits p.1 p.2.1 p.2.2) := by
  let enc := EP encodeHomReconf (EP UU UU); let encI := EP enc UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hq : CP enc UU (fun p ↦ p.2.1) := psnd.comp pfst
  have hv : CP enc UU (fun p ↦ p.2.2) := psnd.comp psnd
  have hn : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have htbl : CP enc LB (fun p ↦ bfsTableOfInstance p.1 p.2.1) :=
    (hI.prodMk hq).comp computableInPolyTime_bfsTableOfInstance
  have hd : CP enc UU (fun p ↦ bfsDist (bfsTableOfInstance p.1 p.2.1) p.1.graph.1 p.2.1 p.2.2) :=
    ((htbl.prodMk (hn.prodMk hq)).prodMk hv).comp computableInPolyTime_bfsDist
  have hanc : CP encI UU (fun r ↦ bfsAncestor (bfsTableOfInstance r.1.1 r.1.2.1)
      r.1.1.graph.1 r.1.2.1 r.1.2.2 (bfsDist (bfsTableOfInstance r.1.1 r.1.2.1)
        r.1.1.graph.1 r.1.2.1 r.1.2.2 - r.2)) :=
    ((((pfst.comp htbl).prodMk ((pfst.comp hn).prodMk (pfst.comp hq))).prodMk
      ((pfst.comp hv).prodMk (psub (pfst.comp hd) psnd))).comp computableInPolyTime_bfsAncestor)
  exact ((padd hd (pconst 1)).build_flatMap_bool
    (((pfst.comp hI).prodMk hanc).comp computableInPolyTime_encodeHVertexAlphaBits)).of_eq
    fun _ ↦ rfl
theorem computableInPolyTime_bfsTreeWalkBetaBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) id
    (fun p ↦ bfsTreeWalkBetaBits p.1 p.2.1 p.2.2) := by
  let enc := EP encodeHomReconf (EP UU UU); let encI := EP enc UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hq : CP enc UU (fun p ↦ p.2.1) := psnd.comp pfst
  have hv : CP enc UU (fun p ↦ p.2.2) := psnd.comp psnd
  have hn : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have htbl : CP enc LB (fun p ↦ bfsTableOfInstance p.1 p.2.1) :=
    (hI.prodMk hq).comp computableInPolyTime_bfsTableOfInstance
  have hd : CP enc UU (fun p ↦ bfsDist (bfsTableOfInstance p.1 p.2.1) p.1.graph.1 p.2.1 p.2.2) :=
    ((htbl.prodMk (hn.prodMk hq)).prodMk hv).comp computableInPolyTime_bfsDist
  have hanc : CP encI UU (fun r ↦ bfsAncestor (bfsTableOfInstance r.1.1 r.1.2.1)
      r.1.1.graph.1 r.1.2.1 r.1.2.2 (bfsDist (bfsTableOfInstance r.1.1 r.1.2.1)
        r.1.1.graph.1 r.1.2.1 r.1.2.2 - r.2)) :=
    ((((pfst.comp htbl).prodMk ((pfst.comp hn).prodMk (pfst.comp hq))).prodMk
      ((pfst.comp hv).prodMk (psub (pfst.comp hd) psnd))).comp computableInPolyTime_bfsAncestor)
  exact ((padd hd (pconst 1)).build_flatMap_bool
    (((pfst.comp hI).prodMk hanc).comp computableInPolyTime_encodeHVertexBetaBits)).of_eq
    fun _ ↦ rfl
end BFSRootAndTree

end Papers.arxiv_1408_2812
end
