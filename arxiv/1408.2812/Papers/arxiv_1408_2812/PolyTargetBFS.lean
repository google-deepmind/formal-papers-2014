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

public import Papers.arxiv_1408_2812.PolyBFS
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Target-Graph BFS on `H` and `H × K_2`

Constructs uniform (varying-`H`) polynomial-time computable (`ComputableInPolyTime`) BFS
reachability and exact shortest-walk extraction on the runtime target graph `I.target` and its
bipartite double cover `I.target × K_2` (vertices `0, …, 2 * I.target.1 - 1`):

1. **One-hot vertex encoding & decoding (`encodeOneHotVertex`, `hVertexIdx`, `alphaColorIdx`,
   `betaColorIdx`)**: converts between vertex indices `< n` and `(n + 1)`-bit one-hot chunks.
2. **Target-graph BFS (`targetBfsTable`, `targetReachableBool`, `targetBfsWalkBits`)**: decides
   reachability in `I.target` and extracts a shortest walk of length `< I.target.1` in polynomial
   time uniformly in `I.target`.
3. **Bipartite double-cover BFS (`parityAdjBool`, `parityBfsTable`, `hasParityWalkBool`,
   `parityBfsWalkBits`)**: decides whether `I.target` contains a walk of prescribed parity `p % 2`
   between two colors and extracts an exact shortest walk of that parity (`< 2 * I.target.1`) in
   polynomial time uniformly in `I.target`. This powers Case 3 of Lemma 7.5, Theorem 8.1,
   Corollary 8.2, and Theorem 8.3 without any fixed-`H` lookup table.

## Main declarations

- `Papers.arxiv_1408_2812.encodeOneHotVertex`, `Papers.arxiv_1408_2812.hVertexIdx`,
  `Papers.arxiv_1408_2812.alphaColorIdx`, `Papers.arxiv_1408_2812.betaColorIdx`
- `Papers.arxiv_1408_2812.targetReachableBool`,
  `Papers.arxiv_1408_2812.targetReachableBool_eq_true_iff`,
  `Papers.arxiv_1408_2812.targetBfsWalkBits`, `Papers.arxiv_1408_2812.targetBfsWalkBits_spec`
- `Papers.arxiv_1408_2812.hasParityWalkBool`,
  `Papers.arxiv_1408_2812.hasParityWalkBool_eq_true_iff`,
  `Papers.arxiv_1408_2812.parityBfsWalkBits`, `Papers.arxiv_1408_2812.parityBfsWalkBits_spec`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 2, line 180 (uniform algorithms with `H` on input), Section 7 (Lemma 7.5 Case 3),
  and Section 8 (Theorem 8.1, Corollary 8.2, Theorem 8.3 Case 3 shortest same-parity bridge).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalTargetBFSCombinators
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
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CP ea LB f) (hg : CP ea UU g) :
    CP ea EB (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : CP ea EB f) (hg : CP ea LB g) :
    CP ea LB (fun x ↦ f x :: g x) := (hf.prodMk hg).comp computableInPolyTime_list_cons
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
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
end

/-- Delimited `(n + 1)`-bit one-hot encoding for `i : ℕ` within domain size `n`. -/
def encodeOneHotVertex (n i : ℕ) : List Bool :=
  true :: (List.range n).map fun j ↦ decide (i = j)

@[simp] theorem length_encodeOneHotVertex (n i : ℕ) :
    (encodeOneHotVertex n i).length = n + 1 := by simp [encodeOneHotVertex]

theorem encodeOneHotVertex_eq {n : ℕ} (v : Fin n) :
    encodeOneHotVertex n v.1 = encodeHVertex n v := by
  rw [encodeOneHotVertex, encodeHVertex_def]; congr 1
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  simp [Fin.ext_iff, eq_comm]

theorem computableInPolyTime_encodeOneHotVertex : ComputableInPolyTime
    (encodeProdList unaryUnit unaryUnit) id (fun p ↦ encodeOneHotVertex p.1 p.2) :=
  (pcons (pconst true) (pfst.build_bool_list (peq (pfst.comp psnd) psnd))).of_eq fun _ ↦ rfl

/-- Decode the vertex index `c < nH` from an `(nH + 1)`-bit delimited one-hot chunk. -/
def hVertexIdx (nH : ℕ) (chunk : List Bool) : ℕ :=
  firstTrueIdx (fun p : ℕ × List Bool ↦ p.1) (fun r ↦ r.1.2.getD (r.2 + 1) false) (nH, chunk)

theorem hVertexIdx_encodeHVertex (nH : ℕ) (c : Fin nH) :
    hVertexIdx nH (encodeHVertex nH c) = c.1 := by
  have hget : ∀ j < nH, (encodeHVertex nH c).getD (j + 1) false = decide (c.1 = j) := fun j hj ↦ by
    rw [encodeHVertex_def, List.getD_cons_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hj])]
    simp [Fin.ext_iff]
  have hsp := firstTrueIdx_spec (bound := fun p : ℕ × List Bool ↦ p.1)
    (P := fun r ↦ r.1.2.getD (r.2 + 1) false) (x := (nH, encodeHVertex nH c))
    ⟨c.1, c.2, by rw [hget c.1 c.2]; simp⟩
  dsimp only at hsp
  have h1 := hsp.2.1; rw [hget _ hsp.1, decide_eq_true_eq] at h1
  exact h1.symm

theorem computableInPolyTime_hVertexIdx : ComputableInPolyTime
    (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
    (fun p ↦ hVertexIdx p.1 p.2) :=
  (computableInPolyTime_firstTrueIdx pfst
    (pgetD (pfst.comp psnd) (padd psnd (pconst 1)))).of_eq fun _ ↦ rfl

/-- Extract the numeric color index `(I.alpha u).1` in polynomial time. -/
def alphaColorIdx (I : HomReconfInstance) (u : ℕ) : ℕ :=
  firstTrueIdx (fun p : HomReconfInstance × ℕ ↦ p.1.target.1)
    (fun r ↦ alphaColorBool r.1.1 r.1.2 r.2) (I, u)

/-- Extract the numeric color index `(I.beta u).1` in polynomial time. -/
def betaColorIdx (I : HomReconfInstance) (u : ℕ) : ℕ :=
  firstTrueIdx (fun p : HomReconfInstance × ℕ ↦ p.1.target.1)
    (fun r ↦ betaColorBool r.1.1 r.1.2 r.2) (I, u)

theorem alphaColorIdx_eq (I : HomReconfInstance) (u : Fin I.graph.1) :
    alphaColorIdx I u.1 = (I.alpha u).1 := by
  have hsp := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦ p.1.target.1)
    (P := fun r ↦ alphaColorBool r.1.1 r.1.2 r.2) (x := (I, u.1))
    ⟨(I.alpha u).1, (I.alpha u).2, (alphaColorBool_eq_true_iff I u.2 (I.alpha u).2).mpr rfl⟩
  dsimp only at hsp
  have h1 := (alphaColorBool_eq_true_iff I u.2 hsp.1).mp hsp.2.1
  exact congrArg Fin.val h1.symm

theorem betaColorIdx_eq (I : HomReconfInstance) (u : Fin I.graph.1) :
    betaColorIdx I u.1 = (I.beta u).1 := by
  have hsp := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦ p.1.target.1)
    (P := fun r ↦ betaColorBool r.1.1 r.1.2 r.2) (x := (I, u.1))
    ⟨(I.beta u).1, (I.beta u).2, (betaColorBool_eq_true_iff I u.2 (I.beta u).2).mpr rfl⟩
  dsimp only at hsp
  have h1 := (betaColorBool_eq_true_iff I u.2 hsp.1).mp hsp.2.1
  exact congrArg Fin.val h1.symm

theorem computableInPolyTime_alphaColorIdx : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) unaryUnit (fun p ↦ alphaColorIdx p.1 p.2) :=
  (computableInPolyTime_firstTrueIdx (pfst.comp computableInPolyTime_targetCount)
    (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
      computableInPolyTime_alphaColorBool)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_betaColorIdx : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) unaryUnit (fun p ↦ betaColorIdx p.1 p.2) :=
  (computableInPolyTime_firstTrueIdx (pfst.comp computableInPolyTime_targetCount)
    (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp
      computableInPolyTime_betaColorBool)).of_eq fun _ ↦ rfl
end LocalTargetBFSCombinators

section GenericBFSShortestPath
private lemma bfsDist_exact_aux {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m root : α → ℕ)
    (x : α) (q : ℕ) (hq_eq : root x = q) (hq : q < m x) :
    let n := m x
    let tbl := bfsParentTable edge m root x
    let r := fun a b ↦ edge (x, (a, b))
    ∀ (d : ℕ) (v : ℕ), v < n → bfsVisited tbl n v = true →
      (∃ d' ≤ d, EdgeWalk r n q v d') →
      (∀ d', EdgeWalk r n q v d' → d ≤ d') →
      (∀ j < d, bfsIterParent tbl n q v j ≠ q) ∧
      (∀ j, d ≤ j → bfsIterParent tbl n q v j = q) ∧
      (∀ j ≤ d, bfsIterParent tbl n q v j < n) ∧
      (∀ j < d, r (bfsIterParent tbl n q v (j + 1)) (bfsIterParent tbl n q v j) = true) ∧
      (∀ j ≤ d, EdgeWalk r n q (bfsIterParent tbl n q v j) (d - j) ∧
        ∀ d', EdgeWalk r n q (bfsIterParent tbl n q v j) d' → d - j ≤ d') := by
  intro n tbl r d
  have hspec := bfsParentTable_spec edge m root x
  dsimp only at hspec; rw [hq_eq] at hspec
  have hfix : ∀ j, bfsIterParent tbl n q q j = q := fun j ↦ by
    induction j with
    | zero => exact bfsIterParent_zero _ _ _ _
    | succ j ih => rw [bfsIterParent_succ, ih, bfsSafeParent_def, ite_eq_left rfl]
  induction d with
  | zero =>
    intro v hv _ hex _
    obtain ⟨d', hd', hw⟩ := hex
    obtain rfl : d' = 0 := by omega
    rw [edgeWalk_zero_iff] at hw; subst hw
    refine ⟨fun _ hj ↦ by omega, fun j _ ↦ hfix j, fun j _ ↦ by rw [hfix j]; exact hq,
      fun _ hj ↦ by omega, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    rw [bfsIterParent_zero]
    exact ⟨(edgeWalk_zero_iff _ _ _ _).mpr rfl, fun _ _ ↦ Nat.zero_le _⟩
  | succ d ih =>
    intro v hv hvis hex hmin
    have hv_ne : v ≠ q := fun heq ↦ by
      subst heq; have := hmin 0 ((edgeWalk_zero_iff _ _ _ _).mpr rfl); omega
    obtain ⟨hu_lt, hruv, hu_vis, d_u, _, hdu_w, hdu_lt⟩ := hspec.2.2 v hv hvis hv_ne
    have hdu_lt_sd : d_u < d + 1 := by
      obtain ⟨d', hd', hw'⟩ := hex
      exact (hdu_lt d' hw').trans_le hd'
    have hmin_u : ∀ d', EdgeWalk r n q (bfsParent tbl n v) d' → d ≤ d' := fun d' hw' ↦ by
      have h1 := hmin (d' + 1) ((edgeWalk_succ_iff _ _ _ _ _).mpr
        ⟨bfsParent tbl n v, hu_lt, hw', hruv⟩)
      omega
    have hdu_eq : d_u = d := by
      have := hmin_u d_u hdu_w; omega
    rw [hdu_eq] at hdu_w
    obtain ⟨hne_u, heq_u, hlt_u, hedge_u, hdist_u⟩ :=
      ih (bfsParent tbl n v) hu_lt hu_vis ⟨d, le_rfl, hdu_w⟩ hmin_u
    have hstep1 : bfsIterParent tbl n q v 1 = bfsParent tbl n v := by
      rw [bfsIterParent_succ, bfsIterParent_zero, bfsSafeParent_def, ite_eq_right hv_ne]
    have hshift : ∀ j, bfsIterParent tbl n q v (j + 1) =
        bfsIterParent tbl n q (bfsParent tbl n v) j := fun j ↦ by
      induction j with
      | zero => rw [bfsIterParent_zero]; exact hstep1
      | succ j ihj => rw [bfsIterParent_succ, ihj, bfsIterParent_succ]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · cases j with
      | zero => rw [bfsIterParent_zero]; exact hv_ne
      | succ j => rw [hshift j]; exact hne_u j (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [show d + 1 + k = (d + k) + 1 by omega, hshift]; exact heq_u (d + k) (by omega)
    · cases j with
      | zero => rw [bfsIterParent_zero]; exact hv
      | succ j => rw [hshift j]; exact hlt_u j (by omega)
    · cases j with
      | zero => rw [bfsIterParent_zero, hstep1]; exact hruv
      | succ j => rw [hshift j, hshift (j + 1)]; exact hedge_u j (by omega)
    · cases j with
      | zero =>
        rw [bfsIterParent_zero, Nat.sub_zero]
        exact ⟨(edgeWalk_succ_iff _ _ _ _ _).mpr ⟨bfsParent tbl n v, hu_lt, hdu_w, hruv⟩, hmin⟩
      | succ j =>
        rw [hshift j, Nat.succ_sub_succ_eq_sub]
        exact hdist_u j (by omega)

theorem bfsDist_exact_and_path {α : Type} (edge : α × (ℕ × ℕ) → Bool) (m root : α → ℕ)
    (x : α) (q : ℕ) (hq_eq : root x = q) (hq : q < m x) :
    let n := m x
    let tbl := bfsParentTable edge m root x
    let r := fun a b ↦ edge (x, (a, b))
    ∀ (d : ℕ) (v : ℕ), v < n → bfsVisited tbl n v = true →
      (∃ d' ≤ d, EdgeWalk r n q v d') →
      (∀ d', EdgeWalk r n q v d' → d ≤ d') →
      d < n ∧
      (∀ j < d, bfsIterParent tbl n q v j ≠ q) ∧
      (∀ j, d ≤ j → bfsIterParent tbl n q v j = q) ∧
      (∀ j ≤ d, bfsIterParent tbl n q v j < n) ∧
      (∀ j < d, r (bfsIterParent tbl n q v (j + 1)) (bfsIterParent tbl n q v j) = true) := by
  intro n tbl r d v hv hvis hex hmin
  obtain ⟨hne, heq, hlt, hedge, hdist⟩ :=
    bfsDist_exact_aux edge m root x q hq_eq hq d v hv hvis hex hmin
  have hinj : Function.Injective (fun j : Fin (d + 1) ↦
      (⟨bfsIterParent tbl n q v j.1, hlt j.1 (Nat.lt_succ_iff.mp j.2)⟩ : Fin n)) := by
    intro i j hij
    have hval : bfsIterParent tbl n q v i.1 = bfsIterParent tbl n q v j.1 :=
      congrArg Fin.val hij
    have hi := hdist i.1 (Nat.lt_succ_iff.mp i.2)
    have hj := hdist j.1 (Nat.lt_succ_iff.mp j.2)
    have hle1 : d - i.1 ≤ d - j.1 := hi.2 (d - j.1) (by rw [hval]; exact hj.1)
    have hle2 : d - j.1 ≤ d - i.1 := hj.2 (d - i.1) (by rw [← hval]; exact hi.1)
    exact Fin.ext (by omega)
  have hcard : d + 1 ≤ n := by simpa using Fintype.card_le_of_injective _ hinj
  exact ⟨by omega, hne, heq, hlt, hedge⟩

theorem bfsDist_eq_of_iter {tbl : List Bool} {n q v d : ℕ} (hd : d < n)
    (hne : ∀ j < d, bfsIterParent tbl n q v j ≠ q)
    (heq : ∀ j, d ≤ j → bfsIterParent tbl n q v j = q) :
    bfsDist tbl n q v = d := by
  rw [bfsDist_def]; simp_rw [bfsAncestor_eq]
  have hsplit : n = d + (n - d) := (Nat.add_sub_cancel' hd.le).symm
  rw [show List.range n = List.range (d + (n - d)) from congrArg List.range hsplit,
    List.range_add, List.filter_append]
  rw [List.filter_eq_self.mpr fun j hj ↦ by simp [hne j (List.mem_range.mp hj)],
    List.filter_eq_nil_iff.mpr fun j hj ↦ by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hj
      simp [heq (d + y) (by omega)],
    List.append_nil, List.length_range]

private def walkCopy {V : Type*} {H : LoopGraph V} {u v u' v' : V}
    (w : H.Walk u v) (hu : u = u') (hv : v = v') : H.Walk u' v' := hu ▸ hv ▸ w

private lemma walkCopy_length {V : Type*} {H : LoopGraph V} {u v u' v' : V}
    (w : H.Walk u v) (hu : u = u') (hv : v = v') :
    (walkCopy w hu hv).length = w.length := by subst hu; subst hv; rfl

private lemma encodeHWalk_walkCopy {nH : ℕ} {H : LoopGraph (Fin nH)} {u v u' v' : Fin nH}
    (w : H.Walk u v) (hu : u = u') (hv : v = v') :
    encodeHWalk (walkCopy w hu hv) = encodeHWalk w := by subst hu; subst hv; rfl

private lemma walk_length_one_adj {V : Type*} {H : LoopGraph V} {x y : V}
    (p : H.Walk x y) (hp : p.length = 1) : H.Adj x y := by
  cases p with
  | nil => simp at hp
  | cons h r =>
    cases r with
    | nil => exact h
    | cons _ _ => simp at hp

private lemma loopWalk_of_seq {nH : ℕ} {H : LoopGraph (Fin nH)} (f : ℕ → Fin nH) :
    ∀ (d a : ℕ), (∀ i < d, H.Adj (f (a + i)) (f (a + i + 1))) →
      ∃ w : H.Walk (f a) (f (a + d)), w.length = d ∧
        encodeHWalk w = (List.range (d + 1)).flatMap fun i ↦ encodeOneHotVertex nH (f (a + i)).1
  | 0, a, _ => ⟨.nil, rfl, by simp [encodeOneHotVertex_eq]⟩
  | d + 1, a, hadj => by
    have h0 : H.Adj (f a) (f (a + 1)) := by simpa using hadj 0 (Nat.succ_pos d)
    obtain ⟨w', hw'_len, hw'_enc⟩ := loopWalk_of_seq f d (a + 1) fun i hi ↦ by
      have h := hadj (i + 1) (Nat.succ_lt_succ hi)
      rwa [show a + (i + 1) = a + 1 + i by omega] at h
    have hgoal : a + 1 + d = a + (d + 1) := by omega
    refine ⟨walkCopy (.cons h0 w') rfl (congrArg f hgoal), by
      rw [walkCopy_length, LoopGraph.Walk.length_cons, hw'_len], ?_⟩
    rw [encodeHWalk_walkCopy, encodeHWalk_cons, hw'_enc, ← encodeOneHotVertex_eq]
    symm
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero]
    congr 1; refine List.flatMap_congr fun i _ ↦ ?_
    simp only [show a + (i + 1) = a + 1 + i by omega]
end GenericBFSShortestPath

section TargetGraphBFS
/-- BFS visited/parent table on the runtime target graph `I.target` rooted at color `a`. -/
noncomputable def targetBfsTable (I : HomReconfInstance) (a : ℕ) : List Bool :=
  bfsParentTable (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ hAdjBool p.1.1 p.2.1 p.2.2)
    (fun p ↦ p.1.target.1) Prod.snd (I, a)

/-- Uniform polynomial-time reachability test in `I.target` from color `a` to color `b`. -/
noncomputable def targetReachableBool (I : HomReconfInstance) (a b : ℕ) : Bool :=
  bfsVisited (targetBfsTable I a) I.target.1 b

/-- Uniform polynomial-time shortest `(I.target.1 + 1)`-bit walk in `I.target` from `a` to `b`. -/
noncomputable def targetBfsWalkBits (I : HomReconfInstance) (a b : ℕ) : List Bool :=
  let tbl := targetBfsTable I a; let n := I.target.1; let d := bfsDist tbl n a b
  (List.range (d + 1)).flatMap fun i ↦ encodeOneHotVertex n (bfsAncestor tbl n a b (d - i))

theorem computableInPolyTime_targetBfsTable : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id (fun p ↦ targetBfsTable p.1 p.2) :=
  (computableInPolyTime_bfsParentTable (pfst.comp computableInPolyTime_targetCount)
    (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_hAdjBool) psnd).of_eq fun _ ↦ rfl

theorem computableInPolyTime_targetReachableBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) encodeBool
    (fun p ↦ targetReachableBool p.1 p.2.1 p.2.2) := by
  let enc := EP encodeHomReconf (EP UU UU)
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have ha : CP enc UU (fun p ↦ p.2.1) := psnd.comp pfst
  have hb : CP enc UU (fun p ↦ p.2.2) := psnd.comp psnd
  have hnH := hI.comp computableInPolyTime_targetCount
  have htbl := (hI.prodMk ha).comp computableInPolyTime_targetBfsTable
  exact ((htbl.prodMk (hnH.prodMk hb)).comp computableInPolyTime_bfsVisited).of_eq fun _ ↦ rfl

theorem computableInPolyTime_targetBfsWalkBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) id
    (fun p ↦ targetBfsWalkBits p.1 p.2.1 p.2.2) := by
  let enc := EP encodeHomReconf (EP UU UU); let encI := EP enc UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have ha : CP enc UU (fun p ↦ p.2.1) := psnd.comp pfst
  have hb : CP enc UU (fun p ↦ p.2.2) := psnd.comp psnd
  have hnH := hI.comp computableInPolyTime_targetCount
  have htbl := (hI.prodMk ha).comp computableInPolyTime_targetBfsTable
  have hd := ((htbl.prodMk (hnH.prodMk ha)).prodMk hb).comp computableInPolyTime_bfsDist
  have hanc := ((((pfst.comp htbl).prodMk ((pfst.comp hnH).prodMk (pfst.comp ha))).prodMk
    ((pfst.comp hb).prodMk (psub (pfst.comp hd) psnd))).comp computableInPolyTime_bfsAncestor)
  exact ((padd hd (pconst 1)).build_flatMap_bool
    (((pfst.comp hnH).prodMk hanc).comp computableInPolyTime_encodeOneHotVertex)).of_eq
    fun _ ↦ rfl

private lemma edgeWalk_hAdjBool_iff (I : HomReconfInstance) (a : Fin I.target.1) :
    ∀ (d : ℕ) (b : Fin I.target.1),
      EdgeWalk (fun x y ↦ hAdjBool I x y) I.target.1 a.1 b.1 d ↔
        ∃ w : I.target.2.Walk a b, w.length = d
  | 0, b => by
    rw [edgeWalk_zero_iff]
    exact ⟨fun h ↦ ⟨Fin.ext h ▸ .nil, by cases Fin.ext h; rfl⟩,
      fun ⟨w, hw⟩ ↦ by cases w with | nil => rfl | cons _ _ => simp at hw⟩
  | d + 1, b => by
    rw [edgeWalk_succ_iff]
    constructor
    · rintro ⟨w, hw_lt, hpw, hadj⟩
      obtain ⟨p, hp_len⟩ := (edgeWalk_hAdjBool_iff I a d ⟨w, hw_lt⟩).mp hpw
      have he : I.target.2.Adj ⟨w, hw_lt⟩ b := ((hAdjBool_eq_true_iff I w b.1).mp hadj).2.2
      exact ⟨p.concat he, by rw [LoopGraph.Walk.length_concat, hp_len]⟩
    · rintro ⟨w, hw⟩
      have hsp := w.splitAt_append_eq d
      let x := (w.splitAt d).1
      let p₁ := (w.splitAt d).2.1
      let p₂ := (w.splitAt d).2.2
      have hp₁_len : p₁.length = d := by rw [LoopGraph.Walk.length_splitAt_fst]; omega
      have hp₂_len : p₂.length = 1 := by rw [LoopGraph.Walk.length_splitAt_snd]; omega
      have hadj : I.target.2.Adj x b := walk_length_one_adj p₂ hp₂_len
      exact ⟨x.1, x.2, (edgeWalk_hAdjBool_iff I a d x).mpr ⟨p₁, hp₁_len⟩,
        (hAdjBool_eq_true_iff I x.1 b.1).mpr ⟨x.2, b.2, hadj⟩⟩

theorem targetReachableBool_eq_true_iff (I : HomReconfInstance) (a b : Fin I.target.1) :
    targetReachableBool I a.1 b.1 = true ↔ I.target.2.Reachable a b := by
  have hspec := bfsParentTable_spec
    (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ hAdjBool p.1.1 p.2.1 p.2.2)
    (fun p ↦ p.1.target.1) Prod.snd (I, a.1)
  dsimp only at hspec
  rw [targetReachableBool, targetBfsTable, hspec.2.1 b.1 b.2]
  constructor
  · rintro ⟨d, _, hw⟩
    obtain ⟨w, _⟩ := (edgeWalk_hAdjBool_iff I a d b).mp hw
    exact ⟨w⟩
  · intro hr
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (LoopGraph.isSome_shortestWalk?_iff.mpr hr)
    have hlt := LoopGraph.length_shortestWalk?_lt_card hp
    rw [Fintype.card_fin] at hlt
    exact ⟨p.length, hlt.le, (edgeWalk_hAdjBool_iff I a p.length b).mpr ⟨p, rfl⟩⟩

theorem targetBfsWalkBits_spec (I : HomReconfInstance) {a b : Fin I.target.1}
    (hr : I.target.2.Reachable a b) :
    ∃ w : I.target.2.Walk a b, w.length < I.target.1 ∧
      targetBfsWalkBits I a.1 b.1 = encodeHWalk w := by
  classical
  have hvis : bfsVisited (targetBfsTable I a.1) I.target.1 b.1 = true :=
    (targetReachableBool_eq_true_iff I a b).mpr hr
  have hex : ∃ d : ℕ, EdgeWalk (fun x y ↦ hAdjBool I x y) I.target.1 a.1 b.1 d := by
    obtain ⟨w⟩ := hr; exact ⟨w.length, (edgeWalk_hAdjBool_iff I a w.length b).mpr ⟨w, rfl⟩⟩
  let d := Nat.find hex
  have hd_w : EdgeWalk (fun x y ↦ hAdjBool I x y) I.target.1 a.1 b.1 d := Nat.find_spec hex
  have hd_min : ∀ d', EdgeWalk (fun x y ↦ hAdjBool I x y) I.target.1 a.1 b.1 d' → d ≤ d' :=
    fun d' hw' ↦ Nat.find_min' hex hw'
  obtain ⟨hd_lt, hne, heq, hlt, hedge⟩ := bfsDist_exact_and_path
    (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ hAdjBool p.1.1 p.2.1 p.2.2)
    (fun p ↦ p.1.target.1) Prod.snd (I, a.1) a.1 rfl a.2 d b.1 b.2 hvis ⟨d, le_rfl, hd_w⟩ hd_min
  have htbl_eq : bfsParentTable
      (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ hAdjBool p.1.1 p.2.1 p.2.2)
      (fun p ↦ p.1.target.1) Prod.snd (I, a.1) = targetBfsTable I a.1 := rfl
  dsimp only at hd_lt hne heq hlt hedge
  rw [htbl_eq] at hne heq hlt hedge
  have hdist : bfsDist (targetBfsTable I a.1) I.target.1 a.1 b.1 = d :=
    bfsDist_eq_of_iter hd_lt hne heq
  let f : ℕ → Fin I.target.1 := fun i ↦
    if hi : i ≤ d then ⟨bfsIterParent (targetBfsTable I a.1) I.target.1 a.1 b.1 (d - i),
      hlt (d - i) (by omega)⟩ else b
  have hf0 : f 0 = a := by
    apply Fin.ext; simp only [f, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]; exact heq d le_rfl
  have hfd : f d = b := by
    apply Fin.ext; simp only [f, le_rfl, ↓reduceDIte, Nat.sub_self, bfsIterParent_zero]
  have hf_adj : ∀ i < d, I.target.2.Adj (f (0 + i)) (f (0 + i + 1)) := fun i hi ↦ by
    have hi1 : i ≤ d := Nat.le_of_lt hi
    have hi2 : i + 1 ≤ d := hi
    simp only [Nat.zero_add, f, hi1, hi2, ↓reduceDIte]
    have hidx : d - i = (d - (i + 1)) + 1 := by omega
    have h := hedge (d - (i + 1)) (by omega)
    rw [← hidx] at h
    exact ((hAdjBool_eq_true_iff I _ _).mp h).2.2
  obtain ⟨w0, hw0_len, hw0_enc⟩ := loopWalk_of_seq f d 0 hf_adj
  let w : I.target.2.Walk a b := walkCopy w0 hf0 (by simpa using hfd)
  refine ⟨w, by rw [walkCopy_length, hw0_len]; exact hd_lt, ?_⟩
  rw [encodeHWalk_walkCopy, hw0_enc, targetBfsWalkBits, hdist]
  refine List.flatMap_congr fun i hi ↦ ?_
  have hil : i ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  simp only [Nat.zero_add, f, hil, ↓reduceDIte, bfsAncestor_eq]
end TargetGraphBFS

section ParityDoubleCoverBFS
/-- Adjacency predicate of the bipartite double cover `I.target × K_2` on `0, …, 2 * nH - 1`,
where vertex `2 * c + p` (`p ∈ {0, 1}`) encodes color `c` and walk-length parity `p`. -/
noncomputable def parityAdjBool (I : HomReconfInstance) (x y : ℕ) : Bool :=
  hAdjBool I (x / 2) (y / 2) && decide (x % 2 ≠ y % 2)

/-- BFS table on `I.target × K_2` rooted at `(a, 0)` (index `2 * a`). -/
noncomputable def parityBfsTable (I : HomReconfInstance) (a : ℕ) : List Bool :=
  bfsParentTable (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ parityAdjBool p.1.1 p.2.1 p.2.2)
    (fun p ↦ 2 * p.1.target.1) (fun p ↦ 2 * p.2) (I, a)

/-- Uniform polynomial-time test whether `I.target` has a walk from `a` to `b` of parity `p % 2`. -/
noncomputable def hasParityWalkBool (I : HomReconfInstance) (a b p : ℕ) : Bool :=
  bfsVisited (parityBfsTable I a) (2 * I.target.1) (2 * b + p % 2)

/-- Uniform polynomial-time shortest `(I.target.1 + 1)`-bit walk in `I.target` from `a` to `b`
with length parity `p % 2` (extracted from BFS on `I.target × K_2`). -/
noncomputable def parityBfsWalkBits (I : HomReconfInstance) (a b p : ℕ) : List Bool :=
  let tbl := parityBfsTable I a; let N := 2 * I.target.1
  let root := 2 * a; let dst := 2 * b + p % 2; let d := bfsDist tbl N root dst
  (List.range (d + 1)).flatMap fun i ↦
    encodeOneHotVertex I.target.1 (bfsAncestor tbl N root dst (d - i) / 2)

theorem computableInPolyTime_parityAdjBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) encodeBool
    (fun p ↦ parityAdjBool p.1 p.2.1 p.2.2) := by
  let enc := EP encodeHomReconf (EP UU UU)
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hx : CP enc UU (fun p ↦ p.2.1) := psnd.comp pfst
  have hy : CP enc UU (fun p ↦ p.2.2) := psnd.comp psnd
  exact (((hI.prodMk ((pdiv hx (pconst 2)).prodMk (pdiv hy (pconst 2)))).comp
    computableInPolyTime_hAdjBool).and
    (peq (pmod hx (pconst 2)) (pmod hy (pconst 2))).not).of_eq fun _ ↦ by
    dsimp only [parityAdjBool, Function.comp_apply]; simp

theorem computableInPolyTime_parityBfsTable : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id (fun p ↦ parityBfsTable p.1 p.2) :=
  (computableInPolyTime_bfsParentTable
    (pmul (pconst 2) (pfst.comp computableInPolyTime_targetCount))
    (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_parityAdjBool)
    (pmul (pconst 2) psnd)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_hasParityWalkBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)))
    encodeBool (fun r ↦ hasParityWalkBool r.1 r.2.1 r.2.2.1 r.2.2.2) := by
  let enc := EP encodeHomReconf (EP UU (EP UU UU))
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have ha : CP enc UU (fun r ↦ r.2.1) := psnd.comp pfst
  have hb : CP enc UU (fun r ↦ r.2.2.1) := (psnd.comp psnd).comp pfst
  have hp : CP enc UU (fun r ↦ r.2.2.2) := (psnd.comp psnd).comp psnd
  have hN := pmul (pconst 2) (hI.comp computableInPolyTime_targetCount)
  have htbl := (hI.prodMk ha).comp computableInPolyTime_parityBfsTable
  have hdst := padd (pmul (pconst 2) hb) (pmod hp (pconst 2))
  exact ((htbl.prodMk (hN.prodMk hdst)).comp computableInPolyTime_bfsVisited).of_eq fun _ ↦ rfl

theorem computableInPolyTime_parityBfsWalkBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)))
    id (fun r ↦ parityBfsWalkBits r.1 r.2.1 r.2.2.1 r.2.2.2) := by
  let enc := EP encodeHomReconf (EP UU (EP UU UU)); let encI := EP enc UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have ha : CP enc UU (fun r ↦ r.2.1) := psnd.comp pfst
  have hb : CP enc UU (fun r ↦ r.2.2.1) := (psnd.comp psnd).comp pfst
  have hp : CP enc UU (fun r ↦ r.2.2.2) := (psnd.comp psnd).comp psnd
  have hnH := hI.comp computableInPolyTime_targetCount
  have hN := pmul (pconst 2) hnH
  have htbl := (hI.prodMk ha).comp computableInPolyTime_parityBfsTable
  have hroot := pmul (pconst 2) ha
  have hdst := padd (pmul (pconst 2) hb) (pmod hp (pconst 2))
  have hd := ((htbl.prodMk (hN.prodMk hroot)).prodMk hdst).comp computableInPolyTime_bfsDist
  have hanc := ((((pfst.comp htbl).prodMk ((pfst.comp hN).prodMk (pfst.comp hroot))).prodMk
    ((pfst.comp hdst).prodMk (psub (pfst.comp hd) psnd))).comp computableInPolyTime_bfsAncestor)
  exact ((padd hd (pconst 1)).build_flatMap_bool
    (((pfst.comp hnH).prodMk (pdiv hanc (pconst 2))).comp
      computableInPolyTime_encodeOneHotVertex)).of_eq fun _ ↦ rfl

private lemma edgeWalk_parityAdjBool_iff (I : HomReconfInstance) (a : Fin I.target.1) :
    ∀ (d : ℕ) (b : Fin I.target.1) (p : ℕ), p < 2 →
      (EdgeWalk (fun x y ↦ parityAdjBool I x y) (2 * I.target.1) (2 * a.1) (2 * b.1 + p) d ↔
        ∃ w : I.target.2.Walk a b, w.length = d ∧ d % 2 = p)
  | 0, b, p, hp => by
    rw [edgeWalk_zero_iff]
    constructor
    · intro h
      have hab : a = b := Fin.ext (by omega)
      have hp0 : p = 0 := by omega
      subst hab; subst hp0; exact ⟨.nil, rfl, rfl⟩
    · rintro ⟨w, hw, hp0⟩
      cases w with
      | nil => omega
      | cons _ _ => simp at hw
  | d + 1, b, p, hp => by
    rw [edgeWalk_succ_iff]
    constructor
    · rintro ⟨z, hz_lt, hpw, hadj⟩
      simp only [parityAdjBool, Bool.and_eq_true, decide_eq_true_eq] at hadj
      have hzc : z / 2 < I.target.1 := by omega
      have hzp : z % 2 < 2 := Nat.mod_lt z (by decide)
      have hz_eq : z = 2 * (z / 2) + z % 2 := (Nat.div_add_mod z 2).symm
      rw [hz_eq] at hpw
      obtain ⟨w₀, hw₀_len, hw₀_par⟩ :=
        (edgeWalk_parityAdjBool_iff I a d ⟨z / 2, hzc⟩ (z % 2) hzp).mp hpw
      have hdiv_b : (2 * b.1 + p) / 2 = b.1 := by omega
      have hmod_b : (2 * b.1 + p) % 2 = p := by omega
      rw [hdiv_b] at hadj
      have he : I.target.2.Adj ⟨z / 2, hzc⟩ b :=
        ((hAdjBool_eq_true_iff I (z / 2) b.1).mp hadj.1).2.2
      exact ⟨w₀.concat he, by rw [LoopGraph.Walk.length_concat, hw₀_len], by omega⟩
    · rintro ⟨w, hw, hpar⟩
      let x := (w.splitAt d).1
      let p₁ := (w.splitAt d).2.1
      let p₂ := (w.splitAt d).2.2
      have hp₁_len : p₁.length = d := by rw [LoopGraph.Walk.length_splitAt_fst]; omega
      have hp₂_len : p₂.length = 1 := by rw [LoopGraph.Walk.length_splitAt_snd]; omega
      have hadj : I.target.2.Adj x b := walk_length_one_adj p₂ hp₂_len
      let zp := d % 2
      have hzp : zp < 2 := Nat.mod_lt d (by decide)
      refine ⟨2 * x.1 + zp, by have := x.2; omega,
        (edgeWalk_parityAdjBool_iff I a d x zp hzp).mpr ⟨p₁, hp₁_len, rfl⟩, ?_⟩
      simp only [parityAdjBool, Bool.and_eq_true, decide_eq_true_eq]
      have hdx : (2 * x.1 + zp) / 2 = x.1 := by omega
      have hdb : (2 * b.1 + p) / 2 = b.1 := by omega
      have hmx : (2 * x.1 + zp) % 2 = zp := by omega
      have hmb : (2 * b.1 + p) % 2 = p := by omega
      rw [hdx, hdb, hmx, hmb]
      exact ⟨(hAdjBool_eq_true_iff I x.1 b.1).mpr ⟨x.2, b.2, hadj⟩, by dsimp only [zp]; omega⟩

private lemma exists_walk_same_parity_lt_two_card_H {nH : ℕ} {H : LoopGraph (Fin nH)} :
    ∀ (L : ℕ) {a b : Fin nH} (w : H.Walk a b), w.length ≤ L →
      ∃ q : H.Walk a b, q.length < 2 * nH ∧ q.length % 2 = w.length % 2 := by
  intro L; induction L using Nat.strong_induction_on with | ind L ih =>
    intro a b w hwL
    by_cases hlt : w.length < 2 * nH
    · exact ⟨w, hlt, rfl⟩
    · push Not at hlt
      let f : Fin (w.length + 1) → Fin nH × Bool := fun i ↦ ((w.splitAt i.1).1, decide (Even i.1))
      have hcard : Fintype.card (Fin nH × Bool) < Fintype.card (Fin (w.length + 1)) := by
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
      obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      wlog hij : i₁.1 < i₂.1 generalizing i₁ i₂
      · exact this i₂ i₁ hne.symm hfeq.symm (by have := Fin.val_ne_of_ne hne; omega)
      have hv : (w.splitAt i₁.1).1 = (w.splitAt i₂.1).1 := (Prod.mk.inj hfeq).1
      have hev : Even i₁.1 ↔ Even i₂.1 := decide_eq_decide.mp (Prod.mk.inj hfeq).2
      let w' : H.Walk a b :=
        (hv ▸ (w.splitAt i₁.1).2.1 : H.Walk a (w.splitAt i₂.1).1).append (w.splitAt i₂.1).2.2
      have hw'_len : w'.length = i₁.1 + (w.length - i₂.1) := by
        have hr : ∀ {x y : Fin nH} (h : x = y) (p : H.Walk a x), (h ▸ p : H.Walk a y).length =
            p.length := fun h _ ↦ by cases h; rfl
        dsimp only [w']; rw [LoopGraph.Walk.length_append, hr hv,
          LoopGraph.Walk.length_splitAt_fst, LoopGraph.Walk.length_splitAt_snd]; omega
      have hw'_par : w'.length % 2 = w.length % 2 := by
        rw [Nat.even_iff, Nat.even_iff] at hev; omega
      obtain ⟨q, hq_lt, hq_par⟩ := ih w'.length (by omega) w' le_rfl
      exact ⟨q, hq_lt, hq_par.trans hw'_par⟩

theorem hasParityWalkBool_eq_true_iff (I : HomReconfInstance) (a b : Fin I.target.1) (p : ℕ) :
    hasParityWalkBool I a.1 b.1 p = true ↔
      ∃ w : I.target.2.Walk a b, w.length % 2 = p % 2 := by
  have hp : p % 2 < 2 := Nat.mod_lt p (by decide)
  have hdst_lt : 2 * b.1 + p % 2 < 2 * I.target.1 := by have := b.2; omega
  have hspec := bfsParentTable_spec
    (fun q : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ parityAdjBool q.1.1 q.2.1 q.2.2)
    (fun q ↦ 2 * q.1.target.1) (fun q ↦ 2 * q.2) (I, a.1)
  dsimp only at hspec
  rw [hasParityWalkBool, parityBfsTable, hspec.2.1 (2 * b.1 + p % 2) hdst_lt]
  constructor
  · rintro ⟨d, _, hw⟩
    obtain ⟨w, hw_len, hw_par⟩ := (edgeWalk_parityAdjBool_iff I a d b (p % 2) hp).mp hw
    exact ⟨w, hw_len ▸ hw_par⟩
  · rintro ⟨w, hpar⟩
    obtain ⟨q, hq_lt, hq_par⟩ := exists_walk_same_parity_lt_two_card_H w.length w le_rfl
    exact ⟨q.length, hq_lt.le,
      (edgeWalk_parityAdjBool_iff I a q.length b (p % 2) hp).mpr ⟨q, rfl, hq_par.trans hpar⟩⟩

/-- **Exact shortest same-parity walk extraction (`parityBfsWalkBits_spec`)**: whenever a walk of
parity `p % 2` from `a` to `b` exists in `I.target`, `parityBfsWalkBits I a.1 b.1 p` encodes a
shortest walk `q : I.target.2.Walk a b` of that parity (`q.length < 2 * I.target.1`). -/
theorem parityBfsWalkBits_spec (I : HomReconfInstance) {a b : Fin I.target.1} {p : ℕ}
    (hex : ∃ w : I.target.2.Walk a b, w.length % 2 = p % 2) :
    ∃ q : I.target.2.Walk a b,
      q.length < 2 * I.target.1 ∧
      q.length % 2 = p % 2 ∧
      (∀ w : I.target.2.Walk a b, w.length % 2 = p % 2 → q.length ≤ w.length) ∧
      parityBfsWalkBits I a.1 b.1 p = encodeHWalk q := by
  classical
  have hp : p % 2 < 2 := Nat.mod_lt p (by decide)
  have hdst_lt : 2 * b.1 + p % 2 < 2 * I.target.1 := by have := b.2; omega
  have hroot_lt : 2 * a.1 < 2 * I.target.1 := by have := a.2; omega
  have hvis : bfsVisited (parityBfsTable I a.1) (2 * I.target.1) (2 * b.1 + p % 2) = true :=
    (hasParityWalkBool_eq_true_iff I a b p).mpr hex
  have hexE : ∃ d : ℕ, EdgeWalk (fun x y ↦ parityAdjBool I x y) (2 * I.target.1)
      (2 * a.1) (2 * b.1 + p % 2) d := by
    obtain ⟨w, hw⟩ := hex
    exact ⟨w.length, (edgeWalk_parityAdjBool_iff I a w.length b (p % 2) hp).mpr ⟨w, rfl, hw⟩⟩
  let d := Nat.find hexE
  have hd_w : EdgeWalk (fun x y ↦ parityAdjBool I x y) (2 * I.target.1)
      (2 * a.1) (2 * b.1 + p % 2) d := Nat.find_spec hexE
  have hd_min : ∀ d', EdgeWalk (fun x y ↦ parityAdjBool I x y) (2 * I.target.1)
      (2 * a.1) (2 * b.1 + p % 2) d' → d ≤ d' := fun d' hw' ↦ Nat.find_min' hexE hw'
  obtain ⟨hd_lt, hne, heq, hlt, hedge⟩ := bfsDist_exact_and_path
    (fun q : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ parityAdjBool q.1.1 q.2.1 q.2.2)
    (fun q ↦ 2 * q.1.target.1) (fun q ↦ 2 * q.2) (I, a.1) (2 * a.1) rfl hroot_lt d
    (2 * b.1 + p % 2) hdst_lt hvis ⟨d, le_rfl, hd_w⟩ hd_min
  have htbl_eq : bfsParentTable
      (fun q : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ parityAdjBool q.1.1 q.2.1 q.2.2)
      (fun q ↦ 2 * q.1.target.1) (fun q ↦ 2 * q.2) (I, a.1) = parityBfsTable I a.1 := rfl
  dsimp only at hd_lt hne heq hlt hedge
  rw [htbl_eq] at hne heq hlt hedge
  have hdist : bfsDist (parityBfsTable I a.1) (2 * I.target.1) (2 * a.1) (2 * b.1 + p % 2) = d :=
    bfsDist_eq_of_iter hd_lt hne heq
  obtain ⟨_, _, hd_par⟩ := (edgeWalk_parityAdjBool_iff I a d b (p % 2) hp).mp hd_w
  let f : ℕ → Fin I.target.1 := fun i ↦
    if hi : i ≤ d then
      ⟨bfsIterParent (parityBfsTable I a.1) (2 * I.target.1) (2 * a.1) (2 * b.1 + p % 2)
          (d - i) / 2,
        by have := hlt (d - i) (by omega); omega⟩
    else b
  have hf0 : f 0 = a := by
    apply Fin.ext; simp only [f, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    rw [heq d le_rfl]; omega
  have hfd : f d = b := by
    apply Fin.ext; simp only [f, le_rfl, ↓reduceDIte, Nat.sub_self, bfsIterParent_zero]; omega
  have hf_adj : ∀ i < d, I.target.2.Adj (f (0 + i)) (f (0 + i + 1)) := fun i hi ↦ by
    have hi1 : i ≤ d := Nat.le_of_lt hi
    have hi2 : i + 1 ≤ d := hi
    simp only [Nat.zero_add, f, hi1, hi2, ↓reduceDIte]
    have hidx : d - i = (d - (i + 1)) + 1 := by omega
    have h := hedge (d - (i + 1)) (by omega)
    rw [← hidx] at h
    simp only [parityAdjBool, Bool.and_eq_true] at h
    exact ((hAdjBool_eq_true_iff I _ _).mp h.1).2.2
  obtain ⟨q0, hq0_len, hq0_enc⟩ := loopWalk_of_seq f d 0 hf_adj
  let q : I.target.2.Walk a b := walkCopy q0 hf0 (by simpa using hfd)
  have hq_len : q.length = d := by rw [walkCopy_length, hq0_len]
  refine ⟨q, hq_len ▸ hd_lt, hq_len ▸ hd_par, fun w hw ↦ ?_, ?_⟩
  · rw [hq_len]
    exact hd_min w.length ((edgeWalk_parityAdjBool_iff I a w.length b (p % 2) hp).mpr ⟨w, rfl, hw⟩)
  · rw [encodeHWalk_walkCopy, hq0_enc, parityBfsWalkBits, hdist]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hil : i ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    simp only [Nat.zero_add, f, hil, ↓reduceDIte, bfsAncestor_eq]
end ParityDoubleCoverBFS

end Papers.arxiv_1408_2812
end
