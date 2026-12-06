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

public import Papers.arxiv_1408_2812.PolyTargetBFS
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Tight Closed Walk Detection and Witness Extraction (Lemma 5.3)

Constructs uniform (varying-`H`) polynomial-time (`ComputableInPolyTime`) algorithms for
$\alpha$-tight closed walks via the dart digraph `TightDartStep`:

1. **Tight closed walk detection (`dartEdgeBool`, `dartReachMat`,
   `hasTightClosedWalkInCompBool`, `onTightCycleBool`, `firstTightVertex`,
   `tightWalkCandidateBits`)**: detects `α`-tight closed walks and pins the candidate walk on
   tight cycles via `nonEmptyReachMat`, uniformly in `I.target`.
2. **Lemma 5.3 explicit tight closed walk algorithm (`encodeGVertex`, `encodeGWalk`,
   `encodeGWalk_injective`, `dartBfsTable`, `tightWalkAlg`, `computableInPolyTime_tightWalkAlg`,
   `tightWalkAlg_spec`)**: given `(H, G, α) : TightWalkInstance`, outputs in deterministic
   polynomial time the encoded vertex sequence `encodeGWalk C` of a certified `α`-tight closed
   walk `C` in `G`, or `[]` if none exists.

## Main declarations

- `Papers.arxiv_1408_2812.dartEdgeBool`, `Papers.arxiv_1408_2812.dartReachMat`,
  `Papers.arxiv_1408_2812.hasTightClosedWalkInCompBool`,
  `Papers.arxiv_1408_2812.onTightCycleBool`,
  `Papers.arxiv_1408_2812.firstTightVertex`,
  `Papers.arxiv_1408_2812.tightWalkCandidateBits`
- `Papers.arxiv_1408_2812.encodeGVertex`, `Papers.arxiv_1408_2812.encodeGWalk`,
  `Papers.arxiv_1408_2812.encodeGWalk_injective`, `Papers.arxiv_1408_2812.tightWalkAlg`,
  `Papers.arxiv_1408_2812.computableInPolyTime_tightWalkAlg`,
  `Papers.arxiv_1408_2812.tightWalkAlg_spec`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 5, lines 481–490 (Lemma 5.3, `\label{lem:tightAlgo}`, dart-digraph tight closed walk
  algorithm).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalTightHelpers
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
private lemma papp {f g : α → List Bool} (h₁ : CP ea LB f) (h₂ : CP ea LB g) :
    CP ea LB (fun x ↦ f x ++ g x) := (h₁.prodMk h₂).comp computableInPolyTime_list_append
private lemma padd {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x + g x) := (h₁.prodMk h₂).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x - g x) := (h₁.prodMk h₂).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x * g x) := (h₁.prodMk h₂).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x / g x) := (h₁.prodMk h₂).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x % g x) := (h₁.prodMk h₂).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x < g x)) := (h₁.prodMk h₂).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
end
private lemma add_mul_lt_mul {u n v m : ℕ} (hu : u < n) (hv : v < m) : u * m + v < n * m := by
  have := Nat.mul_le_mul_right m hu; rw [Nat.add_one_mul] at this; omega
private lemma mul_add_div_eq {u v m : ℕ} (hv : v < m) : (u * m + v) / m = u := by
  rw [mul_comm u m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
private lemma mul_add_mod_eq {u v m : ℕ} (hv : v < m) : (u * m + v) % m = v := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
end LocalTightHelpers

section TightClosedWalkCheck
/-- Directed edge predicate of the dart digraph `TightDartStep` indexed by `u * nG + v`. -/
noncomputable def dartEdgeBool (I : HomReconfInstance) (a b : ℕ) : Bool :=
  let n := I.graph.1; let u₁ := a / n; let v₁ := a % n; let u₂ := b / n; let v₂ := b % n
  adjBool I u₁ v₁ && adjBool I u₂ v₂ && decide (v₁ = u₂) &&
    !((List.range I.target.1).any fun c ↦ alphaColorBool I u₁ c && alphaColorBool I v₂ c)
theorem computableInPolyTime_dartEdgeBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf (encodeProdList unaryUnit unaryUnit)) encodeBool
    (fun p ↦ dartEdgeBool p.1 p.2.1 p.2.2) := by
  let enc := EP encodeHomReconf (EP UU UU)
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hn := hI.comp computableInPolyTime_vertexCount
  have hnH := hI.comp computableInPolyTime_targetCount
  have ha : CP enc UU (fun p ↦ p.2.1) := psnd.comp pfst
  have hb : CP enc UU (fun p ↦ p.2.2) := psnd.comp psnd
  have hu₁ := pdiv ha hn; have hv₁ := pmod ha hn
  have hu₂ := pdiv hb hn; have hv₂ := pmod hb hn
  have hne := (hnH.exists_lt ((((pfst.comp hI).prodMk ((pfst.comp hu₁).prodMk psnd)).comp
    computableInPolyTime_alphaColorBool).and
    (((pfst.comp hI).prodMk ((pfst.comp hv₂).prodMk psnd)).comp
      computableInPolyTime_alphaColorBool))).not
  exact (((((hI.prodMk (hu₁.prodMk hv₁)).comp computableInPolyTime_adjBool).and
    ((hI.prodMk (hu₂.prodMk hv₂)).comp computableInPolyTime_adjBool)).and
    (peq hv₁ hu₂)).and hne).of_eq fun _ ↦ rfl

private lemma dartEdgeBool_eq_true_iff (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha) {a b : ℕ}
    (ha : a < I.graph.1 * I.graph.1) (hb : b < I.graph.1 * I.graph.1) :
    dartEdgeBool I a b = true ↔
      ∃ (hu₁ : a / I.graph.1 < I.graph.1) (hv₁ : a % I.graph.1 < I.graph.1)
        (hu₂ : b / I.graph.1 < I.graph.1) (hv₂ : b % I.graph.1 < I.graph.1),
        TightDartStep I.graph.2 I.target.2 hα.toLoopHom
          (⟨a / I.graph.1, hu₁⟩, ⟨a % I.graph.1, hv₁⟩)
          (⟨b / I.graph.1, hu₂⟩, ⟨b % I.graph.1, hv₂⟩) := by
  have hpos : 0 < I.graph.1 := by cases hn : I.graph.1 <;> simp_all
  have hu₁ := Nat.div_lt_of_lt_mul ha; have hv₁ := Nat.mod_lt a hpos
  have hu₂ := Nat.div_lt_of_lt_mul hb; have hv₂ := Nat.mod_lt b hpos
  simp only [dartEdgeBool, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false, List.mem_range, tightDartStep_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hne⟩
    refine ⟨hu₁, hv₁, hu₂, hv₂, (adjBool_eq_true_iff I hu₁ hv₁).mp h1,
      (adjBool_eq_true_iff I hu₂ hv₂).mp h2, Fin.ext heq, fun hc ↦ ?_⟩
    have hc' : I.alpha ⟨a / I.graph.1, hu₁⟩ = I.alpha ⟨b % I.graph.1, hv₂⟩ := by
      simpa only [IsHomColoring.toLoopHom_apply] using hc
    exact hne (I.alpha ⟨a / I.graph.1, hu₁⟩).1 (I.alpha ⟨a / I.graph.1, hu₁⟩).2
      ⟨(alphaColorBool_eq_true_iff I hu₁ (I.alpha _).2).mpr rfl,
       (alphaColorBool_eq_true_iff I hv₂ (I.alpha _).2).mpr (Fin.ext (congrArg Fin.val hc'.symm))⟩
  · rintro ⟨_, _, _, _, h1, h2, heq, hne⟩
    refine ⟨⟨⟨(adjBool_eq_true_iff I hu₁ hv₁).mpr h1,
      (adjBool_eq_true_iff I hu₂ hv₂).mpr h2⟩, congrArg Fin.val heq⟩, fun c hc ↦ ?_⟩
    by_contra ht
    have h12 : I.alpha ⟨a / I.graph.1, hu₁⟩ = I.alpha ⟨b % I.graph.1, hv₂⟩ :=
      ((alphaColorBool_eq_true_iff I hu₁ hc).mp ht.1).trans
        ((alphaColorBool_eq_true_iff I hv₂ hc).mp ht.2).symm
    exact hne (by simpa only [IsHomColoring.toLoopHom_apply] using h12)

private lemma edgeWalk_dartEdgeBool_to_tightDartPath (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha) (q : Fin I.graph.1) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {a b : ℕ} (ha : a < I.graph.1 * I.graph.1)
      (_hb : b < I.graph.1 * I.graph.1)
      (_hr : I.graph.2.Reachable q ⟨a / I.graph.1, Nat.div_lt_of_lt_mul ha⟩),
      EdgeWalk (fun c d ↦ dartEdgeBool I c d) (I.graph.1 * I.graph.1) a b k →
      ∃ (hv₁ : a % I.graph.1 < I.graph.1) (hu₂ : b / I.graph.1 < I.graph.1)
        (hv₂ : b % I.graph.1 < I.graph.1) (_hrb : I.graph.2.Reachable q ⟨b / I.graph.1, hu₂⟩),
        TightDartPath I.graph.2 I.target.2 hα.toLoopHom
          (⟨a / I.graph.1, Nat.div_lt_of_lt_mul ha⟩, ⟨a % I.graph.1, hv₁⟩)
          (⟨b / I.graph.1, hu₂⟩, ⟨b % I.graph.1, hv₂⟩) k
  | 0, hk, _, _, _, _, _, _ => (by omega : False).elim
  | 1, _, a, b, ha, hb, hr, hw => by
    rw [edgeWalk_succ_iff] at hw; rcases hw with ⟨w, hw, heq, hedge⟩
    rw [edgeWalk_zero_iff] at heq; subst heq
    obtain ⟨hu₁, hv₁, hu₂, hv₂, hstep⟩ := (dartEdgeBool_eq_true_iff I hα ha hb).mp hedge
    have h12 := (tightDartStep_iff.mp hstep).1
    have heq23 := (tightDartStep_iff.mp hstep).2.2.1
    dsimp only at heq23
    have hab : I.graph.2.Reachable ⟨a / I.graph.1, Nat.div_lt_of_lt_mul ha⟩ ⟨b / I.graph.1, hu₂⟩ :=
      (Fin.ext (congrArg Fin.val heq23)) ▸
        (show I.graph.2.Adj ⟨a / I.graph.1, Nat.div_lt_of_lt_mul ha⟩ ⟨a % I.graph.1, hv₁⟩ from
          h12).reachable
    refine ⟨hv₁, hu₂, hv₂, hr.trans hab, (tightDartPath_one_iff _).mpr hstep⟩
  | k + 2, _, a, b, ha, hb, hr, hw_s => by
    rw [edgeWalk_succ_iff] at hw_s; rcases hw_s with ⟨w, hw, pw, hedge⟩
    obtain ⟨hv₁, huw, hvw, hrw, hpath⟩ :=
      edgeWalk_dartEdgeBool_to_tightDartPath I hα q (Nat.succ_pos k) ha hw hr pw
    obtain ⟨_, _, hu₂, hv₂, hstep⟩ := (dartEdgeBool_eq_true_iff I hα hw hb).mp hedge
    have h12 := (tightDartStep_iff.mp hstep).1
    have heq23 := (tightDartStep_iff.mp hstep).2.2.1
    dsimp only at heq23
    have hwb : I.graph.2.Reachable ⟨w / I.graph.1, huw⟩ ⟨b / I.graph.1, hu₂⟩ := by
      have h12' : I.graph.2.Adj ⟨w / I.graph.1, huw⟩ ⟨w % I.graph.1, _⟩ := h12
      exact (Fin.ext (congrArg Fin.val heq23)) ▸ h12'.reachable
    exact ⟨hv₁, hu₂, hv₂, hrw.trans hwb, hpath.trans ((tightDartPath_one_iff _).mpr hstep)⟩

private lemma lift_tightDartPath_to_comp {I : HomReconfInstance}
    {hα : IsHomColoring I.graph.2 I.target.2 I.alpha} (q : Fin I.graph.1) :
    ∀ {k : ℕ} {e₁ e₂ : Fin I.graph.1 × Fin I.graph.1},
      TightDartPath I.graph.2 I.target.2 hα.toLoopHom e₁ e₂ k → 1 ≤ k →
      ∀ (hq1 : I.graph.2.Reachable q e₁.1),
      ∃ (h1 : I.graph.2.Reachable q e₁.2) (h21 : I.graph.2.Reachable q e₂.1)
        (h22 : I.graph.2.Reachable q e₂.2),
        TightDartPath (compSubgraph I.graph.2 q) I.target.2 (restrictHom hα.toLoopHom q)
          (⟨e₁.1, hq1⟩, ⟨e₁.2, h1⟩) (⟨e₂.1, h21⟩, ⟨e₂.2, h22⟩) k
  | 0, _, _, _, hk, _ => (by omega : False).elim
  | 1, e₁, e₂, hpath, _, hq1 => by
    rw [tightDartPath_one_iff, tightDartStep_iff] at hpath
    rcases hpath with ⟨h1, h2, heq, hne⟩
    have h12 : I.graph.2.Reachable q e₁.2 := hq1.trans h1.reachable
    have h21 : I.graph.2.Reachable q e₂.1 := heq ▸ h12
    have h22 : I.graph.2.Reachable q e₂.2 := h21.trans h2.reachable
    refine ⟨h12, h21, h22, (tightDartPath_one_iff _).mpr ?_⟩
    exact tightDartStep_iff.mpr ⟨h1, h2, Subtype.ext heq, hne⟩
  | k + 2, e₁, e₂, hpath, _, hq1 => by
    rw [tightDartPath_succ_iff] at hpath
    obtain ⟨e', hstep, hrest⟩ := hpath
    rcases tightDartStep_iff.mp hstep with ⟨h1, _, heq, hne⟩
    have h12 : I.graph.2.Reachable q e₁.2 := hq1.trans h1.reachable
    have he1 : I.graph.2.Reachable q e'.1 := heq ▸ h12
    obtain ⟨he2, h21, h22, hrec⟩ := lift_tightDartPath_to_comp q hrest (Nat.succ_pos k) he1
    have hstep' : TightDartStep (compSubgraph I.graph.2 q) I.target.2 (restrictHom hα.toLoopHom q)
        (⟨e₁.1, hq1⟩, ⟨e₁.2, h12⟩) (⟨e'.1, he1⟩, ⟨e'.2, he2⟩) := by
      refine tightDartStep_iff.mpr ⟨h1, ?_, Subtype.ext heq, ?_⟩
      · cases k with
        | zero => exact (tightDartStep_iff.mp ((tightDartPath_one_iff _).mp hrest)).1
        | succ _ =>
          rcases (tightDartPath_succ_iff _).mp hrest with ⟨_, hs, _⟩
          exact (tightDartStep_iff.mp hs).1
      · simpa only [restrictHom_apply] using hne
    exact ⟨h12, h21, h22, .step hstep' hrec⟩

private lemma dartEdgeBool_of_tightDartPath (I : HomReconfInstance)
    {hα : IsHomColoring I.graph.2 I.target.2 I.alpha} (q : Fin I.graph.1) :
    ∀ {k : ℕ} {e₁ e₂ : CompVertex I.graph.2 q × CompVertex I.graph.2 q},
      TightDartPath (compSubgraph I.graph.2 q) I.target.2 (restrictHom hα.toLoopHom q) e₁ e₂ k →
      EdgeWalk (fun c d ↦ dartEdgeBool I c d) (I.graph.1 * I.graph.1)
        (e₁.1.1.1 * I.graph.1 + e₁.2.1.1) (e₂.1.1.1 * I.graph.1 + e₂.2.1.1) k
  | 0, _, _, h => by rw [tightDartPath_zero_iff] at h; rw [h, edgeWalk_zero_iff]
  | k + 1, e₁, e₃, h => by
    rw [tightDartPath_succ_iff] at h; obtain ⟨e₂, hstep, hrest⟩ := h
    obtain ⟨h1, h2, heq, hne⟩ := tightDartStep_iff.mp hstep
    have he21 := add_mul_lt_mul e₂.1.1.2 e₂.2.1.2
    have he11 := add_mul_lt_mul e₁.1.1.2 e₁.2.1.2
    have hstep_b : dartEdgeBool I (e₁.1.1.1 * I.graph.1 + e₁.2.1.1)
        (e₂.1.1.1 * I.graph.1 + e₂.2.1.1) = true := by
      refine (dartEdgeBool_eq_true_iff I hα he11 he21).mpr
        ⟨Nat.div_lt_of_lt_mul he11, Nat.mod_lt _ (Nat.zero_lt_of_lt e₁.1.1.2),
         Nat.div_lt_of_lt_mul he21, Nat.mod_lt _ (Nat.zero_lt_of_lt e₁.1.1.2), ?_⟩
      simp only [mul_add_div_eq e₁.2.1.2, mul_add_mod_eq e₁.2.1.2,
        mul_add_div_eq e₂.2.1.2, mul_add_mod_eq e₂.2.1.2, Fin.eta]
      exact tightDartStep_iff.mpr
        ⟨h1, h2, congrArg Subtype.val heq, by simpa only [restrictHom_apply] using hne⟩
    exact (dartEdgeBool_of_tightDartPath I q hrest).cons he11 hstep_b

private lemma dartEdgeBool_of_tightDartPath_full (I : HomReconfInstance)
    {hα : IsHomColoring I.graph.2 I.target.2 I.alpha} :
    ∀ {k : ℕ} {e₁ e₂ : Fin I.graph.1 × Fin I.graph.1},
      TightDartPath I.graph.2 I.target.2 hα.toLoopHom e₁ e₂ k →
      EdgeWalk (fun c d ↦ dartEdgeBool I c d) (I.graph.1 * I.graph.1)
        (e₁.1.1 * I.graph.1 + e₁.2.1) (e₂.1.1 * I.graph.1 + e₂.2.1) k
  | 0, _, _, h => by rw [tightDartPath_zero_iff] at h; rw [h, edgeWalk_zero_iff]
  | k + 1, e₁, e₃, h => by
    rw [tightDartPath_succ_iff] at h; obtain ⟨e₂, hstep, hrest⟩ := h
    obtain ⟨h1, h2, heq, hne⟩ := tightDartStep_iff.mp hstep
    have he21 := add_mul_lt_mul e₂.1.2 e₂.2.2
    have he11 := add_mul_lt_mul e₁.1.2 e₁.2.2
    have hstep_b : dartEdgeBool I (e₁.1.1 * I.graph.1 + e₁.2.1)
        (e₂.1.1 * I.graph.1 + e₂.2.1) = true := by
      refine (dartEdgeBool_eq_true_iff I hα he11 he21).mpr
        ⟨Nat.div_lt_of_lt_mul he11, Nat.mod_lt _ (Nat.zero_lt_of_lt e₁.1.2),
         Nat.div_lt_of_lt_mul he21, Nat.mod_lt _ (Nat.zero_lt_of_lt e₁.1.2), ?_⟩
      simp only [mul_add_div_eq e₁.2.2, mul_add_mod_eq e₁.2.2,
        mul_add_div_eq e₂.2.2, mul_add_mod_eq e₂.2.2, Fin.eta]
      exact tightDartStep_iff.mpr ⟨h1, h2, heq, hne⟩
    exact (dartEdgeBool_of_tightDartPath_full I hrest).cons he11 hstep_b

private lemma tightDartPath_exists_seq {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}
    {α : toLoopHom G H} :
    ∀ {k : ℕ} {e₁ e₂ : V × V}, TightDartPath G H α e₁ e₂ k →
      ∃ f : ℕ → V × V, f 0 = e₁ ∧ f k = e₂ ∧
        ∀ i : ℕ, i < k → TightDartStep G H α (f i) (f (i + 1))
  | 0, e₁, _, h => by
    rw [tightDartPath_zero_iff] at h; subst h
    exact ⟨fun _ ↦ e₁, rfl, rfl, fun _ hi ↦ by cases hi⟩
  | k + 1, e₁, e₂, h => by
    rw [tightDartPath_succ_iff] at h; obtain ⟨e', hs, hrest⟩ := h
    obtain ⟨f, hf0, hfk, hfstep⟩ := tightDartPath_exists_seq hrest
    refine ⟨fun i ↦ match i with | 0 => e₁ | i + 1 => f i, rfl, hfk, fun i hi ↦ ?_⟩
    cases i with | zero => simpa [hf0] using hs | succ i' => exact hfstep i' (by omega)
private lemma tightDartPath_of_seq {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}
    {α : toLoopHom G H} (f : ℕ → V × V) :
    ∀ (d a : ℕ), (∀ i : ℕ, i < d → TightDartStep G H α (f (a + i)) (f (a + i + 1))) →
      TightDartPath G H α (f a) (f (a + d)) d
  | 0, a, _ => by simp
  | d + 1, a, hf => by
    have hstep : TightDartStep G H α (f a) (f (a + 1)) := by simpa using hf 0 (Nat.succ_pos d)
    have hrest := tightDartPath_of_seq f d (a + 1) fun i hi ↦ by
      have h := hf (i + 1) (Nat.succ_lt_succ hi)
      rwa [show a + (i + 1) = a + 1 + i by omega] at h
    have hg := TightDartPath.step hstep hrest
    rwa [show a + 1 + d = a + (d + 1) by omega] at hg
private lemma tightDartPath_bounded_endpoints {V W : Type*} [Fintype V] {G : SimpleGraph V}
    {H : LoopGraph W} {α : toLoopHom G H} :
    ∀ (k : ℕ) (e₁ e₂ : V × V), 1 ≤ k → TightDartPath G H α e₁ e₂ k →
      ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ Fintype.card V * Fintype.card V ∧ TightDartPath G H α e₁ e₂ k' := by
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
    intro e₁ e₂ hk hp
    by_cases hle : k ≤ Fintype.card V * Fintype.card V
    · exact ⟨k, hk, hle, hp⟩
    · push Not at hle; obtain ⟨f, hf0, hfk, hfstep⟩ := tightDartPath_exists_seq hp
      have hcard : Fintype.card (V × V) < Fintype.card (Fin k) := by
        simpa [Fintype.card_prod, Fintype.card_fin] using hle
      obtain ⟨i, j, hij, hfeq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin k ↦ f m.1) hcard
      wlog hij_lt : i.1 < j.1 generalizing i j
      · exact this j i hij.symm hfeq.symm (by have := Fin.val_ne_of_ne hij; omega)
      have hp1 : TightDartPath G H α e₁ (f i.1) i.1 := by
        rw [← hf0]
        simpa using tightDartPath_of_seq f i.1 0 fun m hm ↦ by
          simpa using hfstep m (hm.trans (hij_lt.trans j.2))
      have hp2 : TightDartPath G H α (f i.1) e₂ (k - j.1) := by
        have hk_eq : j.1 + (k - j.1) = k := by have := j.2; omega
        have h2 := tightDartPath_of_seq f (k - j.1) j.1 fun m hm ↦ by
          simpa [Nat.add_assoc] using hfstep (j.1 + m) (by omega)
        rwa [hk_eq, ← hfeq, hfk] at h2
      have hcomb := hp1.trans hp2
      exact ih (i.1 + (k - j.1)) (by have := j.2; omega) e₁ e₂ (by have := j.2; omega) hcomb

/-- Reachability matrix of `dartEdgeBool` on `Fin nG × Fin nG`. -/
noncomputable def dartReachMat (I : HomReconfInstance) : List Bool :=
  nonEmptyReachMat (fun p : HomReconfInstance × (ℕ × ℕ) ↦ dartEdgeBool p.1 p.2.1 p.2.2)
    (fun J ↦ J.graph.1 * J.graph.1) I
theorem computableInPolyTime_dartReachMat :
    ComputableInPolyTime encodeHomReconf id dartReachMat :=
  computableInPolyTime_nonEmptyReachMat
    (pmul computableInPolyTime_vertexCount computableInPolyTime_vertexCount)
    computableInPolyTime_dartEdgeBool
/-- Boolean check for whether `compSubgraph I.graph.2 q` admits any `α`-tight closed walk. -/
noncomputable def hasTightClosedWalkInCompBool (I : HomReconfInstance) (q : ℕ) : Bool :=
  (List.range (I.graph.1 * I.graph.1)).any fun e ↦
    bfsVisited (bfsTableOfInstance I q) I.graph.1 (e / I.graph.1) &&
      (dartReachMat I).getD (e * (I.graph.1 * I.graph.1) + e) false
/-- Boolean check for whether `u` lies on an `α`-tight closed walk in `q`'s component. -/
noncomputable def onTightCycleBool (I : HomReconfInstance) (q u : ℕ) : Bool :=
  bfsVisited (bfsTableOfInstance I q) I.graph.1 u && (List.range I.graph.1).any fun v ↦
    (dartReachMat I).getD ((u * I.graph.1 + v) * (I.graph.1 * I.graph.1) + (u * I.graph.1 + v))
      false
theorem computableInPolyTime_hasTightClosedWalkInCompBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) encodeBool
    (fun p ↦ hasTightClosedWalkInCompBool p.1 p.2) := by
  let enc := EP encodeHomReconf UU; let encI := EP enc UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hn : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have htbl : CP enc LB (fun p ↦ bfsTableOfInstance p.1 p.2) :=
    (hI.prodMk psnd).comp computableInPolyTime_bfsTableOfInstance
  have hmat : CP enc LB (fun p ↦ dartReachMat p.1) := hI.comp computableInPolyTime_dartReachMat
  have hn_i : CP encI UU (fun p ↦ p.1.1.graph.1) := pfst.comp hn
  have hm_i : CP encI UU (fun p ↦ p.1.1.graph.1 * p.1.1.graph.1) := pmul hn_i hn_i
  exact ((pmul hn hn).exists_lt (((((pfst.comp htbl).prodMk (hn_i.prodMk
    (pdiv psnd hn_i))).comp computableInPolyTime_bfsVisited)).and (pgetD (pfst.comp hmat)
    (padd (pmul psnd hm_i) psnd)))).of_eq fun _ ↦ rfl
theorem computableInPolyTime_onTightCycleBool : ComputableInPolyTime
    (encodeProdList (encodeProdList encodeHomReconf unaryUnit) unaryUnit) encodeBool
    (fun p ↦ onTightCycleBool p.1.1 p.1.2 p.2) := by
  let enc := EP (EP encodeHomReconf UU) UU
  let encQ := EP enc UU
  have hI : CP enc encodeHomReconf (fun p ↦ p.1.1) := pfst.comp pfst
  have hn : CP enc UU (fun p ↦ p.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have htbl : CP enc LB (fun p ↦ bfsTableOfInstance p.1.1 p.1.2) :=
    pfst.comp computableInPolyTime_bfsTableOfInstance
  have hmat : CP enc LB (fun p ↦ dartReachMat p.1.1) := hI.comp computableInPolyTime_dartReachMat
  have hvis : CP enc EB (fun p ↦ bfsVisited (bfsTableOfInstance p.1.1 p.1.2) p.1.1.graph.1 p.2) :=
    (htbl.prodMk (hn.prodMk psnd)).comp computableInPolyTime_bfsVisited
  have hn_i : CP encQ UU (fun p ↦ p.1.1.1.graph.1) := pfst.comp hn
  have hm_i : CP encQ UU (fun p ↦ p.1.1.1.graph.1 * p.1.1.1.graph.1) := pmul hn_i hn_i
  have he_i : CP encQ UU (fun p ↦ p.1.2 * p.1.1.1.graph.1 + p.2) :=
    padd (pmul (pfst.comp psnd) hn_i) psnd
  exact (hvis.and (hn.exists_lt (pgetD (pfst.comp hmat)
    (padd (pmul he_i hm_i) he_i)))).of_eq fun _ ↦ rfl

private lemma rotate_isTightClosedWalk {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}
    {α : toLoopHom G H} {u v : V} {C : G.Walk u u} (hC : IsTightClosedWalk G H α u C)
    (hv : v ∈ C.support) :
    ∃ (C' : G.Walk v v), IsTightClosedWalk G H α v C' := by
  classical
  have hC' := isTightClosedWalk_iff.mp hC
  let C₁ := C.takeUntil v hv; let C₂ := C.dropUntil v hv
  have hCeq : C₁.append C₂ = C := SimpleGraph.Walk.take_spec C hv
  let C' := C₂.append C₁
  have hC'len : C'.length = C.length := by
    have := congrArg SimpleGraph.Walk.length hCeq
    simp only [C', SimpleGraph.Walk.length_append] at *; omega
  have hzero : ∀ {x : V} {p : G.Walk x x}, p.Nil → p.length = 0 := fun h ↦ by cases h; rfl
  have hnnil : ¬C'.Nil := fun h ↦ by
    have := hzero h; cases C with | nil => exact hC'.1 .nil | cons _ _ => simp at hC'len; omega
  have hpow3 := hC'.2.isReduced_pow 3
  have hA : mapWalk α C = (mapWalk α C₁).append (mapWalk α C₂) := by
    rw [← mapWalk_append, hCeq]
  have hB : mapWalk α C' = (mapWalk α C₂).append (mapWalk α C₁) := mapWalk_append α C₂ C₁
  let A := mapWalk α C₁; let B := mapWalk α C₂
  have h3 : (mapWalk α C).pow 3 =
      A.append (((B.append A).append (B.append A)).append B) := by
    dsimp only [A, B]
    rw [LoopGraph.Walk.pow_succ, LoopGraph.Walk.pow_succ, LoopGraph.Walk.pow_succ,
      LoopGraph.Walk.pow_zero, LoopGraph.Walk.append_nil, hA]
    simp only [LoopGraph.Walk.append_assoc]
  rw [h3] at hpow3
  have hBA := (hpow3.of_append_right).of_append_left
  refine ⟨C', isTightClosedWalk_iff.mpr ⟨hnnil, ?_⟩⟩
  rw [LoopGraph.Walk.isCyclicallyReduced_iff, hB]
  exact ⟨hBA.of_append_left, hBA⟩

private lemma walk_of_len_succ_tight {V : Type*} {G : SimpleGraph V} {a b : V} {n : ℕ}
    (P : G.Walk a b) (hP : P.length = n + 1) :
    ∃ (y : V) (hadj : G.Adj a y) (P' : G.Walk y b), P = .cons hadj P' := by
  cases P with | nil => simp at hP | cons hadj P' => exact ⟨_, hadj, P', rfl⟩

private lemma tight_walk_of_dart_path {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}
    (α : toLoopHom G H) :
    ∀ (n : ℕ) {e₁ e₂ : V × V}, TightDartPath G H α e₁ e₂ (n + 1) →
      ∃ P : G.Walk e₁.1 e₂.1, P.length = n + 1 ∧ (mapWalk α P).IsReduced ∧
        (mapWalk α P).snd = α e₁.2 ∧ (mapWalk α P).penultimate ≠ α e₂.2
  | 0, e₁, e₂, h => by
    rw [tightDartPath_one_iff, tightDartStep_iff] at h
    rcases h with ⟨h1, _, heq, hne⟩
    refine ⟨.cons (heq ▸ h1) .nil, rfl, ?_, by simp [mapWalk_cons, heq], by simpa using hne⟩
    rw [mapWalk_cons, mapWalk_nil]; exact LoopGraph.Walk.isReduced_cons_nil _
  | n + 1, e₁, e₂, h => by
    rw [tightDartPath_succ_iff] at h; obtain ⟨e', hs, hrest⟩ := h
    rcases tightDartStep_iff.mp hs with ⟨h1, _, heq, hne⟩
    obtain ⟨P', hl', hr', hsnd', hpen'⟩ := tight_walk_of_dart_path α n hrest
    obtain ⟨y, hadj', P'', rfl⟩ := walk_of_len_succ_tight P' hl'
    refine ⟨.cons (heq ▸ h1) (.cons hadj' P''), by simpa using congrArg Nat.succ hl', ?_,
      by simp [mapWalk_cons, heq], by simpa [mapWalk_cons] using hpen'⟩
    rw [mapWalk_cons, mapWalk_cons, LoopGraph.Walk.isReduced_cons_cons_iff]
    simp only [mapWalk_cons, LoopGraph.Walk.snd_cons] at hsnd' hr' ⊢
    exact ⟨hsnd'.symm ▸ hne, hr'⟩

private lemma tightClosedWalk_at_of_dart_cycle {V W : Type*} {G : SimpleGraph V}
    {H : LoopGraph W} {α : toLoopHom G H} {e : V × V} {k : ℕ} (hk : 1 ≤ k)
    (hp : TightDartPath G H α e e k) :
    ∃ C : G.Walk e.1 e.1, IsTightClosedWalk G H α e.1 C := by
  cases k with | zero => simp at hk | succ n =>
    obtain ⟨C, hl, hred, hsnd, hpen⟩ := tight_walk_of_dart_path α n hp
    refine ⟨C, isTightClosedWalk_iff.mpr ⟨by cases C <;> simp at hl ⊢,
      (LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le _).mpr
        ⟨hred, Or.inr ⟨?_, hsnd ▸ hpen.symm⟩⟩⟩⟩
    cases C with
    | nil => simp at hl
    | cons hadj C' =>
      cases C' with | nil => exact (G.ne_of_adj hadj rfl).elim | cons _ _ => simp [length_mapWalk]

private lemma tightDartPath_of_walk_tail {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}
    {α : toLoopHom G H} :
    ∀ {a x b : V} (hadj : G.Adj a x) (W : G.Walk x b),
      (mapWalk α (.cons hadj W)).IsReduced →
      ∀ {e_end : V × V}, b = e_end.1 → G.Adj e_end.1 e_end.2 →
      (mapWalk α (.cons hadj W)).penultimate ≠ α e_end.2 →
      TightDartPath G H α (a, x) e_end (W.length + 1)
  | _, _, _, hadj, .nil, _, _, hb, hadj_end, hseam => by
    rw [LoopGraph.Walk.penultimate, mapWalk_cons, mapWalk_nil, LoopGraph.Walk.reverse_cons,
      LoopGraph.Walk.reverse_nil, LoopGraph.Walk.concat_nil, LoopGraph.Walk.snd_cons] at hseam
    exact (tightDartPath_one_iff α).mpr <| tightDartStep_iff.mpr ⟨hadj, hadj_end, hb, hseam⟩
  | _, _, _, hadj, .cons hadj' W', hr, e_end, hb, hadj_end, hseam => by
    rw [mapWalk_cons, mapWalk_cons, LoopGraph.Walk.isReduced_cons_cons_iff] at hr
    have hr' : (mapWalk α (.cons hadj' W')).IsReduced := by simpa only [mapWalk_cons] using hr.2
    have hpen' : (mapWalk α (.cons hadj' W')).penultimate ≠ α e_end.2 := by
      have hpen_eq : (mapWalk α (.cons hadj (.cons hadj' W'))).penultimate =
          (mapWalk α (.cons hadj' W')).penultimate := by
        rw [mapWalk_cons, show LoopGraph.Walk.cons (mapSimpleAdj α hadj)
            (mapWalk α (.cons hadj' W')) = (LoopGraph.Walk.cons (mapSimpleAdj α hadj) .nil).append
            (mapWalk α (.cons hadj' W')) from rfl]
        exact LoopGraph.Walk.penultimate_append_of_not_nil _ (by simp [mapWalk_cons])
      exact hpen_eq ▸ hseam
    exact .step (tightDartStep_iff.mpr ⟨hadj, hadj', rfl, hr.1⟩)
      (tightDartPath_of_walk_tail hadj' W' hr' hb hadj_end hpen')

private lemma tightClosedWalk_at_root_dart {V W : Type*} [Fintype V] {G : SimpleGraph V}
    {H : LoopGraph W} {α : toLoopHom G H} {v : V} {C : G.Walk v v}
    (hC : IsTightClosedWalk G H α v C) :
    ∃ (w : V) (k : ℕ), 1 ≤ k ∧ k ≤ Fintype.card V * Fintype.card V ∧
      TightDartPath G H α (v, w) (v, w) k := by
  rw [isTightClosedWalk_iff] at hC
  cases C with | nil => exact (hC.1 .nil).elim | @cons _ w _ hadj C₁ =>
    have hcr := (LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le _).mp hC.2
    rcases hcr.2 with hnil | ⟨_, hne⟩
    · simp [mapWalk_cons] at hnil
    · have hpen : (mapWalk α (.cons hadj C₁)).penultimate ≠ α w := by
        simpa [mapWalk_cons] using hne.symm
      have hp := tightDartPath_of_walk_tail hadj C₁ hcr.1 (e_end := (v, w)) rfl hadj hpen
      obtain ⟨k', hk1, hkb, hp'⟩ := tightDartPath_bounded_endpoints _ _ _ (by simp) hp
      exact ⟨w, k', hk1, hkb, hp'⟩

theorem hasTightClosedWalkInCompBool_eq_true_iff (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha) (q : Fin I.graph.1) :
    hasTightClosedWalkInCompBool I q.1 = true ↔
      ∃ (u : CompVertex I.graph.2 q) (C : (compSubgraph I.graph.2 q).Walk u u),
        IsTightClosedWalk (compSubgraph I.graph.2 q) I.target.2
          (restrictHom hα.toLoopHom q) u C := by
  classical
  let n := I.graph.1
  constructor
  · intro h
    simp only [hasTightClosedWalkInCompBool, List.any_eq_true, List.mem_range,
      Bool.and_eq_true] at h
    obtain ⟨e, he_lt, hvis, hmat⟩ := h
    have hmat' := (getD_nonEmptyReachMat_eq_true_iff _ _ I he_lt he_lt).mp hmat
    obtain ⟨d, hd1, _, hed⟩ := hmat'
    have hu_lt : e / n < n := Nat.div_lt_of_lt_mul he_lt
    have hrq : I.graph.2.Reachable q ⟨e / n, hu_lt⟩ :=
      (bfsVisited_eq_true_iff_reachable I q ⟨e / n, hu_lt⟩).mp hvis
    obtain ⟨_, _, _, _, hpath⟩ :=
      edgeWalk_dartEdgeBool_to_tightDartPath I hα q hd1 he_lt he_lt hrq hed
    obtain ⟨_, _, _, hlpath⟩ := lift_tightDartPath_to_comp q hpath hd1 hrq
    exact (exists_isTightClosedWalk_iff_exists_tightDart_cycle _).mpr ⟨_, d, hd1, hlpath⟩
  · rintro ⟨u, C, hC⟩
    obtain ⟨⟨u₁, u₂⟩, k, hk1, hk_bnd, hpath⟩ :=
      (exists_isTightClosedWalk_iff_bounded _).mp ⟨u, C, hC⟩
    have hu12 : u₁.1.1 * n + u₂.1.1 < n * n := add_mul_lt_mul u₁.1.2 u₂.1.2
    have hcard : Fintype.card (CompVertex I.graph.2 q) ≤ n := by
      simpa using Fintype.card_subtype_le (fun v : Fin n ↦ I.graph.2.Reachable q v)
    have hkb : k ≤ n * n := hk_bnd.trans (Nat.mul_le_mul hcard hcard)
    have hw := dartEdgeBool_of_tightDartPath I q hpath
    have hmat := (getD_nonEmptyReachMat_eq_true_iff
      (fun p : HomReconfInstance × (ℕ × ℕ) ↦ dartEdgeBool p.1 p.2.1 p.2.2)
      (fun J ↦ J.graph.1 * J.graph.1) I hu12 hu12).mpr ⟨k, hk1, hkb, hw⟩
    have hvis := (bfsVisited_eq_true_iff_reachable I q u₁.1).mpr u₁.2
    rw [← mul_add_div_eq u₂.1.2 (u := u₁.1.1)] at hvis
    simp only [hasTightClosedWalkInCompBool, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    exact ⟨u₁.1.1 * n + u₂.1.1, hu12, hvis, hmat⟩

private lemma exists_tightClosedWalk_of_eq {I : HomReconfInstance}
    {hα : IsHomColoring I.graph.2 I.target.2 I.alpha} {q : Fin I.graph.1}
    {u₁ u₂ : CompVertex I.graph.2 q} (heq : u₁ = u₂)
    (hex : ∃ C : (compSubgraph I.graph.2 q).Walk u₁ u₁,
      IsTightClosedWalk (compSubgraph I.graph.2 q) I.target.2 (restrictHom hα.toLoopHom q) u₁ C) :
    ∃ C : (compSubgraph I.graph.2 q).Walk u₂ u₂,
      IsTightClosedWalk (compSubgraph I.graph.2 q) I.target.2
        (restrictHom hα.toLoopHom q) u₂ C := by
  subst heq; exact hex

theorem onTightCycleBool_spec (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha) (q : Fin I.graph.1) :
    (∀ (u : CompVertex I.graph.2 q) (C : (compSubgraph I.graph.2 q).Walk u u),
        IsTightClosedWalk (compSubgraph I.graph.2 q) I.target.2 (restrictHom hα.toLoopHom q) u C →
        ∀ v ∈ C.support, onTightCycleBool I q.1 v.1.1 = true) ∧
      (∀ v : ℕ, onTightCycleBool I q.1 v = true → ∃ (hv : v < I.graph.1)
        (hr : I.graph.2.Reachable q ⟨v, hv⟩)
        (C : (compSubgraph I.graph.2 q).Walk ⟨⟨v, hv⟩, hr⟩ ⟨⟨v, hv⟩, hr⟩),
        IsTightClosedWalk (compSubgraph I.graph.2 q) I.target.2 (restrictHom hα.toLoopHom q)
          ⟨⟨v, hv⟩, hr⟩ C) := by
  classical
  let n := I.graph.1; constructor
  · intro u C hC v hv
    obtain ⟨C', hC'⟩ := rotate_isTightClosedWalk hC hv
    obtain ⟨w, k, hk1, hk_bnd, hp⟩ := tightClosedWalk_at_root_dart hC'
    have hcard : Fintype.card (CompVertex I.graph.2 q) ≤ n := by
      simpa using Fintype.card_subtype_le (fun x : Fin n ↦ I.graph.2.Reachable q x)
    have he_lt := add_mul_lt_mul v.1.2 w.1.2
    have hmat := (getD_nonEmptyReachMat_eq_true_iff
      (fun p : HomReconfInstance × (ℕ × ℕ) ↦ dartEdgeBool p.1 p.2.1 p.2.2)
      (fun J ↦ J.graph.1 * J.graph.1) I he_lt he_lt).mpr
      ⟨k, hk1, hk_bnd.trans (Nat.mul_le_mul hcard hcard), dartEdgeBool_of_tightDartPath I q hp⟩
    simp only [onTightCycleBool, Bool.and_eq_true, List.any_eq_true, List.mem_range]
    exact ⟨(bfsVisited_eq_true_iff_reachable I q v.1).mpr v.2, w.1.1, w.1.2, hmat⟩
  · intro v hon
    simp only [onTightCycleBool, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hon
    obtain ⟨hvis, w, hw, hmat⟩ := hon
    have hv : v < n := by
      by_contra hge
      have hspec := bfsParentTable_spec
        (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ adjBool p.1.1 p.2.1 p.2.2)
        (fun p ↦ p.1.graph.1) Prod.snd (I, q.1)
      dsimp only at hspec; rw [← bfsTableOfInstance_def] at hspec
      have hlen_t : (bfsTableOfInstance I q.1).length = n * (n + 1) := hspec.1
      have hge_l : (bfsTableOfInstance I q.1).length ≤ v * (n + 1) + n := by
        rw [hlen_t]; have hvn : n ≤ v := Nat.le_of_not_lt hge
        have := Nat.mul_le_mul_right (n + 1) hvn; omega
      have hfal : bfsVisited (bfsTableOfInstance I q.1) n v = false :=
        bfsVisited_eq_false_of_le hge_l
      rw [hvis] at hfal; cases hfal
    have hr := (bfsVisited_eq_true_iff_reachable I q ⟨v, hv⟩).mp hvis
    have he_lt := add_mul_lt_mul hv hw
    obtain ⟨d, hd1, _, hed⟩ := (getD_nonEmptyReachMat_eq_true_iff _ _ I he_lt he_lt).mp hmat
    have hr_div : I.graph.2.Reachable q ⟨(v * n + w) / n, Nat.div_lt_of_lt_mul he_lt⟩ := by
      have hdiv_eq : (⟨(v * n + w) / n, Nat.div_lt_of_lt_mul he_lt⟩ : Fin n) = ⟨v, hv⟩ :=
        Fin.ext (mul_add_div_eq hw)
      rw [hdiv_eq]; exact hr
    obtain ⟨_, _, _, _, hpath⟩ :=
      edgeWalk_dartEdgeBool_to_tightDartPath I hα q hd1 he_lt he_lt hr_div hed
    obtain ⟨_, _, _, hlpath⟩ := lift_tightDartPath_to_comp q hpath hd1 hr_div
    have hdiv_eq : (v * n + w) / n = v := mul_add_div_eq hw
    have hc_eq : (⟨⟨(v * n + w) / n, Nat.div_lt_of_lt_mul he_lt⟩, hr_div⟩ :
        CompVertex I.graph.2 q) = ⟨⟨v, hv⟩, hr⟩ := Subtype.ext (Fin.ext hdiv_eq)
    exact ⟨hv, hr, exists_tightClosedWalk_of_eq hc_eq
      (tightClosedWalk_at_of_dart_cycle hd1 hlpath)⟩

/-- First vertex on an `α`-tight closed walk in `q`'s component (`I.graph.1` if none). -/
noncomputable def firstTightVertex (I : HomReconfInstance) (q : ℕ) : ℕ :=
  firstTrueIdx (fun p ↦ p.1.graph.1) (fun r ↦ onTightCycleBool r.1.1 r.1.2 r.2) (I, q)

theorem firstTightVertex_def (I : HomReconfInstance) (q : ℕ) :
    firstTightVertex I q =
      firstTrueIdx (fun p ↦ p.1.graph.1) (fun r ↦ onTightCycleBool r.1.1 r.1.2 r.2) (I, q) := by
  rfl

/-- Unique candidate reduced `(I.target.1 + 1)`-bit walk pinned by `firstTightVertex I q`. -/
noncomputable def tightWalkCandidateBits (I : HomReconfInstance) (q : ℕ) : List Bool :=
  let u := firstTightVertex I q; let nH := I.target.1
  hWalkReduceBits nH (hWalkConcatBits nH (bfsTreeWalkAlphaBits I q u)
    (hWalkRevBits nH (bfsTreeWalkBetaBits I q u)))

theorem tightWalkCandidateBits_def (I : HomReconfInstance) (q : ℕ) :
    tightWalkCandidateBits I q =
      hWalkReduceBits I.target.1 (hWalkConcatBits I.target.1
        (bfsTreeWalkAlphaBits I q (firstTightVertex I q))
        (hWalkRevBits I.target.1 (bfsTreeWalkBetaBits I q (firstTightVertex I q)))) := by
  rfl
theorem computableInPolyTime_firstTightVertex : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) unaryUnit (fun p ↦ firstTightVertex p.1 p.2) :=
  computableInPolyTime_firstTrueIdx (pfst.comp computableInPolyTime_vertexCount)
    computableInPolyTime_onTightCycleBool
theorem computableInPolyTime_tightWalkCandidateBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id (fun p ↦ tightWalkCandidateBits p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hnH : CP enc UU (fun p ↦ p.1.target.1) := pfst.comp computableInPolyTime_targetCount
  have hu := computableInPolyTime_firstTightVertex
  have hwa := (pfst.prodMk (psnd.prodMk hu)).comp computableInPolyTime_bfsTreeWalkAlphaBits
  have hwb := (hnH.prodMk ((pfst.prodMk (psnd.prodMk hu)).comp
    computableInPolyTime_bfsTreeWalkBetaBits)).comp computableInPolyTime_hWalkRevBits
  exact ((hnH.prodMk ((hnH.prodMk (hwa.prodMk hwb)).comp computableInPolyTime_hWalkConcatBits)).comp
    computableInPolyTime_hWalkReduceBits).of_eq fun _ ↦ rfl
end TightClosedWalkCheck

section Lemma53TightWalkAlg
/-- Delimited `(nG + 1)`-bit one-hot encoding of a source graph vertex `v : Fin nG`. -/
def encodeGVertex (nG : ℕ) (v : Fin nG) : List Bool := encodeOneHotVertex nG v.1

@[simp] theorem length_encodeGVertex (nG : ℕ) (v : Fin nG) :
    (encodeGVertex nG v).length = nG + 1 := length_encodeOneHotVertex nG v.1

theorem encodeGVertex_injective (nG : ℕ) : Function.Injective (encodeGVertex nG) := by
  intro u v h
  rw [encodeGVertex, encodeGVertex, encodeOneHotVertex_eq, encodeOneHotVertex_eq] at h
  exact encodeHVertex_injective nG h

/-- Canonical `(nG + 1)`-bit walk encoding of a walk `W : G.Walk u v` in a finite simple graph. -/
def encodeGWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {u v : Fin nG} (W : G.Walk u v) : List Bool :=
  W.support.flatMap (encodeGVertex nG)

@[simp] theorem encodeGWalk_nil {nG : ℕ} {G : SimpleGraph (Fin nG)} (u : Fin nG) :
    encodeGWalk (.nil : G.Walk u u) = encodeGVertex nG u := by
  simp [encodeGWalk]

@[simp] theorem encodeGWalk_cons {nG : ℕ} {G : SimpleGraph (Fin nG)} {u v w : Fin nG}
    (h : G.Adj u v) (p : G.Walk v w) :
    encodeGWalk (.cons h p) = encodeGVertex nG u ++ encodeGWalk p := by
  simp [encodeGWalk]

@[simp] theorem length_encodeGWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {u v : Fin nG}
    (W : G.Walk u v) : (encodeGWalk W).length = (W.length + 1) * (nG + 1) := by
  induction W with
  | nil => simp
  | cons _ _ ih =>
    rw [encodeGWalk_cons, List.length_append, length_encodeGVertex, ih,
      SimpleGraph.Walk.length_cons]
    simp only [Nat.add_mul, Nat.one_mul]; omega

theorem encodeGWalk_ne_nil {nG : ℕ} {G : SimpleGraph (Fin nG)} {u v : Fin nG} (W : G.Walk u v) :
    encodeGWalk W ≠ [] := fun h ↦ by
  have := congrArg List.length h
  rw [length_encodeGWalk, List.length_nil] at this
  exact Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) this

/-- `encodeGWalk` uniquely determines endpoints and walk `W : G.Walk u v`. -/
theorem encodeGWalk_injective {nG : ℕ} {G : SimpleGraph (Fin nG)} :
    Function.Injective (fun p : Σ u v : Fin nG, G.Walk u v ↦ encodeGWalk p.2.2) := by
  rintro ⟨u₁, v₁, W₁⟩ ⟨u₂, v₂, W₂⟩ h
  induction W₁ generalizing u₂ v₂ with
  | nil =>
    cases W₂ with
    | nil =>
      simp only [encodeGWalk_nil] at h
      obtain rfl := encodeGVertex_injective nG h; rfl
    | cons _ _ =>
      have hl := congrArg List.length h
      simp only [length_encodeGWalk, SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons]
        at hl
      have := Nat.mul_right_cancel (Nat.succ_pos nG) hl; omega
  | @cons a₁ b₁ c₁ h₁ p₁ ih =>
    cases W₂ with
    | nil =>
      have hl := congrArg List.length h
      simp only [length_encodeGWalk, SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_cons]
        at hl
      have := Nat.mul_right_cancel (Nat.succ_pos nG) hl; omega
    | cons h₂ p₂ =>
      simp only [encodeGWalk_cons] at h
      have hhd : encodeGVertex nG a₁ = encodeGVertex nG u₂ := by
        have ht := congrArg (List.take (nG + 1)) h
        simpa [List.take_left', length_encodeGVertex] using ht
      have htl : encodeGWalk p₁ = encodeGWalk p₂ := by
        have hd := congrArg (List.drop (nG + 1)) h
        simpa [List.drop_left', length_encodeGVertex] using hd
      obtain rfl := encodeGVertex_injective nG hhd
      have ih_eq := ih _ _ _ htl
      cases ih_eq; rfl

/-- BFS parent table on the dart digraph `dartEdgeBool I` rooted at dart `src < nG * nG`. -/
noncomputable def dartBfsTable (I : HomReconfInstance) (src : ℕ) : List Bool :=
  bfsParentTable (fun p : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ dartEdgeBool p.1.1 p.2.1 p.2.2)
    (fun p ↦ p.1.graph.1 * p.1.graph.1) Prod.snd (I, src)

theorem computableInPolyTime_dartBfsTable : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id (fun p ↦ dartBfsTable p.1 p.2) :=
  (computableInPolyTime_bfsParentTable
    (pmul (pfst.comp computableInPolyTime_vertexCount)
      (pfst.comp computableInPolyTime_vertexCount))
    (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_dartEdgeBool) psnd).of_eq
    fun _ ↦ rfl

/-- Smallest encoded dart pair `p = e₀ * N + e₁ < N * N` (`N = nG * nG`) with a directed edge
`e₀ → e₁` and a directed path `e₁ →* e₀` in the dart digraph. -/
noncomputable def tightWalkFirstPair (I : HomReconfInstance) : ℕ :=
  firstTrueIdx (fun J ↦ (J.graph.1 * J.graph.1) * (J.graph.1 * J.graph.1))
    (fun r ↦
      let N := r.1.graph.1 * r.1.graph.1; let e₀ := r.2 / N; let e₁ := r.2 % N
      dartEdgeBool r.1 e₀ e₁ && bfsVisited (dartBfsTable r.1 e₁) N e₀) I

theorem computableInPolyTime_tightWalkFirstPair :
    ComputableInPolyTime encodeHomReconf unaryUnit tightWalkFirstPair := by
  let enc := EP encodeHomReconf UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hn := hI.comp computableInPolyTime_vertexCount
  have hN := pmul hn hn
  have he₀ := pdiv psnd hN; have he₁ := pmod psnd hN
  have hedge := (hI.prodMk (he₀.prodMk he₁)).comp computableInPolyTime_dartEdgeBool
  have hvis := (((hI.prodMk he₁).comp computableInPolyTime_dartBfsTable).prodMk
    (hN.prodMk he₀)).comp computableInPolyTime_bfsVisited
  have hn0 := computableInPolyTime_vertexCount
  have hN0 := pmul hn0 hn0
  exact (computableInPolyTime_firstTrueIdx (pmul hN0 hN0) (hedge.and hvis)).of_eq fun _ ↦ rfl

/-- **Lemma 5.3 (`lem:tightAlgo`) uniform polynomial-time algorithm**: given `(H, G, α)` as a
`TightWalkInstance`, outputs `encodeGWalk C` for a certified `α`-tight closed walk `C` in `G`, or
`[]` if `G` contains no `α`-tight closed walk. -/
noncomputable def tightWalkAlg (J : TightWalkInstance) : List Bool :=
  let I := J.toHomReconfInstance
  let n := I.graph.1; let N := n * n; let p := tightWalkFirstPair I
  if decide (p < N * N) then
    let e₀ := p / N; let e₁ := p % N; let tbl := dartBfsTable I e₁
    let d := bfsDist tbl N e₁ e₀
    ((List.range (d + 1)).flatMap fun i ↦
        encodeOneHotVertex n (bfsAncestor tbl N e₁ e₀ (d - i) / n)) ++
      encodeOneHotVertex n (e₁ / n)
  else []

theorem computableInPolyTime_tightWalkAlg :
    ComputableInPolyTime encodeTightWalkInstance id tightWalkAlg := by
  let enc := encodeHomReconf; let encI := EP enc UU
  have hI : CP enc encodeHomReconf id := computableInPolyTime_id enc
  have hn := computableInPolyTime_vertexCount
  have hN := pmul hn hn
  have hNN := pmul hN hN
  have hp := computableInPolyTime_tightWalkFirstPair
  have he₀ := pdiv hp hN; have he₁ := pmod hp hN
  have htbl := (hI.prodMk he₁).comp computableInPolyTime_dartBfsTable
  have hd := ((htbl.prodMk (hN.prodMk he₁)).prodMk he₀).comp computableInPolyTime_bfsDist
  have hanc : CP encI UU (fun r ↦
      bfsAncestor (dartBfsTable r.1 (tightWalkFirstPair r.1 % (r.1.graph.1 * r.1.graph.1)))
        (r.1.graph.1 * r.1.graph.1) (tightWalkFirstPair r.1 % (r.1.graph.1 * r.1.graph.1))
        (tightWalkFirstPair r.1 / (r.1.graph.1 * r.1.graph.1))
        (bfsDist (dartBfsTable r.1 (tightWalkFirstPair r.1 % (r.1.graph.1 * r.1.graph.1)))
          (r.1.graph.1 * r.1.graph.1) (tightWalkFirstPair r.1 % (r.1.graph.1 * r.1.graph.1))
          (tightWalkFirstPair r.1 / (r.1.graph.1 * r.1.graph.1)) - r.2)) :=
    ((((pfst.comp htbl).prodMk ((pfst.comp hN).prodMk (pfst.comp he₁))).prodMk
      ((pfst.comp he₀).prodMk (psub (pfst.comp hd) psnd))).comp computableInPolyTime_bfsAncestor)
  have hwalk := papp
    ((padd hd (pconst 1)).build_flatMap_bool
      (((pfst.comp hn).prodMk (pdiv hanc (pfst.comp hn))).comp
        computableInPolyTime_encodeOneHotVertex))
    ((hn.prodMk (pdiv he₁ hn)).comp computableInPolyTime_encodeOneHotVertex)
  have hmain : CP encodeHomReconf LB (fun I ↦
      let n := I.graph.1; let N := n * n; let p := tightWalkFirstPair I
      if decide (p < N * N) then
        let e₀ := p / N; let e₁ := p % N; let tbl := dartBfsTable I e₁
        let d := bfsDist tbl N e₁ e₀
        ((List.range (d + 1)).flatMap fun i ↦
            encodeOneHotVertex n (bfsAncestor tbl N e₁ e₀ (d - i) / n)) ++
          encodeOneHotVertex n (e₁ / n)
      else []) :=
    ((plt hp hNN).ite hwalk (pconst [])).of_eq fun _ ↦ rfl
  exact (computableInPolyTime_toHomReconfInstance.comp hmain).of_eq fun _ ↦ rfl

private lemma tightWalk_of_dart_seq {nG : ℕ} {W : Type*} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph W} (α : toLoopHom G H) (f : ℕ → Fin nG × Fin nG) :
    ∀ (k a : ℕ), (∀ i < k + 1, TightDartStep G H α (f (a + i)) (f (a + i + 1))) →
      ∃ P : G.Walk (f a).1 (f (a + (k + 1))).1,
        P.length = k + 1 ∧ (mapWalk α P).IsReduced ∧
        (mapWalk α P).snd = α (f a).2 ∧
        (mapWalk α P).penultimate ≠ α (f (a + (k + 1))).2 ∧
        encodeGWalk P =
          ((List.range (k + 1)).flatMap fun i ↦ encodeOneHotVertex nG (f (a + i)).1.1) ++
            encodeOneHotVertex nG (f (a + (k + 1))).1.1
  | 0, a, hstep => by
    have h0 := tightDartStep_iff.mp (by simpa using hstep 0 (Nat.succ_pos 0))
    rcases h0 with ⟨h1, _, heq, hne⟩
    refine ⟨.cons (heq ▸ h1) .nil, rfl, ?_, by simp [mapWalk_cons, heq], by simpa using hne, ?_⟩
    · rw [mapWalk_cons, mapWalk_nil]; exact LoopGraph.Walk.isReduced_cons_nil _
    · rw [encodeGWalk_cons, encodeGWalk_nil, encodeGVertex, encodeGVertex]
      simp
  | k + 1, a, hstep => by
    have h0 := tightDartStep_iff.mp (by simpa using hstep 0 (Nat.succ_pos _))
    rcases h0 with ⟨h1, _, heq, hne⟩
    obtain ⟨P', hl', hr', hsnd', hpen', henc'⟩ :=
      tightWalk_of_dart_seq α f k (a + 1) fun i hi ↦ by
        have h := hstep (i + 1) (Nat.succ_lt_succ hi)
        rwa [show a + (i + 1) = a + 1 + i by omega] at h
    obtain ⟨y, hadj', P'', rfl⟩ := walk_of_len_succ_tight P' hl'
    have hgoal : a + 1 + (k + 1) = a + (k + 2) := by omega
    let P : G.Walk (f a).1 (f (a + (k + 2))).1 :=
      (SimpleGraph.Walk.cons (heq ▸ h1) (.cons hadj' P'')).copy rfl
        (congrArg (fun m ↦ (f m).1) hgoal)
    have hcopy_map : ∀ {u v v' : Fin nG} (q : G.Walk u v) (hv : v = v'),
        ((mapWalk α (q.copy rfl hv)).IsReduced ↔ (mapWalk α q).IsReduced) ∧
        (mapWalk α (q.copy rfl hv)).snd = (mapWalk α q).snd ∧
        (mapWalk α (q.copy rfl hv)).penultimate = (mapWalk α q).penultimate ∧
        encodeGWalk (q.copy rfl hv) = encodeGWalk q := fun q hv ↦ by
      cases hv; exact ⟨Iff.rfl, rfl, rfl, rfl⟩
    have hcm := hcopy_map (.cons (heq ▸ h1) (.cons hadj' P'')) (congrArg (fun m ↦ (f m).1) hgoal)
    refine ⟨P, by
        dsimp only [P]; rw [SimpleGraph.Walk.length_copy]; simpa using congrArg Nat.succ hl',
      hcm.1.mpr ?_, hcm.2.1.trans (by simp [mapWalk_cons, heq]),
      by rw [hcm.2.2.1]; simpa [mapWalk_cons, hgoal] using hpen', ?_⟩
    · rw [mapWalk_cons, mapWalk_cons, LoopGraph.Walk.isReduced_cons_cons_iff]
      simp only [mapWalk_cons, LoopGraph.Walk.snd_cons] at hsnd' hr' ⊢
      exact ⟨hsnd'.symm ▸ hne, hr'⟩
    · rw [hcm.2.2.2, encodeGWalk_cons, henc', encodeGVertex, ← List.append_assoc]
      symm
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero]
      congr 1
      · congr 1; refine List.flatMap_congr fun i _ ↦ ?_
        simp only [show a + (i + 1) = a + 1 + i by omega]
      · rw [show a + (k + 1 + 1) = a + 1 + (k + 1) by omega]

private lemma two_le_length_of_ne_nil_closed {V : Type*} {G : SimpleGraph V} {u : V}
    (C : G.Walk u u) (h : C ≠ .nil) : 2 ≤ C.length := by
  cases C with
  | nil => exact (h rfl).elim
  | cons hadj C' =>
    cases C' with
    | nil => exact (G.ne_of_adj hadj rfl).elim
    | cons _ _ => simp

/-- **Lemma 5.3 (`lem:tightAlgo`) full correctness specification**: given any `TightWalkInstance`
`J = (H, G, α)` where `α` is an `H`-coloring of `G`, `tightWalkAlg J` is nonempty iff `G` admits
an `α`-tight closed walk, and whenever nonempty, `tightWalkAlg J = encodeGWalk C` for a certified
`α`-tight closed walk `C` in `G`. -/
theorem tightWalkAlg_spec (J : TightWalkInstance)
    (hα : IsHomColoring J.graph.2 J.target.2 J.alpha) :
    ((∃ (u : Fin J.graph.1) (C : J.graph.2.Walk u u),
        IsTightClosedWalk J.graph.2 J.target.2 hα.toLoopHom u C) ↔
      tightWalkAlg J ≠ []) ∧
    (tightWalkAlg J ≠ [] →
      ∃ (u : Fin J.graph.1) (C : J.graph.2.Walk u u),
        IsTightClosedWalk J.graph.2 J.target.2 hα.toLoopHom u C ∧
        tightWalkAlg J = encodeGWalk C) := by
  classical
  let I := J.toHomReconfInstance
  let n := J.graph.1; let N := n * n
  have hIN : I.graph.1 * I.graph.1 = N := rfl
  let pred : HomReconfInstance × ℕ → Bool := fun r ↦
    let M := r.1.graph.1 * r.1.graph.1; let e₀ := r.2 / M; let e₁ := r.2 % M
    dartEdgeBool r.1 e₀ e₁ && bfsVisited (dartBfsTable r.1 e₁) M e₀
  have hfwd : tightWalkAlg J ≠ [] →
      ∃ (u : Fin J.graph.1) (C : J.graph.2.Walk u u),
        IsTightClosedWalk J.graph.2 J.target.2 hα.toLoopHom u C ∧
        tightWalkAlg J = encodeGWalk C := by
    intro hne
    have hlt : tightWalkFirstPair I < N * N := by
      by_contra hge
      have hf : tightWalkAlg J = [] := by
        dsimp only [tightWalkAlg]; rw [decide_eq_false hge]; rfl
      exact hne hf
    have hex_p : ∃ p < N * N, pred (I, p) = true := by
      by_contra hnone
      have heq := (firstTrueIdx_eq_bound_iff
        (fun K : HomReconfInstance ↦ (K.graph.1 * K.graph.1) * (K.graph.1 * K.graph.1))
        pred I).mpr fun i hi ↦ Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, hi, ht⟩
      exact Nat.ne_of_lt hlt heq
    have hsp := firstTrueIdx_spec
      (bound := fun K : HomReconfInstance ↦ (K.graph.1 * K.graph.1) * (K.graph.1 * K.graph.1))
      (P := pred) (x := I) hex_p
    set p := tightWalkFirstPair I
    have hp_lt : p < N * N := hsp.1
    have hp_ok := hsp.2.1; simp only [pred, Bool.and_eq_true] at hp_ok
    let e₀ := p / N; let e₁ := p % N
    have hN_pos : 0 < N := by cases hN0 : N <;> simp_all
    have hn_pos : 0 < n := by cases hn0 : n <;> simp_all [N]
    have he₀_lt : e₀ < N := Nat.div_lt_of_lt_mul hp_lt
    have he₁_lt : e₁ < N := Nat.mod_lt p hN_pos
    have hstep01 : dartEdgeBool I e₀ e₁ = true := hp_ok.1
    have hvis10 : bfsVisited (dartBfsTable I e₁) N e₀ = true := hp_ok.2
    have hbfs := bfsParentTable_spec
      (fun r : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ dartEdgeBool r.1.1 r.2.1 r.2.2)
      (fun r ↦ r.1.graph.1 * r.1.graph.1) Prod.snd (I, e₁)
    dsimp only at hbfs
    have hex_d : ∃ d : ℕ, EdgeWalk (fun a b ↦ dartEdgeBool I a b) N e₁ e₀ d := by
      obtain ⟨d, _, hw⟩ := (hbfs.2.1 e₀ he₀_lt).mp hvis10; exact ⟨d, hw⟩
    let d := Nat.find hex_d
    have hd_w : EdgeWalk (fun a b ↦ dartEdgeBool I a b) N e₁ e₀ d := Nat.find_spec hex_d
    have hd_min : ∀ d', EdgeWalk (fun a b ↦ dartEdgeBool I a b) N e₁ e₀ d' → d ≤ d' :=
      fun d' hw' ↦ Nat.find_min' hex_d hw'
    obtain ⟨hd_lt, hne_it, heq_it, hlt_it, hedge_it⟩ := bfsDist_exact_and_path
      (fun r : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ dartEdgeBool r.1.1 r.2.1 r.2.2)
      (fun r ↦ r.1.graph.1 * r.1.graph.1) Prod.snd (I, e₁) e₁ rfl he₁_lt d e₀ he₀_lt hvis10
      ⟨d, le_rfl, hd_w⟩ hd_min
    have htbl_eq : bfsParentTable
        (fun r : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ dartEdgeBool r.1.1 r.2.1 r.2.2)
        (fun r ↦ r.1.graph.1 * r.1.graph.1) Prod.snd (I, e₁) = dartBfsTable I e₁ := rfl
    dsimp only at hd_lt hne_it heq_it hlt_it hedge_it
    rw [hIN] at hd_lt
    rw [htbl_eq, hIN] at hne_it heq_it hlt_it hedge_it
    have hdist : bfsDist (dartBfsTable I e₁) N e₁ e₀ = d := bfsDist_eq_of_iter hd_lt hne_it heq_it
    let tbl := dartBfsTable I e₁
    let f : ℕ → Fin n × Fin n := fun i ↦
      if hi : i ≤ d then
        let code := bfsIterParent tbl N e₁ e₀ (d - i)
        have hc : code < n * n := hlt_it (d - i) (by omega)
        (⟨code / n, Nat.div_lt_of_lt_mul hc⟩, ⟨code % n, Nat.mod_lt _ hn_pos⟩)
      else (⟨e₁ / n, Nat.div_lt_of_lt_mul he₁_lt⟩, ⟨e₁ % n, Nat.mod_lt _ hn_pos⟩)
    have hf0 : f 0 = (⟨e₁ / n, Nat.div_lt_of_lt_mul he₁_lt⟩,
        ⟨e₁ % n, Nat.mod_lt _ hn_pos⟩) := by
      apply Prod.ext <;> apply Fin.ext <;>
        simp only [f, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, tbl, heq_it d le_rfl]
    have hfd1 : f (d + 1) = f 0 := by
      rw [hf0]; simp only [f, show ¬ d + 1 ≤ d by omega, ↓reduceDIte]
    have hf_step : ∀ i < d + 1, TightDartStep J.graph.2 J.target.2 hα.toLoopHom
        (f (0 + i)) (f (0 + i + 1)) := fun i hi ↦ by
      simp only [Nat.zero_add]
      by_cases hid : i < d
      · have h1 : i ≤ d := Nat.le_of_lt hid
        have h2 : i + 1 ≤ d := hid
        simp only [f, h1, h2, ↓reduceDIte]
        have hc1 : bfsIterParent tbl N e₁ e₀ (d - i) < N := hlt_it (d - i) (by omega)
        have hc2 : bfsIterParent tbl N e₁ e₀ (d - (i + 1)) < N := hlt_it (d - (i + 1)) (by omega)
        have hidx : d - i = (d - (i + 1)) + 1 := by omega
        have he := hedge_it (d - (i + 1)) (by omega)
        rw [← hidx] at he
        obtain ⟨_, _, _, _, hs⟩ := (dartEdgeBool_eq_true_iff I hα hc1 hc2).mp he
        exact hs
      · obtain rfl : i = d := by omega
        have h2 : ¬ d + 1 ≤ d := by omega
        simp only [f, le_rfl, h2, ↓reduceDIte, Nat.sub_self, bfsIterParent_zero]
        obtain ⟨_, _, _, _, hs⟩ := (dartEdgeBool_eq_true_iff I hα he₀_lt he₁_lt).mp hstep01
        exact hs
    obtain ⟨P, hP_len, hP_red, hP_snd, hP_pen, hP_enc⟩ :=
      tightWalk_of_dart_seq hα.toLoopHom f d 0 hf_step
    have hfeq : (f (0 + (d + 1))).1 = (f 0).1 := congrArg Prod.fst (by simpa using hfd1)
    let C : J.graph.2.Walk (f 0).1 (f 0).1 := P.copy rfl hfeq
    have hC_copy : ∀ {a b b' : Fin n} (q : J.graph.2.Walk a b) (hb : b = b'),
        (mapWalk hα.toLoopHom (q.copy rfl hb)).IsReduced = (mapWalk hα.toLoopHom q).IsReduced ∧
        (mapWalk hα.toLoopHom (q.copy rfl hb)).snd = (mapWalk hα.toLoopHom q).snd ∧
        (mapWalk hα.toLoopHom (q.copy rfl hb)).penultimate = (mapWalk hα.toLoopHom q).penultimate ∧
        encodeGWalk (q.copy rfl hb) = encodeGWalk q := fun q hb ↦ by
      cases hb; exact ⟨rfl, rfl, rfl, rfl⟩
    have hcc := hC_copy P hfeq
    have hC_len : C.length = d + 1 := by
      dsimp only [C]; rw [SimpleGraph.Walk.length_copy, hP_len]
    have hC_ne : C ≠ .nil := fun hnil ↦ by rw [hnil] at hC_len; simp at hC_len
    have hC_tight : IsTightClosedWalk J.graph.2 J.target.2 hα.toLoopHom (f 0).1 C := by
      have hC_not_nil : ¬C.Nil := by
        have haux : ∀ {u : Fin n} (W : J.graph.2.Walk u u), W ≠ .nil → ¬W.Nil := fun W h ↦ by
          cases W with | nil => exact (h rfl).elim | cons _ _ => simp
        exact haux C hC_ne
      refine isTightClosedWalk_iff.mpr ⟨hC_not_nil,
        (LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le _).mpr
          ⟨hcc.1.symm ▸ hP_red, Or.inr ⟨?_, ?_⟩⟩⟩
      · rw [length_mapWalk]; exact two_le_length_of_ne_nil_closed C hC_ne
      · rw [hcc.2.1, hcc.2.2.1, hP_snd]
        have hpen' : (mapWalk hα.toLoopHom P).penultimate ≠ hα.toLoopHom (f 0).2 := by
          simpa [hfd1] using hP_pen
        exact hpen'.symm
    refine ⟨(f 0).1, C, hC_tight, ?_⟩
    rw [hcc.2.2.2, hP_enc]
    dsimp only [tightWalkAlg]
    rw [decide_eq_true hp_lt, ite_eq_left rfl]
    change ((List.range (bfsDist tbl N e₁ e₀ + 1)).flatMap fun i ↦
        encodeOneHotVertex n (bfsAncestor tbl N e₁ e₀ (bfsDist tbl N e₁ e₀ - i) / n)) ++
      encodeOneHotVertex n (e₁ / n) = _
    rw [hdist]
    congr 1
    · refine List.flatMap_congr fun i hi ↦ ?_
      have hil : i ≤ d := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      simp only [Nat.zero_add, f, hil, ↓reduceDIte, bfsAncestor_eq]; rfl
    · simp only [Nat.zero_add, hfd1, hf0]; rfl
  refine ⟨⟨?_, fun hne ↦ let ⟨u, C, hC, _⟩ := hfwd hne; ⟨u, C, hC⟩⟩, hfwd⟩
  rintro ⟨u, C, hC⟩
  obtain ⟨e, k, hk1, hk_bnd, hp⟩ :=
    (exists_isTightClosedWalk_iff_bounded hα.toLoopHom).mp ⟨u, C, hC⟩
  rw [Fintype.card_fin] at hk_bnd
  change k ≤ N at hk_bnd
  cases k with
  | zero => omega
  | succ k' =>
    rw [tightDartPath_succ_iff] at hp
    obtain ⟨e', hstep, hrest⟩ := hp
    have he_lt : e.1.1 * n + e.2.1 < N := add_mul_lt_mul e.1.2 e.2.2
    have he'_lt : e'.1.1 * n + e'.2.1 < N := add_mul_lt_mul e'.1.2 e'.2.2
    have h01 : dartEdgeBool I (e.1.1 * n + e.2.1) (e'.1.1 * n + e'.2.1) = true := by
      refine (dartEdgeBool_eq_true_iff I hα he_lt he'_lt).mpr
        ⟨Nat.div_lt_of_lt_mul he_lt, Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.2),
         Nat.div_lt_of_lt_mul he'_lt, Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.2), ?_⟩
      have h1 : (⟨(e.1.1 * n + e.2.1) / n, Nat.div_lt_of_lt_mul he_lt⟩,
          ⟨(e.1.1 * n + e.2.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.2)⟩) = e :=
        Prod.ext (Fin.ext (mul_add_div_eq e.2.2)) (Fin.ext (mul_add_mod_eq e.2.2))
      have h2 : (⟨(e'.1.1 * n + e'.2.1) / n, Nat.div_lt_of_lt_mul he'_lt⟩,
          ⟨(e'.1.1 * n + e'.2.1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.2)⟩) = e' :=
        Prod.ext (Fin.ext (mul_add_div_eq e'.2.2)) (Fin.ext (mul_add_mod_eq e'.2.2))
      change TightDartStep J.graph.2 J.target.2 hα.toLoopHom _ _
      rw [h1, h2]; exact hstep
    have hew : EdgeWalk (fun a b ↦ dartEdgeBool I a b) N
        (e'.1.1 * n + e'.2.1) (e.1.1 * n + e.2.1) k' :=
      dartEdgeBool_of_tightDartPath_full I hrest
    have hbfs := bfsParentTable_spec
      (fun r : (HomReconfInstance × ℕ) × (ℕ × ℕ) ↦ dartEdgeBool r.1.1 r.2.1 r.2.2)
      (fun r ↦ r.1.graph.1 * r.1.graph.1) Prod.snd (I, e'.1.1 * n + e'.2.1)
    dsimp only at hbfs; rw [hIN] at hbfs
    have hvis : bfsVisited (dartBfsTable I (e'.1.1 * n + e'.2.1)) N
        (e.1.1 * n + e.2.1) = true :=
      (hbfs.2.1 _ he_lt).mpr ⟨k', by omega, hew⟩
    let p₀ := (e.1.1 * n + e.2.1) * N + (e'.1.1 * n + e'.2.1)
    have hp₀_lt : p₀ < N * N := add_mul_lt_mul he_lt he'_lt
    have hp₀_ok : pred (I, p₀) = true := by
      dsimp only [pred, p₀]
      rw [hIN, mul_add_div_eq he'_lt, mul_add_mod_eq he'_lt, h01, hvis]; rfl
    have hlt : tightWalkFirstPair I < N * N := (firstTrueIdx_spec
      (bound := fun K : HomReconfInstance ↦ (K.graph.1 * K.graph.1) * (K.graph.1 * K.graph.1))
      (P := pred) (x := I) ⟨p₀, hp₀_lt, hp₀_ok⟩).1
    dsimp only [tightWalkAlg]
    change (if decide (tightWalkFirstPair I < N * N) = true then _ else []) ≠ []
    rw [decide_eq_true hlt, ite_eq_left rfl]
    intro hemp
    have := congrArg List.length hemp
    rw [List.length_append, length_encodeOneHotVertex, List.length_nil] at this
    omega
end Lemma53TightWalkAlg

end Papers.arxiv_1408_2812
end
