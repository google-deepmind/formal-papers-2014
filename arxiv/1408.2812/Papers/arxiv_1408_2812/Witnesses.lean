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

public import Papers.arxiv_1408_2812.HomRecoloring
public import Papers.arxiv_1408_2812.Errata
import Mathlib.Tactic.FinCases

/-!
# Figure Witnesses & Decision-Language Non-Vacuity (`arXiv:1408.2812`)

Witnesses from *Homomorphism reconfiguration via homotopy* (`arXiv:1408.2812` v2) for Figures 1,
6, 7, and 8, plus uniform decision-language non-vacuity on `completeThree`, `k2OneLoop`, and
`pawWithLoop`.

## Main declarations
- Fig 1: `cycleGraph5`, `cycleGraph5_connected`, `cycleGraph5_hasEdge`, `fig1Alpha`, `fig1Beta`,
  `fig1Walk`, `fig1_length_ge_three`, `fig1_witness`.
- Fig 6: `cycleGraph6`, `fig6aColoring`, `fig6aTightCycle`, `fig6a_witness`, `dTenPrimGraph`,
  `fig6bSource`, `fig6bColoring`, `fig6b_no_tightClosedWalk`, `fig6b_isFrozenVertex_iff`.
- Fig 7: `cycleGraph8`, `cycleGraph8_connected`, `cycleGraph8_hasEdge`, `dNineGraph`,
  `dNineGraph_mnp`, `fig7Alpha`, `fig7Beta`, `fig7OddWalk`, `fig7BlueWalk`,
  `fig7_not_reachable`, `fig7_witness`.
- Fig 8: `dTenGraph`, `fig8Source`, `fig8Alpha`, `fig8Beta`, `fig8Lasso`, `fig8RootR`,
  `fig8WalkP`, `fig8_witness`.
- Languages: `completeThreeYesInstance`, `completeThreeNoInstance`,
  `completeThree_language_witness`, `mem_homReconfLanguage_k2OneLoop_iff`,
  `k2OneLoopYesInstance`, `k2OneLoop_language_witness`, `pawWithLoop`,
  `pawWithLoop_language_witness`.

## Source correspondence
`{figureDefs,figHom,figFrozen,figCharacterization,figValid}.tex`.
-/

public section
namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph

/-- Local decidable adjacency instance for `completeThree`. -/
local instance instDecAdjK3 : DecidableRel completeThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
/-- Local decidable adjacency instance for `k2OneLoop`. -/
local instance instDecAdjK2Loop : DecidableRel k2OneLoop.Adj := fun _ _ ↦ instDecidableOr
private abbrev Reconf {V W : Type*} (G : SimpleGraph V) (H : LoopGraph W) :=
  homRecoloringGraph G H
private abbrev sgHom {n m : ℕ} {G : SimpleGraph (Fin n)} {H : LoopGraph (Fin m)}
    (f : Fin n → Fin m) (h : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) : toLoopHom G H :=
  ⟨f, fun {u v} huv ↦ h u v huv⟩
private lemma lg_conn {n : ℕ} {H : LoopGraph (Fin (n + 1))}
    (h : ∀ k : Fin n, ∃ j : Fin (n + 1), j.1 ≤ k.1 ∧ H.Adj j k.succ) : H.Connected :=
  ⟨⟨0⟩, fun u v ↦ let rec go : ∀ m (hm : m < n + 1), H.Reachable 0 ⟨m, hm⟩
    | 0, _ => ⟨.nil⟩ | k + 1, hm => let ⟨j, hj, ha⟩ := h ⟨k, Nat.lt_of_succ_lt_succ hm⟩
      (go j.1 (by dsimp only at hj; omega)).trans ha.reachable
    (go u.1 u.2).symm.trans (go v.1 v.2)⟩
private lemma sg_conn {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h : ∀ k : Fin n, ∃ j : Fin (n + 1), j.1 ≤ k.1 ∧ G.Adj j k.succ) : G.Connected :=
  SimpleGraph.connected_toLoopGraph_iff.mp (lg_conn h)
private lemma mnp_filter {n : ℕ} {H : LoopGraph (Fin n)} [DecidableRel H.Adj]
    (h : ∀ a b : Fin n, a ≠ b →
      ((List.finRange n).filter fun c ↦ decide (H.Adj a c ∧ H.Adj b c)).length ≤ 1) :
    H.HasMonochromaticNeighborhood :=
  hasMonochromaticNeighborhood_iff.mpr fun {a b c d} hab hac hbc had hbd ↦ by
    have hf z (h1 : H.Adj a z) (h2 : H.Adj b z) :
        z ∈ (List.finRange n).filter fun x ↦ decide (H.Adj a x ∧ H.Adj b x) :=
      List.mem_filter.mpr ⟨List.mem_finRange z, by simp [h1, h2]⟩
    rcases hL : (List.finRange n).filter fun x ↦ decide (H.Adj a x ∧ H.Adj b x) with
      _ | ⟨x, _ | _⟩
    · exact absurd (hL ▸ hf c hac hbc) (by simp)
    · exact (List.mem_singleton.mp (hL ▸ hf c hac hbc)).trans
        (List.mem_singleton.mp (hL ▸ hf d had hbd)).symm
    · have := h a b hab; rw [hL] at this; simp at this
private abbrev ChainAdj {α : Type*} (R : α → α → Prop) : α → List α → α → Prop
  | u, [], v => R u v | u, x :: tl, v => R u x ∧ ChainAdj R x tl v
private instance instDecChainAdj {α : Type*} (R : α → α → Prop) [DecidableRel R] :
    ∀ (u : α) (L : List α) (v : α), Decidable (ChainAdj R u L v)
  | u, [], v => inferInstanceAs (Decidable (R u v))
  | u, x :: tl, v => @instDecidableAnd _ _ (inferInstanceAs (Decidable (R u x)))
      (instDecChainAdj R x tl v)
private def buildLW {α : Type*} {H : LoopGraph α} :
    ∀ (u : α) (L : List α) (v : α), ChainAdj H.Adj u L v → H.Walk u v
  | _, [], _, h => .cons h .nil | _, x :: tl, v, h => .cons h.1 (buildLW x tl v h.2)
private def buildSW {α : Type*} {G : SimpleGraph α} :
    ∀ (u : α) (L : List α) (v : α), ChainAdj G.Adj u L v → G.Walk u v
  | _, [], _, h => .cons h .nil | _, x :: tl, v, h => .cons h.1 (buildSW x tl v h.2)
private lemma sup_map_build {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}
    (α : toLoopHom G H) : ∀ (u : V) (L : List V) (v : V) (h : ChainAdj G.Adj u L v),
      (mapWalk α (buildSW u L v h)).support = (u :: L ++ [v]).map α
  | _, [], _, _ => by rw [buildSW, mapWalk_cons, mapWalk_nil]; rfl
  | _, x :: tl, v, h => by
    rw [buildSW, mapWalk_cons, LoopGraph.Walk.support_cons, sup_map_build α x tl v h.2]; rfl
private def updFin {n m : ℕ} (f : Fin n → Fin m) (v : Fin n) (c : Fin m) (u : Fin n) :
    Fin m := if u = v then c else f u
private def validUpds {n m : ℕ} (G : SimpleGraph (Fin n)) (H : LoopGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : (Fin n → Fin m) → List (Fin n × Fin m) → Bool
  | _, [] => true | f, (v, c) :: tl => let f' := updFin f v c; (f v != c) &&
    (List.finRange n).all (fun x ↦ (List.finRange n).all fun y ↦
      !decide (G.Adj x y) || decide (H.Adj (f' x) (f' y))) && validUpds G H f' tl
private lemma not_froz_upds {n m : ℕ} {G : SimpleGraph (Fin n)} {H : LoopGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (α : toLoopHom G H) :
    ∀ (L : List (Fin n × Fin m)) {v : Fin n}, validUpds G H α L = true →
      L.foldl (fun f vc ↦ updFin f vc.1 vc.2) α v ≠ α v → ¬IsFrozenVertex G H α v
  | [], _, _, hne => absurd rfl hne
  | (u, c) :: tl, v, hv, hne => fun hf ↦ by
    simp only [validUpds, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv
    let σ₁ : toLoopHom G H := ⟨updFin α u c, fun {x y} hxy ↦ (hv.1.2 x (List.mem_finRange x) y
      (List.mem_finRange y)).resolve_left (not_not.mpr ((toLoopGraph_adj G x y).mp hxy))⟩
    have hs : (Reconf G H).Adj α σ₁ := homRecoloringGraph_adj_of_ne u
      (by change α u ≠ if u = u then c else α u; rw [ite_eq_left rfl]; exact hv.1.1)
      fun _ hw ↦ (ite_eq_right hw).symm
    by_cases hσv : σ₁ v = α v
    · exact not_froz_upds σ₁ tl hv.2 (hσv ▸ hne) (isFrozenVertex_iff.mpr fun β hr ↦
        (hf.eq (hs.reachable.trans hr)).trans (hf.eq hs.reachable).symm)
    · exact hσv (hf.eq hs.reachable)
private lemma walk_eq_sup {U : Type*} {H : LoopGraph U} :
    ∀ {u v : U} {p q : H.Walk u v}, p.support = q.support → p = q
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ q, h | _, _, .cons _ q, .nil, h => by cases q <;> simp at h
  | _, _, .cons (v := x) h₁ p, .cons (v := y) _ q, h => by
    simp only [LoopGraph.Walk.support_cons, List.cons.injEq, true_and] at h
    have hxy : x = y := by simpa [LoopGraph.Walk.head_support] using congrArg List.head? h
    subst hxy; exact congrArg (LoopGraph.Walk.cons h₁) (walk_eq_sup h)
private lemma sup_append {U : Type*} {H : LoopGraph U} : ∀ {u v w : U} (p : H.Walk u v)
    (q : H.Walk v w), (p.append q).support = p.support.dropLast ++ q.support
  | _, _, _, .nil, _ => rfl | _, _, _, .cons _ p, q => by
    rw [LoopGraph.Walk.cons_append, LoopGraph.Walk.support_cons, LoopGraph.Walk.support_cons,
      List.dropLast_cons_of_ne_nil (by cases p <;> simp), List.cons_append, sup_append p q]
private def redSup {n : ℕ} : List (Fin n) → List (Fin n)
  | [] => [] | [u] => [u] | u :: x :: tl => match redSup (x :: tl) with
    | v :: u' :: r => if u == u' then u' :: r else u :: v :: u' :: r | r => u :: r
private lemma sup_reduce_eq {n : ℕ} {H : LoopGraph (Fin n)} :
    ∀ {u v : Fin n} (p : H.Walk u v), p.reduce.support = redSup p.support
  | _, _, .nil => by rw [LoopGraph.Walk.reduce_nil]; rfl
  | _, _, .cons _ .nil => by rw [LoopGraph.Walk.reduce_cons_nil]; rfl
  | u, _, .cons (v := x) h (.cons h₂ q') => by
    have ih : (LoopGraph.Walk.cons h₂ q').reduce.support = redSup (x :: q'.support) :=
      sup_reduce_eq (.cons h₂ q')
    rw [show (LoopGraph.Walk.cons h (.cons h₂ q')).reduce =
        (LoopGraph.Walk.cons h (LoopGraph.Walk.cons h₂ q').reduce).reduce from
      (LoopGraph.Walk.reduce_append_right (.cons h .nil) (.cons h₂ q')).symm]
    dsimp only [LoopGraph.Walk.support_cons, redSup]; rw [← ih]
    generalize hr_eq : (LoopGraph.Walk.cons h₂ q').reduce = r
    have hr := hr_eq ▸ (LoopGraph.Walk.cons h₂ q').isReduced_reduce
    cases r with | nil => rw [LoopGraph.Walk.reduce_cons_nil]; rfl | @cons _ u' _ h' r' =>
      obtain ⟨tl, htl⟩ : ∃ tl, r'.support = u' :: tl := by cases r' <;> exact ⟨_, rfl⟩
      rw [LoopGraph.Walk.support_cons, htl]; by_cases hu : u = u'
      · subst hu; rw [LoopGraph.Walk.reduce_cons_cancel h r',
          LoopGraph.Walk.reduce_eq_self_of_isReduced (hr.of_append_right (p := .cons h' .nil)),
          htl]; simp
      · rw [LoopGraph.Walk.reduce_cons_of_ne h h' hr hu]; simp [htl, beq_eq_false_iff_ne.mpr hu]
private lemma hom_iff_redSup {n : ℕ} {H : LoopGraph (Fin n)} {u v : Fin n} (p q : H.Walk u v) :
    p.Homotopic q ↔ redSup p.support = redSup q.support := by
  rw [LoopGraph.Walk.homotopic_iff_reduce_eq, ← sup_reduce_eq, ← sup_reduce_eq]
  exact ⟨congrArg LoopGraph.Walk.support, walk_eq_sup⟩
private lemma red_of_redSup {n : ℕ} {H : LoopGraph (Fin n)} {u v : Fin n} {p : H.Walk u v}
    (h : redSup p.support = p.support) : p.IsReduced :=
  walk_eq_sup ((sup_reduce_eq p).trans h) ▸ p.isReduced_reduce
private lemma valid_of_sec {n m : ℕ} {G : SimpleGraph (Fin n)} {H : LoopGraph (Fin m)}
    {α β : toLoopHom G H} {q : Fin n} (w : ∀ v, H.Walk (α v) (β v)) (hw : ∀ v, (w v).IsReduced)
    (hadj : ∀ u v, G.Adj u v →
      redSup ((w u).support.dropLast ++ [β u, β v]) = redSup (α u :: (w v).support)) :
    IsTopologicallyValid G H α β q (ReducedWalk.mk (hw q)) := by
  let T v : ReducedWalk H (α v) (β v) := .mk (hw v)
  have hwalk : ∀ {u v} (W : G.Walk u v),
      (T u).mul (.ofWalk (mapWalk β W)) = (ReducedWalk.ofWalk (mapWalk α W)).mul (T v) := by
    intro u v W; induction W with
    | nil => exact ReducedWalk.ext (by simp [T])
    | @cons u x _ h W' ih =>
      have he : (T u).mul (.ofWalk (mapWalk β (.cons h .nil))) =
          (ReducedWalk.ofWalk (mapWalk α (.cons h .nil))).mul (T x) := by
        rw [← ReducedWalk.ofWalk_walk (T u), ← ReducedWalk.ofWalk_walk (T x),
          ← ReducedWalk.ofWalk_append, ← ReducedWalk.ofWalk_append,
          ReducedWalk.ofWalk_eq_ofWalk_iff, hom_iff_redSup, mapWalk_cons, mapWalk_nil,
          mapWalk_cons, mapWalk_nil]; simpa [sup_append, T] using hadj u x h
      rw [show SimpleGraph.Walk.cons h W' = (SimpleGraph.Walk.cons h .nil).append W' from rfl,
        mapWalk_append, mapWalk_append, ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_append,
        ← ReducedWalk.mul_assoc, he, ReducedWalk.mul_assoc, ih, ← ReducedWalk.mul_assoc]
  exact isTopologicallyValid_iff.mpr fun C ↦ by
    rw [← hwalk C, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]
private lemma core_two_le {U : Type*} {H : LoopGraph U} (hl : H.IsLoopless) {u : U}
    {x : Pi1 H u} (hx : x ≠ 1) : 2 ≤ (x.walk.reducedCore x.isReduced).length :=
  (LoopGraph.Walk.core_length_one_or_two_le hx).resolve_left fun h1 ↦ by
    rcases hcr : x.walk.reducedCore x.isReduced with _ | ⟨h, _ | _⟩ <;> simp [hcr] at h1
    exact hl _ h
private lemma no_tri_prim {U : Type*} {H : LoopGraph U} (hl : H.IsLoopless) {u : U}
    {x : Pi1 H u} (hx : x ≠ 1) (hlen : x.walk.length = 6 ∨ x.walk.length = 9)
    (hno3 : ∀ u₁ u₂, H.Adj u u₁ → H.Adj u₁ u₂ → ¬H.Adj u₂ u) : primitiveRoot x = x := by
  obtain ⟨k, hk, hxk⟩ := exists_pow_primitiveRoot hx; set R := primitiveRoot x
  have hR2 := core_two_le hl (x := R) fun h1 ↦ hx (by rw [hxk, h1, one_pow])
  have hR3 : 3 ≤ (R.walk.reducedCore R.isReduced).length := by
    have := (LoopGraph.Walk.reducedCore_isReducedCore R.isReduced).1.length_ne_two_closed; omega
  have hbad {m : ℕ} (hm : 2 ≤ m) {y} (s : H.Walk u y) (c : H.Walk y y) (hc : 3 ≤ c.length)
      (hw : x.walk = s.append ((c.pow m).append s.reverse)) : False := by
    have hl := congrArg LoopGraph.Walk.length hw
    simp only [LoopGraph.Walk.length_append, LoopGraph.Walk.length_pow,
      LoopGraph.Walk.length_reverse] at hl
    have hm3 : s.length = 0 ∧ c.length = 3 := by
      rcases m with _ | _ | _ | _ | n <;> rcases hlen with h6 | h9 <;> first | omega | nlinarith
    rcases hm3 with ⟨hs, hc3⟩; cases s with | cons _ _ => simp at hs | nil =>
      rcases c with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc0, _ | _⟩⟩⟩ <;> simp at hc3
      exact hno3 _ _ ha hb hc0
  rcases k with _ | _ | k
  · omega
  · simpa using hxk.symm
  · exact (hbad (by omega) _ _ hR3 ((congrArg ReducedWalk.walk hxk).trans
      (LoopGraph.Walk.pow_walk_of_two_le_core hR2 hk))).elim
private lemma no_reconf_of_inv {n m : ℕ} {G : SimpleGraph (Fin n)} {H : LoopGraph (Fin m)}
    (P : (Fin n → Fin m) → Prop) (hP : ∀ {σ τ : toLoopHom G H}, P σ → (Reconf G H).Adj σ τ → P τ)
    {α β : toLoopHom G H} (hα : P α) (hβ : ¬P β) : ¬(Reconf G H).Reachable α β :=
  let rec go : ∀ {σ τ : toLoopHom G H}, (Reconf G H).Walk σ τ → P σ → P τ
    | _, _, .nil, h => h | _, _, .cons hs W, h => go W (hP h hs)
  fun ⟨S⟩ ↦ hβ (go S hα)
private lemma ne_one_of_len {U : Type*} {H : LoopGraph U} {u : U} {x : Pi1 H u} {n : ℕ}
    (hn : x.walk.length = n + 1) : x ≠ 1 := fun h1 ↦ by
  have := (congrArg (fun z : Pi1 H u ↦ z.walk.length) h1).symm.trans hn; simp at this

/-! ### Figure 1 (`figHom.tex`) -/
/-- The `5`-cycle $C_5$ on `Fin 5` (`figHom.tex`, Figure 1). -/
@[expose] def cycleGraph5 : SimpleGraph (Fin 5) :=
  ⟨fun u v ↦ (u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1, ⟨fun _ _ h ↦ h.symm⟩, ⟨by decide⟩⟩
/-- Local decidable adjacency instance for `cycleGraph5`. -/
local instance instDecAdjC5 : DecidableRel cycleGraph5.Adj := fun _ _ ↦ instDecidableOr
/-- `cycleGraph5` is connected. -/
theorem cycleGraph5_connected : cycleGraph5.Connected := sg_conn (by decide)
/-- `cycleGraph5` has an edge `0 — 1`. -/
theorem cycleGraph5_hasEdge : ∃ u v : Fin 5, cycleGraph5.Adj u v := ⟨0, 1, by decide⟩
/-- Initial $K_3$-coloring $\alpha$ of $C_5$ from Figure 1 (`0` is the marked vertex $w_3$). -/
def fig1Alpha : toLoopHom cycleGraph5 completeThree :=
  sgHom (fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1) (by decide)
private def fig1S2 : toLoopHom cycleGraph5 completeThree :=
  sgHom (fun | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1) (by decide)
/-- Target $K_3$-coloring $\beta$ of $C_5$ from Figure 1. -/
def fig1Beta : toLoopHom cycleGraph5 completeThree :=
  sgHom (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1) (by decide)
private lemma f1_3 : (Reconf cycleGraph5 completeThree).Adj fig1S2 fig1Beta :=
  homRecoloringGraph_adj_of_ne 0 (by decide) (by decide)
/-- Explicit `3`-step reconfiguration walk in $\Hom_1(C_5, K_3)$ (`figHom.tex`). -/
def fig1Walk : (homRecoloringGraph cycleGraph5 completeThree).Walk fig1Alpha fig1Beta :=
  let s1 : toLoopHom cycleGraph5 completeThree :=
    sgHom (fun | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 1) (by decide)
  .cons (homRecoloringGraph_adj_of_ne (τ := s1) 2 (by decide) (by decide))
    (.cons (homRecoloringGraph_adj_of_ne (σ := s1) 1 (by decide) (by decide)) (.cons f1_3 .nil))
/-- Every walk from `fig1Alpha` to `fig1Beta` in $\Hom_1(C_5, K_3)$ has length at least `3`. -/
theorem fig1_length_ge_three
    (S : (homRecoloringGraph cycleGraph5 completeThree).Walk fig1Alpha fig1Beta) :
    3 ≤ S.length := by
  have hs := two_mul_length_eq_sum_length_vertexWalk (hmnp := completeThree_witness.2.2)
    (hconn := cycleGraph5_connected) (hedge := cycleGraph5_hasEdge) S
  have h2 : ∀ {a b : Fin 3} (p : completeThree.Walk a b), a ≠ b → Even p.length → 2 ≤ p.length
    | _, _, .nil, h, _ => (h rfl).elim | _, _, .cons _ .nil, _, ⟨_, h⟩ => by simp at h; omega
    | _, _, .cons _ (.cons _ _), _, _ => by simp
  have hw v (h : fig1Alpha v ≠ fig1Beta v) := h2 _ h (even_length_vertexWalk
    (hmnp := completeThree_witness.2.2) (hconn := cycleGraph5_connected)
    (hedge := cycleGraph5_hasEdge) S v)
  have := hw 0 (by decide); have := hw 1 (by decide); have := hw 2 (by decide)
  rw [Fin.sum_univ_five] at hs; omega
/-- Figure 1 witness: `fig1Walk` has length `3`, is shortest, and realizes length `2` at `0`. -/
theorem fig1_witness : cycleGraph5.Connected ∧ (∃ u v : Fin 5, cycleGraph5.Adj u v) ∧
    completeThree.HasMonochromaticNeighborhood ∧ fig1Walk.length = 3 ∧
    (∀ S : (homRecoloringGraph cycleGraph5 completeThree).Walk fig1Alpha fig1Beta, 3 ≤ S.length) ∧
    IsRealizable completeThree_witness.2.2 cycleGraph5_connected cycleGraph5_hasEdge fig1Alpha
      fig1Beta 0 (ReducedWalk.ofWalk (vertexWalk completeThree_witness.2.2 cycleGraph5_connected
        cycleGraph5_hasEdge fig1Walk 0)) ∧
    (ReducedWalk.ofWalk (vertexWalk completeThree_witness.2.2 cycleGraph5_connected
      cycleGraph5_hasEdge fig1Walk 0)).walk.length = 2 := by
  refine ⟨cycleGraph5_connected, cycleGraph5_hasEdge, completeThree_witness.2.2, rfl,
    fig1_length_ge_three, isRealizable_iff.mpr ⟨fig1Walk, rfl⟩, ?_⟩
  have hnil {s t : toLoopHom cycleGraph5 completeThree}
      (h : (Reconf cycleGraph5 completeThree).Adj s t) (h1 : s 0 = 2) (h2 : t 0 = 2) :
      stepWalk completeThree_witness.2.2 cycleGraph5_connected cycleGraph5_hasEdge h 0 =
        (h1.trans h2.symm) ▸ .nil := stepWalk_of_ne _ _ _ h (h1.trans h2.symm)
  rw [fig1Walk, ReducedWalk.walk_ofWalk, vertexWalk_cons, vertexWalk_cons, vertexWalk_cons,
    vertexWalk_nil, LoopGraph.Walk.append_nil, hnil _ rfl rfl, hnil _ rfl rfl]
  change (LoopGraph.Walk.nil.append (LoopGraph.Walk.nil.append (stepWalk completeThree_witness.2.2
    cycleGraph5_connected cycleGraph5_hasEdge f1_3 0))).reduce.length = 2
  rw [LoopGraph.Walk.nil_append, LoopGraph.Walk.nil_append,
    LoopGraph.Walk.reduce_eq_self_of_isReduced (stepWalk_isReduced _ _ _ f1_3 0),
    show (0 : Fin 5) = stepVertex f1_3 from
      (stepVertex_eq f1_3 (by dsimp only [fig1S2, fig1Beta]; decide)).symm,
    length_stepWalk_changed]

/-! ### Figure 6 (`figFrozen.tex`) -/
/-- The `6`-cycle $C_6$ on `Fin 6` (illustrative tight-cycle example for Fig. 6 left/middle). -/
@[expose] def cycleGraph6 : SimpleGraph (Fin 6) :=
  ⟨fun u v ↦ (u.1 + 1) % 6 = v.1 ∨ (v.1 + 1) % 6 = u.1, ⟨fun _ _ h ↦ h.symm⟩, ⟨by decide⟩⟩
/-- Local decidable adjacency instance for `cycleGraph6`. -/
local instance instDecAdjC6 : DecidableRel cycleGraph6.Adj := fun _ _ ↦ instDecidableOr
/-- $K_3$-coloring of $C_6$ wrapping twice around $K_3$ (`i ↦ i % 3`). -/
def fig6aColoring : toLoopHom cycleGraph6 completeThree :=
  sgHom (fun u ↦ ⟨u.1 % 3, Nat.mod_lt _ (by decide)⟩) (by decide)
/-- Fundamental `6`-cycle `0 → 1 → 2 → 3 → 4 → 5 → 0` in `cycleGraph6`. -/
def fig6aTightCycle : cycleGraph6.Walk 0 0 := buildSW 0 [1, 2, 3, 4, 5] 0 (by decide)
/-- Tight-closed-walk freezing witness (`C_6 → K_3`, illustrating the tight-cycle regime of
`figFrozen.tex` left/middle `C_{10} → C_5` and `dTenPrimGraph`): `fig6aTightCycle` is
`fig6aColoring`-tight and freezes every vertex. -/
theorem fig6a_witness :
    IsTightClosedWalk cycleGraph6 completeThree fig6aColoring 0 fig6aTightCycle ∧
      ∀ v : Fin 6, IsFrozenVertex cycleGraph6 completeThree fig6aColoring v := by
  have ht : IsTightClosedWalk cycleGraph6 completeThree fig6aColoring 0 fig6aTightCycle := by
    rw [isTightClosedWalk_iff, LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le]
    refine ⟨by simp [fig6aTightCycle, buildSW], red_of_redSup
      (by rw [fig6aTightCycle, sup_map_build]; decide), Or.inr ⟨?_, ?_⟩⟩ <;>
      · dsimp only [fig6aTightCycle, buildSW]; simp only [mapWalk_cons, mapWalk_nil]; decide
  exact ⟨ht, fun v ↦ isFrozenVertex_of_mem_isTightClosedWalk completeThree_witness.2.2
    (sg_conn (by decide)) ⟨0, 1, by decide⟩ fig6aColoring 0 fig6aTightCycle ht
    (by fin_cases v <;> simp [fig6aTightCycle, buildSW])⟩
/-- The `8`-vertex target graph `\dtenprimgraph` (`figureDefs.tex`, `figFrozen.tex`). -/
@[expose] def dTenPrimGraph : LoopGraph (Fin 8) where
  edgePairs := {p | ∃ e ∈ ([(0, 1), (1, 2), (2, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 7),
      (7, 5)] : List (Fin 8 × Fin 8)), e = (p.1, p.2) ∨ e = (p.2, p.1)}
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
/-- Local decidable adjacency instance for `dTenPrimGraph`. -/
local instance instDecAdjDTenPrim : DecidableRel dTenPrimGraph.Adj :=
  fun u v ↦ List.decidableBEx (fun e ↦ e = (u, v) ∨ e = (v, u)) _
/-- The `12`-vertex source graph of Figure 6 (`figFrozen.tex` right, lines 33–49). -/
@[expose] def fig6bSource : SimpleGraph (Fin 12) where
  Adj u v := ∃ e ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 5), (5, 6), (6, 7), (7, 8),
      (8, 9), (9, 10), (10, 11), (11, 7)] : List (Fin 12 × Fin 12)), e = (u, v) ∨ e = (v, u)
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩; loopless := ⟨by decide⟩
/-- Local decidable adjacency instance for `fig6bSource`. -/
local instance instDecAdjFig6b : DecidableRel fig6bSource.Adj :=
  fun u v ↦ List.decidableBEx (fun e ↦ e = (u, v) ∨ e = (v, u)) _
/-- Initial `dTenPrimGraph`-coloring $\alpha$ of `fig6bSource` (`figFrozen.tex` lines 35–49). -/
def fig6bColoring : toLoopHom fig6bSource dTenPrimGraph :=
  sgHom (fun | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0
             | 6 => 4 | 7 => 5 | 8 => 6 | 9 => 7 | 10 => 5 | 11 => 6) (by decide)
/-- `fig6bSource` admits **no** `fig6bColoring`-tight closed walk (`figFrozen.tex` right). -/
theorem fig6b_no_tightClosedWalk : ¬∃ (u : Fin 12) (C : fig6bSource.Walk u u),
    IsTightClosedWalk fig6bSource dTenPrimGraph fig6bColoring u C := by
  let rnk (e : Fin 12 × Fin 12) : ℕ := if e.1 = 0 ∨ e.1 = 11 then 0 else
    if e.2 = 0 ∨ e.2 = 11 then 30 else if e.1.1 < e.2.1 then e.2.1 else 20 - e.2.1
  have hs : ∀ {a b}, TightDartStep fig6bSource dTenPrimGraph fig6bColoring a b → rnk a < rnk b :=
    by rintro ⟨u, v⟩ ⟨_, w⟩ h; obtain ⟨h1, h2, rfl, h3⟩ := tightDartStep_iff.mp h; clear h
       dsimp only at h1 h2 h3; revert u v w h1 h2 h3; decide
  let rec go : ∀ {k a b}, 1 ≤ k →
      TightDartPath fig6bSource dTenPrimGraph fig6bColoring a b k → rnk a < rnk b
    | 0, _, _, hk, _ => (Nat.not_succ_le_zero _ hk).elim
    | 1, _, _, _, h => hs ((tightDartPath_one_iff fig6bColoring).mp h)
    | k + 2, _, _, _, h =>
      let ⟨_, h1, h2⟩ := (tightDartPath_succ_iff fig6bColoring).mp h
      (hs h1).trans (go (by omega) h2)
  rw [exists_isTightClosedWalk_iff_exists_tightDart_cycle]
  rintro ⟨_, _, hk, h⟩; exact Nat.lt_irrefl _ (go hk h)
/-- Frozen vertices in Figure 6 (`figFrozen.tex` right): `v` is frozen iff `v ∈ {4, 5, 6, 7}`. -/
theorem fig6b_isFrozenVertex_iff (v : Fin 12) :
    IsFrozenVertex fig6bSource dTenPrimGraph fig6bColoring v ↔
      v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
  let L : List (Fin 12 × Fin 8) :=
    [(0, 3), (1, 2), (2, 1), (3, 3), (11, 7), (10, 6), (9, 5), (8, 7)]
  refine ⟨fun hf ↦ ?_, fun hm ↦ isFrozenVertex_iff.mpr fun β hr ↦ ?_⟩
  · by_contra h; exact not_froz_upds fig6bColoring L (by decide) ((by decide : ∀ x : Fin 12,
      x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 → L.foldl (fun f vc ↦ updFin f vc.1 vc.2)
        fig6bColoring.toFun x ≠ fig6bColoring x) v (by tauto)) hf
  · by_contra hne; refine no_reconf_of_inv (fun σ ↦ σ 4 = 1 ∧ σ 5 = 0 ∧ σ 6 = 4 ∧ σ 7 = 5)
      (fun {σ _} ⟨h4, h5, h6, h7⟩ hs ↦ ?_) ⟨rfl, rfl, rfl, rfl⟩
      (fun ⟨h4, h5, h6, h7⟩ ↦ hne (by rcases hm with rfl | rfl | rfl | rfl <;> assumption)) hr
    have hn {u} (hu : stepVertex hs = u) (a b : Fin 12) (ha : fig6bSource.Adj u a)
        (hb : fig6bSource.Adj u b) : σ a = σ b :=
      let hm := mnp_filter (by decide); let hc := sg_conn (by decide)
      (stepNeighborColor_eq hm hc ⟨0, 1, by decide⟩ hs (hu ▸ ha)).trans
        (stepNeighborColor_eq hm hc ⟨0, 1, by decide⟩ hs (hu ▸ hb)).symm
    have hbad : ∀ c₁ c₂ : Fin 8,
        (dTenPrimGraph.Adj 0 c₁ → dTenPrimGraph.Adj c₁ c₂ → ¬dTenPrimGraph.Adj c₂ 0) ∧
        (dTenPrimGraph.Adj 4 c₁ → dTenPrimGraph.Adj c₁ c₂ → ¬dTenPrimGraph.Adj c₂ 4) := by decide
    have hv4 : stepVertex hs ≠ 4 := fun e ↦ (hbad (σ 1) (σ 2)).1
      ((hn e 0 5 (by decide) (by decide)).trans h5 ▸ mapSimpleAdj σ (by decide))
      (mapSimpleAdj σ (by decide))
      ((hn e 3 5 (by decide) (by decide)).trans h5 ▸ mapSimpleAdj σ (by decide))
    have hv7 : stepVertex hs ≠ 7 := fun e ↦ (hbad (σ 9) (σ 10)).2
      ((hn e 8 6 (by decide) (by decide)).trans h6 ▸ mapSimpleAdj σ (by decide))
      (mapSimpleAdj σ (by decide))
      ((hn e 11 6 (by decide) (by decide)).trans h6 ▸ mapSimpleAdj σ (by decide))
    have hv5 : stepVertex hs ≠ 5 := fun e ↦
      absurd (h4.symm.trans ((hn e 4 6 (by decide) (by decide)).trans h6)) (by decide)
    have hv6 : stepVertex hs ≠ 6 := fun e ↦
      absurd (h5.symm.trans ((hn e 5 7 (by decide) (by decide)).trans h7)) (by decide)
    obtain ⟨_, hq⟩ := stepVertex_spec hs
    exact ⟨(hq 4 hv4.symm).symm.trans h4, (hq 5 hv5.symm).symm.trans h5,
      (hq 6 hv6.symm).symm.trans h6, (hq 7 hv7.symm).symm.trans h7⟩

/-! ### Figure 7 (`figCharacterization.tex`) -/
/-- The `8`-cycle $C_8$ on `Fin 8` (`figCharacterization.tex`, Figure 7). -/
@[expose] def cycleGraph8 : SimpleGraph (Fin 8) :=
  ⟨fun u v ↦ (u.1 + 1) % 8 = v.1 ∨ (v.1 + 1) % 8 = u.1, ⟨fun _ _ h ↦ h.symm⟩, ⟨by decide⟩⟩
/-- Local decidable adjacency instance for `cycleGraph8`. -/
local instance instDecAdjC8 : DecidableRel cycleGraph8.Adj := fun _ _ ↦ instDecidableOr
/-- `cycleGraph8` is connected. -/
theorem cycleGraph8_connected : cycleGraph8.Connected := sg_conn (by decide)
/-- `cycleGraph8` has an edge `0 — 1`. -/
theorem cycleGraph8_hasEdge : ∃ u v : Fin 8, cycleGraph8.Adj u v := ⟨0, 1, by decide⟩
/-- The `9`-vertex target graph `\dninegraph` (`figureDefs.tex`, `figCharacterization.tex`). -/
@[expose] def dNineGraph : LoopGraph (Fin 9) where
  edgePairs := {p | ∃ e ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (6, 7),
      (7, 8), (8, 6)] : List (Fin 9 × Fin 9)), e = (p.1, p.2) ∨ e = (p.2, p.1)}
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
/-- Local decidable adjacency instance for `dNineGraph`. -/
local instance instDecAdjDNine : DecidableRel dNineGraph.Adj :=
  fun u v ↦ List.decidableBEx (fun e ↦ e = (u, v) ∨ e = (v, u)) _
/-- `dNineGraph` satisfies the monochromatic neighborhood property. -/
theorem dNineGraph_mnp : dNineGraph.HasMonochromaticNeighborhood := mnp_filter (by decide)
/-- Initial `dNineGraph`-coloring $\alpha$ of $C_8$ (`figCharacterization.tex`, basepoint `0`). -/
def fig7Alpha : toLoopHom cycleGraph8 dNineGraph :=
  sgHom (fun | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 5 | 6 => 4 | 7 => 3) (by decide)
/-- Target `dNineGraph`-coloring $\beta$ of $C_8$ (`figCharacterization.tex`, basepoint `0`). -/
def fig7Beta : toLoopHom cycleGraph8 dNineGraph :=
  sgHom (fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | 5 => 4 | 6 => 3 | 7 => 2) (by decide)
/-- Odd-length (`length = 1`) topologically valid walk `4 → 3` (`figCharacterization.tex`). -/
def fig7OddWalk : ReducedWalk dNineGraph (fig7Alpha 0) (fig7Beta 0) :=
  .mk (LoopGraph.Walk.isReduced_cons_nil (by decide))
private lemma f7_odd_val :
    IsTopologicallyValid cycleGraph8 dNineGraph fig7Alpha fig7Beta 0 fig7OddWalk :=
  valid_of_sec (fun v ↦ .cons (by revert v; decide) .nil)
    (fun _ ↦ LoopGraph.Walk.isReduced_cons_nil _) (by decide)
/-- Even-length (`length = 10`) reduced walk `4 → 5 → 0 → 6 → 8 → 7 → 6 → 0 → 1 → 2 → 3`. -/
def fig7BlueWalk : ReducedWalk dNineGraph (fig7Alpha 0) (fig7Beta 0) :=
  .mk (p := buildLW (fig7Alpha 0) [5, 0, 6, 8, 7, 6, 0, 1, 2] (fig7Beta 0) (by decide))
    (red_of_redSup (by decide))
private def f7Hex4 : dNineGraph.Walk (fig7Alpha 0) (fig7Alpha 0) :=
  buildLW (fig7Alpha 0) [5, 0, 1, 2, 3] (fig7Alpha 0) (by decide)
private def f7Hex3 : dNineGraph.Walk (fig7Beta 0) (fig7Beta 0) :=
  buildLW (fig7Beta 0) [4, 5, 0, 1, 2] (fig7Beta 0) (by decide)
private lemma f7_conj {Q : ReducedWalk dNineGraph (fig7Alpha 0) (fig7Beta 0)}
    (hv : IsTopologicallyValid cycleGraph8 dNineGraph fig7Alpha fig7Beta 0 Q) :
    ReducedWalk.ofWalk f7Hex3 = Q.inv.mul ((ReducedWalk.ofWalk f7Hex4).mul Q) := by
  let C : cycleGraph8.Walk 0 0 := buildSW 0 [7, 6, 5, 4, 3, 2, 1] 0 (by decide)
  have hC := (isTopologicallyValid_iff.mp hv) C
  have hα : ReducedWalk.ofWalk (mapWalk fig7Alpha C) = .ofWalk f7Hex4 := by
    rw [ReducedWalk.ofWalk_eq_ofWalk_iff, hom_iff_redSup, sup_map_build]; decide
  have hβ : ReducedWalk.ofWalk (mapWalk fig7Beta C) = .ofWalk f7Hex3 := by
    rw [ReducedWalk.ofWalk_eq_ofWalk_iff, hom_iff_redSup, sup_map_build]; decide
  rwa [hα, hβ] at hC
/-- `fig7Alpha` cannot be reconfigured to `fig7Beta` in
$\Hom_1(C_8, \text{\texttt{dNineGraph}})$. -/
theorem fig7_not_reachable :
    ¬(homRecoloringGraph cycleGraph8 dNineGraph).Reachable fig7Alpha fig7Beta := fun hr ↦ by
  obtain ⟨Q, hQr⟩ := (reachable_iff_exists_isRealizable dNineGraph_mnp cycleGraph8_connected
    cycleGraph8_hasEdge fig7Alpha fig7Beta 0).mp hr
  have hCQ := f7_conj (isTopologicallyValid_of_isRealizable hQr); have hCO := f7_conj f7_odd_val
  have hcr : f7Hex4.IsCyclicallyReduced := (f7Hex4.isCyclicallyReduced_iff_nil_or_two_le).mpr
    ⟨red_of_redSup (by decide), Or.inr ⟨by decide, by decide⟩⟩
  let A : Pi1 dNineGraph (fig7Alpha 0) := .ofWalk f7Hex4
  have hA6 : A.walk.length = 6 := by
    rw [ReducedWalk.walk_ofWalk, LoopGraph.Walk.reduce_eq_self_of_isReduced hcr.1]; rfl
  have hAne : A ≠ 1 := ne_one_of_len hA6
  have hAprim : primitiveRoot A = A :=
    no_tri_prim (dNineGraph.isLoopless_iff.mpr (by decide)) hAne (Or.inl hA6) (by decide)
  let X : Pi1 dNineGraph (fig7Alpha 0) := Q.mul fig7OddWalk.inv
  have hXo : ¬Even X.walk.length := by
    dsimp only [X]; rw [ReducedWalk.even_length_mul_iff, ReducedWalk.walk_inv,
      LoopGraph.Walk.length_reverse, show fig7OddWalk.walk.length = 1 from rfl]
    exact fun h ↦ absurd (h.mp (even_length_of_isRealizable hQr)) (by decide)
  have hXne : X ≠ 1 := fun h1 ↦ hXo (by rw [h1]; exact ⟨0, rfl⟩)
  have hcomm : X * A = A * X := by
    have h1 : A.mul Q = Q.mul (fig7OddWalk.inv.mul (A.mul fig7OddWalk)) := by
      rw [← hCQ.symm.trans hCO, ← ReducedWalk.mul_assoc Q, ReducedWalk.mul_inv,
        ReducedWalk.id_mul]
    change (Q.mul fig7OddWalk.inv).mul A = A.mul (Q.mul fig7OddWalk.inv)
    rw [ReducedWalk.mul_assoc, ← ReducedWalk.mul_assoc A Q, h1]; simp [ReducedWalk.mul_assoc]
  obtain ⟨k, _, hXp⟩ := exists_pow_primitiveRoot hXne
  have hsev {p : dNineGraph.Walk (fig7Alpha 0) (fig7Alpha 0)} (hp : p.IsCyclicallyReduced)
      (he : Even p.length) (hX : X = ReducedWalk.ofWalk p ^ k) : False := hXo <| by
    obtain ⟨m, hm⟩ := he
    rw [hX, LoopGraph.Walk.ReducedWalk.ofWalk_pow_eq_pow hp k, LoopGraph.Walk.length_pow]
    exact ⟨k * m, by rw [hm, Nat.mul_add]⟩
  have hinv (hp : primitiveRoot X = A⁻¹) : False :=
    hsev (f7Hex4.isCyclicallyReduced_reverse_iff.mpr hcr) ⟨3, rfl⟩
      (by rw [hXp, hp, Pi1.inv_eq, ← ReducedWalk.ofWalk_reverse])
  have hroot := (fact_commuteRoot_repaired X A).mp hcomm; rw [hAprim] at hroot
  rcases hroot with h1 | h1 | hp | hp | hp <;> first
    | exact hXne h1 | exact hAne h1 | (rw [hp] at hXp; exact hsev hcr ⟨3, rfl⟩ hXp)
    | exact hinv hp | exact hinv (inv_eq_iff_eq_inv.mp hp.symm)
/-- Bundled Figure 7 characterization witness (`figCharacterization.tex`). -/
theorem fig7_witness : cycleGraph8.Connected ∧ (∃ a b : Fin 8, cycleGraph8.Adj a b) ∧
    dNineGraph.HasMonochromaticNeighborhood ∧
    (∀ v : Fin 8, ¬IsFrozenVertex cycleGraph8 dNineGraph fig7Alpha v) ∧
    (IsTopologicallyValid cycleGraph8 dNineGraph fig7Alpha fig7Beta 0 fig7OddWalk ∧
      ¬Even fig7OddWalk.walk.length ∧ ¬IsRealizable dNineGraph_mnp cycleGraph8_connected
        cycleGraph8_hasEdge fig7Alpha fig7Beta 0 fig7OddWalk) ∧
    (Even fig7BlueWalk.walk.length ∧
      ¬IsTopologicallyValid cycleGraph8 dNineGraph fig7Alpha fig7Beta 0 fig7BlueWalk ∧
      ¬IsRealizable dNineGraph_mnp cycleGraph8_connected cycleGraph8_hasEdge
        fig7Alpha fig7Beta 0 fig7BlueWalk) ∧
    ¬(homRecoloringGraph cycleGraph8 dNineGraph).Reachable fig7Alpha fig7Beta := by
  have ho : ¬Even fig7OddWalk.walk.length := by
    rw [show fig7OddWalk.walk.length = 1 from rfl]; decide
  have hbn : ¬IsTopologicallyValid cycleGraph8 dNineGraph fig7Alpha fig7Beta 0 fig7BlueWalk :=
    fun hv ↦ by
      have hm : fig7BlueWalk.mul (.ofWalk f7Hex3) =
          (ReducedWalk.ofWalk f7Hex4).mul fig7BlueWalk := by
        rw [f7_conj hv, ← ReducedWalk.mul_assoc fig7BlueWalk, ReducedWalk.mul_inv,
          ReducedWalk.id_mul]
      rw [← ReducedWalk.ofWalk_walk fig7BlueWalk, ← ReducedWalk.ofWalk_append,
        ← ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_eq_ofWalk_iff, hom_iff_redSup] at hm
      dsimp only [fig7BlueWalk, ReducedWalk.walk_mk] at hm; revert hm; decide
  exact ⟨cycleGraph8_connected, cycleGraph8_hasEdge, dNineGraph_mnp, fun v ↦
    not_froz_upds fig7Alpha [(0, 2), (1, 1), (2, 0), (3, 5), (4, 4), (5, 3), (6, 2), (7, 1)]
      (by decide) (by revert v; decide),
    ⟨f7_odd_val, ho, fun hr ↦ ho (even_length_of_isRealizable hr)⟩,
    ⟨⟨5, rfl⟩, hbn, fun hr ↦ hbn (isTopologicallyValid_of_isRealizable hr)⟩, fig7_not_reachable⟩

/-! ### Figure 8 (`figValid.tex`) -/
/-- The `10`-vertex target graph `\dtengraph` (`figureDefs.tex`, `figValid.tex`). -/
@[expose] def dTenGraph : LoopGraph (Fin 10) where
  edgePairs := {p | ∃ e ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 7),
      (7, 8), (8, 9), (9, 5)] : List (Fin 10 × Fin 10)), e = (p.1, p.2) ∨ e = (p.2, p.1)}
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
/-- Local decidable adjacency instance for `dTenGraph`. -/
local instance instDecAdjDTen : DecidableRel dTenGraph.Adj :=
  fun u v ↦ List.decidableBEx (fun e ↦ e = (u, v) ∨ e = (v, u)) _
/-- The `12`-vertex lasso source graph of Figure 8 (`figValid.tex`, basepoint `q = 11`). -/
@[expose] def fig8Source : SimpleGraph (Fin 12) where
  Adj u v := ∃ e ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
      (9, 0), (0, 10), (10, 11)] : List (Fin 12 × Fin 12)), e = (u, v) ∨ e = (v, u)
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩; loopless := ⟨by decide⟩
/-- Local decidable adjacency instance for `fig8Source`. -/
local instance instDecAdjFig8 : DecidableRel fig8Source.Adj :=
  fun u v ↦ List.decidableBEx (fun e ↦ e = (u, v) ∨ e = (v, u)) _
/-- Initial `dTenGraph`-coloring $\alpha$ of `fig8Source` (`figValid.tex`, `11 ↦ 6`). -/
def fig8Alpha : toLoopHom fig8Source dTenGraph := sgHom
  (fun | 0 | 5 => 0 | 1 | 6 => 1 | 2 | 7 => 2 | 3 | 8 => 3 | 4 | 9 => 4 | 10 => 5 | 11 => 6)
  (by decide)
/-- Target `dTenGraph`-coloring $\beta$ of `fig8Source` (`figValid.tex`, `11 ↦ 9`). -/
def fig8Beta : toLoopHom fig8Source dTenGraph := sgHom
  (fun | 0 | 5 => 0 | 1 | 6 => 1 | 2 | 7 => 2 | 3 | 8 => 3 | 4 | 9 => 4 | 10 => 5 | 11 => 9)
  (by decide)
/-- Closed lasso walk `11 → 10 → 0 → 1 → … → 9 → 0 → 10 → 11` in `fig8Source`. -/
def fig8Lasso : fig8Source.Walk 11 11 :=
  buildSW 11 [10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 10] 11 (by decide)
private def f8Pent0 : dTenGraph.Walk 0 0 := buildLW 0 [1, 2, 3, 4] 0 (by decide)
private def f8Sec : (v : Fin 12) → dTenGraph.Walk (fig8Alpha v) (fig8Alpha v)
  | 0 | 5 => f8Pent0 | 1 | 6 => buildLW 1 [2, 3, 4, 0] 1 (by decide)
  | 2 | 7 => buildLW 2 [3, 4, 0, 1] 2 (by decide) | 3 | 8 => buildLW 3 [4, 0, 1, 2] 3 (by decide)
  | 4 | 9 => buildLW 4 [0, 1, 2, 3] 4 (by decide)
  | 10 => buildLW 5 [0, 1, 2, 3, 4, 0] 5 (by decide)
  | 11 => buildLW (fig8Alpha 11) [5, 0, 1, 2, 3, 4, 0, 5] (fig8Alpha 11) (by decide)
private lemma f8Sec_red (v : Fin 12) : (f8Sec v).IsReduced := red_of_redSup (by revert v; decide)
/-- Primitive-root generator $R \in \pi_1(\text{\texttt{dTenGraph}}, \alpha(11))$. -/
def fig8RootR : Pi1 dTenGraph (fig8Alpha 11) := ReducedWalk.mk (f8Sec_red 11)
/-- Base realizable walk $P \in \pi(\text{\texttt{dTenGraph}})(\alpha(11), \beta(11))$. -/
def fig8WalkP : ReducedWalk dTenGraph (fig8Alpha 11) (fig8Beta 11) :=
  .mk (p := buildLW (fig8Alpha 11) [5] (fig8Beta 11) (by decide)) (red_of_redSup (by decide))
/-- Full Figure 8 witness (`figValid.tex`): `fig8RootR ^ 2 = C_img`, unique primitive root
`fig8RootR`, and injective `ℤ`-coset `(fig8RootR ^ n).mul fig8WalkP` of valid walks. -/
theorem fig8_witness :
    let C_img : Pi1 dTenGraph (fig8Alpha 11) := ReducedWalk.ofWalk (mapWalk fig8Alpha fig8Lasso)
    fig8Source.Connected ∧ (∃ u v : Fin 12, fig8Source.Adj u v) ∧
      dTenGraph.HasMonochromaticNeighborhood ∧ fig8RootR ^ (2 : ℕ) = C_img ∧
      IsPrimitiveRoot C_img fig8RootR ∧ HasPaperMaxExponentRoot C_img fig8RootR ∧
      (∀ n : ℤ, IsTopologicallyValid fig8Source dTenGraph fig8Alpha fig8Beta 11
        ((fig8RootR ^ n).mul fig8WalkP)) ∧
      Function.Injective (fun n : ℤ ↦ (fig8RootR ^ n).mul fig8WalkP) := by
  intro C_img; have f8_conn : fig8Source.Connected := sg_conn (by decide)
  have f8_edge : ∃ u v : Fin 12, fig8Source.Adj u v := ⟨0, 1, by decide⟩
  have d10_loopless : dTenGraph.IsLoopless := dTenGraph.isLoopless_iff.mpr (by decide)
  have d10_mnp : dTenGraph.HasMonochromaticNeighborhood := mnp_filter (by decide)
  let s : dTenGraph.Walk (fig8Alpha 11) 0 := buildLW (fig8Alpha 11) [5] 0 (by decide)
  have hu0 := LoopGraph.Walk.reducedCore_decomp_unique fig8RootR.isReduced (s := s) (c := f8Pent0)
    ⟨f8Sec_red 0, Or.inr (by decide)⟩ (walk_eq_sup (by decide))
  have hc5 : (fig8RootR.walk.reducedCore fig8RootR.isReduced).length = 5 :=
    (congrArg (fun d : Σ y, _ × dTenGraph.Walk y y ↦ d.2.2.length) hu0).symm
  have ht5 : 2 ≤ (fig8RootR.walk.reducedCore fig8RootR.isReduced).length := by rw [hc5]; decide
  have hRne : fig8RootR ≠ 1 := ne_one_of_len (rfl : fig8RootR.walk.length = 9)
  have hRp : primitiveRoot fig8RootR = fig8RootR :=
    no_tri_prim d10_loopless hRne (Or.inr rfl) (by decide)
  have hnp : ∀ k : ℕ, 1 ≤ k → fig8RootR ^ k ≠ 1 := fun k hk h1 ↦ by
    have hl := congrArg (fun x : Pi1 _ _ ↦ x.walk.length) h1
    rw [LoopGraph.Walk.pow_walk_of_two_le_core ht5 hk] at hl
    simp only [Pi1.walk_one, LoopGraph.Walk.length_nil, LoopGraph.Walk.length_append,
      LoopGraph.Walk.length_pow, hc5] at hl; omega
  let C0 : Pi1 dTenGraph (fig8Alpha 11) := fig8RootR ^ (2 : ℕ)
  have hCne : C0 ≠ 1 := hnp 2 (by decide)
  have hIp : IsPrimitiveRoot C0 fig8RootR := (show primitiveRoot C0 = fig8RootR by
    dsimp only [C0]; rw [primitiveRoot_pow ht5 (by decide), hRp]) ▸
      isPrimitiveRoot_primitiveRoot hCne
  have hMx := (hasPaperMaxExponentRoot_iff_isPrimitiveRoot_of_two_le_core
    (core_two_le d10_loopless hCne)).mpr hIp
  have hpw0 : C0.walk = s.append ((f8Pent0.pow 2).append s.reverse) :=
    (LoopGraph.Walk.pow_walk_of_two_le_core ht5 (k := 2) (by decide)).trans <| by
      generalize fig8RootR.walk.reducedCoreVertex fig8RootR.isReduced = y,
        fig8RootR.walk.reducedCoreStem fig8RootR.isReduced = st,
        fig8RootR.walk.reducedCore fig8RootR.isReduced = cr at hu0; cases hu0; rfl
  have hCe : C0 = C_img := by
    dsimp only [C_img]
    rw [← ReducedWalk.ofWalk_walk C0, ReducedWalk.ofWalk_eq_ofWalk_iff, hom_iff_redSup, hpw0,
      fig8Lasso, sup_map_build]; decide
  have f8P_real : IsRealizable d10_mnp f8_conn f8_edge fig8Alpha fig8Beta 11 fig8WalkP := by
    let hs := homRecoloringGraph_adj_of_ne (σ := fig8Alpha) (τ := fig8Beta) 11
      (by decide) (by decide)
    have hv : stepVertex hs = 11 := stepVertex_eq hs (by decide)
    have hc := (stepNeighborColor_eq d10_mnp f8_conn f8_edge hs
      (hv ▸ (by decide : fig8Source.Adj 11 10))).symm
    have hsup u (hu : u = stepVertex hs) :
        (stepWalk d10_mnp f8_conn f8_edge hs u).support =
          [fig8Alpha u, stepNeighborColor d10_mnp f8_conn f8_edge hs, fig8Beta u] := by
      subst hu; rw [stepWalk_of_eq]; rfl
    refine isRealizable_iff.mpr ⟨.cons hs .nil, ReducedWalk.ext <| walk_eq_sup ?_⟩
    rw [ReducedWalk.walk_ofWalk, vertexWalk_cons, vertexWalk_nil, LoopGraph.Walk.append_nil,
      LoopGraph.Walk.reduce_eq_self_of_isReduced (stepWalk_isReduced _ _ _ _ _),
      hsup 11 hv.symm, hc]; rfl
  have hval (n : ℤ) : IsTopologicallyValid fig8Source dTenGraph fig8Alpha fig8Beta 11
      ((fig8RootR ^ n).mul fig8WalkP) := by
    have hR := valid_of_sec (q := 11) f8Sec f8Sec_red (by decide)
    have hP := isTopologicallyValid_of_isRealizable f8P_real
    rw [isTopologicallyValid_iff] at hR hP ⊢; intro C
    let A : Pi1 dTenGraph _ := .ofWalk (mapWalk fig8Alpha C)
    have hRC : A = fig8RootR⁻¹ * (A * fig8RootR) := hR C
    have hc : Commute A fig8RootR := (eq_inv_mul_iff_mul_eq.mp hRC).symm
    have hcj : (fig8RootR ^ n).inv.mul (A.mul (fig8RootR ^ n)) = A := by
      change (fig8RootR ^ n)⁻¹ * (A * fig8RootR ^ n) = A
      rw [(hc.zpow_right n).eq, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hP C, ReducedWalk.inv_mul_rev]; simp only [ReducedWalk.mul_assoc]
    simpa only [A, ReducedWalk.mul_assoc] using
      congrArg (fun z ↦ fig8WalkP.inv.mul (z.mul fig8WalkP)) hcj.symm
  refine ⟨f8_conn, f8_edge, d10_mnp, hCe, hCe ▸ hIp, hCe ▸ hMx, hval, fun m n hmn ↦ ?_⟩
  have hsb : fig8RootR ^ (m - n) = 1 := by
    rw [zpow_sub, ReducedWalk.mul_right_cancel _ hmn, mul_inv_cancel]
  rcases hd : m - n with (_ | k) | k
  · simp only [Int.ofNat_eq_natCast, Nat.cast_zero] at hd; omega
  · rw [hd, Int.ofNat_eq_natCast, zpow_natCast] at hsb; exact (hnp (k + 1) (by omega) hsb).elim
  · rw [hd, zpow_negSucc, inv_eq_one] at hsb; exact (hnp (k + 1) (by omega) hsb).elim

/-! ### Decision-Language Non-Vacuity Witnesses -/
private lemma inst_spec {nV nH : ℕ} {G : SimpleGraph (Fin nV)} {H : LoopGraph (Fin nH)}
    (hmnp : H.HasMonochromaticNeighborhood)
    (α β : toLoopHom G H) (k : ℕ) (W : (Reconf G H).Walk α β) (hW : W.length = k)
    (hmin : ∀ S : (Reconf G H).Walk α β, k ≤ S.length) :
    let I : HomReconfInstance := ⟨⟨nH, H⟩, ⟨nV, G⟩, α.toFun, β.toFun⟩
    IsHomColoring I.graph.2 I.target.2 I.alpha ∧ IsHomColoring I.graph.2 I.target.2 I.beta ∧
      I ∈ homReconfLanguage ∧ ∀ m : ℕ, (I, m) ∈ shortestHomReconfLanguage ↔ k ≤ m := by
  intro I
  have hα : IsHomColoring G H α.toFun := isHomColoring_iff.mpr fun _ _ h ↦ α.map_rel' h
  have hβ : IsHomColoring G H β.toFun := isHomColoring_iff.mpr fun _ _ h ↦ β.map_rel' h
  have eqα (h : IsHomColoring G H α.toFun) : h.toLoopHom = α :=
    LoopGraph.Hom.ext fun v ↦ h.toLoopHom_apply v
  have eqβ (h : IsHomColoring G H β.toFun) : h.toLoopHom = β :=
    LoopGraph.Hom.ext fun v ↦ h.toLoopHom_apply v
  refine ⟨hα, hβ,
    mem_homReconfLanguage_iff.mpr ⟨hmnp, hα, hβ, ⟨(eqα hα).symm ▸ (eqβ hβ).symm ▸ W⟩⟩,
    fun m ↦ ?_⟩
  rw [mem_shortestHomReconfLanguage_iff]; dsimp only [I]
  have hlen_cast : ∀ {α₁ β₁ α₂ β₂ : toLoopHom G H} (ha : α₁ = α₂) (hb : β₁ = β₂)
      (P : (Reconf G H).Walk α₁ β₁), (ha ▸ hb ▸ P).length = P.length := by
    rintro _ _ _ _ rfl rfl _; rfl
  exact ⟨fun ⟨_, hα', hβ', S, hl⟩ ↦ (hmin _).trans ((hlen_cast (eqα hα') (eqβ hβ') S) ▸ hl),
    fun hkm ↦ ⟨hmnp, hα, hβ, (eqα hα).symm ▸ (eqβ hβ).symm ▸ W,
      (hlen_cast (eqα hα).symm (eqβ hβ).symm W).symm ▸ hW ▸ hkm⟩⟩
/-- Yes-instance `(K_3, C_5, fig1Alpha, fig1Beta)` of uniform `homReconfLanguage`. -/
def completeThreeYesInstance : HomReconfInstance :=
  ⟨⟨3, completeThree⟩, ⟨5, cycleGraph5⟩, fig1Alpha.toFun, fig1Beta.toFun⟩
/-- No-instance `(K_3, C_6, fig6aColoring, shifted)` of uniform `homReconfLanguage`. -/
def completeThreeNoInstance : HomReconfInstance :=
  ⟨⟨3, completeThree⟩, ⟨6, cycleGraph6⟩, fig6aColoring.toFun,
    fun u ↦ ⟨(u.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩⟩
/-- Uniform decision-language non-vacuity witness on `completeThree` ($K_3$, loopless MNP). -/
theorem completeThree_language_witness :
    IsHomColoring completeThreeYesInstance.graph.2 completeThreeYesInstance.target.2
        completeThreeYesInstance.alpha ∧
      IsHomColoring completeThreeYesInstance.graph.2 completeThreeYesInstance.target.2
        completeThreeYesInstance.beta ∧
      IsHomColoring completeThreeNoInstance.graph.2 completeThreeNoInstance.target.2
        completeThreeNoInstance.alpha ∧
      IsHomColoring completeThreeNoInstance.graph.2 completeThreeNoInstance.target.2
        completeThreeNoInstance.beta ∧
      completeThreeYesInstance ∈ homReconfLanguage ∧
      completeThreeYesInstance ∈ looplessHomReconfLanguage ∧
      completeThreeNoInstance ∉ homReconfLanguage ∧
      (completeThreeYesInstance, 3) ∈ shortestHomReconfLanguage ∧
      (completeThreeYesInstance, 3) ∈ looplessShortestHomReconfLanguage ∧
      (completeThreeYesInstance, 2) ∉ shortestHomReconfLanguage ∧
      (completeThreeYesInstance, 0) ∉ shortestHomReconfLanguage := by
  obtain ⟨hyα, hyβ, hy_m, hy_s⟩ :=
    inst_spec completeThree_witness.2.2 _ _ 3 fig1Walk rfl fig1_length_ge_three
  refine ⟨hyα, hyβ, isHomColoring_iff.mpr fun _ _ h ↦ fig6aColoring.map_rel' h,
    by dsimp only [completeThreeNoInstance]; rw [isHomColoring_iff]; decide,
    hy_m, mem_looplessHomReconfLanguage_iff.mpr ⟨fun _ h ↦ h rfl, hy_m⟩, fun hm ↦ ?_,
    (hy_s 3).mpr le_rfl,
    mem_looplessShortestHomReconfLanguage_iff.mpr ⟨fun _ h ↦ h rfl, (hy_s 3).mpr le_rfl⟩,
    fun h ↦ by have := (hy_s 2).mp h; omega, fun h ↦ by have := (hy_s 0).mp h; omega⟩
  dsimp only [completeThreeNoInstance] at hm
  obtain ⟨_, hα', hβ', hr⟩ := mem_homReconfLanguage_iff.mp hm; dsimp only at hα' hβ' hr
  have heq : hα'.toLoopHom = fig6aColoring := LoopGraph.Hom.ext fun v ↦ hα'.toLoopHom_apply v
  rw [heq] at hr; have h0 := (hβ'.toLoopHom_apply 0).symm.trans ((fig6a_witness.2 0).eq hr)
  revert h0; decide
private lemma k2_zero {n : ℕ} {G : SimpleGraph (Fin n)} (σ : toLoopHom G k2OneLoop) :
    (Reconf G k2OneLoop).Reachable σ ⟨fun _ ↦ 0, fun _ _ _ ↦ Or.inl rfl⟩ := by
  let z : toLoopHom G k2OneLoop := ⟨fun _ ↦ 0, fun _ _ _ ↦ Or.inl rfl⟩
  suffices h : ∀ k ≤ n, ∀ τ : toLoopHom G k2OneLoop,
      (∀ i : Fin n, k ≤ i.1 → τ i = 0) → (Reconf G k2OneLoop).Reachable τ z from
    h n le_rfl σ fun i hi ↦ (Nat.not_lt.mpr hi).elim i.2
  intro k; induction k with
  | zero => exact fun _ τ h0 ↦ (LoopGraph.Hom.ext fun i ↦ h0 i (Nat.zero_le _) : τ = z) ▸ .refl _
  | succ k ih =>
    intro hk τ hk1; let v : Fin n := ⟨k, hk⟩
    have ha : ∀ w, G.Adj v w → k2OneLoop.Adj 0 (τ w) := fun _ _ ↦ Or.inl rfl
    have hsub (σ' : toLoopHom G k2OneLoop) (h0 : σ' v = 0) (hne : ∀ i, i ≠ v → σ' i = τ i) :
        ∀ i : Fin n, k ≤ i.1 → σ' i = 0 := fun i hi ↦ if hiv : i = v then hiv ▸ h0 else
      (hne i hiv).trans (hk1 i (Nat.lt_of_le_of_ne hi fun e ↦ hiv (Fin.ext e.symm)))
    by_cases hv : τ v = 0
    · exact ih (Nat.le_of_succ_le hk) τ (hsub τ hv fun _ _ ↦ rfl)
    · let τ' := recolorAt τ v 0 ha
      exact (homRecoloringGraph_adj_recolorAt τ v 0 ha hv).reachable.trans
        (ih (Nat.le_of_succ_le hk) τ' (hsub τ' (by simp [τ']) fun _ ↦ recolorAt_apply_ne _ _ _))
/-- On `k2OneLoop`, an instance with target `⟨2, k2OneLoop⟩` lies in `homReconfLanguage` iff
both `alpha` and `beta` are valid `k2OneLoop`-colorings. -/
theorem mem_homReconfLanguage_k2OneLoop_iff (G : SimpleGraph.FinGraph)
    (α β : Fin G.1 → Fin 2) :
    (⟨⟨2, k2OneLoop⟩, G, α, β⟩ : HomReconfInstance) ∈ homReconfLanguage ↔
      IsHomColoring G.2 k2OneLoop α ∧ IsHomColoring G.2 k2OneLoop β := by
  rw [mem_homReconfLanguage_iff]; exact ⟨fun ⟨_, hα, hβ, _⟩ ↦ ⟨hα, hβ⟩, fun ⟨hα, hβ⟩ ↦
    ⟨k2OneLoop_witness.2.2.2, hα, hβ, (k2_zero hα.toLoopHom).trans (k2_zero hβ.toLoopHom).symm⟩⟩
/-- Yes-instance `(k2OneLoop, K_2, (1, 0), (0, 1))` of `homReconfLanguage` (distance `2`). -/
def k2OneLoopYesInstance : HomReconfInstance :=
  ⟨⟨2, k2OneLoop⟩, ⟨2, ⊤⟩, fun | 0 => 1 | 1 => 0, fun | 0 => 0 | 1 => 1⟩
/-- Decision-language witness on `k2OneLoop` (shortest distance `2`, separating `2`, `1`, `0`). -/
theorem k2OneLoop_language_witness :
    let I_no : HomReconfInstance := ⟨⟨2, k2OneLoop⟩, ⟨2, ⊤⟩, fun _ ↦ 1, fun _ ↦ 0⟩
    IsHomColoring k2OneLoopYesInstance.graph.2 k2OneLoopYesInstance.target.2
        k2OneLoopYesInstance.alpha ∧
      IsHomColoring k2OneLoopYesInstance.graph.2 k2OneLoopYesInstance.target.2
        k2OneLoopYesInstance.beta ∧
      k2OneLoopYesInstance ∈ homReconfLanguage ∧
      k2OneLoopYesInstance ∉ looplessHomReconfLanguage ∧
      I_no ∉ homReconfLanguage ∧
      (k2OneLoopYesInstance, 2) ∈ shortestHomReconfLanguage ∧
      (k2OneLoopYesInstance, 1) ∉ shortestHomReconfLanguage ∧
      (k2OneLoopYesInstance, 0) ∉ shortestHomReconfLanguage := by
  intro I_no
  let α : toLoopHom (⊤ : SimpleGraph (Fin 2)) k2OneLoop :=
    sgHom k2OneLoopYesInstance.alpha (by dsimp only [k2OneLoopYesInstance]; decide)
  let z : toLoopHom (⊤ : SimpleGraph (Fin 2)) k2OneLoop := ⟨fun _ ↦ 0, fun _ _ _ ↦ Or.inl rfl⟩
  let β : toLoopHom (⊤ : SimpleGraph (Fin 2)) k2OneLoop :=
    sgHom k2OneLoopYesInstance.beta (by dsimp only [k2OneLoopYesInstance]; decide)
  let W : (Reconf (⊤ : SimpleGraph (Fin 2)) k2OneLoop).Walk α β :=
    .cons (homRecoloringGraph_adj_of_ne (τ := z) 0 (by decide) (by decide))
      (.cons (homRecoloringGraph_adj_of_ne (τ := β) 1 (by decide) (by decide)) .nil)
  let hmin : ∀ {σ τ : toLoopHom (⊤ : SimpleGraph (Fin 2)) k2OneLoop},
      (Reconf (⊤ : SimpleGraph (Fin 2)) k2OneLoop).Walk σ τ → σ 0 ≠ τ 0 → σ 1 ≠ τ 1 →
      ∀ S : (Reconf (⊤ : SimpleGraph (Fin 2)) k2OneLoop).Walk σ τ, 2 ≤ S.length := by
    intro σ τ _ h0 h1 S; cases S with | nil => exact (h0 rfl).elim | cons hs S' => cases S' with
      | nil => exact absurd ((stepVertex_eq hs h0).symm.trans (stepVertex_eq hs h1)) (by decide)
      | cons _ _ => simp
  obtain ⟨hα, hβ, hy_m, hy_s⟩ :=
    inst_spec k2OneLoop_witness.2.2.2 _ _ 2 W rfl (hmin W (by decide) (by decide))
  refine ⟨hα, hβ, hy_m,
    fun hl ↦ k2OneLoop_witness.2.1 (mem_looplessHomReconfLanguage_iff.mp hl).1,
    fun hm ↦ ?_, (hy_s 2).mpr le_rfl,
    fun h ↦ by have := (hy_s 1).mp h; omega, fun h ↦ by have := (hy_s 0).mp h; omega⟩
  have hn := isHomColoring_iff.mp ((mem_homReconfLanguage_k2OneLoop_iff _ _ _).mp hm).1
    (u := 0) (v := 1) (by decide); revert hn; decide
/-- Connected `4`-vertex MNP graph with a self-loop (`{0, 1, 2}` triangle, `2 — 3`, `3 — 3`). -/
@[expose] def pawWithLoop : LoopGraph (Fin 4) where
  edgePairs := {p | ∃ e ∈ ([(0, 1), (1, 2), (2, 0), (2, 3), (3, 3)] : List (Fin 4 × Fin 4)),
      e = (p.1, p.2) ∨ e = (p.2, p.1)}
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
/-- Local decidable adjacency instance for `pawWithLoop`. -/
local instance instDecAdjPaw : DecidableRel pawWithLoop.Adj :=
  fun u v ↦ List.decidableBEx (fun e ↦ e = (u, v) ∨ e = (v, u)) _
/-- Looped MNP target witness: valid homomorphism pairs both inside and outside uniform
`homReconfLanguage`, with positive shortest distance `1`. -/
theorem pawWithLoop_language_witness :
    pawWithLoop.Connected ∧ ¬pawWithLoop.IsLoopless ∧ pawWithLoop.HasMonochromaticNeighborhood ∧
      ∃ I_yes I_no : HomReconfInstance,
        I_yes.target = ⟨4, pawWithLoop⟩ ∧ I_no.target = ⟨4, pawWithLoop⟩ ∧
        IsHomColoring I_yes.graph.2 I_yes.target.2 I_yes.alpha ∧
        IsHomColoring I_yes.graph.2 I_yes.target.2 I_yes.beta ∧
        IsHomColoring I_no.graph.2 I_no.target.2 I_no.alpha ∧
        IsHomColoring I_no.graph.2 I_no.target.2 I_no.beta ∧
        I_yes ∈ homReconfLanguage ∧ I_no ∉ homReconfLanguage ∧
        (I_yes, 1) ∈ shortestHomReconfLanguage ∧
        (I_yes, 0) ∉ shortestHomReconfLanguage := by
  have hpaw_mnp : pawWithLoop.HasMonochromaticNeighborhood := mnp_filter (by decide)
  let α_y : toLoopHom (⊤ : SimpleGraph (Fin 2)) pawWithLoop :=
    sgHom (fun | 0 => 3 | 1 => 2) (by decide)
  let β_y : toLoopHom (⊤ : SimpleGraph (Fin 2)) pawWithLoop := sgHom (fun _ ↦ 3) (by decide)
  let W_y : (Reconf (⊤ : SimpleGraph (Fin 2)) pawWithLoop).Walk α_y β_y :=
    .cons (homRecoloringGraph_adj_of_ne 1 (by decide) (by decide)) .nil
  have hge1 : ∀ {σ τ : toLoopHom (⊤ : SimpleGraph (Fin 2)) pawWithLoop}, σ 1 ≠ τ 1 →
      ∀ S : (Reconf (⊤ : SimpleGraph (Fin 2)) pawWithLoop).Walk σ τ, 1 ≤ S.length
    | _, _, h, .nil => (h rfl).elim | _, _, _, .cons _ _ => by simp
  obtain ⟨hyα, hyβ, hy_m, hy_s⟩ := inst_spec hpaw_mnp _ _ 1 W_y rfl (hge1 (by decide))
  let I_no : HomReconfInstance :=
    ⟨⟨4, pawWithLoop⟩, ⟨3, ⊤⟩, fun | 0 => 0 | 1 => 1 | 2 => 2, fun | 0 => 1 | 1 => 0 | 2 => 2⟩
  refine ⟨lg_conn (by decide : ∀ k : Fin 3, ∃ j : Fin 4, j.1 ≤ k.1 ∧ pawWithLoop.Adj j k.succ),
    fun hl ↦ pawWithLoop.isLoopless_iff.mp hl 3 (by decide),
    hpaw_mnp, _, I_no, rfl, rfl, hyα, hyβ,
    by rw [isHomColoring_iff]; dsimp only [I_no]; decide,
    by rw [isHomColoring_iff]; dsimp only [I_no]; decide, hy_m, fun hm ↦ ?_,
    (hy_s 1).mpr le_rfl, fun h ↦ by have := (hy_s 0).mp h; omega⟩
  obtain ⟨_, hα', hβ', hr⟩ := mem_homReconfLanguage_iff.mp hm
  refine no_reconf_of_inv (fun σ ↦ ∀ u, σ u = I_no.alpha u) (fun {σ σ₂} hσ hs ↦ ?_)
    (fun u ↦ hα'.toLoopHom_apply u) (fun h ↦ by
      have h0 := (hβ'.toLoopHom_apply 0).symm.trans (h 0)
      dsimp only [I_no] at h0; revert h0; decide) hr
  exfalso; obtain ⟨hd, hneq⟩ := stepVertex_spec hs
  exact hd ((hσ _).trans ((by decide : ∀ (v : Fin 3) (c : Fin 4),
    (∀ w : Fin 3, w ≠ v → pawWithLoop.Adj c (I_no.alpha w)) → c = I_no.alpha v)
    (stepVertex hs) (σ₂ (stepVertex hs)) fun w hw ↦
      hσ w ▸ hneq w hw ▸ mapSimpleAdj σ₂ hw.symm).symm)

end Papers.arxiv_1408_2812
end
