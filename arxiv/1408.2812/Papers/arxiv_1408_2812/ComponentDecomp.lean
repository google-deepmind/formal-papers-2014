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

public import Papers.arxiv_1408_2812.Characterization

/-!
# Homomorphism Reconfiguration: Connected-Component Decomposition

Formalizes the connected-component decomposition of $\Hom_1(G, H)$ and shortest reconfiguration
length on arbitrary finite simple graphs `G : SimpleGraph (Fin nG)` (possibly disconnected, with
isolated vertices, or `nG = 0`) for *Homomorphism reconfiguration via homotopy*
(`arXiv:1408.2812v2`, `homoReconf.tex`):

1. **Connected-component subgraphs and roots (`CompVertex`, `compSubgraph`,
   `compSubgraph_connected`, `restrictHom`, `IsCompRoot`, `compRoot`, `HasCompEdge`)**:
   connectedness of component subgraphs, minimum-index component roots, and isolated-vertex vs.
   edge-bearing component characterizations.
2. **Isolated-vertex recoloring (`isolated_homRecoloring_walk`)**: `0`- or `1`-step recoloring at
   isolated vertices via `recolorAt`.
3. **Component restriction and lifting (`restrictWalk`, `length_sum_restrictWalk`,
   `liftCompWalk`)**: additive walk-length partition across roots and lifting of component walks.
4. **Main decomposition theorems (`HasCompWalkLe`, `reachable_iff_forall_compRoot`,
   `exists_walk_length_le_iff_compRoots`, `exists_compWalk_eq_length_iff_min_dist`)**: reduces
   global reachability and shortest-walk bounds to componentwise homotopy realizability.

## Main declarations

- `Papers.arxiv_1408_2812.CompVertex`, `Papers.arxiv_1408_2812.compSubgraph`,
  `Papers.arxiv_1408_2812.compSubgraph_connected`, `Papers.arxiv_1408_2812.restrictHom`
- `Papers.arxiv_1408_2812.IsCompRoot`, `Papers.arxiv_1408_2812.compRoot`,
  `Papers.arxiv_1408_2812.compRoot_spec`, `Papers.arxiv_1408_2812.isCompRoot_iff_compRoot_eq`
- `Papers.arxiv_1408_2812.HasCompEdge`, `Papers.arxiv_1408_2812.exists_compSubgraph_adj_iff`,
  `Papers.arxiv_1408_2812.not_hasCompEdge_reachable_iff`,
  `Papers.arxiv_1408_2812.isolated_homRecoloring_walk`
- `Papers.arxiv_1408_2812.restrictWalk`, `Papers.arxiv_1408_2812.length_sum_restrictWalk`,
  `Papers.arxiv_1408_2812.liftCompWalk`, `Papers.arxiv_1408_2812.length_liftCompWalk`
- `Papers.arxiv_1408_2812.HasCompWalkLe`,
  `Papers.arxiv_1408_2812.reachable_iff_forall_compRoot`,
  `Papers.arxiv_1408_2812.exists_walk_length_le_iff_compRoots`,
  `Papers.arxiv_1408_2812.exists_compWalk_eq_length_iff_min_dist`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812v2`, March 2017): Section 2,
  lines 170–188 (reduction to connected components with edges) and Section 6, lines 501–656
  (Theorem 6.1 and Corollary 6.2 applied per edge-bearing component).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph

section ComponentPredicates
variable {nG : ℕ}

/-- Vertex subtype `{v : Fin nG // G.Reachable q v}` of the connected component of `q` in `G`. -/
abbrev CompVertex (G : SimpleGraph (Fin nG)) (q : Fin nG) : Type :=
  {v : Fin nG // G.Reachable q v}

/-- Induced subgraph of `G` on the connected component `CompVertex G q` of `q`. -/
abbrev compSubgraph (G : SimpleGraph (Fin nG)) (q : Fin nG) : SimpleGraph (CompVertex G q) :=
  G.induce {v : Fin nG | G.Reachable q v}

private lemma compSubgraph_reachable_of_walk {G : SimpleGraph (Fin nG)} {q a b : Fin nG}
    (p : G.Walk a b) (ha : G.Reachable q a) (hb : G.Reachable q b) :
    (compSubgraph G q).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact .refl _
  | cons hadj _ ih =>
    have hc : G.Reachable q _ := ha.trans hadj.reachable
    exact (show (compSubgraph G q).Adj ⟨_, ha⟩ ⟨_, hc⟩ from hadj).reachable.trans (ih hc hb)

/-- The induced subgraph `compSubgraph G q` on the connected component of `q` is connected. -/
theorem compSubgraph_connected (G : SimpleGraph (Fin nG)) (q : Fin nG) :
    (compSubgraph G q).Connected where
  preconnected u v := by
    obtain ⟨pu⟩ := u.2; obtain ⟨pv⟩ := v.2
    exact (compSubgraph_reachable_of_walk pu (.refl q) u.2).symm.trans
      (compSubgraph_reachable_of_walk pv (.refl q) v.2)
  nonempty := ⟨⟨q, .refl q⟩⟩

/-- Restrict an `H`-coloring `α : toLoopHom G H` to `compSubgraph G q`. -/
@[expose] def restrictHom {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}
    (α : toLoopHom G H) (q : Fin nG) : toLoopHom (compSubgraph G q) H :=
  ⟨fun v ↦ α v.1, fun _ _ hadj ↦ mapSimpleAdj α ((toLoopGraph_adj G _ _).mp hadj)⟩

theorem restrictHom_def {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}
    (α : toLoopHom G H) (q : Fin nG) :
    restrictHom α q =
      ⟨fun v ↦ α v.1, fun _ _ hadj ↦ mapSimpleAdj α ((toLoopGraph_adj G _ _).mp hadj)⟩ := by rfl

@[simp, grind =]
theorem restrictHom_apply {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}
    (α : toLoopHom G H) (q : Fin nG) (v : CompVertex G q) : restrictHom α q v = α v.1 := by rfl

/-- `q` is the canonical (minimum-index) root of its connected component in `G`. -/
def IsCompRoot (G : SimpleGraph (Fin nG)) (q : Fin nG) : Prop :=
  ∀ u : Fin nG, u < q → ¬G.Reachable q u

theorem isCompRoot_def (G : SimpleGraph (Fin nG)) (q : Fin nG) :
    IsCompRoot G q = (∀ u : Fin nG, u < q → ¬G.Reachable q u) := by rfl

@[simp, grind =]
theorem isCompRoot_iff {G : SimpleGraph (Fin nG)} {q : Fin nG} :
    IsCompRoot G q ↔ ∀ u : Fin nG, u < q → ¬G.Reachable q u := by rfl

/-- Classical decidability of `IsCompRoot G q` inside `Papers.arxiv_1408_2812`. -/
noncomputable scoped instance instDecidableIsCompRoot (G : SimpleGraph (Fin nG)) (q : Fin nG) :
    Decidable (IsCompRoot G q) := Classical.propDecidable _

/-- Minimum-index vertex reachable from `v` in `G` (the canonical root of `v`'s component). -/
noncomputable def compRoot (G : SimpleGraph (Fin nG)) (v : Fin nG) : Fin nG :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun u : Fin nG ↦ G.Reachable v u).min'
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl v⟩⟩

theorem compRoot_reachable (G : SimpleGraph (Fin nG)) (v : Fin nG) :
    G.Reachable v (compRoot G v) := by
  let _ := Classical.propDecidable
  let s : Finset (Fin nG) := Finset.univ.filter fun u : Fin nG ↦ G.Reachable v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl v⟩⟩
  change G.Reachable v (s.min' hs); exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2

theorem compRoot_le {G : SimpleGraph (Fin nG)} {v u : Fin nG} (h : G.Reachable v u) :
    compRoot G v ≤ u := by
  let _ := Classical.propDecidable
  let s : Finset (Fin nG) := Finset.univ.filter fun w : Fin nG ↦ G.Reachable v w
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl v⟩⟩
  change s.min' hs ≤ u; exact Finset.min'_le s u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)

theorem compRoot_isCompRoot (G : SimpleGraph (Fin nG)) (v : Fin nG) :
    IsCompRoot G (compRoot G v) :=
  isCompRoot_iff.mpr fun _ hlt hr ↦
    not_le_of_gt hlt (compRoot_le ((compRoot_reachable G v).trans hr))

theorem compRoot_eq_of_reachable {G : SimpleGraph (Fin nG)} {u v : Fin nG}
    (h : G.Reachable u v) : compRoot G u = compRoot G v :=
  le_antisymm (compRoot_le (h.trans (compRoot_reachable G v)))
    (compRoot_le (h.symm.trans (compRoot_reachable G u)))

/-- Specification of `compRoot`: reachable from `v`, satisfies `IsCompRoot`, and constant on
connected components. -/
theorem compRoot_spec (G : SimpleGraph (Fin nG)) (v : Fin nG) :
    G.Reachable v (compRoot G v) ∧ IsCompRoot G (compRoot G v) ∧
      ∀ u : Fin nG, G.Reachable u v → compRoot G u = compRoot G v :=
  ⟨compRoot_reachable G v, compRoot_isCompRoot G v, fun _ h ↦ compRoot_eq_of_reachable h⟩

theorem isCompRoot_iff_compRoot_eq (G : SimpleGraph (Fin nG)) (q : Fin nG) :
    IsCompRoot G q ↔ compRoot G q = q := by
  refine ⟨fun hq ↦ le_antisymm (compRoot_le (.refl q)) ?_, fun h ↦ h ▸ compRoot_isCompRoot G q⟩
  by_contra hnot; push Not at hnot; exact hq (compRoot G q) hnot (compRoot_reachable G q)

@[simp]
theorem compRoot_idem (G : SimpleGraph (Fin nG)) (v : Fin nG) :
    compRoot G (compRoot G v) = compRoot G v :=
  (isCompRoot_iff_compRoot_eq G (compRoot G v)).mp (compRoot_isCompRoot G v)

theorem reachable_iff_compRoot_eq {G : SimpleGraph (Fin nG)} {u v : Fin nG} :
    G.Reachable u v ↔ compRoot G u = compRoot G v :=
  ⟨compRoot_eq_of_reachable,
    fun h ↦ (compRoot_reachable G u).trans (h ▸ (compRoot_reachable G v).symm)⟩

/-- Predicate stating that `q` has an incident edge in `G` (`q`'s component has an edge). -/
def HasCompEdge (G : SimpleGraph (Fin nG)) (q : Fin nG) : Prop := ∃ v : Fin nG, G.Adj q v

theorem hasCompEdge_def (G : SimpleGraph (Fin nG)) (q : Fin nG) :
    HasCompEdge G q = (∃ v : Fin nG, G.Adj q v) := by rfl

@[simp, grind =]
theorem hasCompEdge_iff {G : SimpleGraph (Fin nG)} {q : Fin nG} :
    HasCompEdge G q ↔ ∃ v : Fin nG, G.Adj q v := by rfl

/-- Classical decidability of `HasCompEdge G q` inside `Papers.arxiv_1408_2812`. -/
noncomputable scoped instance instDecidableHasCompEdge (G : SimpleGraph (Fin nG)) (q : Fin nG) :
    Decidable (HasCompEdge G q) := Classical.propDecidable _

/-- The component subgraph `compSubgraph G q` has an edge iff `q` itself has an incident edge. -/
theorem exists_compSubgraph_adj_iff (G : SimpleGraph (Fin nG)) (q : Fin nG) :
    (∃ a b : CompVertex G q, (compSubgraph G q).Adj a b) ↔ HasCompEdge G q := by
  rw [hasCompEdge_iff]
  refine ⟨fun ⟨⟨a, ⟨p⟩⟩, b, hadj⟩ ↦ ?_, fun ⟨v, hadj⟩ ↦ ⟨⟨q, .refl q⟩, ⟨v, hadj.reachable⟩, hadj⟩⟩
  cases p with | nil => exact ⟨b.1, hadj⟩ | cons hq _ => exact ⟨_, hq⟩

/-- If `q` has no incident edge in `G`, then `q` is the unique vertex reachable from `q`. -/
theorem not_hasCompEdge_reachable_iff {G : SimpleGraph (Fin nG)} {q : Fin nG}
    (hno : ¬HasCompEdge G q) (v : Fin nG) : G.Reachable q v ↔ v = q := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun hv ↦ by subst hv; exact .refl v⟩
  cases p with | nil => rfl | cons hq _ => exact (hno ⟨_, hq⟩).elim

end ComponentPredicates

private def walkCast {V : Type*} {K : SimpleGraph V} {a a' b b' : V} (ha : a' = a) (hb : b' = b)
    (p : K.Walk a' b') : K.Walk a b := ha ▸ hb ▸ p
private lemma length_walkCast {V : Type*} {K : SimpleGraph V} {a a' b b' : V} (ha : a' = a)
    (hb : b' = b) (p : K.Walk a' b') : (walkCast ha hb p).length = p.length := by
  cases ha; cases hb; rfl
private lemma mem_support_walkCast {V : Type*} {K : SimpleGraph V} {a a' b b' x : V}
    (ha : a' = a) (hb : b' = b) (p : K.Walk a' b') :
    x ∈ (walkCast ha hb p).support ↔ x ∈ p.support := by cases ha; cases hb; rfl
private lemma one_le_length_of_ne {V : Type*} {K : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (p : K.Walk x y) : 1 ≤ p.length := by
  cases p with | nil => exact (hne rfl).elim | cons _ _ => simp

section RestrictAndLift
variable {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}

/-- When `q` is isolated in `G` and `α, β` agree away from `q`, `α` reconfigures to `β` in `0`
steps (`.nil` if `α q = β q`) or `1` step (`recolorAt` if `α q ≠ β q`), fixing all `w ≠ q`. -/
theorem isolated_homRecoloring_walk {q : Fin nG} (hno : ¬HasCompEdge G q) [DecidableEq W]
    (α β : toLoopHom G H) (heq : ∀ w : Fin nG, w ≠ q → α w = β w) :
    ∃ S : (homRecoloringGraph G H).Walk α β,
      S.length = (if α q = β q then 0 else 1) ∧
        ∀ σ ∈ S.support, ∀ w : Fin nG, w ≠ q → σ w = α w := by
  by_cases hq : α q = β q
  · have hαβ : α = β := LoopGraph.Hom.ext fun w ↦ if hw : w = q then hw ▸ hq else heq w hw
    refine ⟨walkCast rfl hαβ .nil, ?_, fun σ hσ _ _ ↦ ?_⟩
    · rw [length_walkCast, SimpleGraph.Walk.length_nil, ite_eq_left hq]
    · rw [mem_support_walkCast, SimpleGraph.Walk.support_nil, List.mem_singleton] at hσ; rw [hσ]
  · have hadj_vac : ∀ w : Fin nG, G.Adj q w → H.Adj (β q) (α w) := fun w hw ↦ (hno ⟨w, hw⟩).elim
    have hrec_eq : recolorAt α q (β q) hadj_vac = β := LoopGraph.Hom.ext fun w ↦ by
      by_cases hw : w = q
      · subst hw; exact recolorAt_apply_self α w (β w) hadj_vac
      · rw [recolorAt_apply_ne α (β q) hadj_vac hw]; exact heq w hw
    have hstep : (homRecoloringGraph G H).Adj α β :=
      hrec_eq ▸ homRecoloringGraph_adj_recolorAt α q (β q) hadj_vac hq
    refine ⟨.cons hstep .nil, ?_, fun σ hσ w hw ↦ ?_⟩
    · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, ite_eq_right hq]
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · rfl
      · exact (heq w hw).symm

private lemma restrictStep_adj {α γ : toLoopHom G H} {q : Fin nG}
    (hstep : (homRecoloringGraph G H).Adj α γ) (hu : G.Reachable q (stepVertex hstep)) :
    (homRecoloringGraph (compSubgraph G q) H).Adj (restrictHom α q) (restrictHom γ q) :=
  homRecoloringGraph_adj_of_ne ⟨stepVertex hstep, hu⟩ (stepVertex_spec hstep).1
    fun w hw ↦ (stepVertex_spec hstep).2 w.1 fun heq ↦ hw (Subtype.ext heq)

private lemma restrictHom_eq_of_not_reachable {α γ : toLoopHom G H} {q : Fin nG}
    (hstep : (homRecoloringGraph G H).Adj α γ) (hnu : ¬G.Reachable q (stepVertex hstep)) :
    restrictHom α q = restrictHom γ q :=
  LoopGraph.Hom.ext fun w ↦ (stepVertex_spec hstep).2 w.1 fun heq ↦ hnu (heq ▸ w.2)

/-- Restrict a reconfiguration walk `S` in $\Hom_1(G, H)$ to the connected component of `q`. -/
noncomputable def restrictWalk {α β : toLoopHom G H} :
    (homRecoloringGraph G H).Walk α β → ∀ q : Fin nG,
      (homRecoloringGraph (compSubgraph G q) H).Walk (restrictHom α q) (restrictHom β q)
  | .nil, _ => .nil
  | .cons hstep S, q =>
    let _ := Classical.propDecidable
    if hu : G.Reachable q (stepVertex hstep) then
      .cons (restrictStep_adj hstep hu) (restrictWalk S q)
    else walkCast (restrictHom_eq_of_not_reachable hstep hu).symm rfl (restrictWalk S q)

@[simp]
theorem length_restrictWalk_nil (α : toLoopHom G H) (q : Fin nG) :
    (restrictWalk (.nil : (homRecoloringGraph G H).Walk α α) q).length = 0 := by rfl

/-- Lower bound `(if α q = β q then 0 else 1) ≤ (restrictWalk S q).length` at any vertex `q`. -/
theorem ite_le_length_restrictWalk [DecidableEq W] {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β) (q : Fin nG) :
    (if α q = β q then 0 else 1) ≤ (restrictWalk S q).length := by
  by_cases hq : α q = β q
  · rw [ite_eq_left hq]; exact Nat.zero_le _
  · rw [ite_eq_right hq]
    exact one_le_length_of_ne
      (fun heq ↦ hq (DFunLike.congr_fun heq ⟨q, .refl q⟩)) (restrictWalk S q)

/-- Exact partition of reconfiguration steps across connected-component roots: the lengths of
`restrictWalk S q` over all roots `q` sum to `S.length`. -/
theorem length_sum_restrictWalk {α β : toLoopHom G H} (S : (homRecoloringGraph G H).Walk α β) :
    ∑ q ∈ Finset.univ.filter (IsCompRoot G), (restrictWalk S q).length = S.length := by
  induction S with
  | nil => simp
  | cons hstep S' ih =>
    have hr₀_mem : compRoot G (stepVertex hstep) ∈ Finset.univ.filter (IsCompRoot G) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, compRoot_isCompRoot G (stepVertex hstep)⟩
    have hr₀_pos : G.Reachable (compRoot G (stepVertex hstep)) (stepVertex hstep) :=
      (compRoot_reachable G (stepVertex hstep)).symm
    have hfirst : (restrictWalk (.cons hstep S') (compRoot G (stepVertex hstep))).length =
        (restrictWalk S' (compRoot G (stepVertex hstep))).length + 1 := by
      simp only [restrictWalk, hr₀_pos, ↓reduceDIte, SimpleGraph.Walk.length_cons]
    have herase :
        ∑ q ∈ (Finset.univ.filter (IsCompRoot G)).erase (compRoot G (stepVertex hstep)),
          (restrictWalk (.cons hstep S') q).length =
        ∑ q ∈ (Finset.univ.filter (IsCompRoot G)).erase (compRoot G (stepVertex hstep)),
          (restrictWalk S' q).length := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
      have hq_root := (isCompRoot_iff_compRoot_eq G q).mp (Finset.mem_filter.mp hq_mem).2
      have hnu : ¬G.Reachable q (stepVertex hstep) := fun hreach ↦
        hq_ne (hq_root.symm.trans (compRoot_eq_of_reachable hreach))
      simp only [restrictWalk, hnu, ↓reduceDIte, length_walkCast]
    rw [← Finset.add_sum_erase (Finset.univ.filter (IsCompRoot G)) _ hr₀_mem, hfirst, herase]
    have hsum' := Finset.add_sum_erase (Finset.univ.filter (IsCompRoot G))
      (fun q ↦ (restrictWalk S' q).length) hr₀_mem
    rw [SimpleGraph.Walk.length_cons]; omega

theorem sum_ite_isCompRoot_length_restrictWalk {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β) :
    (∑ q : Fin nG, if IsCompRoot G q then (restrictWalk S q).length else 0) = S.length := by
  rw [← Finset.sum_filter, length_sum_restrictWalk]

private noncomputable def extendCompHom (base : toLoopHom G H) (q : Fin nG)
    (φ : toLoopHom (compSubgraph G q) H) : toLoopHom G H :=
  let _ := Classical.propDecidable
  ⟨fun v ↦ if hv : G.Reachable q v then φ ⟨v, hv⟩ else base v, fun {x y} hxy ↦ by
    have hadj : G.Adj x y := (toLoopGraph_adj G x y).mp hxy
    by_cases hx : G.Reachable q x
    · have hy : G.Reachable q y := hx.trans hadj.reachable
      simp only [hx, hy, ↓reduceDIte]; exact mapSimpleAdj φ hadj
    · have hy : ¬G.Reachable q y := fun hy ↦ hx (hy.trans hadj.symm.reachable)
      simp only [hx, hy, ↓reduceDIte]; exact mapSimpleAdj base hadj⟩

private lemma extendCompHom_apply_pos (base : toLoopHom G H) (q : Fin nG)
    (φ : toLoopHom (compSubgraph G q) H) {v : Fin nG} (hv : G.Reachable q v) :
    extendCompHom base q φ v = φ ⟨v, hv⟩ := by
  let _ := Classical.propDecidable
  change (if hv' : G.Reachable q v then φ ⟨v, hv'⟩ else base v) = φ ⟨v, hv⟩
  simp only [hv, ↓reduceDIte]

private lemma extendCompHom_apply_neg (base : toLoopHom G H) (q : Fin nG)
    (φ : toLoopHom (compSubgraph G q) H) {v : Fin nG} (hv : ¬G.Reachable q v) :
    extendCompHom base q φ v = base v := by
  let _ := Classical.propDecidable
  change (if hv' : G.Reachable q v then φ ⟨v, hv'⟩ else base v) = base v
  simp only [hv, ↓reduceDIte]

private lemma extendCompHom_adj (base : toLoopHom G H) (q : Fin nG)
    {φ ψ : toLoopHom (compSubgraph G q) H}
    (hstep : (homRecoloringGraph (compSubgraph G q) H).Adj φ ψ) :
    (homRecoloringGraph G H).Adj (extendCompHom base q φ) (extendCompHom base q ψ) := by
  let u := stepVertex hstep
  refine homRecoloringGraph_adj_of_ne u.1 ?_ fun w hw ↦ ?_
  · rw [extendCompHom_apply_pos base q φ u.2, extendCompHom_apply_pos base q ψ u.2]
    exact (stepVertex_spec hstep).1
  · by_cases hr : G.Reachable q w
    · rw [extendCompHom_apply_pos base q φ hr, extendCompHom_apply_pos base q ψ hr]
      exact (stepVertex_spec hstep).2 ⟨w, hr⟩ fun heq ↦ hw (congrArg Subtype.val heq)
    · rw [extendCompHom_apply_neg base q φ hr, extendCompHom_apply_neg base q ψ hr]

private noncomputable def mapExtendWalk (base : toLoopHom G H) (q : Fin nG)
    {φ ψ : toLoopHom (compSubgraph G q) H} :
    (homRecoloringGraph (compSubgraph G q) H).Walk φ ψ →
      (homRecoloringGraph G H).Walk (extendCompHom base q φ) (extendCompHom base q ψ)
  | .nil => .nil
  | .cons hstep S => .cons (extendCompHom_adj base q hstep) (mapExtendWalk base q S)

private lemma length_mapExtendWalk (base : toLoopHom G H) (q : Fin nG)
    {φ ψ : toLoopHom (compSubgraph G q) H}
    (S : (homRecoloringGraph (compSubgraph G q) H).Walk φ ψ) :
    (mapExtendWalk base q S).length = S.length := by
  induction S with | nil => rfl | cons _ _ ih => simp [mapExtendWalk, ih]

/-- Lift a component reconfiguration walk `S_q` on `compSubgraph G q` between the restrictions of
`σ` and `τ` (which agree outside `CompVertex G q`) to a walk in $\Hom_1(G, H)$. -/
noncomputable def liftCompWalk {q : Fin nG} {σ τ : toLoopHom G H}
    (hagree : ∀ v : Fin nG, ¬G.Reachable q v → σ v = τ v)
    (S_q : (homRecoloringGraph (compSubgraph G q) H).Walk (restrictHom σ q) (restrictHom τ q)) :
    (homRecoloringGraph G H).Walk σ τ :=
  walkCast
    (LoopGraph.Hom.ext fun v ↦ by
      by_cases hv : G.Reachable q v
      · exact extendCompHom_apply_pos σ q (restrictHom σ q) hv
      · exact extendCompHom_apply_neg σ q (restrictHom σ q) hv)
    (LoopGraph.Hom.ext fun v ↦ by
      by_cases hv : G.Reachable q v
      · exact extendCompHom_apply_pos σ q (restrictHom τ q) hv
      · exact (extendCompHom_apply_neg σ q (restrictHom τ q) hv).trans (hagree v hv))
    (mapExtendWalk σ q S_q)

@[simp]
theorem length_liftCompWalk {q : Fin nG} {σ τ : toLoopHom G H}
    (hagree : ∀ v : Fin nG, ¬G.Reachable q v → σ v = τ v)
    (S_q : (homRecoloringGraph (compSubgraph G q) H).Walk (restrictHom σ q) (restrictHom τ q)) :
    (liftCompWalk hagree S_q).length = S_q.length := by
  dsimp only [liftCompWalk]; rw [length_walkCast, length_mapExtendWalk]

end RestrictAndLift

section MainDecomposition

/-- Componentwise step-bound predicate at `q`: if `q`'s component has an edge, there is a walk in
$\Hom_1(G[C_q], H)$ of length `≤ k`; otherwise `(if α q = β q then 0 else 1) ≤ k`. -/
def HasCompWalkLe {nG : ℕ} (G : SimpleGraph (Fin nG)) {W : Type*} [DecidableEq W]
    (H : LoopGraph W) (α β : toLoopHom G H) (q : Fin nG) (k : ℕ) : Prop :=
  if HasCompEdge G q then
    ∃ S : (homRecoloringGraph (compSubgraph G q) H).Walk (restrictHom α q) (restrictHom β q),
      S.length ≤ k
  else (if α q = β q then 0 else 1) ≤ k

theorem hasCompWalkLe_def {nG : ℕ} (G : SimpleGraph (Fin nG)) {W : Type*} [DecidableEq W]
    (H : LoopGraph W) (α β : toLoopHom G H) (q : Fin nG) (k : ℕ) :
    HasCompWalkLe G H α β q k =
      (if HasCompEdge G q then
        ∃ S : (homRecoloringGraph (compSubgraph G q) H).Walk (restrictHom α q) (restrictHom β q),
          S.length ≤ k
      else (if α q = β q then 0 else 1) ≤ k) := by rfl

theorem hasCompWalkLe_of_hasCompEdge {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*}
    [DecidableEq W] {H : LoopGraph W} {α β : toLoopHom G H} {q : Fin nG}
    (hedge : HasCompEdge G q) {k : ℕ} :
    HasCompWalkLe G H α β q k ↔
      ∃ S : (homRecoloringGraph (compSubgraph G q) H).Walk (restrictHom α q) (restrictHom β q),
        S.length ≤ k := by rw [hasCompWalkLe_def, ite_eq_left hedge]

theorem hasCompWalkLe_of_not_hasCompEdge {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*}
    [DecidableEq W] {H : LoopGraph W} {α β : toLoopHom G H} {q : Fin nG}
    (hno : ¬HasCompEdge G q) {k : ℕ} :
    HasCompWalkLe G H α β q k ↔ (if α q = β q then 0 else 1) ≤ k := by
  rw [hasCompWalkLe_def, ite_eq_right hno]

private noncomputable def interpHom {nG : ℕ} (G : SimpleGraph (Fin nG)) {W : Type*}
    {H : LoopGraph W} (α β : toLoopHom G H) (m : ℕ) : toLoopHom G H :=
  ⟨fun v ↦ if (compRoot G v).1 < m then β v else α v, fun {x y} hxy ↦ by
    have hadj : G.Adj x y := (toLoopGraph_adj G x y).mp hxy
    rw [compRoot_eq_of_reachable hadj.reachable]
    split_ifs
    · exact mapSimpleAdj β hadj
    · exact mapSimpleAdj α hadj⟩

private lemma interpHom_apply_unchanged {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*}
    {H : LoopGraph W} (α β : toLoopHom G H) {m : ℕ} {v : Fin nG} (hne : (compRoot G v).1 ≠ m) :
    interpHom G α β m v = interpHom G α β (m + 1) v := by
  change (if (compRoot G v).1 < m then β v else α v) =
    if (compRoot G v).1 < m + 1 then β v else α v
  by_cases hlt : (compRoot G v).1 < m
  · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
  · rw [ite_eq_right hlt, ite_eq_right (by omega)]

private lemma exists_interpHom_step {nG : ℕ} (G : SimpleGraph (Fin nG)) {W : Type*}
    [DecidableEq W] (H : LoopGraph W) (α β : toLoopHom G H) (len : Fin nG → ℕ)
    (hlen : ∀ q : Fin nG, IsCompRoot G q → HasCompWalkLe G H α β q (len q))
    {m : ℕ} (hm : m < nG) :
    ∃ S : (homRecoloringGraph G H).Walk (interpHom G α β m) (interpHom G α β (m + 1)),
      S.length ≤ (if IsCompRoot G ⟨m, hm⟩ then len ⟨m, hm⟩ else 0) := by
  let q : Fin nG := ⟨m, hm⟩
  by_cases hq : IsCompRoot G q
  · rw [ite_eq_left hq]
    have hq_eq : compRoot G q = q := (isCompRoot_iff_compRoot_eq G q).mp hq
    have hσ_in : ∀ v : Fin nG, G.Reachable q v → interpHom G α β m v = α v := fun v hv ↦ by
      have hr : (compRoot G v).1 = m :=
        congrArg Fin.val ((compRoot_eq_of_reachable hv).symm.trans hq_eq)
      change (if (compRoot G v).1 < m then β v else α v) = α v
      rw [hr]; exact ite_eq_right (Nat.lt_irrefl m)
    have hτ_in : ∀ v : Fin nG, G.Reachable q v → interpHom G α β (m + 1) v = β v := fun v hv ↦ by
      have hr : (compRoot G v).1 = m :=
        congrArg Fin.val ((compRoot_eq_of_reachable hv).symm.trans hq_eq)
      change (if (compRoot G v).1 < m + 1 then β v else α v) = β v
      rw [hr]; exact ite_eq_left (Nat.lt_succ_self m)
    have hagree_out : ∀ v : Fin nG, ¬G.Reachable q v →
        interpHom G α β m v = interpHom G α β (m + 1) v := fun v hv ↦
      interpHom_apply_unchanged α β fun heq ↦
        hv (reachable_iff_compRoot_eq.mpr (hq_eq.trans (Fin.ext (b := q) heq).symm))
    by_cases hedge : HasCompEdge G q
    · obtain ⟨S_q, hS_le⟩ := (hasCompWalkLe_of_hasCompEdge hedge).mp (hlen q hq)
      have hres_σ : restrictHom α q = restrictHom (interpHom G α β m) q :=
        LoopGraph.Hom.ext fun v ↦ (hσ_in v.1 v.2).symm
      have hres_τ : restrictHom β q = restrictHom (interpHom G α β (m + 1)) q :=
        LoopGraph.Hom.ext fun v ↦ (hτ_in v.1 v.2).symm
      refine ⟨liftCompWalk hagree_out (walkCast hres_σ hres_τ S_q), ?_⟩
      rw [length_liftCompWalk, length_walkCast]; exact hS_le
    · have hle_iso := (hasCompWalkLe_of_not_hasCompEdge hedge).mp (hlen q hq)
      obtain ⟨S_iso, hS_len, _⟩ := isolated_homRecoloring_walk hedge (interpHom G α β m)
        (interpHom G α β (m + 1)) fun w hw ↦
          hagree_out w fun hr ↦ hw ((not_hasCompEdge_reachable_iff hedge w).mp hr)
      refine ⟨S_iso, ?_⟩
      rw [hS_len, hσ_in q (.refl q), hτ_in q (.refl q)]; exact hle_iso
  · rw [ite_eq_right hq]
    have heq : interpHom G α β m = interpHom G α β (m + 1) := LoopGraph.Hom.ext fun v ↦
      interpHom_apply_unchanged α β fun hv_eq ↦
        hq ((Fin.ext (b := q) hv_eq) ▸ compRoot_isCompRoot G v)
    refine ⟨walkCast rfl heq .nil, ?_⟩; rw [length_walkCast, SimpleGraph.Walk.length_nil]

private lemma exists_interpHom_walk {nG : ℕ} (G : SimpleGraph (Fin nG)) {W : Type*}
    [DecidableEq W] (H : LoopGraph W) (α β : toLoopHom G H) (len : Fin nG → ℕ)
    (hlen : ∀ q : Fin nG, IsCompRoot G q → HasCompWalkLe G H α β q (len q)) :
    ∀ (m : ℕ), m ≤ nG →
      ∃ S : (homRecoloringGraph G H).Walk (interpHom G α β 0) (interpHom G α β m),
        S.length ≤ ∑ q : Fin nG, if q.1 < m then (if IsCompRoot G q then len q else 0) else 0
  | 0, _ => ⟨.nil, by simp⟩
  | m + 1, hm => by
    obtain ⟨S₁, h₁⟩ := exists_interpHom_walk G H α β len hlen m (Nat.le_of_succ_le hm)
    obtain ⟨S₂, h₂⟩ := exists_interpHom_step G H α β len hlen hm
    refine ⟨S₁.append S₂, ?_⟩; rw [SimpleGraph.Walk.length_append]
    let f : Fin nG → ℕ := fun q ↦ if IsCompRoot G q then len q else 0
    let q₀ : Fin nG := ⟨m, hm⟩
    have hsplit : (∑ q : Fin nG, if q.1 < m + 1 then f q else 0) =
        (∑ q : Fin nG, if q.1 < m then f q else 0) +
          ∑ q : Fin nG, if q = q₀ then f q₀ else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hqq : q = q₀
      · subst hqq
        rw [ite_eq_left (Nat.lt_succ_self m), ite_eq_right (Nat.lt_irrefl m), ite_eq_left rfl,
          zero_add]
      · have _ : q.1 ≠ m := fun hv ↦ hqq (Fin.ext hv)
        rw [ite_eq_right hqq, add_zero]
        by_cases hlt : q.1 < m
        · rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt]
        · rw [ite_eq_right (by omega), ite_eq_right hlt]
    have hsingle : (∑ q : Fin nG, if q = q₀ then f q₀ else 0) = f q₀ := by simp
    change S₁.length + S₂.length ≤ ∑ q : Fin nG, if q.1 < m + 1 then f q else 0
    rw [hsplit, hsingle]; exact Nat.add_le_add h₁ h₂

/-- **Bounded-length component decomposition**: `α` reaches `β` in at most `ℓ` steps in
$\Hom_1(G, H)$ iff there exist component step bounds `len q` satisfying `HasCompWalkLe` at each
root `q` whose sum over roots is at most `ℓ`. -/
theorem exists_walk_length_le_iff_compRoots {nG : ℕ} (G : SimpleGraph (Fin nG)) {W : Type*}
    [DecidableEq W] (H : LoopGraph W) (α β : toLoopHom G H) (ℓ : ℕ) :
    (∃ S : (homRecoloringGraph G H).Walk α β, S.length ≤ ℓ) ↔
      ∃ len : Fin nG → ℕ,
        (∀ q : Fin nG, IsCompRoot G q → HasCompWalkLe G H α β q (len q)) ∧
        (∑ q : Fin nG, if IsCompRoot G q then len q else 0) ≤ ℓ := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨fun q ↦ (restrictWalk S q).length, fun q _ ↦ ?_, ?_⟩
    · by_cases hedge : HasCompEdge G q
      · exact (hasCompWalkLe_of_hasCompEdge hedge).mpr ⟨restrictWalk S q, le_rfl⟩
      · exact (hasCompWalkLe_of_not_hasCompEdge hedge).mpr (ite_le_length_restrictWalk S q)
    · rw [sum_ite_isCompRoot_length_restrictWalk S]; exact hS
  · rintro ⟨len, hlen, hsum⟩
    obtain ⟨S₀, hS₀⟩ := exists_interpHom_walk G H α β len hlen nG le_rfl
    have h0 : interpHom G α β 0 = α := LoopGraph.Hom.ext fun v ↦ by
      change (if (compRoot G v).1 < 0 then β v else α v) = α v
      exact ite_eq_right (Nat.not_lt_zero _)
    have hn : interpHom G α β nG = β := LoopGraph.Hom.ext fun v ↦ by
      change (if (compRoot G v).1 < nG then β v else α v) = β v
      exact ite_eq_left (compRoot G v).2
    have hsum_eq :
        (∑ q : Fin nG, if q.1 < nG then (if IsCompRoot G q then len q else 0) else 0) =
        ∑ q : Fin nG, if IsCompRoot G q then len q else 0 :=
      Finset.sum_congr rfl fun q _ ↦ ite_eq_left q.2
    refine ⟨walkCast h0 hn S₀, ?_⟩
    rw [length_walkCast]; exact (hsum_eq ▸ hS₀).trans hsum

/-- **Reachability component decomposition**: `α` and `β` are connected in $\Hom_1(G, H)$ iff
their restrictions are connected in $\Hom_1(G[C_q], H)$ for every edge-bearing component root `q`
(isolated vertices never obstruct reachability). -/
theorem reachable_iff_forall_compRoot {nG : ℕ} (G : SimpleGraph (Fin nG)) {W : Type*}
    (H : LoopGraph W) (α β : toLoopHom G H) :
    (homRecoloringGraph G H).Reachable α β ↔
      ∀ q : Fin nG, IsCompRoot G q → HasCompEdge G q →
        (homRecoloringGraph (compSubgraph G q) H).Reachable
          (restrictHom α q) (restrictHom β q) := by
  refine ⟨fun ⟨S⟩ q _ _ ↦ ⟨restrictWalk S q⟩, fun h ↦ ?_⟩
  classical
  have hcomp : ∀ q : Fin nG, ∃ k : ℕ, IsCompRoot G q → HasCompWalkLe G H α β q k := fun q ↦ by
    by_cases hq : IsCompRoot G q
    · by_cases hedge : HasCompEdge G q
      · obtain ⟨S_q⟩ := h q hq hedge
        exact ⟨S_q.length, fun _ ↦ (hasCompWalkLe_of_hasCompEdge hedge).mpr ⟨S_q, le_rfl⟩⟩
      · exact ⟨1, fun _ ↦ (hasCompWalkLe_of_not_hasCompEdge hedge).mpr (by split_ifs <;> omega)⟩
    · exact ⟨0, fun hq' ↦ (hq hq').elim⟩
  let len : Fin nG → ℕ := fun q ↦ Classical.choose (hcomp q)
  obtain ⟨S, _⟩ := (exists_walk_length_le_iff_compRoots G H α β
      (∑ q : Fin nG, if IsCompRoot G q then len q else 0)).mpr
    ⟨len, fun q hq ↦ Classical.choose_spec (hcomp q) hq, le_rfl⟩
  exact ⟨S⟩

/-- **Homotopy characterization of component step bounds**: under `HasMonochromaticNeighborhood`
on an edge-bearing component `CompVertex G q`, `HasCompWalkLe G H α β q k` holds iff there is a
realizable reduced walk `Q : ReducedWalk H (α q) (β q)` at `⟨q, .refl q⟩` whose canonical vertex
target lengths sum to at most `2 * k`. -/
theorem exists_compWalk_eq_length_iff_min_dist {nG : ℕ} (G : SimpleGraph (Fin nG)) {W : Type*}
    [DecidableEq W] {H : LoopGraph W} (hmnp : H.HasMonochromaticNeighborhood)
    (α β : toLoopHom G H) (q : Fin nG) [Fintype (CompVertex G q)]
    (hedge_q : HasCompEdge G q) (k : ℕ) :
    HasCompWalkLe G H α β q k ↔
      ∃ Q : ReducedWalk H (α q) (β q),
        IsRealizable hmnp (compSubgraph_connected G q)
          ((exists_compSubgraph_adj_iff G q).mpr hedge_q)
          (restrictHom α q) (restrictHom β q) ⟨q, .refl q⟩ Q ∧
        (∑ v : CompVertex G q,
          (canonicalVertexTarget (compSubgraph_connected G q)
            (restrictHom α q) (restrictHom β q) ⟨q, .refl q⟩ Q v).walk.length) ≤ 2 * k := by
  rw [hasCompWalkLe_of_hasCompEdge hedge_q]
  constructor
  · rintro ⟨S, hS⟩
    let Q : ReducedWalk H (α q) (β q) := ReducedWalk.ofWalk
      (vertexWalk hmnp (compSubgraph_connected G q)
        ((exists_compSubgraph_adj_iff G q).mpr hedge_q) S ⟨q, .refl q⟩)
    refine ⟨Q, isRealizable_iff.mpr ⟨S, rfl⟩, ?_⟩
    have hle := two_mul_length_ge_sum_canonicalVertexTarget hmnp (compSubgraph_connected G q)
      ((exists_compSubgraph_adj_iff G q).mpr hedge_q) S ⟨q, .refl q⟩ (Q := Q) rfl
    omega
  · rintro ⟨Q, hreal, hsum⟩
    obtain ⟨hvalid, heven, htight⟩ := (isRealizable_iff_characterization hmnp
      (compSubgraph_connected G q) ((exists_compSubgraph_adj_iff G q).mpr hedge_q)
      (restrictHom α q) (restrictHom β q) ⟨q, .refl q⟩ Q).mp hreal
    have h2len := two_mul_length_buildRecoloringWalk hmnp (compSubgraph_connected G q)
      ((exists_compSubgraph_adj_iff G q).mpr hedge_q)
      (restrictHom α q) (restrictHom β q) ⟨q, .refl q⟩ Q hvalid heven htight
    exact ⟨buildRecoloringWalk hmnp (compSubgraph_connected G q)
      ((exists_compSubgraph_adj_iff G q).mpr hedge_q)
      (restrictHom α q) (restrictHom β q) ⟨q, .refl q⟩ Q hvalid heven htight, by omega⟩

end MainDecomposition

end Papers.arxiv_1408_2812

end
