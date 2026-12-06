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

/-!
# Homomorphism Reconfiguration: Homotopy Characterization and Shortest Sequences

Formalizes Theorem 6.1 and Corollary 6.2 of *Homomorphism reconfiguration via homotopy*
(`arXiv:1408.2812v2`, `homoReconf.tex`): edge precedence orientation
and $2$-edge tail subrelation preservation (`TargetPrecedes`), acyclicity and topological rank via
$\alpha$-tight closed walks (`targetRank`), synthesis of non-backtracking recoloring walks
(`buildRecoloringWalk`, `isRealizable_iff_characterization`), and non-backtracking of shortest
reconfiguration sequences (`vertexWalk_isReduced_of_shortest`).

## Main declarations

- `Papers.arxiv_1408_2812.TargetPrecedes`, `Papers.arxiv_1408_2812.targetRank`,
  `Papers.arxiv_1408_2812.targetPrecedes_iff_not_symm`,
  `Papers.arxiv_1408_2812.tail_snd_eq_of_targetPrecedes`,
  `Papers.arxiv_1408_2812.not_transGen_targetPrecedes_self`,
  `Papers.arxiv_1408_2812.targetRank_lt_of_targetPrecedes`
- `Papers.arxiv_1408_2812.buildRecoloringWalk`,
  `Papers.arxiv_1408_2812.isRealizable_iff_characterization`,
  `Papers.arxiv_1408_2812.exists_walk_reduced_length_le`,
  `Papers.arxiv_1408_2812.vertexWalk_isReduced_of_shortest`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812v2`, March 2017):
  lines 501–635 (Theorem 6.1, `\label{thm:characterization}`) and lines 641–656
  (Corollary 6.2, `\label{cor:shortestIsNonbacktracking}`).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph

section Characterization
variable {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}

private def walkThd {a b : W} : H.Walk a b → W | .nil => a | .cons _ q => q.snd
private lemma eq_of_walk_nil {a b : W} {p : H.Walk a b} (hp : p.Nil) : a = b := by
  cases p with | nil => rfl | cons _ _ => exact hp.elim
private lemma nil_of_length_eq_zero {a b : W} {p : H.Walk a b} (h : p.length = 0) : p.Nil := by
  cases p with | nil => exact trivial | cons _ _ => simp at h
private lemma walk_eq_nil_of_nil {a : W} {p : H.Walk a a} (hp : p.Nil) : p = .nil := by
  rw [← LoopGraph.Walk.length_eq_zero_iff]; cases p with | nil => rfl | cons _ _ => exact hp.elim

private lemma even_walk_cases {a b : W} (p : H.Walk a b) (heven : Even p.length) :
    p.Nil ∨ ∃ (c₁ : H.Adj a p.snd) (c₂ : H.Adj p.snd (walkThd p)) (t : H.Walk (walkThd p) b),
      p = .cons c₁ (.cons c₂ t) ∧ Even t.length := by
  match p with
  | .nil => exact Or.inl trivial
  | .cons _ .nil =>
    rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_nil] at heven; simp at heven
  | .cons c₁ (.cons c₂ t) =>
    rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons, Nat.even_add_one,
      Nat.even_add_one, not_not] at heven; exact Or.inr ⟨c₁, c₂, t, rfl, heven⟩

private lemma reduce_cons_cons_append_edge {a m c b y : W} (c₁ : H.Adj a m) (c₂ : H.Adj m c)
    (e₂ : H.Adj b y) (t : H.Walk c b) (hp : (LoopGraph.Walk.cons c₁ (.cons c₂ t)).IsReduced) :
    ((LoopGraph.Walk.cons c₁ (.cons c₂ t)).append (.cons e₂ .nil)).reduce =
      .cons c₁ (((LoopGraph.Walk.cons c₂ t).append (.cons e₂ .nil)).reduce) := by
  have hrw : ∀ {x z : W} (h : H.Adj x z) (q : H.Walk z y),
      (LoopGraph.Walk.cons h q).reduce = (LoopGraph.Walk.cons h q.reduce).reduce := fun h q ↦ by
    simpa using (LoopGraph.Walk.reduce_append_right (.cons h .nil) q).symm
  induction t generalizing a m with
  | nil =>
    obtain ⟨hac, _⟩ := (LoopGraph.Walk.isReduced_cons_cons_iff c₁ c₂ .nil).mp hp
    rw [LoopGraph.Walk.cons_append, LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append, hrw]
    by_cases hmy : m = y
    · subst hmy; rw [Subsingleton.elim e₂ (H.adj_symm c₂), LoopGraph.Walk.reduce_cons_cancel,
        LoopGraph.Walk.reduce_nil, LoopGraph.Walk.reduce_cons_nil]
    · have hred₂ := (LoopGraph.Walk.isReduced_cons_cons_iff c₂ e₂ .nil).mpr
        ⟨hmy, LoopGraph.Walk.isReduced_cons_nil e₂⟩
      rw [LoopGraph.Walk.reduce_eq_self_of_isReduced hred₂,
        LoopGraph.Walk.reduce_cons_of_ne c₁ c₂ hred₂ hac]
  | cons t₁ t' ih =>
    obtain ⟨hac, hp₂⟩ := (LoopGraph.Walk.isReduced_cons_cons_iff c₁ c₂ (.cons t₁ t')).mp hp
    have hrec := ih c₂ t₁ e₂ hp₂
    rw [LoopGraph.Walk.cons_append, hrw, hrec,
      LoopGraph.Walk.reduce_cons_of_ne c₁ c₂ (hrec ▸ LoopGraph.Walk.isReduced_reduce _) hac]

/-- Edge precedence `u → v`: `u ~ v`, nonempty $S_u, S_v$, and $S_u.\text{snd} = \alpha(v)$. -/
def TargetPrecedes (hconn : G.Connected) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) (u v : V) : Prop :=
  G.Adj u v ∧ ¬(canonicalVertexTarget hconn α β q Q u).walk.Nil ∧
    ¬(canonicalVertexTarget hconn α β q Q v).walk.Nil ∧
    (canonicalVertexTarget hconn α β q Q u).walk.snd = α v

theorem targetPrecedes_def (hconn : G.Connected) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) (u v : V) :
    TargetPrecedes hconn α β q Q u v = (G.Adj u v ∧
      ¬(canonicalVertexTarget hconn α β q Q u).walk.Nil ∧
      ¬(canonicalVertexTarget hconn α β q Q v).walk.Nil ∧
      (canonicalVertexTarget hconn α β q Q u).walk.snd = α v) := by rfl

@[simp, grind =]
theorem targetPrecedes_iff {hconn : G.Connected} {α β : toLoopHom G H} {q : V}
    {Q : LoopGraph.ReducedWalk H (α q) (β q)} {u v : V} :
    TargetPrecedes hconn α β q Q u v ↔ G.Adj u v ∧
      ¬(canonicalVertexTarget hconn α β q Q u).walk.Nil ∧
      ¬(canonicalVertexTarget hconn α β q Q v).walk.Nil ∧
      (canonicalVertexTarget hconn α β q Q u).walk.snd = α v := by rfl

/-- Topological rank of `v` in `TargetPrecedes` (cardinality of strict `TransGen` ancestors). -/
noncomputable def targetRank [Fintype V] (hconn : G.Connected) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) (v : V) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun u ↦ Relation.TransGen (TargetPrecedes hconn α β q Q) u v).card

theorem targetRank_def [Fintype V] (hconn : G.Connected) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) (v : V) :
    targetRank hconn α β q Q v =
      let _ := Classical.propDecidable
      (Finset.univ.filter fun u ↦ Relation.TransGen (TargetPrecedes hconn α β q Q) u v).card := by
  rfl

private lemma reduce_cons_cons_nil_of_nil_left {x a b y : W} (e₁ : H.Adj x a) (e₂ : H.Adj b y)
    (p : H.Walk a b) (hp : p.Nil) :
    ∃ f₂ : H.Adj a y, (LoopGraph.Walk.cons e₁ ((p.append (.cons e₂ .nil)).reduce)).reduce =
      (LoopGraph.Walk.cons e₁ (.cons f₂ .nil)).reduce := by
  cases p with | nil => exact ⟨e₂, by simp⟩ | cons _ _ => exact hp.elim
private lemma reduce_cons_two_length_zero {z₁ z₂ m : W} (hz : z₁ = z₂)
    (g₁ : H.Adj z₁ m) (g₂ : H.Adj m z₂) :
    ((LoopGraph.Walk.cons g₁ (.cons g₂ .nil)).reduce).length = 0 := by
  subst hz; rw [Subsingleton.elim g₂ (H.adj_symm g₁), LoopGraph.Walk.reduce_cons_cancel,
    LoopGraph.Walk.reduce_nil, LoopGraph.Walk.length_nil]
private lemma walk_cons_of_length_succ {a b : V} {n : ℕ} :
    ∀ (P : G.Walk a b), P.length = n + 1 →
      ∃ (y : V) (hadj : G.Adj a y) (P' : G.Walk y b), P = .cons hadj P'
  | .nil, h => by simp at h
  | .cons hadj P', _ => ⟨_, hadj, P', rfl⟩
private lemma exists_walk_of_tightDartPath (α : toLoopHom G H) :
    ∀ (n : ℕ) {e₁ e₂ : V × V}, TightDartPath G H α e₁ e₂ (n + 1) →
      ∃ P : G.Walk e₁.1 e₂.1, P.length = n + 1 ∧ (mapWalk α P).IsReduced ∧
        (mapWalk α P).snd = α e₁.2 ∧ (mapWalk α P).penultimate ≠ α e₂.2
  | 0, e₁, e₂, h => by
    rcases tightDartStep_iff.mp ((tightDartPath_one_iff α).mp h) with ⟨h1, _, heq, hne⟩
    refine ⟨.cons (heq ▸ h1) .nil, rfl, ?_, by simp [mapWalk_cons, heq], by simpa using hne⟩
    rw [mapWalk_cons, mapWalk_nil]; exact LoopGraph.Walk.isReduced_cons_nil _
  | n + 1, e₁, e₂, h => by
    obtain ⟨e', hstep, hrest⟩ := (tightDartPath_succ_iff α).mp h
    rcases tightDartStep_iff.mp hstep with ⟨h1, _, heq, hne⟩
    obtain ⟨P', hlen', hred', hsnd', hpen'⟩ := exists_walk_of_tightDartPath α n hrest
    obtain ⟨y, hadj', P'', rfl⟩ := walk_cons_of_length_succ P' hlen'
    refine ⟨.cons (heq ▸ h1) (.cons hadj' P''), by simpa using congrArg Nat.succ hlen', ?_,
      by simp [mapWalk_cons, heq], by simpa [mapWalk_cons] using hpen'⟩
    rw [mapWalk_cons, mapWalk_cons, LoopGraph.Walk.isReduced_cons_cons_iff]
    simp only [mapWalk_cons, LoopGraph.Walk.snd_cons] at hsnd' hred' ⊢
    exact ⟨hsnd'.symm ▸ hne, hred'⟩
private lemma exists_isTightClosedWalk_at_of_tightDart_cycle {α : toLoopHom G H}
    {e : V × V} {n : ℕ} (hpath : TightDartPath G H α e e (n + 1)) :
    ∃ C : G.Walk e.1 e.1, IsTightClosedWalk G H α e.1 C := by
  obtain ⟨C, hlen, hred, hsnd, hpen⟩ := exists_walk_of_tightDartPath α n hpath
  refine ⟨C, isTightClosedWalk_iff.mpr ⟨by cases C <;> simp at hlen ⊢,
    (LoopGraph.Walk.isCyclicallyReduced_iff_nil_or_two_le _).mpr
      ⟨hred, Or.inr ⟨?_, hsnd ▸ hpen.symm⟩⟩⟩⟩
  cases C with
  | nil => simp at hlen
  | cons hadj C' =>
    cases C' with | nil => exact (G.ne_of_adj hadj rfl).elim | cons _ _ => simp [length_mapWalk]

private def TightNil (hconn : G.Connected) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) : Prop :=
  ∀ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C →
    ∀ v ∈ C.support, (canonicalVertexTarget hconn α β q Q v).walk.Nil

section Core
variable {hconn : G.Connected} {α β : toLoopHom G H} {q : V}
  {Q : LoopGraph.ReducedWalk H (α q) (β q)}

private lemma canonicalVertexTarget_walk_adj (hconn : G.Connected)
    (hvalid : IsTopologicallyValid G H α β q Q) {u v : V} (hadj : G.Adj u v) :
    (canonicalVertexTarget hconn α β q Q v).walk =
      (LoopGraph.Walk.cons (mapSimpleAdj α hadj.symm)
        (((canonicalVertexTarget hconn α β q Q u).walk.append
          (.cons (mapSimpleAdj β hadj) .nil)).reduce)).reduce := by
  rw [canonicalVertexTarget_adj hvalid hadj, ReducedWalk.walk_mul, ReducedWalk.walk_mul,
    ReducedWalk.walk_mk, ReducedWalk.walk_mk, LoopGraph.Walk.cons_append,
    LoopGraph.Walk.nil_append]

theorem canonicalVertexTarget_snd_of_nil_left (hvalid : IsTopologicallyValid G H α β q Q)
    {u v : V} (hadj : G.Adj u v) (hu : (canonicalVertexTarget hconn α β q Q u).walk.Nil)
    {m a₃ : W} {d₁ : H.Adj (α v) m} {d₂ : H.Adj m a₃} {t_v : H.Walk a₃ (β v)}
    (hv : (canonicalVertexTarget hconn α β q Q v).walk = .cons d₁ (.cons d₂ t_v)) :
    (canonicalVertexTarget hconn α β q Q v).walk.snd = α u ∧ t_v.Nil := by
  obtain ⟨f₂, hred⟩ := reduce_cons_cons_nil_of_nil_left (mapSimpleAdj α hadj.symm)
    (mapSimpleAdj β hadj) (canonicalVertexTarget hconn α β q Q u).walk hu
  have hwalk := (canonicalVertexTarget_walk_adj hconn hvalid hadj).trans hred
  by_cases hxy : α v = β v
  · have hlen := congrArg LoopGraph.Walk.length (hv.symm.trans hwalk)
    rw [reduce_cons_two_length_zero hxy] at hlen; simp [LoopGraph.Walk.length_cons] at hlen
  · rw [LoopGraph.Walk.reduce_cons_of_ne _ _ (LoopGraph.Walk.isReduced_cons_nil _) hxy] at hwalk
    refine ⟨by rw [hwalk, LoopGraph.Walk.snd_cons], ?_⟩
    have hlen : (LoopGraph.Walk.cons d₁ (.cons d₂ t_v)).length = 2 := by rw [← hv, hwalk]; rfl
    cases t_v with | nil => exact trivial | cons _ _ => simp [LoopGraph.Walk.length_cons] at hlen

theorem snd_eq_of_nil_left_of_not_nil (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) {u v : V} (hadj : G.Adj u v)
    (hu : (canonicalVertexTarget hconn α β q Q u).walk.Nil)
    (hv : ¬(canonicalVertexTarget hconn α β q Q v).walk.Nil) :
    (canonicalVertexTarget hconn α β q Q v).walk.snd = α u := by
  rcases even_walk_cases (canonicalVertexTarget hconn α β q Q v).walk
    (even_length_canonicalVertexTarget (hconn := hconn) heven v) with hnil | ⟨_, _, _, hEq, _⟩
  · exact (hv hnil).elim
  · exact (canonicalVertexTarget_snd_of_nil_left hvalid hadj hu hEq).1

private lemma targetPrecedes_walk_eq (hconn : G.Connected)
    (hvalid : IsTopologicallyValid G H α β q Q) (heven : Even Q.walk.length) {u v : V}
    (hadj : G.Adj u v) {a₂ : W} {c₁ : H.Adj (α u) (α v)} {c₂ : H.Adj (α v) a₂}
    {t_u : H.Walk a₂ (β u)}
    (hu : (canonicalVertexTarget hconn α β q Q u).walk = .cons c₁ (.cons c₂ t_u)) :
    (canonicalVertexTarget hconn α β q Q v).walk =
      ((LoopGraph.Walk.cons c₂ t_u).append (.cons (mapSimpleAdj β hadj) .nil)).reduce ∧
      (LoopGraph.Walk.cons c₁ (.cons c₂ t_u)).IsReduced ∧ Even t_u.length := by
  have hred_u : (LoopGraph.Walk.cons c₁ (.cons c₂ t_u)).IsReduced :=
    hu ▸ (canonicalVertexTarget hconn α β q Q u).isReduced
  have hwalk := canonicalVertexTarget_walk_adj hconn hvalid hadj
  rw [hu, reduce_cons_cons_append_edge _ _ _ _ hred_u,
    Subsingleton.elim c₁ (H.adj_symm (mapSimpleAdj α hadj.symm)),
    LoopGraph.Walk.reduce_cons_cancel,
    LoopGraph.Walk.reduce_eq_self_of_isReduced (LoopGraph.Walk.isReduced_reduce _)] at hwalk
  have hev := even_length_canonicalVertexTarget (hconn := hconn) heven u
  rw [hu, LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons, Nat.even_add_one,
    Nat.even_add_one, not_not] at hev; exact ⟨hwalk, hred_u, hev⟩

theorem canonicalVertexTarget_snd_of_targetPrecedes (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) {u v : V} (hprec : TargetPrecedes hconn α β q Q u v)
    {m a₂ : W} {c₁ : H.Adj (α u) m} {c₂ : H.Adj m a₂} {t_u : H.Walk a₂ (β u)}
    (hu : (canonicalVertexTarget hconn α β q Q u).walk = .cons c₁ (.cons c₂ t_u)) :
    (canonicalVertexTarget hconn α β q Q v).walk.snd = a₂ := by
  rcases targetPrecedes_iff.mp hprec with ⟨hadj, _, hv_nnil, hsnd⟩
  obtain rfl : m = α v := by rw [hu, LoopGraph.Walk.snd_cons] at hsnd; exact hsnd
  obtain ⟨hwalk, hred_u, hteven⟩ := targetPrecedes_walk_eq hconn hvalid heven hadj hu
  rcases even_walk_cases t_u hteven with htnil | ⟨t₁, t₂, t_u', htEq, _⟩
  · cases t_u with
    | cons _ _ => exact htnil.elim
    | nil =>
      rw [LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append] at hwalk
      by_cases hvv : α v = β v
      · exact (hv_nnil (hwalk ▸ nil_of_length_eq_zero (reduce_cons_two_length_zero hvv _ _))).elim
      · rw [LoopGraph.Walk.reduce_cons_of_ne _ _ (LoopGraph.Walk.isReduced_cons_nil _) hvv]
          at hwalk; rw [hwalk, LoopGraph.Walk.snd_cons]
  · have hc₂_red : (LoopGraph.Walk.cons c₂ (.cons t₁ (.cons t₂ t_u'))).IsReduced := by
      rw [htEq] at hred_u; exact ((LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mp hred_u).2
    rw [htEq, reduce_cons_cons_append_edge _ _ _ _ hc₂_red] at hwalk
    rw [hwalk, LoopGraph.Walk.snd_cons]

/-- **Trichotomy on active edges**: `TargetPrecedes u v ↔ ¬TargetPrecedes v u`. -/
theorem targetPrecedes_iff_not_symm (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) {u v : V} (hadj : G.Adj u v)
    (hu : ¬(canonicalVertexTarget hconn α β q Q u).walk.Nil)
    (hv : ¬(canonicalVertexTarget hconn α β q Q v).walk.Nil) :
    TargetPrecedes hconn α β q Q u v ↔ ¬TargetPrecedes hconn α β q Q v u := by
  rcases even_walk_cases (canonicalVertexTarget hconn α β q Q u).walk
      (even_length_canonicalVertexTarget (hconn := hconn) heven u) with
    hunil | ⟨c₁, c₂, t_u, huEq, _⟩
  · exact (hu hunil).elim
  · have hred_u : (LoopGraph.Walk.cons c₁ (.cons c₂ t_u)).IsReduced :=
      huEq ▸ (canonicalVertexTarget hconn α β q Q u).isReduced
    refine ⟨fun hprec hrev ↦ ((LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mp hred_u).1
      ((targetPrecedes_iff.mp hrev).2.2.2.symm.trans
        (canonicalVertexTarget_snd_of_targetPrecedes hvalid heven hprec huEq)), fun hnot_vu ↦ ?_⟩
    refine targetPrecedes_iff.mpr ⟨hadj, hu, hv, by_contra fun hne ↦ ?_⟩
    have hwalk := canonicalVertexTarget_walk_adj hconn hvalid hadj
    rw [huEq, reduce_cons_cons_append_edge _ _ _ _ hred_u] at hwalk
    have hred_c₁ : (LoopGraph.Walk.cons c₁ (((LoopGraph.Walk.cons c₂ t_u).append
        (.cons (mapSimpleAdj β hadj) .nil)).reduce)).IsReduced :=
      reduce_cons_cons_append_edge _ _ _ _ hred_u ▸ LoopGraph.Walk.isReduced_reduce _
    rw [LoopGraph.Walk.reduce_cons_of_ne (mapSimpleAdj α hadj.symm) c₁ hred_c₁ (Ne.symm hne)]
      at hwalk
    exact hnot_vu (targetPrecedes_iff.mpr
      ⟨hadj.symm, hv, hu, by rw [hwalk, LoopGraph.Walk.snd_cons]⟩)

/-- **Subrelation preservation on $2$-edge-stripped tails**: `t_u.snd = a₃`. -/
theorem tail_snd_eq_of_targetPrecedes (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) {u v : V} (hprec : TargetPrecedes hconn α β q Q u v)
    {m a₂ m_v a₃ : W} {c₁ : H.Adj (α u) m} {c₂ : H.Adj m a₂} {t_u : H.Walk a₂ (β u)}
    {d₁ : H.Adj (α v) m_v} {d₂ : H.Adj m_v a₃} {t_v : H.Walk a₃ (β v)}
    (hu : (canonicalVertexTarget hconn α β q Q u).walk = .cons c₁ (.cons c₂ t_u))
    (hv : (canonicalVertexTarget hconn α β q Q v).walk = .cons d₁ (.cons d₂ t_v))
    (ht_u : ¬t_u.Nil) : t_u.snd = a₃ := by
  rcases targetPrecedes_iff.mp hprec with ⟨hadj, _, _, hsnd⟩
  obtain rfl : m = α v := by rw [hu, LoopGraph.Walk.snd_cons] at hsnd; exact hsnd
  obtain ⟨hwalk, hred_u, hteven⟩ := targetPrecedes_walk_eq hconn hvalid heven hadj hu
  rcases even_walk_cases t_u hteven with htnil | ⟨t₁, t₂, t_u', htEq, _⟩
  · exact (ht_u htnil).elim
  · have hc₂_red : (LoopGraph.Walk.cons c₂ (.cons t₁ (.cons t₂ t_u'))).IsReduced := by
      rw [htEq] at hred_u; exact ((LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mp hred_u).2
    have ht₁_red := ((LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mp hc₂_red).2
    rw [htEq, reduce_cons_cons_append_edge _ _ _ _ hc₂_red,
      reduce_cons_cons_append_edge _ _ _ _ ht₁_red, hv] at hwalk
    simpa [walkThd, htEq] using (congrArg walkThd hwalk).symm

theorem tightDartStep_of_targetPrecedes (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) {v₀ v₁ v₂ : V}
    (h₀₁ : TargetPrecedes hconn α β q Q v₀ v₁) (h₁₂ : TargetPrecedes hconn α β q Q v₁ v₂) :
    TightDartStep G H α (v₀, v₁) (v₁, v₂) := by
  rcases targetPrecedes_iff.mp h₀₁ with ⟨hadj₀₁, hv₀, _, _⟩
  rcases targetPrecedes_iff.mp h₁₂ with ⟨hadj₁₂, _, _, hsnd₁⟩
  rcases even_walk_cases (canonicalVertexTarget hconn α β q Q v₀).walk
      (even_length_canonicalVertexTarget (hconn := hconn) heven v₀) with
    hnil | ⟨c₁, c₂, t₀, hEq₀, _⟩
  · exact (hv₀ hnil).elim
  · have hred₀ : (LoopGraph.Walk.cons c₁ (.cons c₂ t₀)).IsReduced :=
      hEq₀ ▸ (canonicalVertexTarget hconn α β q Q v₀).isReduced
    refine tightDartStep_iff.mpr ⟨hadj₀₁, hadj₁₂, rfl, ?_⟩
    rw [← hsnd₁, canonicalVertexTarget_snd_of_targetPrecedes hvalid heven h₀₁ hEq₀]
    exact ((LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mp hred₀).1

private lemma tightNil_of_tightCond (hconn : G.Connected)
    (hvalid : IsTopologicallyValid G H α β q Q)
    (htight : ∀ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C →
      ∀ v ∈ C.support, ∀ (W : G.Walk v q), ∃ h : β v = α v,
        Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (h ▸ ReducedWalk.ofWalk (mapWalk β W))) :
    TightNil hconn α β q Q := fun u C hC v hv ↦ by
  obtain ⟨W_vq⟩ := hconn v q; obtain ⟨hβ, hQ⟩ := htight u C hC v hv W_vq
  rw [canonicalVertexTarget_eq_of_walk hvalid W_vq.reverse, vertexTarget_def, mapWalk_reverse,
    mapWalk_reverse, ReducedWalk.ofWalk_reverse, ReducedWalk.ofWalk_reverse, ReducedWalk.inv_inv]
  have haux : ∀ {a b c d : W} (h : b = a) (A : ReducedWalk H a c) (B : ReducedWalk H b d)
      (R : ReducedWalk H c d), R = A.inv.mul (h ▸ B) → (A.mul (R.mul B.inv)).walk.Nil := by
    intro a b c d h A B R hR; cases h
    rw [hR, ← ReducedWalk.mul_assoc, ← ReducedWalk.mul_assoc, ReducedWalk.mul_inv,
      ReducedWalk.id_mul, ReducedWalk.mul_inv, ReducedWalk.walk_id]
    exact LoopGraph.Walk.nil_nil _
  exact haux hβ _ _ Q hQ

private lemma tightDartPath_of_reflTransGen (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) {b c : V}
    (h : Relation.ReflTransGen (TargetPrecedes hconn α β q Q) b c) :
    ∀ {a x : V}, TargetPrecedes hconn α β q Q a b → TargetPrecedes hconn α β q Q c x →
      ∃ n : ℕ, TightDartPath G H α (a, b) (c, x) (n + 1) := by
  induction h with
  | refl =>
    exact fun hab hbx ↦ ⟨0, (tightDartPath_one_iff α).mpr
      (tightDartStep_of_targetPrecedes hvalid heven hab hbx)⟩
  | tail _ hcd ih =>
    intro a x hab hdx; obtain ⟨n, hp⟩ := ih hab hcd
    exact ⟨n + 1, hp.trans ((tightDartPath_one_iff α).mpr
      (tightDartStep_of_targetPrecedes hvalid heven hcd hdx))⟩

private lemma not_transGen_of_tightNil (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) (hnil : TightNil hconn α β q Q) (v₀ : V) :
    ¬Relation.TransGen (TargetPrecedes hconn α β q Q) v₀ v₀ := fun hcyc ↦ by
  have huncons : ∀ {x z : V}, Relation.TransGen (TargetPrecedes hconn α β q Q) x z →
      ∃ y : V, TargetPrecedes hconn α β q Q x y ∧
        Relation.ReflTransGen (TargetPrecedes hconn α β q Q) y z := fun h ↦ by
    induction h with
    | single hxy => exact ⟨_, hxy, .refl⟩
    | tail _ hyz ih => obtain ⟨y, hxy, hyw⟩ := ih; exact ⟨y, hxy, hyw.tail hyz⟩
  obtain ⟨v₁, h₀₁, h₁₀⟩ := huncons hcyc
  obtain ⟨n, hpath⟩ := tightDartPath_of_reflTransGen hvalid heven h₁₀ h₀₁ h₀₁
  obtain ⟨C, hC⟩ := exists_isTightClosedWalk_at_of_tightDart_cycle hpath
  exact (targetPrecedes_iff.mp h₀₁).2.1 (hnil v₀ C hC v₀ C.start_mem_support)

/-- **Acyclicity of `TargetPrecedes`** under validity, even length, and tight closed walks. -/
theorem not_transGen_targetPrecedes_self (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length)
    (htight : ∀ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C →
      ∀ v ∈ C.support, ∀ (W : G.Walk v q), ∃ h : β v = α v,
        Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (h ▸ ReducedWalk.ofWalk (mapWalk β W)))
    (v₀ : V) : ¬Relation.TransGen (TargetPrecedes hconn α β q Q) v₀ v₀ :=
  not_transGen_of_tightNil hvalid heven (tightNil_of_tightCond hconn hvalid htight) v₀

private lemma targetRank_lt_of_tightNil [Fintype V] (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) (hnil : TightNil hconn α β q Q)
    {u v : V} (huv : TargetPrecedes hconn α β q Q u v) :
    targetRank hconn α β q Q u < targetRank hconn α β q Q v := by
  classical
  let anc : V → Finset V := fun w ↦
    Finset.univ.filter fun x ↦ Relation.TransGen (TargetPrecedes hconn α β q Q) x w
  change (anc u).card < (anc v).card
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨u, ?_, ?_⟩)
  · simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Relation.TransGen.tail hx huv
  · simp [anc, Relation.TransGen.single huv]
  · simp [anc, not_transGen_of_tightNil hvalid heven hnil u]

/-- Strict monotonicity of `targetRank` along every `TargetPrecedes` edge. -/
theorem targetRank_lt_of_targetPrecedes [Fintype V] (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length)
    (htight : ∀ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C →
      ∀ v ∈ C.support, ∀ (W : G.Walk v q), ∃ h : β v = α v,
        Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (h ▸ ReducedWalk.ofWalk (mapWalk β W)))
    {u v : V} (huv : TargetPrecedes hconn α β q Q u v) :
    targetRank hconn α β q Q u < targetRank hconn α β q Q v :=
  targetRank_lt_of_tightNil hvalid heven (tightNil_of_tightCond hconn hvalid htight) huv
end Core

private lemma unchanged_step_props {a₁ a₂ d : W} (h : a₁ = a₂) (s : H.Walk a₁ a₂)
    (hs : s = (h ▸ (.nil : H.Walk a₁ a₁) : H.Walk a₁ a₂)) (R : ReducedWalk H a₁ d) :
    s.append ((ReducedWalk.ofWalk s).inv.mul R).walk = R.walk ∧
      (R.walk.Nil → ((ReducedWalk.ofWalk s).inv.mul R).walk.Nil) := by
  subst h; subst hs
  have hid : (ReducedWalk.ofWalk (.nil : H.Walk a₁ a₁)).inv = ReducedWalk.id H a₁ :=
    ReducedWalk.ext (by simp)
  rw [hid, ReducedWalk.id_mul]; exact ⟨rfl, id⟩
private lemma changed_step_append {a a' h_col b d : W} (hb : a' = b) (s : H.Walk a a')
    (c₁ : H.Adj a h_col) (c₂ : H.Adj h_col b) (t : H.Walk b d) (R : ReducedWalk H a d)
    (hs : s = (hb.symm ▸ (.cons c₁ (.cons c₂ .nil) : H.Walk a b) : H.Walk a a'))
    (hR : R.walk = .cons c₁ (.cons c₂ t)) :
    s.append ((ReducedWalk.ofWalk s).inv.mul R).walk = R.walk := by
  subst hb; subst hs
  have ht_red : t.IsReduced := (((LoopGraph.Walk.isReduced_cons_cons_iff c₁ c₂ t).mp
    (hR ▸ R.isReduced)).2).of_append_right (p := .cons c₂ .nil)
  have hsplit : R =
      (ReducedWalk.ofWalk (.cons c₁ (.cons c₂ .nil))).mul (ReducedWalk.ofWalk t) := by
    rw [← ReducedWalk.ofWalk_append, LoopGraph.Walk.cons_append, LoopGraph.Walk.cons_append,
      LoopGraph.Walk.nil_append, ← hR, ReducedWalk.ofWalk_walk]
  have hinv : (ReducedWalk.ofWalk (.cons c₁ (.cons c₂ .nil))).inv.mul R =
      ReducedWalk.ofWalk t := by
    rw [hsplit, ← ReducedWalk.mul_assoc, ReducedWalk.inv_mul, ReducedWalk.id_mul]
  rw [hinv, ReducedWalk.walk_ofWalk, LoopGraph.Walk.reduce_eq_self_of_isReduced ht_red, hR]; rfl
private lemma isReduced_mapWalk_of_eqOn {a b : V} (P : G.Walk a b) {f g : toLoopHom G H}
    (heq : ∀ x ∈ P.support, f x = g x) : (mapWalk f P).IsReduced ↔ (mapWalk g P).IsReduced := by
  induction P with
  | nil => simp [mapWalk_nil]
  | @cons a x _ _ P' ih =>
    cases P' with
    | nil => simp [mapWalk_cons, mapWalk_nil]
    | @cons _ y _ _ _ =>
      have ih' := ih fun z hz ↦ heq z (List.mem_cons_of_mem _ hz)
      simp only [mapWalk_cons, LoopGraph.Walk.isReduced_cons_cons_iff] at ih' ⊢
      exact and_congr (by rw [heq a (by simp), heq y (by simp)]) ih'
private lemma isTightClosedWalk_of_eqOn {u : V} {C : G.Walk u u} {f g : toLoopHom G H}
    (hC : IsTightClosedWalk G H f u C) (heq : ∀ x ∈ C.support, f x = g x) :
    IsTightClosedWalk G H g u C := by
  rw [isTightClosedWalk_iff, LoopGraph.Walk.isCyclicallyReduced_iff] at hC ⊢
  refine ⟨hC.1, (isReduced_mapWalk_of_eqOn C heq).mp hC.2.1, ?_⟩
  rw [← mapWalk_append] at hC ⊢
  refine (isReduced_mapWalk_of_eqOn (C.append C) fun x hx ↦ ?_).mp hC.2.2
  rw [SimpleGraph.Walk.support_append] at hx
  exact (List.mem_append.mp hx).elim (heq x) fun hx₂ ↦ heq x (List.tail_subset _ hx₂)
private lemma vertexTarget_step_eq {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ a b : V, G.Adj a b} {α α' β : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj α α') {q x : V}
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) (P : G.Walk q x) :
    vertexTarget α' β P ((ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep q)).inv.mul Q) =
      (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep x)).inv.mul
        (vertexTarget α β P Q) := by
  rw [vertexTarget_def, vertexTarget_def, mapWalk_eq_conj_of_stepWalk hmnp hconn hedge hstep P,
    ReducedWalk.inv_mul_rev, ReducedWalk.inv_mul_rev, ReducedWalk.inv_inv]
  simp only [ReducedWalk.mul_assoc]
  have hmid : ∀ {a b c : W} (S : ReducedWalk H a b) (R : ReducedWalk H a c),
      S.mul (S.inv.mul R) = R := fun S R ↦ by
    rw [← ReducedWalk.mul_assoc, ReducedWalk.mul_inv, ReducedWalk.id_mul]
  rw [hmid]

private lemma exists_recoloring_step [Fintype V] (hmnp : H.HasMonochromaticNeighborhood)
    (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) (hnil : TightNil hconn α β q Q)
    (hnot_all : ¬∀ v : V, (canonicalVertexTarget hconn α β q Q v).walk.Nil) :
    ∃ (α' : toLoopHom G H) (hstep : (homRecoloringGraph G H).Adj α α')
      (Q' : LoopGraph.ReducedWalk H (α' q) (β q)),
      IsTopologicallyValid G H α' β q Q' ∧ Even Q'.walk.length ∧ TightNil hconn α' β q Q' ∧
      (∑ v : V, (canonicalVertexTarget hconn α' β q Q' v).walk.length) + 2 =
        ∑ v : V, (canonicalVertexTarget hconn α β q Q v).walk.length ∧
      ∀ v : V, (stepWalk hmnp hconn hedge hstep v).append
        (canonicalVertexTarget hconn α' β q Q' v).walk =
        (canonicalVertexTarget hconn α β q Q v).walk := by
  classical
  push Not at hnot_all; obtain ⟨v₀, hv₀⟩ := hnot_all
  let active := Finset.univ.filter fun v ↦ ¬(canonicalVertexTarget hconn α β q Q v).walk.Nil
  obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image active (targetRank hconn α β q Q)
    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  have hu_act := (Finset.mem_filter.mp hu_mem).2
  have hu_src : ∀ w : V, ¬TargetPrecedes hconn α β q Q w u := fun w hwu ↦ by
    have hlt := targetRank_lt_of_tightNil hvalid heven hnil hwu
    have := hu_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, (targetPrecedes_iff.mp hwu).2.1⟩)
    omega
  rcases even_walk_cases (canonicalVertexTarget hconn α β q Q u).walk
      (even_length_canonicalVertexTarget (hconn := hconn) heven u) with
    hunil | ⟨c₁, c₂, t_u, huEq, _⟩
  · exact (hu_act hunil).elim
  · let h_col : W := (canonicalVertexTarget hconn α β q Q u).walk.snd
    let b : W := walkThd (canonicalVertexTarget hconn α β q Q u).walk
    have hred_u : (LoopGraph.Walk.cons c₁ (.cons c₂ t_u)).IsReduced :=
      huEq ▸ (canonicalVertexTarget hconn α β q Q u).isReduced
    have hne_ub : α u ≠ b := ((LoopGraph.Walk.isReduced_cons_cons_iff c₁ c₂ t_u).mp hred_u).1
    have hneigh_col : ∀ w : V, G.Adj u w → α w = h_col := fun w hadj ↦ by
      by_cases hw_nil : (canonicalVertexTarget hconn α β q Q w).walk.Nil
      · exact (snd_eq_of_nil_left_of_not_nil hvalid heven hadj.symm hw_nil hu_act).symm
      · have hprec := (targetPrecedes_iff_not_symm hvalid heven hadj hu_act hw_nil).mpr (hu_src w)
        exact (targetPrecedes_iff.mp hprec).2.2.2.symm
    have hadj_recolor : ∀ w : V, G.Adj u w → H.Adj b (α w) := fun w hadj ↦
      hneigh_col w hadj ▸ H.adj_symm c₂
    let α' : toLoopHom G H := recolorAt α u b hadj_recolor
    have hstep := homRecoloringGraph_adj_recolorAt α u b hadj_recolor hne_ub
    have hu_step : u = stepVertex hstep :=
      (stepVertex_eq hstep (by simpa [α', recolorAt_apply_self] using hne_ub)).symm
    obtain ⟨w₀, _, hw₀_adj⟩ := SimpleGraph.Connected.exists_adj_ne hconn hedge u
    have hc_step : stepNeighborColor hmnp hconn hedge hstep = h_col :=
      (stepNeighborColor_eq hmnp hconn hedge hstep (hu_step ▸ hw₀_adj)).symm.trans
        (hneigh_col w₀ hw₀_adj)
    let Q' := (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep q)).inv.mul Q
    have hvalid' : IsTopologicallyValid G H α' β q Q' := by
      rw [isTopologicallyValid_iff_path_indep]; intro w P₁ P₂
      rw [← vertexTarget_def, ← vertexTarget_def, vertexTarget_step_eq hstep Q P₁,
        vertexTarget_step_eq hstep Q P₂, vertexTarget_eq hvalid P₁ P₂]
    have hS' : ∀ x : V, canonicalVertexTarget hconn α' β q Q' x =
        (ReducedWalk.ofWalk (stepWalk hmnp hconn hedge hstep x)).inv.mul
          (canonicalVertexTarget hconn α β q Q x) := fun x ↦ by
      rw [canonicalVertexTarget_def, canonicalVertexTarget_def]
      exact vertexTarget_step_eq hstep Q _
    have heven' : Even Q'.walk.length := by
      rw [ReducedWalk.even_length_mul_iff, ReducedWalk.walk_inv, LoopGraph.Walk.length_reverse,
        ReducedWalk.walk_ofWalk, LoopGraph.Walk.even_length_reduce_iff]
      exact ⟨fun _ ↦ heven, fun _ ↦ even_length_stepWalk hstep q⟩
    have hnil' : TightNil hconn α' β q Q' := fun w C hC' v hv ↦ by
      have hs := stepVertex_not_mem_support_of_isTightClosedWalk hmnp hconn hedge hC' hstep.symm
      rw [stepVertex_symm hstep] at hs
      have hagree : ∀ y ∈ C.support, α' y = α y := fun y hy ↦
        ((stepVertex_spec hstep).2 y fun hy_eq ↦ hs (hy_eq ▸ hy)).symm
      have hv_eq : α v = α' v := (hagree v hv).symm; rw [hS' v]
      exact (unchanged_step_props hv_eq _ (stepWalk_of_ne hmnp hconn hedge hstep hv_eq) _).2
        (hnil w C (isTightClosedWalk_of_eqOn hC' hagree) v hv)
    have hb_u : α' u = b := recolorAt_apply_self α u b hadj_recolor
    have hstep_u : stepWalk hmnp hconn hedge hstep u =
        (hb_u.symm ▸ (.cons c₁ (.cons c₂ .nil) : H.Walk (α u) b) : H.Walk (α u) (α' u)) := by
      have haux : ∀ {v : V} {hc b₀ : W} (hv : v = stepVertex hstep)
          (hnc : stepNeighborColor hmnp hconn hedge hstep = hc) (hb₀ : α' v = b₀)
          (f₁ : H.Adj (α v) hc) (f₂ : H.Adj hc b₀), stepWalk hmnp hconn hedge hstep v =
            (hb₀.symm ▸ (.cons f₁ (.cons f₂ .nil) : H.Walk (α v) b₀) : H.Walk (α v) (α' v)) := by
        intro v hc b₀ hv hnc hb₀ _ _; subst hv; subst hnc; rw [stepWalk_of_eq]; cases hb₀; rfl
      exact haux hu_step hc_step hb_u c₁ c₂
    have happ : ∀ v : V, (stepWalk hmnp hconn hedge hstep v).append
        (canonicalVertexTarget hconn α' β q Q' v).walk =
        (canonicalVertexTarget hconn α β q Q v).walk := fun v ↦ by
      by_cases hvu : v = u
      · subst hvu; rw [hS' v]; exact changed_step_append hb_u _ c₁ c₂ t_u _ hstep_u huEq
      · have hv_eq : α v = α' v := (recolorAt_apply_ne α b hadj_recolor hvu).symm; rw [hS' v]
        exact (unchanged_step_props hv_eq _ (stepWalk_of_ne hmnp hconn hedge hstep hv_eq) _).1
    refine ⟨α', hstep, Q', hvalid', heven', hnil', ?_, happ⟩
    have hsum : ∑ v : V, (canonicalVertexTarget hconn α β q Q v).walk.length =
        (∑ v : V, (stepWalk hmnp hconn hedge hstep v).length) +
          ∑ v : V, (canonicalVertexTarget hconn α' β q Q' v).walk.length := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [← happ v, LoopGraph.Walk.length_append]
    rw [sum_length_stepWalk hstep] at hsum; omega

private lemma vertexWalk_eqRec_nil_eq {hmnp : H.HasMonochromaticNeighborhood}
    {hconn : G.Connected} {hedge : ∃ a b : V, G.Adj a b} {α β : toLoopHom G H} (hαβ : α = β)
    (R : ∀ v : V, LoopGraph.ReducedWalk H (α v) (β v)) (hnil : ∀ v : V, (R v).walk.Nil) (v : V) :
    vertexWalk hmnp hconn hedge (hαβ ▸ .nil) v = (R v).walk := by
  subst hαβ; rw [vertexWalk_nil]; exact (walk_eq_nil_of_nil (hnil v)).symm
private lemma step_sum_le_fuel {m n fuel : ℕ} (h1 : m + 2 = n) (h2 : n ≤ fuel + 1) :
    m ≤ fuel := by omega

private noncomputable def buildRecoloringWalkAux [Fintype V]
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected) (hedge : ∃ a b : V, G.Adj a b) :
    ∀ (fuel : ℕ) (α β : toLoopHom G H) (q : V) (Q : LoopGraph.ReducedWalk H (α q) (β q)),
      IsTopologicallyValid G H α β q Q → Even Q.walk.length → TightNil hconn α β q Q →
      ∑ v : V, (canonicalVertexTarget hconn α β q Q v).walk.length ≤ fuel →
      { S : (homRecoloringGraph G H).Walk α β //
        ∀ v : V, vertexWalk hmnp hconn hedge S v = (canonicalVertexTarget hconn α β q Q v).walk }
  | fuel, α, β, q, Q, hvalid, heven, hnil, hbound =>
    let _ := Classical.propDecidable
    if hall : ∀ v : V, (canonicalVertexTarget hconn α β q Q v).walk.Nil then
      have hαβ : α = β := LoopGraph.Hom.ext fun v ↦ eq_of_walk_nil (hall v)
      ⟨hαβ ▸ .nil, vertexWalk_eqRec_nil_eq hαβ _ hall⟩
    else match fuel with
      | 0 => False.elim (hall fun v ↦ nil_of_length_eq_zero
          ((Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hbound)) v (Finset.mem_univ v)))
      | fuel + 1 =>
        let hEx := exists_recoloring_step hmnp hconn hedge α β q Q hvalid heven hnil hall
        let hEx1 := Classical.choose_spec hEx; let hEx2 := Classical.choose_spec hEx1
        let hspec := Classical.choose_spec hEx2
        let recRes := buildRecoloringWalkAux hmnp hconn hedge fuel (Classical.choose hEx) β q
          (Classical.choose hEx2) hspec.1 hspec.2.1 hspec.2.2.1
          (step_sum_le_fuel hspec.2.2.2.1 hbound)
        ⟨.cons (Classical.choose hEx1) recRes.1,
          fun v ↦ by rw [vertexWalk_cons, recRes.2 v, hspec.2.2.2.2 v]⟩

/-- Constructive reconfiguration sequence from `α` to `β` realizing `Q` (Theorem 6.1). -/
noncomputable def buildRecoloringWalk [Fintype V]
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ a b : V, G.Adj a b) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q))
    (hvalid : IsTopologicallyValid G H α β q Q) (heven : Even Q.walk.length)
    (htight : ∀ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C →
      ∀ v ∈ C.support, ∀ (W : G.Walk v q), ∃ h : β v = α v,
        Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (h ▸ ReducedWalk.ofWalk (mapWalk β W))) :
    (homRecoloringGraph G H).Walk α β :=
  (buildRecoloringWalkAux hmnp hconn hedge
    (∑ v : V, (canonicalVertexTarget hconn α β q Q v).walk.length) α β q Q hvalid heven
    (tightNil_of_tightCond hconn hvalid htight) le_rfl).1

section BuildWalkProps
variable [Fintype V] (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
  (hedge : ∃ a b : V, G.Adj a b) (α β : toLoopHom G H) (q : V)
  (Q : LoopGraph.ReducedWalk H (α q) (β q))
  (hvalid : IsTopologicallyValid G H α β q Q) (heven : Even Q.walk.length)
  (htight : ∀ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C →
    ∀ v ∈ C.support, ∀ (W : G.Walk v q), ∃ h : β v = α v,
      Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (h ▸ ReducedWalk.ofWalk (mapWalk β W)))

theorem vertexWalk_buildRecoloringWalk (v : V) :
    vertexWalk hmnp hconn hedge
      (buildRecoloringWalk hmnp hconn hedge α β q Q hvalid heven htight) v =
      (canonicalVertexTarget hconn α β q Q v).walk :=
  (buildRecoloringWalkAux hmnp hconn hedge
    (∑ x : V, (canonicalVertexTarget hconn α β q Q x).walk.length) α β q Q hvalid heven
    (tightNil_of_tightCond hconn hvalid htight) le_rfl).2 v

theorem vertexWalk_buildRecoloringWalk_isReduced (v : V) :
    (vertexWalk hmnp hconn hedge
      (buildRecoloringWalk hmnp hconn hedge α β q Q hvalid heven htight) v).IsReduced := by
  rw [vertexWalk_buildRecoloringWalk]; exact (canonicalVertexTarget hconn α β q Q v).isReduced

theorem vertexWalk_buildRecoloringWalk_self :
    vertexWalk hmnp hconn hedge
      (buildRecoloringWalk hmnp hconn hedge α β q Q hvalid heven htight) q = Q.walk := by
  rw [vertexWalk_buildRecoloringWalk, canonicalVertexTarget_self]

theorem two_mul_length_buildRecoloringWalk :
    2 * (buildRecoloringWalk hmnp hconn hedge α β q Q hvalid heven htight).length =
      ∑ v : V, (canonicalVertexTarget hconn α β q Q v).walk.length := by
  rw [two_mul_length_eq_sum_length_vertexWalk (hmnp := hmnp) (hconn := hconn) (hedge := hedge)]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [vertexWalk_buildRecoloringWalk]
end BuildWalkProps

/-- **Theorem 6.1 (`thm:characterization`)**: homotopy characterization of realizable walks `Q`. -/
theorem isRealizable_iff_characterization [Finite V]
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ a b : V, G.Adj a b) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q)) :
    IsRealizable hmnp hconn hedge α β q Q ↔
      IsTopologicallyValid G H α β q Q ∧ Even Q.walk.length ∧
        ∀ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C →
          ∀ v ∈ C.support, ∀ (W : G.Walk v q), ∃ h : β v = α v,
            Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul
              (h ▸ ReducedWalk.ofWalk (mapWalk β W)) := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun hreal ↦
    ⟨isTopologicallyValid_of_isRealizable hreal, even_length_of_isRealizable hreal,
      fun u C hC v hv W ↦ eq_of_isRealizable_of_isTightClosedWalk hreal hC hv W⟩, ?_⟩
  rintro ⟨hvalid, heven, htight⟩
  refine isRealizable_iff.mpr
    ⟨buildRecoloringWalk hmnp hconn hedge α β q Q hvalid heven htight, ?_⟩
  rw [vertexWalk_buildRecoloringWalk_self, ReducedWalk.ofWalk_walk]

theorem isRealizable_iff_of_no_tightClosedWalk [Finite V]
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ a b : V, G.Adj a b) (α β : toLoopHom G H) (q : V)
    (Q : LoopGraph.ReducedWalk H (α q) (β q))
    (hno : ¬∃ (u : V) (C : G.Walk u u), IsTightClosedWalk G H α u C) :
    IsRealizable hmnp hconn hedge α β q Q ↔
      IsTopologicallyValid G H α β q Q ∧ Even Q.walk.length := by
  rw [isRealizable_iff_characterization]
  exact ⟨fun ⟨hv, he, _⟩ ↦ ⟨hv, he⟩,
    fun ⟨hv, he⟩ ↦ ⟨hv, he, fun u C hC ↦ (hno ⟨u, C, hC⟩).elim⟩⟩

private lemma canonicalVertexTarget_eq_ofWalk_vertexWalk {hmnp : H.HasMonochromaticNeighborhood}
    {hconn : G.Connected} {hedge : ∃ a b : V, G.Adj a b} {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β) (q : V) {Q : LoopGraph.ReducedWalk H (α q) (β q)}
    (hQ : ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S q) = Q) (v : V) :
    canonicalVertexTarget hconn α β q Q v =
      ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S v) := by
  rw [canonicalVertexTarget_def, vertexTarget_def, ← hQ,
    ← vertexWalk_eq_conj_of_walk hmnp hconn hedge S]

theorem two_mul_length_ge_sum_canonicalVertexTarget [Fintype V]
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ a b : V, G.Adj a b) {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β) (q : V) {Q : LoopGraph.ReducedWalk H (α q) (β q)}
    (hQ : ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S q) = Q) :
    ∑ v : V, (canonicalVertexTarget hconn α β q Q v).walk.length ≤ 2 * S.length := by
  rw [two_mul_length_eq_sum_length_vertexWalk (hmnp := hmnp) (hconn := hconn) (hedge := hedge) S]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [canonicalVertexTarget_eq_ofWalk_vertexWalk S q hQ v, ReducedWalk.walk_ofWalk]
  exact LoopGraph.Walk.length_reduce_le _

/-- Shortening any reconfiguration sequence `S` to `S'` with reduced walks `(S(v)).reduce`. -/
theorem exists_walk_reduced_length_le [Finite V]
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ a b : V, G.Adj a b) {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β) :
    ∃ S' : (homRecoloringGraph G H).Walk α β,
      (∀ v : V, vertexWalk hmnp hconn hedge S' v = (vertexWalk hmnp hconn hedge S v).reduce) ∧
      (∀ v : V, (vertexWalk hmnp hconn hedge S' v).IsReduced) ∧ S'.length ≤ S.length ∧
      (∀ v₀ : V, ¬(vertexWalk hmnp hconn hedge S v₀).IsReduced → S'.length < S.length) := by
  have : Fintype V := Fintype.ofFinite V
  let q : V := Classical.choose hedge
  let Q := ReducedWalk.ofWalk (vertexWalk hmnp hconn hedge S q)
  obtain ⟨hvalid, heven, htight⟩ :=
    (isRealizable_iff_characterization hmnp hconn hedge α β q Q).mp
      (isRealizable_iff.mpr ⟨S, rfl⟩)
  let S' := buildRecoloringWalk hmnp hconn hedge α β q Q hvalid heven htight
  have hvw : ∀ v : V,
      vertexWalk hmnp hconn hedge S' v = (vertexWalk hmnp hconn hedge S v).reduce := fun v ↦ by
    rw [vertexWalk_buildRecoloringWalk, canonicalVertexTarget_eq_ofWalk_vertexWalk S q rfl v,
      ReducedWalk.walk_ofWalk]
  have h2le : 2 * S'.length ≤ 2 * S.length := by
    rw [two_mul_length_buildRecoloringWalk]
    exact two_mul_length_ge_sum_canonicalVertexTarget hmnp hconn hedge S q rfl
  refine ⟨S', hvw, vertexWalk_buildRecoloringWalk_isReduced hmnp hconn hedge α β q Q hvalid heven
    htight, by omega, fun v₀ hv₀ ↦ ?_⟩
  have hlt_v₀ :
      (vertexWalk hmnp hconn hedge S' v₀).length < (vertexWalk hmnp hconn hedge S v₀).length := by
    rw [hvw v₀]; exact LoopGraph.Walk.length_reduce_lt_of_not_isReduced hv₀
  have h2lt : 2 * S'.length < 2 * S.length := by
    rw [two_mul_length_eq_sum_length_vertexWalk (hmnp := hmnp) (hconn := hconn) (hedge := hedge)
      S', two_mul_length_eq_sum_length_vertexWalk (hmnp := hmnp) (hconn := hconn) (hedge := hedge)
      S]
    refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, hlt_v₀⟩
    rw [hvw v]; exact LoopGraph.Walk.length_reduce_le _
  omega

/-- **Corollary 6.2 (`cor:shortestIsNonbacktracking`)**: every vertex walk of a shortest
reconfiguration sequence is reduced (non-backtracking). -/
theorem vertexWalk_isReduced_of_shortest [Finite V]
    (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ a b : V, G.Adj a b) {α β : toLoopHom G H}
    (S : (homRecoloringGraph G H).Walk α β)
    (hmin : ∀ S' : (homRecoloringGraph G H).Walk α β, S.length ≤ S'.length) (v : V) :
    (vertexWalk hmnp hconn hedge S v).IsReduced := by
  by_contra hnot; obtain ⟨S', _, _, _, hlt⟩ := exists_walk_reduced_length_le hmnp hconn hedge S
  have := hlt v hnot; have := hmin S'; omega

end Characterization
end Papers.arxiv_1408_2812
end
