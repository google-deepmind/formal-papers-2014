module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.LocalGraphTopology.LocalWeakConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Foundations for Deák's Random Tree Model

Core definitions, local-convergence framework, and degree-sequence distribution identities for
Attila Deák, *Limits of Random Trees* (`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013),
185–201):

1. **Labeled trees, degrees, and maximum degree**: canonical finite carrier `LabeledTree n`,
   vertex degree `treeDeg`, and maximum degree `maxTreeDeg`, together with basic degree-sum and
   bound identities.
2. **Rooted graph classes and random local convergence**: tree/finiteness/infiniteness predicates on
   rooted classes (`IsRootedTree`, `IsFiniteRootedTree`, `IsInfiniteRooted`,
   `IsInfiniteTreeClass`), ball probabilities `ballProb` via
   `SimpleGraph.LocallyFiniteRootedClass.ballCylinder` and `SimpleGraph.empiricalRootMeasure`, and
   random local convergence `HasRandomLocalLimit`.
3. **Composition product-sum identity**: exact enumeration of products of positive integer
   compositions `sum_prod_posCompositions` (and its shifted `piAntidiag` form).
4. **The random tree distribution `Π_n`**: unnormalized weight `deakTreeWeight`, normalizing
   constant `deakTreeConst`, discrete probability measure `deakTreeMeasure`, permutation invariance
   under vertex relabeling, exact degree-sequence probability, and joint/marginal finite-subset
   degree probabilities.
5. **Small-`n` sanity witnesses**: concrete evaluations of `deakTreeConst` for `n = 2, 3, 4` and
   the `n = 3, d = 2` single-vertex degree probability.

## Main declarations

- `Papers.«arxiv-1401.2521».IsRootedTree`, `Papers.«arxiv-1401.2521».IsFiniteRootedTree`,
  `Papers.«arxiv-1401.2521».IsInfiniteRooted`, `Papers.«arxiv-1401.2521».IsTreeClass`,
  `Papers.«arxiv-1401.2521».IsFiniteClass`, `Papers.«arxiv-1401.2521».IsInfiniteTreeClass`
- `Papers.«arxiv-1401.2521».LabeledTree`, `Papers.«arxiv-1401.2521».instFintypeLabeledTree`,
  `Papers.«arxiv-1401.2521».instMeasurableSpaceLabeledTree`,
  `Papers.«arxiv-1401.2521».instDiscreteMeasurableSpaceLabeledTree`,
  `Papers.«arxiv-1401.2521».treeDeg`, `Papers.«arxiv-1401.2521».maxTreeDeg`
- `Papers.«arxiv-1401.2521».ballProb`,
  `Papers.«arxiv-1401.2521».componentRootedClass_ballClass_eq_of_connected`,
  `Papers.«arxiv-1401.2521».ballProb_empiricalRootMeasure`,
  `Papers.«arxiv-1401.2521».ballProb_empiricalRootMeasure_ncard`,
  `Papers.«arxiv-1401.2521».HasRandomLocalLimit`
- `Papers.«arxiv-1401.2521».posCompositions`,
  `Papers.«arxiv-1401.2521».sum_prod_succ_piAntidiag`,
  `Papers.«arxiv-1401.2521».sum_prod_posCompositions`
- `Papers.«arxiv-1401.2521».deakTreeWeight`, `Papers.«arxiv-1401.2521».deakTreeConst`,
  `Papers.«arxiv-1401.2521».sum_deakTreeWeight_degSeq`,
  `Papers.«arxiv-1401.2521».sum_deakTreeWeight_eq_const`,
  `Papers.«arxiv-1401.2521».deakTreeMeasure`,
  `Papers.«arxiv-1401.2521».deakTreeMeasure_real_degSeq`,
  `Papers.«arxiv-1401.2521».relabelTree`,
  `Papers.«arxiv-1401.2521».deakTreeMeasure_map_relabelTree`
- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_deg_eq`,
  `Papers.«arxiv-1401.2521».deakTreeMeasure_real_deg_prefix`,
  `Papers.«arxiv-1401.2521».deakTreeMeasure_real_deg_singleton`,
  `Papers.«arxiv-1401.2521».deakTreeMeasure_real_deg_eq_zero_of_gt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:1401.2521v1`):
- Section 2 (`\label{basic_def}`), Definition 1: `ballProb`, `HasRandomLocalLimit`.
- Eq. (1) (`\label{deg_seq_prob}`): `sum_deakTreeWeight_degSeq`, `deakTreeMeasure_real_degSeq`.
- Lemma 1 (`\label{sum_prod_deg}`, `\label{alt_prod_osszeg}`): `sum_prod_posCompositions`.
- Remark 1 (`\label{konst}`): `deakTreeConst`, `sum_deakTreeWeight_eq_const`.
- Section 3 (`\label{deg_dist_max_deg}`), Lemma 2 (`\label{lemma_fokszam_eloszlas}`):
  `deakTreeMeasure_real_deg_eq`, `deakTreeMeasure_real_deg_prefix`,
  `deakTreeMeasure_real_deg_singleton`.
-/

@[expose] public section

namespace Papers.arxiv_1401_2521

open scoped Nat ENNReal
open MeasureTheory

/-! ### 1. Predicates on Rooted Graph Isomorphism Classes -/

section RootedClassPredicates

open SimpleGraph

private lemma isTree_of_pointedIso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    {a : A} {b : B} (f : PointedIso G₁ a G₂ b) (hT : G₁.IsTree) : G₂.IsTree :=
  ⟨{ preconnected := fun x y ↦ by simpa using (hT.connected (f.symm x) (f.symm y)).map f.toIso.toHom
     nonempty := ⟨b⟩ },
    fun _ p hp ↦ hT.isAcyclic (p.map f.symm.toIso.toHom) (hp.map f.symm.toIso.injective)⟩

/-- Root-preserving graph isomorphisms preserve the `IsTree` property. -/
theorem pointedIso_isTree_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {r₁ : V} {r₂ : W} (e : PointedIso G r₁ H r₂) : G.IsTree ↔ H.IsTree :=
  ⟨isTree_of_pointedIso e, isTree_of_pointedIso e.symm⟩

/-- Rooted isomorphisms preserve the tree property on `SimpleGraph.RootedCountableGraph`. -/
theorem isTree_iff_of_isIso {x y : RootedCountableGraph} (h : x.IsIso y) :
    x.graph.IsTree ↔ y.graph.IsTree :=
  pointedIso_isTree_iff h.some

/-- A `SimpleGraph.RootedCountableClass` is a rooted tree if it admits a tree representative. -/
def IsRootedTree (c : RootedCountableClass) : Prop :=
  ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.graph.IsTree

theorem isRootedTree_def (c : RootedCountableClass) :
    IsRootedTree c ↔
      ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.graph.IsTree := Iff.rfl

/-- A `SimpleGraph.RootedCountableClass` is a finite rooted tree if it admits a finite tree
representative. -/
def IsFiniteRootedTree (c : RootedCountableClass) : Prop :=
  ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.verts.Finite ∧ x.graph.IsTree

theorem isFiniteRootedTree_def (c : RootedCountableClass) :
    IsFiniteRootedTree c ↔
      ∃ x : RootedCountableGraph,
        RootedCountableClass.mk x = c ∧ x.verts.Finite ∧ x.graph.IsTree := Iff.rfl

/-- A `SimpleGraph.RootedCountableClass` is infinite if it admits an infinite representative. -/
def IsInfiniteRooted (c : RootedCountableClass) : Prop :=
  ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.verts.Infinite

theorem isInfiniteRooted_def (c : RootedCountableClass) :
    IsInfiniteRooted c ↔
      ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.verts.Infinite := Iff.rfl

/-- A `SimpleGraph.LocallyFiniteRootedClass` is a tree if its underlying class satisfies
`IsRootedTree`. -/
def IsTreeClass (c : LocallyFiniteRootedClass) : Prop :=
  IsRootedTree c.1

theorem isTreeClass_def (c : LocallyFiniteRootedClass) :
    IsTreeClass c = IsRootedTree c.1 := rfl

/-- A `SimpleGraph.LocallyFiniteRootedClass` is finite if it has a finite representative. -/
def IsFiniteClass (c : LocallyFiniteRootedClass) : Prop :=
  ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c.1 ∧ x.verts.Finite

theorem isFiniteClass_def (c : LocallyFiniteRootedClass) :
    IsFiniteClass c =
      (∃ x : RootedCountableGraph, RootedCountableClass.mk x = c.1 ∧ x.verts.Finite) := rfl

/-- A `SimpleGraph.LocallyFiniteRootedClass` is an infinite tree if it is both a tree and
infinite (`SimpleGraph.InfiniteLocallyFiniteRootedClass`). -/
def IsInfiniteTreeClass (c : LocallyFiniteRootedClass) : Prop :=
  IsTreeClass c ∧ c ∈ SimpleGraph.InfiniteLocallyFiniteRootedClass

theorem isInfiniteTreeClass_def (c : LocallyFiniteRootedClass) :
    IsInfiniteTreeClass c =
      (IsTreeClass c ∧ c ∈ SimpleGraph.InfiniteLocallyFiniteRootedClass) := rfl

/-- Membership in `SimpleGraph.InfiniteLocallyFiniteRootedClass` is equivalent to having an
infinite representative (`IsInfiniteRooted`). -/
theorem mem_infiniteLocallyFiniteRootedClass_iff_isInfiniteRooted
    (c : LocallyFiniteRootedClass) :
    c ∈ SimpleGraph.InfiniteLocallyFiniteRootedClass ↔ IsInfiniteRooted c.1 := by
  rw [SimpleGraph.mem_infiniteLocallyFiniteRootedClass_iff_infinite, isInfiniteRooted_def]
  obtain ⟨x, hx⟩ := RootedCountableClass.exists_rep c.1
  constructor
  · intro hall
    exact ⟨x, hx, hall x hx⟩
  · rintro ⟨y, hy, hyinf⟩ g hg
    obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp (hy.trans hg.symm)
    intro hfin
    have _ : Finite g.verts := hfin.to_subtype
    have _ : Finite y.verts := Finite.of_equiv _ e.toIso.toEquiv.symm
    exact hyinf (Set.toFinite _)

/-- Membership in `SimpleGraph.InfiniteLocallyFiniteRootedClass` is the negation of
`IsFiniteClass`. -/
theorem mem_infiniteLocallyFiniteRootedClass_iff_not_isFiniteClass
    (c : LocallyFiniteRootedClass) :
    c ∈ SimpleGraph.InfiniteLocallyFiniteRootedClass ↔ ¬ IsFiniteClass c := by
  rw [mem_infiniteLocallyFiniteRootedClass_iff_isInfiniteRooted, isInfiniteRooted_def,
    isFiniteClass_def]
  obtain ⟨x, hx⟩ := RootedCountableClass.exists_rep c.1
  constructor
  · rintro ⟨y, hy, hyinf⟩ ⟨z, hz, hzfin⟩
    obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp (hy.trans hz.symm)
    have _ : Finite z.verts := hzfin.to_subtype
    have _ : Finite y.verts := Finite.of_equiv _ e.toIso.toEquiv.symm
    exact hyinf (Set.toFinite _)
  · intro hnf
    refine ⟨x, hx, fun hfin ↦ hnf ⟨x, hx, hfin⟩⟩

end RootedClassPredicates

/-! ### 2. Labeled Trees, Degrees, and Maximum Degree -/

section LabeledTrees

/-- The type of labeled trees on vertex set `Fin n`. -/
abbrev LabeledTree (n : ℕ) : Type := {T : SimpleGraph (Fin n) // T.IsTree}

/-- Finiteness of `LabeledTree n` via injection into `SimpleGraph (Fin n)`. -/
noncomputable scoped instance instFintypeLabeledTree (n : ℕ) : Fintype (LabeledTree n) := by
  have _ : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  exact Fintype.ofFinite (LabeledTree n)

/-- Discrete measurable space on `LabeledTree n`. -/
scoped instance instMeasurableSpaceLabeledTree (n : ℕ) : MeasurableSpace (LabeledTree n) := ⊤

/-- Every set of labeled trees on `Fin n` is measurable. -/
scoped instance instDiscreteMeasurableSpaceLabeledTree (n : ℕ) :
    DiscreteMeasurableSpace (LabeledTree n) := ⟨fun _ ↦ trivial⟩

/-- The degree of vertex `i` in a labeled tree `T` on `Fin n`, defined via neighborhood
cardinality so no `DecidableRel` hypothesis is required. -/
noncomputable def treeDeg {n : ℕ} (T : LabeledTree n) (i : Fin n) : ℕ :=
  (T.1.neighborSet i).ncard

theorem treeDeg_def {n : ℕ} (T : LabeledTree n) (i : Fin n) :
    treeDeg T i = (T.1.neighborSet i).ncard := rfl

/-- When adjacency is decidable, `treeDeg T i` equals `SimpleGraph.degree`. -/
theorem treeDeg_eq_degree {n : ℕ} (T : LabeledTree n) [DecidableRel T.1.Adj] (i : Fin n) :
    treeDeg T i = T.1.degree i :=
  T.1.ncard_neighborSet i

/-- Every vertex of a labeled tree on `n ≥ 2` vertices has degree at least `1`. -/
theorem treeDeg_pos {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) (i : Fin n) :
    1 ≤ treeDeg T i := by
  have _ : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  exact T.2.pos_ncard_neighborSet i

/-- In any labeled tree on `n ≥ 2` vertices, `∑ i, (treeDeg T i - 1) = n - 2`. -/
theorem sum_treeDeg_sub_one {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    ∑ i : Fin n, (treeDeg T i - 1) = n - 2 := by
  have _ : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  simpa [treeDeg] using T.2.sum_ncard_neighborSet_sub_one

/-- In any labeled tree on `n ≥ 2` vertices, the sum of all degrees is `2 * n - 2`. -/
theorem sum_treeDeg {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    ∑ i : Fin n, treeDeg T i = 2 * n - 2 := by
  have hsub := sum_treeDeg_sub_one hn T
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ treeDeg T i :=
    fun i _ ↦ treeDeg_pos hn T i
  rw [Finset.sum_tsub_distrib Finset.univ hpos, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hsub
  have hge : n ≤ ∑ i : Fin n, treeDeg T i := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, treeDeg T i := Finset.sum_le_sum hpos
  omega

/-- Every vertex of a labeled tree on `n ≥ 2` vertices has degree at most `n - 1`. -/
theorem treeDeg_le_sub_one {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) (i : Fin n) :
    treeDeg T i ≤ n - 1 := by
  have hsum := sum_treeDeg_sub_one hn T
  have hle : treeDeg T i - 1 ≤ ∑ j : Fin n, (treeDeg T j - 1) :=
    Finset.single_le_sum (f := fun j ↦ treeDeg T j - 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hpos := treeDeg_pos hn T i
  omega

/-- Maximum vertex degree `D(T) = max_i d_i` of a labeled tree `T` on `Fin n`. -/
noncomputable def maxTreeDeg {n : ℕ} (T : LabeledTree n) : ℕ :=
  Finset.univ.sup (treeDeg T)

theorem maxTreeDeg_def {n : ℕ} (T : LabeledTree n) :
    maxTreeDeg T = Finset.univ.sup (treeDeg T) := rfl

/-- Every vertex degree is bounded above by `maxTreeDeg T`. -/
theorem le_maxTreeDeg {n : ℕ} (T : LabeledTree n) (i : Fin n) :
    treeDeg T i ≤ maxTreeDeg T :=
  Finset.le_sup (f := treeDeg T) (Finset.mem_univ i)

/-- `maxTreeDeg T ≤ k` iff every vertex has degree at most `k`. -/
theorem maxTreeDeg_le_iff {n : ℕ} (T : LabeledTree n) (k : ℕ) :
    maxTreeDeg T ≤ k ↔ ∀ i : Fin n, treeDeg T i ≤ k := by
  simp [maxTreeDeg, Finset.sup_le_iff]

/-- For positive `k`, `maxTreeDeg T < k` iff every vertex has degree strictly less than `k`. -/
theorem maxTreeDeg_lt_iff {n : ℕ} (T : LabeledTree n) {k : ℕ} (hk : 0 < k) :
    maxTreeDeg T < k ↔ ∀ i : Fin n, treeDeg T i < k := by
  rw [Nat.lt_iff_le_pred hk, maxTreeDeg_le_iff]
  exact forall_congr' fun i ↦ (Nat.lt_iff_le_pred hk).symm

/-- `k < maxTreeDeg T` iff some vertex has degree strictly greater than `k`. -/
theorem lt_maxTreeDeg_iff {n : ℕ} (T : LabeledTree n) (k : ℕ) :
    k < maxTreeDeg T ↔ ∃ i : Fin n, k < treeDeg T i := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    exact (not_le_of_gt h) ((maxTreeDeg_le_iff T k).mpr hno)
  · rintro ⟨i, hi⟩
    exact lt_of_lt_of_le hi (le_maxTreeDeg T i)

/-- In any labeled tree on `n ≥ 2` vertices, `maxTreeDeg T ≤ n - 1`. -/
theorem maxTreeDeg_le_sub_one {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    maxTreeDeg T ≤ n - 1 :=
  (maxTreeDeg_le_iff T (n - 1)).mpr fun i ↦ treeDeg_le_sub_one hn T i

end LabeledTrees

/-! ### 3. Rooted Graph Classes and Random Local Convergence -/

section LocalConvergence

/-- Probability `p(R, F, ρ)` that the closed `R`-ball around the root of a random rooted graph
drawn from `ρ` is rooted isomorphic to `F`. -/
noncomputable def ballProb (R : ℕ) (F : SimpleGraph.RootedCountableClass)
    (ρ : Measure SimpleGraph.LocallyFiniteRootedClass) : ℝ :=
  ρ.real (SimpleGraph.LocallyFiniteRootedClass.ballCylinder R F)

theorem ballProb_def (R : ℕ) (F : SimpleGraph.RootedCountableClass)
    (ρ : Measure SimpleGraph.LocallyFiniteRootedClass) :
    ballProb R F ρ = ρ.real (SimpleGraph.LocallyFiniteRootedClass.ballCylinder R F) := rfl

/-- For a connected finite graph `G`, `SimpleGraph.componentRootedClass` agrees with the
`RootedCountableGraph` class of `(G, v)` on closed `R`-balls. -/
theorem componentRootedClass_ballClass_eq_of_connected {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (v : V) (R : ℕ) :
    (SimpleGraph.componentRootedClass G
        (SimpleGraph.IsLocallyFinite.of_finite G) v).1.ballClass R =
      (SimpleGraph.RootedCountableClass.mk
        (SimpleGraph.RootedCountableGraph.ofCountable G hconn v)).ballClass R :=
  congrArg (fun c ↦ c.ballClass R)
    (SimpleGraph.componentRootedClass_eq_of_connected G hconn
      (SimpleGraph.IsLocallyFinite.of_finite G) v)

/-- The ball probability `p(R, F, U(G))` under `SimpleGraph.empiricalRootMeasure G` equals the
fraction of vertices of `G` whose closed `R`-ball lies in class `F` (`Finset.filter` form). -/
theorem ballProb_empiricalRootMeasure {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R : ℕ) (F : SimpleGraph.RootedCountableClass)
    [DecidablePred fun v : V ↦
      (SimpleGraph.componentRootedClass G
        (SimpleGraph.IsLocallyFinite.of_finite G) v).1.ballClass R = F] :
    ballProb R F (SimpleGraph.empiricalRootMeasure G) =
      ((Finset.univ.filter fun v : V ↦
          (SimpleGraph.componentRootedClass G
            (SimpleGraph.IsLocallyFinite.of_finite G) v).1.ballClass R = F).card : ℝ) /
        (Fintype.card V : ℝ) := by
  let : DecidablePred fun v : V ↦
      SimpleGraph.componentRootedClass G (SimpleGraph.IsLocallyFinite.of_finite G) v ∈
        SimpleGraph.LocallyFiniteRootedClass.ballCylinder R F :=
    ‹_›
  rw [ballProb_def,
    SimpleGraph.empiricalRootMeasure_real_apply G (SimpleGraph.measurableSet_ballCylinder R F)]
  congr 3

/-- `Set.ncard` form of `ballProb_empiricalRootMeasure` requiring no decidability instance. -/
theorem ballProb_empiricalRootMeasure_ncard {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R : ℕ) (F : SimpleGraph.RootedCountableClass) :
    ballProb R F (SimpleGraph.empiricalRootMeasure G) =
      ({v : V | (SimpleGraph.componentRootedClass G
        (SimpleGraph.IsLocallyFinite.of_finite G) v).1.ballClass R = F}.ncard : ℝ) /
        (Fintype.card V : ℝ) := by
  classical
  rw [ballProb_empiricalRootMeasure, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 3
  ext v
  simp

/-- Random local convergence of a sequence of random finite graphs `G n` to a Borel probability
distribution `ρ` on locally finite rooted isomorphism classes (Deák, Definition 1). -/
def HasRandomLocalLimit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, Ω n → SimpleGraph (V n))
    (ρ : Measure SimpleGraph.LocallyFiniteRootedClass) : Prop :=
  IsProbabilityMeasure ρ ∧
    ∀ (R : ℕ), 0 < R →
      ∀ (F : SimpleGraph.RootedCountableClass),
        (∃ x : SimpleGraph.RootedCountableGraph,
          SimpleGraph.RootedCountableClass.mk x = F ∧ x.verts.Finite) →
        ∀ ε : ℝ, 0 < ε →
          Filter.Tendsto
            (fun n ↦ (P n).real {ω |
              |ballProb R F (SimpleGraph.empiricalRootMeasure (G n ω)) - ballProb R F ρ| > ε})
            Filter.atTop (nhds 0)

theorem hasRandomLocalLimit_def
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, Ω n → SimpleGraph (V n))
    (ρ : Measure SimpleGraph.LocallyFiniteRootedClass) :
    HasRandomLocalLimit P G ρ =
      (IsProbabilityMeasure ρ ∧
        ∀ (R : ℕ), 0 < R →
          ∀ (F : SimpleGraph.RootedCountableClass),
            (∃ x : SimpleGraph.RootedCountableGraph,
              SimpleGraph.RootedCountableClass.mk x = F ∧ x.verts.Finite) →
            ∀ ε : ℝ, 0 < ε →
              Filter.Tendsto
                (fun n ↦ (P n).real {ω |
                  |ballProb R F (SimpleGraph.empiricalRootMeasure (G n ω)) -
                    ballProb R F ρ| > ε})
                Filter.atTop (nhds 0)) := rfl

end LocalConvergence

/-! ### 4. Composition Product-Sum Identity (Lemma 1) -/

section CompositionIdentity

/-- The finset of positive `n`-part compositions of `m`, represented as shifted `piAntidiag`
tuples `fun i ↦ f i + 1` with `∑ i, f i = m - n`. -/
def posCompositions (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (m - n)).image (fun f i ↦ f i + 1)

theorem posCompositions_def (n m : ℕ) :
    posCompositions n m =
      (Finset.piAntidiag (Finset.univ : Finset (Fin n)) (m - n)).image (fun f i ↦ f i + 1) :=
  rfl

/-- Membership characterization of `posCompositions n m` when `n ≤ m`. -/
theorem mem_posCompositions_iff {n m : ℕ} (hnm : n ≤ m) (d : Fin n → ℕ) :
    d ∈ posCompositions n m ↔ (∀ i : Fin n, 0 < d i) ∧ ∑ i : Fin n, d i = m := by
  simp only [posCompositions, Finset.mem_image, Finset.mem_piAntidiag, Finset.mem_univ,
    implies_true, and_true]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i ↦ Nat.succ_pos _, ?_⟩
    rw [Finset.sum_add_distrib, hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega
  · rintro ⟨hpos, hsum⟩
    refine ⟨fun i ↦ d i - 1, ?_, funext fun i ↦ Nat.sub_add_cancel (hpos i)⟩
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ d i := fun i _ ↦ hpos i
    rw [Finset.sum_tsub_distrib Finset.univ h1, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]

private theorem sum_choose_hockey_stick (a s : ℕ) :
    ∑ k ∈ Finset.range (s + 1), Nat.choose (a + k) k = Nat.choose (a + s + 1) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (a + s + 1) s
    change (a + s + 1).choose s + (a + (s + 1)).choose (s + 1) =
      (a + (s + 1) + 1).choose (s + 1)
    rw [show a + (s + 1) = a + s + 1 by omega, show a + s + 1 + 1 = (a + s + 1).succ from rfl]
    exact h.symm

private theorem sum_succ_mul_choose_conv (a s : ℕ) :
    ∑ k ∈ Finset.range (s + 1), (k + 1) * Nat.choose (a + s - k) (s - k) =
      Nat.choose (a + s + 2) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsplit :
        ∑ k ∈ Finset.range (s + 2), (k + 1) * Nat.choose (a + (s + 1) - k) (s + 1 - k) =
          (∑ k ∈ Finset.range (s + 2), Nat.choose (a + (s + 1) - k) (s + 1 - k)) +
            ∑ k ∈ Finset.range (s + 1), (k + 1) * Nat.choose (a + s - k) (s - k) := by
      rw [Finset.sum_range_succ' (fun k ↦ (k + 1) * Nat.choose (a + (s + 1) - k) (s + 1 - k))
        (s + 1)]
      rw [Finset.sum_range_succ' (fun k ↦ Nat.choose (a + (s + 1) - k) (s + 1 - k)) (s + 1)]
      have hterm :
          ∑ k ∈ Finset.range (s + 1),
              (k + 1 + 1) * Nat.choose (a + (s + 1) - (k + 1)) (s + 1 - (k + 1)) =
            (∑ k ∈ Finset.range (s + 1), Nat.choose (a + (s + 1) - (k + 1)) (s + 1 - (k + 1))) +
              ∑ k ∈ Finset.range (s + 1), (k + 1) * Nat.choose (a + s - k) (s - k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show a + (s + 1) - (k + 1) = a + s - k by omega,
          show s + 1 - (k + 1) = s - k by omega]
        ring
      rw [hterm]
      simp only [zero_add, one_mul, Nat.sub_zero]
      omega
    have hrev :
        ∑ k ∈ Finset.range (s + 2), Nat.choose (a + (s + 1) - k) (s + 1 - k) =
          ∑ j ∈ Finset.range (s + 2), Nat.choose (a + j) j := by
      rw [← Finset.sum_range_reflect (fun j ↦ Nat.choose (a + j) j) (s + 2)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show s + 2 - 1 - k = s + 1 - k by omega, show a + (s + 1 - k) = a + (s + 1) - k by omega]
    rw [hsplit, hrev, sum_choose_hockey_stick a (s + 1), ih]
    have h := Nat.choose_succ_succ (a + s + 2) s
    change (a + (s + 1) + 1).choose (s + 1) + (a + s + 2).choose s =
      (a + (s + 1) + 2).choose (s + 1)
    rw [show a + (s + 1) + 1 = a + s + 2 by omega,
      show a + (s + 1) + 2 = (a + s + 2).succ by omega,
      show s + 1 = s.succ from rfl, add_comm]
    exact h.symm

/-- Shifted form of Lemma 1: for `n ≥ 1` and any `s : ℕ`, summing `∏ i : Fin n, (f i + 1)` over
all `f ∈ Finset.piAntidiag Finset.univ s` equals `Nat.choose (2 * n + s - 1) s`. -/
theorem sum_prod_succ_piAntidiag {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) s, ∏ i : Fin n, (f i + 1) =
      Nat.choose (2 * n + s - 1) s := by
  revert s
  refine Nat.le_induction ?_ ?_ n hn
  · intro s
    have huniq : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) s = {fun _ ↦ s} := by
      ext f
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
        Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro h
        ext i
        rw [Fin.eq_zero i, h]
      · rintro rfl
        rfl
    rw [huniq, Finset.sum_singleton, Fin.prod_univ_one]
    rw [show 2 * 1 + s - 1 = s + 1 by omega]
    exact (Nat.choose_succ_self_right s).symm
  · intro m hm ih s
    let consNat (k : ℕ) (g : Fin m → ℕ) : Fin (m + 1) → ℕ := Fin.cons (α := fun _ ↦ ℕ) k g
    have hcons_inj : ∀ k : ℕ, Function.Injective (consNat k) :=
      fun k ↦ Fin.cons_right_injective (α := fun _ ↦ ℕ) k
    have hpi :
        Finset.piAntidiag (Finset.univ : Finset (Fin (m + 1))) s =
          (Finset.range (s + 1)).biUnion fun k ↦
            (Finset.piAntidiag (Finset.univ : Finset (Fin m)) (s - k)).image (consNat k) := by
      ext f
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hf
        rw [Fin.sum_univ_succ] at hf
        refine ⟨f 0, by omega, fun i ↦ f i.succ, by omega, Fin.cons_self_tail f⟩
      · rintro ⟨k, hk, g, hg, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hg]
        omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ) fun k ↦
        (Finset.piAntidiag (Finset.univ : Finset (Fin m)) (s - k)).image (consNat k) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf₁ hf₂
      rw [Finset.mem_image] at hf₁ hf₂
      obtain ⟨g₁, _, rfl⟩ := hf₁
      obtain ⟨g₂, _, hcons⟩ := hf₂
      have h0 : k₂ = k₁ := by simpa [consNat] using congrFun hcons 0
      exact hne h0.symm
    rw [hpi, Finset.sum_biUnion hdisj]
    have hinner : ∀ k ∈ Finset.range (s + 1),
        ∑ f ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin m)) (s - k)).image (consNat k),
            ∏ i : Fin (m + 1), (f i + 1) =
          (k + 1) * Nat.choose (2 * m + (s - k) - 1) (s - k) := by
      intro k _
      rw [Finset.sum_image (fun g₁ _ g₂ _ h ↦ hcons_inj k h)]
      have hprod : ∀ g : Fin m → ℕ,
          ∏ i : Fin (m + 1), (consNat k g i + 1) = (k + 1) * ∏ i : Fin m, (g i + 1) := by
        intro g
        rw [Fin.prod_univ_succ]
        simp [consNat]
      simp_rw [hprod, ← Finset.mul_sum, ih (s - k)]
    rw [Finset.sum_congr rfl hinner]
    have hconv := sum_succ_mul_choose_conv (2 * m - 1) s
    have hlhs :
        ∑ k ∈ Finset.range (s + 1), (k + 1) * Nat.choose (2 * m + (s - k) - 1) (s - k) =
          ∑ k ∈ Finset.range (s + 1), (k + 1) * Nat.choose (2 * m - 1 + s - k) (s - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show 2 * m + (s - k) - 1 = 2 * m - 1 + s - k by omega]
    rw [hlhs, hconv, show 2 * m - 1 + s + 2 = 2 * (m + 1) + s - 1 by omega]

/-- **Lemma 1** (`\label{sum_prod_deg}` / `\label{alt_prod_osszeg}`): for `1 ≤ n ≤ m`, the sum of
`∏ i, d i` over all positive `n`-part compositions `d` of `m` equals
`Nat.choose (n + m - 1) (m - n)`. -/
theorem sum_prod_posCompositions {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∑ d ∈ posCompositions n m, ∏ i : Fin n, d i = Nat.choose (n + m - 1) (m - n) := by
  rw [posCompositions_def, Finset.sum_image]
  · rw [sum_prod_succ_piAntidiag hn (m - n), show 2 * n + (m - n) - 1 = n + m - 1 by omega]
  · intro f₁ _ f₂ _ h
    ext i
    exact Nat.succ.inj (congrFun h i)

end CompositionIdentity

/-! ### 5. The Random Tree Distribution `Π_n`, Eq. (1), and Remark 1 -/

section DeakDistribution

/-- Unnormalized weight `∏ i, (treeDeg T i)!` assigned to a labeled tree `T` on `Fin n`. -/
noncomputable def deakTreeWeight {n : ℕ} (T : LabeledTree n) : ℕ :=
  ∏ i : Fin n, (treeDeg T i)!

theorem deakTreeWeight_def {n : ℕ} (T : LabeledTree n) :
    deakTreeWeight T = ∏ i : Fin n, (treeDeg T i)! := rfl

/-- Every labeled tree has positive weight. -/
theorem deakTreeWeight_pos {n : ℕ} (T : LabeledTree n) : 0 < deakTreeWeight T :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (treeDeg T i)

/-- Normalizing constant `C_n = (n - 2)! * Nat.choose (3 * n - 3) (n - 2)` of `Π_n`
(Remark 1, `\label{konst}`). -/
def deakTreeConst (n : ℕ) : ℕ :=
  (n - 2)! * Nat.choose (3 * n - 3) (n - 2)

theorem deakTreeConst_def (n : ℕ) :
    deakTreeConst n = (n - 2)! * Nat.choose (3 * n - 3) (n - 2) := rfl

/-- The normalizing constant `deakTreeConst n` is positive for `n ≥ 2`. -/
theorem deakTreeConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < deakTreeConst n :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega))

private theorem prod_factorial_eq_prod_mul_prod_pred_factorial {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 0 < d i) :
    ∏ i : Fin n, (d i)! = (∏ i : Fin n, d i) * ∏ i : Fin n, (d i - 1)! := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : d i = (d i - 1) + 1 := (Nat.sub_add_cancel (hd i)).symm
  conv_lhs => rw [hi, Nat.factorial_succ, ← hi]

/-- **Eq. (1) in `ℕ`** (`\label{deg_seq_prob}`): for `n ≥ 2` and any valid positive degree
sequence `d ∈ posCompositions n (2 * n - 2)`, the total `deakTreeWeight` over labeled trees with
degree sequence `d` equals `(n - 2)! * ∏ i, d i`. -/
theorem sum_deakTreeWeight_degSeq {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd : d ∈ posCompositions n (2 * n - 2)) :
    ∑ T ∈ Finset.univ.filter (fun T : LabeledTree n ↦ ∀ i, treeDeg T i = d i),
        deakTreeWeight T =
      (n - 2)! * ∏ i : Fin n, d i := by
  classical
  have ⟨hpos, hsum⟩ := (mem_posCompositions_iff (by omega) d).mp hd
  have hconst : ∀ T ∈ Finset.univ.filter (fun T : LabeledTree n ↦ ∀ i, treeDeg T i = d i),
      deakTreeWeight T = ∏ i : Fin n, (d i)! := by
    intro T hT
    have hdeg := (Finset.mem_filter.mp hT).2
    simp only [deakTreeWeight_def]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hdeg i]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hsum_pred : ∑ i : Fin n, (d i - 1) = n - 2 := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ d i := fun i _ ↦ hpos i
    rw [Finset.sum_tsub_distrib Finset.univ h1, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hcard :
      (Finset.univ.filter (fun T : LabeledTree n ↦ ∀ i, treeDeg T i = d i)).card =
        Nat.multinomial Finset.univ (fun i ↦ d i - 1) := by
    have hsub :
        {T : LabeledTree n // ∀ i, treeDeg T i = d i} ≃
          {T : SimpleGraph (Fin n) // T.IsTree ∧ ∀ i, (T.neighborSet i).ncard = d i} :=
      { toFun := fun ⟨⟨T, hT⟩, hdeg⟩ ↦ ⟨T, hT, hdeg⟩
        invFun := fun ⟨T, hT, hdeg⟩ ↦ ⟨⟨T, hT⟩, hdeg⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr hsub,
      SimpleGraph.natCard_isTree_ncard_neighborSet_eq (by simpa using hn) d]
    have hcond : (∀ i : Fin n, 1 ≤ d i) ∧ ∑ i : Fin n, (d i - 1) = Fintype.card (Fin n) - 2 :=
      ⟨fun i ↦ hpos i, by rw [Fintype.card_fin]; exact hsum_pred⟩
    split_ifs
    rfl
  rw [hcard, prod_factorial_eq_prod_mul_prod_pred_factorial hpos]
  calc Nat.multinomial Finset.univ (fun i ↦ d i - 1) *
          ((∏ i : Fin n, d i) * ∏ i : Fin n, (d i - 1)!)
      = ((∏ i : Fin n, (d i - 1)!) * Nat.multinomial Finset.univ (fun i ↦ d i - 1)) *
          ∏ i : Fin n, d i := by ring
    _ = (∑ i : Fin n, (d i - 1))! * ∏ i : Fin n, d i := by
        rw [Nat.multinomial_spec Finset.univ (fun i ↦ d i - 1)]
    _ = (n - 2)! * ∏ i : Fin n, d i := by rw [hsum_pred]

/-- **Remark 1** (`\label{konst}`): for `n ≥ 2`, the sum of `deakTreeWeight T` over all labeled
trees `T` on `Fin n` equals `deakTreeConst n = (n - 2)! * Nat.choose (3 * n - 3) (n - 2)`. -/
theorem sum_deakTreeWeight_eq_const {n : ℕ} (hn : 2 ≤ n) :
    ∑ T : LabeledTree n, deakTreeWeight T = deakTreeConst n := by
  classical
  have hmap : ∀ T ∈ (Finset.univ : Finset (LabeledTree n)),
      treeDeg T ∈ posCompositions n (2 * n - 2) := fun T _ ↦
    (mem_posCompositions_iff (by omega) (treeDeg T)).mpr ⟨treeDeg_pos hn T, sum_treeDeg hn T⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfib : ∀ d ∈ posCompositions n (2 * n - 2),
      ∑ T ∈ Finset.univ.filter (fun T : LabeledTree n ↦ treeDeg T = d), deakTreeWeight T =
        (n - 2)! * ∏ i : Fin n, d i := by
    intro d hd
    have hfilt :
        Finset.univ.filter (fun T : LabeledTree n ↦ treeDeg T = d) =
          Finset.univ.filter (fun T : LabeledTree n ↦ ∀ i, treeDeg T i = d i) := by
      ext T
      simp [funext_iff]
    rw [hfilt]
    exact sum_deakTreeWeight_degSeq hn hd
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum,
    sum_prod_posCompositions (by omega) (by omega), deakTreeConst_def]
  rw [show n + (2 * n - 2) - 1 = 3 * n - 3 by omega,
    show 2 * n - 2 - n = n - 2 by omega]

/-- The Deák random tree distribution `Π_n` on `LabeledTree n`, assigning mass
`(deakTreeWeight T) / (deakTreeConst n)` to each labeled tree `T` (a probability measure for
`n ≥ 2`). -/
noncomputable def deakTreeMeasure (n : ℕ) (_hn : 2 ≤ n) : Measure (LabeledTree n) :=
  Measure.sum fun T : LabeledTree n ↦
    ((deakTreeWeight T : ℝ≥0∞) / (deakTreeConst n : ℝ≥0∞)) • Measure.dirac T

/-- `deakTreeMeasure n hn` is a probability measure on `LabeledTree n`. -/
instance instIsProbabilityMeasureDeakTreeMeasure (n : ℕ) (hn : 2 ≤ n) :
    IsProbabilityMeasure (deakTreeMeasure n hn) := by
  refine ⟨?_⟩
  rw [deakTreeMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_deakTreeWeight_eq_const hn]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (deakTreeConst_pos hn).ne')
    (ENNReal.natCast_ne_top _)

/-- Real-valued probability of an arbitrary event `s : Set (LabeledTree n)` under
`deakTreeMeasure n hn` (`Finset.filter` form). -/
theorem deakTreeMeasure_real_apply {n : ℕ} (hn : 2 ≤ n) (s : Set (LabeledTree n))
    [DecidablePred (· ∈ s)] :
    (deakTreeMeasure n hn).real s =
      (∑ T ∈ Finset.univ.filter (· ∈ s), (deakTreeWeight T : ℝ)) / (deakTreeConst n : ℝ) := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  rw [Measure.real_def, deakTreeMeasure, Measure.sum_apply _ hs, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun T _ ↦ ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast]

/-- Indicator-sum form of `deakTreeMeasure_real_apply` requiring no decidability instance. -/
theorem deakTreeMeasure_real_apply_indicator {n : ℕ} (hn : 2 ≤ n) (s : Set (LabeledTree n)) :
    (deakTreeMeasure n hn).real s =
      (∑ T : LabeledTree n, s.indicator (fun T ↦ (deakTreeWeight T : ℝ)) T) /
        (deakTreeConst n : ℝ) := by
  classical
  rw [deakTreeMeasure_real_apply, Finset.sum_filter]
  refine congrArg (· / (deakTreeConst n : ℝ)) (Finset.sum_congr rfl fun T _ ↦ ?_)
  simp [Set.indicator]

/-- Single-tree probability `Π_n({T}) = (∏ i, d_i!) / C_n`. -/
theorem deakTreeMeasure_real_singleton {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    (deakTreeMeasure n hn).real {T} = (deakTreeWeight T : ℝ) / (deakTreeConst n : ℝ) := by
  classical
  rw [deakTreeMeasure_real_apply]
  have hfilt :
      Finset.univ.filter (fun S : LabeledTree n ↦ S ∈ ({T} : Set (LabeledTree n))) = {T} := by
    ext S
    simp
  rw [hfilt, Finset.sum_singleton]

/-- Expectation under `deakTreeMeasure n hn` as a weighted finite sum. -/
theorem deakTreeMeasure_integral {n : ℕ} (hn : 2 ≤ n) (f : LabeledTree n → ℝ) :
    ∫ T, f T ∂(deakTreeMeasure n hn) =
      (∑ T : LabeledTree n, (deakTreeWeight T : ℝ) * f T) / (deakTreeConst n : ℝ) := by
  rw [integral_fintype (Integrable.of_finite), Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [smul_eq_mul, deakTreeMeasure_real_singleton hn T, div_mul_eq_mul_div]

/-- **Eq. (1)** (`\label{deg_seq_prob}`): for `n ≥ 2` and any valid degree sequence
`d ∈ posCompositions n (2 * n - 2)`, the probability under `Π_n` that a random tree has degree
sequence `d` equals `(∏ i, d i) / Nat.choose (3 * n - 3) (n - 2)`. -/
theorem deakTreeMeasure_real_degSeq {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hd : d ∈ posCompositions n (2 * n - 2)) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | ∀ i, treeDeg T i = d i} =
      (∏ i : Fin n, (d i : ℝ)) / (Nat.choose (3 * n - 3) (n - 2) : ℝ) := by
  classical
  rw [deakTreeMeasure_real_apply]
  simp only [Set.mem_ofPred_eq]
  have hsum :
      ∑ T ∈ Finset.univ.filter (fun T : LabeledTree n ↦ ∀ i, treeDeg T i = d i),
          (deakTreeWeight T : ℝ) =
        ((n - 2)! : ℝ) * ∏ i : Fin n, (d i : ℝ) := by
    rw [← Nat.cast_sum, sum_deakTreeWeight_degSeq hn hd, Nat.cast_mul, Nat.cast_prod]
  rw [hsum, deakTreeConst_def, Nat.cast_mul]
  have hfac : ((n - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_div_mul_left _ _ hfac

/-- Relabel the vertices of a labeled tree `T` on `Fin n` by a permutation `σ : Equiv.Perm (Fin n)`
so that `(relabelTree σ T).1.Adj u v ↔ T.1.Adj (σ.symm u) (σ.symm v)`. -/
def relabelTree {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabeledTree n) : LabeledTree n :=
  ⟨T.1.comap σ.symm, by
    let iso : T.1 ≃g T.1.comap σ.symm :=
      { toEquiv := σ
        map_rel_iff' := fun {a b} ↦ by
          change T.1.Adj (σ.symm (σ a)) (σ.symm (σ b)) ↔ T.1.Adj a b
          simp }
    have _ : Nonempty (Fin n) := T.2.connected.nonempty
    refine ⟨⟨fun u v ↦ ?_⟩, fun v c hc ↦ ?_⟩
    · simpa [iso] using (T.2.connected (σ.symm u) (σ.symm v)).map iso.toHom
    · exact T.2.isAcyclic (c.map iso.symm.toHom)
        ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f := iso.symm.toHom)
          iso.symm.injective).mpr hc)⟩

/-- `relabelTree` as an equivalence on `LabeledTree n`. -/
def relabelTreeEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    LabeledTree n ≃ LabeledTree n where
  toFun := relabelTree σ
  invFun := relabelTree σ.symm
  left_inv T := Subtype.ext <| by
    ext u v
    simp [relabelTree]
  right_inv T := Subtype.ext <| by
    ext u v
    simp [relabelTree]

/-- Relabeling by `σ` transports vertex degrees via `σ.symm`. -/
theorem treeDeg_relabelTree {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabeledTree n) (i : Fin n) :
    treeDeg (relabelTree σ T) i = treeDeg T (σ.symm i) := by
  have himg : (relabelTree σ T).1.neighborSet i = σ '' (T.1.neighborSet (σ.symm i)) := by
    ext j
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image, relabelTree, SimpleGraph.comap_adj]
    constructor
    · intro h
      exact ⟨σ.symm j, h, σ.apply_symm_apply j⟩
    · rintro ⟨k, hk, rfl⟩
      simpa using hk
  rw [treeDeg_def, treeDeg_def, himg, Set.ncard_image_of_injective _ σ.injective]

/-- Relabeling preserves `deakTreeWeight`. -/
theorem deakTreeWeight_relabelTree {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabeledTree n) :
    deakTreeWeight (relabelTree σ T) = deakTreeWeight T := by
  simp only [deakTreeWeight_def, treeDeg_relabelTree]
  exact Fintype.prod_equiv σ.symm (fun i ↦ (treeDeg T (σ.symm i))!) (fun j ↦ (treeDeg T j)!)
    fun _ ↦ rfl

/-- Permutation invariance of `deakTreeMeasure`: pushing `Π_n` forward along `relabelTree σ`
recovers `Π_n`. -/
theorem deakTreeMeasure_map_relabelTree {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (deakTreeMeasure n hn).map (relabelTree σ) = deakTreeMeasure n hn := by
  classical
  ext s hs
  have hpre : MeasurableSet (relabelTree σ ⁻¹' s) := MeasurableSet.of_discrete
  rw [Measure.map_apply (measurable_of_finite _) hs]
  simp only [deakTreeMeasure, Measure.sum_apply _ hpre, Measure.sum_apply _ hs, tsum_fintype,
    smul_apply, smul_eq_mul, Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hs, Set.indicator,
    Set.mem_preimage, Pi.one_apply]
  refine Fintype.sum_equiv (relabelTreeEquiv σ) _ _ fun T ↦ ?_
  change _ * (if relabelTree σ T ∈ s then 1 else 0) =
    ((deakTreeWeight (relabelTree σ T) : ℝ≥0∞) / (deakTreeConst n : ℝ≥0∞)) *
      (if relabelTree σ T ∈ s then 1 else 0)
  rw [deakTreeWeight_relabelTree]

end DeakDistribution

/-! ### 6. Joint and Marginal Degree Distributions (Lemma 2) -/

section DegreeMarginals

private theorem sum_filter_compl_equiv {n k : ℕ} (S : Finset (Fin n)) [DecidablePred (· ∉ S)]
    (eCompl : {j : Fin n // j ∉ S} ≃ Fin (n - k)) (f : Fin n → ℕ) :
    ∑ j ∈ Finset.univ.filter (· ∉ S), f j = ∑ r : Fin (n - k), f (eCompl.symm r).1 := by
  rw [Finset.sum_subtype (Finset.univ.filter (· ∉ S))
    (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))) f]
  exact Fintype.sum_equiv eCompl (fun j : {j : Fin n // j ∉ S} ↦ f j.1)
    (fun r : Fin (n - k) ↦ f (eCompl.symm r).1) fun j ↦ by simp

private theorem prod_filter_compl_equiv {n k : ℕ} (S : Finset (Fin n)) [DecidablePred (· ∉ S)]
    (eCompl : {j : Fin n // j ∉ S} ≃ Fin (n - k)) (f : Fin n → ℕ) :
    ∏ j ∈ Finset.univ.filter (· ∉ S), f j = ∏ r : Fin (n - k), f (eCompl.symm r).1 := by
  rw [Finset.prod_subtype (Finset.univ.filter (· ∉ S))
    (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))) f]
  exact Fintype.prod_equiv eCompl (fun j : {j : Fin n // j ∉ S} ↦ f j.1)
    (fun r : Fin (n - k) ↦ f (eCompl.symm r).1) fun j ↦ by simp

private theorem deakTreeMeasure_real_deg_eq_aux {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (s : Fin k ↪ Fin n) (x : Fin k → ℕ) (hxpos : ∀ i, 0 < x i) (hM : ∑ i, x i ≤ n + k - 2) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | ∀ i, treeDeg T (s i) = x i} =
      (Nat.choose (3 * n - ∑ i, x i - k - 3) (n + k - 2 - ∑ i, x i) : ℝ) /
        (Nat.choose (3 * n - 3) (n - 2) : ℝ) * ∏ i : Fin k, (x i : ℝ) := by
  classical
  let M : ℕ := ∑ i : Fin k, x i
  have hMle : M ≤ n + k - 2 := hM
  let S : Finset (Fin n) := Finset.univ.image s
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ s.injective, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : Fintype.card {j : Fin n // j ∉ S} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hmem : Fintype.card {j : Fin n // j ∈ S} = k := by
      rw [Fintype.card_coe, hScard]
    exact congrArg (n - ·) hmem
  let eCompl : {j : Fin n // j ∉ S} ≃ Fin (n - k) :=
    (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin hcompl_card))
  let D : Finset (Fin n → ℕ) :=
    (posCompositions n (2 * n - 2)).filter fun d ↦ ∀ i : Fin k, d (s i) = x i
  have hT_decomp :
      Finset.univ.filter (fun T : LabeledTree n ↦ ∀ i, treeDeg T (s i) = x i) =
        D.biUnion fun d ↦ Finset.univ.filter fun T : LabeledTree n ↦ ∀ j, treeDeg T j = d j := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, D]
    constructor
    · intro hT
      refine ⟨treeDeg T, ⟨(mem_posCompositions_iff (by omega) _).mpr
        ⟨treeDeg_pos hn T, sum_treeDeg hn T⟩, hT⟩, fun _ ↦ rfl⟩
    · rintro ⟨d, ⟨_, hd⟩, hTd⟩ i
      rw [hTd (s i), hd i]
  have hdisj : Set.PairwiseDisjoint (D : Set (Fin n → ℕ)) fun d ↦
      Finset.univ.filter fun T : LabeledTree n ↦ ∀ j, treeDeg T j = d j := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT₁ hT₂
    apply hne
    ext j
    exact ((Finset.mem_filter.mp hT₁).2 j).symm.trans ((Finset.mem_filter.mp hT₂).2 j)
  have hweight_sum :
      ∑ T ∈ Finset.univ.filter (fun T : LabeledTree n ↦ ∀ i, treeDeg T (s i) = x i),
          deakTreeWeight T =
        (n - 2)! * ∑ d ∈ D, ∏ j : Fin n, d j := by
    rw [hT_decomp, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    exact sum_deakTreeWeight_degSeq hn (Finset.mem_filter.mp hd).1
  let extend (g : Fin (n - k) → ℕ) (j : Fin n) : ℕ :=
    if hj : j ∈ S then
      x (Classical.choose (Finset.mem_image.mp hj))
    else
      g (eCompl ⟨j, hj⟩)
  have hextend_mem : ∀ g i, extend g (s i) = x i := by
    intro g i
    have hsi : s i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp only [extend, hsi, ↓reduceDIte]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp hsi)).2
    rw [s.injective hspec]
  have hextend_notMem : ∀ g (j : Fin n) (hj : j ∉ S), extend g j = g (eCompl ⟨j, hj⟩) := by
    intro g j hj
    simp only [extend, hj, ↓reduceDIte]
  have hsum_split : ∀ f : Fin n → ℕ,
      ∑ j : Fin n, f j = (∑ i : Fin k, f (s i)) + ∑ r : Fin (n - k), f (eCompl.symm r).1 := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) f]
    congr 1
    · have hS : Finset.univ.filter (· ∈ S) = S := by ext j; simp
      rw [hS, Finset.sum_image (fun a _ b _ h ↦ s.injective h)]
    · exact sum_filter_compl_equiv S eCompl f
  have hprod_split : ∀ f : Fin n → ℕ,
      ∏ j : Fin n, f j = (∏ i : Fin k, f (s i)) * ∏ r : Fin (n - k), f (eCompl.symm r).1 := by
    intro f
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S) f]
    congr 1
    · have hS : Finset.univ.filter (· ∈ S) = S := by ext j; simp
      rw [hS, Finset.prod_image (fun a _ b _ h ↦ s.injective h)]
    · exact prod_filter_compl_equiv S eCompl f
  have hD_eq : D = (posCompositions (n - k) (2 * n - 2 - M)).image extend := by
    ext d
    simp only [D, Finset.mem_filter, mem_posCompositions_iff (by omega : n ≤ 2 * n - 2),
      Finset.mem_image, mem_posCompositions_iff (by omega : n - k ≤ 2 * n - 2 - M)]
    constructor
    · rintro ⟨⟨hdpos, hdsum⟩, hdx⟩
      let gd : Fin (n - k) → ℕ := fun r ↦ d (eCompl.symm r).1
      refine ⟨gd, ⟨fun r ↦ hdpos _, ?_⟩, ?_⟩
      · have hs := hsum_split d
        have hSsum : ∑ i : Fin k, d (s i) = M := Finset.sum_congr rfl fun i _ ↦ hdx i
        change ∑ r : Fin (n - k), d (eCompl.symm r).1 = 2 * n - 2 - M
        omega
      · ext j
        by_cases hj : j ∈ S
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          exact (hextend_mem gd i).trans (hdx i).symm
        · rw [hextend_notMem gd j hj]
          have heq : eCompl.symm (eCompl ⟨j, hj⟩) = ⟨j, hj⟩ := eCompl.symm_apply_apply _
          exact congrArg (fun u : {j : Fin n // j ∉ S} ↦ d u.1) heq
    · rintro ⟨g, ⟨hgpos, hgsum⟩, rfl⟩
      refine ⟨⟨fun j ↦ ?_, ?_⟩, fun i ↦ hextend_mem g i⟩
      · by_cases hj : j ∈ S
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          rw [hextend_mem g i]
          exact hxpos i
        · rw [hextend_notMem g j hj]
          exact hgpos _
      · rw [hsum_split]
        have h1 : ∑ i : Fin k, extend g (s i) = M :=
          Finset.sum_congr rfl fun i _ ↦ hextend_mem g i
        have h2 : ∑ r : Fin (n - k), extend g (eCompl.symm r).1 = ∑ r : Fin (n - k), g r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hextend_notMem g _ (eCompl.symm r).2]
          simp
        rw [h1, h2, hgsum]
        omega
  have hextend_inj : Function.Injective extend := by
    intro g₁ g₂ h
    ext r
    have h1 := congrFun h (eCompl.symm r).1
    rw [hextend_notMem g₁ _ (eCompl.symm r).2, hextend_notMem g₂ _ (eCompl.symm r).2] at h1
    simpa using h1
  have hsumD :
      ∑ d ∈ D, ∏ j : Fin n, d j =
        (∏ i : Fin k, x i) * Nat.choose (3 * n - M - k - 3) (n + k - 2 - M) := by
    rw [hD_eq, Finset.sum_image (fun g₁ _ g₂ _ h ↦ hextend_inj h)]
    have hterm : ∀ g ∈ posCompositions (n - k) (2 * n - 2 - M),
        ∏ j : Fin n, extend g j = (∏ i : Fin k, x i) * ∏ r : Fin (n - k), g r := by
      intro g _
      rw [hprod_split]
      congr 1
      · exact Finset.prod_congr rfl fun i _ ↦ hextend_mem g i
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [hextend_notMem g _ (eCompl.symm r).2]
        simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_prod_posCompositions (by omega) (by omega)]
    rw [show (n - k) + (2 * n - 2 - M) - 1 = 3 * n - M - k - 3 by omega,
      show 2 * n - 2 - M - (n - k) = n + k - 2 - M by omega]
  rw [deakTreeMeasure_real_apply]
  simp only [Set.mem_ofPred_eq]
  rw [← Nat.cast_sum, hweight_sum, hsumD, deakTreeConst_def]
  dsimp only [M]
  push_cast
  have hfac : ((n - 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac]

/-- **Lemma 2** (`\label{lemma_fokszam_eloszlas}`): for `2 ≤ n`, `k < n`, any injection
`s : Fin k ↪ Fin n`, and target degrees `x : Fin k → ℕ` with `∑ i, x i ≤ n + k - 2`, the
probability under `Π_n` that vertex `s i` has degree `x i` for all `i` equals
`choose (3n - M - k - 3) (n + k - 2 - M) / choose (3n - 3) (n - 2) * ∏ i, x i`. -/
theorem deakTreeMeasure_real_deg_eq {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (s : Fin k ↪ Fin n) (x : Fin k → ℕ) (hM : ∑ i, x i ≤ n + k - 2) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | ∀ i, treeDeg T (s i) = x i} =
      (Nat.choose (3 * n - ∑ i, x i - k - 3) (n + k - 2 - ∑ i, x i) : ℝ) /
        (Nat.choose (3 * n - 3) (n - 2) : ℝ) * ∏ i : Fin k, (x i : ℝ) := by
  by_cases hxpos : ∀ i : Fin k, 0 < x i
  · exact deakTreeMeasure_real_deg_eq_aux hn hk s x hxpos hM
  · push Not at hxpos
    obtain ⟨i₀, hi₀⟩ := hxpos
    have hx0 : x i₀ = 0 := Nat.eq_zero_of_le_zero hi₀
    have hempty : {T : LabeledTree n | ∀ i, treeDeg T (s i) = x i} = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hT
      have h1 := treeDeg_pos hn T (s i₀)
      have h2 := hT i₀
      omega
    have hprod0 : ∏ i : Fin k, (x i : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hx0])
    rw [hempty, measureReal_empty, hprod0, mul_zero]

/-- Prefix specialization of Lemma 2 for the first `k` vertices of `Fin n`. -/
theorem deakTreeMeasure_real_deg_prefix {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (x : Fin k → ℕ) (hM : ∑ i, x i ≤ n + k - 2) :
    (deakTreeMeasure n hn).real
        {T : LabeledTree n | ∀ i : Fin k, treeDeg T (Fin.castLT i (i.2.trans hk)) = x i} =
      (Nat.choose (3 * n - ∑ i, x i - k - 3) (n + k - 2 - ∑ i, x i) : ℝ) /
        (Nat.choose (3 * n - 3) (n - 2) : ℝ) * ∏ i : Fin k, (x i : ℝ) := by
  let s : Fin k ↪ Fin n :=
    { toFun := fun i ↦ Fin.castLT i (i.2.trans hk)
      inj' := by
        intro i j h
        simpa [Fin.ext_iff] using h }
  exact deakTreeMeasure_real_deg_eq hn hk s x hM

/-- Single-vertex degree marginal (`k = 1` specialization of Lemma 2): for `2 ≤ n`, `v : Fin n`,
and `d ≤ n - 1`, `Π_n(d_v = d) = d * choose (3n - d - 4) (n - d - 1) / choose (3n - 3) (n - 2)`. -/
theorem deakTreeMeasure_real_deg_singleton {n : ℕ} (hn : 2 ≤ n) (v : Fin n) {d : ℕ}
    (hd : d ≤ n - 1) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | treeDeg T v = d} =
      (d : ℝ) * (Nat.choose (3 * n - d - 4) (n - d - 1) : ℝ) /
        (Nat.choose (3 * n - 3) (n - 2) : ℝ) := by
  let s : Fin 1 ↪ Fin n := ⟨fun _ ↦ v, fun i j _ ↦ Subsingleton.elim i j⟩
  have hset :
      {T : LabeledTree n | treeDeg T v = d} =
        {T : LabeledTree n | ∀ i : Fin 1, treeDeg T (s i) = (fun _ ↦ d) i} := by
    ext T
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_one]
    rfl
  rw [hset, deakTreeMeasure_real_deg_eq hn (by omega : 1 < n) s (fun _ ↦ d) (by simp; omega)]
  simp only [Fin.sum_univ_one, Fin.prod_univ_one]
  rw [show 3 * n - d - 1 - 3 = 3 * n - d - 4 by omega,
    show n + 1 - 2 - d = n - d - 1 by omega]
  ring

/-- Any vertex degree `d ≥ n` occurs with probability `0` under `Π_n`. -/
theorem deakTreeMeasure_real_deg_eq_zero_of_gt {n : ℕ} (hn : 2 ≤ n) (v : Fin n) {d : ℕ}
    (hd : n ≤ d) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | treeDeg T v = d} = 0 := by
  have hempty : {T : LabeledTree n | treeDeg T v = d} = ∅ := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hT
    have hle := treeDeg_le_sub_one hn T v
    omega
  rw [hempty, measureReal_empty]

end DegreeMarginals

/-! ### 7. Small-`n` Sanity Witnesses -/

section SanityWitnesses

/-- Concrete value `deakTreeConst 2 = 0! * choose 3 0 = 1`. -/
theorem deakTreeConst_two : deakTreeConst 2 = 1 := by
  decide

/-- Concrete value `deakTreeConst 3 = 1! * choose 6 1 = 6`. -/
theorem deakTreeConst_three : deakTreeConst 3 = 6 := by
  decide

/-- Concrete value `deakTreeConst 4 = 2! * choose 9 2 = 72`. -/
theorem deakTreeConst_four : deakTreeConst 4 = 72 := by
  decide

/-- On `n = 3`, each vertex is the center (degree `2`) of the random `3`-vertex path with
probability `1 / 3`. -/
theorem deakTreeMeasure_real_deg_singleton_three (v : Fin 3) :
    (deakTreeMeasure 3 (by decide)).real {T : LabeledTree 3 | treeDeg T v = 2} = 1 / 3 := by
  rw [deakTreeMeasure_real_deg_singleton (by decide) v (by decide)]
  norm_num

end SanityWitnesses

end Papers.arxiv_1401_2521
