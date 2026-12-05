module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Al-Radhawi, David Angeli, "New
   Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov
   Functions", arXiv:1407.0662 (v2), https://arxiv.org/abs/1407.0662, DOI:
   https://doi.org/10.1109/TAC.2015.2427691. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0662.LyapunovStability
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Section VI.A: Relationship to Consensus Dynamics (Corollary 15)

Formalizes Section VI.A of M. A. Al-Radhawi and D. Angeli (`arXiv:1407.0662v2`, L766--779):
- **Perron--Frobenius left null vector** (`exists_pos_vecMul_outLaplacian_eq_zero`): for any
  strongly connected nonnegative weight matrix $A$, the out-Laplacian
  $L = \mathrm{diag}(A \mathbf{1}) - A$ is a block-irreducible $Z$-matrix with $L \mathbf{1} = 0$,
  yielding a unique (up to scaling) strictly positive left null vector $d \gg 0$ with
  $d^{\top} L = 0$.
- **Erratum Counterexample A (`corollary15_same_kinetics_counterexample`)**: on the 2-node
  strongly connected digraph, $F^+(x) = x$ and $F^-(x) = 2x$ both lie in $\mathscr{K}_{-L}$, yet
  $\dot{x} = -L(F^+(x) - F^-(x))$ leaves $\mathbb{R}_{\ge 0}^2$ and diverges from consensus.
- **Erratum Counterexample B (`corollary15_column_condition_counterexample`)**: on the 3-node
  strongly connected star $1 \leftrightarrow 0 \leftrightarrow 2$, column $1$ of $-L$ has a single
  positive entry, yet adjoining reverse kinetics at node $1$ strictly increases the max--min
  functional $\max_j F_j - \min_j F_j$.
- **Sharp Repaired Corollary 15 (`corollary15_consensus_repaired`)**: for any strongly connected
  weighted digraph with forward consensus kinetics $F^+$ and reverse consensus kinetics $F^-$
  supported on `uniqueInputNodes A`, every forward trajectory in $\mathbb{R}_{\ge 0}^V$ of
  $\dot{x} = -L(F^+(x) - F^-(x))$ preserves $d \cdot x(t)$, has nonincreasing $\max_j F_j(x(t))$
  and nondecreasing $\min_j F_j(x(t))$, and asymptotically reaches $F$-consensus.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology
open scoped NNReal

/-! ## Weighted Digraph Out-Laplacian and Perron--Frobenius Left Null Vector -/

/-- For a nonnegative weight matrix $A$, the out-Laplacian $L$ is a $Z$-matrix (so $-L$ is
Metzler). -/
theorem isZMatrix_outLaplacian {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : A.outLaplacian.IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  rw [Matrix.outLaplacian_apply_of_ne A hij]; exact neg_nonpos.mpr (hA i j)

/-- For a nonnegative weight matrix $A$, $-L$ is Metzler. -/
theorem isMetzler_neg_outLaplacian {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : (-A.outLaplacian).IsMetzler := by
  rw [Matrix.isMetzler_iff]; intro i j hij
  rw [Matrix.neg_apply, Matrix.outLaplacian_apply_of_ne A hij, neg_neg]
  exact hA i j

/-- For a strongly connected weight matrix $A$ on a nonempty finite vertex set,
`A.outLaplacian` is block-irreducible. -/
theorem isBlockIrreducible_outLaplacian {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hsc : A.supportDigraph.IsStronglyConnected) :
    A.outLaplacian.IsBlockIrreducible := by
  have heq : A.outLaplacian = (-A) + Matrix.diagonal (fun i ↦ ∑ j : V, A i j) := by
    ext i j; simp [Matrix.outLaplacian_apply, Matrix.outWeight_def, Matrix.diagonal_apply]; ring
  rw [heq, Matrix.isBlockIrreducible_add_diagonal_iff, Matrix.isBlockIrreducible_neg_iff,
    Matrix.isBlockIrreducible_iff]
  refine ⟨inferInstance, fun hred ↦ ?_⟩
  obtain ⟨s, hs_ne, hs_univ, hzero⟩ := Matrix.isBlockReducible_iff.mp hred
  have ht_ne : ((s : Set V)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]; intro h; apply hs_univ; ext i
    simpa using (Set.eq_univ_iff_forall.mp h i)
  have ht_univ : (s : Set V)ᶜ ≠ Set.univ := by
    intro h; obtain ⟨i, hi⟩ := hs_ne
    exact (show i ∈ (s : Set V)ᶜ from h ▸ Set.mem_univ i) hi
  obtain ⟨u, hu, v, hv, huv⟩ := hsc.exists_adj_mem_notMem ht_ne ht_univ
  have hv_mem : v ∈ s := by simpa using hv
  have hAuv : A u v = 0 := hzero u hu v hv_mem
  have hpos : 0 < A u v := (Matrix.supportDigraph_adj A u v).mp huv
  linarith

/-- **Perron--Frobenius Left Null Vector**: for any strongly connected nonnegative weight matrix
$A$ on a nonempty finite vertex set $V$, there exists $d \in \mathbb{R}_{> 0}^V$ with
$d^{\top} L = 0$, unique up to scalar multiplication. -/
theorem exists_pos_vecMul_outLaplacian_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hsc : A.supportDigraph.IsStronglyConnected) :
    ∃ d : V → ℝ, d ∈ posOrthant V ∧ d ᵥ* A.outLaplacian = 0 ∧
      ∀ w : V → ℝ, w ᵥ* A.outLaplacian = 0 → ∃ c : ℝ, w = c • d := by
  set L := A.outLaplacian
  have hZ : L.IsZMatrix := isZMatrix_outLaplacian hA
  have hirr : L.IsBlockIrreducible := isBlockIrreducible_outLaplacian hsc
  let α : ℝ := 1 + ∑ i : V, ∑ j : V, A i j
  have hα : ∀ i : V, L i i < α := fun i ↦ by
    have hle1 : L i i ≤ ∑ j : V, A i j := by
      simp only [L, Matrix.outLaplacian_apply, Matrix.outWeight_def, ↓reduceIte]; linarith [hA i i]
    have hle2 : ∑ j : V, A i j ≤ ∑ m : V, ∑ j : V, A m j :=
      Finset.single_le_sum (f := fun m : V ↦ ∑ j : V, A m j)
        (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ hA m j) (Finset.mem_univ i)
    linarith
  have hN_irr : (α • (1 : Matrix V V ℝ) - L).IsIrreducible :=
    hirr.isIrreducible_smul_one_sub hZ hα
  obtain ⟨r, u, d, _, _, hd_pos, _, hdN, _⟩ := Matrix.exists_left_right_perron_eigenvectors hN_irr
  have hsum_pos : 0 < ∑ i : V, d i :=
    Finset.sum_pos (fun i _ ↦ hd_pos i) Finset.univ_nonempty
  have hr_eq : r = α := by
    have h1 := congrArg (fun v : V → ℝ ↦ v ⬝ᵥ (fun _ : V ↦ (1 : ℝ))) hdN
    have hlhs : (d ᵥ* (α • (1 : Matrix V V ℝ) - L)) ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) =
        α * ∑ i : V, d i := by
      rw [← dotProduct_mulVec]
      have hN1 : (α • (1 : Matrix V V ℝ) - L) *ᵥ (fun _ : V ↦ (1 : ℝ)) =
          α • (fun _ : V ↦ (1 : ℝ)) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.outLaplacian_mulVec_const, sub_zero]
      rw [hN1, dotProduct_smul, smul_eq_mul]; simp [dotProduct]
    have hrhs : (r • d) ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) = r * ∑ i : V, d i := by
      rw [smul_dotProduct, smul_eq_mul]; simp [dotProduct]
    rw [hlhs, hrhs] at h1
    exact mul_right_cancel₀ hsum_pos.ne' h1.symm
  have hdL : d ᵥ* L = 0 := by
    rw [hr_eq, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] at hdN
    exact sub_eq_self.mp hdN
  refine ⟨d, hd_pos, hdL, fun w hw ↦ ?_⟩
  have hZt : Lᵀ.IsZMatrix := Matrix.isZMatrix_transpose_iff.mpr hZ
  have hirrt : Lᵀ.IsBlockIrreducible := Matrix.isBlockIrreducible_transpose_iff.mpr hirr
  exact (hZt.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible hirrt hd_pos
    (by rw [Matrix.mulVec_transpose]; exact hdL) w).mp (by rw [Matrix.mulVec_transpose]; exact hw)

/-! ## Consensus Kinetics Definitions and Sharp Unique-Input Condition -/

/-- Set of nodes $j \in V$ that are the unique incoming neighbor (positive column entries of $-L$)
of every node $i \ne j$ with $A_{ij} > 0$. This is the exact graphical condition from Theorem 14
specialized to $\Gamma = -L$. -/
def uniqueInputNodes {V : Type*} (A : Matrix V V ℝ) : Set V :=
  {j : V | ∀ i : V, i ≠ j → 0 < A i j → ∀ k : V, k ≠ i → 0 < A i k → k = j}

lemma uniqueInputNodes_def {V : Type*} (A : Matrix V V ℝ) :
    uniqueInputNodes A =
      {j : V | ∀ i : V, i ≠ j → 0 < A i j → ∀ k : V, k ≠ i → 0 < A i k → k = j} := by rfl

@[simp]
lemma mem_uniqueInputNodes_iff {V : Type*} {A : Matrix V V ℝ} {j : V} :
    j ∈ uniqueInputNodes A ↔
      ∀ i : V, i ≠ j → 0 < A i j → ∀ k : V, k ≠ i → 0 < A i k → k = j := by rfl

/-- Forward consensus kinetics $F^+ : \mathbb{R}_{\ge 0}^V \to \mathbb{R}_{\ge 0}^V$ for
$\dot{x} = -L F(x)$: each $F^+_j$ is $C^1$, nonnegative, vanishes when $x_j = 0$, depends only
on $x_j$, is nondecreasing on $\mathbb{R}_{\ge 0}^V$, and strictly increasing on
$\mathbb{R}_{> 0}^V$. -/
structure IsForwardConsensusKinetics {V : Type*} [Fintype V] [DecidableEq V]
    (Fpos : (V → ℝ) → (V → ℝ)) : Prop where
  /-- $F^+$ is $C^1$ on $\mathbb{R}_{\ge 0}^V$. -/
  contDiffOn : ContDiffOn ℝ 1 Fpos (nonnegOrthant V)
  /-- $F^+$ maps $\mathbb{R}_{\ge 0}^V$ into $\mathbb{R}_{\ge 0}^V$. -/
  mapsTo_nonneg : ∀ x ∈ nonnegOrthant V, Fpos x ∈ nonnegOrthant V
  /-- $F^+_j(x) = 0$ whenever $x_j = 0$. -/
  zero_of_coord_zero : ∀ x ∈ nonnegOrthant V, ∀ j : V, x j = 0 → Fpos x j = 0
  /-- $\partial F^+_j / \partial x_j \ge 0$ and $\partial F^+_j / \partial x_i = 0$ ($i \ne j$). -/
  monotone_coord : ∀ x ∈ nonnegOrthant V, ∀ i j : V,
    (i = j → 0 ≤ rateJacobian Fpos x j i) ∧ (i ≠ j → rateJacobian Fpos x j i = 0)
  /-- $\partial F^+_j / \partial x_j > 0$ on $\mathbb{R}_{> 0}^V$. -/
  strict_pos_interior : ∀ x ∈ posOrthant V, ∀ j : V, 0 < rateJacobian Fpos x j j

/-- Reverse consensus kinetics $F^- : \mathbb{R}_{\ge 0}^V \to \mathbb{R}_{\ge 0}^V$ supported on
$V' \subseteq V$ for $\dot{x} = -L (F^+(x) - F^-(x))$: each $F^-_j$ ($j \in V'$) is $C^1$,
nonnegative, depends monotonically on the product species $\{i \ne j \mid A_{ij} > 0\}$ of
column $j$ of $-L$, vanishes whenever any such $x_i = 0$, and vanishes identically for
$j \notin V'$. -/
structure IsReverseConsensusKinetics {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (V' : Set V) (Fneg : (V → ℝ) → (V → ℝ)) : Prop where
  /-- $F^-$ is $C^1$ on $\mathbb{R}_{\ge 0}^V$. -/
  contDiffOn : ContDiffOn ℝ 1 Fneg (nonnegOrthant V)
  /-- $F^-$ maps $\mathbb{R}_{\ge 0}^V$ into $\mathbb{R}_{\ge 0}^V$. -/
  mapsTo_nonneg : ∀ x ∈ nonnegOrthant V, Fneg x ∈ nonnegOrthant V
  /-- $F^-_j \equiv 0$ on $\mathbb{R}_{\ge 0}^V$ for $j \notin V'$. -/
  zero_of_not_mem : ∀ x ∈ nonnegOrthant V, ∀ j : V, j ∉ V' → Fneg x j = 0
  /-- $F^-_j(x) = 0$ whenever $x_i = 0$ for some $i \ne j$ with $A_{ij} > 0$. -/
  zero_of_reactant_zero : ∀ x ∈ nonnegOrthant V, ∀ i j : V,
    i ≠ j → 0 < A i j → x i = 0 → Fneg x j = 0
  /-- Monotone dependence of $F^-_j$ on $\{i \ne j \mid A_{ij} > 0\}$ and independence of
  other coordinates. -/
  monotone_reactants : ∀ x ∈ nonnegOrthant V, ∀ i j : V,
    (i ≠ j ∧ 0 < A i j → 0 ≤ rateJacobian Fneg x j i) ∧
    (i = j ∨ A i j = 0 → rateJacobian Fneg x j i = 0)

/-- Forward-time solution in $\mathbb{R}_{\ge 0}^V$ of the nonlinear consensus ODE
$\dot{x} = -L F(x)$ (`\eqref{e.consensus}`). -/
def IsConsensusSolution {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (F : (V → ℝ) → (V → ℝ)) (x : ℝ → V → ℝ) : Prop :=
  (∀ t ≥ 0, x t ∈ nonnegOrthant V) ∧
    ∀ t ≥ 0, HasDerivWithinAt x (-(A.outLaplacian *ᵥ F (x t))) (Ici 0) t

lemma isConsensusSolution_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (F : (V → ℝ) → (V → ℝ)) (x : ℝ → V → ℝ) :
    IsConsensusSolution A F x ↔ (∀ t ≥ 0, x t ∈ nonnegOrthant V) ∧
      ∀ t ≥ 0, HasDerivWithinAt x (-(A.outLaplacian *ᵥ F (x t))) (Ici 0) t := by rfl

/-! ## Erratum Counterexamples to Corollary 15 (L778) -/

private lemma hasDerivAt_pi_fn {V : Type*} {f : ℝ → V → ℝ} {v : V → ℝ} {t : ℝ}
    (hf : ∀ i : V, HasDerivAt (fun s ↦ f s i) (v i) t) : HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h := hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt
  convert h using 1
  ext x; simp

/-- **Erratum Counterexample A to Corollary 15 (L778 same-kinetics slip)**:
On the 2-node strongly connected digraph $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$, every column of $-L$ has a single positive entry. Both
$F^+(x) = x$ and $F^-(x) = 2x$ belong to $\mathscr{K}_{-L}$ (`IsAdmissibleKinetics` for
$\Gamma = -L$), yet $\dot{x} = -L(F^+(x) - F^-(x)) = L x$ with $x(0) = (2, 1) \in \mathbb{R}_{>0}^2$
leaves $\mathbb{R}_{\ge 0}^2$ and diverges from $F$-consensus ($|F_0(x(t)) - F_1(x(t))| = e^{2t}
\to \infty$). -/
theorem corollary15_same_kinetics_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let N : ReactionNetwork (Fin 2) (Fin 2) := ⟨!![1, 0; 0, 1], !![0, 1; 1, 0]⟩
    let Fpos : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ x
    let Fneg : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ (2 : ℝ) • x
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ Fpos x - Fneg x
    let x : ℝ → Fin 2 → ℝ := fun t ↦
      ![(3 : ℝ) / 2 + (1 / 2) * Real.exp (2 * t), (3 : ℝ) / 2 - (1 / 2) * Real.exp (2 * t)]
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧ A.supportDigraph.IsStronglyConnected ∧
    (∀ j : Fin 2, (Finset.univ.filter fun i : Fin 2 ↦ 0 < (-A.outLaplacian) i j).card = 1) ∧
    N.stoichMatrix = -A.outLaplacian ∧
    IsAdmissibleKinetics N Fpos ∧ IsAdmissibleKinetics N Fneg ∧
    x 0 ∈ posOrthant (Fin 2) ∧
    (∀ t : ℝ, HasDerivAt x (-(A.outLaplacian *ᵥ F (x t))) t) ∧
    (∃ t > 0, x t ∉ nonnegOrthant (Fin 2)) ∧
    Tendsto (fun t ↦ |F (x t) 0 - F (x t) 1|) atTop atTop ∧
    ¬ ∃ c : ℝ, ∀ i : Fin 2, Tendsto (fun t ↦ F (x t) i) atTop (𝓝 c) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let N : ReactionNetwork (Fin 2) (Fin 2) := ⟨!![1, 0; 0, 1], !![0, 1; 1, 0]⟩
  let Fpos : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ x
  let Fneg : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ (2 : ℝ) • x
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ Fpos x - Fneg x
  let x : ℝ → Fin 2 → ℝ := fun t ↦
    ![(3 : ℝ) / 2 + (1 / 2) * Real.exp (2 * t), (3 : ℝ) / 2 - (1 / 2) * Real.exp (2 * t)]
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> norm_num [A]
  have hsc : A.supportDigraph.IsStronglyConnected :=
    Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (by simp [Matrix.supportDigraph_adj, A])
      · exact Relation.ReflTransGen.single (by simp [Matrix.supportDigraph_adj, A])
      · exact Relation.ReflTransGen.refl
  have hL : -A.outLaplacian = !![-1, 1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_two]
  have hcol : ∀ j : Fin 2,
      (Finset.univ.filter fun i : Fin 2 ↦ 0 < (-A.outLaplacian) i j).card = 1 :=
    Fin.forall_fin_two.mpr ⟨by
      rw [hL, show Finset.univ.filter (fun i : Fin 2 ↦ 0 < (!![(-1 : ℝ), 1; 1, -1]) i 0) = {1} by
        ext i; fin_cases i <;> simp, Finset.card_singleton], by
      rw [hL, show Finset.univ.filter (fun i : Fin 2 ↦ 0 < (!![(-1 : ℝ), 1; 1, -1]) i 1) = {0} by
        ext i; fin_cases i <;> simp, Finset.card_singleton]⟩
  have hN_stoich : N.stoichMatrix = -A.outLaplacian := by
    rw [hL]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, ReactionNetwork.stoichMatrix_apply]
  have hma_eq : ∀ c : ℝ, N.massActionKinetics (fun _ ↦ c) = fun y ↦ c • y := fun c ↦ by
    ext y j; fin_cases j <;>
      simp [N, ReactionNetwork.massActionKinetics_apply, Fin.prod_univ_two]
  have hFpos : IsAdmissibleKinetics N Fpos := by
    have := isAdmissibleKinetics_massActionKinetics N (k := fun _ ↦ (1 : ℝ)) fun _ ↦ zero_lt_one
    rwa [hma_eq 1, show (fun y : Fin 2 → ℝ ↦ (1 : ℝ) • y) = Fpos from funext fun y ↦ one_smul _ y]
      at this
  have hFneg : IsAdmissibleKinetics N Fneg := by
    have := isAdmissibleKinetics_massActionKinetics N (k := fun _ ↦ (2 : ℝ)) fun _ ↦ two_pos
    rwa [hma_eq 2] at this
  have hx0_pos : x 0 ∈ posOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (-(A.outLaplacian *ᵥ F (x t))) t := fun t ↦ by
    refine hasDerivAt_pi_fn fun i ↦ ?_
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      have h2 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (2 * t)).comp t h2
    have hrhs : -(A.outLaplacian *ᵥ F (x t)) = ![Real.exp (2 * t), -Real.exp (2 * t)] := by
      have : -(A.outLaplacian *ᵥ F (x t)) = (-A.outLaplacian) *ᵥ F (x t) := by
        rw [Matrix.neg_mulVec]
      rw [this, hL]; ext k; fin_cases k <;>
        (dsimp only [F, Fpos, Fneg, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]; norm_num; ring)
    rw [hrhs]; fin_cases i
    · change HasDerivAt (fun s ↦ (3 : ℝ) / 2 + (1 / 2) * Real.exp (2 * s)) (Real.exp (2 * t)) t
      exact ((hasDerivAt_const t ((3 : ℝ) / 2)).fun_add (hexp.const_mul (1 / 2 : ℝ))).congr_deriv
        (by ring)
    · change HasDerivAt (fun s ↦ (3 : ℝ) / 2 - (1 / 2) * Real.exp (2 * s)) (-Real.exp (2 * t)) t
      exact ((hasDerivAt_const t ((3 : ℝ) / 2)).fun_sub (hexp.const_mul (1 / 2 : ℝ))).congr_deriv
        (by ring)
  have hleaves : ∃ t > 0, x t ∉ nonnegOrthant (Fin 2) := ⟨1, zero_lt_one, fun hnn ↦ by
    have h1 := hnn 1
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at h1
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith⟩
  have hdiff_eq : ∀ t : ℝ, |F (x t) 0 - F (x t) 1| = Real.exp (2 * t) := fun t ↦ by
    have hsub : F (x t) 0 - F (x t) 1 = -Real.exp (2 * t) := by
      simp only [F, Fpos, Fneg, x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hsub, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hdiv : Tendsto (fun t ↦ |F (x t) 0 - F (x t) 1|) atTop atTop := by
    simp_rw [hdiff_eq]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  refine ⟨hA_nn, hdiag, hsc, hcol, hN_stoich, hFpos, hFneg, hx0_pos, hx_deriv, hleaves, hdiv,
    fun ⟨c, hc⟩ ↦ ?_⟩
  have h0 : Tendsto (fun t ↦ |F (x t) 0 - F (x t) 1|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using ((hc 0).sub (hc 1)).abs
  obtain ⟨t, ht1, ht2⟩ := ((hdiv.eventually (eventually_gt_atTop (1 : ℝ))).and
    (h0.eventually (Iio_mem_nhds zero_lt_one))).exists
  linarith

/-- **Erratum Counterexample B to Corollary 15 (L778 column-count slip)**:
On the 3-node strongly connected star $1 \leftrightarrow 0 \leftrightarrow 2$, column $1$ of $-L$
has a single positive entry ($A_{0,1} = 1$), yet node $0$ has two incoming edges ($A_{0,1} = 1$
and $A_{0,2} = 1$), so $1 \notin \mathrm{uniqueInputNodes}(A)$. With forward kinetics
$F^+(x) = (4 x_0, 15 x_1, x_2)$ and reverse kinetics $F^-(x) = (0, 10 x_0, 0)$ supported at
node $1$, the max--min Lyapunov functional $V(z) = \max_j F_j(z) - \min_j F_j(z)$ strictly
increases along the linear semigroup trajectory $x(t) = e^{t M} (1, 1, 1)$ in $\mathbb{R}_{>0}^3$.
-/
theorem corollary15_column_condition_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 0; 1, 0, 0]
    let V' : Set (Fin 3) := {1}
    let Fpos : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![4 * x 0, 15 * x 1, x 2]
    let Fneg : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![0, 10 * x 0, 0]
    let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ Fpos x - Fneg x
    let Vfun : (Fin 3 → ℝ) → ℝ := fun z ↦
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ F z j) -
        (Finset.univ.inf' Finset.univ_nonempty fun j ↦ F z j)
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = 0) ∧ A.supportDigraph.IsStronglyConnected ∧
    (Finset.univ.filter fun i : Fin 3 ↦ 0 < (-A.outLaplacian) i 1).card = 1 ∧
    (1 : Fin 3) ∉ uniqueInputNodes A ∧
    IsForwardConsensusKinetics Fpos ∧ IsReverseConsensusKinetics A V' Fneg ∧
    ∃ (x : ℝ → Fin 3 → ℝ) (t₁ : ℝ), 0 < t₁ ∧ x 0 = (fun _ ↦ 1) ∧
      (∀ t : ℝ, HasDerivAt x (-(A.outLaplacian *ᵥ F (x t))) t) ∧
      (∀ t ∈ Icc 0 t₁, x t ∈ posOrthant (Fin 3)) ∧ Vfun (x 0) < Vfun (x t₁) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 0; 1, 0, 0]
  let V' : Set (Fin 3) := {1}
  let Fpos : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![4 * x 0, 15 * x 1, x 2]
  let Fneg : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![0, 10 * x 0, 0]
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ Fpos x - Fneg x
  let Vfun : (Fin 3 → ℝ) → ℝ := fun z ↦
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ F z j) -
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ F z j)
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> norm_num [A]
  have hsc : A.supportDigraph.IsStronglyConnected :=
    Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun i j ↦ by
      have h01 : A.supportDigraph.Adj 0 1 := by simp [Matrix.supportDigraph_adj, A]
      have h02 : A.supportDigraph.Adj 0 2 := by simp [Matrix.supportDigraph_adj, A]
      have h10 : A.supportDigraph.Adj 1 0 := by simp [Matrix.supportDigraph_adj, A]
      have h20 : A.supportDigraph.Adj 2 0 := by simp [Matrix.supportDigraph_adj, A]
      fin_cases i <;> fin_cases j
      · exact .refl
      · exact .single h01
      · exact .single h02
      · exact .single h10
      · exact .refl
      · exact .head h10 (.single h02)
      · exact .single h20
      · exact .head h20 (.single h01)
      · exact .refl
  have hL : -A.outLaplacian = !![-2, 1, 1; 1, -1, 0; 1, 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_three]; norm_num
  have hcol : (Finset.univ.filter fun i : Fin 3 ↦ 0 < (-A.outLaplacian) i 1).card = 1 := by
    let M0 : Matrix (Fin 3) (Fin 3) ℝ := !![-2, 1, 1; 1, -1, 0; 1, 0, -1]
    rw [hL, show Finset.univ.filter (fun i : Fin 3 ↦ 0 < M0 i 1) = {0} by
      ext i; fin_cases i <;> simp [M0], Finset.card_singleton]
  have hnot_uniq : (1 : Fin 3) ∉ uniqueInputNodes A := fun h1 ↦
    absurd (h1 0 (by decide) (by norm_num [A]) 2 (by decide) (by norm_num [A])) (by decide)
  let Bpos : Matrix (Fin 3) (Fin 3) ℝ := !![4, 0, 0; 0, 15, 0; 0, 0, 1]
  let Bneg : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 10, 0, 0; 0, 0, 0]
  have hFpos_eq : Fpos = Bpos.mulVecLin := funext fun y ↦ by
    ext j; fin_cases j <;> simp [Fpos, Bpos, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hFneg_eq : Fneg = Bneg.mulVecLin := funext fun y ↦ by
    ext j; fin_cases j <;> simp [Fneg, Bneg, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hjac_lin : ∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ), y ∈ nonnegOrthant (Fin 3) →
      ∀ j i, rateJacobian B.mulVecLin y j i = B j i := fun B y hy j i ↦ by
    let hclm : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        B.mulVecLin.toContinuousLinearMap
    rw [rateJacobian_apply]
    change (fderivWithin ℝ hclm (nonnegOrthant (Fin 3)) y) (Pi.single i (1 : ℝ)) = B j i
    rw [hclm.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_nonnegOrthant _ y hy)]
    simp [hclm]
  have hFpos : IsForwardConsensusKinetics Fpos :=
    { contDiffOn := hFpos_eq ▸ Bpos.mulVecLin.toContinuousLinearMap.contDiff.contDiffOn
      mapsTo_nonneg := fun y hy j ↦ by
        fin_cases j <;> dsimp only [Fpos] <;> norm_num <;> linarith [hy 0, hy 1, hy 2]
      zero_of_coord_zero := fun y _ j hj ↦ by
        fin_cases j
        · change y 0 = 0 at hj; simp [Fpos, hj]
        · change y 1 = 0 at hj; simp [Fpos, hj]
        · change y 2 = 0 at hj; simp [Fpos, hj]
      monotone_coord := fun y hy i j ↦ by
        rw [hFpos_eq, hjac_lin Bpos y hy j i]
        fin_cases i <;> fin_cases j <;> simp [Bpos]
      strict_pos_interior := fun y hy j ↦ by
        rw [hFpos_eq, hjac_lin Bpos y (posOrthant_subset_nonnegOrthant _ hy) j j]
        fin_cases j <;> norm_num [Bpos] }
  have hFneg : IsReverseConsensusKinetics A V' Fneg :=
    { contDiffOn := hFneg_eq ▸ Bneg.mulVecLin.toContinuousLinearMap.contDiff.contDiffOn
      mapsTo_nonneg := fun y hy j ↦ by
        fin_cases j <;> dsimp only [Fneg] <;> norm_num; linarith [hy 0]
      zero_of_not_mem := fun y _ j hj ↦ by fin_cases j <;> simp [Fneg, V'] at hj ⊢
      zero_of_reactant_zero := fun y _ i j hij hAij hxi ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | (norm_num [A] at hAij; done)
          | (change y 0 = 0 at hxi; simp [Fneg, hxi])
          | simp [Fneg]
      monotone_reactants := fun y hy i j ↦ by
        rw [hFneg_eq, hjac_lin Bneg y hy j i]
        fin_cases i <;> fin_cases j <;> simp [A, Bneg] }
  let M : Matrix (Fin 3) (Fin 3) ℝ := (-A.outLaplacian) * (Bpos - Bneg)
  let x₀ : Fin 3 → ℝ := fun _ ↦ 1
  let x : ℝ → Fin 3 → ℝ := fun t ↦ NormedSpace.exp (t • M) *ᵥ x₀
  have hM_mul : ∀ y : Fin 3 → ℝ, M *ᵥ y = -(A.outLaplacian *ᵥ F y) := fun y ↦ by
    dsimp only [M, F]; rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
      hFpos_eq, hFneg_eq]; rfl
  have hx0 : x 0 = x₀ := by simp [x]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (-(A.outLaplacian *ᵥ F (x t))) t := fun t ↦ by
    refine hasDerivAt_pi_fn fun i ↦ ?_
    have hcomp : HasDerivAt (fun s ↦ ∑ j : Fin 3, NormedSpace.exp (s • M) i j * x₀ j)
        (∑ j : Fin 3, (NormedSpace.exp (t • M) * M) i j * x₀ j) t :=
      HasDerivAt.fun_sum fun j _ ↦ (Matrix.hasDerivAt_exp_smul_const_apply M t i j).mul_const (x₀ j)
    have hcomm : NormedSpace.exp (t • M) * M = M * NormedSpace.exp (t • M) := by
      have hc : Commute (t • M) M := (Commute.refl M).smul_left t
      exact hc.exp_left.eq
    rw [← hM_mul]; refine hcomp.congr_deriv ?_
    change ((NormedSpace.exp (t • M) * M) *ᵥ x₀) i = (M *ᵥ (NormedSpace.exp (t • M) *ᵥ x₀)) i
    rw [hcomm, ← Matrix.mulVec_mulVec]
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hF0 : F x₀ = ![4, 5, 1] := by
    ext j; fin_cases j <;> norm_num [F, Fpos, Fneg, x₀]
  have hV0 : Vfun (x 0) = 4 := by
    rw [hx0]; dsimp only [Vfun]; rw [hF0]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (![(4 : ℝ), 5, 1]) = 5 := le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num)
      (le_trans (by norm_num) (Finset.le_sup' (![(4 : ℝ), 5, 1]) (Finset.mem_univ (1 : Fin 3))))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (![(4 : ℝ), 5, 1]) = 1 := le_antisymm
      ((Finset.inf'_le (![(4 : ℝ), 5, 1]) (Finset.mem_univ (2 : Fin 3))).trans (by norm_num))
      (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> norm_num)
    rw [hsup, hinf]; norm_num
  have hdrift0 : -(A.outLaplacian *ᵥ F (x 0)) = ![-2, -1, 3] := by
    rw [hx0, hF0, show -(A.outLaplacian *ᵥ ![(4 : ℝ), 5, 1]) =
      (-A.outLaplacian) *ᵥ ![4, 5, 1] from (Matrix.neg_mulVec _ _).symm, hL]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hdiff_deriv : HasDerivAt (fun t ↦ F (x t) 1 - F (x t) 2) 2 0 := by
    have hcomp : ∀ i : Fin 3, HasDerivAt (fun t ↦ x t i) ((-(A.outLaplacian *ᵥ F (x 0))) i) 0 :=
      fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt 0 (hx_deriv 0)
    have h0 := hcomp 0; have h1 := hcomp 1; have h2 := hcomp 2
    rw [hdrift0] at h0 h1 h2; norm_num at h0 h1 h2
    have hF12 : (fun t ↦ F (x t) 1 - F (x t) 2) =
        fun t ↦ (15 : ℝ) * x t 1 - 10 * x t 0 - x t 2 := funext fun t ↦ by
      dsimp only [F, Fpos, Fneg, Pi.sub_apply]; norm_num
    rw [hF12]
    exact (((h1.const_mul 15).fun_sub (h0.const_mul 10)).fun_sub h2).congr_deriv (by norm_num)
  have hev_inc : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (x 0) 1 - F (x 0) 2 < F (x t) 1 - F (x t) 2 := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hdiff_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht ↦ ne_of_gt ht))
    filter_upwards [hslope.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)),
      self_mem_nhdsWithin] with t ht hgt
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hgt] at ht; linarith
  have hev_pos : ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ posOrthant (Fin 3) :=
    (isOpen_posOrthant (Fin 3)).preimage hx_cont |>.mem_nhds
      (show x 0 ∈ posOrthant (Fin 3) by rw [hx0]; intro i; norm_num [x₀])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev_pos
  have hev_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (0 < t ∧ t < δ) ∧ F (x 0) 1 - F (x 0) 2 < F (x t) 1 - F (x t) 2 :=
    (hev_gt.and (nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos))).and hev_inc
  obtain ⟨t₁, ⟨ht₁_gt, ht₁_lt⟩, ht₁_inc⟩ := hev_all.exists
  refine ⟨hA_nn, hdiag, hsc, hcol, hnot_uniq, hFpos, hFneg, x, t₁, ht₁_gt, hx0, hx_deriv,
    fun t ht ↦ hδ_sub (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]), ?_⟩
  have hle_V : F (x t₁) 1 - F (x t₁) 2 ≤ Vfun (x t₁) := sub_le_sub
    (Finset.le_sup' (f := fun j ↦ F (x t₁) j) (Finset.mem_univ (1 : Fin 3)))
    (Finset.inf'_le (f := fun j ↦ F (x t₁) j) (Finset.mem_univ (2 : Fin 3)))
  have hF0_12 : F (x 0) 1 - F (x 0) 2 = 4 := by rw [hx0, hF0]; norm_num
  linarith

/-! ## Sharp Repaired Corollary 15 (`\ref{cor.consensus}`) -/

private lemma hasDerivWithinAt_comp_nonneg {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {G : (V → ℝ) → (W → ℝ)} (hG : ContDiffOn ℝ 1 G (nonnegOrthant V))
    {x : ℝ → V → ℝ} {v : V → ℝ} {S : Set ℝ} {t : ℝ}
    (hxS : ∀ s ∈ S, x s ∈ nonnegOrthant V) (ht : t ∈ S) (hx : HasDerivWithinAt x v S t) :
    HasDerivWithinAt (fun s ↦ G (x s)) (rateJacobian G (x t) *ᵥ v) S t := by
  have hdiff := hG.differentiableOn_one (x t) (hxS t ht)
  refine (hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt t hx hxS).congr_deriv ?_
  ext j; rw [Matrix.mulVec, dotProduct]
  have hfeq := ((ContinuousLinearMap.proj j : (W → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
    _ hdiff.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_nonnegOrthant V (x t) (hxS t ht))
  calc (fderivWithin ℝ G (nonnegOrthant V) (x t)) v j
      = ((ContinuousLinearMap.proj j).comp (fderivWithin ℝ G (nonnegOrthant V) (x t))) v := rfl
    _ = fderivWithin ℝ (fun y ↦ G y j) (nonnegOrthant V) (x t)
          (∑ i : V, v i • Pi.single i (1 : ℝ)) := by rw [← hfeq, ← pi_eq_sum_univ' v]; rfl
    _ = ∑ i : V, rateJacobian G (x t) j i * v i := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm, rateJacobian_apply]

private lemma pos_of_coord_pos_of_isForward {V : Type*} [Fintype V] [DecidableEq V]
    {Fpos : (V → ℝ) → (V → ℝ)} (hFpos : IsForwardConsensusKinetics Fpos)
    {x : V → ℝ} (hx : x ∈ nonnegOrthant V) {j : V} (hxj : 0 < x j) : 0 < Fpos x j := by
  let y : V → ℝ := fun i ↦ if i = j then x j else x i + 1
  have hy_pos : y ∈ posOrthant V := fun i ↦ by
    dsimp [y]; split_ifs with h; exacts [h ▸ hxj, by linarith [hx i]]
  let γ : ℝ → V → ℝ := fun s ↦ (1 - s) • x + s • y
  have hγ_nn : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ nonnegOrthant V := fun s hs i ↦ by
    dsimp [γ]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hx i))
      (mul_nonneg hs.1 (hy_pos i).le)
  have hγ_eq : Fpos y j = Fpos x j := by
    have hγ_hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ Fpos (γ s) j) 0 (Icc 0 1) u :=
      fun u hu ↦ by
        have hγd : HasDerivWithinAt γ (y - x) (Icc 0 1) u := by
          refine (hasDerivAt_pi_fn fun i ↦ ?_).hasDerivWithinAt
          have h1 := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul_const (x i) |>.add
            ((hasDerivAt_id' u).mul_const (y i))
          refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
            simp [γ])).congr_deriv (by simp [Pi.sub_apply]; ring)
        have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          j).hasFDerivAt.comp_hasDerivWithinAt u
          (hasDerivWithinAt_comp_nonneg hFpos.contDiffOn hγ_nn hu hγd)
        change HasDerivWithinAt (fun s ↦ Fpos (γ s) j)
          ((rateJacobian Fpos (γ u) *ᵥ (y - x)) j) (Icc 0 1) u at hd
        have hzero : (rateJacobian Fpos (γ u) *ᵥ (y - x)) j = 0 := by
          rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hij : i = j
          · subst hij; simp [y]
          · rw [(hFpos.monotone_coord _ (hγ_nn u hu) i j).2 hij, zero_mul]
        rwa [hzero] at hd
    have hconst : ∀ s ∈ Icc (0 : ℝ) 1, Fpos (γ s) j = Fpos (γ 0) j := fun s hs ↦
      Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 1)
        (fun u hu ↦ (hγ_hd u hu).differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hγ_hd u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
          ext; simp)
        hs (left_mem_Icc.mpr zero_le_one)
    simpa [γ] using hconst 1 (right_mem_Icc.mpr zero_le_one)
  let η : ℝ → V → ℝ := fun s ↦ Function.update y j s
  have hη_nn : ∀ s ∈ Icc 0 (x j), η s ∈ nonnegOrthant V := fun s hs i ↦ by
    dsimp [η]; by_cases hij : i = j
    · subst hij; simpa using hs.1
    · simpa [Function.update_of_ne hij] using (hy_pos i).le
  have hη_deriv : ∀ s ∈ Ioo 0 (x j), HasDerivAt (fun u ↦ Fpos (η u) j)
      (rateJacobian Fpos (η s) j j) s := fun s hs ↦ by
    have hηd : HasDerivAt η (Pi.single j (1 : ℝ)) s := hasDerivAt_pi_fn fun i ↦ by
      dsimp [η]; by_cases hij : i = j
      · subst hij; simpa using hasDerivAt_id' s
      · simpa [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using hasDerivAt_const s (y i)
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
      j).hasFDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_comp_nonneg hFpos.contDiffOn hη_nn (Ioo_subset_Icc_self hs)
        hηd.hasDerivWithinAt)
    change HasDerivWithinAt (fun u ↦ Fpos (η u) j)
      ((rateJacobian Fpos (η s) *ᵥ Pi.single j (1 : ℝ)) j) (Icc 0 (x j)) s at hd
    have hmul : (rateJacobian Fpos (η s) *ᵥ Pi.single j (1 : ℝ)) j =
        rateJacobian Fpos (η s) j j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul] at hd; exact hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hstrict : StrictMonoOn (fun u ↦ Fpos (η u) j) (Icc 0 (x j)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (x j))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j).continuous.comp_continuousOn
        (hFpos.contDiffOn.continuousOn.comp
          (continuous_pi fun i ↦ by
            dsimp [η]; by_cases hij : i = j
            · subst hij; exact continuous_id.congr fun s ↦ by simp
            · exact (continuous_const (y := y i)).congr fun s ↦ by
                simp [Function.update_of_ne hij]).continuousOn
          hη_nn))
      fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hη_deriv s hs).deriv]
        refine hFpos.strict_pos_interior (η s) (fun i ↦ ?_) j
        dsimp [η]; by_cases hij : i = j
        · subst hij; simpa using hs.1
        · simpa [Function.update_of_ne hij] using hy_pos i
  have h0 : Fpos (η 0) j = 0 := hFpos.zero_of_coord_zero (η 0) (hη_nn 0 (left_mem_Icc.mpr hxj.le)) j
    (by simp [η])
  have h1 : η (x j) = y := by
    ext i; dsimp [η]; by_cases hij : i = j
    · subst hij; simp [y]
    · simp [Function.update_of_ne hij]
  rw [← hγ_eq, ← h1, ← h0]
  exact hstrict (left_mem_Icc.mpr hxj.le) (right_mem_Icc.mpr hxj.le) hxj

private lemma sup'_neg_eq_neg_inf'_c {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -f j) =
      -(Finset.univ.inf' Finset.univ_nonempty f) := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ neg_le_neg (Finset.inf'_le f (Finset.mem_univ j))) ?_
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [hs]; exact Finset.le_sup' (f := fun j ↦ -f j) (Finset.mem_univ s)

private lemma lipschitzWith_one_sup' {V : Type*} [Fintype V] [Nonempty V] :
    LipschitzWith 1 (fun u : V → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty u) :=
  LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    have hsub : ∀ x y : V → ℝ, Finset.univ.sup' Finset.univ_nonempty x -
        Finset.univ.sup' Finset.univ_nonempty y ≤ ‖x - y‖ := fun x y ↦ by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
      have h1 : x j - y j ≤ ‖x - y‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j)
      have h2 : y j ≤ Finset.univ.sup' Finset.univ_nonempty y :=
        Finset.le_sup' y (Finset.mem_univ j)
      have h3 : x j = Finset.univ.sup' Finset.univ_nonempty x := hj.symm
      linarith only [h1, h2, h3]
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
    have h2 := hsub u₂ u₁; rw [norm_sub_rev] at h2; exact ⟨by linarith only [h2], hsub u₁ u₂⟩

private lemma upperRightDini_lip1_comp_le_c {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hLip : LipschitzWith 1 φ) {g : ℝ → E} {v : E} {t : ℝ}
    (hg : HasDerivWithinAt g v (Ici 0) t) (ht : 0 ≤ t)
    (hev : ∀ᶠ s in 𝓝[>] t, (φ (g t + (s - t) • v) - φ (g t)) / (s - t) ≤ 0) :
    Real.upperRightDini (fun s ↦ φ (g s)) t ≤ (0 : EReal) := by
  have herr : Tendsto (fun s ↦ ‖slope g t s - v‖) (𝓝[>] t) (𝓝 0) := by
    simpa using (((hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Ioi t ↦ lt_irrefl t h)).mp
      (hg.mono fun _ h ↦ ht.trans h.le)).sub_const v).norm
  have hle_eps : ∀ ε : ℝ, 0 < ε → Real.upperRightDini (fun s ↦ φ (g s)) t ≤ (ε : EReal) :=
    fun ε hε ↦ Filter.limsup_le_of_le (by isBoundedDefault) <| by
      filter_upwards [hev, self_mem_nhdsWithin, herr.eventually (Iio_mem_nhds hε)] with
        s hs hgt hs_err
      have hpos : 0 < s - t := sub_pos.mpr hgt
      have hvec : g s - (g t + (s - t) • v) = (s - t) • (slope g t s - v) := by
        rw [slope_def_module, smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]; abel
      have hd := hLip.dist_le_mul (g s) (g t + (s - t) • v)
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, hvec, norm_smul,
        Real.norm_eq_abs, abs_of_pos hpos, mul_comm] at hd
      have h3 : (φ (g s) - φ (g t + (s - t) • v)) / (s - t) ≤ ‖slope g t s - v‖ :=
        (div_le_iff₀ hpos).mpr ((le_abs_self _).trans hd)
      refine EReal.coe_le_coe_iff.mpr ?_; rw [slope_def_field]
      calc (φ (g s) - φ (g t)) / (s - t)
          = (φ (g t + (s - t) • v) - φ (g t)) / (s - t) +
              (φ (g s) - φ (g t + (s - t) • v)) / (s - t) := by rw [← add_div, sub_add_sub_cancel']
        _ ≤ 0 + ‖slope g t s - v‖ := add_le_add hs h3
        _ ≤ ε := by linarith only [show ‖slope g t s - v‖ < ε from hs_err]
  rcases h : Real.upperRightDini (fun s ↦ φ (g s)) t with _ | _ | r
  · exact bot_le
  · exfalso; have h1 := hle_eps 1 zero_lt_one; rw [h] at h1
    exact not_le_of_gt (EReal.coe_lt_top _) h1
  · exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦ by
      have h' := hle_eps ε hε; rw [h] at h'
      have h'' : r ≤ ε := EReal.coe_le_coe_iff.mp h'; linarith only [h'']

private lemma antitoneOn_finset_sup_c {V : Type*} [Fintype V] [Nonempty V] {f f' : ℝ → V → ℝ}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hle : ∀ t ≥ 0, ∀ k : V,
      f t k = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j) → f' t k ≤ 0) :
    AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j)) (Ici 0) := by
  let φ : (V → ℝ) → ℝ := fun u ↦ Finset.univ.sup' Finset.univ_nonempty u
  have hLip : LipschitzWith 1 φ := lipschitzWith_one_sup'
  have hdini : ∀ t ≥ 0, Real.upperRightDini (fun s ↦ φ (f s)) t ≤ (0 : EReal) := fun t ht ↦ by
    let U_off : Set (V → ℝ) := ⋂ j : V, ⋂ (_ : f t j ≠ φ (f t)), {u : V → ℝ | u j < φ u}
    have hU_open : IsOpen U_off := isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply j) hLip.continuous
    have hev_U : ∀ᶠ s in 𝓝[>] t, f t + (s - t) • f' t ∈ U_off := nhdsWithin_le_nhds
      ((hU_open.preimage (continuous_const.add ((continuous_id.sub continuous_const).smul
        continuous_const))).mem_nhds (by
          change f t + (t - t) • f' t ∈ U_off; rw [sub_self, zero_smul, add_zero]
          exact mem_iInter₂.mpr fun j hne ↦
            (Finset.le_sup' (f t) (Finset.mem_univ j)).lt_of_ne hne))
    refine upperRightDini_lip1_comp_le_c hLip (hf t ht) ht ?_
    filter_upwards [hev_U, self_mem_nhdsWithin] with s hsU hgt
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f t + (s - t) • f' t)
    have hjt : f t j = φ (f t) :=
      by_contra fun hne ↦ absurd hj (mem_iInter₂.mp hsU j hne).ne'
    have hnum : φ (f t + (s - t) • f' t) - φ (f t) = (s - t) * f' t j := by
      have hj' : φ (f t + (s - t) • f' t) = f t j + (s - t) * f' t j := hj
      linarith only [hj', hjt]
    rw [hnum, mul_div_cancel_left₀ _ (sub_pos.mpr hgt).ne']; exact hle t ht j hjt
  have hmono : MonotoneOn (fun t ↦ -φ (f t)) (Ici 0) :=
    Real.monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Ici 0)
      (hLip.continuous.comp_continuousOn fun t ht ↦ (hf t ht).continuousWithinAt).neg
      countable_empty fun t ht ↦ by
        rw [Real.upperRightDini_neg, EReal.neg_nonneg]
        exact (Real.lowerRightDini_le_upperRightDini _ _).trans (hdini t ht.1)
  exact fun _ ha _ hb hab ↦ neg_le_neg_iff.mp (hmono ha hb hab)

private lemma exists_maxMin_on_open_interval_c {V : Type*} [Fintype V] [Nonempty V]
    {f : ℝ → V → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ∃ (q s : V) (a b : ℝ), 0 < a ∧ a < b ∧
      ∀ t ∈ Ioo a b, f t q = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j) ∧
        f t s = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j) := by
  let M : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ f t j)
  let m : ℝ → ℝ := fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f t j)
  have hcj : ∀ j : V, ContinuousOn (fun t ↦ f t j) (Ioi 0) :=
    fun j ↦ (continuous_apply j).comp_continuousOn (hf.mono Ioi_subset_Ici_self)
  have hcM : ContinuousOn M (Ioi 0) :=
    lipschitzWith_one_sup'.continuous.comp_continuousOn (hf.mono Ioi_subset_Ici_self)
  have hcm : ContinuousOn m (Ioi 0) :=
    (show m = fun t ↦ -(Finset.univ.sup' Finset.univ_nonempty fun j ↦ -f t j) from
      funext fun t ↦ by rw [sup'_neg_eq_neg_inf'_c, neg_neg]) ▸
      (lipschitzWith_one_sup'.continuous.comp_continuousOn (hf.mono Ioi_subset_Ici_self).neg).neg
  let Fset : V × V → Set (Ioi (0 : ℝ)) := fun p ↦ {t | f t.1 p.1 = M t.1 ∧ f t.1 p.2 = m t.1}
  have hF_cl : ∀ p : V × V, IsClosed (Fset p) := fun p ↦
    (isClosed_eq ((hcj p.1).comp_continuous continuous_subtype_val fun t ↦ t.2)
      (hcM.comp_continuous continuous_subtype_val fun t ↦ t.2)).inter
    (isClosed_eq ((hcj p.2).comp_continuous continuous_subtype_val fun t ↦ t.2)
      (hcm.comp_continuous continuous_subtype_val fun t ↦ t.2))
  have hcov : (⋃ p : V × V, Fset p) = Set.univ := Set.eq_univ_iff_forall.mpr fun t ↦ by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ f t.1 j)
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ f t.1 j)
    exact Set.mem_iUnion.mpr ⟨(q, s), hq.symm, hs.symm⟩
  have : BaireSpace (Ioi (0 : ℝ)) := isOpen_Ioi.baireSpace
  obtain ⟨⟨q, s⟩, ⟨t₀, ht₀⟩, ht₀_int⟩ : ∃ p : V × V, (interior (Fset p)).Nonempty := by
    by_contra hno; push Not at hno
    have hdense : Dense (⋂ p : V × V, (Fset p)ᶜ) := dense_iInter_of_isOpen
      (fun p ↦ (hF_cl p).isOpen_compl) fun p ↦ by
        rw [dense_iff_closure_eq, closure_compl, hno p, compl_empty]
    have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩; obtain ⟨t, ht⟩ := hdense.nonempty
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ t); exact (Set.mem_iInter.mp ht p) hp
  obtain ⟨U, hU_open, hU_sub⟩ :=
    isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (Fset (q, s))))
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (hU_open.inter isOpen_Ioi) t₀
    ⟨show (⟨t₀, ht₀⟩ : Ioi (0 : ℝ)) ∈ Subtype.val ⁻¹' U from hU_sub.symm ▸ ht₀_int, ht₀⟩
  refine ⟨q, s, t₀ - ε / 2, t₀ + ε / 2, (hball (a := t₀ - ε / 2)
      (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)).2, by linarith,
    fun t ht ↦ ?_⟩
  have ht_sub := hball (a := t)
    (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  exact interior_subset (show (⟨t, ht_sub.2⟩ : Ioi (0 : ℝ)) ∈ interior (Fset (q, s)) from
    hU_sub ▸ ht_sub.1)

private lemma exists_shiftedLimitCurve_at_one_c {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {G : E → E} (hG : ContinuousOn G K)
    {x : ℝ → E} (hxK : ∀ t ≥ 0, x t ∈ K) (hxDeriv : ∀ t ≥ 0, HasDerivWithinAt x (G (x t)) (Ici 0) t)
    {z_bar : E} (hzΩ : z_bar ∈ ODE.omegaLimitSet x) :
    ∃ (y : ℝ → E) (τ : ℕ → ℝ), (∀ k, 0 ≤ τ k) ∧ Tendsto τ atTop atTop ∧ y 1 = z_bar ∧
      (∀ t ≥ 0, y t ∈ K) ∧ (∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (y t))) ∧
      (∀ t ≥ 0, HasDerivWithinAt y (G (y t)) (Ici 0) t) := by
  obtain ⟨τ₀, hτ₀_ge, hτ₀_top, hτ₀_lim⟩ := (ODE.mem_omegaLimitSet_iff_exists_seq_ge 1).mp hzΩ
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨w_bar, ψ, hψ_mono, hψ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k : ℕ ↦ (⟨x (τ₀ k - 1), hxK _ (by linarith [hτ₀_ge k])⟩ : K))
  let τ₁ : ℕ → ℝ := fun k ↦ τ₀ (ψ k) - 1
  have hτ₁_0 : ∀ k, 0 ≤ τ₁ k := fun k ↦ by dsimp [τ₁]; linarith [hτ₀_ge (ψ k)]
  have hτ₁_top : Tendsto τ₁ atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1) (hτ₀_top.comp hψ_mono.tendsto_atTop)).congr
      fun k ↦ by simp [τ₁, sub_eq_add_neg]
  have hw_lim : Tendsto (fun k ↦ x (τ₁ k)) atTop (𝓝 (w_bar : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hψ_lim
  have hz_lim : Tendsto (fun k ↦ x (τ₁ k + 1)) atTop (𝓝 z_bar) := by
    simpa only [Function.comp_def, τ₁, sub_add_cancel] using hτ₀_lim.comp hψ_mono.tendsto_atTop
  obtain ⟨M, hGK⟩ := (hK.image_of_continuousOn hG).isBounded.exists_norm_le
  have hxLip : ∀ s ≥ 0, ∀ t ≥ 0, ‖x t - x s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hxDeriv (fun r hr ↦ hGK _ ⟨x r, hxK r hr, rfl⟩) hs ht
  obtain ⟨L, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq
    (fun k : ℕ ↦ fun q : {q : ℚ // 0 ≤ (q : ℝ)} ↦
      (⟨x (τ₁ k + (q : ℝ)), hxK _ (add_nonneg (hτ₁_0 k) q.2)⟩ : K))
  let τ : ℕ → ℝ := τ₁ ∘ φ; have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ hτ₁_0 (φ k)
  have hrat : ∀ q : {q : ℚ // 0 ≤ (q : ℝ)},
      Tendsto (fun k ↦ x (τ k + (q : ℝ))) atTop (𝓝 (L q : E)) :=
    fun q ↦ continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q)
  have hM'pos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right M 1)
  have hconv : ∀ t ≥ 0, ∃ u ∈ K, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 u) := fun t ht ↦ by
    refine cauchySeq_tendsto_of_isComplete hK.isComplete (fun k ↦ hxK _ (add_nonneg (hτ0 k) ht))
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn
      (lt_add_of_pos_right t (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) hM'pos)))
    have hq0 : 0 ≤ (q : ℝ) := ht.trans hqt.le
    have hstep : ∀ k, dist (x (τ k + t)) (x (τ k + (q : ℝ))) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖x (τ k + t) - x (τ k + (q : ℝ))‖
        _ ≤ M * |t - (q : ℝ)| := by
            simpa only [add_sub_add_left_eq_sub] using
              hxLip (τ k + q) (add_nonneg (hτ0 k) hq0) (τ k + t) (add_nonneg (hτ0 k) ht)
        _ ≤ max M 1 * |t - (q : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
        _ < max M 1 * (ε / (3 * max M 1)) := mul_lt_mul_of_pos_left
            (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqt)]; linarith) hM'pos
        _ = ε / 3 := by field_simp [hM'pos.ne']
    obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp (hrat ⟨q, hq0⟩).cauchySeq (ε / 3) (by positivity)
    exact ⟨M₀, fun m hm n hn ↦ by
      linarith [dist_triangle4 (x (τ m + t)) (x (τ m + (q : ℝ))) (x (τ n + (q : ℝ))) (x (τ n + t)),
        hstep m, hM₀ m hm n hn, (dist_comm (x (τ n + (q : ℝ))) (x (τ n + t))) ▸ hstep n]⟩
  let y : ℝ → E := Dynamics.shiftedLimitCurve x τ (G (w_bar : E))
  have hy0 := Dynamics.shiftedLimitCurve_zero_eq_of_tendsto (G (w_bar : E))
    (hw_lim.comp hφ_mono.tendsto_atTop)
  have hy_lim : ∀ t ≥ 0, Tendsto (fun k ↦ x (τ k + t)) atTop (𝓝 (y t)) := fun t ht ↦ by
    obtain ⟨u, _, hu⟩ := hconv t ht
    simpa only [y, Dynamics.shiftedLimitCurve_eq_of_tendsto_of_nonneg (G (w_bar : E)) ht hu]
      using hu
  exact ⟨y, τ, hτ0, hτ₁_top.comp hφ_mono.tendsto_atTop,
    tendsto_nhds_unique (hy_lim 1 zero_le_one) (hz_lim.comp hφ_mono.tendsto_atTop),
    fun t ht ↦ hK.isClosed.mem_of_tendsto (hy_lim t ht)
      (Eventually.of_forall fun k ↦ hxK _ (add_nonneg (hτ0 k) ht)), hy_lim, fun t ht ↦
      (Dynamics.hasDerivAt_shiftedLimitCurve_of_autonomous hK hxK hτ0 hG hxDeriv
        hy0 hy_lim ht).hasDerivWithinAt⟩

private lemma linear_bound_on_box {V W : Type*} [Fintype V] [Fintype W]
    {G : (V → ℝ) → (W → ℝ)} (hG : ContDiffOn ℝ 1 G (nonnegOrthant V))
    {R_bd : ℝ} (i : V) (j : W)
    (hzero : ∀ z ∈ nonnegOrthant V, z i = 0 → G z j = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : V → ℝ, (∀ m, z m ∈ Icc 0 R_bd) → |G z j| ≤ C * z i := by
  classical
  let B : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Icc 0 R_bd
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_sub : B ⊆ nonnegOrthant V := fun z hz m ↦ (hz m trivial).1
  have hcont_f : ContinuousOn (fun z ↦ ‖fderivWithin ℝ G (nonnegOrthant V) z‖) B :=
    ((hG.continuousOn_fderivWithin (uniqueDiffOn_nonnegOrthant V) le_rfl).mono hB_sub).norm
  obtain ⟨C, hC⟩ := (hB_cpct.image_of_continuousOn hcont_f).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right C 0, fun z hz ↦ ?_⟩
  let η : ℝ → V → ℝ := fun s ↦ Function.update z i s
  have hη_B : ∀ s ∈ Icc 0 (z i), η s ∈ B := fun s hs m _ ↦ by
    dsimp [η]; by_cases hmi : m = i
    · subst hmi; simpa using ⟨hs.1, hs.2.trans (hz m).2⟩
    · simpa [Function.update_of_ne hmi] using hz m
  have hη_nn : ∀ s ∈ Icc 0 (z i), η s ∈ nonnegOrthant V := fun s hs ↦ hB_sub (hη_B s hs)
  have hderiv : ∀ s ∈ Icc 0 (z i), HasDerivWithinAt (fun u ↦ G (η u) j)
      (rateJacobian G (η s) j i) (Icc 0 (z i)) s := fun s hs ↦ by
    have hηd : HasDerivAt η (Pi.single i (1 : ℝ)) s := hasDerivAt_pi_fn fun m ↦ by
      dsimp [η]; by_cases hmi : m = i
      · subst hmi; simpa using hasDerivAt_id' s
      · simpa [Function.update_of_ne hmi, Pi.single_eq_of_ne hmi] using hasDerivAt_const s (z m)
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W ↦ ℝ)
      j).hasFDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_comp_nonneg hG hη_nn hs hηd.hasDerivWithinAt)
    change HasDerivWithinAt (fun u ↦ G (η u) j)
      ((rateJacobian G (η s) *ᵥ Pi.single i (1 : ℝ)) j) (Icc 0 (z i)) s at hd
    have hmul : (rateJacobian G (η s) *ᵥ Pi.single i (1 : ℝ)) j = rateJacobian G (η s) j i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rwa [hmul] at hd
  have hbd : ∀ s ∈ Icc 0 (z i), ‖rateJacobian G (η s) j i‖ ≤ max C 0 := fun s hs ↦ by
    have hle1 : ‖rateJacobian G (η s) j i‖ ≤ ‖fderivWithin ℝ G (nonnegOrthant V) (η s)‖ := by
      have hdiff := hG.differentiableOn_one (η s) (hη_nn s hs)
      have hfeq := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W ↦ ℝ)
        j).hasFDerivAt.comp_hasFDerivWithinAt _ hdiff.hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_nonnegOrthant V (η s) (hη_nn s hs))
      have heq : rateJacobian G (η s) j i =
          (fderivWithin ℝ G (nonnegOrthant V) (η s)) (Pi.single i (1 : ℝ)) j := by
        rw [rateJacobian_apply]
        change (fderivWithin ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W ↦ ℝ) j) ∘ G)
          (nonnegOrthant V) (η s)) (Pi.single i (1 : ℝ)) = _
        rw [hfeq]; rfl
      rw [heq]
      calc ‖(fderivWithin ℝ G (nonnegOrthant V) (η s)) (Pi.single i (1 : ℝ)) j‖
          ≤ ‖(fderivWithin ℝ G (nonnegOrthant V) (η s)) (Pi.single i (1 : ℝ))‖ :=
            norm_le_pi_norm _ j
        _ ≤ ‖fderivWithin ℝ G (nonnegOrthant V) (η s)‖ * ‖(Pi.single i (1 : ℝ) : V → ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderivWithin ℝ G (nonnegOrthant V) (η s)‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro m
            by_cases hmi : m = i <;> simp [hmi]
        _ = ‖fderivWithin ℝ G (nonnegOrthant V) (η s)‖ := mul_one _
    have hle2 : ‖fderivWithin ℝ G (nonnegOrthant V) (η s)‖ ≤ C := by
      have := hC _ ⟨η s, hη_B s hs, rfl⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact hle1.trans (hle2.trans (le_max_left C 0))
  have hmvt := (convex_Icc 0 (z i)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (left_mem_Icc.mpr (hz i).1) (right_mem_Icc.mpr (hz i).1)
  have hη0 : G (η 0) j = 0 := hzero (η 0) (hη_nn 0 (left_mem_Icc.mpr (hz i).1)) (by simp [η])
  have hη1 : η (z i) = z := by
    ext m; dsimp [η]; by_cases hmi : m = i <;> simp [hmi]
  rw [hη1, hη0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hz i).1]
    at hmvt
  exact hmvt

private lemma consensus_signed_deriv_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, A i i = 0)
    {V' : Set V} (hV' : V' ⊆ uniqueInputNodes A)
    {Fpos Fneg : (V → ℝ) → (V → ℝ)} (hFpos : IsForwardConsensusKinetics Fpos)
    (hFneg : IsReverseConsensusKinetics A V' Fneg) {x : V → ℝ} (hx : x ∈ nonnegOrthant V)
    {σ : ℝ} {q : V}
    (hq_ext : ∀ j : V, σ * (Fpos x j - Fneg x j) ≤ σ * (Fpos x q - Fneg x q)) :
    let drift := -(A.outLaplacian *ᵥ (fun j ↦ Fpos x j - Fneg x j))
    σ * (rateJacobian Fpos x *ᵥ drift) q ≤ 0 ∧
    0 ≤ σ * (rateJacobian Fneg x *ᵥ drift) q ∧
    σ * ((rateJacobian Fpos x *ᵥ drift) q - (rateJacobian Fneg x *ᵥ drift) q) ≤ 0 := by
  dsimp only
  set F : V → ℝ := fun j ↦ Fpos x j - Fneg x j
  set drift : V → ℝ := -(A.outLaplacian *ᵥ F)
  have hdrift_q : σ * drift q ≤ 0 := by
    have h1 : σ * drift q = ∑ k : V, A q k * (σ * F k - σ * F q) := by
      simp only [drift, Pi.neg_apply, Matrix.outLaplacian_mulVec_apply, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1]; exact Finset.sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hA q k) (sub_nonpos.mpr (hq_ext k))
  have hpos_le : σ * (rateJacobian Fpos x *ᵥ drift) q ≤ 0 := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hiq : i = q
    · subst hiq; rw [show σ * (rateJacobian Fpos x i i * drift i) =
        rateJacobian Fpos x i i * (σ * drift i) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos ((hFpos.monotone_coord x hx i i).1 rfl) hdrift_q
    · rw [(hFpos.monotone_coord x hx i q).2 hiq, zero_mul, mul_zero]
  have hneg_ge : 0 ≤ σ * (rateJacobian Fneg x *ᵥ drift) q := by
    by_cases hqV : q ∈ V'
    · rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      by_cases hiq : i = q
      · subst hiq; rw [(hFneg.monotone_reactants x hx i i).2 (Or.inl rfl), zero_mul, mul_zero]
      · rcases (hA i q).eq_or_lt with hA0 | hApos
        · rw [(hFneg.monotone_reactants x hx i q).2 (Or.inr hA0.symm), zero_mul, mul_zero]
        · have hd_eq : drift i = A i q * (F q - F i) := by
            have hrest : ∑ k ∈ Finset.univ.erase q, -(A i k * (F i - F k)) = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                by_cases hki : k = i
                · subst hki; rw [hdiag k, zero_mul, neg_zero]
                · rcases (hA i k).eq_or_lt with h0 | hpos
                  · rw [← h0, zero_mul, neg_zero]
                  · exact absurd (hV' hqV i hiq hApos k hki hpos) (Finset.ne_of_mem_erase hk)
            have hd1 : drift i = ∑ k : V, -(A i k * (F i - F k)) := by
              simp only [drift, Pi.neg_apply, Matrix.outLaplacian_mulVec_apply,
                ← Finset.sum_neg_distrib]
            rw [hd1, ← Finset.add_sum_erase _ _ (Finset.mem_univ q), hrest, add_zero]; ring
          rw [hd_eq, show σ * (rateJacobian Fneg x q i * (A i q * (F q - F i))) =
            rateJacobian Fneg x q i * A i q * (σ * F q - σ * F i) by ring]
          exact mul_nonneg (mul_nonneg ((hFneg.monotone_reactants x hx i q).1 ⟨hiq, hApos⟩)
            hApos.le) (sub_nonneg.mpr (hq_ext i))
    · have hjac0 : ∀ i : V, rateJacobian Fneg x q i = 0 := fun i ↦ by
        rw [rateJacobian_apply]
        have hcongr : Set.EqOn (fun y ↦ Fneg y q) (fun _ ↦ (0 : ℝ)) (nonnegOrthant V) :=
          fun y hy ↦ hFneg.zero_of_not_mem y hy q hqV
        rw [fderivWithin_congr hcongr (hcongr hx), fderivWithin_const_apply]; simp
      have h0 : (rateJacobian Fneg x *ᵥ drift) q = 0 := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hjac0 i, zero_mul]
      rw [h0, mul_zero]
  exact ⟨hpos_le, hneg_ge, by linarith⟩

/-- **Sharp Repaired Corollary 15 (`\ref{cor.consensus}`, L774--779)**:
For any strongly connected weighted digraph $A \in \mathbb{R}_{\ge 0}^{V \times V}$ with zero
diagonal and out-Laplacian $L = \mathrm{diag}(A \mathbf{1}) - A$, any forward consensus kinetics
$F^+$, and any reverse consensus kinetics $F^-$ supported on $V' \subseteq \mathrm{uniqueInputNodes}
(A)$, there is a strictly positive conservation vector $d \in \mathbb{R}_{> 0}^V$ with
$d^{\top} L = 0$ such that every forward trajectory $x$ in $\mathbb{R}_{\ge 0}^V$ of
$\dot{x} = -L(F^+(x) - F^-(x))$:
1. preserves $d \cdot x(t) = d \cdot x(0)$ and remains in a compact set;
2. has nonincreasing $\max_j F_j(x(t))$ and nondecreasing $\min_j F_j(x(t))$;
3. asymptotically achieves $F$-consensus: $\exists c \in \mathbb{R}$ with
   $\lim_{t \to \infty} F_i(x(t)) = c$ for all $i \in V$. -/
theorem corollary15_consensus_repaired {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, A i i = 0)
    (hsc : A.supportDigraph.IsStronglyConnected) {V' : Set V}
    (hV' : V' ⊆ uniqueInputNodes A) {Fpos Fneg : (V → ℝ) → (V → ℝ)}
    (hFpos : IsForwardConsensusKinetics Fpos) (hFneg : IsReverseConsensusKinetics A V' Fneg) :
    let F : (V → ℝ) → (V → ℝ) := fun z ↦ Fpos z - Fneg z
    ∃ d : V → ℝ, d ∈ posOrthant V ∧ d ᵥ* A.outLaplacian = 0 ∧
      ∀ {x : ℝ → V → ℝ}, IsConsensusSolution A F x →
        (∀ t ≥ 0, d ⬝ᵥ x t = d ⬝ᵥ x 0) ∧
        (∃ K : Set (V → ℝ), IsCompact K ∧ ∀ t ≥ 0, x t ∈ K) ∧
        AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ F (x t) j)) (Ici 0) ∧
        MonotoneOn (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ F (x t) j)) (Ici 0) ∧
        ∃ c : ℝ, ∀ i : V, Tendsto (fun t ↦ F (x t) i) atTop (𝓝 c) := by
  dsimp only
  let F : (V → ℝ) → (V → ℝ) := fun z ↦ Fpos z - Fneg z
  obtain ⟨d, hd_pos, hd_ker, _⟩ := exists_pos_vecMul_outLaplacian_eq_zero hA hsc
  refine ⟨d, hd_pos, hd_ker, fun {x} hx ↦ ?_⟩
  let dCLM : (V → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun v ↦ d ⬝ᵥ v, map_add' := dotProduct_add d,
       map_smul' := fun c v ↦ by simp [dotProduct_smul] } : (V → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hcons_any : ∀ {y : ℝ → V → ℝ}, IsConsensusSolution A F y →
      ∀ t ≥ 0, d ⬝ᵥ y t = d ⬝ᵥ y 0 := fun {y} hy t ht ↦ by
    have hderiv : ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ d ⬝ᵥ y u) 0 (Ici 0) s := fun s hs ↦ by
      have hd := dCLM.hasFDerivAt.comp_hasDerivWithinAt s (hy.2 s hs)
      change HasDerivWithinAt (fun u ↦ d ⬝ᵥ y u) (d ⬝ᵥ (-(A.outLaplacian *ᵥ F (y s))))
        (Ici 0) s at hd
      refine hd.congr_deriv ?_
      rw [dotProduct_neg, dotProduct_mulVec, hd_ker, zero_dotProduct, neg_zero]
    have hconst : ∀ s ∈ Ici (0 : ℝ), d ⬝ᵥ y s = d ⬝ᵥ y 0 := fun s hs ↦
      Convex.is_const_of_fderivWithin_eq_zero (f := fun u ↦ d ⬝ᵥ y u) (convex_Ici 0)
        (fun u hu ↦ (hderiv u hu).differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hderiv u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 u hu)]; ext; simp)
        hs le_rfl
    exact hconst t ht
  have hcons := hcons_any hx
  have hF_deriv_any : ∀ {y : ℝ → V → ℝ}, IsConsensusSolution A F y → ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ F (y s))
        ((rateJacobian Fpos (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t)))) -
         (rateJacobian Fneg (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t))))) (Ici 0) t :=
    fun {y} hy t ht ↦
      (hasDerivWithinAt_comp_nonneg hFpos.contDiffOn hy.1 ht (hy.2 t ht)).sub
        (hasDerivWithinAt_comp_nonneg hFneg.contDiffOn hy.1 ht (hy.2 t ht))
  have hmono_any : ∀ {y : ℝ → V → ℝ}, IsConsensusSolution A F y →
      AntitoneOn (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ F (y t) j)) (Ici 0) ∧
      MonotoneOn (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ F (y t) j)) (Ici 0) :=
    fun {y} hy ↦ by
      refine ⟨antitoneOn_finset_sup_c (hF_deriv_any hy) fun t ht q hq ↦ ?_, ?_⟩
      · have hq_ext : ∀ j : V, (1 : ℝ) * (Fpos (y t) j - Fneg (y t) j) ≤
            (1 : ℝ) * (Fpos (y t) q - Fneg (y t) q) := fun j ↦ by
          rw [one_mul, one_mul]; change F (y t) j ≤ F (y t) q
          rw [hq]; exact Finset.le_sup' (f := fun k ↦ F (y t) k) (Finset.mem_univ j)
        have h1 := (consensus_signed_deriv_nonpos hA hdiag hV' hFpos hFneg (hy.1 t ht) hq_ext).2.2
        rw [one_mul] at h1; exact h1
      · have hanti := antitoneOn_finset_sup_c (f := fun t ↦ -F (y t))
          (f' := fun t ↦ -((rateJacobian Fpos (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t)))) -
            (rateJacobian Fneg (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t))))))
          (fun t ht ↦ (hF_deriv_any hy t ht).neg) fun t ht s hs ↦ by
            have hs' : F (y t) s = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ F (y t) j) :=
              neg_inj.mp (hs.trans (sup'_neg_eq_neg_inf'_c (F (y t))))
            have hs_ext : ∀ j : V, (-1 : ℝ) * (Fpos (y t) j - Fneg (y t) j) ≤
                (-1 : ℝ) * (Fpos (y t) s - Fneg (y t) s) := fun j ↦ by
              rw [neg_one_mul, neg_one_mul, neg_le_neg_iff]; change F (y t) s ≤ F (y t) j
              rw [hs']; exact Finset.inf'_le (f := fun k ↦ F (y t) k) (Finset.mem_univ j)
            have h1 :=
              (consensus_signed_deriv_nonpos hA hdiag hV' hFpos hFneg (hy.1 t ht) hs_ext).2.2
            rw [neg_one_mul] at h1; exact h1
        intro t₁ ht₁ t₂ ht₂ hle
        have h := hanti ht₁ ht₂ hle
        change Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -F (y t₂) j) ≤
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -F (y t₁) j) at h
        rw [sup'_neg_eq_neg_inf'_c, sup'_neg_eq_neg_inf'_c, neg_le_neg_iff] at h
        exact h
  obtain ⟨hM_anti, hm_mono⟩ := hmono_any hx
  have hdx0_nn : 0 ≤ d ⬝ᵥ x 0 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd_pos i).le (hx.1 0 le_rfl i)
  let dmin : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd_pos i
  let R_bd : ℝ := (d ⬝ᵥ x 0) / dmin
  let K : Set (V → ℝ) := {z : V → ℝ | z ∈ nonnegOrthant V ∧ d ⬝ᵥ z = d ⬝ᵥ x 0}
  have hK_sub_box : ∀ z ∈ K, ∀ m : V, z m ∈ Icc 0 R_bd := fun z hz m ↦ by
    refine ⟨hz.1 m, (le_div_iff₀ hdmin_pos).mpr ?_⟩
    have hle1 : dmin * z m ≤ d m * z m :=
      mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ m)) (hz.1 m)
    have hle2 : d m * z m ≤ d ⬝ᵥ z := Finset.single_le_sum
      (f := fun k : V ↦ d k * z k) (fun k _ ↦ mul_nonneg (hd_pos k).le (hz.1 k)) (Finset.mem_univ m)
    linarith [hz.2]
  have hK_cpct : IsCompact K := by
    have hB : IsCompact (Set.pi Set.univ fun _ : V ↦ Icc 0 R_bd) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_cl : IsClosed K :=
      (isClosed_nonnegOrthant V).inter (isClosed_eq dCLM.continuous continuous_const)
    exact hB.of_isClosed_subset hK_cl fun z hz m _ ↦ hK_sub_box z hz m
  have hxK : ∀ t ≥ 0, x t ∈ K := fun t ht ↦ ⟨hx.1 t ht, hcons t ht⟩
  refine ⟨hcons, ⟨K, hK_cpct, hxK⟩, hM_anti, hm_mono, ?_⟩
  rcases hdx0_nn.eq_or_lt with hdx0_zero | hdx0_pos
  · have hx_zero : ∀ t ≥ 0, x t = 0 := fun t ht ↦ funext fun m ↦ by
      have hsum : ∑ k : V, d k * x t k = 0 := (hcons t ht).trans hdx0_zero.symm
      exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hd_pos k).le (hx.1 t ht k)).mp hsum m (Finset.mem_univ m))).resolve_left
        (hd_pos m).ne'
    by_cases hsub : Subsingleton V
    · obtain ⟨i₀⟩ := ‹Nonempty V›
      refine ⟨F 0 i₀, fun i ↦ tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop 0)
        fun t ht ↦ by dsimp only; change F 0 i₀ = F (x t) i; rw [hx_zero t ht, hsub.elim i i₀])⟩
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      refine ⟨0, fun i ↦ ?_⟩
      have h0nn : (0 : V → ℝ) ∈ nonnegOrthant V := fun _ ↦ le_rfl
      have hF0 : F 0 i = 0 := by
        have h1 : Fpos 0 i = 0 := hFpos.zero_of_coord_zero 0 h0nn i rfl
        have h2 : Fneg 0 i = 0 := by
          obtain ⟨j₀, hj₀⟩ := exists_ne i
          obtain ⟨m, hmi, b, hbi, hmb⟩ := hsc.exists_adj_mem_notMem (S := ({i} : Set V)ᶜ)
            ⟨j₀, hj₀⟩ (fun h ↦ (Set.eq_univ_iff_forall.mp h i) rfl)
          have hb_eq : b = i := by simpa using hbi
          subst b
          exact hFneg.zero_of_reactant_zero 0 h0nn m i hmi
            ((Matrix.supportDigraph_adj A m i).mp hmb) rfl
        simp [F, h1, h2]
      exact tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop (0 : ℝ))
        fun t ht ↦ by dsimp only; change (0 : ℝ) = F (x t) i; rw [hx_zero t ht, hF0])
  · have hF_cont : ContinuousOn F (nonnegOrthant V) :=
      hFpos.contDiffOn.continuousOn.sub hFneg.contDiffOn.continuousOn
    have hG_cont : ContinuousOn (fun z ↦ -(A.outLaplacian *ᵥ F z)) K :=
      (A.outLaplacian.mulVecLin.toContinuousLinearMap.continuous.neg).comp_continuousOn
        (hF_cont.mono fun _ hz ↦ hz.1)
    let Mfun : (V → ℝ) → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ F z j)
    let mfun : (V → ℝ) → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ F z j)
    have hM_cont : ContinuousOn Mfun K :=
      lipschitzWith_one_sup'.continuous.comp_continuousOn (hF_cont.mono fun _ hz ↦ hz.1)
    have hm_cont : ContinuousOn mfun K :=
      (show mfun = fun z ↦ -(Finset.univ.sup' Finset.univ_nonempty fun j ↦ -F z j) from
        funext fun z ↦ by simp [mfun, sup'_neg_eq_neg_inf'_c]) ▸
      (lipschitzWith_one_sup'.continuous.comp_continuousOn
        (hF_cont.mono fun z (hz : z ∈ K) ↦ hz.1).neg).neg
    obtain ⟨B_M, hBM⟩ := (hK_cpct.image_of_continuousOn hM_cont).isBounded.exists_norm_le
    obtain ⟨B_m, hBm⟩ := (hK_cpct.image_of_continuousOn hm_cont).isBounded.exists_norm_le
    have hM_bdd : BddBelow (Set.range fun t : Ici (0 : ℝ) ↦ Mfun (x t.1)) :=
      ⟨-B_M, by rintro _ ⟨t, rfl⟩
                have h := hBM _ ⟨x t.1, hxK t.1 t.2, rfl⟩
                rw [Real.norm_eq_abs, abs_le] at h; linarith⟩
    have hm_bdd : BddAbove (Set.range fun t : Ici (0 : ℝ) ↦ mfun (x t.1)) :=
      ⟨B_m, by rintro _ ⟨t, rfl⟩
               have h := hBm _ ⟨x t.1, hxK t.1 t.2, rfl⟩
               rw [Real.norm_eq_abs, abs_le] at h; exact h.2⟩
    let cM : ℝ := ⨅ t : Ici (0 : ℝ), Mfun (x t.1)
    let cm : ℝ := ⨆ t : Ici (0 : ℝ), mfun (x t.1)
    have hM_tend : Tendsto (fun t ↦ Mfun (x t)) atTop (𝓝 cM) := by
      have h1 : Tendsto (fun t : Ici (0 : ℝ) ↦ Mfun (x t.1)) atTop (𝓝 cM) :=
        tendsto_atTop_ciInf (fun (a b : Ici (0 : ℝ)) hab ↦ hM_anti a.2 b.2 hab) hM_bdd
      exact tendsto_atTop_nhds.mpr fun U hU hcU ↦ by
        obtain ⟨⟨N, hN⟩, hN'⟩ := tendsto_atTop_nhds.mp h1 U hU hcU
        exact ⟨N, fun t ht ↦ hN' ⟨t, hN.trans ht⟩ ht⟩
    have hm_tend : Tendsto (fun t ↦ mfun (x t)) atTop (𝓝 cm) := by
      have h1 : Tendsto (fun t : Ici (0 : ℝ) ↦ mfun (x t.1)) atTop (𝓝 cm) :=
        tendsto_atTop_ciSup (fun (a b : Ici (0 : ℝ)) hab ↦ hm_mono a.2 b.2 hab) hm_bdd
      exact tendsto_atTop_nhds.mpr fun U hU hcU ↦ by
        obtain ⟨⟨N, hN⟩, hN'⟩ := tendsto_atTop_nhds.mp h1 U hU hcU
        exact ⟨N, fun t ht ↦ hN' ⟨t, hN.trans ht⟩ ht⟩
    have hgron : ∀ i : V, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ z ∈ K,
        -(C_i * z i) ≤ (-(A.outLaplacian *ᵥ F z)) i := fun i ↦ by
      obtain ⟨Cp, hCp_nn, hCp⟩ := linear_bound_on_box hFpos.contDiffOn (R_bd := R_bd) i i
        (fun z hz hzi ↦ hFpos.zero_of_coord_zero z hz i hzi)
      have hCn : ∀ k : V, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ z ∈ K, A i k * Fneg z k ≤ Ck * z i := fun k ↦ by
        rcases (hA i k).eq_or_lt with h0 | hpos
        · exact ⟨0, le_rfl, fun z _ ↦ by rw [← h0, zero_mul, zero_mul]⟩
        · have hik : i ≠ k := fun h ↦ by subst h; linarith [hdiag i]
          obtain ⟨Ck, hCk_nn, hCk⟩ := linear_bound_on_box hFneg.contDiffOn (R_bd := R_bd) i k
            (fun z hz hzi ↦ hFneg.zero_of_reactant_zero z hz i k hik hpos hzi)
          exact ⟨A i k * Ck, mul_nonneg hpos.le hCk_nn, fun z hz ↦ by
            have := hCk z (hK_sub_box z hz)
            rw [abs_of_nonneg (hFneg.mapsTo_nonneg z hz.1 k)] at this
            calc A i k * Fneg z k ≤ A i k * (Ck * z i) := mul_le_mul_of_nonneg_left this hpos.le
              _ = A i k * Ck * z i := by ring⟩
      choose Ck hCk_nn hCk using hCn
      have hrow_nn : 0 ≤ ∑ k : V, A i k := Finset.sum_nonneg fun k _ ↦ hA i k
      refine ⟨(∑ k : V, A i k) * Cp + ∑ k : V, Ck k,
        add_nonneg (mul_nonneg hrow_nn hCp_nn) (Finset.sum_nonneg fun k _ ↦ hCk_nn k),
        fun z hz ↦ ?_⟩
      have hFpi : Fpos z i ≤ Cp * z i := by
        have := hCp z (hK_sub_box z hz)
        rwa [abs_of_nonneg (hFpos.mapsTo_nonneg z hz.1 i)] at this
      have h1 : (-(A.outLaplacian *ᵥ F z)) i =
          (∑ k : V, A i k * (Fpos z k + Fneg z i)) -
            ((∑ k : V, A i k) * Fpos z i + ∑ k : V, A i k * Fneg z k) := by
        simp only [Pi.neg_apply, Matrix.outLaplacian_mulVec_apply, Finset.sum_mul,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, F,
          Pi.sub_apply]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hnonneg : 0 ≤ ∑ k : V, A i k * (Fpos z k + Fneg z i) := Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hA i k)
          (add_nonneg (hFpos.mapsTo_nonneg z hz.1 k) (hFneg.mapsTo_nonneg z hz.1 i))
      have hle1 : (∑ k : V, A i k) * Fpos z i ≤ (∑ k : V, A i k) * Cp * z i := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hFpi hrow_nn
      have hle2 : ∑ k : V, A i k * Fneg z k ≤ (∑ k : V, Ck k) * z i := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ hCk k z hz
      rw [h1]; linarith
    choose Ci _ hCi using hgron
    have hy_pos_all : ∀ {y : ℝ → V → ℝ}, IsConsensusSolution A F y → (∀ t ≥ 0, y t ∈ K) →
        ∀ t > 0, y t ∈ posOrthant V := fun {y} hy hyK t_pos ht_pos ↦ by
      have hexp_mono : ∀ i : V, MonotoneOn (fun s ↦ Real.exp (Ci i * s) * y s i) (Ici 0) :=
        fun i ↦ monotoneOn_of_deriv_nonneg (convex_Ici 0)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((continuous_apply i).comp_continuousOn fun s hs ↦ (hy.2 s hs).continuousWithinAt))
          (fun s hs ↦ by
            have hd := ((Real.hasDerivAt_exp (Ci i * s)).comp s
              ((hasDerivAt_id s).const_mul (Ci i))).hasDerivWithinAt.mul
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
                i).hasFDerivAt.comp_hasDerivWithinAt s (hy.2 s (interior_subset hs)))
            exact (hd.hasDerivAt
              (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            have hd := ((Real.hasDerivAt_exp (Ci i * s)).comp s
              ((hasDerivAt_id s).const_mul (Ci i))).hasDerivWithinAt.mul
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
                i).hasFDerivAt.comp_hasDerivWithinAt s (hy.2 s (interior_subset hs)))
            change HasDerivWithinAt (fun u ↦ Real.exp (Ci i * u) * y u i) _ (Ici 0) s at hd
            rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
            simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, mul_one]
            have hbound := hCi i (y s) (hyK s (interior_subset hs))
            have hexp_pos : 0 < Real.exp (Ci i * s) := Real.exp_pos _
            nlinarith
      intro i₀; by_contra hle0; push Not at hle0
      have hy0_i₀ : y t_pos i₀ = 0 := le_antisymm hle0 (hy.1 t_pos ht_pos.le i₀)
      let Z : ℝ → Finset V := fun s ↦ Finset.univ.filter fun m ↦ y s m = 0
      have hZ_anti : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → Z s₂ ⊆ Z s₁ := fun s₁ s₂ hs₁ hs12 m hm ↦ by
        rw [Finset.mem_filter] at hm ⊢; refine ⟨Finset.mem_univ m, ?_⟩
        have hle := hexp_mono m hs₁ (hs₁.trans hs12) hs12
        dsimp only at hle; rw [hm.2, mul_zero] at hle
        exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hy.1 s₁ hs₁ m)
      have hex_max : ∃ sStar ∈ Ioc 0 t_pos, ∀ s ∈ Ioc 0 t_pos, (Z s).card ≤ (Z sStar).card := by
        let S_cards : Set ℕ := {n : ℕ | ∃ s ∈ Ioc 0 t_pos, (Z s).card = n}
        have hne : S_cards.Nonempty := ⟨(Z t_pos).card, t_pos, right_mem_Ioc.mpr ht_pos, rfl⟩
        have hbdd : BddAbove S_cards := ⟨Fintype.card V, fun n ⟨s, _, hs⟩ ↦
          hs ▸ Finset.card_le_univ (Z s)⟩
        obtain ⟨sStar, hsStar, hcard⟩ := Nat.sSup_mem hne hbdd
        exact ⟨sStar, hsStar, fun s hs ↦ hcard.symm ▸ le_csSup hbdd ⟨s, hs, rfl⟩⟩
      obtain ⟨sStar, hsStar, hmax⟩ := hex_max
      have hZ_eq : ∀ s ∈ Ioc 0 sStar, Z s = Z sStar := fun s hs ↦
        (Finset.eq_of_subset_of_card_le (hZ_anti s sStar hs.1.le hs.2)
          (hmax s ⟨hs.1, hs.2.trans hsStar.2⟩)).symm
      have hZ_ne : (Z sStar : Set V).Nonempty := ⟨i₀, hZ_anti sStar t_pos hsStar.1.le hsStar.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hy0_i₀⟩)⟩
      have hZ_nu : (Z sStar : Set V) ≠ Set.univ := fun huniv ↦ by
        have h0 : d ⬝ᵥ y sStar = 0 := Finset.sum_eq_zero fun m _ ↦ by
          have hm : m ∈ Z sStar := by simpa using (Set.eq_univ_iff_forall.mp huniv m)
          rw [(Finset.mem_filter.mp hm).2, mul_zero]
        linarith [(hyK sStar hsStar.1.le).2]
      obtain ⟨m, hm, k, hk, hmk⟩ := hsc.exists_adj_mem_notMem hZ_ne hZ_nu
      have hAmk_pos : 0 < A m k := (Matrix.supportDigraph_adj A m k).mp hmk
      have hs_mid : sStar / 2 ∈ Ioo 0 sStar := ⟨by linarith [hsStar.1], by linarith [hsStar.1]⟩
      have hderiv_m : HasDerivAt (fun s ↦ y s m) ((-(A.outLaplacian *ᵥ F (y (sStar / 2)))) m)
          (sStar / 2) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          m).hasFDerivAt.comp_hasDerivWithinAt
            (sStar / 2) (hy.2 (sStar / 2) hs_mid.1.le)).hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs_mid) fun s hs ↦ hs.1.le)
      have hconst_m : HasDerivAt (fun s ↦ y s m) 0 (sStar / 2) :=
        (hasDerivAt_const (sStar / 2) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.mono (isOpen_Ioo.mem_nhds hs_mid) fun s hs ↦
            (Finset.mem_filter.mp (hZ_anti s sStar hs.1.le hs.2.le hm)).2)
      have hdrift_m0 : (-(A.outLaplacian *ᵥ F (y (sStar / 2)))) m = 0 :=
        hderiv_m.unique hconst_m
      have hym0 : y (sStar / 2) m = 0 :=
        (Finset.mem_filter.mp (hZ_anti (sStar / 2) sStar hs_mid.1.le hs_mid.2.le hm)).2
      have hFpm0 : Fpos (y (sStar / 2)) m = 0 :=
        hFpos.zero_of_coord_zero _ (hy.1 _ hs_mid.1.le) m hym0
      have hterm0 : ∀ j : V, A m j * Fneg (y (sStar / 2)) j = 0 := fun j ↦ by
        rcases (hA m j).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul]
        · have hmj : m ≠ j := fun h ↦ by subst h; linarith [hdiag m]
          rw [hFneg.zero_of_reactant_zero _ (hy.1 _ hs_mid.1.le) m j hmj hpos hym0, mul_zero]
      have hsum_eq : (-(A.outLaplacian *ᵥ F (y (sStar / 2)))) m =
          ∑ j : V, A m j * (Fpos (y (sStar / 2)) j + Fneg (y (sStar / 2)) m) := by
        simp only [Pi.neg_apply, Matrix.outLaplacian_mulVec_apply, ← Finset.sum_neg_distrib,
          F, Pi.sub_apply, hFpm0]
        refine Finset.sum_congr rfl fun j _ ↦ by have := hterm0 j; linarith
      rw [hsum_eq] at hdrift_m0
      have hjk0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hA m j)
        (add_nonneg (hFpos.mapsTo_nonneg _ (hy.1 _ hs_mid.1.le) j)
          (hFneg.mapsTo_nonneg _ (hy.1 _ hs_mid.1.le) m))).mp hdrift_m0 k (Finset.mem_univ k)
      have hsum0 : Fpos (y (sStar / 2)) k + Fneg (y (sStar / 2)) m = 0 :=
        (mul_eq_zero.mp hjk0).resolve_left hAmk_pos.ne'
      have hFpk0 : Fpos (y (sStar / 2)) k = 0 := by
        linarith [hFpos.mapsTo_nonneg _ (hy.1 _ hs_mid.1.le) k,
          hFneg.mapsTo_nonneg _ (hy.1 _ hs_mid.1.le) m]
      have hyk0 : y (sStar / 2) k = 0 := by
        by_contra hne
        exact hFpk0.not_gt (pos_of_coord_pos_of_isForward hFpos (hy.1 _ hs_mid.1.le)
          (lt_of_le_of_ne (hy.1 _ hs_mid.1.le k) (Ne.symm hne)))
      have hk_mem : k ∈ Z (sStar / 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hyk0⟩
      rw [hZ_eq (sStar / 2) ⟨hs_mid.1, hs_mid.2.le⟩] at hk_mem
      exact hk hk_mem
    have hΩ_ne : (ODE.omegaLimitSet x).Nonempty := ODE.nonempty_omegaLimitSet_of_isCompact_closure
      (hK_cpct.of_isClosed_subset isClosed_closure
        (hK_cpct.isClosed.closure_subset_iff.mpr fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hxK t ht))
    obtain ⟨z_bar, hzΩ⟩ := hΩ_ne
    obtain ⟨y, τ, hτ0, hτ_top, _, hyK, hy_lim, hyDeriv⟩ := exists_shiftedLimitCurve_at_one_c
      hK_cpct hG_cont hxK hx.2 hzΩ
    have hy_sol : IsConsensusSolution A F y := ⟨fun t ht ↦ (hyK t ht).1, hyDeriv⟩
    have hM_y : ∀ t ≥ 0, Mfun (y t) = cM := fun t ht ↦ tendsto_nhds_unique
      ((hM_cont (y t) (hyK t ht)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_lim t ht)
          (Eventually.of_forall fun k ↦ hxK _ (add_nonneg (hτ0 k) ht))))
      (hM_tend.comp (tendsto_atTop_add_const_right atTop t hτ_top))
    have hm_y : ∀ t ≥ 0, mfun (y t) = cm := fun t ht ↦ tendsto_nhds_unique
      ((hm_cont (y t) (hyK t ht)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_lim t ht)
          (Eventually.of_forall fun k ↦ hxK _ (add_nonneg (hτ0 k) ht))))
      (hm_tend.comp (tendsto_atTop_add_const_right atTop t hτ_top))
    obtain ⟨qStar, sStar, a, b, ha_pos, hab, hqs⟩ := exists_maxMin_on_open_interval_c
      (f := fun t ↦ F (y t))
      (hF_cont.comp (fun t ht ↦ (hyDeriv t ht).continuousWithinAt) fun t ht ↦ (hyK t ht).1)
    have hstep : ∀ k j : V, A.supportDigraph.Adj k j →
        (∀ t ∈ Ioo a b, F (y t) k = cM) → ∀ t ∈ Ioo a b, F (y t) j = cM :=
      fun k j hkj hk_eq t ht ↦ by
        have ht_pos : 0 < t := ha_pos.trans ht.1
        have hF_d := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          k).hasFDerivAt.comp_hasDerivWithinAt t (hF_deriv_any hy_sol t ht_pos.le)
        have hF_da := hF_d.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
          fun s hs ↦ (ha_pos.trans hs.1).le)
        have hconst := (hasDerivAt_const t cM).congr_of_eventuallyEq
          (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hk_eq s hs)
        have hd0 : (rateJacobian Fpos (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t)))) k -
            (rateJacobian Fneg (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t)))) k = 0 :=
          hF_da.unique hconst
        have hmax_k : ∀ ℓ : V, (1 : ℝ) * (Fpos (y t) ℓ - Fneg (y t) ℓ) ≤
            (1 : ℝ) * (Fpos (y t) k - Fneg (y t) k) := fun ℓ ↦ by
          rw [one_mul, one_mul]; change F (y t) ℓ ≤ F (y t) k
          rw [hk_eq t ht, ← hM_y t ht_pos.le]
          exact Finset.le_sup' (f := fun u ↦ F (y t) u) (Finset.mem_univ ℓ)
        have hterms := consensus_signed_deriv_nonpos hA hdiag hV' hFpos hFneg
          (hyK t ht_pos.le).1 hmax_k
        have hpos_le : (rateJacobian Fpos (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t)))) k ≤ 0 := by
          have h := hterms.1; rw [one_mul] at h; exact h
        have hneg_ge : 0 ≤ (rateJacobian Fneg (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t)))) k := by
          have h := hterms.2.1; rw [one_mul] at h; exact h
        have hpos0 : (rateJacobian Fpos (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t)))) k = 0 := by
          linarith
        have hmul_k : (rateJacobian Fpos (y t) *ᵥ (-(A.outLaplacian *ᵥ F (y t)))) k =
            rateJacobian Fpos (y t) k k * (-(A.outLaplacian *ᵥ F (y t))) k := by
          rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ i ∈ Finset.univ.erase k,
              rateJacobian Fpos (y t) k i * (-(A.outLaplacian *ᵥ F (y t))) i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [(hFpos.monotone_coord _ (hyK t ht_pos.le).1 i k).2 (Finset.ne_of_mem_erase hi),
                zero_mul]
          rw [hrest, add_zero]
        rw [hmul_k] at hpos0
        have hjac_pos := hFpos.strict_pos_interior (y t) (hy_pos_all hy_sol hyK t ht_pos) k
        have hdrift0 : (-(A.outLaplacian *ᵥ F (y t))) k = 0 :=
          (mul_eq_zero.mp hpos0).resolve_left hjac_pos.ne'
        have hsum_nonpos : ∑ ℓ : V, A k ℓ * (F (y t) ℓ - F (y t) k) = 0 := by
          have : ∑ ℓ : V, A k ℓ * (F (y t) ℓ - F (y t) k) =
              (-(A.outLaplacian *ᵥ F (y t))) k := by
            simp only [Pi.neg_apply, Matrix.outLaplacian_mulVec_apply, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
          rw [this, hdrift0]
        have hj0 := (Finset.sum_eq_zero_iff_of_nonpos fun ℓ _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hA k ℓ) (sub_nonpos.mpr <| by
            rw [hk_eq t ht, ← hM_y t ht_pos.le]
            exact Finset.le_sup' (f := fun u ↦ F (y t) u) (Finset.mem_univ ℓ))).mp
          hsum_nonpos j (Finset.mem_univ j)
        have hAkj_pos : 0 < A k j := (Matrix.supportDigraph_adj A k j).mp hkj
        linarith [sub_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left hAkj_pos.ne'), hk_eq t ht]
    have hprop : ∀ j : V, Relation.ReflTransGen A.supportDigraph.Adj qStar j →
        ∀ t ∈ Ioo a b, F (y t) j = cM := fun j hj ↦ by
      induction hj with
      | refl => intro t ht; exact (hqs t ht).1.trans (hM_y t (ha_pos.trans ht.1).le)
      | tail _ hstep_adj ih => exact hstep _ _ hstep_adj ih
    have hcm_eq : cm = cM := by
      let t₀ := (a + b) / 2
      have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
      have h1 := hprop sStar (hsc.reflTransGen qStar sStar) t₀ ht₀
      have h2 := (hqs t₀ ht₀).2.trans (hm_y t₀ (ha_pos.trans ht₀.1).le)
      linarith
    refine ⟨cM, fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' (hcm_eq ▸ hm_tend) hM_tend
      (Eventually.of_forall fun t ↦ Finset.inf'_le (f := fun j ↦ F (x t) j) (Finset.mem_univ i))
      (Eventually.of_forall fun t ↦ Finset.le_sup' (f := fun j ↦ F (x t) j) (Finset.mem_univ i))⟩

end Papers.arxiv_1407_0662
