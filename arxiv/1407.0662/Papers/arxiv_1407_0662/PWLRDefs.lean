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

public import Papers.arxiv_1407_0662.Defs
public import Papers.arxiv_1407_0662.KineticsRealization
public import PaperLib.Analysis.ODE.QuasiFejer
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Section III.A--B: Conic Partitions, PWLR Functions, Lyapunov Criteria, and Stability

Formalizes Sections III.A--B of M. A. Al-Radhawi and D. Angeli (`arXiv:1407.0662v2`):
polyhedral conic partitions (`signCone`, `OrderedConicPartition`), continuous and convex
piecewise-linear-in-rates (PWLR) functions (`IsContinuousPWL`, `cvxPWL`), trajectory rate
derivatives (`pwlrDot`, `cvxPwlrDot`), PWLR Lyapunov functions (`IsPWLRLyapunovForFamily`,
`IsCvxPWLRLyapunovForFamily`, `InPWLRClass`), LaSalle's condition (`SatisfiesLaSalleOn`), and
relative Lyapunov / asymptotic stability notions.
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology
open scoped NNReal

/-- A $\{\pm 1\}$-valued signature vector $\sigma \in \{\pm 1\}^P$. -/
def IsSignVector {P : Type*} (σ : P → ℝ) : Prop :=
  ∀ i, σ i = 1 ∨ σ i = -1

lemma isSignVector_def {P : Type*} (σ : P → ℝ) :
    IsSignVector σ ↔ ∀ i, σ i = 1 ∨ σ i = -1 := by rfl

/-- Signature diagonal matrix $\Sigma = \mathrm{diag}(\sigma)$. -/
def signDiag {P : Type*} [DecidableEq P] (σ : P → ℝ) : Matrix P P ℝ :=
  Matrix.diagonal σ

lemma signDiag_def {P : Type*} [DecidableEq P] (σ : P → ℝ) :
    signDiag σ = Matrix.diagonal σ := by rfl

@[simp]
lemma signDiag_mulVec_apply {P : Type*} [Fintype P] [DecidableEq P]
    (σ v : P → ℝ) (i : P) :
    (signDiag σ *ᵥ v) i = σ i * v i := by
  rw [signDiag_def, Matrix.mulVec_diagonal]

/-- Polyhedral chamber cone $\mathcal{W}(\sigma) = \{r \in \mathbb{R}^R \mid \Sigma H r \ge 0\}$
(`\eqref{e.region}`). -/
def signCone {P R : Type*} [Fintype R] (H : Matrix P R ℝ) (σ : P → ℝ) : Set (R → ℝ) :=
  {r | ∀ i : P, 0 ≤ σ i * (H *ᵥ r) i}

lemma signCone_def {P R : Type*} [Fintype R] (H : Matrix P R ℝ) (σ : P → ℝ) :
    signCone H σ = {r | ∀ i : P, 0 ≤ σ i * (H *ᵥ r) i} := by rfl

@[simp]
lemma mem_signCone_iff {P R : Type*} [Fintype R] {H : Matrix P R ℝ} {σ : P → ℝ} {r : R → ℝ} :
    r ∈ signCone H σ ↔ ∀ i : P, 0 ≤ σ i * (H *ᵥ r) i := by rfl

/-- Standing assumptions on a partition generator matrix $H \in \mathbb{R}^{P \times R}$
(Section III.A, L306): at least one row, no zero rows, and $\exists \mu \gg 0$ with $H \mu = 0$. -/
def IsValidPartitionMatrix {P R : Type*} [Fintype R] (H : Matrix P R ℝ) : Prop :=
  Nonempty P ∧ (∀ i : P, H i ≠ 0) ∧ ∃ μ ∈ posOrthant R, H *ᵥ μ = 0

lemma isValidPartitionMatrix_def {P R : Type*} [Fintype R] (H : Matrix P R ℝ) :
    IsValidPartitionMatrix H ↔
      Nonempty P ∧ (∀ i : P, H i ≠ 0) ∧ ∃ μ ∈ posOrthant R, H *ᵥ μ = 0 := by rfl

/-- A $\{\pm 1\}$-signature vector $\sigma$ is active if its cone $\mathcal{W}(\sigma)$ has
nonempty interior (Section III.A, L312). -/
def IsActiveSign {P R : Type*} [Fintype R] (H : Matrix P R ℝ) (σ : P → ℝ) : Prop :=
  IsSignVector σ ∧ (interior (signCone H σ)).Nonempty

lemma isActiveSign_def {P R : Type*} [Fintype R] (H : Matrix P R ℝ) (σ : P → ℝ) :
    IsActiveSign H σ ↔ IsSignVector σ ∧ (interior (signCone H σ)).Nonempty := by rfl

/-- Symmetric conic partition $\{\mathcal{W}_q\}_{q \in K \oplus K}$ ordered into positive-half
chambers `Sum.inl k` ($1 \le k \le m/2$) and opposite chambers `Sum.inr k` ($\mathcal{W}_{-k} =
-\mathcal{W}_k$, `Proposition \ref{prop1}`). -/
structure OrderedConicPartition (P R K : Type*) [Fintype R] where
  /-- Partition generator matrix $H \in \mathbb{R}^{P \times R}$. -/
  H : Matrix P R ℝ
  /-- Validity of $H$. -/
  valid_H : IsValidPartitionMatrix H
  /-- Bijection from $K \oplus K$ onto the active $\{\pm 1\}$-signature vectors of $H$. -/
  signOf : K ⊕ K → P → ℝ
  /-- Distinct chamber indices carry distinct signature vectors. -/
  injective_signOf : Function.Injective signOf
  /-- Exact coverage of all nonempty-interior cones of $H$. -/
  active_iff : ∀ σ : P → ℝ, IsActiveSign H σ ↔ ∃ q : K ⊕ K, signOf q = σ
  /-- Antipodal symmetry $\Sigma_{-q} = -\Sigma_q$. -/
  symm_signOf : ∀ q : K ⊕ K, signOf (Sum.swap q) = -signOf q

namespace OrderedConicPartition

variable {P R K : Type*} [Fintype R]
  (Part : OrderedConicPartition P R K)

/-- Chamber cone $\mathcal{W}_q = \{r \mid \Sigma_q H r \ge 0\}$ for $q \in K \oplus K$. -/
def cone (q : K ⊕ K) : Set (R → ℝ) :=
  signCone Part.H (Part.signOf q)

lemma cone_def (q : K ⊕ K) : Part.cone q = signCone Part.H (Part.signOf q) := by rfl

@[simp]
lemma mem_cone_iff {q : K ⊕ K} {r : R → ℝ} :
    r ∈ Part.cone q ↔ ∀ i : P, 0 ≤ Part.signOf q i * (Part.H *ᵥ r) i := by rfl

/-- Kernel compatibility $\ker H = \ker \Gamma$ (`Definition \ref{def.pwlr}`, L325). -/
def IsCompatibleWith {S : Type*} (N : ReactionNetwork S R) : Prop :=
  ∀ r : R → ℝ, Part.H *ᵥ r = 0 ↔ N.stoichMatrix *ᵥ r = 0

lemma isCompatibleWith_def {S : Type*} (N : ReactionNetwork S R) :
    Part.IsCompatibleWith N ↔ ∀ r : R → ℝ, Part.H *ᵥ r = 0 ↔ N.stoichMatrix *ᵥ r = 0 := by rfl

end OrderedConicPartition

/-- Extended coefficient vectors $c_q \in \mathbb{R}^R$ ($q \in K \oplus K$) with $c_{\mathrm{inl}\,
k} = c_k$ and $c_{\mathrm{inr}\, k} = -c_k$ (L332, L357). -/
@[expose]
def fullCoeff {K R : Type*} (C : Matrix K R ℝ) : K ⊕ K → R → ℝ
  | Sum.inl k => C k
  | Sum.inr k => -C k

@[simp]
lemma fullCoeff_inl {K R : Type*} (C : Matrix K R ℝ) (k : K) :
    fullCoeff C (Sum.inl k) = C k := rfl

@[simp]
lemma fullCoeff_inr {K R : Type*} (C : Matrix K R ℝ) (k : K) :
    fullCoeff C (Sum.inr k) = -C k := rfl

@[simp]
lemma fullCoeff_swap {K R : Type*} (C : Matrix K R ℝ) (q : K ⊕ K) :
    fullCoeff C (Sum.swap q) = -fullCoeff C q := by
  cases q <;> simp [fullCoeff]

/-- Continuous piecewise linear (PWL) representation $\tilde{V} \colon \mathbb{R}^R \to \mathbb{R}$
over a symmetric conic partition (`Definition \ref{def.pwlr}`, L325--332): continuous and given by
$\tilde{V}(r) = c_q^T r$ on each chamber $\mathcal{W}_q$ (with $c_{-k} = -c_k$). -/
def IsContinuousPWL {P R K : Type*} [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ) : Prop :=
  Continuous Vtilde ∧ ∀ (q : K ⊕ K) (r : R → ℝ), r ∈ Part.cone q → Vtilde r = fullCoeff C q ⬝ᵥ r

lemma isContinuousPWL_def {P R K : Type*} [Fintype R]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ) :
    IsContinuousPWL Part C Vtilde ↔
      Continuous Vtilde ∧
        ∀ (q : K ⊕ K) (r : R → ℝ), r ∈ Part.cone q → Vtilde r = fullCoeff C q ⬝ᵥ r := by rfl

/-- Convex PWL rate function $\tilde{V}(r) = \|C r\|_\infty = \max_{k \in K} |c_k^T r|$
(`Definition \ref{def.cpwlr}`, `\eqref{e.cvxLF}`). -/
def cvxPWL {K R : Type*} [Fintype R] [Fintype K] (C : Matrix K R ℝ) (r : R → ℝ) : ℝ :=
  ‖C *ᵥ r‖

lemma cvxPWL_def {K R : Type*} [Fintype R] [Fintype K] (C : Matrix K R ℝ) (r : R → ℝ) :
    cvxPWL C r = ‖C *ᵥ r‖ := by rfl

lemma cvxPWL_nonneg {K R : Type*} [Fintype R] [Fintype K] (C : Matrix K R ℝ) (r : R → ℝ) :
    0 ≤ cvxPWL C r := by
  rw [cvxPWL_def]; exact norm_nonneg _

lemma fullCoeff_dotProduct_le_cvxPWL {K R : Type*} [Fintype R] [Fintype K]
    (C : Matrix K R ℝ) (q : K ⊕ K) (r : R → ℝ) :
    fullCoeff C q ⬝ᵥ r ≤ cvxPWL C r := by
  rw [cvxPWL_def]
  cases q with
  | inl k =>
      have h : |(C *ᵥ r) k| ≤ ‖C *ᵥ r‖ := norm_le_pi_norm (C *ᵥ r) k
      simpa [Matrix.mulVec, dotProduct] using (le_abs_self _).trans h
  | inr k =>
      have h : |(C *ᵥ r) k| ≤ ‖C *ᵥ r‖ := norm_le_pi_norm (C *ᵥ r) k
      simpa [Matrix.mulVec, dotProduct] using (neg_le_abs _).trans h

lemma exists_fullCoeff_dotProduct_eq_cvxPWL {K R : Type*} [Fintype R] [Fintype K] [Nonempty K]
    (C : Matrix K R ℝ) (r : R → ℝ) :
    ∃ q : K ⊕ K, fullCoeff C q ⬝ᵥ r = cvxPWL C r := by
  rw [cvxPWL_def]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : K ↦ ‖(C *ᵥ r) k‖₊)
  have hsup : ‖C *ᵥ r‖ = |(C *ᵥ r) k| := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hk]
    exact Real.norm_eq_abs _
  rcases le_total 0 ((C *ᵥ r) k) with hge | hle
  · refine ⟨Sum.inl k, ?_⟩
    rw [hsup, abs_of_nonneg hge]
    simp [Matrix.mulVec, dotProduct]
  · refine ⟨Sum.inr k, ?_⟩
    rw [hsup, abs_of_nonpos hle]
    simp [Matrix.mulVec, dotProduct]

/-- Active region $\mathcal{W}_0(c_q) = \{r \in \mathbb{R}^R \mid \forall \ell, c_q^T r \ge c_\ell^T
r\}$ of component $q \in K \oplus K$ in a convex PWL function (Section V.B, L620). -/
def cvxActiveCone {K R : Type*} [Fintype R] (C : Matrix K R ℝ) (q : K ⊕ K) : Set (R → ℝ) :=
  {r | ∀ ℓ : K ⊕ K, fullCoeff C ℓ ⬝ᵥ r ≤ fullCoeff C q ⬝ᵥ r}

lemma cvxActiveCone_def {K R : Type*} [Fintype R] (C : Matrix K R ℝ) (q : K ⊕ K) :
    cvxActiveCone C q = {r | ∀ ℓ : K ⊕ K, fullCoeff C ℓ ⬝ᵥ r ≤ fullCoeff C q ⬝ᵥ r} := by rfl

@[simp]
lemma mem_cvxActiveCone_iff {K R : Type*} [Fintype R] {C : Matrix K R ℝ} {q : K ⊕ K} {r : R → ℝ} :
    r ∈ cvxActiveCone C q ↔ ∀ ℓ : K ⊕ K, fullCoeff C ℓ ⬝ᵥ r ≤ fullCoeff C q ⬝ᵥ r := by rfl

/-- Irredundancy of a convex PWL matrix $C$: every row $c_k$ ($k \in K$) has a nonempty-interior
active cone $\mathcal{W}_0(c_k)^\circ \ne \emptyset$. -/
def HasNonemptyActiveCones {K R : Type*} [Fintype R] (C : Matrix K R ℝ) : Prop :=
  ∀ k : K, (interior (cvxActiveCone C (Sum.inl k))).Nonempty

lemma hasNonemptyActiveCones_def {K R : Type*} [Fintype R] (C : Matrix K R ℝ) :
    HasNonemptyActiveCones C ↔
      ∀ k : K, (interior (cvxActiveCone C (Sum.inl k))).Nonempty := by rfl

/-- Time derivative of the reaction rate vector along the CRN vector field:
$\dot{R}(x) = \frac{\partial R}{\partial x}(x) \Gamma R(x)$ (Section III.B, L357). -/
noncomputable def rateTimeDeriv {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) : R → ℝ :=
  rateJacobian R_rate x *ᵥ N.drift R_rate x

lemma rateTimeDeriv_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) :
    rateTimeDeriv N R_rate x = rateJacobian R_rate x *ᵥ N.drift R_rate x := by rfl

/-- Trajectory upper derivative $\dot{V}(x) = \max_{q : R(x) \in \mathcal{W}_q} c_q^T \dot{R}(x)$
of a partition-based PWLR function (`\eqref{e.Vdot1}`, L356, L1019, L1045). -/
noncomputable def pwlrDot {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) : ℝ :=
  by
    classical
    let active : Finset (K ⊕ K) := Finset.univ.filter (fun q ↦ R_rate x ∈ Part.cone q)
    exact if h : active.Nonempty then
      active.sup' h (fun q ↦ fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x)
    else 0

lemma le_pwlrDot_of_mem {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ)
    {q : K ⊕ K} (hq : R_rate x ∈ Part.cone q) :
    fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x ≤ pwlrDot Part C N R_rate x := by
  classical
  dsimp only [pwlrDot]
  have hmem : q ∈ Finset.univ.filter (fun q' ↦ R_rate x ∈ Part.cone q') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  split_ifs with hne
  · exact Finset.le_sup' (fun q' ↦ fullCoeff C q' ⬝ᵥ rateTimeDeriv N R_rate x) hmem
  · exact absurd ⟨q, hmem⟩ hne

lemma pwlrDot_le_iff_of_exists_mem {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ)
    (hex : ∃ q : K ⊕ K, R_rate x ∈ Part.cone q) (b : ℝ) :
    pwlrDot Part C N R_rate x ≤ b ↔
      ∀ q : K ⊕ K, R_rate x ∈ Part.cone q → fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x ≤ b := by
  classical
  obtain ⟨q₀, hq₀⟩ := hex
  dsimp only [pwlrDot]
  have hne : (Finset.univ.filter (fun q' ↦ R_rate x ∈ Part.cone q')).Nonempty :=
    ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
  split_ifs
  rw [Finset.sup'_le_iff]
  simp

lemma exists_mem_cone_and_eq_pwlrDot {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (Part : OrderedConicPartition P R K) (C : Matrix K R ℝ)
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ)
    (hex : ∃ q : K ⊕ K, R_rate x ∈ Part.cone q) :
    ∃ q : K ⊕ K, R_rate x ∈ Part.cone q ∧
      fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x = pwlrDot Part C N R_rate x := by
  classical
  obtain ⟨q₀, hq₀⟩ := hex
  dsimp only [pwlrDot]
  have hne : (Finset.univ.filter (fun q' ↦ R_rate x ∈ Part.cone q')).Nonempty :=
    ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
  split_ifs
  obtain ⟨q, hq, heq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun q' ↦ fullCoeff C q' ⬝ᵥ rateTimeDeriv N R_rate x)
  exact ⟨q, (Finset.mem_filter.mp hq).2, heq.symm⟩

/-- Trajectory upper derivative $\dot{V}(x) = \max_{q : c_q^T R(x) = \|C R(x)\|_\infty}
c_q^T \dot{R}(x)$ of a convex PWLR function (`\eqref{e.Vdot1}`, L356). -/
noncomputable def cvxPwlrDot {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (C : Matrix K R ℝ) (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) : ℝ :=
  by
    classical
    let active : Finset (K ⊕ K) :=
      Finset.univ.filter (fun q ↦ fullCoeff C q ⬝ᵥ R_rate x = cvxPWL C (R_rate x))
    exact if h : active.Nonempty then
      active.sup' h (fun q ↦ fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x)
    else 0

lemma le_cvxPwlrDot_of_eq {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (C : Matrix K R ℝ) (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ)
    {q : K ⊕ K} (hq : fullCoeff C q ⬝ᵥ R_rate x = cvxPWL C (R_rate x)) :
    fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x ≤ cvxPwlrDot C N R_rate x := by
  classical
  dsimp only [cvxPwlrDot]
  have hmem : q ∈ Finset.univ.filter (fun q' ↦ fullCoeff C q' ⬝ᵥ R_rate x = cvxPWL C (R_rate x)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
  split_ifs with hne
  · exact Finset.le_sup' (fun q' ↦ fullCoeff C q' ⬝ᵥ rateTimeDeriv N R_rate x) hmem
  · exact absurd ⟨q, hmem⟩ hne

lemma cvxPwlrDot_le_iff {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (C : Matrix K R ℝ) (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) (b : ℝ) :
    cvxPwlrDot C N R_rate x ≤ b ↔
      ∀ q : K ⊕ K, fullCoeff C q ⬝ᵥ R_rate x = cvxPWL C (R_rate x) →
        fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x ≤ b := by
  classical
  obtain ⟨q₀, hq₀⟩ := exists_fullCoeff_dotProduct_eq_cvxPWL C (R_rate x)
  dsimp only [cvxPwlrDot]
  have hne : (Finset.univ.filter
      (fun q' ↦ fullCoeff C q' ⬝ᵥ R_rate x = cvxPWL C (R_rate x))).Nonempty :=
    ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
  split_ifs
  rw [Finset.sup'_le_iff]
  simp

lemma exists_eq_cvxPWL_and_eq_cvxPwlrDot {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    (C : Matrix K R ℝ) (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x : S → ℝ) :
    ∃ q : K ⊕ K, fullCoeff C q ⬝ᵥ R_rate x = cvxPWL C (R_rate x) ∧
      fullCoeff C q ⬝ᵥ rateTimeDeriv N R_rate x = cvxPwlrDot C N R_rate x := by
  classical
  obtain ⟨q₀, hq₀⟩ := exists_fullCoeff_dotProduct_eq_cvxPWL C (R_rate x)
  dsimp only [cvxPwlrDot]
  have hne : (Finset.univ.filter
      (fun q' ↦ fullCoeff C q' ⬝ᵥ R_rate x = cvxPWL C (R_rate x))).Nonempty :=
    ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, hq₀⟩⟩
  split_ifs
  obtain ⟨q, hq, heq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun q' ↦ fullCoeff C q' ⬝ᵥ rateTimeDeriv N R_rate x)
  exact ⟨q, (Finset.mem_filter.mp hq).2, heq.symm⟩

/-- Partition-based PWLR Lyapunov conditions on a single kinetics $R \in \mathscr{K}_\Gamma$
(Section III.B, L360--364). -/
structure IsPWLRLyapunovOn {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ) (R_rate : (S → ℝ) → (R → ℝ)) : Prop where
  /-- Kernel compatibility $\ker H = \ker \Gamma$. -/
  compatible : Part.IsCompatibleWith N
  /-- Continuous PWL representation on the conic partition. -/
  continuousPWL : IsContinuousPWL Part C Vtilde
  /-- Nonnegativity $V(x) \ge 0$ on $\bar{\mathbb{R}}_+^S$. -/
  nonneg : ∀ x ∈ nonnegOrthant S, 0 ≤ Vtilde (R_rate x)
  /-- Positive-definiteness: $V(x) = 0 \iff R(x) \in \ker \Gamma$. -/
  posDef : ∀ x ∈ nonnegOrthant S, Vtilde (R_rate x) = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0
  /-- Nonincreasingness: $\dot{V}(x) \le 0$ on $\bar{\mathbb{R}}_+^S$. -/
  nonincreasing : ∀ x ∈ nonnegOrthant S, pwlrDot Part C N R_rate x ≤ 0

/-- Partition-based PWLR Lyapunov function for the entire network family $\mathscr{N}_\Gamma$
(Section III.B, L360--365). -/
def IsPWLRLyapunovForFamily {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ) : Prop :=
  Part.IsCompatibleWith N ∧ IsContinuousPWL Part C Vtilde ∧
    ∀ R_rate : (S → ℝ) → (R → ℝ), IsAdmissibleKinetics N R_rate →
      IsPWLRLyapunovOn N Part C Vtilde R_rate

lemma isPWLRLyapunovForFamily_def {S R P K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (N : ReactionNetwork S R) (Part : OrderedConicPartition P R K)
    (C : Matrix K R ℝ) (Vtilde : (R → ℝ) → ℝ) :
    IsPWLRLyapunovForFamily N Part C Vtilde ↔
      Part.IsCompatibleWith N ∧ IsContinuousPWL Part C Vtilde ∧
        ∀ R_rate : (S → ℝ) → (R → ℝ), IsAdmissibleKinetics N R_rate →
          IsPWLRLyapunovOn N Part C Vtilde R_rate := by rfl

/-- Convex PWLR Lyapunov conditions for $V(x) = \|C R(x)\|_\infty$ on a single kinetics $R$
(`Definition \ref{def.cpwlr}`, L335--364). -/
structure IsCvxPWLRLyapunovOn {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) (R_rate : (S → ℝ) → (R → ℝ)) : Prop where
  /-- Nonempty row set for nontrivial max representation. -/
  nonempty_rows : Nonempty K
  /-- Existence of $v \gg 0$ in $\ker C$ (`Definition \ref{def.cpwlr}`, L335). -/
  pos_ker : ∃ v ∈ posOrthant R, C *ᵥ v = 0
  /-- Positive-definiteness: $\|C R(x)\|_\infty = 0 \iff R(x) \in \ker \Gamma$. -/
  posDef : ∀ x ∈ nonnegOrthant S, cvxPWL C (R_rate x) = 0 ↔ N.stoichMatrix *ᵥ R_rate x = 0
  /-- Nonincreasingness: $\dot{V}(x) \le 0$ on $\bar{\mathbb{R}}_+^S$. -/
  nonincreasing : ∀ x ∈ nonnegOrthant S, cvxPwlrDot C N R_rate x ≤ 0

/-- Convex PWLR Lyapunov function $V(x) = \|C R(x)\|_\infty$ for the network family
$\mathscr{N}_\Gamma$ (`Theorem \ref{th.checkcvx}`). -/
def IsCvxPWLRLyapunovForFamily {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) : Prop :=
  Nonempty K ∧ (∃ v ∈ posOrthant R, C *ᵥ v = 0) ∧
    ∀ R_rate : (S → ℝ) → (R → ℝ), IsAdmissibleKinetics N R_rate →
      IsCvxPWLRLyapunovOn N C R_rate

lemma isCvxPWLRLyapunovForFamily_def {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) :
    IsCvxPWLRLyapunovForFamily N C ↔
      Nonempty K ∧ (∃ v ∈ posOrthant R, C *ᵥ v = 0) ∧
        ∀ R_rate : (S → ℝ) → (R → ℝ), IsAdmissibleKinetics N R_rate →
          IsCvxPWLRLyapunovOn N C R_rate := by rfl

/-- Membership $\mathscr{N}_\Gamma \in \mathscr{P}$: existence of a finite-partition PWLR Lyapunov
function for the network family $\mathscr{N}_\Gamma$ (Section III.B, L365). -/
def InPWLRClass {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) : Prop :=
  ∃ (p halfM : ℕ) (Part : OrderedConicPartition (Fin p) R (Fin halfM))
    (C : Matrix (Fin halfM) R ℝ) (Vtilde : (R → ℝ) → ℝ),
    IsPWLRLyapunovForFamily N Part C Vtilde

lemma inPWLRClass_def {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    (N : ReactionNetwork S R) :
    InPWLRClass N ↔
      ∃ (p halfM : ℕ) (Part : OrderedConicPartition (Fin p) R (Fin halfM))
        (C : Matrix (Fin halfM) R ℝ) (Vtilde : (R → ℝ) → ℝ),
        IsPWLRLyapunovForFamily N Part C Vtilde := by rfl

/-- **LaSalle's condition** at $x_0$ (`Definition \ref{def.lasalle}`, L367--368): every CRN
trajectory $\tilde{x}(t)$ remaining in $\ker \dot{V} \cap \mathscr{C}_{x_0}$ for all $t \ge 0$
lies in $E_{x_0}$ for all $t \ge 0$. -/
def SatisfiesLaSalleOn {S R : Type*} [Fintype R]
    (N : ReactionNetwork S R) (Vdot : (S → ℝ) → ℝ)
    (R_rate : (S → ℝ) → (R → ℝ)) (x₀ : S → ℝ) : Prop :=
  ∀ xtilde : ℝ → S → ℝ, N.IsCRNSolution R_rate xtilde →
    (∀ t ≥ 0, Vdot (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) →
    ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀

lemma satisfiesLaSalleOn_def {S R : Type*} [Fintype R]
    (N : ReactionNetwork S R) (Vdot : (S → ℝ) → ℝ)
    (R_rate : (S → ℝ) → (R → ℝ)) (x₀ : S → ℝ) :
    SatisfiesLaSalleOn N Vdot R_rate x₀ ↔
      ∀ xtilde : ℝ → S → ℝ, N.IsCRNSolution R_rate xtilde →
        (∀ t ≥ 0, Vdot (xtilde t) = 0 ∧ xtilde t ∈ N.stoichClass x₀) →
        ∀ t ≥ 0, xtilde t ∈ N.equilibriumSet R_rate x₀ := by rfl

/-- Set-wise Lyapunov stability of $E_{x_0}$ relative to $\mathscr{C}_{x_0}$
(`Theorem \ref{th.lyap}(1)`). -/
def IsSetLyapunovStable {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x₀ : S → ℝ) : Prop :=
  (N.equilibriumSet R_rate x₀).Nonempty ∧
    ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
      y 0 ∈ N.stoichClass x₀ →
      Metric.infDist (y 0) (N.equilibriumSet R_rate x₀) < δ →
      ∀ t ≥ 0, Metric.infDist (y t) (N.equilibriumSet R_rate x₀) < ε

lemma isSetLyapunovStable_def {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x₀ : S → ℝ) :
    IsSetLyapunovStable N R_rate x₀ ↔
      (N.equilibriumSet R_rate x₀).Nonempty ∧
        ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
          y 0 ∈ N.stoichClass x₀ →
          Metric.infDist (y 0) (N.equilibriumSet R_rate x₀) < δ →
          ∀ t ≥ 0, Metric.infDist (y t) (N.equilibriumSet R_rate x₀) < ε := by rfl

/-- An equilibrium $x^* \in E_{x_0}$ is isolated relative to $\mathscr{C}_{x_0}$ if some open ball
around $x^*$ meets $E_{x_0}$ only at $x^*$. -/
def IsIsolatedEquilibrium {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x₀ xStar : S → ℝ) : Prop :=
  xStar ∈ N.equilibriumSet R_rate x₀ ∧
    ∃ r > 0, ∀ y ∈ N.equilibriumSet R_rate x₀, dist y xStar < r → y = xStar

lemma isIsolatedEquilibrium_def {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x₀ xStar : S → ℝ) :
    IsIsolatedEquilibrium N R_rate x₀ xStar ↔
      xStar ∈ N.equilibriumSet R_rate x₀ ∧
        ∃ r > 0, ∀ y ∈ N.equilibriumSet R_rate x₀, dist y xStar < r → y = xStar := by rfl

/-- Pointwise Lyapunov stability of $x^* \in E_{x_0}$ relative to $\mathscr{C}_{x_0}$. -/
def IsPointLyapunovStable {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x₀ xStar : S → ℝ) : Prop :=
  xStar ∈ N.equilibriumSet R_rate x₀ ∧
    ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
      y 0 ∈ N.stoichClass x₀ → dist (y 0) xStar < δ →
      ∀ t ≥ 0, dist (y t) xStar < ε

lemma isPointLyapunovStable_def {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x₀ xStar : S → ℝ) :
    IsPointLyapunovStable N R_rate x₀ xStar ↔
      xStar ∈ N.equilibriumSet R_rate x₀ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
          y 0 ∈ N.stoichClass x₀ → dist (y 0) xStar < δ →
          ∀ t ≥ 0, dist (y t) xStar < ε := by rfl

/-- Local asymptotic stability of $x^* \in E_{x_0}$ relative to $\mathscr{C}_{x_0}$
(`Theorem \ref{th.lyap}(2)`). -/
def IsAsymptoticallyStable {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x₀ xStar : S → ℝ) : Prop :=
  IsPointLyapunovStable N R_rate x₀ xStar ∧
    ∃ δ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
      y 0 ∈ N.stoichClass x₀ → dist (y 0) xStar < δ →
      Tendsto y atTop (𝓝 xStar)

lemma isAsymptoticallyStable_def {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ)) (x₀ xStar : S → ℝ) :
    IsAsymptoticallyStable N R_rate x₀ xStar ↔
      IsPointLyapunovStable N R_rate x₀ xStar ∧
        ∃ δ > 0, ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
          y 0 ∈ N.stoichClass x₀ → dist (y 0) xStar < δ →
          Tendsto y atTop (𝓝 xStar) := by rfl

/-- Global asymptotic stability of $x^* \in E_{x_0}$ relative to a subset $D \subseteq
\mathscr{C}_{x_0}$ (`Corollary \ref{cor1}`, L393, L985). -/
def IsGloballyAsymptoticallyStableOn {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ))
    (D : Set (S → ℝ)) (x₀ xStar : S → ℝ) : Prop :=
  IsPointLyapunovStable N R_rate x₀ xStar ∧
    ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
      y 0 ∈ D → Tendsto y atTop (𝓝 xStar)

lemma isGloballyAsymptoticallyStableOn_def {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (R_rate : (S → ℝ) → (R → ℝ))
    (D : Set (S → ℝ)) (x₀ xStar : S → ℝ) :
    IsGloballyAsymptoticallyStableOn N R_rate D x₀ xStar ↔
      IsPointLyapunovStable N R_rate x₀ xStar ∧
        ∀ y : ℝ → S → ℝ, N.IsCRNSolution R_rate y →
          y 0 ∈ D → Tendsto y atTop (𝓝 xStar) := by rfl

/-! ## Shared Reactant-Support Sign Notation and Convex Checking Conditions (Sections III.C--D) -/

/-- Reactant species set $I_k = \{i \in S \mid \exists j \in \mathrm{supp}(c), \alpha_{ij} > 0\}$
associated with a coefficient vector $c \in \mathbb{R}^R$ (`\eqref{415}`, L415). -/
def activeReactantSpecies {S R : Type*} (N : ReactionNetwork S R) (c : R → ℝ) : Set S :=
  {i | ∃ j ∈ vecSupport c, 0 < N.alpha i j}

@[simp]
lemma mem_activeReactantSpecies_iff {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ} {i : S} :
    i ∈ activeReactantSpecies N c ↔ ∃ j, c j ≠ 0 ∧ 0 < N.alpha i j := by
  simp [activeReactantSpecies]

/-- Active reactant-reaction set $J_{ki} = \{j \in \mathrm{supp}(c) \mid \alpha_{ij} > 0\}$
(Section III.C, L417). -/
def activeReactantReactions {S R : Type*} (N : ReactionNetwork S R) (c : R → ℝ) (i : S) : Set R :=
  {j | c j ≠ 0 ∧ 0 < N.alpha i j}

@[simp]
lemma mem_activeReactantReactions_iff {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    {i : S} {j : R} :
    j ∈ activeReactantReactions N c i ↔ c j ≠ 0 ∧ 0 < N.alpha i j := by rfl

/-- Sign-consistency $\mathrm{sgn}(c_{j_1}) \mathrm{sgn}(c_{j_2}) \ge 0$ across $J_{ki}$ for all
$i \in I_k$ (condition **C4(a)** / **C4$'$(a)**, L430, L458). -/
def HasConsistentReactantSigns {S R : Type*} (N : ReactionNetwork S R) (c : R → ℝ) : Prop :=
  ∀ i ∈ activeReactantSpecies N c,
    ∀ j₁ ∈ activeReactantReactions N c i,
    ∀ j₂ ∈ activeReactantReactions N c i,
      0 ≤ realSign (c j₁) * realSign (c j₂)

lemma hasConsistentReactantSigns_def {S R : Type*} (N : ReactionNetwork S R) (c : R → ℝ) :
    HasConsistentReactantSigns N c ↔
      ∀ i ∈ activeReactantSpecies N c,
        ∀ j₁ ∈ activeReactantReactions N c i,
        ∀ j₂ ∈ activeReactantReactions N c i,
          0 ≤ realSign (c j₁) * realSign (c j₂) := by rfl

/-- Common reactant sign $\nu_{ki} \in \{-1, 0, 1\}$ of $c$ on $J_{ki}$ (L430, L458, L627), equal
to $0$ when $i \notin I_k$. -/
noncomputable def commonReactantSign {S R : Type*} (N : ReactionNetwork S R)
    (c : R → ℝ) (i : S) : ℝ :=
  by
    classical
    exact if ∃ j ∈ activeReactantReactions N c i, 0 < c j then 1
      else if ∃ j ∈ activeReactantReactions N c i, c j < 0 then -1
      else 0

lemma commonReactantSign_eq_realSign {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (hcons : HasConsistentReactantSigns N c) {i : S} {j : R}
    (hj : j ∈ activeReactantReactions N c i) :
    commonReactantSign N c i = realSign (c j) := by
  classical
  have hi : i ∈ activeReactantSpecies N c :=
    mem_activeReactantSpecies_iff.mpr ⟨j, hj.1, hj.2⟩
  dsimp only [commonReactantSign]
  rcases lt_trichotomy 0 (c j) with hpos | heq | hneg
  · have hex : ∃ j' ∈ activeReactantReactions N c i, 0 < c j' := ⟨j, hj, hpos⟩
    split_ifs
    exact (realSign_of_pos hpos).symm
  · exact absurd heq.symm hj.1
  · have hno_pos : ¬ ∃ j' ∈ activeReactantReactions N c i, 0 < c j' := by
      rintro ⟨j', hj', hpos'⟩
      have hmul := hcons i hi j' hj' j hj
      rw [realSign_of_pos hpos', realSign_of_neg hneg] at hmul
      linarith
    have hex_neg : ∃ j' ∈ activeReactantReactions N c i, c j' < 0 := ⟨j, hj, hneg⟩
    split_ifs
    exact (realSign_of_neg hneg).symm

lemma commonReactantSign_of_not_mem {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ} {i : S}
    (hi : i ∉ activeReactantSpecies N c) :
    commonReactantSign N c i = 0 := by
  classical
  dsimp only [commonReactantSign]
  split_ifs with h1 h2
  · obtain ⟨j, hj, -⟩ := h1
    exact absurd (mem_activeReactantSpecies_iff.mpr ⟨j, hj.1, hj.2⟩) hi
  · obtain ⟨j, hj, -⟩ := h2
    exact absurd (mem_activeReactantSpecies_iff.mpr ⟨j, hj.1, hj.2⟩) hi
  · rfl

/-- **Condition C2 / C2$'$** (Positive-Definiteness kernel condition, L426, L454):
$\ker C = \ker \Gamma$. -/
def SatisfiesC2 {S R K : Type*} [Fintype R]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) : Prop :=
  ∀ r : R → ℝ, C *ᵥ r = 0 ↔ N.stoichMatrix *ᵥ r = 0

lemma satisfiesC2_def {S R K : Type*} [Fintype R]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) :
    SatisfiesC2 N C ↔ ∀ r : R → ℝ, C *ᵥ r = 0 ↔ N.stoichMatrix *ᵥ r = 0 := by rfl

/-- **Condition C4$'$** (Convex PWLR Nonincreasingness, `Theorem \ref{th.checkcvx}`, L456--464):
sign consistency **C4$'$(a)** together with nonnegative conic combination **C4$'$(b)**
(`-\nu_{ki} \gamma_i = \sum_{\ell} \lambda_\ell^{(ki)} (c_k - c_\ell)`). -/
def SatisfiesC4Prime {S R K : Type*} [Fintype K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) : Prop :=
  (∀ k : K, HasConsistentReactantSigns N (C k)) ∧
    ∀ (k : K) (i : S), i ∈ activeReactantSpecies N (C k) →
      ∃ lam : K ⊕ K → ℝ, (∀ ℓ, 0 ≤ lam ℓ) ∧
        (-commonReactantSign N (C k) i) • N.stoichMatrix i =
          ∑ ℓ : K ⊕ K, lam ℓ • (C k - fullCoeff C ℓ)

lemma satisfiesC4Prime_def {S R K : Type*} [Fintype K]
    (N : ReactionNetwork S R) (C : Matrix K R ℝ) :
    SatisfiesC4Prime N C ↔
      (∀ k : K, HasConsistentReactantSigns N (C k)) ∧
        ∀ (k : K) (i : S), i ∈ activeReactantSpecies N (C k) →
          ∃ lam : K ⊕ K → ℝ, (∀ ℓ, 0 ≤ lam ℓ) ∧
            (-commonReactantSign N (C k) i) • N.stoichMatrix i =
              ∑ ℓ : K ⊕ K, lam ℓ • (C k - fullCoeff C ℓ) := by rfl

end Papers.arxiv_1407_0662
