module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Ryszard Deszcz, Marian
   Hotloś, Jan Jełowicki, Haradhan Kundu, "On pseudosymmetric manifolds", arXiv:1405.2181v1,
   https://arxiv.org/abs/1405.2181, DOI: https://doi.org/10.5486/PMD.2015.7057. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2181.CurvatureTensors
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed

/-!
# Symmetry, Pseudosymmetry, Roter, and Torseforming Predicates (`arXiv:1405.2181v1`)

Re-exports `AlgebraicActions` and `CurvatureTensors`, and defines all geometric symmetry,
weak-symmetry, Chaki pseudosymmetry, Deszcz / Ricci-generalized pseudosymmetry, recurrent
curvature form `(B1)-(B4)`, Roter / generalized Roter, Walker identity, and torseforming
vector-field predicates on `ContMDiffNondegenerateMetric` and `CovForm`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap Manifold
open LinearMap.BilinForm (kulkarniNomizu)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace Papers.arxiv_1405_2181

section SymmetryPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Locus `U_T = { x ∈ M | Q(g, T)_x ≠ 0 }`. -/
def DeszczLocus (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) : Set M :=
  { x : M | ∃ X Y : TangentSpace I x, tachibanaML (g x).toBilinForm (T x) X Y ≠ 0 }

@[simp]
theorem mem_deszczLocus_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) (x : M) :
    x ∈ DeszczLocus g T ↔
      ∃ X Y : TangentSpace I x, tachibanaML (g x).toBilinForm (T x) X Y ≠ 0 := Iff.rfl

section WithFinDim

variable [FiniteDimensional ℝ E]

/-- Covariant derivative `(∇_X T)` evaluated at `(x : M)` on `w : Fin (p + 1) → T_x M`,
using `covFormConnOfCov I M cov p`. -/
def covDeriv0k (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M)
    (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x) : ℝ :=
  evalCov I M p (covFormConnOfCov I M cov p T x X) w

theorem covDeriv0k_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M)
    (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x) :
    covDeriv0k cov p T x X w = evalCov I M p (covFormConnOfCov I M cov p T x X) w := by rfl

section CovOnly

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Locus `U_L = { x ∈ M | ∇T_x ≠ 0 }` for a `(0, p + 1)` tensor. -/
def NonParallelLocus (p : ℕ) (T : Π x : M, CovForm I M p x) : Set M :=
  { x : M | ∃ X : TangentSpace I x, ∃ w : Fin (p + 1) → TangentSpace I x,
    covDeriv0k cov p T x X w ≠ 0 }

theorem mem_nonParallelLocus_iff (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) :
    x ∈ NonParallelLocus cov p T ↔
      ∃ X : TangentSpace I x, ∃ w : Fin (p + 1) → TangentSpace I x,
        covDeriv0k cov p T x X w ≠ 0 := Iff.rfl

/-- Locus `U_J = { x ∈ M | ∀ ξ, ∇T_x - ξ ⊗ T_x ≠ 0 }` for a `(0, p + 1)` tensor. -/
def WeakSymLocus (p : ℕ) (T : Π x : M, CovForm I M p x) : Set M :=
  { x : M | ∀ ξ : TangentSpace I x →ₗ[ℝ] ℝ, ∃ X : TangentSpace I x,
    ∃ w : Fin (p + 1) → TangentSpace I x,
      covDeriv0k cov p T x X w ≠ ξ X * evalCov I M p (T x) w }

theorem mem_weakSymLocus_iff (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) :
    x ∈ WeakSymLocus cov p T ↔
      ∀ ξ : TangentSpace I x →ₗ[ℝ] ℝ, ∃ X : TangentSpace I x,
        ∃ w : Fin (p + 1) → TangentSpace I x,
          covDeriv0k cov p T x X w ≠ ξ X * evalCov I M p (T x) w := Iff.rfl

/-- Pointwise Tamássy–Binh weakly `T`-symmetric equation for a `(0, 4)` tensor (`eq. wsntb`). -/
def IsWeaklyTSymmetric04At (T : Π x : M, CovForm I M 3 x)
    (α β bβ γ bγ : SmoothForm I M ℝ 1) (x : M) : Prop :=
  ∀ (X X₁ X₂ X₃ X₄ : TangentSpace I x),
    covDeriv0k cov 3 T x X ![X₁, X₂, X₃, X₄] =
      evalOneForm α x X * evalCov I M 3 (T x) ![X₁, X₂, X₃, X₄] +
      evalOneForm β x X₁ * evalCov I M 3 (T x) ![X, X₂, X₃, X₄] +
      evalOneForm bβ x X₂ * evalCov I M 3 (T x) ![X₁, X, X₃, X₄] +
      evalOneForm γ x X₃ * evalCov I M 3 (T x) ![X₁, X₂, X, X₄] +
      evalOneForm bγ x X₄ * evalCov I M 3 (T x) ![X₁, X₂, X₃, X]

theorem isWeaklyTSymmetric04At_iff (T : Π x : M, CovForm I M 3 x)
    (α β bβ γ bγ : SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyTSymmetric04At cov T α β bβ γ bγ x ↔
      ∀ (X X₁ X₂ X₃ X₄ : TangentSpace I x),
        covDeriv0k cov 3 T x X ![X₁, X₂, X₃, X₄] =
          evalOneForm α x X * evalCov I M 3 (T x) ![X₁, X₂, X₃, X₄] +
          evalOneForm β x X₁ * evalCov I M 3 (T x) ![X, X₂, X₃, X₄] +
          evalOneForm bβ x X₂ * evalCov I M 3 (T x) ![X₁, X, X₃, X₄] +
          evalOneForm γ x X₃ * evalCov I M 3 (T x) ![X₁, X₂, X, X₄] +
          evalOneForm bγ x X₄ * evalCov I M 3 (T x) ![X₁, X₂, X₃, X] := Iff.rfl

/-- Weakly `T`-symmetric manifold (`eq. wsntb` on `U_J`). -/
def IsWeaklyTSymmetric04 (T : Π x : M, CovForm I M 3 x) : Prop :=
  ∃ α β bβ γ bγ : SmoothForm I M ℝ 1,
    ∀ x ∈ WeakSymLocus cov 3 T, IsWeaklyTSymmetric04At cov T α β bβ γ bγ x

theorem isWeaklyTSymmetric04_iff (T : Π x : M, CovForm I M 3 x) :
    IsWeaklyTSymmetric04 cov T ↔
      ∃ α β bβ γ bγ : SmoothForm I M ℝ 1,
        ∀ x ∈ WeakSymLocus cov 3 T, IsWeaklyTSymmetric04At cov T α β bβ γ bγ x := Iff.rfl

/-- Pointwise Tamássy–Binh weakly `Z`-symmetric equation for a `(0, 2)` tensor (`eq. wrsntb`). -/
def IsWeaklyZSymmetricAt (Z : Π x : M, CovForm I M 1 x)
    (δ η lmd : SmoothForm I M ℝ 1) (x : M) : Prop :=
  ∀ (X X₁ X₂ : TangentSpace I x),
    covDeriv0k cov 1 Z x X ![X₁, X₂] =
      evalOneForm δ x X * evalCov I M 1 (Z x) ![X₁, X₂] +
      evalOneForm η x X₁ * evalCov I M 1 (Z x) ![X, X₂] +
      evalOneForm lmd x X₂ * evalCov I M 1 (Z x) ![X₁, X]

theorem isWeaklyZSymmetricAt_iff (Z : Π x : M, CovForm I M 1 x)
    (δ η lmd : SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyZSymmetricAt cov Z δ η lmd x ↔
      ∀ (X X₁ X₂ : TangentSpace I x),
        covDeriv0k cov 1 Z x X ![X₁, X₂] =
          evalOneForm δ x X * evalCov I M 1 (Z x) ![X₁, X₂] +
          evalOneForm η x X₁ * evalCov I M 1 (Z x) ![X, X₂] +
          evalOneForm lmd x X₂ * evalCov I M 1 (Z x) ![X₁, X] := Iff.rfl

/-- Weakly `Z`-symmetric manifold (`eq. wrsntb` on `U_Q`). -/
def IsWeaklyZSymmetric (Z : Π x : M, CovForm I M 1 x) : Prop :=
  ∃ δ η lmd : SmoothForm I M ℝ 1,
    ∀ x ∈ WeakSymLocus cov 1 Z, IsWeaklyZSymmetricAt cov Z δ η lmd x

theorem isWeaklyZSymmetric_iff (Z : Π x : M, CovForm I M 1 x) :
    IsWeaklyZSymmetric cov Z ↔
      ∃ δ η lmd : SmoothForm I M ℝ 1,
        ∀ x ∈ WeakSymLocus cov 1 Z, IsWeaklyZSymmetricAt cov Z δ η lmd x := Iff.rfl

/-- Pointwise Chaki pseudo `Z`-symmetric equation (`eq. cprsn`). -/
def IsChakiPseudoZSymmetricAt (Z : Π x : M, CovForm I M 1 x)
    (ψ : SmoothForm I M ℝ 1) (x : M) : Prop :=
  IsWeaklyZSymmetricAt cov Z ((2 : ℝ) • ψ) ψ ψ x

theorem isChakiPseudoZSymmetricAt_iff (Z : Π x : M, CovForm I M 1 x)
    (ψ : SmoothForm I M ℝ 1) (x : M) :
    IsChakiPseudoZSymmetricAt cov Z ψ x ↔
      IsWeaklyZSymmetricAt cov Z ((2 : ℝ) • ψ) ψ ψ x := Iff.rfl

/-- Chaki pseudo `Z`-symmetric manifold (`eq. cprsn` on `U_F`). -/
def IsChakiPseudoZSymmetric (Z : Π x : M, CovForm I M 1 x) : Prop :=
  ∃ ψ : SmoothForm I M ℝ 1,
    ∀ x ∈ NonParallelLocus cov 1 Z, IsChakiPseudoZSymmetricAt cov Z ψ x

theorem isChakiPseudoZSymmetric_iff (Z : Π x : M, CovForm I M 1 x) :
    IsChakiPseudoZSymmetric cov Z ↔
      ∃ ψ : SmoothForm I M ℝ 1,
        ∀ x ∈ NonParallelLocus cov 1 Z, IsChakiPseudoZSymmetricAt cov Z ψ x := Iff.rfl

/-- Pointwise `Z`-recurrent equation (`eq. rkn`). -/
def IsZRecurrentAt (Z : Π x : M, CovForm I M 1 x)
    (piForm : SmoothForm I M ℝ 1) (x : M) : Prop :=
  IsWeaklyZSymmetricAt cov Z piForm 0 0 x

theorem isZRecurrentAt_iff (Z : Π x : M, CovForm I M 1 x)
    (piForm : SmoothForm I M ℝ 1) (x : M) :
    IsZRecurrentAt cov Z piForm x ↔ IsWeaklyZSymmetricAt cov Z piForm 0 0 x := Iff.rfl

/-- `Z`-recurrent manifold (`eq. rkn` on `U_F`). -/
def IsZRecurrent (Z : Π x : M, CovForm I M 1 x) : Prop :=
  ∃ piForm : SmoothForm I M ℝ 1,
    ∀ x ∈ NonParallelLocus cov 1 Z, IsZRecurrentAt cov Z piForm x

theorem isZRecurrent_iff (Z : Π x : M, CovForm I M 1 x) :
    IsZRecurrent cov Z ↔
      ∃ piForm : SmoothForm I M ℝ 1,
        ∀ x ∈ NonParallelLocus cov 1 Z, IsZRecurrentAt cov Z piForm x := Iff.rfl

/-- Weakly `T`-symmetric of Type I at `x` (Equation (3.3)). -/
def IsWeaklyTSymmetricIAt (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : Equiv.Perm (Fin (p + 2)) → SmoothForm I M ℝ 1) (x : M) : Prop :=
  ∀ X : Fin (p + 2) → TangentSpace I x,
    covDeriv0k cov p T x (X 0) (Fin.tail X) =
      ∑ σ : Equiv.Perm (Fin (p + 2)),
        evalOneForm (α σ) x (X (σ 0)) *
          evalCov I M p (T x) (fun i ↦ X (σ i.succ))

theorem isWeaklyTSymmetricIAt_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : Equiv.Perm (Fin (p + 2)) → SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyTSymmetricIAt cov p T α x ↔
      ∀ X : Fin (p + 2) → TangentSpace I x,
        covDeriv0k cov p T x (X 0) (Fin.tail X) =
          ∑ σ : Equiv.Perm (Fin (p + 2)),
            evalOneForm (α σ) x (X (σ 0)) *
              evalCov I M p (T x) (fun i ↦ X (σ i.succ)) := Iff.rfl

/-- Weakly `T`-symmetric of Type II at `x` (Equation (3.4)). -/
def IsWeaklyTSymmetricIIAt (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : SmoothForm I M ℝ 1) (piForms : Fin (p + 1) → SmoothForm I M ℝ 1) (x : M) : Prop :=
  ∀ (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x),
    covDeriv0k cov p T x X w =
      evalOneForm α x X * evalCov I M p (T x) w +
      ∑ i : Fin (p + 1),
        evalOneForm (piForms i) x (w i) * evalCov I M p (T x) (Function.update w i X)

theorem isWeaklyTSymmetricIIAt_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : SmoothForm I M ℝ 1) (piForms : Fin (p + 1) → SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyTSymmetricIIAt cov p T α piForms x ↔
      ∀ (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x),
        covDeriv0k cov p T x X w =
          evalOneForm α x X * evalCov I M p (T x) w +
          ∑ i : Fin (p + 1),
            evalOneForm (piForms i) x (w i) * evalCov I M p (T x) (Function.update w i X) :=
  Iff.rfl

/-- Weakly `T`-symmetric of Type III at `x` (Equation (3.5)): `∇_X T = α ⊗ T - piForm_X · T`. -/
def IsWeaklyTSymmetricIIIAt (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α piForm : SmoothForm I M ℝ 1) (x : M) : Prop :=
  ∀ (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x),
    covDeriv0k cov p T x X w =
      evalOneForm α x X * evalCov I M p (T x) w -
      covectorActML (oneFormToCovForm piForm x).toLinearMap X (toMultilinear I M p (T x)) w

theorem isWeaklyTSymmetricIIIAt_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α piForm : SmoothForm I M ℝ 1) (x : M) :
    IsWeaklyTSymmetricIIIAt cov p T α piForm x ↔
      ∀ (X : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x),
        covDeriv0k cov p T x X w =
          evalOneForm α x X * evalCov I M p (T x) w -
          covectorActML (oneFormToCovForm piForm x).toLinearMap X
            (toMultilinear I M p (T x)) w := Iff.rfl

/-- Weakly `T`-symmetric manifold of Type III (Equation (3.5) on `U_J`). -/
def IsWeaklyTSymmetricIII (p : ℕ) (T : Π x : M, CovForm I M p x) : Prop :=
  ∃ α piForm : SmoothForm I M ℝ 1,
    ∀ x ∈ WeakSymLocus cov p T, IsWeaklyTSymmetricIIIAt cov p T α piForm x

theorem isWeaklyTSymmetricIII_iff (p : ℕ) (T : Π x : M, CovForm I M p x) :
    IsWeaklyTSymmetricIII cov p T ↔
      ∃ α piForm : SmoothForm I M ℝ 1,
        ∀ x ∈ WeakSymLocus cov p T, IsWeaklyTSymmetricIIIAt cov p T α piForm x := Iff.rfl

/-- Chaki `T`-pseudosymmetric at `x` (Equation (3.6)): `α = 2 • φ, π = φ`. -/
def IsChakiPseudosymmetricAt (p : ℕ) (T : Π x : M, CovForm I M p x)
    (φ : SmoothForm I M ℝ 1) (x : M) : Prop :=
  IsWeaklyTSymmetricIIIAt cov p T ((2 : ℝ) • φ) φ x

theorem isChakiPseudosymmetricAt_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (φ : SmoothForm I M ℝ 1) (x : M) :
    IsChakiPseudosymmetricAt cov p T φ x ↔
      IsWeaklyTSymmetricIIIAt cov p T ((2 : ℝ) • φ) φ x := Iff.rfl

/-- Chaki `T`-pseudosymmetric on `U_L` (Equations (2.3) and (3.6)). -/
def IsChakiPseudosymmetric (p : ℕ) (T : Π x : M, CovForm I M p x) : Prop :=
  ∃ φ : SmoothForm I M ℝ 1, ∀ x ∈ NonParallelLocus cov p T, IsChakiPseudosymmetricAt cov p T φ x

theorem isChakiPseudosymmetric_iff (p : ℕ) (T : Π x : M, CovForm I M p x) :
    IsChakiPseudosymmetric cov p T ↔
      ∃ φ : SmoothForm I M ℝ 1,
        ∀ x ∈ NonParallelLocus cov p T, IsChakiPseudosymmetricAt cov p T φ x := Iff.rfl

/-- `T`-recurrent at `x` (`∇_X T = α(X) T`; `main.tex` L415 had typo `2 α ⊗ T`). -/
def IsTRecurrentAt (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : SmoothForm I M ℝ 1) (x : M) : Prop :=
  IsWeaklyTSymmetricIIIAt cov p T α 0 x

theorem isTRecurrentAt_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : SmoothForm I M ℝ 1) (x : M) :
    IsTRecurrentAt cov p T α x ↔ IsWeaklyTSymmetricIIIAt cov p T α 0 x := Iff.rfl

/-- Global weakly `T`-symmetric of Type I with explicit `1`-forms (Equation (3.3)). -/
def IsWeaklyTSymmetricIWith (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : Equiv.Perm (Fin (p + 2)) → SmoothForm I M ℝ 1) : Prop :=
  ∀ x : M, IsWeaklyTSymmetricIAt cov p T α x

theorem isWeaklyTSymmetricIWith_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : Equiv.Perm (Fin (p + 2)) → SmoothForm I M ℝ 1) :
    IsWeaklyTSymmetricIWith cov p T α ↔ ∀ x : M, IsWeaklyTSymmetricIAt cov p T α x := Iff.rfl

/-- Global weakly `T`-symmetric of Type II with explicit `1`-forms (Equation (3.4)). -/
def IsWeaklyTSymmetricIIWith (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : SmoothForm I M ℝ 1) (piForms : Fin (p + 1) → SmoothForm I M ℝ 1) : Prop :=
  ∀ x : M, IsWeaklyTSymmetricIIAt cov p T α piForms x

theorem isWeaklyTSymmetricIIWith_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α : SmoothForm I M ℝ 1) (piForms : Fin (p + 1) → SmoothForm I M ℝ 1) :
    IsWeaklyTSymmetricIIWith cov p T α piForms ↔
      ∀ x : M, IsWeaklyTSymmetricIIAt cov p T α piForms x := Iff.rfl

/-- Global weakly `T`-symmetric of Type III with explicit `1`-forms `α, π` (Equation (3.5)). -/
def IsWeaklyTSymmetricIIIWith (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α piForm : SmoothForm I M ℝ 1) : Prop :=
  ∀ x : M, IsWeaklyTSymmetricIIIAt cov p T α piForm x

theorem isWeaklyTSymmetricIIIWith_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (α piForm : SmoothForm I M ℝ 1) :
    IsWeaklyTSymmetricIIIWith cov p T α piForm ↔
      ∀ x : M, IsWeaklyTSymmetricIIIAt cov p T α piForm x := Iff.rfl

/-- Global Chaki `T`-pseudosymmetric with explicit `1`-form `φ` (Equation (3.6)). -/
def IsChakiPseudosymmetricWith (p : ℕ) (T : Π x : M, CovForm I M p x)
    (φ : SmoothForm I M ℝ 1) : Prop :=
  ∀ x : M, IsChakiPseudosymmetricAt cov p T φ x

theorem isChakiPseudosymmetricWith_iff (p : ℕ) (T : Π x : M, CovForm I M p x)
    (φ : SmoothForm I M ℝ 1) :
    IsChakiPseudosymmetricWith cov p T φ ↔ ∀ x : M, IsChakiPseudosymmetricAt cov p T φ x :=
  Iff.rfl

/-- Codazzi-type `(0, 2)`-tensor predicate: `(∇_X Z)(Y, W) = (∇_Y Z)(X, W)`. -/
def IsCodazzi02 (Z : Π x : M, CovForm I M 1 x) : Prop :=
  ∀ (x : M) (X Y W : TangentSpace I x),
    covDeriv0k cov 1 Z x X ![Y, W] = covDeriv0k cov 1 Z x Y ![X, W]

theorem isCodazzi02_iff (Z : Π x : M, CovForm I M 1 x) :
    IsCodazzi02 cov Z ↔
      ∀ (x : M) (X Y W : TangentSpace I x),
        covDeriv0k cov 1 Z x X ![Y, W] = covDeriv0k cov 1 Z x Y ![X, W] := Iff.rfl

/-- Cyclic-parallel `(0, 2)`-tensor predicate:
`(∇_X Z)(Y, W) + (∇_Y Z)(W, X) + (∇_W Z)(X, Y) = 0`. -/
def IsCyclicParallel02 (Z : Π x : M, CovForm I M 1 x) : Prop :=
  ∀ (x : M) (X Y W : TangentSpace I x),
    covDeriv0k cov 1 Z x X ![Y, W] + covDeriv0k cov 1 Z x Y ![W, X] +
      covDeriv0k cov 1 Z x W ![X, Y] = 0

theorem isCyclicParallel02_iff (Z : Π x : M, CovForm I M 1 x) :
    IsCyclicParallel02 cov Z ↔
      ∀ (x : M) (X Y W : TangentSpace I x),
        covDeriv0k cov 1 Z x X ![Y, W] + covDeriv0k cov 1 Z x Y ![W, X] +
          covDeriv0k cov 1 Z x W ![X, Y] = 0 := Iff.rfl

/-- `T`-recurrent on `U_L`. -/
def IsTRecurrent (p : ℕ) (T : Π x : M, CovForm I M p x) : Prop :=
  ∃ α : SmoothForm I M ℝ 1, ∀ x ∈ NonParallelLocus cov p T, IsTRecurrentAt cov p T α x

theorem isTRecurrent_iff (p : ℕ) (T : Π x : M, CovForm I M p x) :
    IsTRecurrent cov p T ↔
      ∃ α : SmoothForm I M ℝ 1,
        ∀ x ∈ NonParallelLocus cov p T, IsTRecurrentAt cov p T α x := Iff.rfl

/-- Condition `(B1)` (`eq. b1`): cyclic sum of `∇T` over the first three slots vanishes. -/
def CondB1 (T : Π x : M, CovForm I M 3 x) : Prop :=
  ∀ (x : M) (h i j k l : TangentSpace I x),
    covDeriv0k cov 3 T x h ![i, j, k, l] +
    covDeriv0k cov 3 T x i ![j, h, k, l] +
    covDeriv0k cov 3 T x j ![h, i, k, l] = 0

theorem condB1_iff (T : Π x : M, CovForm I M 3 x) :
    CondB1 cov T ↔
      ∀ (x : M) (h i j k l : TangentSpace I x),
        covDeriv0k cov 3 T x h ![i, j, k, l] +
        covDeriv0k cov 3 T x i ![j, h, k, l] +
        covDeriv0k cov 3 T x j ![h, i, k, l] = 0 := Iff.rfl

/-- Proper generalized curvature tensor predicate (`main.tex` L133): generalized curvature tensor
whose covariant derivative satisfies the second Bianchi identity `(B1)`. -/
def IsProperGenCurvTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) : Prop :=
  IsGenCurvTensor g B ∧ CondB1 cov (fun x ↦ mlToCovForm 3 (lower13 g B x))

theorem isProperGenCurvTensor_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    IsProperGenCurvTensor cov g B ↔
      IsGenCurvTensor g B ∧ CondB1 cov (fun x ↦ mlToCovForm 3 (lower13 g B x)) := Iff.rfl

/-- Condition `(B3)` (`eq. b3`): recurrent curvature `2`-form condition on `(0, 4)` tensor `T`. -/
def CondB3 (T : Π x : M, CovForm I M 3 x) (α : SmoothForm I M ℝ 1) : Prop :=
  ∀ (x : M) (h i j k l : TangentSpace I x),
    covDeriv0k cov 3 T x h ![i, j, k, l] +
    covDeriv0k cov 3 T x i ![j, h, k, l] +
    covDeriv0k cov 3 T x j ![h, i, k, l] =
    evalOneForm α x h * evalCov I M 3 (T x) ![i, j, k, l] +
    evalOneForm α x i * evalCov I M 3 (T x) ![j, h, k, l] +
    evalOneForm α x j * evalCov I M 3 (T x) ![h, i, k, l]

theorem condB3_iff (T : Π x : M, CovForm I M 3 x) (α : SmoothForm I M ℝ 1) :
    CondB3 cov T α ↔
      ∀ (x : M) (h i j k l : TangentSpace I x),
        covDeriv0k cov 3 T x h ![i, j, k, l] +
        covDeriv0k cov 3 T x i ![j, h, k, l] +
        covDeriv0k cov 3 T x j ![h, i, k, l] =
        evalOneForm α x h * evalCov I M 3 (T x) ![i, j, k, l] +
        evalOneForm α x i * evalCov I M 3 (T x) ![j, h, k, l] +
        evalOneForm α x j * evalCov I M 3 (T x) ![h, i, k, l] := Iff.rfl

/-- Condition `(B4)` (`eq. b4`): recurrent `1`-form condition on `(0, 2)` tensor `Z`. -/
def CondB4 (Z : Π x : M, CovForm I M 1 x) (α : SmoothForm I M ℝ 1) : Prop :=
  ∀ (x : M) (i k l : TangentSpace I x),
    covDeriv0k cov 1 Z x i ![k, l] - covDeriv0k cov 1 Z x k ![i, l] =
      evalOneForm α x i * evalCov I M 1 (Z x) ![k, l] -
      evalOneForm α x k * evalCov I M 1 (Z x) ![i, l]

theorem condB4_iff (Z : Π x : M, CovForm I M 1 x) (α : SmoothForm I M ℝ 1) :
    CondB4 cov Z α ↔
      ∀ (x : M) (i k l : TangentSpace I x),
        covDeriv0k cov 1 Z x i ![k, l] - covDeriv0k cov 1 Z x k ![i, l] =
          evalOneForm α x i * evalCov I M 1 (Z x) ![k, l] -
          evalOneForm α x k * evalCov I M 1 (Z x) ![i, l] := Iff.rfl

/-- Dual `1`-form torseforming condition: `(∇_X om)(Y) = a g(X, Y) + τ(X) om(Y)`. -/
def IsTorseFormingOneForm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (om : SmoothForm I M ℝ 1) (a : M → ℝ) (τ : SmoothForm I M ℝ 1) : Prop :=
  ∀ (x : M) (X Y : TangentSpace I x),
    covDeriv0k cov 0 (oneFormToCovForm om) x X ![Y] =
      a x * g x X Y + evalOneForm τ x X * evalOneForm om x Y

theorem isTorseFormingOneForm_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (om : SmoothForm I M ℝ 1) (a : M → ℝ) (τ : SmoothForm I M ℝ 1) :
    IsTorseFormingOneForm cov g om a τ ↔
      ∀ (x : M) (X Y : TangentSpace I x),
        covDeriv0k cov 0 (oneFormToCovForm om) x X ![Y] =
          a x * g x X Y + evalOneForm τ x X * evalOneForm om x Y := Iff.rfl

end CovOnly

/-- Condition `(B2)` (`eq. b2`): cyclic sum of `α ⊗ T` over the first three slots vanishes. -/
def CondB2 (T : Π x : M, CovForm I M 3 x) (α : SmoothForm I M ℝ 1) : Prop :=
  ∀ (x : M) (h i j k l : TangentSpace I x),
    evalOneForm α x h * evalCov I M 3 (T x) ![i, j, k, l] +
    evalOneForm α x i * evalCov I M 3 (T x) ![j, h, k, l] +
    evalOneForm α x j * evalCov I M 3 (T x) ![h, i, k, l] = 0

omit [FiniteDimensional ℝ E] in
theorem condB2_iff (T : Π x : M, CovForm I M 3 x) (α : SmoothForm I M ℝ 1) :
    CondB2 T α ↔
      ∀ (x : M) (h i j k l : TangentSpace I x),
        evalOneForm α x h * evalCov I M 3 (T x) ![i, j, k, l] +
        evalOneForm α x i * evalCov I M 3 (T x) ![j, h, k, l] +
        evalOneForm α x j * evalCov I M 3 (T x) ![h, i, k, l] = 0 := Iff.rfl

section WithT2

variable [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- `T`-semisymmetry: `R · T = 0` everywhere on `M`. -/
def IsTSemisymmetric {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) : Prop :=
  ∀ (x : M) (X Y : TangentSpace I x), curvatureActML (paperRiemann cov x) (T x) X Y = 0

theorem isTSemisymmetric_iff {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) :
    IsTSemisymmetric cov T ↔
      ∀ (x : M) (X Y : TangentSpace I x),
        curvatureActML (paperRiemann cov x) (T x) X Y = 0 := Iff.rfl

/-- Deszcz `T`-pseudosymmetry with explicit function `L_T` on `U_T`. -/
def IsDeszczPseudosymmetricWith {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ)
    (L : M → ℝ) : Prop :=
  ∀ x ∈ DeszczLocus g T, ∀ X Y : TangentSpace I x,
    curvatureActML (paperRiemann cov x) (T x) X Y =
      L x • tachibanaML (g x).toBilinForm (T x) X Y

theorem isDeszczPseudosymmetricWith_iff {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ)
    (L : M → ℝ) :
    IsDeszczPseudosymmetricWith g cov T L ↔
      ∀ x ∈ DeszczLocus g T, ∀ X Y : TangentSpace I x,
        curvatureActML (paperRiemann cov x) (T x) X Y =
          L x • tachibanaML (g x).toBilinForm (T x) X Y := Iff.rfl

/-- Deszcz `T`-pseudosymmetry: `R · T = L_T Q(g, T)` on `U_T`. -/
def IsDeszczPseudosymmetric {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) : Prop :=
  ∃ L : M → ℝ, IsDeszczPseudosymmetricWith g cov T L

theorem isDeszczPseudosymmetric_iff {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) :
    IsDeszczPseudosymmetric g cov T ↔
      ∃ L : M → ℝ, ∀ x ∈ DeszczLocus g T, ∀ X Y : TangentSpace I x,
        curvatureActML (paperRiemann cov x) (T x) X Y =
          L x • tachibanaML (g x).toBilinForm (T x) X Y := Iff.rfl

/-- Locus `U_G = { x ∈ M | Q(S, T)_x ≠ 0 }`. -/
def RicciGenLocus {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) : Set M :=
  { x : M | ∃ X Y : TangentSpace I x, tachibanaML (paperRicci cov x) (T x) X Y ≠ 0 }

@[simp]
theorem mem_ricciGenLocus_iff {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) (x : M) :
    x ∈ RicciGenLocus cov T ↔
      ∃ X Y : TangentSpace I x, tachibanaML (paperRicci cov x) (T x) X Y ≠ 0 := Iff.rfl

/-- Ricci generalized `T`-pseudosymmetry with explicit function `L_G` on `U_G`. -/
def IsRicciGenPseudosymmetricWith {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ)
    (L : M → ℝ) : Prop :=
  ∀ x ∈ RicciGenLocus cov T, ∀ X Y : TangentSpace I x,
    curvatureActML (paperRiemann cov x) (T x) X Y =
      L x • tachibanaML (paperRicci cov x) (T x) X Y

theorem isRicciGenPseudosymmetricWith_iff {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ)
    (L : M → ℝ) :
    IsRicciGenPseudosymmetricWith cov T L ↔
      ∀ x ∈ RicciGenLocus cov T, ∀ X Y : TangentSpace I x,
        curvatureActML (paperRiemann cov x) (T x) X Y =
          L x • tachibanaML (paperRicci cov x) (T x) X Y := Iff.rfl

/-- Ricci generalized `T`-pseudosymmetry: `R · T = L_G Q(S, T)` on `U_G`. -/
def IsRicciGenPseudosymmetric {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) : Prop :=
  ∃ L : M → ℝ, IsRicciGenPseudosymmetricWith cov T L

theorem isRicciGenPseudosymmetric_iff {k : ℕ}
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) :
    IsRicciGenPseudosymmetric cov T ↔
      ∃ L : M → ℝ, ∀ x ∈ RicciGenLocus cov T, ∀ X Y : TangentSpace I x,
        curvatureActML (paperRiemann cov x) (T x) X Y =
          L x • tachibanaML (paperRicci cov x) (T x) X Y := Iff.rfl

/-- Roter type condition (`eq. eqr`): `R = N₁ g ∧ g + N₂ g ∧ S + N₃ S ∧ S`. -/
def IsRoterType : Prop :=
  ∃ N₁ N₂ N₃ : M → ℝ,
    ContMDiff I 𝓘(ℝ) ∞ N₁ ∧ ContMDiff I 𝓘(ℝ) ∞ N₂ ∧ ContMDiff I 𝓘(ℝ) ∞ N₃ ∧
      ∀ (x : M) (w : Fin 4 → TangentSpace I x),
        paperRiemann04 g cov x w =
          N₁ x * kulkarniNomizu (g x).toBilinForm (g x).toBilinForm (w 0) (w 1) (w 2) (w 3) +
          N₂ x * kulkarniNomizu (g x).toBilinForm (paperRicci cov x) (w 0) (w 1) (w 2) (w 3) +
          N₃ x * kulkarniNomizu (paperRicci cov x) (paperRicci cov x) (w 0) (w 1) (w 2) (w 3)

theorem isRoterType_iff :
    IsRoterType g cov ↔
      ∃ N₁ N₂ N₃ : M → ℝ,
        ContMDiff I 𝓘(ℝ) ∞ N₁ ∧ ContMDiff I 𝓘(ℝ) ∞ N₂ ∧ ContMDiff I 𝓘(ℝ) ∞ N₃ ∧
          ∀ (x : M) (w : Fin 4 → TangentSpace I x),
            paperRiemann04 g cov x w =
              N₁ x * kulkarniNomizu (g x).toBilinForm (g x).toBilinForm
                (w 0) (w 1) (w 2) (w 3) +
              N₂ x * kulkarniNomizu (g x).toBilinForm (paperRicci cov x)
                (w 0) (w 1) (w 2) (w 3) +
              N₃ x * kulkarniNomizu (paperRicci cov x) (paperRicci cov x)
                (w 0) (w 1) (w 2) (w 3) := Iff.rfl

/-- Generalized Roter type condition (`eq. eqgr`). -/
def IsGenRoterType : Prop :=
  ∃ L₁ L₂ L₃ L₄ L₅ L₆ : M → ℝ,
    ContMDiff I 𝓘(ℝ) ∞ L₁ ∧ ContMDiff I 𝓘(ℝ) ∞ L₂ ∧ ContMDiff I 𝓘(ℝ) ∞ L₃ ∧
    ContMDiff I 𝓘(ℝ) ∞ L₄ ∧ ContMDiff I 𝓘(ℝ) ∞ L₅ ∧ ContMDiff I 𝓘(ℝ) ∞ L₆ ∧
      ∀ (x : M) (w : Fin 4 → TangentSpace I x),
        paperRiemann04 g cov x w =
          L₁ x * kulkarniNomizu (paperRicci cov x) (paperRicci cov x)
            (w 0) (w 1) (w 2) (w 3) +
          L₂ x * kulkarniNomizu (paperRicci cov x) (paperRicciSq g cov x)
            (w 0) (w 1) (w 2) (w 3) +
          L₃ x * kulkarniNomizu (g x).toBilinForm (paperRicci cov x)
            (w 0) (w 1) (w 2) (w 3) +
          L₄ x * kulkarniNomizu (g x).toBilinForm (paperRicciSq g cov x)
            (w 0) (w 1) (w 2) (w 3) +
          L₅ x * kulkarniNomizu (g x).toBilinForm (g x).toBilinForm
            (w 0) (w 1) (w 2) (w 3) +
          L₆ x * kulkarniNomizu (paperRicciSq g cov x) (paperRicciSq g cov x)
            (w 0) (w 1) (w 2) (w 3)

theorem isGenRoterType_iff :
    IsGenRoterType g cov ↔
      ∃ L₁ L₂ L₃ L₄ L₅ L₆ : M → ℝ,
        ContMDiff I 𝓘(ℝ) ∞ L₁ ∧ ContMDiff I 𝓘(ℝ) ∞ L₂ ∧ ContMDiff I 𝓘(ℝ) ∞ L₃ ∧
        ContMDiff I 𝓘(ℝ) ∞ L₄ ∧ ContMDiff I 𝓘(ℝ) ∞ L₅ ∧ ContMDiff I 𝓘(ℝ) ∞ L₆ ∧
          ∀ (x : M) (w : Fin 4 → TangentSpace I x),
            paperRiemann04 g cov x w =
              L₁ x * kulkarniNomizu (paperRicci cov x) (paperRicci cov x)
                (w 0) (w 1) (w 2) (w 3) +
              L₂ x * kulkarniNomizu (paperRicci cov x) (paperRicciSq g cov x)
                (w 0) (w 1) (w 2) (w 3) +
              L₃ x * kulkarniNomizu (g x).toBilinForm (paperRicci cov x)
                (w 0) (w 1) (w 2) (w 3) +
              L₄ x * kulkarniNomizu (g x).toBilinForm (paperRicciSq g cov x)
                (w 0) (w 1) (w 2) (w 3) +
              L₅ x * kulkarniNomizu (g x).toBilinForm (g x).toBilinForm
                (w 0) (w 1) (w 2) (w 3) +
              L₆ x * kulkarniNomizu (paperRicciSq g cov x) (paperRicciSq g cov x)
                (w 0) (w 1) (w 2) (w 3) := Iff.rfl

/-- Manifold with pseudosymmetric Weyl tensor (`main.tex` L616): `C · C = L_C Q(g, C)` on `U_C`. -/
def IsPseudosymmetricWeyl : Prop :=
  ∃ L_C : M → ℝ, ∀ x ∈ DeszczLocus g (weyl04 g cov), ∀ X Y : TangentSpace I x,
    curvatureActML (weyl13 g cov x) (weyl04 g cov x) X Y =
      L_C x • tachibanaML (g x).toBilinForm (weyl04 g cov x) X Y

theorem isPseudosymmetricWeyl_iff :
    IsPseudosymmetricWeyl g cov ↔
      ∃ L_C : M → ℝ, ∀ x ∈ DeszczLocus g (weyl04 g cov), ∀ X Y : TangentSpace I x,
        curvatureActML (weyl13 g cov x) (weyl04 g cov x) X Y =
          L_C x • tachibanaML (g x).toBilinForm (weyl04 g cov x) X Y := Iff.rfl

/-- Generalized Walker identity (Equation (4.2)) for a `(1, 3)` generalized curvature tensor `B`. -/
def IsWalkerCurvTensor
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (X₁ X₂ X₃ X₄ X₅ X₆ : TangentSpace I x),
    curvatureActML (paperRiemann cov x) (lower13 g B x) X₁ X₂ ![X₃, X₄, X₅, X₆] +
    curvatureActML (paperRiemann cov x) (lower13 g B x) X₃ X₄ ![X₅, X₆, X₁, X₂] +
    curvatureActML (paperRiemann cov x) (lower13 g B x) X₅ X₆ ![X₁, X₂, X₃, X₄] = 0

theorem isWalkerCurvTensor_iff
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    IsWalkerCurvTensor g cov B ↔
      ∀ (x : M) (X₁ X₂ X₃ X₄ X₅ X₆ : TangentSpace I x),
        curvatureActML (paperRiemann cov x) (lower13 g B x) X₁ X₂ ![X₃, X₄, X₅, X₆] +
        curvatureActML (paperRiemann cov x) (lower13 g B x) X₃ X₄ ![X₅, X₆, X₁, X₂] +
        curvatureActML (paperRiemann cov x) (lower13 g B x) X₅ X₆ ![X₁, X₂, X₃, X₄] = 0 :=
  Iff.rfl

end WithT2

end WithFinDim

section TorseFormingDefs

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Musical sharp vector field of a smooth `1`-form `om` via `g`: `g(V, X) = om(X)`. -/
def formSharpVec [FiniteDimensional ℝ E] (om : SmoothForm I M ℝ 1) (x : M) : TangentSpace I x :=
  g.sharp x (oneFormToCovForm om x)

theorem formSharpVec_def [FiniteDimensional ℝ E] (om : SmoothForm I M ℝ 1) (x : M) :
    formSharpVec g om x = g.sharp x (oneFormToCovForm om x) := by rfl

theorem contMDiff_formSharpVec [FiniteDimensional ℝ E] (om : SmoothForm I M ℝ 1) :
    CMDiff ∞ (T% (formSharpVec g om)) := by
  change ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (formSharpVec g om y))
  simp only [formSharpVec_def]
  exact g.contMDiff_sharp le_rfl
    ((smoothCovForm_def 0 (oneFormToCovForm om)).mp (smoothCovForm_oneFormToCovForm om))

@[simp]
theorem apply_formSharpVec [FiniteDimensional ℝ E] (om : SmoothForm I M ℝ 1) (x : M)
    (X : TangentSpace I x) :
    g x (formSharpVec g om x) X = evalOneForm om x X := by
  rw [formSharpVec_def, g.apply_sharp_apply, ContinuousLinearMap.coe_coe,
    oneFormToCovForm_apply, evalOneForm_def]

@[simp]
theorem apply_apply_formSharpVec [FiniteDimensional ℝ E] (om : SmoothForm I M ℝ 1) (x : M)
    (X : TangentSpace I x) :
    g x X (formSharpVec g om x) = evalOneForm om x X := by
  rw [formSharpVec_def, g.apply_apply_sharp, ContinuousLinearMap.coe_coe,
    oneFormToCovForm_apply, evalOneForm_def]

/-- Torseforming vector field: `∇_X V = a X + τ(X) V`. -/
def IsTorseForming (V : Π x : M, TangentSpace I x) (a : M → ℝ)
    (τ : SmoothForm I M ℝ 1) : Prop :=
  ∀ (x : M) (X : TangentSpace I x), cov V x X = a x • X + evalOneForm τ x X • V x

theorem isTorseForming_iff (V : Π x : M, TangentSpace I x) (a : M → ℝ)
    (τ : SmoothForm I M ℝ 1) :
    IsTorseForming cov V a τ ↔
      ∀ (x : M) (X : TangentSpace I x), cov V x X = a x • X + evalOneForm τ x X • V x := Iff.rfl

/-- Recurrent vector field (`a = 0`). -/
def IsRecurrentVec (V : Π x : M, TangentSpace I x) (τ : SmoothForm I M ℝ 1) : Prop :=
  IsTorseForming cov V 0 τ

theorem isRecurrentVec_iff (V : Π x : M, TangentSpace I x) (τ : SmoothForm I M ℝ 1) :
    IsRecurrentVec cov V τ ↔ IsTorseForming cov V 0 τ := Iff.rfl

/-- Concircular vector field (`τ = dh`). -/
def IsConcircularVec (V : Π x : M, TangentSpace I x) (a h : M → ℝ)
    (τ : SmoothForm I M ℝ 1) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ h ∧
    IsTorseForming cov V a τ ∧
    (∀ (x : M) (X : TangentSpace I x), evalOneForm τ x X = mvfderiv I h x X)

theorem isConcircularVec_iff (V : Π x : M, TangentSpace I x) (a h : M → ℝ)
    (τ : SmoothForm I M ℝ 1) :
    IsConcircularVec cov V a h τ ↔
      ContMDiff I 𝓘(ℝ) ∞ h ∧
        IsTorseForming cov V a τ ∧
        (∀ (x : M) (X : TangentSpace I x), evalOneForm τ x X = mvfderiv I h x X) := Iff.rfl

/-- Convergent vector field (`τ = dh` and `a = c * exp ∘ h`). -/
def IsConvergentVec (V : Π x : M, TangentSpace I x) (a h : M → ℝ) (c : ℝ)
    (τ : SmoothForm I M ℝ 1) : Prop :=
  IsConcircularVec cov V a h τ ∧ ∀ x : M, a x = c * Real.exp (h x)

theorem isConvergentVec_iff (V : Π x : M, TangentSpace I x) (a h : M → ℝ) (c : ℝ)
    (τ : SmoothForm I M ℝ 1) :
    IsConvergentVec cov V a h c τ ↔
      IsConcircularVec cov V a h τ ∧ ∀ x : M, a x = c * Real.exp (h x) := Iff.rfl

/-- Proper concircular vector field (`τ` is closed). -/
def IsProperConcircularVec (V : Π x : M, TangentSpace I x) (a : M → ℝ)
    (τ : SmoothForm I M ℝ 1) : Prop :=
  IsTorseForming cov V a τ ∧ τ.IsClosed

theorem isProperConcircularVec_iff (V : Π x : M, TangentSpace I x) (a : M → ℝ)
    (τ : SmoothForm I M ℝ 1) :
    IsProperConcircularVec cov V a τ ↔ IsTorseForming cov V a τ ∧ τ.IsClosed := Iff.rfl

end TorseFormingDefs

end SymmetryPredicates

end Papers.arxiv_1405_2181
