module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Core Definitions for the Discrete 1D Schrödinger Operator with Even Potential

Foundational definitions and `@[simp]` / `_def` evaluation APIs for Rutkevich's discrete
one-dimensional Schrödinger spectral identities on finite even-length chains $N = 2M$ and the
semi-infinite chain $\mathbb{N}$, proved under standard Lean axioms:

- Free dispersion relations $\omega(p) = 2 - 2\cos p = 4\sin^2(p/2)$ and
  $\lambda(z) = 2 - z - z^{-1}$, together with unperturbed momenta $k_l = \pi l / (N + 1)$.
- Finite-chain $N \times N$ discrete Schrödinger matrix $H_N(v)$ with Dirichlet boundary conditions,
  parity reflection $j \mapsto N + 1 - j$, half-chain matrices $H^{(ev)}(b)$ and $H^{(od)}(b)$,
  and corner rank-one projector $P_{m,m'} = \delta_{m,M}\delta_{m',M}$.
- Half-line discrete Schrödinger action on $\mathbb{N}$ (bridged to
  `JacobiOperator.halfLineJacobi`), discrete Wronskian, regular solution $\varphi(j, z)$,
  backward Jost solution $f(j, z)$, Jost polynomial $\hat{F}(z)$, admissibility conditions, and
  symmetric Cauchy principal value.

## Main declarations

- `dispersion`, `realDispersion`, `unperturbedMomentum`: complex and real dispersion relations.
- `reflectFin`, `IsEvenPotential`, `IsEvenState`, `IsOddState`, `chainSchrodingerMatrix`,
  `evenHalfMatrix`, `oddHalfMatrix`, `cornerProj`, `evenExtend`, `oddExtend`: finite-chain
  operators and parity decomposition.
- `halfLineAction`, `halfLineSchrodingerOp`, `discreteWronskian`, `regularSol`, `regularPoly`,
  `jostSol`, `jostPoly`, `HasCompactSupportAt`, `HasNoBoundStates`, `HasNoSemiBoundStates`,
  `IsAdmissiblePotential`: half-line scattering objects.
- `truncatedEvenPotential`, `HasSymmetricCauchyPV`, `symmetricCauchyPV`: finite-volume even
  truncation and Cauchy principal-value integral.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1404.4325v1`):
- Eqs. (1.1)–(1.3) and (2.7)–(2.9): `chainSchrodingerMatrix`, `evenHalfMatrix`, `oddHalfMatrix`,
  `cornerProj`, `evenExtend`, `oddExtend`.
- Eqs. (2.3)–(2.4): `unperturbedMomentum`, `realDispersion`, `dispersion`.
- Eqs. (3.1)–(3.13) and Section 3 conditions (1)–(3): `halfLineAction`, `halfLineSchrodingerOp`,
  `discreteWronskian`, `regularSol`, `jostSol`, `jostPoly`, `IsAdmissiblePotential`.
- Eq. (4.19): `symmetricCauchyPV`, `HasSymmetricCauchyPV`.

## Formalization notes

The root-index range $n = 1, \dots, J$ vs $2J - 1$ in Eq. (3.15) is handled by using the full
complex root multiset of `jostPoly` (see `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open scoped BigOperators Matrix Topology
open Filter MeasureTheory Polynomial

namespace Papers.arxiv_1404_4325

/-! ### 1. Dispersion Relations and Unperturbed Momenta -/

/-- Complex spectral parameter $\lambda(z) = 2 - z - z^{-1}$ for $z \in \mathbb{C}$. -/
def dispersion (z : ℂ) : ℂ := 2 - z - z⁻¹

/-- Definitional formula for `dispersion`. -/
theorem dispersion_def (z : ℂ) : dispersion z = 2 - z - z⁻¹ := by rfl

@[simp, grind =] theorem dispersion_inv (z : ℂ) : dispersion z⁻¹ = dispersion z := by
  simp only [dispersion_def, inv_inv]; ring

@[simp] theorem dispersion_one : dispersion 1 = 0 := by
  rw [dispersion_def]; norm_num

@[simp] theorem dispersion_neg_one : dispersion (-1) = 4 := by
  rw [dispersion_def]; norm_num

/-- Real momentum dispersion $\omega(p) = 2 - 2\cos p$. -/
def realDispersion (p : ℝ) : ℝ := 2 - 2 * Real.cos p

/-- Definitional formula for `realDispersion`. -/
theorem realDispersion_def (p : ℝ) : realDispersion p = 2 - 2 * Real.cos p := by rfl

/-- Trigonometric identity $\omega(p) = 4\sin^2(p/2)$. -/
theorem realDispersion_eq_four_sin_sq_half (p : ℝ) :
    realDispersion p = 4 * Real.sin (p / 2) ^ 2 := by
  rw [realDispersion_def]
  have hcos : Real.cos p = 1 - 2 * Real.sin (p / 2) ^ 2 := by
    have h1 : Real.cos (2 * (p / 2)) = 2 * Real.cos (p / 2) ^ 2 - 1 := Real.cos_two_mul (p / 2)
    have h2 : Real.cos (p / 2) ^ 2 + Real.sin (p / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (p / 2)
    rw [show 2 * (p / 2) = p by ring] at h1
    linarith
  linarith

@[simp, grind =] theorem realDispersion_neg (p : ℝ) : realDispersion (-p) = realDispersion p := by
  simp [realDispersion_def]

@[simp] theorem realDispersion_zero : realDispersion 0 = 0 := by
  simp [realDispersion_def]

@[simp] theorem realDispersion_pi : realDispersion Real.pi = 4 := by
  rw [realDispersion_def, Real.cos_pi]; norm_num

/-- Reflection symmetry $\omega(2\pi - p) = \omega(p)$ of `realDispersion`. -/
theorem realDispersion_two_pi_sub (p : ℝ) :
    realDispersion (2 * Real.pi - p) = realDispersion p := by
  simp [realDispersion_def, Real.cos_two_pi_sub]

/-- $2\pi$-periodicity $\omega(p + 2\pi) = \omega(p)$ of `realDispersion`. -/
theorem realDispersion_add_two_pi (p : ℝ) :
    realDispersion (p + 2 * Real.pi) = realDispersion p := by
  simp [realDispersion_def, Real.cos_add_two_pi]

/-- Range bound $\omega(p) \in [0, 4]$ for all real momenta $p$. -/
theorem realDispersion_mem_Icc (p : ℝ) : realDispersion p ∈ Set.Icc (0 : ℝ) 4 := by
  rw [realDispersion_def]
  have h1 := Real.neg_one_le_cos p
  have h2 := Real.cos_le_one p
  constructor <;> linarith

/-- Compatibility $\lambda(\mathrm{e}^{\mathrm{i}p}) = \omega(p)$ on the unit circle. -/
theorem dispersion_exp_I_mul (p : ℝ) :
    dispersion (Complex.exp (Complex.I * (p : ℂ))) = (realDispersion p : ℂ) := by
  rw [dispersion_def, realDispersion_def, ← Complex.exp_neg]
  push_cast
  rw [Complex.cos, show -(Complex.I * (p : ℂ)) = -((p : ℂ) * Complex.I) by ring,
    show Complex.I * (p : ℂ) = (p : ℂ) * Complex.I by ring]
  ring

/-- Unperturbed momentum $k_l = \pi l / (N + 1)$ for chain length $N$ and index $l \in \mathbb{N}$.
-/
def unperturbedMomentum (N l : ℕ) : ℝ := Real.pi * (l : ℝ) / ((N : ℝ) + 1)

/-- Definitional formula for `unperturbedMomentum`. -/
theorem unperturbedMomentum_def (N l : ℕ) :
    unperturbedMomentum N l = Real.pi * (l : ℝ) / ((N : ℝ) + 1) := by rfl

@[simp] theorem unperturbedMomentum_zero (N : ℕ) : unperturbedMomentum N 0 = 0 := by
  simp [unperturbedMomentum_def]

/-- Upper endpoint evaluation $k_{N+1} = \pi$ of `unperturbedMomentum`. -/
theorem unperturbedMomentum_succ_self (N : ℕ) :
    unperturbedMomentum N (N + 1) = Real.pi := by
  rw [unperturbedMomentum_def]
  have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hpos]

/-! ### 2. Finite Chain Discrete Schrödinger Matrix and Even/Odd Half-Chain Matrices -/

/-- Spatial reflection $i \mapsto N - 1 - i$ on `Fin N` (corresponding to $j \mapsto N + 1 - j$).
-/
def reflectFin (N : ℕ) (i : Fin N) : Fin N := ⟨N - 1 - i.1, by omega⟩

/-- Definitional formula for `reflectFin`. -/
theorem reflectFin_def (N : ℕ) (i : Fin N) : reflectFin N i = ⟨N - 1 - i.1, by omega⟩ := by rfl

@[simp, grind =] theorem reflectFin_val (N : ℕ) (i : Fin N) :
    (reflectFin N i : ℕ) = N - 1 - i.1 := by rfl

@[simp, grind =] theorem reflectFin_reflectFin (N : ℕ) (i : Fin N) :
    reflectFin N (reflectFin N i) = i := by
  ext; simp only [reflectFin_val]; omega

/-- Injectivity of the spatial reflection `reflectFin N`. -/
theorem reflectFin_injective (N : ℕ) : Function.Injective (reflectFin N) :=
  Function.Involutive.injective (reflectFin_reflectFin N)

/-- Reflection symmetry $v_{N+1-j} = v_j$ of a potential on `Fin N`. -/
def IsEvenPotential {N : ℕ} {R : Type*} (v : Fin N → R) : Prop :=
  ∀ i : Fin N, v (reflectFin N i) = v i

@[simp, grind =] theorem isEvenPotential_iff {N : ℕ} {R : Type*} (v : Fin N → R) :
    IsEvenPotential v ↔ ∀ i : Fin N, v (reflectFin N i) = v i := by rfl

/-- Even parity $\psi(N+1-j) = \psi(j)$ of a vector on `Fin N`. -/
def IsEvenState {N : ℕ} {R : Type*} (ψ : Fin N → R) : Prop :=
  ∀ i : Fin N, ψ (reflectFin N i) = ψ i

@[simp, grind =] theorem isEvenState_iff {N : ℕ} {R : Type*} (ψ : Fin N → R) :
    IsEvenState ψ ↔ ∀ i : Fin N, ψ (reflectFin N i) = ψ i := by rfl

/-- Odd parity $\psi(N+1-j) = -\psi(j)$ of a vector on `Fin N`. -/
def IsOddState {N : ℕ} {R : Type*} [Neg R] (ψ : Fin N → R) : Prop :=
  ∀ i : Fin N, ψ (reflectFin N i) = -ψ i

@[simp, grind =] theorem isOddState_iff {N : ℕ} {R : Type*} [Neg R] (ψ : Fin N → R) :
    IsOddState ψ ↔ ∀ i : Fin N, ψ (reflectFin N i) = -ψ i := by rfl

/-- The $N \times N$ discrete Schrödinger matrix $H_N(v)$ with Dirichlet boundary conditions,
having diagonal entries $v_j + 2$ and super/sub-diagonal entries $-1$. -/
def chainSchrodingerMatrix {N : ℕ} {R : Type*} [CommRing R] (v : Fin N → R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j : Fin N ↦
    if i = j then v i + 2
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
    else 0

/-- Definitional formula for `chainSchrodingerMatrix`. -/
theorem chainSchrodingerMatrix_def {N : ℕ} {R : Type*} [CommRing R] (v : Fin N → R) :
    chainSchrodingerMatrix v = Matrix.of fun i j : Fin N ↦
      if i = j then v i + 2
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
      else 0 := by rfl

@[simp, grind =] theorem chainSchrodingerMatrix_apply {N : ℕ} {R : Type*} [CommRing R]
    (v : Fin N → R) (i j : Fin N) :
    chainSchrodingerMatrix v i j =
      if i = j then v i + 2
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
      else 0 := by rfl

@[simp, grind =] theorem chainSchrodingerMatrix_transpose {N : ℕ} {R : Type*} [CommRing R]
    (v : Fin N → R) : (chainSchrodingerMatrix v)ᵀ = chainSchrodingerMatrix v := by
  ext i j
  rw [Matrix.transpose_apply, chainSchrodingerMatrix_apply, chainSchrodingerMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Symmetry of the finite-chain Schrödinger matrix `chainSchrodingerMatrix`. -/
theorem isSymm_chainSchrodingerMatrix {N : ℕ} {R : Type*} [CommRing R] (v : Fin N → R) :
    (chainSchrodingerMatrix v).IsSymm := chainSchrodingerMatrix_transpose v

/-- Hermitian property of `chainSchrodingerMatrix` for real potentials. -/
theorem isHermitian_chainSchrodingerMatrix_real {N : ℕ} (v : Fin N → ℝ) :
    (chainSchrodingerMatrix v).IsHermitian := chainSchrodingerMatrix_transpose v

/-- The $M \times M$ even-sector half-chain matrix $H^{(ev)}(b)$ with diagonal
$(b_0, \dots, b_{M-2}, b_{M-1} - 1)$ and off-diagonals $-1$. -/
def evenHalfMatrix {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j : Fin M ↦
    if i = j then (if (i : ℕ) + 1 = M then b i - 1 else b i)
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
    else 0

/-- Definitional formula for `evenHalfMatrix`. -/
theorem evenHalfMatrix_def {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    evenHalfMatrix b = Matrix.of fun i j : Fin M ↦
      if i = j then (if (i : ℕ) + 1 = M then b i - 1 else b i)
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
      else 0 := by rfl

@[simp, grind =] theorem evenHalfMatrix_apply {M : ℕ} {R : Type*} [CommRing R]
    (b : Fin M → R) (i j : Fin M) :
    evenHalfMatrix b i j =
      if i = j then (if (i : ℕ) + 1 = M then b i - 1 else b i)
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
      else 0 := by rfl

@[simp, grind =] theorem evenHalfMatrix_transpose {M : ℕ} {R : Type*} [CommRing R]
    (b : Fin M → R) : (evenHalfMatrix b)ᵀ = evenHalfMatrix b := by
  ext i j
  rw [Matrix.transpose_apply, evenHalfMatrix_apply, evenHalfMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Symmetry of the even-sector half-chain matrix `evenHalfMatrix`. -/
theorem isSymm_evenHalfMatrix {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    (evenHalfMatrix b).IsSymm := evenHalfMatrix_transpose b

/-- Hermitian property of `evenHalfMatrix` for real potentials. -/
theorem isHermitian_evenHalfMatrix_real {M : ℕ} (b : Fin M → ℝ) :
    (evenHalfMatrix b).IsHermitian := evenHalfMatrix_transpose b

/-- Ring homomorphism naturality of `evenHalfMatrix`. -/
theorem evenHalfMatrix_map {M : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b : Fin M → R) : (evenHalfMatrix b).map f = evenHalfMatrix (fun i ↦ f (b i)) := by
  ext i j
  rw [Matrix.map_apply, evenHalfMatrix_apply, evenHalfMatrix_apply]
  split_ifs <;> simp

/-- The $M \times M$ odd-sector half-chain matrix $H^{(od)}(b)$ with diagonal
$(b_0, \dots, b_{M-2}, b_{M-1} + 1)$ and off-diagonals $-1$. -/
def oddHalfMatrix {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j : Fin M ↦
    if i = j then (if (i : ℕ) + 1 = M then b i + 1 else b i)
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
    else 0

/-- Definitional formula for `oddHalfMatrix`. -/
theorem oddHalfMatrix_def {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    oddHalfMatrix b = Matrix.of fun i j : Fin M ↦
      if i = j then (if (i : ℕ) + 1 = M then b i + 1 else b i)
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
      else 0 := by rfl

@[simp, grind =] theorem oddHalfMatrix_apply {M : ℕ} {R : Type*} [CommRing R]
    (b : Fin M → R) (i j : Fin M) :
    oddHalfMatrix b i j =
      if i = j then (if (i : ℕ) + 1 = M then b i + 1 else b i)
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1
      else 0 := by rfl

@[simp, grind =] theorem oddHalfMatrix_transpose {M : ℕ} {R : Type*} [CommRing R]
    (b : Fin M → R) : (oddHalfMatrix b)ᵀ = oddHalfMatrix b := by
  ext i j
  rw [Matrix.transpose_apply, oddHalfMatrix_apply, oddHalfMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Symmetry of the odd-sector half-chain matrix `oddHalfMatrix`. -/
theorem isSymm_oddHalfMatrix {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    (oddHalfMatrix b).IsSymm := oddHalfMatrix_transpose b

/-- Hermitian property of `oddHalfMatrix` for real potentials. -/
theorem isHermitian_oddHalfMatrix_real {M : ℕ} (b : Fin M → ℝ) :
    (oddHalfMatrix b).IsHermitian := oddHalfMatrix_transpose b

/-- Ring homomorphism naturality of `oddHalfMatrix`. -/
theorem oddHalfMatrix_map {M : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b : Fin M → R) : (oddHalfMatrix b).map f = oddHalfMatrix (fun i ↦ f (b i)) := by
  ext i j
  rw [Matrix.map_apply, oddHalfMatrix_apply, oddHalfMatrix_apply]
  split_ifs <;> simp

/-- The $M \times M$ rank-one corner projector $P_{m,m'} = \delta_{m, M-1}\delta_{m', M-1}$. -/
def cornerProj (M : ℕ) {R : Type*} [CommRing R] : Matrix (Fin M) (Fin M) R :=
  Matrix.of fun i j : Fin M ↦ if (i : ℕ) + 1 = M ∧ (j : ℕ) + 1 = M then 1 else 0

/-- Definitional formula for `cornerProj`. -/
theorem cornerProj_def (M : ℕ) {R : Type*} [CommRing R] :
    cornerProj (R := R) M =
      Matrix.of fun i j : Fin M ↦ if (i : ℕ) + 1 = M ∧ (j : ℕ) + 1 = M then 1 else 0 := by rfl

@[simp, grind =] theorem cornerProj_apply (M : ℕ) {R : Type*} [CommRing R] (i j : Fin M) :
    cornerProj (R := R) M i j = if (i : ℕ) + 1 = M ∧ (j : ℕ) + 1 = M then 1 else 0 := by rfl

/-- Rank-one difference relation $H^{(od)}(b) - H^{(ev)}(b) = 2P$. -/
theorem oddHalfMatrix_sub_evenHalfMatrix {M : ℕ} {R : Type*} [CommRing R] (b : Fin M → R) :
    oddHalfMatrix b - evenHalfMatrix b = (2 : R) • cornerProj M := by
  ext i j
  rw [Matrix.sub_apply, oddHalfMatrix_apply, evenHalfMatrix_apply, Matrix.smul_apply,
    cornerProj_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; by_cases hM : (i : ℕ) + 1 = M <;> simp [hM]; ring
  · have hnot : ¬ ((i : ℕ) + 1 = M ∧ (j : ℕ) + 1 = M) := by
      rintro ⟨hi, hj⟩; exact hij (Fin.ext (by omega))
    simp [hij, hnot]

/-- Even extension of a half-chain vector $x \in R^M$ to $R^{2M}$ by $x_{2M - 1 - i} = x_i$. -/
def evenExtend {M : ℕ} {R : Type*} (x : Fin M → R) : Fin (2 * M) → R :=
  fun i ↦ if h : i.1 < M then x ⟨i.1, h⟩ else x ⟨2 * M - 1 - i.1, by omega⟩

/-- Definitional formula for `evenExtend`. -/
theorem evenExtend_def {M : ℕ} {R : Type*} (x : Fin M → R) :
    evenExtend x = fun i ↦ if h : i.1 < M then x ⟨i.1, h⟩ else x ⟨2 * M - 1 - i.1, by omega⟩ := by
  rfl

@[simp, grind =] theorem evenExtend_apply_of_lt {M : ℕ} {R : Type*} (x : Fin M → R)
    {i : Fin (2 * M)} (hi : i.1 < M) : evenExtend x i = x ⟨i.1, hi⟩ := by
  rw [evenExtend_def]; simp [hi]

@[simp, grind =] theorem evenExtend_apply_of_ge {M : ℕ} {R : Type*} (x : Fin M → R)
    {i : Fin (2 * M)} (hi : M ≤ i.1) : evenExtend x i = x ⟨2 * M - 1 - i.1, by omega⟩ := by
  rw [evenExtend_def]; simp [not_lt.mpr hi]

/-- Even reflection parity of `evenExtend x`. -/
theorem isEvenState_evenExtend {M : ℕ} {R : Type*} (x : Fin M → R) :
    IsEvenState (evenExtend x) := by
  rw [isEvenState_iff]
  intro i
  by_cases hi : i.1 < M
  · have hri : M ≤ (reflectFin (2 * M) i).1 := by rw [reflectFin_val]; omega
    rw [evenExtend_apply_of_lt x hi, evenExtend_apply_of_ge x hri]
    exact congrArg x (Fin.ext (by dsimp only; rw [reflectFin_val]; omega))
  · have hri : (reflectFin (2 * M) i).1 < M := by rw [reflectFin_val]; omega
    rw [evenExtend_apply_of_ge x (not_lt.mp hi), evenExtend_apply_of_lt x hri]
    exact congrArg x (Fin.ext (reflectFin_val (2 * M) i).symm)

/-- Odd extension of a half-chain vector $y \in R^M$ to $R^{2M}$ by $y_{2M - 1 - i} = -y_i$. -/
def oddExtend {M : ℕ} {R : Type*} [Neg R] (y : Fin M → R) : Fin (2 * M) → R :=
  fun i ↦ if h : i.1 < M then y ⟨i.1, h⟩ else -y ⟨2 * M - 1 - i.1, by omega⟩

/-- Definitional formula for `oddExtend`. -/
theorem oddExtend_def {M : ℕ} {R : Type*} [Neg R] (y : Fin M → R) :
    oddExtend y = fun i ↦ if h : i.1 < M then y ⟨i.1, h⟩ else -y ⟨2 * M - 1 - i.1, by omega⟩ := by
  rfl

@[simp, grind =] theorem oddExtend_apply_of_lt {M : ℕ} {R : Type*} [Neg R] (y : Fin M → R)
    {i : Fin (2 * M)} (hi : i.1 < M) : oddExtend y i = y ⟨i.1, hi⟩ := by
  rw [oddExtend_def]; simp [hi]

@[simp, grind =] theorem oddExtend_apply_of_ge {M : ℕ} {R : Type*} [Neg R] (y : Fin M → R)
    {i : Fin (2 * M)} (hi : M ≤ i.1) : oddExtend y i = -y ⟨2 * M - 1 - i.1, by omega⟩ := by
  rw [oddExtend_def]; simp [not_lt.mpr hi]

/-- Odd reflection parity of `oddExtend y`. -/
theorem isOddState_oddExtend {M : ℕ} {R : Type*} [AddGroup R] (y : Fin M → R) :
    IsOddState (oddExtend y) := by
  rw [isOddState_iff]
  intro i
  by_cases hi : i.1 < M
  · have hri : M ≤ (reflectFin (2 * M) i).1 := by rw [reflectFin_val]; omega
    rw [oddExtend_apply_of_lt y hi, oddExtend_apply_of_ge y hri]
    exact congrArg Neg.neg (congrArg y (Fin.ext (by dsimp only; rw [reflectFin_val]; omega)))
  · have hri : (reflectFin (2 * M) i).1 < M := by rw [reflectFin_val]; omega
    rw [oddExtend_apply_of_ge y (not_lt.mp hi), oddExtend_apply_of_lt y hri, neg_neg]
    exact congrArg y (Fin.ext (reflectFin_val (2 * M) i).symm)

/-! ### 3. Half-Line Discrete Schrödinger Operator and Scattering Objects -/

/-- Formal discrete 1D Schrödinger action $(H\psi)_j = v_j \psi(j) + 2\psi(j) - \psi(j-1) -
\psi(j+1)$ for $j \ge 1$. -/
def halfLineAction (v : ℕ → ℂ) (ψ : ℕ → ℂ) (j : ℕ) : ℂ :=
  v j * ψ j + (2 * ψ j - ψ (j - 1) - ψ (j + 1))

/-- Definitional formula for `halfLineAction`. -/
theorem halfLineAction_def (v : ℕ → ℂ) (ψ : ℕ → ℂ) :
    halfLineAction v ψ = fun j ↦ v j * ψ j + (2 * ψ j - ψ (j - 1) - ψ (j + 1)) := by rfl

@[simp, grind =] theorem halfLineAction_apply (v : ℕ → ℂ) (ψ : ℕ → ℂ) (j : ℕ) :
    halfLineAction v ψ j = v j * ψ j + (2 * ψ j - ψ (j - 1) - ψ (j + 1)) := by rfl

/-- Bridge from `halfLineAction` (under the Dirichlet boundary condition $\psi(0) = 0$) to
`JacobiOperator.formalDiff` with hopping $a \equiv -1$ and diagonal $b_n = 2 + v_{n+1}$. -/
theorem halfLineAction_succ_eq_formalDiff (v : ℕ → ℝ) {ψ : ℕ → ℂ} (hψ₀ : ψ 0 = 0) (k : ℕ) :
    halfLineAction (fun j ↦ (v j : ℂ)) ψ (k + 1) =
      JacobiOperator.formalDiff (fun _ : ℤ ↦ (-1 : ℝ)) (fun n : ℤ ↦ 2 + v (n.natAbs + 1))
        (fun n : ℤ ↦ if 0 ≤ n then ψ (n.natAbs + 1) else 0) k := by
  rw [halfLineAction_apply, JacobiOperator.formalDiff_apply]
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hk1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
  have h1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
  have h0 : (k : ℤ).natAbs = k := Int.natAbs_natCast k
  simp only [hk0, hk1, h1, h0, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_ofNat,
    Nat.add_sub_cancel]
  by_cases hkz : k = 0
  · subst hkz
    simp only [Nat.zero_add, hψ₀, sub_zero, Int.ofNat_zero, zero_sub,
      show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte, mul_zero, add_zero]
    push_cast; ring
  · have hkm1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hm1 : ((k : ℤ) - 1).natAbs + 1 = k := by omega
    simp only [hkm1, hm1, ↓reduceIte]
    push_cast; ring

private lemma memℓp_infty_shift_add_two (v : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    Memℓp (fun n : ℤ ↦ 2 + v (n + 1)) ⊤ := by
  refine memℓp_infty ⟨2 + ‖v‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : ‖v (n + 1)‖ ≤ ‖v‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero v (n + 1)
  calc ‖2 + v (n + 1)‖ ≤ ‖(2 : ℝ)‖ + ‖v (n + 1)‖ := norm_add_le _ _
    _ = 2 + ‖v (n + 1)‖ := by norm_num
    _ ≤ 2 + ‖v‖ := by linarith

/-- Shifted bounded diagonal sequence $b_n = 2 + v_{n+1}$ in $\ell^\infty(\mathbb{Z}; \mathbb{R})$.
-/
def shiftedDiagLp (v : lp (fun _ : ℤ ↦ ℝ) ⊤) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ 2 + v (n + 1), memℓp_infty_shift_add_two v⟩

@[simp, grind =] theorem shiftedDiagLp_apply (v : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) :
    shiftedDiagLp v n = 2 + v (n + 1) := by rfl

/-- Bounded self-adjoint half-line discrete Schrödinger operator on $\ell^2(\mathbb{N}; \mathbb{C})$
with Dirichlet boundary condition $\psi(0) = 0$, realized via `JacobiOperator.halfLineJacobi`. -/
def halfLineSchrodingerOp (v : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  JacobiOperator.halfLineJacobi (-1) (shiftedDiagLp v)

/-- Definitional formula for `halfLineSchrodingerOp`. -/
theorem halfLineSchrodingerOp_def (v : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    halfLineSchrodingerOp v = JacobiOperator.halfLineJacobi (-1) (shiftedDiagLp v) := by rfl

/-- Self-adjointness of `halfLineSchrodingerOp` on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem isSelfAdjoint_halfLineSchrodingerOp (v : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    IsSelfAdjoint (halfLineSchrodingerOp v) := by
  rw [halfLineSchrodingerOp_def]
  exact JacobiOperator.isSelfAdjoint_halfLineJacobi _ _

/-- Discrete Wronskian $W[\psi_1, \psi_2]_j = \psi_1(j)\psi_2(j+1) - \psi_1(j+1)\psi_2(j)$. -/
def discreteWronskian (ψ₁ ψ₂ : ℕ → ℂ) (j : ℕ) : ℂ :=
  ψ₁ j * ψ₂ (j + 1) - ψ₁ (j + 1) * ψ₂ j

/-- Definitional formula for `discreteWronskian`. -/
theorem discreteWronskian_def (ψ₁ ψ₂ : ℕ → ℂ) :
    discreteWronskian ψ₁ ψ₂ = fun j ↦ ψ₁ j * ψ₂ (j + 1) - ψ₁ (j + 1) * ψ₂ j := by rfl

@[simp, grind =] theorem discreteWronskian_apply (ψ₁ ψ₂ : ℕ → ℂ) (j : ℕ) :
    discreteWronskian ψ₁ ψ₂ j = ψ₁ j * ψ₂ (j + 1) - ψ₁ (j + 1) * ψ₂ j := by rfl

/-- Skew-symmetry $W[\psi_2, \psi_1]_j = -W[\psi_1, \psi_2]_j$ of `discreteWronskian`. -/
theorem discreteWronskian_antisymm (ψ₁ ψ₂ : ℕ → ℂ) (j : ℕ) :
    discreteWronskian ψ₂ ψ₁ j = -discreteWronskian ψ₁ ψ₂ j := by
  simp only [discreteWronskian_apply]; ring

/-- Regular solution $\varphi(j, z)$ of $(H\varphi)_j = (2 - z - z^{-1})\varphi(j)$ with initial
values $\varphi(0, z) = 0$ and $\varphi(1, z) = 1$. -/
def regularSol (v : ℕ → ℂ) (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | j + 2 => (v (j + 1) + z + z⁻¹) * regularSol v z (j + 1) - regularSol v z j

@[simp, grind =] theorem regularSol_zero (v : ℕ → ℂ) (z : ℂ) : regularSol v z 0 = 0 := by rfl

@[simp, grind =] theorem regularSol_one (v : ℕ → ℂ) (z : ℂ) : regularSol v z 1 = 1 := by rfl

@[simp, grind =] theorem regularSol_succ_succ (v : ℕ → ℂ) (z : ℂ) (j : ℕ) :
    regularSol v z (j + 2) =
      (v (j + 1) + z + z⁻¹) * regularSol v z (j + 1) - regularSol v z j := by rfl

/-- Polynomial $P_j(z) \in \mathbb{R}[X]$ satisfying $P_j(z) = z^{j-1}\varphi(j, z)$ for $j \ge 1$
and $P_0(z) = 0$. -/
def regularPoly (v : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | j + 2 => (Polynomial.C (v (j + 1)) * Polynomial.X + Polynomial.X ^ 2 + 1) *
      regularPoly v (j + 1) - Polynomial.X ^ 2 * regularPoly v j

@[simp, grind =] theorem regularPoly_zero (v : ℕ → ℝ) : regularPoly v 0 = 0 := by rfl

@[simp, grind =] theorem regularPoly_one (v : ℕ → ℝ) : regularPoly v 1 = 1 := by rfl

@[simp, grind =] theorem regularPoly_succ_succ (v : ℕ → ℝ) (j : ℕ) :
    regularPoly v (j + 2) =
      (Polynomial.C (v (j + 1)) * Polynomial.X + Polynomial.X ^ 2 + 1) *
        regularPoly v (j + 1) - Polynomial.X ^ 2 * regularPoly v j := by rfl

private def jostSolAux (v : ℕ → ℂ) (J : ℕ) (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (z ^ J, z ^ (J + 1))
  | k + 1 =>
    let p := jostSolAux v J z k
    ((v (J - k) + z + z⁻¹) * p.1 - p.2, p.1)

/-- Backward-recursively defined Jost solution $f(j, z)$ for a potential supported on
$\{1, \dots, J\}$, with $f(j, z) = z^j$ for all $j \ge J$ and
$f(j, z) = (v_{j+1} + z + z^{-1}) f(j+1, z) - f(j+2, z)$ for $j < J$. -/
def jostSol (v : ℕ → ℂ) (J : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  if J ≤ j then z ^ j else (jostSolAux v J z (J - j)).1

@[simp, grind =] theorem jostSol_of_ge (v : ℕ → ℂ) (J : ℕ) (z : ℂ) {j : ℕ} (hj : J ≤ j) :
    jostSol v J z j = z ^ j := by
  simp [jostSol, hj]

/-- Backward two-step Schrödinger recurrence for `jostSol` on $j < J$. -/
theorem jostSol_step (v : ℕ → ℂ) (J : ℕ) (z : ℂ) {j : ℕ} (hj : j < J) :
    jostSol v J z j =
      (v (j + 1) + z + z⁻¹) * jostSol v J z (j + 1) - jostSol v J z (j + 2) := by
  have hk : J - j = (J - (j + 1)) + 1 := by omega
  have hsub : J - (J - (j + 1)) = j + 1 := by omega
  simp only [jostSol, not_le.mpr hj, ↓reduceIte, hk, jostSolAux, hsub]
  by_cases hj1 : j + 1 = J
  · subst hj1
    simp [jostSolAux]
  · have hj1_lt : j + 1 < J := by omega
    have hk2 : J - (j + 1) = (J - (j + 2)) + 1 := by omega
    simp only [not_le.mpr hj1_lt, ↓reduceIte]
    by_cases hj2 : j + 2 = J
    · subst hj2
      have hdiff : j + 2 - (j + 1) = 1 := by omega
      simp [hdiff, jostSolAux]
    · have hj2_lt : j + 2 < J := by omega
      simp [not_le.mpr hj2_lt, hk2, jostSolAux]

/-- Jost polynomial $\hat{F}(z) = 1 + \sum_{j=1}^J v_j z^j \varphi(j, z) \in \mathbb{R}[X]$
for a potential supported on $\{1, \dots, J\}$. -/
def jostPoly (v : ℕ → ℝ) (J : ℕ) : ℝ[X] :=
  1 + ∑ j ∈ Finset.Icc 1 J, Polynomial.C (v j) * Polynomial.X * regularPoly v j

/-- Definitional formula for `jostPoly`. -/
theorem jostPoly_def (v : ℕ → ℝ) (J : ℕ) :
    jostPoly v J =
      1 + ∑ j ∈ Finset.Icc 1 J, Polynomial.C (v j) * Polynomial.X * regularPoly v j := by rfl

@[simp] theorem jostPoly_zero (v : ℕ → ℝ) : jostPoly v 0 = 1 := by
  simp [jostPoly_def]

/-- Compact support condition $v_j = 0$ for all $j > J$. -/
def HasCompactSupportAt (v : ℕ → ℝ) (J : ℕ) : Prop :=
  ∀ j : ℕ, J < j → v j = 0

@[simp, grind =] theorem hasCompactSupportAt_iff (v : ℕ → ℝ) (J : ℕ) :
    HasCompactSupportAt v J ↔ ∀ j : ℕ, J < j → v j = 0 := by rfl

/-- Absence of bound states: $\hat{F}(z)$ has no zeros inside the open unit disk $|z| < 1$. -/
def HasNoBoundStates (v : ℕ → ℝ) (J : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → Polynomial.aeval z (jostPoly v J) ≠ 0

@[simp, grind =] theorem hasNoBoundStates_iff (v : ℕ → ℝ) (J : ℕ) :
    HasNoBoundStates v J ↔ ∀ z : ℂ, ‖z‖ < 1 → Polynomial.aeval z (jostPoly v J) ≠ 0 := by rfl

/-- Absence of semi-bound states: $\hat{F}(1) \ne 0$ and $\hat{F}(-1) \ne 0$. -/
def HasNoSemiBoundStates (v : ℕ → ℝ) (J : ℕ) : Prop :=
  (jostPoly v J).eval 1 ≠ 0 ∧ (jostPoly v J).eval (-1) ≠ 0

@[simp, grind =] theorem hasNoSemiBoundStates_iff (v : ℕ → ℝ) (J : ℕ) :
    HasNoSemiBoundStates v J ↔ (jostPoly v J).eval 1 ≠ 0 ∧ (jostPoly v J).eval (-1) ≠ 0 := by rfl

/-- Combined admissibility conditions (1)–(3) on a real potential $v$ with cutoff $J$: compact
support, no bound states, and no semi-bound states. -/
def IsAdmissiblePotential (v : ℕ → ℝ) (J : ℕ) : Prop :=
  HasCompactSupportAt v J ∧ HasNoBoundStates v J ∧ HasNoSemiBoundStates v J

@[simp, grind =] theorem isAdmissiblePotential_iff (v : ℕ → ℝ) (J : ℕ) :
    IsAdmissiblePotential v J ↔
      HasCompactSupportAt v J ∧ HasNoBoundStates v J ∧ HasNoSemiBoundStates v J := by rfl

/-! ### 4. Finite-Interval Even Truncation and Cauchy Principal Value -/

/-- Even finite-interval potential $V^{(M)} = \{v_j^{(M)}\}_{j=1}^{2M}$ obtained by reflecting
$v_1, \dots, v_M$ across the midpoint of $\{1, \dots, 2M\}$. -/
def truncatedEvenPotential (v : ℕ → ℝ) (M : ℕ) : Fin (2 * M) → ℝ :=
  fun i ↦ if i.1 < M then v (i.1 + 1) else v (2 * M - i.1)

/-- Definitional formula for `truncatedEvenPotential`. -/
theorem truncatedEvenPotential_def (v : ℕ → ℝ) (M : ℕ) :
    truncatedEvenPotential v M =
      fun i ↦ if i.1 < M then v (i.1 + 1) else v (2 * M - i.1) := by rfl

@[simp, grind =] theorem truncatedEvenPotential_apply_of_lt (v : ℕ → ℝ) (M : ℕ)
    {i : Fin (2 * M)} (hi : i.1 < M) : truncatedEvenPotential v M i = v (i.1 + 1) := by
  rw [truncatedEvenPotential_def]; simp [hi]

@[simp, grind =] theorem truncatedEvenPotential_apply_of_ge (v : ℕ → ℝ) (M : ℕ)
    {i : Fin (2 * M)} (hi : M ≤ i.1) : truncatedEvenPotential v M i = v (2 * M - i.1) := by
  rw [truncatedEvenPotential_def]; simp [not_lt.mpr hi]

/-- Reflection symmetry of `truncatedEvenPotential v M`. -/
theorem isEvenPotential_truncatedEvenPotential (v : ℕ → ℝ) (M : ℕ) :
    IsEvenPotential (truncatedEvenPotential v M) := by
  rw [isEvenPotential_iff]
  intro i
  by_cases hi : i.1 < M
  · have hri : M ≤ (reflectFin (2 * M) i).1 := by simp [reflectFin_val]; omega
    rw [truncatedEvenPotential_apply_of_lt v M hi, truncatedEvenPotential_apply_of_ge v M hri]
    congr 1; simp [reflectFin_val]; omega
  · have hri : (reflectFin (2 * M) i).1 < M := by simp [reflectFin_val]; omega
    rw [truncatedEvenPotential_apply_of_ge v M (not_lt.mp hi),
      truncatedEvenPotential_apply_of_lt v M hri]
    congr 1; simp [reflectFin_val]; omega

/-- Predicate asserting that the symmetric Cauchy principal value
$\mathcal{P}\!\int_a^b \frac{f(t)}{t - x}\,\mathrm{d}t =
\lim_{\varepsilon \to 0^+} \int_{[a,b] \setminus (x-\varepsilon, x+\varepsilon)}
\frac{f(t)}{t - x}\,\mathrm{d}t$ exists and equals $L$. -/
def HasSymmetricCauchyPV (f : ℝ → ℝ) (a b x L : ℝ) : Prop :=
  Tendsto (fun ε : ℝ ↦ ∫ t in a..b, if ε ≤ |t - x| then f t / (t - x) else 0)
    (𝓝[>] (0 : ℝ)) (𝓝 L)

/-- Definitional formula for `HasSymmetricCauchyPV`. -/
theorem hasSymmetricCauchyPV_def (f : ℝ → ℝ) (a b x L : ℝ) :
    HasSymmetricCauchyPV f a b x L ↔
      Tendsto (fun ε : ℝ ↦ ∫ t in a..b, if ε ≤ |t - x| then f t / (t - x) else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by rfl

/-- Symmetric Cauchy principal value $\mathcal{P}\!\int_a^b \frac{f(t)}{t - x}\,\mathrm{d}t$. -/
def symmetricCauchyPV (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ ∫ t in a..b, if ε ≤ |t - x| then f t / (t - x) else 0

/-- Definitional formula for `symmetricCauchyPV`. -/
theorem symmetricCauchyPV_def (f : ℝ → ℝ) (a b x : ℝ) :
    symmetricCauchyPV f a b x =
      limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
        ∫ t in a..b, if ε ≤ |t - x| then f t / (t - x) else 0 := by rfl

/-- Evaluation of `symmetricCauchyPV` from a `HasSymmetricCauchyPV` witness. -/
theorem HasSymmetricCauchyPV.symmetricCauchyPV_eq {f : ℝ → ℝ} {a b x L : ℝ}
    (h : HasSymmetricCauchyPV f a b x L) : symmetricCauchyPV f a b x = L := by
  rw [symmetricCauchyPV_def]
  exact ((hasSymmetricCauchyPV_def f a b x L).mp h).limUnder_eq

end Papers.arxiv_1404_4325
