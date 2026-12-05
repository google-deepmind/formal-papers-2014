module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dehghani, B. Mojaveri, "Generalized
   $su(2)$ coherent states for the Landau levels and their nonclassical properties",
   arXiv:1404.3838 (v1), https://arxiv.org/abs/1404.3838, DOI:
   https://doi.org/10.1140/epjd/e2013-40550-2. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SU2.SchwingerBoson
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Generalized `su(2)` Coherent States of Landau Levels (`arXiv:1404.3838v1`)

Core definitions for A. Dehghani and B. Mojaveri, *Generalized `su(2)` coherent states for the
Landau levels and their nonclassical properties* (`Text.TEX`, Sections 2–4):
* Polar-coordinate Landau differential ladder operators `a, a†, b, b†`, Hamiltonian `H`, angular
  momentum `L₃`, energy levels `Eₙ = ℏ ω (n + 1/2)`, and Laguerre wavefunctions `⟨r, φ | n, m⟩`.
* Schwinger `su(2)` generators `K₊, K₋, K₃` on the `(n + 1)`-dimensional Landau subspace `ℋₙ`.
* Generalized `su(2)` coherent states `|z⟩ᵣ`, normalization `Mᵣ(|z|)`, resolution-of-identity
  weight `Kᵣ(|z|)` via Meijer `G`, and `f`-deformed truncated coherent states `|z, f⟩`.
* Field quadratures `x, pₓ`, squeezing parameters `Sₓ, S_{pₓ}`, higher-order `su(2)` quadratures
  `X₁, X₂` and squeezing `S₁, S₂`, Mandel parameters `Qₐ^(r), Q_b^(r)`, and cross-correlation
  `Gᵣ^(2)`.
-/

namespace Papers.arxiv_1404_3838

open scoped InnerProductSpace ComplexConjugate
open RepresentationTheory.SU2.SchwingerBoson

noncomputable section

@[expose] public section

/-- The `(n + 1)`-dimensional Landau level subspace `ℋₙ = span{|n - k, -n + 2k⟩}_{k=0}^n`
(`Text.TEX:228`). -/
abbrev LandauSubspace (n : ℕ) : Type := FockSector n

/-- The basis state `|n - k, -n + 2k⟩` in `LandauSubspace n` (`Text.TEX:228`). -/
abbrev landauKet (n : ℕ) (k : Fin (n + 1)) : LandauSubspace n := fockKet n k

/-- Mode-`a` annihilation operator `a : LandauSubspace (n + 1) →ₗ[ℂ] LandauSubspace n`
(`Text.TEX:193`). -/
abbrev opA (n : ℕ) : LandauSubspace (n + 1) →ₗ[ℂ] LandauSubspace n := annihilateA n

/-- Mode-`a` creation operator `a† : LandauSubspace n →ₗ[ℂ] LandauSubspace (n + 1)`
(`Text.TEX:195`). -/
abbrev opADag (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace (n + 1) := createA n

/-- Mode-`b` annihilation operator `b : LandauSubspace (n + 1) →ₗ[ℂ] LandauSubspace n`
(`Text.TEX:196`). -/
abbrev opB (n : ℕ) : LandauSubspace (n + 1) →ₗ[ℂ] LandauSubspace n := annihilateB n

/-- Mode-`b` creation operator `b† : LandauSubspace n →ₗ[ℂ] LandauSubspace (n + 1)`
(`Text.TEX:198`). -/
abbrev opBDag (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace (n + 1) := createB n

/-- Number operator `Nₐ = a† a` on `LandauSubspace n`. -/
abbrev numA (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace n := numberA n

/-- Number operator `N_b = b† b` on `LandauSubspace n`. -/
abbrev numB (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace n := numberB n

/-- Schwinger raising generator `K₊ = a b†` (`Text.TEX:239`). -/
abbrev genPlus (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace n := schwingerPlus n

/-- Schwinger lowering generator `K₋ = a† b` (`Text.TEX:239`). -/
abbrev genMinus (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace n := schwingerMinus n

/-- Schwinger Cartan generator `K₃ = (b† b - a† a) / 2` (`Text.TEX:239`). -/
abbrev genThird (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace n := schwingerThird n

end

public section

theorem landauKet_def (n : ℕ) (k : Fin (n + 1)) : landauKet n k = fockKet n k := by rfl
theorem opA_def (n : ℕ) : opA n = annihilateA n := by rfl
theorem opADag_def (n : ℕ) : opADag n = createA n := by rfl
theorem opB_def (n : ℕ) : opB n = annihilateB n := by rfl
theorem opBDag_def (n : ℕ) : opBDag n = createB n := by rfl
theorem numA_def (n : ℕ) : numA n = numberA n := by rfl
theorem numB_def (n : ℕ) : numB n = numberB n := by rfl
theorem genPlus_def (n : ℕ) : genPlus n = schwingerPlus n := by rfl
theorem genMinus_def (n : ℕ) : genMinus n = schwingerMinus n := by rfl
theorem genThird_def (n : ℕ) : genThird n = schwingerThird n := by rfl

/-- Landau energy eigenvalue `Eₙ = ℏ ω (n + 1 / 2)` (`Text.TEX:167`, Eq. 1). -/
def landauEnergy (ħ ω : ℝ) (n : ℕ) : ℝ := ħ * ω * ((n : ℝ) + 1 / 2)

@[simp]
theorem landauEnergy_def (ħ ω : ℝ) (n : ℕ) :
    landauEnergy ħ ω n = ħ * ω * ((n : ℝ) + 1 / 2) := by rfl

/-- Polar-coordinate annihilation operator `a` (`Text.TEX:178`, Eq. 2). -/
def landauDiffA (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  -Complex.exp (Complex.I * φ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
    (deriv (fun r' ↦ ψ r' φ) r + (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ +
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ)

theorem landauDiffA_def (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    landauDiffA ħ M ω ψ r φ =
      -Complex.exp (Complex.I * φ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        (deriv (fun r' ↦ ψ r' φ) r + (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ +
          ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ) := by rfl

/-- Polar-coordinate creation operator `a†` (`Text.TEX:180`, Eq. 2). -/
def landauDiffADag (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * φ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
    (deriv (fun r' ↦ ψ r' φ) r - (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ -
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ)

theorem landauDiffADag_def (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    landauDiffADag ħ M ω ψ r φ =
      Complex.exp (-Complex.I * φ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        (deriv (fun r' ↦ ψ r' φ) r - (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ -
          ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ) := by rfl

/-- Polar-coordinate annihilation operator `b` (`Text.TEX:182`, Eq. 3). -/
def landauDiffB (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * φ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
    (deriv (fun r' ↦ ψ r' φ) r - (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ +
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ)

theorem landauDiffB_def (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    landauDiffB ħ M ω ψ r φ =
      Complex.exp (-Complex.I * φ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        (deriv (fun r' ↦ ψ r' φ) r - (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ +
          ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ) := by rfl

/-- Polar-coordinate creation operator `b†` (`Text.TEX:184`, Eq. 3). -/
def landauDiffBDag (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  -Complex.exp (Complex.I * φ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
    (deriv (fun r' ↦ ψ r' φ) r + (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ -
      ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ)

theorem landauDiffBDag_def (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    landauDiffBDag ħ M ω ψ r φ =
      -Complex.exp (Complex.I * φ) * ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ) *
        (deriv (fun r' ↦ ψ r' φ) r + (Complex.I / (r : ℂ)) * deriv (fun φ' ↦ ψ r φ') φ -
          ((M * ω / (2 * ħ) * r : ℝ) : ℂ) * ψ r φ) := by rfl

/-- Polar-coordinate symmetric-gauge Landau Hamiltonian `H = ℏ ω (a† a + 1/2)` (`Text.TEX:162`). -/
def landauHamiltonianDiff (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  ((ħ * ω : ℝ) : ℂ) * (landauDiffADag ħ M ω (landauDiffA ħ M ω ψ) r φ + (1 / 2 : ℂ) * ψ r φ)

theorem landauHamiltonianDiff_def (ħ M ω : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    landauHamiltonianDiff ħ M ω ψ r φ =
      ((ħ * ω : ℝ) : ℂ) *
        (landauDiffADag ħ M ω (landauDiffA ħ M ω ψ) r φ + (1 / 2 : ℂ) * ψ r φ) := by rfl

/-- Polar-coordinate angular momentum `L₃ = -i ℏ ∂/∂φ` (`Text.TEX:163`). -/
def landauAngularMomDiff (ħ : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  -Complex.I * (ħ : ℂ) * deriv (fun φ' ↦ ψ r φ') φ

theorem landauAngularMomDiff_def (ħ : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    landauAngularMomDiff ħ ψ r φ = -Complex.I * (ħ : ℂ) * deriv (fun φ' ↦ ψ r φ') φ := by rfl

/-- Polar-coordinate Landau eigenfunction `⟨r, φ | n, m⟩` (`Text.TEX:215-219`, Eq. 8), for
arbitrary `n : ℕ` and `m : ℤ` (`-(n : ℤ) ≤ m`). -/
def landauWavefunction (ħ M ω : ℝ) (n : ℕ) (m : ℤ) (r φ : ℝ) : ℂ :=
  let α : ℝ := M * ω / (2 * ħ)
  let norm : ℝ :=
    Real.sqrt ((n.factorial : ℝ) / (Real.pi * ((Int.toNat (n + m)).factorial : ℝ)) *
      α ^ (m + 1))
  ((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
      (Polynomial.genLaguerre ℝ (m : ℝ) n).eval (α * r ^ 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

theorem landauWavefunction_def (ħ M ω : ℝ) (n : ℕ) (m : ℤ) (r φ : ℝ) :
    landauWavefunction ħ M ω n m r φ =
      let α : ℝ := M * ω / (2 * ħ)
      let norm : ℝ :=
        Real.sqrt ((n.factorial : ℝ) / (Real.pi * ((Int.toNat (n + m)).factorial : ℝ)) *
          α ^ (m + 1))
      ((norm * r ^ m * Real.exp (-M * ω / (4 * ħ) * r ^ 2) *
          (Polynomial.genLaguerre ℝ (m : ℝ) n).eval (α * r ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by rfl

/-- Gamma-ratio product `∏_{l=1}^{r-1} Γ(n + l - 1) / Γ(n + k + l - 1)` in Eq. (13)
(`Text.TEX:288`). -/
def pochhammerRatio (n r k : ℕ) : ℝ :=
  ∏ l ∈ Finset.Icc 1 (r - 1),
    (Real.Gamma ((n + l - 1 : ℕ) : ℝ) / Real.Gamma ((n + k + l - 1 : ℕ) : ℝ))

theorem pochhammerRatio_def (n r k : ℕ) :
    pochhammerRatio n r k =
      ∏ l ∈ Finset.Icc 1 (r - 1),
        (Real.Gamma ((n + l - 1 : ℕ) : ℝ) / Real.Gamma ((n + k + l - 1 : ℕ) : ℝ)) := by rfl

/-- Series coefficient `c_{n,r,k}` of `z^k |n - k, -n + 2k⟩` in Eq. (13) (`Text.TEX:288-289`). -/
def genCoherentCoeff (n r k : ℕ) : ℝ :=
  pochhammerRatio n r k *
    Real.sqrt ((n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ))

theorem genCoherentCoeff_def (n r k : ℕ) :
    genCoherentCoeff n r k =
      pochhammerRatio n r k *
        Real.sqrt ((n.factorial : ℝ) / (((n - k).factorial * k.factorial : ℕ) : ℝ)) := by rfl

/-- Normalization factor `Mᵣ(|z|)` ensuring `ᵣ⟨z | z⟩ᵣ = 1` (`Text.TEX:298`, Eq. 14). -/
def normConstM (n r : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (genCoherentCoeff n r k) ^ 2 * x ^ k

@[simp]
theorem normConstM_def (n r : ℕ) (x : ℝ) :
    normConstM n r x = ∑ k ∈ Finset.range (n + 1), (genCoherentCoeff n r k) ^ 2 * x ^ k := by rfl

/-- Generalized `su(2)` coherent state `|z⟩ᵣ` in `LandauSubspace n` (`Text.TEX:287-289`,
Eq. 13). -/
def genSu2CoherentState (n r : ℕ) (z : ℂ) : LandauSubspace n :=
  (((normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
    ∑ k : Fin (n + 1), (((genCoherentCoeff n r k.1 : ℝ) : ℂ) * z ^ k.1) • landauKet n k

theorem genSu2CoherentState_def (n r : ℕ) (z : ℂ) :
    genSu2CoherentState n r z =
      (((normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        ∑ k : Fin (n + 1),
          (((genCoherentCoeff n r k.1 : ℝ) : ℂ) * z ^ k.1) • landauKet n k := by rfl

@[simp]
theorem genSu2CoherentState_apply (n r : ℕ) (z : ℂ) (j : Fin (n + 1)) :
    genSu2CoherentState n r z j =
      (((normConstM n r (‖z‖ ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((genCoherentCoeff n r j.1 : ℝ) : ℂ) * z ^ j.1) := by
  simp [genSu2CoherentState, PiLp.smul_apply, Finset.sum_apply, landauKet]

/-- Lower parameter tuple `[n, n, n+1, n+1, ..., n+r-2, n+r-2]` of length `2(r - 1)` for `Mᵣ`
(`Text.TEX:299`, Eq. 14). -/
def lowerParamsM (n r : ℕ) : Fin (2 * (r - 1)) → ℝ :=
  fun i ↦ ((n + i.1 / 2 : ℕ) : ℝ)

theorem lowerParamsM_def (n r : ℕ) (i : Fin (2 * (r - 1))) :
    lowerParamsM n r i = ((n + i.1 / 2 : ℕ) : ℝ) := by rfl

/-- Repaired resolution-of-identity weight `Kᵣ(|z|)` in terms of Meijer `G` (`Text.TEX:346-350`,
Eq. 18 with `-|z|²` and `1 / n!`). -/
def weightMeijerG (n r : ℕ) (x : ℝ) : ℝ :=
  let pref : ℝ :=
    2 * Hypergeometric.generalized ![- (n : ℝ)] (lowerParamsM n r) (-x) /
      (Real.pi * (n.factorial : ℝ) *
        (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)
  let bParams : Fin (2 * r - 1) → ℝ := fun j ↦
    if j.1 = 0 then 0 else ((n + (j.1 - 1) / 2 - 1 : ℕ) : ℝ)
  pref * Real.meijerG (2 * r - 1) 1 ![-((n : ℝ) + 1)] bParams x

theorem weightMeijerG_def (n r : ℕ) (x : ℝ) :
    weightMeijerG n r x =
      (2 * Hypergeometric.generalized ![- (n : ℝ)] (lowerParamsM n r) (-x) /
        (Real.pi * (n.factorial : ℝ) *
          (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)) *
        Real.meijerG (2 * r - 1) 1 ![-((n : ℝ) + 1)]
          (fun j : Fin (2 * r - 1) ↦ if j.1 = 0 then 0 else ((n + (j.1 - 1) / 2 - 1 : ℕ) : ℝ))
          x := by rfl

/-- Literal printed Eq. (18) weight (`Text.TEX:346-350`, with `+|z|²` and missing `1/n!`). -/
def literalEq18Weight (n r : ℕ) (x : ℝ) : ℝ :=
  let pref : ℝ :=
    2 * Hypergeometric.generalized ![- (n : ℝ)] (lowerParamsM n r) x /
      (Real.pi * (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)
  let bParams : Fin (2 * r - 1) → ℝ := fun j ↦
    if j.1 = 0 then 0 else ((n + (j.1 - 1) / 2 - 1 : ℕ) : ℝ)
  pref * Real.meijerG (2 * r - 1) 1 ![-((n : ℝ) + 1)] bParams x

theorem literalEq18Weight_def (n r : ℕ) (x : ℝ) :
    literalEq18Weight n r x =
      (2 * Hypergeometric.generalized ![- (n : ℝ)] (lowerParamsM n r) x /
        (Real.pi * (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)) ^ 2)) *
        Real.meijerG (2 * r - 1) 1 ![-((n : ℝ) + 1)]
          (fun j : Fin (2 * r - 1) ↦ if j.1 = 0 then 0 else ((n + (j.1 - 1) / 2 - 1 : ℕ) : ℝ))
          x := by rfl

/-- `f`-deformed factorial `[f(nₐ + k - 1, n_b - k + 1)]! = ∏_{s=0}^{k-1} f(n - k + s, k - s)`
at `nₐ = n - k`, `n_b = k` (`Text.TEX:392-393`, Eq. 21). -/
def deformedFactorial (n : ℕ) (f : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ s ∈ Finset.range k, f (n - k + s) (k - s)

theorem deformedFactorial_def (n : ℕ) (f : ℕ → ℕ → ℝ) (k : ℕ) :
    deformedFactorial n f k = ∏ s ∈ Finset.range k, f (n - k + s) (k - s) := by rfl

/-- Deformed truncated coherent state `|z, f⟩` (`Text.TEX:389-390`, Eq. 21). -/
def deformedTruncatedState (n : ℕ) (f : ℕ → ℕ → ℝ) (z : ℂ) : LandauSubspace n :=
  let normC : ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      (deformedFactorial n f k) ^ 2 * ((n.factorial : ℝ) / (((n -
        k).factorial * k.factorial : ℕ) : ℝ)) *
        (‖z‖ ^ 2) ^ k
  ((normC ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
    ∑ k : Fin (n + 1),
      (((deformedFactorial n f k.1 *
          Real.sqrt ((n.factorial : ℝ) / (((n -
            k.1).factorial * k.1.factorial : ℕ) : ℝ)) : ℝ) : ℂ) *
        z ^ k.1) • landauKet n k

theorem deformedTruncatedState_def (n : ℕ) (f : ℕ → ℕ → ℝ) (z : ℂ) :
    deformedTruncatedState n f z =
      let normC : ℝ :=
        ∑ k ∈ Finset.range (n + 1),
          (deformedFactorial n f k) ^ 2 * ((n.factorial : ℝ) / (((n -
            k).factorial * k.factorial : ℕ) : ℝ)) *
            (‖z‖ ^ 2) ^ k
      ((normC ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        ∑ k : Fin (n + 1),
          (((deformedFactorial n f k.1 *
              Real.sqrt ((n.factorial : ℝ) / (((n -
                k.1).factorial * k.1.factorial : ℕ) : ℝ)) : ℝ) : ℂ) *
            z ^ k.1) • landauKet n k := by rfl

/-- Paper deformation function `f(nₐ, n_b) = Γ(-nₐ + 2n - 1) / Γ(-nₐ + 2n + r - 2)`
(`Text.TEX:397`). -/
def paperDeformationFn (n r n_a _n_b : ℕ) : ℝ :=
  Real.Gamma (-(n_a : ℝ) + 2 * (n : ℝ) - 1) /
    Real.Gamma (-(n_a : ℝ) + 2 * (n : ℝ) + (r : ℝ) - 2)

theorem paperDeformationFn_def (n r n_a n_b : ℕ) :
    paperDeformationFn n r n_a n_b =
      Real.Gamma (-(n_a : ℝ) + 2 * (n : ℝ) - 1) /
        Real.Gamma (-(n_a : ℝ) + 2 * (n : ℝ) + (r : ℝ) - 2) := by rfl

/-- Expectation value `⟨ψ | T | ψ⟩` of an operator `T` on `LandauSubspace n`. -/
def expectOp (n : ℕ) (T : LandauSubspace n →ₗ[ℂ] LandauSubspace n) (ψ : LandauSubspace n) : ℂ :=
  ⟪ψ, T ψ⟫_ℂ

theorem expectOp_def (n : ℕ) (T : LandauSubspace n →ₗ[ℂ] LandauSubspace n) (ψ : LandauSubspace n) :
    expectOp n T ψ = ⟪ψ, T ψ⟫_ℂ := by rfl

/-- Field quadrature `x` acting on `LandauSubspace n` into
`LandauSubspace (n - 1) × LandauSubspace (n + 1)` (`Text.TEX:416`, Eq. 22). -/
def quadXVec (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    LandauSubspace (n - 1) × LandauSubspace (n + 1) :=
  let c : ℂ := ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ)
  (match n with
    | 0 => 0
    | m + 1 => c • (opB m ψ - opA m ψ),
   c • (opBDag n ψ - opADag n ψ))

theorem quadXVec_def (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    quadXVec ħ M ω n ψ =
      let c : ℂ := ((Real.sqrt (ħ / (2 * M * ω)) : ℝ) : ℂ)
      (match n with
        | 0 => 0
        | m + 1 => c • (opB m ψ - opA m ψ),
       c • (opBDag n ψ - opADag n ψ)) := by rfl

/-- Canonical conjugate momentum `pₓ = -(i/2)√(Mħω/2)(b - b† - a + a†)` acting on
`LandauSubspace n` into `LandauSubspace (n - 1) × LandauSubspace (n + 1)` (`Text.TEX:417`,
repaired canonical `pₓ` from Eq. 22 satisfying `[x, pₓ] = iħ`). -/
def quadPxVec (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    LandauSubspace (n - 1) × LandauSubspace (n + 1) :=
  let c : ℂ := -(Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ)
  (match n with
    | 0 => 0
    | m + 1 => c • (opB m ψ - opA m ψ),
   -c • (opBDag n ψ - opADag n ψ))

theorem quadPxVec_def (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    quadPxVec ħ M ω n ψ =
      let c : ℂ := -(Complex.I / 2) * ((Real.sqrt (M * ħ * ω / 2) : ℝ) : ℂ)
      (match n with
        | 0 => 0
        | m + 1 => c • (opB m ψ - opA m ψ),
       -c • (opBDag n ψ - opADag n ψ)) := by rfl

/-- Position variance `σ_{xx}` on a zero-mean state in `LandauSubspace n` (`Text.TEX:425`). -/
def varXX (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  let v := quadXVec ħ M ω n ψ
  ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

theorem varXX_def (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    varXX ħ M ω n ψ = ‖(quadXVec ħ M ω n ψ).1‖ ^ 2 + ‖(quadXVec ħ M ω n ψ).2‖ ^ 2 := by rfl

/-- Momentum variance `σ_{pₓ pₓ}` on a zero-mean state in `LandauSubspace n` (`Text.TEX:425`). -/
def varPxPx (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  let v := quadPxVec ħ M ω n ψ
  ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

theorem varPxPx_def (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    varPxPx ħ M ω n ψ = ‖(quadPxVec ħ M ω n ψ).1‖ ^ 2 + ‖(quadPxVec ħ M ω n ψ).2‖ ^ 2 := by rfl

/-- Position-momentum covariance `σ_{x pₓ} = (1/2)⟨x pₓ + pₓ x⟩` on `LandauSubspace n`
(`Text.TEX:425`). -/
def covXPx (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  let vx := quadXVec ħ M ω n ψ
  let vp := quadPxVec ħ M ω n ψ
  (⟪vx.1, vp.1⟫_ℂ + ⟪vx.2, vp.2⟫_ℂ).re

theorem covXPx_def (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    covXPx ħ M ω n ψ =
      (⟪(quadXVec ħ M ω n ψ).1, (quadPxVec ħ M ω n ψ).1⟫_ℂ +
        ⟪(quadXVec ħ M ω n ψ).2, (quadPxVec ħ M ω n ψ).2⟫_ℂ).re := by rfl

/-- Quadrature squeezing parameters `(Sₓ, S_{pₓ})` (`Text.TEX:429-430`, Eq. 24). -/
def quadSqueezingX (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  2 * varXX ħ M ω n ψ / Real.sqrt (ħ ^ 2 + 4 * (covXPx ħ M ω n ψ) ^ 2) - 1

theorem quadSqueezingX_def (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    quadSqueezingX ħ M ω n ψ =
      2 * varXX ħ M ω n ψ / Real.sqrt (ħ ^ 2 + 4 * (covXPx ħ M ω n ψ) ^ 2) - 1 := by rfl

/-- Momentum quadrature squeezing parameter `S_{pₓ}` (`Text.TEX:430`, Eq. 24). -/
def quadSqueezingPx (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  2 * varPxPx ħ M ω n ψ / Real.sqrt (ħ ^ 2 + 4 * (covXPx ħ M ω n ψ) ^ 2) - 1

theorem quadSqueezingPx_def (ħ M ω : ℝ) (n : ℕ) (ψ : LandauSubspace n) :
    quadSqueezingPx ħ M ω n ψ =
      2 * varPxPx ħ M ω n ψ / Real.sqrt (ħ ^ 2 + 4 * (covXPx ħ M ω n ψ) ^ 2) - 1 := by rfl

/-- Higher-order `su(2)` quadrature operators `X₁ = (K₊ + K₋) / 2` and `X₂ = (K₋ - K₊) / (2i)`
(`Text.TEX:489-490`, Eq. 27). -/
def su2QuadX1 (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace n :=
  ((1 / 2 : ℂ)) • (genPlus n + genMinus n)

@[simp]
theorem su2QuadX1_def (n : ℕ) :
    su2QuadX1 n = ((1 / 2 : ℂ)) • (genPlus n + genMinus n) := by rfl

/-- Second `su(2)` quadrature operator `X₂ = (K₋ - K₊) / (2i)` (`Text.TEX:490`, Eq. 27). -/
def su2QuadX2 (n : ℕ) : LandauSubspace n →ₗ[ℂ] LandauSubspace n :=
  ((1 / (2 * Complex.I) : ℂ)) • (genMinus n - genPlus n)

@[simp]
theorem su2QuadX2_def (n : ℕ) :
    su2QuadX2 n = ((1 / (2 * Complex.I) : ℂ)) • (genMinus n - genPlus n) := by rfl

/-- Variance `⟨(ΔX₁)²⟩ = ⟨X₁²⟩ - ⟨X₁⟩²` (`Text.TEX:499-500`). -/
def su2VarX1 (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  (expectOp n (su2QuadX1 n ∘ₗ su2QuadX1 n) ψ).re - ((expectOp n (su2QuadX1 n) ψ).re) ^ 2

theorem su2VarX1_def (n : ℕ) (ψ : LandauSubspace n) :
    su2VarX1 n ψ =
      (expectOp n (su2QuadX1 n ∘ₗ su2QuadX1 n) ψ).re -
        ((expectOp n (su2QuadX1 n) ψ).re) ^ 2 := by rfl

/-- Variance `⟨(ΔX₂)²⟩ = ⟨X₂²⟩ - ⟨X₂⟩²` (`Text.TEX:499-500`). -/
def su2VarX2 (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  (expectOp n (su2QuadX2 n ∘ₗ su2QuadX2 n) ψ).re - ((expectOp n (su2QuadX2 n) ψ).re) ^ 2

theorem su2VarX2_def (n : ℕ) (ψ : LandauSubspace n) :
    su2VarX2 n ψ =
      (expectOp n (su2QuadX2 n ∘ₗ su2QuadX2 n) ψ).re -
        ((expectOp n (su2QuadX2 n) ψ).re) ^ 2 := by rfl

/-- Higher-order `su(2)` squeezing factors `S₁, S₂` (`Text.TEX:516-518`, Eq. 30). -/
def su2Squeezing1 (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  let halfK3 : ℝ := |(expectOp n (genThird n) ψ).re| / 2
  (su2VarX1 n ψ - halfK3) / halfK3

theorem su2Squeezing1_def (n : ℕ) (ψ : LandauSubspace n) :
    su2Squeezing1 n ψ =
      (su2VarX1 n ψ - |(expectOp n (genThird n) ψ).re| / 2) /
        (|(expectOp n (genThird n) ψ).re| / 2) := by rfl

/-- Second `su(2)` squeezing factor `S₂` (`Text.TEX:516-518`, Eq. 30). -/
def su2Squeezing2 (n : ℕ) (ψ : LandauSubspace n) : ℝ :=
  let halfK3 : ℝ := |(expectOp n (genThird n) ψ).re| / 2
  (su2VarX2 n ψ - halfK3) / halfK3

theorem su2Squeezing2_def (n : ℕ) (ψ : LandauSubspace n) :
    su2Squeezing2 n ψ =
      (su2VarX2 n ψ - |(expectOp n (genThird n) ψ).re| / 2) /
        (|(expectOp n (genThird n) ψ).re| / 2) := by rfl

/-- Mandel parameter `Qₐ^(r)` for mode `a` (`Text.TEX:612-615`, compiled Eq. 59
[intended Eq. 33]). -/
def mandelParamA (n r : ℕ) (z : ℂ) : ℝ :=
  let ψ := genSu2CoherentState n r z
  let m1 := (expectOp n (numA n) ψ).re
  let m2 := (expectOp n (numA n ∘ₗ numA n) ψ).re
  (m2 - m1 ^ 2) / m1 - 1

theorem mandelParamA_def (n r : ℕ) (z : ℂ) :
    mandelParamA n r z =
      let ψ := genSu2CoherentState n r z
      let m1 := (expectOp n (numA n) ψ).re
      let m2 := (expectOp n (numA n ∘ₗ numA n) ψ).re
      (m2 - m1 ^ 2) / m1 - 1 := by rfl

/-- Mandel parameter `Q_b^(r)` for mode `b` (`Text.TEX:612-615`, compiled Eq. 59
[intended Eq. 33]). -/
def mandelParamB (n r : ℕ) (z : ℂ) : ℝ :=
  let ψ := genSu2CoherentState n r z
  let m1 := (expectOp n (numB n) ψ).re
  let m2 := (expectOp n (numB n ∘ₗ numB n) ψ).re
  (m2 - m1 ^ 2) / m1 - 1

theorem mandelParamB_def (n r : ℕ) (z : ℂ) :
    mandelParamB n r z =
      let ψ := genSu2CoherentState n r z
      let m1 := (expectOp n (numB n) ψ).re
      let m2 := (expectOp n (numB n ∘ₗ numB n) ψ).re
      (m2 - m1 ^ 2) / m1 - 1 := by rfl

/-- Normalized cross-correlation function `Gᵣ^(2)` (`Text.TEX:674`, compiled Eq. 61
[intended Eq. 35]). -/
def crossCorrelationG2 (n r : ℕ) (z : ℂ) : ℝ :=
  let ψ := genSu2CoherentState n r z
  let ma := (expectOp n (numA n) ψ).re
  let mb := (expectOp n (numB n) ψ).re
  let mab := (expectOp n (numB n ∘ₗ numA n) ψ).re
  mab / (mb * ma)

theorem crossCorrelationG2_def (n r : ℕ) (z : ℂ) :
    crossCorrelationG2 n r z =
      let ψ := genSu2CoherentState n r z
      let ma := (expectOp n (numA n) ψ).re
      let mb := (expectOp n (numB n) ψ).re
      let mab := (expectOp n (numB n ∘ₗ numA n) ψ).re
      mab / (mb * ma) := by rfl

end

end

end Papers.arxiv_1404_3838
