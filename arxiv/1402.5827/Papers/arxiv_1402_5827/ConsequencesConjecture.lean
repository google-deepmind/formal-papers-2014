module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Llibre, R. Ramírez, N. Sadovskaia, "A
   new approach to the vakonomic mechanics", arXiv:1402.5827 (v1),
   https://arxiv.org/abs/1402.5827. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1402_5827.AppellHamel
public import Papers.arxiv_1402_5827.Consequences
public import Papers.arxiv_1402_5827.ConstrainedExamples
public import Papers.arxiv_1402_5827.Defs
public import Papers.arxiv_1402_5827.MainTheorems
public import Papers.arxiv_1402_5827.VoronetsDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 9 `(III)`: Corollary 7 and Conjecture 8

Formalization of Corollary 7 (`arXiv:1402.5827v1`, lines 720--725 & Section 9 `(III)`,
lines 3355--3363) and Conjecture 8 (`lines 732--736` & Section 9 `(I)`, lines 3229--3310):
- `ConjectureCC11`: positive-mass Newtonian Voronets acceleration-independence conjecture.
- `conjectureCC11_affine_inhabited_and_cubic_nonvanishing`: consistency on general
  `(t, x, y)`-dependent `C²` velocity-affine constraints and explicit acceleration-dependence
  witnesses for the cubic constraint `ẋ₀ = ẏ₀³` and Appell--Hamel `ż = √(ẋ² + ẏ²)`.
- `corollary_CC`: zero vs non-zero transpositional defects for constrained systems and always-zero
  transpositional defects for unconstrained Lagrangian systems (`M = 0`, `L_j = v_j`).

All results are proved under standard Lean axioms.
-/

public section

open Filter Function Matrix Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_1402_5827

section CorollaryCCAndConjecture

/-- **Conjecture 8 (`main.tex:732--736` & Section 9 `(I)`, `main.tex:3229--3310`).**
*"The existence of mechanical systems with nonlinear constraints in the velocity must be sought
outside of the Newtonian model."*
Formalized in the canonical Voronets local normal form (Corollary 22, `voronetsFamily Φ`)
with positive-mass Newtonian kinetic energy `T μ (v) = (1/2) ∑_i μ_i v_i²` (`μ_i > 0`,
`main.tex:3252--3310`): on any open locus `U` where `Φ` is `C²`, if for every positive-mass
Newtonian kinetic energy `T μ` the acceleration-dependent constraint force
`F₁ = constraintAccelForce (T μ) (voronetsFamily Φ)` (Eq. (81)) depends only on
`(t, z, ż)` along `C²` constraint trajectories passing through `(t, (x, y, ẏ)) ∈ U` (i.e. whenever
two `C²` curves solving `ẋ_α = Φ_α(s, x, y, ẏ)` near `t` agree in `(γ t, deriv γ t)`, their
forces `F₁` agree at `t` — expressing `F₁` is independent of `ẍ, ÿ`, cf. `main.tex:3276--3277`),
then near every point of `U`, each `Φ_α` is affine in the independent velocities `ẏ`
(`Φ_α(t, x, y, ẏ) = ∑_m a_{α m}(t, x, y) ẏ_m + b_α(t, x, y)`). -/
def ConjectureCC11 : Prop :=
  ∀ (s₁ s₂ : ℕ), 0 < s₁ → 0 < s₂ →
    ∀ (U : Set (ℝ × VorPt s₁ s₂)), IsOpen U →
    ∀ (Φ : Fin s₁ → VoronetsFn s₁ s₂),
      (∀ α : Fin s₁, ContDiffOn ℝ 2 (uncurry (Φ α)) U) →
      (∀ (μ : Fin (s₁ + s₂) → ℝ), (∀ i, 0 < μ i) →
        let T : MechanicsFn s₁ s₂ := fun _ zv ↦ (1 / 2 : ℝ) * ∑ i : Fin (s₁ + s₂), μ i * zv.2 i ^ 2
        ∀ (γ₁ γ₂ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ),
          ContDiffAt ℝ 2 γ₁ t → ContDiffAt ℝ 2 γ₂ t →
          γ₁ t = γ₂ t → deriv γ₁ t = deriv γ₂ t →
          (t, (fstCoords (γ₁ t), sndCoords (γ₁ t), sndCoords (deriv γ₁ t))) ∈ U →
          (∀ᶠ s in 𝓝 t, ∀ α : Fin s₁,
            voronetsFamily Φ (Fin.castAdd s₂ α) s (γ₁ s, deriv γ₁ s) = 0) →
          (∀ᶠ s in 𝓝 t, ∀ α : Fin s₁,
            voronetsFamily Φ (Fin.castAdd s₂ α) s (γ₂ s, deriv γ₂ s) = 0) →
          constraintAccelForce T (voronetsFamily Φ) γ₁ t =
            constraintAccelForce T (voronetsFamily Φ) γ₂ t) →
      ∀ (t₀ : ℝ) (x₀ : PhaseVec s₁) (y₀ vy₀ : PhaseVec s₂),
        (t₀, (x₀, y₀, vy₀)) ∈ U →
        ∃ (V : Set (ℝ × VorPt s₁ s₂)),
          IsOpen V ∧ V ⊆ U ∧ (t₀, (x₀, y₀, vy₀)) ∈ V ∧
          ∃ (a : Fin s₁ → Fin s₂ → ℝ → PhaseVec s₁ → PhaseVec s₂ → ℝ)
            (b : Fin s₁ → ℝ → PhaseVec s₁ → PhaseVec s₂ → ℝ),
            ∀ (t : ℝ) (x : PhaseVec s₁) (y vy : PhaseVec s₂), (t, (x, y, vy)) ∈ V →
              ∀ α : Fin s₁, Φ α t (x, y, vy) = (∑ m : Fin s₂, a α m t x y * vy m) + b α t x y

/-- Unfolding equivalence for `ConjectureCC11`. -/
theorem conjectureCC11_iff :
    ConjectureCC11 ↔
      ∀ (s₁ s₂ : ℕ), 0 < s₁ → 0 < s₂ →
        ∀ (U : Set (ℝ × VorPt s₁ s₂)), IsOpen U →
        ∀ (Φ : Fin s₁ → VoronetsFn s₁ s₂),
          (∀ α : Fin s₁, ContDiffOn ℝ 2 (uncurry (Φ α)) U) →
          (∀ (μ : Fin (s₁ + s₂) → ℝ), (∀ i, 0 < μ i) →
            let T : MechanicsFn s₁ s₂ :=
              fun _ zv ↦ (1 / 2 : ℝ) * ∑ i : Fin (s₁ + s₂), μ i * zv.2 i ^ 2
            ∀ (γ₁ γ₂ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ),
              ContDiffAt ℝ 2 γ₁ t → ContDiffAt ℝ 2 γ₂ t →
              γ₁ t = γ₂ t → deriv γ₁ t = deriv γ₂ t →
              (t, (fstCoords (γ₁ t), sndCoords (γ₁ t), sndCoords (deriv γ₁ t))) ∈ U →
              (∀ᶠ s in 𝓝 t, ∀ α : Fin s₁,
                voronetsFamily Φ (Fin.castAdd s₂ α) s (γ₁ s, deriv γ₁ s) = 0) →
              (∀ᶠ s in 𝓝 t, ∀ α : Fin s₁,
                voronetsFamily Φ (Fin.castAdd s₂ α) s (γ₂ s, deriv γ₂ s) = 0) →
              constraintAccelForce T (voronetsFamily Φ) γ₁ t =
                constraintAccelForce T (voronetsFamily Φ) γ₂ t) →
          ∀ (t₀ : ℝ) (x₀ : PhaseVec s₁) (y₀ vy₀ : PhaseVec s₂),
            (t₀, (x₀, y₀, vy₀)) ∈ U →
            ∃ (V : Set (ℝ × VorPt s₁ s₂)),
              IsOpen V ∧ V ⊆ U ∧ (t₀, (x₀, y₀, vy₀)) ∈ V ∧
              ∃ (a : Fin s₁ → Fin s₂ → ℝ → PhaseVec s₁ → PhaseVec s₂ → ℝ)
                (b : Fin s₁ → ℝ → PhaseVec s₁ → PhaseVec s₂ → ℝ),
                ∀ (t : ℝ) (x : PhaseVec s₁) (y vy : PhaseVec s₂), (t, (x, y, vy)) ∈ V →
                  ∀ α : Fin s₁,
                    Φ α t (x, y, vy) = (∑ m : Fin s₂, a α m t x y * vy m) + b α t x y :=
  Iff.rfl

private lemma contDiff_toLp2 {n : ℕ∞ω} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : ContDiff ℝ n f₀) (hf₁ : ContDiff ℝ n f₁) :
    ContDiff ℝ n (fun t : ℝ ↦ (WithLp.toLp 2 ![f₀ t, f₁ t] : EuclideanSpace ℝ (Fin 2))) := by
  have heq : (fun t : ℝ ↦ (WithLp.toLp 2 ![f₀ t, f₁ t] : EuclideanSpace ℝ (Fin 2))) =
      fun t ↦ f₀ t • EuclideanSpace.single (0 : Fin 2) 1 +
        f₁ t • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext t k; fin_cases k <;> simp [EuclideanSpace.single]
  rw [heq]
  exact (hf₀.smul contDiff_const).add (hf₁.smul contDiff_const)

private lemma contDiff_toLp3 {n : ℕ∞ω} {f₀ f₁ f₂ : ℝ → ℝ}
    (hf₀ : ContDiff ℝ n f₀) (hf₁ : ContDiff ℝ n f₁) (hf₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun t : ℝ ↦ (WithLp.toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) := by
  have heq : (fun t : ℝ ↦ (WithLp.toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) =
      fun t ↦ f₀ t • EuclideanSpace.single (0 : Fin 3) 1 +
        f₁ t • EuclideanSpace.single (1 : Fin 3) 1 +
        f₂ t • EuclideanSpace.single (2 : Fin 3) 1 := by
    ext t k; fin_cases k <;> simp [EuclideanSpace.single]
  rw [heq]
  exact ((hf₀.smul contDiff_const).add (hf₁.smul contDiff_const)).add (hf₂.smul contDiff_const)

private lemma hasDerivAt_toLp2 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f₀', f₁']) t := by
  have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • EuclideanSpace.single (0 : Fin 2) 1 +
        f₁ s • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext s k; fin_cases k <;> simp [EuclideanSpace.single]
  have hvec : (WithLp.toLp 2 ![f₀', f₁'] : EuclideanSpace ℝ (Fin 2)) =
      f₀' • EuclideanSpace.single (0 : Fin 2) 1 +
        f₁' • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  rw [heq, hvec]
  exact (h₀.smul_const _).add (h₁.smul_const _)

private lemma hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![f₀', f₁', f₂']) t := by
  have heq : (fun s : ℝ ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3))) =
      fun s ↦ f₀ s • EuclideanSpace.single (0 : Fin 3) 1 +
        f₁ s • EuclideanSpace.single (1 : Fin 3) 1 +
        f₂ s • EuclideanSpace.single (2 : Fin 3) 1 := by
    ext s k; fin_cases k <;> simp [EuclideanSpace.single]
  have hvec : (WithLp.toLp 2 ![f₀', f₁', f₂'] : EuclideanSpace ℝ (Fin 3)) =
      f₀' • EuclideanSpace.single (0 : Fin 3) 1 +
        f₁' • EuclideanSpace.single (1 : Fin 3) 1 +
        f₂' • EuclideanSpace.single (2 : Fin 3) 1 := by
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  rw [heq, hvec]
  exact ((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)

/-- Consistency and non-vacuity witnesses for `ConjectureCC11`:
1. Every `C²` time- and position-dependent velocity-affine Voronets family
   `Φ_α(t, x, y, vy) = ∑_m a_{α m}(t, x, y) vy_m + b_α(t, x, y)` satisfies BOTH the
   acceleration-independence hypothesis of `ConjectureCC11` (for any Lagrangian `L₀`, and in
   particular every `T μ`) and the local velocity-affine conclusion on `U`.
2. For the cubic nonlinear constraint `Φ₀(v₁) = v₁³` on `U = univ`, the curves
   `γ₁(s) = (2 + 8 (s - 1), 1 + 2 (s - 1))` and `γ₂(s) = (2 s⁴, s²)` satisfy the constraint
   everywhere and agree in `(γ 1, deriv γ 1)`, yet have distinct forces
   `F₁(γ₁, 1) 1 = 0 ≠ -192 μ₀ = F₁(γ₂, 1) 1` for every `μ₀ > 0`.
3. For the Appell--Hamel nonlinear constraint `Φ₀(vx, vy) = √(vx² + vy²)` on
   `U = {p | 0 < vx² + vy²}`, the curves `γ₁(s) = (s, s, -1)` and `γ₂(s) = (s, sin s, -cos s)`
   stay in `U`, satisfy the constraint everywhere, and agree at `t = 0`, yet
   `F₁(γ₁, 0) 2 = 0 ≠ -μ₀ = F₁(γ₂, 0) 2` for every `μ₀ > 0`. -/
theorem conjectureCC11_affine_inhabited_and_cubic_nonvanishing :
    (∀ (s₁ s₂ : ℕ) (U : Set (ℝ × VorPt s₁ s₂))
      (a : Fin s₁ → Fin s₂ → ℝ → PhaseVec s₁ → PhaseVec s₂ → ℝ)
      (b : Fin s₁ → ℝ → PhaseVec s₁ → PhaseVec s₂ → ℝ),
      let Φ : Fin s₁ → VoronetsFn s₁ s₂ :=
        fun α t q ↦ (∑ m : Fin s₂, a α m t q.1 q.2.1 * q.2.2 m) + b α t q.1 q.2.1
      IsOpen U →
      (∀ α : Fin s₁, ContDiffOn ℝ 2 (uncurry (Φ α)) U) →
      (∀ (L₀ : MechanicsFn s₁ s₂) (γ₁ γ₂ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ),
        ContDiffAt ℝ 2 γ₁ t → ContDiffAt ℝ 2 γ₂ t →
        γ₁ t = γ₂ t → deriv γ₁ t = deriv γ₂ t →
        (t, (fstCoords (γ₁ t), sndCoords (γ₁ t), sndCoords (deriv γ₁ t))) ∈ U →
        constraintAccelForce L₀ (voronetsFamily Φ) γ₁ t =
          constraintAccelForce L₀ (voronetsFamily Φ) γ₂ t) ∧
      (∀ t x y vy α, Φ α t (x, y, vy) = (∑ m : Fin s₂, a α m t x y * vy m) + b α t x y)) ∧
    (let Φ : Fin 1 → VoronetsFn 1 1 := fun _ _ q ↦ q.2.2 0 ^ 3
     let γ₁ : ℝ → PhaseVec 2 := fun s ↦ WithLp.toLp 2 ![2 + 8 * (s - 1), 1 + 2 * (s - 1)]
     let γ₂ : ℝ → PhaseVec 2 := fun s ↦ WithLp.toLp 2 ![2 * s ^ 4, s ^ 2]
     ContDiff ℝ 2 γ₁ ∧ ContDiff ℝ 2 γ₂ ∧ γ₁ 1 = γ₂ 1 ∧ deriv γ₁ 1 = deriv γ₂ 1 ∧
     (∀ s : ℝ, voronetsFamily Φ (Fin.castAdd 1 0) s (γ₁ s, deriv γ₁ s) = 0) ∧
     (∀ s : ℝ, voronetsFamily Φ (Fin.castAdd 1 0) s (γ₂ s, deriv γ₂ s) = 0) ∧
     ∀ (μ : Fin 2 → ℝ), 0 < μ 0 →
       let T : MechanicsFn 1 1 := fun _ zv ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, μ i * zv.2 i ^ 2
       constraintAccelForce T (voronetsFamily Φ) γ₁ 1 1 = 0 ∧
       constraintAccelForce T (voronetsFamily Φ) γ₂ 1 1 = -192 * μ 0 ∧
       constraintAccelForce T (voronetsFamily Φ) γ₁ 1 1 ≠
         constraintAccelForce T (voronetsFamily Φ) γ₂ 1 1) ∧
    (let Φ : Fin 1 → VoronetsFn 1 2 := fun _ _ q ↦ √(q.2.2 0 ^ 2 + q.2.2 1 ^ 2)
     let U : Set (ℝ × VorPt 1 2) := {p | 0 < p.2.2.2 0 ^ 2 + p.2.2.2 1 ^ 2}
     let γ₁ : ℝ → PhaseVec 3 := fun s ↦ WithLp.toLp 2 ![s, s, -1]
     let γ₂ : ℝ → PhaseVec 3 := fun s ↦ WithLp.toLp 2 ![s, Real.sin s, -Real.cos s]
     IsOpen U ∧ (∀ α : Fin 1, ContDiffOn ℝ 2 (uncurry (Φ α)) U) ∧
     ContDiff ℝ 2 γ₁ ∧ ContDiff ℝ 2 γ₂ ∧ γ₁ 0 = γ₂ 0 ∧ deriv γ₁ 0 = deriv γ₂ 0 ∧
     (∀ s : ℝ, (s, (fstCoords (s₁ := 1) (s₂ := 2) (γ₁ s),
       sndCoords (s₁ := 1) (s₂ := 2) (γ₁ s), sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₁ s))) ∈ U) ∧
     (∀ s : ℝ, (s, (fstCoords (s₁ := 1) (s₂ := 2) (γ₂ s),
       sndCoords (s₁ := 1) (s₂ := 2) (γ₂ s), sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₂ s))) ∈ U) ∧
     (∀ s : ℝ, voronetsFamily Φ (Fin.castAdd 2 0) s (γ₁ s, deriv γ₁ s) = 0) ∧
     (∀ s : ℝ, voronetsFamily Φ (Fin.castAdd 2 0) s (γ₂ s, deriv γ₂ s) = 0) ∧
     ∀ (μ : Fin 3 → ℝ), 0 < μ 0 →
       let T : MechanicsFn 1 2 := fun _ zv ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, μ i * zv.2 i ^ 2
       constraintAccelForce T (voronetsFamily Φ) γ₁ 0 2 = 0 ∧
       constraintAccelForce T (voronetsFamily Φ) γ₂ 0 2 = -μ 0 ∧
       constraintAccelForce T (voronetsFamily Φ) γ₁ 0 2 ≠
         constraintAccelForce T (voronetsFamily Φ) γ₂ 0 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂ U a b Φ hU hΦ_cd
    refine ⟨fun L₀ γ₁ γ₂ t hγ₁ hγ₂ hpos hvel hmem ↦ ?_, fun t x y vy α ↦ rfl⟩
    have hg_eq (α : Fin s₁) (k : Fin (s₁ + s₂)) (s : ℝ) (z vz : PhaseVec (s₁ + s₂)) :
        velPartial (voronetsFamily Φ (Fin.castAdd s₂ α)) s z vz k =
          Fin.addCases (fun β ↦ if β = α then (1 : ℝ) else 0)
            (fun r ↦ -a α r s (fstCoords z) (sndCoords z)) k := by
      refine Fin.addCases (fun β ↦ ?_) (fun r ↦ ?_) k
      · rw [Fin.addCases_left]
        let L : PhaseVec s₂ →L[ℝ] ℝ := ∑ m : Fin s₂,
          a α m s (fstCoords z) (sndCoords z) • (EuclideanSpace.proj m : PhaseVec s₂ →L[ℝ] ℝ)
        have hlin : (fun vy' : PhaseVec s₂ ↦
            Φ α s (fstCoords z, sndCoords z, vy')) =
            fun vy' ↦ L vy' + b α s (fstCoords z) (sndCoords z) := by
          ext vy'; simp [Φ, L]
        have hdiff : DifferentiableAt ℝ
            (fun vy' ↦ Φ α s (fstCoords z, sndCoords z, vy')) (sndCoords vz) := by
          rw [hlin]
          exact L.differentiableAt.add_const _
        exact velPartial_voronetsFamily_castAdd_castAdd hdiff β
      · rw [Fin.addCases_right]
        let L : PhaseVec s₂ →L[ℝ] ℝ := ∑ m : Fin s₂,
          a α m s (fstCoords z) (sndCoords z) • (EuclideanSpace.proj m : PhaseVec s₂ →L[ℝ] ℝ)
        have hlin : (fun vy' : PhaseVec s₂ ↦
            Φ α s (fstCoords z, sndCoords z, vy')) =
            fun vy' ↦ L vy' + b α s (fstCoords z) (sndCoords z) := by
          ext vy'; simp [Φ, L]
        have hdiff : DifferentiableAt ℝ
            (fun vy' ↦ Φ α s (fstCoords z, sndCoords z, vy')) (sndCoords vz) := by
          rw [hlin]
          exact L.differentiableAt.add_const _
        rw [velPartial_voronetsFamily_castAdd_natAdd hdiff r, voronetsVelYPartial_apply, hlin,
          (L.hasFDerivAt.add_const _).fderiv]
        simp [L, PiLp.proj_apply, EuclideanSpace.single, eq_comm]
    have hΦ1 : ∀ α : Fin s₁, ContDiffAt ℝ 2 (uncurry (Φ α))
        (t, (fstCoords (γ₁ t), sndCoords (γ₁ t), sndCoords (deriv γ₁ t))) :=
      fun α ↦ (hΦ_cd α _ hmem).contDiffAt (hU.mem_nhds hmem)
    have hmem2 : (t, (fstCoords (γ₂ t), sndCoords (γ₂ t), sndCoords (deriv γ₂ t))) ∈ U := by
      simpa [hpos, hvel] using hmem
    have hΦ2 : ∀ α : Fin s₁, ContDiffAt ℝ 2 (uncurry (Φ α))
        (t, (fstCoords (γ₂ t), sndCoords (γ₂ t), sndCoords (deriv γ₂ t))) :=
      fun α ↦ (hΦ_cd α _ hmem2).contDiffAt (hU.mem_nhds hmem2)
    ext k
    rw [voronetsAccelForce_eq_Kk01 L₀ Φ hγ₁ hΦ1 k, voronetsAccelForce_eq_Kk01 L₀ Φ hγ₂ hΦ2 k]
    have hv0 (γ : ℝ → PhaseVec (s₁ + s₂)) (α : Fin s₁) (j : Fin (s₁ + s₂)) :
        velPartial (fun s zv ↦
          velPartial (voronetsFamily Φ (Fin.castAdd s₂ α)) s zv.1 zv.2 k)
          t (γ t) (deriv γ t) j = 0 := by
      have hfn : (fun u : PhaseVec (s₁ + s₂) ↦
          velPartial (voronetsFamily Φ (Fin.castAdd s₂ α)) t (γ t) u k) =
          fun _ ↦ Fin.addCases (fun β ↦ if β = α then (1 : ℝ) else 0)
            (fun r ↦ -a α r t (fstCoords (γ t)) (sndCoords (γ t))) k := by
        ext u; exact hg_eq α k t (γ t) u
      rw [velPartial_apply, hfn, fderiv_const_apply]
      rfl
    simp only [hv0, zero_mul, Finset.sum_const_zero, zero_add, hpos, hvel]
  · intro Φ γ₁ γ₂
    have hγ₁_cd : ContDiff ℝ 2 γ₁ := contDiff_toLp2
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hγ₂_cd : ContDiff ℝ 2 γ₂ := contDiff_toLp2
      (contDiff_const.mul (contDiff_id.pow 4)) (contDiff_id.pow 2)
    have hγ₁_d (t : ℝ) : deriv γ₁ t = WithLp.toLp 2 ![8, 2] := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ 2 + 8 * (s - 1)) 8 t := by
        have hs : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
        exact (hs.const_mul (8 : ℝ)).const_add 2 |>.congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * (s - 1)) 2 t := by
        have hs : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
        exact (hs.const_mul (2 : ℝ)).const_add 1 |>.congr_deriv (by ring)
      exact (hasDerivAt_toLp2 hd0 hd1).deriv
    have hγ₂_d (t : ℝ) : deriv γ₂ t = WithLp.toLp 2 ![8 * t ^ 3, 2 * t] := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 4) (8 * t ^ 3) t := by
        convert ((hasDerivAt_pow 4 t).const_mul (2 : ℝ)) using 1; ring
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      exact (hasDerivAt_toLp2 hd0 hd1).deriv
    have hpos_eq : γ₁ 1 = γ₂ 1 := by ext k; fin_cases k <;> norm_num [γ₁, γ₂]
    have hvel_eq : deriv γ₁ 1 = deriv γ₂ 1 := by
      rw [hγ₁_d, hγ₂_d]; ext k; fin_cases k <;> norm_num
    have hcon₁ (s : ℝ) : voronetsFamily Φ (Fin.castAdd 1 0) s (γ₁ s, deriv γ₁ s) = 0 := by
      rw [voronetsFamily_castAdd]; simp [Φ, sndCoords_apply, hγ₁_d]; norm_num
    have hcon₂ (s : ℝ) : voronetsFamily Φ (Fin.castAdd 1 0) s (γ₂ s, deriv γ₂ s) = 0 := by
      rw [voronetsFamily_castAdd]; simp [Φ, sndCoords_apply, hγ₂_d]; ring
    refine ⟨hγ₁_cd, hγ₂_cd, hpos_eq, hvel_eq, hcon₁, hcon₂, fun μ hμ₀ ↦ ?_⟩
    dsimp only
    let T : MechanicsFn 1 1 := fun _ zv ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, μ i * zv.2 i ^ 2
    have hΦ_cd : ∀ α : Fin 1, ContDiff ℝ 2 (uncurry (Φ α)) := fun α ↦ by
      have heq : uncurry (Φ α) = fun p : ℝ × VorPt 1 1 ↦ p.2.2.2 0 ^ 3 := rfl
      rw [heq]
      exact ((EuclideanSpace.proj (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ).contDiff.comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).pow 3
    have hdΦ (γ : ℝ → PhaseVec 2) : ∀ α : Fin 1, DifferentiableAt ℝ
        (fun vy' ↦ Φ α 1 (fstCoords (s₁ := 1) (s₂ := 1) (γ 1),
          sndCoords (s₁ := 1) (s₂ := 1) (γ 1), vy'))
        (sndCoords (s₁ := 1) (s₂ := 1) (deriv γ 1)) := fun α ↦
      differentiableAt_voronets_vy ((hΦ_cd α).contDiffAt.differentiableAt two_ne_zero)
    have hL : voronetsFamily Φ (Fin.castAdd 1 0) = fun _ zv ↦ zv.2 0 - zv.2 1 ^ 3 := by
      ext s ⟨z, vz⟩; rw [voronetsFamily_castAdd]; simp [Φ, sndCoords_apply]
    have hvelT (γ : ℝ → PhaseVec 2) (h0 : deriv γ 1 0 = 8) :
        velPartial T 1 (γ 1) (deriv γ 1) (Fin.castAdd 1 0) = 8 * μ 0 := by
      let projE : Fin 2 → PhaseVec 2 →L[ℝ] ℝ := fun m ↦ EuclideanSpace.proj m
      have hfd : HasFDerivAt (fun u : PhaseVec 2 ↦ T 1 (γ 1, u))
          ((μ 0 * deriv γ 1 0) • projE 0 + (μ 1 * deriv γ 1 1) • projE 1) (deriv γ 1) := by
        have hp0 : HasFDerivAt (fun u : PhaseVec 2 ↦ u 0 ^ 2)
            ((2 * deriv γ 1 0) • projE 0) (deriv γ 1) := by
          simpa [two_mul, smul_smul, mul_comm, projE] using (projE 0).hasFDerivAt.pow 2
        have hp1 : HasFDerivAt (fun u : PhaseVec 2 ↦ u 1 ^ 2)
            ((2 * deriv γ 1 1) • projE 1) (deriv γ 1) := by
          simpa [two_mul, smul_smul, mul_comm, projE] using (projE 1).hasFDerivAt.pow 2
        have heq : (fun u : PhaseVec 2 ↦ T 1 (γ 1, u)) =
            fun u ↦ (1 / 2 : ℝ) * (μ 0 * u 0 ^ 2 + μ 1 * u 1 ^ 2) := by
          ext u; simp [T, Fin.sum_univ_two]
        rw [heq]
        refine (((hp0.const_mul (μ 0)).add (hp1.const_mul (μ 1))).const_mul
          (1 / 2 : ℝ)).congr_fderiv ?_
        ext w; simp [projE]; ring
      rw [velPartial_apply, hfd.fderiv]
      simp [projE, h0, EuclideanSpace.single, mul_comm]
    have hv_cub (γ : ℝ → PhaseVec 2) (s : ℝ) :
        velPartial (fun _ zv ↦ zv.2 0 - zv.2 1 ^ 3) s (γ s) (deriv γ s) 1 =
          -3 * deriv γ s 1 ^ 2 := by
      let projE : Fin 2 → PhaseVec 2 →L[ℝ] ℝ := fun m ↦ EuclideanSpace.proj m
      have h3 : HasFDerivAt (fun u : PhaseVec 2 ↦ u 1 ^ 3)
          (((3 : ℕ) * deriv γ s 1 ^ 2) • projE 1) (deriv γ s) := by
        simpa [smul_smul, mul_comm, projE] using (projE 1).hasFDerivAt.pow 3
      have hfd : HasFDerivAt (fun u : PhaseVec 2 ↦ u 0 - u 1 ^ 3)
          (projE 0 - (3 * deriv γ s 1 ^ 2) • projE 1) (deriv γ s) := by
        refine ((projE 0).hasFDerivAt.sub h3).congr_fderiv ?_
        ext w; simp [projE]
      rw [velPartial_apply, hfd.fderiv]; simp [projE, EuclideanSpace.single]
    have hp_cub (γ : ℝ → PhaseVec 2) (t : ℝ) :
        posPartial (fun _ zv ↦ zv.2 0 - zv.2 1 ^ 3) t (γ t) (deriv γ t) 1 = 0 := by
      rw [posPartial_apply]
      change (fderiv ℝ (fun _ : PhaseVec 2 ↦ deriv γ t 0 - deriv γ t 1 ^ 3) (γ t))
        (EuclideanSpace.single 1 1) = 0
      rw [fderiv_const_apply]; rfl
    have hF1_zero : constraintAccelForce T (voronetsFamily Φ) γ₁ 1 1 = 0 := by
      rw [voronetsAccelForce_eq_eulerLagrange_sum T Φ (hdΦ γ₁) 1, Fin.sum_univ_one]
      have hEL : eulerLagrange (voronetsFamily Φ (Fin.castAdd 1 0)) γ₁ 1 1 = 0 := by
        rw [hL, eulerLagrange_def]; dsimp only
        have hvc : (fun s ↦ velPartial (fun _ zv ↦ zv.2 0 - zv.2 1 ^ 3) s (γ₁ s) (deriv γ₁ s) 1) =
            fun _ ↦ -12 := by
          ext s; rw [hv_cub]; simp [hγ₁_d]; norm_num
        rw [hvc, deriv_const, hp_cub, sub_zero]
      change eulerLagrange (voronetsFamily Φ (Fin.castAdd 1 0)) γ₁ 1 1 *
        velPartial T 1 (γ₁ 1) (deriv γ₁ 1) (Fin.castAdd 1 0) = 0
      rw [hEL, zero_mul]
    have hF2_val : constraintAccelForce T (voronetsFamily Φ) γ₂ 1 1 = -192 * μ 0 := by
      rw [voronetsAccelForce_eq_eulerLagrange_sum T Φ (hdΦ γ₂) 1, Fin.sum_univ_one]
      have hEL : eulerLagrange (voronetsFamily Φ (Fin.castAdd 1 0)) γ₂ 1 1 = -24 := by
        rw [hL, eulerLagrange_def]; dsimp only
        have hvc : (fun s ↦ velPartial (fun _ zv ↦ zv.2 0 - zv.2 1 ^ 3) s (γ₂ s) (deriv γ₂ s) 1) =
            fun s ↦ -12 * s ^ 2 := by
          ext s; rw [hv_cub]; simp [hγ₂_d]; ring
        rw [hvc, hp_cub, sub_zero]
        have hd : HasDerivAt (fun s : ℝ ↦ -12 * s ^ 2) (-24 : ℝ) 1 := by
          convert ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (-12 : ℝ)) using 1; norm_num
        exact hd.deriv
      have h0 : deriv γ₂ 1 0 = 8 := by simp [hγ₂_d]
      change eulerLagrange (voronetsFamily Φ (Fin.castAdd 1 0)) γ₂ 1 1 *
        velPartial T 1 (γ₂ 1) (deriv γ₂ 1) (Fin.castAdd 1 0) = -192 * μ 0
      rw [hEL, hvelT γ₂ h0]; ring
    exact ⟨hF1_zero, hF2_val, by rw [hF1_zero, hF2_val]; linarith⟩
  · intro Φ U γ₁ γ₂
    have hU_open : IsOpen U := isOpen_lt continuous_const
      (((EuclideanSpace.proj (0 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ).continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).pow 2 |>.add
        (((EuclideanSpace.proj (1 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ).continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).pow 2))
    have hΦ_cd : ∀ α : Fin 1, ContDiffOn ℝ 2 (uncurry (Φ α)) U := fun α ↦ by
      have heq : uncurry (Φ α) = fun p : ℝ × VorPt 1 2 ↦
          √(p.2.2.2 0 ^ 2 + p.2.2.2 1 ^ 2) := rfl
      rw [heq]
      have hcd : ContDiff ℝ 2 (fun p : ℝ × VorPt 1 2 ↦ p.2.2.2 0 ^ 2 + p.2.2.2 1 ^ 2) :=
        (((EuclideanSpace.proj (0 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ).contDiff.comp
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).pow 2).add
        (((EuclideanSpace.proj (1 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ).contDiff.comp
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).pow 2)
      exact fun p hp ↦ (hcd.contDiffAt.sqrt (ne_of_gt hp)).contDiffWithinAt
    have hγ₁_cd : ContDiff ℝ 2 γ₁ := contDiff_toLp3 contDiff_id contDiff_id contDiff_const
    have hγ₂_cd : ContDiff ℝ 2 γ₂ :=
      contDiff_toLp3 contDiff_id Real.contDiff_sin Real.contDiff_cos.neg
    have hγ₁_d (t : ℝ) : deriv γ₁ t = WithLp.toLp 2 ![1, 1, 0] :=
      (hasDerivAt_toLp3 (hasDerivAt_id t) (hasDerivAt_id t) (hasDerivAt_const t (-1 : ℝ))).deriv
    have hγ₂_d (t : ℝ) : deriv γ₂ t = WithLp.toLp 2 ![1, Real.cos t, Real.sin t] := by
      have hd2 : HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin t) t :=
        ((Real.hasDerivAt_cos t).neg).congr_deriv (by ring)
      exact (hasDerivAt_toLp3 (hasDerivAt_id t) (Real.hasDerivAt_sin t) hd2).deriv
    have hpos_eq : γ₁ 0 = γ₂ 0 := by ext k; fin_cases k <;> simp [γ₁, γ₂]
    have hvel_eq : deriv γ₁ 0 = deriv γ₂ 0 := by
      rw [hγ₁_d, hγ₂_d]; ext k; fin_cases k <;> simp
    have hU₁ (s : ℝ) : (s, (fstCoords (s₁ := 1) (s₂ := 2) (γ₁ s),
        sndCoords (s₁ := 1) (s₂ := 2) (γ₁ s),
        sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₁ s))) ∈ U := by
      change 0 < sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₁ s) 0 ^ 2 +
        sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₁ s) 1 ^ 2
      simp [sndCoords_apply, hγ₁_d]
    have hU₂ (s : ℝ) : (s, (fstCoords (s₁ := 1) (s₂ := 2) (γ₂ s),
        sndCoords (s₁ := 1) (s₂ := 2) (γ₂ s),
        sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₂ s))) ∈ U := by
      change 0 < sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₂ s) 0 ^ 2 +
        sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₂ s) 1 ^ 2
      simp [sndCoords_apply, hγ₂_d, Real.cos_sq_add_sin_sq]
    have hcon₁ (s : ℝ) : voronetsFamily Φ (Fin.castAdd 2 0) s (γ₁ s, deriv γ₁ s) = 0 := by
      rw [voronetsFamily_castAdd]; simp [Φ, sndCoords_apply, hγ₁_d]
    have hcon₂ (s : ℝ) : voronetsFamily Φ (Fin.castAdd 2 0) s (γ₂ s, deriv γ₂ s) = 0 := by
      rw [voronetsFamily_castAdd]
      simp [Φ, sndCoords_apply, hγ₂_d, Real.cos_sq_add_sin_sq]
    refine ⟨hU_open, hΦ_cd, hγ₁_cd, hγ₂_cd, hpos_eq, hvel_eq, hU₁, hU₂, hcon₁, hcon₂,
      fun μ hμ₀ ↦ ?_⟩
    dsimp only
    let T : MechanicsFn 1 2 := fun _ zv ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, μ i * zv.2 i ^ 2
    have hdΦ₁ : ∀ α : Fin 1, DifferentiableAt ℝ
        (fun vy' ↦ Φ α 0 (fstCoords (s₁ := 1) (s₂ := 2) (γ₁ 0),
          sndCoords (s₁ := 1) (s₂ := 2) (γ₁ 0), vy'))
        (sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₁ 0)) := fun α ↦
      differentiableAt_voronets_vy
        (((hΦ_cd α _ (hU₁ 0)).contDiffAt (hU_open.mem_nhds (hU₁ 0))).differentiableAt two_ne_zero)
    have hdΦ₂ : ∀ α : Fin 1, DifferentiableAt ℝ
        (fun vy' ↦ Φ α 0 (fstCoords (s₁ := 1) (s₂ := 2) (γ₂ 0),
          sndCoords (s₁ := 1) (s₂ := 2) (γ₂ 0), vy'))
        (sndCoords (s₁ := 1) (s₂ := 2) (deriv γ₂ 0)) := fun α ↦
      differentiableAt_voronets_vy
        (((hΦ_cd α _ (hU₂ 0)).contDiffAt (hU_open.mem_nhds (hU₂ 0))).differentiableAt two_ne_zero)
    have hL : voronetsFamily Φ (Fin.castAdd 2 0) =
        fun _ zv ↦ zv.2 0 - √(zv.2 1 ^ 2 + zv.2 2 ^ 2) := by
      ext s ⟨z, vz⟩; rw [voronetsFamily_castAdd]; simp [Φ, sndCoords_apply]
    have hv_ah (v : PhaseVec 3) (hne : v 1 ^ 2 + v 2 ^ 2 ≠ 0) (s : ℝ) (z : PhaseVec 3) :
        velPartial (fun _ zv ↦ zv.2 0 - √(zv.2 1 ^ 2 + zv.2 2 ^ 2)) s z v 2 =
          -v 2 / √(v 1 ^ 2 + v 2 ^ 2) := by
      let projE : Fin 3 → PhaseVec 3 →L[ℝ] ℝ := fun m ↦ EuclideanSpace.proj m
      have hp1 : HasFDerivAt (fun u : PhaseVec 3 ↦ u 1 ^ 2) ((2 * v 1) • projE 1) v := by
        simpa [two_mul, smul_smul, mul_comm, projE] using (projE 1).hasFDerivAt.pow 2
      have hp2 : HasFDerivAt (fun u : PhaseVec 3 ↦ u 2 ^ 2) ((2 * v 2) • projE 2) v := by
        simpa [two_mul, smul_smul, mul_comm, projE] using (projE 2).hasFDerivAt.pow 2
      have hsq : HasFDerivAt (fun u : PhaseVec 3 ↦ √(u 1 ^ 2 + u 2 ^ 2))
          ((v 1 / √(v 1 ^ 2 + v 2 ^ 2)) • projE 1 +
            (v 2 / √(v 1 ^ 2 + v 2 ^ 2)) • projE 2) v := by
        refine ((hp1.add hp2).sqrt hne).congr_fderiv ?_
        ext w; simp [projE]; ring
      have hfd : HasFDerivAt (fun u : PhaseVec 3 ↦ u 0 - √(u 1 ^ 2 + u 2 ^ 2))
          (projE 0 - ((v 1 / √(v 1 ^ 2 + v 2 ^ 2)) • projE 1 +
            (v 2 / √(v 1 ^ 2 + v 2 ^ 2)) • projE 2)) v :=
        (projE 0).hasFDerivAt.sub hsq
      rw [velPartial_apply]
      change (fderiv ℝ (fun u : PhaseVec 3 ↦ u 0 - √(u 1 ^ 2 + u 2 ^ 2)) v)
        (EuclideanSpace.single 2 1) = _
      rw [hfd.fderiv]; simp [projE, EuclideanSpace.single, neg_div]
    have hp_ah (γ : ℝ → PhaseVec 3) (t : ℝ) :
        posPartial (fun _ zv ↦ zv.2 0 - √(zv.2 1 ^ 2 + zv.2 2 ^ 2)) t (γ t) (deriv γ t) 2 = 0 := by
      rw [posPartial_apply]
      change (fderiv ℝ (fun _ : PhaseVec 3 ↦
        deriv γ t 0 - √(deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2)) (γ t))
        (EuclideanSpace.single 2 1) = 0
      rw [fderiv_const_apply]; rfl
    have hvelT₂ : velPartial T 0 (γ₂ 0) (deriv γ₂ 0) (Fin.castAdd 2 0) = μ 0 := by
      let projE : Fin 3 → PhaseVec 3 →L[ℝ] ℝ := fun m ↦ EuclideanSpace.proj m
      have hp0 : HasFDerivAt (fun u : PhaseVec 3 ↦ u 0 ^ 2)
          ((2 * deriv γ₂ 0 0) • projE 0) (deriv γ₂ 0) := by
        simpa [two_mul, smul_smul, mul_comm, projE] using (projE 0).hasFDerivAt.pow 2
      have hp1 : HasFDerivAt (fun u : PhaseVec 3 ↦ u 1 ^ 2)
          ((2 * deriv γ₂ 0 1) • projE 1) (deriv γ₂ 0) := by
        simpa [two_mul, smul_smul, mul_comm, projE] using (projE 1).hasFDerivAt.pow 2
      have hp2 : HasFDerivAt (fun u : PhaseVec 3 ↦ u 2 ^ 2)
          ((2 * deriv γ₂ 0 2) • projE 2) (deriv γ₂ 0) := by
        simpa [two_mul, smul_smul, mul_comm, projE] using (projE 2).hasFDerivAt.pow 2
      have heq : (fun u : PhaseVec 3 ↦ T 0 (γ₂ 0, u)) =
          fun u ↦ (1 / 2 : ℝ) * (μ 0 * u 0 ^ 2 + μ 1 * u 1 ^ 2 + μ 2 * u 2 ^ 2) := by
        ext u; simp [T, Fin.sum_univ_three]
      have hfd : HasFDerivAt (fun u : PhaseVec 3 ↦ T 0 (γ₂ 0, u))
          ((μ 0 * deriv γ₂ 0 0) • projE 0 + (μ 1 * deriv γ₂ 0 1) • projE 1 +
            (μ 2 * deriv γ₂ 0 2) • projE 2) (deriv γ₂ 0) := by
        rw [heq]
        refine ((((hp0.const_mul (μ 0)).add (hp1.const_mul (μ 1))).add
          (hp2.const_mul (μ 2))).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
        ext w; simp [projE]; ring
      rw [velPartial_apply, hfd.fderiv]
      simp [projE, hγ₂_d, EuclideanSpace.single]
    have hF1_zero : constraintAccelForce T (voronetsFamily Φ) γ₁ 0 2 = 0 := by
      rw [voronetsAccelForce_eq_eulerLagrange_sum T Φ hdΦ₁ 2, Fin.sum_univ_one]
      have hEL : eulerLagrange (voronetsFamily Φ (Fin.castAdd 2 0)) γ₁ 0 2 = 0 := by
        rw [hL, eulerLagrange_def]; dsimp only
        have hvc : (fun s ↦ velPartial (fun _ zv ↦ zv.2 0 - √(zv.2 1 ^ 2 + zv.2 2 ^ 2))
            s (γ₁ s) (deriv γ₁ s) 2) = fun _ ↦ 0 := by
          ext s
          have hne : deriv γ₁ s 1 ^ 2 + deriv γ₁ s 2 ^ 2 ≠ 0 := by simp [hγ₁_d]
          rw [hv_ah _ hne]; simp [hγ₁_d]
        rw [hvc, deriv_const, hp_ah, sub_zero]
      change eulerLagrange (voronetsFamily Φ (Fin.castAdd 2 0)) γ₁ 0 2 *
        velPartial T 0 (γ₁ 0) (deriv γ₁ 0) (Fin.castAdd 2 0) = 0
      rw [hEL, zero_mul]
    have hF2_val : constraintAccelForce T (voronetsFamily Φ) γ₂ 0 2 = -μ 0 := by
      rw [voronetsAccelForce_eq_eulerLagrange_sum T Φ hdΦ₂ 2, Fin.sum_univ_one]
      have hEL : eulerLagrange (voronetsFamily Φ (Fin.castAdd 2 0)) γ₂ 0 2 = -1 := by
        rw [hL, eulerLagrange_def]; dsimp only
        have hvc : (fun s ↦ velPartial (fun _ zv ↦ zv.2 0 - √(zv.2 1 ^ 2 + zv.2 2 ^ 2))
            s (γ₂ s) (deriv γ₂ s) 2) = fun s ↦ -Real.sin s := by
          ext s
          have hsq : deriv γ₂ s 1 ^ 2 + deriv γ₂ s 2 ^ 2 = 1 := by
            simp [hγ₂_d, Real.cos_sq_add_sin_sq]
          rw [hv_ah _ (by rw [hsq]; exact one_ne_zero), hsq, Real.sqrt_one, div_one]
          simp [hγ₂_d]
        rw [hvc, hp_ah, sub_zero]
        simp
      change eulerLagrange (voronetsFamily Φ (Fin.castAdd 2 0)) γ₂ 0 2 *
        velPartial T 0 (γ₂ 0) (deriv γ₂ 0) (Fin.castAdd 2 0) = -μ 0
      rw [hEL, hvelT₂]; ring
    exact ⟨hF1_zero, hF2_val, by rw [hF1_zero, hF2_val]; linarith⟩

/-- **Corollary 7 (`main.tex:720--725` & Section 9 `(III)`, `main.tex:3355--3363`).**
1. For constrained mechanical systems, virtual variations (Eqs. (13), (17))
   can produce **zero** transpositional defects under Chetaev admissibility (`ChetaevCondition`,
   e.g., the planar circle under `L₂ = d/dt arctan(x/y)`), AND can produce **non-zero**
   transpositional defects (both in the planar circle under `L₂ = -y ẋ + x ẏ`, where Chetaev
   admissibility on the circle forces `ẏ δx - ẋ δy = 0` so non-zero defects arise from
   off-Chetaev virtual variations Eq. (13), and in the nonlinear nonholonomic Appell--Hamel
   system `ż - a √(ẋ² + ẏ²) = 0`, where genuine Chetaev-admissible zero-endpoint virtual
   variations produce non-zero transpositional defects), even for the same constrained system
   under different auxiliary functions `L_{M+1}, ..., L_N`.
2. For unconstrained Lagrangian systems (`M = 0`, `L_j = v_j`), `W₁ = 1`, `Ω₁ = 0`, `A = 0`, and
   every virtual variation satisfies `SatisfiesTranspositionalRel A δx δv t ↔
   transpositionalDefect δx δv t = 0` (the transpositional relations always vanish). -/
theorem corollary_CC :
    -- Part 1a: Constrained system with zero transpositional defect (Example 2(b), `N = 2, M = 1`)
    (∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 γ ∧
      (∀ t : ℝ, γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) ∧
      (∀ t : ℝ, IsUnit (velocityJacobian ex2FamB t (γ t) (deriv γ t)).det) ∧
      (∀ t : ℝ, ex2L1 t (γ t, deriv γ t) = 0) ∧
      (∀ t : ℝ, velocityJacobian ex2FamB t (γ t) (deriv γ t) * A t =
        eulerLagrangeMatrix ex2FamB γ t) ∧
      (∀ (δx δv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        SatisfiesTranspositionalRel A δx δv t → transpositionalDefect δx δv t = 0) ∧
      (∃ (δx δv : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContDiff ℝ 2 δx ∧ ContDiff ℝ 2 δv ∧ δx 0 = 0 ∧ δx 1 = 0 ∧
        (∀ t : ℝ, ChetaevCondition (fun _ : Fin 1 ↦ ex2L1) t (γ t) (deriv γ t) (δx t)) ∧
        (∀ t : ℝ, SatisfiesTranspositionalRel A δx δv t) ∧
        transpositionalDefect δx δv (1 / 2) = 0)) ∧
    -- Part 1b: Same system with non-zero transpositional defect (Example 2(a), Eq. (59))
    (∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 γ ∧
      (∀ t : ℝ, γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) ∧
      (∀ t : ℝ, IsUnit (velocityJacobian ex2FamA t (γ t) (deriv γ t)).det) ∧
      (∀ t : ℝ, ex2L1 t (γ t, deriv γ t) = 0) ∧
      (∀ t : ℝ, velocityJacobian ex2FamA t (γ t) (deriv γ t) * A t =
        eulerLagrangeMatrix ex2FamA γ t) ∧
      (∃ (δx δv : ℝ → EuclideanSpace ℝ (Fin 2)),
        ContDiff ℝ 2 δx ∧ ContDiff ℝ 2 δv ∧ δx 0 = 0 ∧ δx 1 = 0 ∧
        (∀ t : ℝ, SatisfiesTranspositionalRel A δx δv t) ∧
        transpositionalDefect δx δv (1 / 2) ≠ 0)) ∧
    -- Part 1c: Nonlinear nonholonomic system (Appell--Hamel) with non-zero transpositional defect
    (∃ (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 2 γ ∧
      (∀ t : ℝ, 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ∧
      (∀ t : ℝ, IsUnit (velocityJacobian (appellHamelFamilyOne 1) t (γ t) (deriv γ t)).det) ∧
      (∀ t : ℝ, appellHamelConstraint 1 t (γ t, deriv γ t) = 0) ∧
      (∀ t : ℝ, velocityJacobian (appellHamelFamilyOne 1) t (γ t) (deriv γ t) * A t =
        eulerLagrangeMatrix (appellHamelFamilyOne 1) γ t) ∧
      (∃ (δx δv : ℝ → EuclideanSpace ℝ (Fin 3)),
        ContDiff ℝ 2 δx ∧ ContDiff ℝ 2 δv ∧ δx 0 = 0 ∧ δx 1 = 0 ∧
        (∀ t : ℝ, ChetaevCondition (fun _ : Fin 1 ↦ appellHamelConstraint 1) t
          (γ t) (deriv γ t) (δx t)) ∧
        (∀ t : ℝ, SatisfiesTranspositionalRel A δx δv t) ∧
        transpositionalDefect δx δv (1 / 2) 0 = 0 ∧
        transpositionalDefect δx δv (1 / 2) 1 = 0 ∧
        transpositionalDefect δx δv (1 / 2) 2 ≠ 0)) ∧
    -- Part 2: Unconstrained Lagrangian systems (`M = 0`, `L_j = v_j`) always yield zero defect
    (∀ (N : ℕ) (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
      (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (lam : Fin 0 → ℝ → ℝ)
      (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ),
      ContDiffAt ℝ 2 γ t →
      velocityJacobian (coordVelLagrangian (N := N)) t (γ t) (deriv γ t) * A t =
        eulerLagrangeMatrix (coordVelLagrangian (N := N)) γ t →
      ((∀ ν : Fin N, modifiedEulerLagrange A L₀ γ t ν =
        ∑ α : Fin 0, deriv (lam α) t *
          velPartial (coordVelLagrangian (N := N) (Fin.castLE (Nat.zero_le N) α))
            t (γ t) (deriv γ t) ν) ↔ (∀ ν : Fin N, eulerLagrange L₀ γ t ν = 0)) ∧
      A t = 0 ∧
      (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
        SatisfiesTranspositionalRel A δx δv t ↔ transpositionalDefect δx δv t = 0)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_toLp2 Real.contDiff_cos Real.contDiff_sin
  have hγ_d (t : ℝ) : deriv γ t = WithLp.toLp 2 ![-Real.sin t, Real.cos t] :=
    (hasDerivAt_toLp2 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)).deriv
  have hr_unit (t : ℝ) : γ t 0 ^ 2 + γ t 1 ^ 2 = 1 := by
    simp [γ, Real.cos_sq_add_sin_sq]
  have hr_ne (t : ℝ) : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0 := by rw [hr_unit t]; exact one_ne_zero
  have hL1 (t : ℝ) : ex2L1 t (γ t, deriv γ t) = 0 := by
    rw [ex2L1_apply, hγ_d]; simp [γ]; ring
  let b : ℝ → ℝ := fun t ↦ t * (1 - t)
  have hb_cd : ContDiff ℝ 2 b := contDiff_id.mul (contDiff_const.sub contDiff_id)
  have hb_d (t : ℝ) : HasDerivAt b (1 - 2 * t) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hmul := (hasDerivAt_id t).mul hsub
    change HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 - 2 * t) t
    exact hmul.congr_deriv (by dsimp only [id]; ring)
  let δx2 : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![-b t * Real.sin t, b t * Real.cos t]
  have hδx2_cd : ContDiff ℝ 2 δx2 :=
    contDiff_toLp2 (hb_cd.neg.mul Real.contDiff_sin) (hb_cd.mul Real.contDiff_cos)
  have hδx2_d (t : ℝ) : deriv δx2 t = WithLp.toLp 2
      ![-(1 - 2 * t) * Real.sin t - b t * Real.cos t,
        (1 - 2 * t) * Real.cos t - b t * Real.sin t] := by
    have hneg : HasDerivAt (fun s : ℝ ↦ -b s) (-(1 - 2 * t)) t := (hb_d t).neg
    have hd0 : HasDerivAt (fun s : ℝ ↦ -b s * Real.sin s)
        (-(1 - 2 * t) * Real.sin t - b t * Real.cos t) t :=
      (hneg.mul (Real.hasDerivAt_sin t)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s : ℝ ↦ b s * Real.cos s)
        ((1 - 2 * t) * Real.cos t - b t * Real.sin t) t :=
      ((hb_d t).mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    exact (hasDerivAt_toLp2 hd0 hd1).deriv
  have hδx2_d_cd : ContDiff ℝ 2 (deriv δx2) := by
    have heq : deriv δx2 = fun t ↦ WithLp.toLp 2
        ![-(1 - 2 * t) * Real.sin t - b t * Real.cos t,
          (1 - 2 * t) * Real.cos t - b t * Real.sin t] := funext hδx2_d
    rw [heq]
    have h12 : ContDiff ℝ 2 (fun t : ℝ ↦ 1 - 2 * t) :=
      contDiff_const.sub (contDiff_const.mul contDiff_id)
    exact contDiff_toLp2
      ((h12.neg.mul Real.contDiff_sin).sub (hb_cd.mul Real.contDiff_cos))
      ((h12.mul Real.contDiff_cos).sub (hb_cd.mul Real.contDiff_sin))
  have hChet2 (t : ℝ) : ChetaevCondition (fun _ : Fin 1 ↦ ex2L1) t (γ t) (deriv γ t) (δx2 t) := by
    rw [chetaevCondition_iff]; intro α
    rw [Fin.sum_univ_two, velPartial_ex2L1, velPartial_ex2L1]
    simp [γ, δx2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1a: Example 2(b), `A = 0`
    have hdetB (t : ℝ) : IsUnit (velocityJacobian ex2FamB t (γ t) (deriv γ t)).det := by
      rw [ex2B_det_velocityJacobian t (hr_ne t) (deriv γ t)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    refine ⟨fun _ ↦ 0, γ, hγ_cd, hr_ne, hdetB, hL1, fun t ↦ ?_, fun δx δv t hrel ↦ ?_,
      δx2, deriv δx2, hδx2_cd, hδx2_d_cd,
      by ext k; fin_cases k <;> simp [δx2, b], by ext k; fin_cases k <;> simp [δx2, b],
      hChet2, fun t ↦ (ex2B_transpositionalRel_iff δx2 (deriv δx2) t).mpr ⟨by simp, by simp⟩,
      by ext k; simp [transpositionalDefect_apply]⟩
    · rw [ex2B_eulerLagrangeMatrix (hγ_cd.contDiffAt.differentiableAt two_ne_zero) (hr_ne t),
        Matrix.mul_zero]
    · obtain ⟨h0, h1⟩ := (ex2B_transpositionalRel_iff δx δv t).mp hrel
      ext k; fin_cases k <;> simp [transpositionalDefect_apply, h0, h1]
  · -- Part 1b: Example 2(a), `A = ex2MatA γ`, non-zero defect at `t = 1/2`
    let δx2B : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![b t * Real.cos t, b t * Real.sin t]
    have hδx2B_cd : ContDiff ℝ 2 δx2B :=
      contDiff_toLp2 (hb_cd.mul Real.contDiff_cos) (hb_cd.mul Real.contDiff_sin)
    have hδx2B_d (t : ℝ) : deriv δx2B t = WithLp.toLp 2
        ![(1 - 2 * t) * Real.cos t - b t * Real.sin t,
          (1 - 2 * t) * Real.sin t + b t * Real.cos t] := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ b s * Real.cos s)
          ((1 - 2 * t) * Real.cos t - b t * Real.sin t) t :=
        ((hb_d t).mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s : ℝ ↦ b s * Real.sin s)
          ((1 - 2 * t) * Real.sin t + b t * Real.cos t) t :=
        ((hb_d t).mul (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      exact (hasDerivAt_toLp2 hd0 hd1).deriv
    have hδx2B_d_cd : ContDiff ℝ 2 (deriv δx2B) := by
      have heq : deriv δx2B = fun t ↦ WithLp.toLp 2
          ![(1 - 2 * t) * Real.cos t - b t * Real.sin t,
            (1 - 2 * t) * Real.sin t + b t * Real.cos t] := funext hδx2B_d
      rw [heq]
      have h12 : ContDiff ℝ 2 (fun t : ℝ ↦ 1 - 2 * t) :=
        contDiff_const.sub (contDiff_const.mul contDiff_id)
      exact contDiff_toLp2
        ((h12.mul Real.contDiff_cos).sub (hb_cd.mul Real.contDiff_sin))
        ((h12.mul Real.contDiff_sin).add (hb_cd.mul Real.contDiff_cos))
    let δv2 : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      deriv δx2B t + WithLp.toLp 2 ![2 * b t * Real.sin t, -2 * b t * Real.cos t]
    have hδv2_cd : ContDiff ℝ 2 δv2 :=
      hδx2B_d_cd.add (contDiff_toLp2 ((contDiff_const.mul hb_cd).mul Real.contDiff_sin)
        ((contDiff_const.mul hb_cd).mul Real.contDiff_cos))
    have hrel2 (t : ℝ) : SatisfiesTranspositionalRel (ex2MatA γ) δx2B δv2 t := by
      rw [ex2A_transpositionalRel_iff]
      have hd0 : δv2 t 0 - deriv δx2B t 0 = 2 * b t * Real.sin t := by simp [δv2]
      have hd1 : δv2 t 1 - deriv δx2B t 1 = -2 * b t * Real.cos t := by simp [δv2]
      rw [hd0, hd1, hr_unit t, div_one, div_one, hγ_d t]
      have hsq : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, δx2B]
      constructor
      · linear_combination -2 * b t * Real.sin t * hsq
      · linear_combination 2 * b t * Real.cos t * hsq
    have hdetA (t : ℝ) : IsUnit (velocityJacobian ex2FamA t (γ t) (deriv γ t)).det := by
      rw [ex2A_det_velocityJacobian_unit t (γ t) (deriv γ t) (hr_unit t)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    refine ⟨ex2MatA γ, γ, hγ_cd, hr_ne, hdetA, hL1,
      fun t ↦ ex2A_matrix_mul (hγ_cd.contDiffAt.differentiableAt two_ne_zero) (hr_ne t),
      δx2B, δv2, hδx2B_cd, hδv2_cd,
      by ext k; fin_cases k <;> simp [δx2B, b], by ext k; fin_cases k <;> simp [δx2B, b],
      hrel2, fun hzero ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    simp only [transpositionalDefect_apply, δv2, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_sub_cancel_left, PiLp.zero_apply] at h0 h1
    have hb_half : b (1 / 2 : ℝ) = 1 / 4 := by norm_num [b]
    rw [hb_half] at h0 h1
    have hsin : Real.sin (1 / 2 : ℝ) = 0 := by linarith
    have hcos : Real.cos (1 / 2 : ℝ) = 0 := by linarith
    have hsq := Real.cos_sq_add_sin_sq (1 / 2 : ℝ)
    rw [hsin, hcos] at hsq
    norm_num at hsq
  · -- Part 1c: Appell--Hamel `a = 1`, `γ(t) = (cos t, sin t, t)`
    let γ3 : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t, t]
    have hγ3_cd : ContDiff ℝ 2 γ3 :=
      contDiff_toLp3 Real.contDiff_cos Real.contDiff_sin contDiff_id
    have hγ3_d (t : ℝ) : deriv γ3 t = WithLp.toLp 2 ![-Real.sin t, Real.cos t, 1] :=
      (hasDerivAt_toLp3 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
        (hasDerivAt_id t)).deriv
    have hγ3_dd (t : ℝ) : deriv (deriv γ3) t = WithLp.toLp 2 ![-Real.cos t, -Real.sin t, 0] := by
      have heq : deriv γ3 = fun s ↦ WithLp.toLp 2 ![-Real.sin s, Real.cos s, 1] := funext hγ3_d
      rw [heq]
      have hd0 : HasDerivAt (fun s : ℝ ↦ -Real.sin s) (-Real.cos t) t :=
        (Real.hasDerivAt_sin t).neg
      exact (hasDerivAt_toLp3 hd0 (Real.hasDerivAt_cos t) (hasDerivAt_const t (1 : ℝ))).deriv
    have hv3 (t : ℝ) : 0 < deriv γ3 t 0 ^ 2 + deriv γ3 t 1 ^ 2 := by
      rw [hγ3_d]; simp [Real.sin_sq_add_cos_sq]
    have hsqrt3 (t : ℝ) : √(deriv γ3 t 0 ^ 2 + deriv γ3 t 1 ^ 2) = 1 := by
      rw [hγ3_d]; simp [Real.sin_sq_add_cos_sq]
    have hcon3 (t : ℝ) : appellHamelConstraint 1 t (γ3 t, deriv γ3 t) = 0 := by
      rw [appellHamelConstraint_apply, hsqrt3, hγ3_d]; simp
    let A3 : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      (velocityJacobian (appellHamelFamilyOne 1) t (γ3 t) (deriv γ3 t))⁻¹ *
        eulerLagrangeMatrix (appellHamelFamilyOne 1) γ3 t
    have hdet3 (t : ℝ) :
        IsUnit (velocityJacobian (appellHamelFamilyOne 1) t (γ3 t) (deriv γ3 t)).det := by
      rw [det_velocityJacobian_appellHamelFamilyOne 1 t (hv3 t)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hWA3 (t : ℝ) : velocityJacobian (appellHamelFamilyOne 1) t (γ3 t) (deriv γ3 t) * A3 t =
        eulerLagrangeMatrix (appellHamelFamilyOne 1) γ3 t :=
      (matrix_mul_eq_iff_eq_inv_mul (hdet3 t)).mpr rfl
    let δx3 : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ![b t * Real.cos t, b t * Real.sin t, 0]
    have hδx3_cd : ContDiff ℝ 2 δx3 :=
      contDiff_toLp3 (hb_cd.mul Real.contDiff_cos) (hb_cd.mul Real.contDiff_sin) contDiff_const
    have hδx3_d (t : ℝ) : deriv δx3 t = WithLp.toLp 2
        ![(1 - 2 * t) * Real.cos t - b t * Real.sin t,
          (1 - 2 * t) * Real.sin t + b t * Real.cos t, 0] := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ b s * Real.cos s)
          ((1 - 2 * t) * Real.cos t - b t * Real.sin t) t :=
        ((hb_d t).mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s : ℝ ↦ b s * Real.sin s)
          ((1 - 2 * t) * Real.sin t + b t * Real.cos t) t :=
        ((hb_d t).mul (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      exact (hasDerivAt_toLp3 hd0 hd1 (hasDerivAt_const t (0 : ℝ))).deriv
    have hδx3_d_cd : ContDiff ℝ 2 (deriv δx3) := by
      have heq : deriv δx3 = fun t ↦ WithLp.toLp 2
          ![(1 - 2 * t) * Real.cos t - b t * Real.sin t,
            (1 - 2 * t) * Real.sin t + b t * Real.cos t, 0] := funext hδx3_d
      rw [heq]
      have h12 : ContDiff ℝ 2 (fun t : ℝ ↦ 1 - 2 * t) :=
        contDiff_const.sub (contDiff_const.mul contDiff_id)
      exact contDiff_toLp3
        ((h12.mul Real.contDiff_cos).sub (hb_cd.mul Real.contDiff_sin))
        ((h12.mul Real.contDiff_sin).add (hb_cd.mul Real.contDiff_cos)) contDiff_const
    let δv3 : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ deriv δx3 t + WithLp.toLp 2 ![0, 0, b t]
    have hδv3_cd : ContDiff ℝ 2 δv3 :=
      hδx3_d_cd.add (contDiff_toLp3 contDiff_const contDiff_const hb_cd)
    have hChet3 (t : ℝ) : ChetaevCondition (fun _ : Fin 1 ↦ appellHamelConstraint 1) t
        (γ3 t) (deriv γ3 t) (δx3 t) := by
      rw [chetaevCondition_iff]; intro α
      rw [Fin.sum_univ_three,
        velPartial_appellHamelConstraint 1 t (γ3 t) (hv3 t) 0,
        velPartial_appellHamelConstraint 1 t (γ3 t) (hv3 t) 1,
        velPartial_appellHamelConstraint 1 t (γ3 t) (hv3 t) 2,
        hsqrt3, hγ3_d]
      simp [δx3]; ring
    have hrel3 (t : ℝ) : SatisfiesTranspositionalRel A3 δx3 δv3 t := by
      rw [(theorem_A1 (M := 1) (N := 3) (by omega)
        (L₀ := appellHamelLagrangian 0) (Lfam := appellHamelFamilyOne 1)
        (fun _ _ ↦ 0) 0 (by rw [det_velocityJacobian_appellHamelFamilyOne 1 t (hv3 t)]; exact
          isUnit_iff_ne_zero.mpr (by norm_num)) (hWA3 t)).2.2.2.1 δx3 δv3]
      rw [inv_mul_eulerLagrangeMatrix_appellHamelFamilyOne 1 hγ3_cd.contDiffAt (hv3 t)]
      have hcurv : appellHamelCurvature 1 γ3 t = 1 := by
        rw [appellHamelCurvature_apply, hsqrt3, hγ3_d, hγ3_dd]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, div_one, one_mul]
        linear_combination Real.sin_sq_add_cos_sq t
      intro j
      fin_cases j
      · have hdef0 : transpositionalDefect δx3 δv3 t 0 = 0 := by
          simp [transpositionalDefect_apply, δv3]
        change transpositionalDefect δx3 δv3 t 0 = _
        rw [hdef0]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · have hdef1 : transpositionalDefect δx3 δv3 t 1 = 0 := by
          simp [transpositionalDefect_apply, δv3]
        change transpositionalDefect δx3 δv3 t 1 = _
        rw [hdef1]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · have hdef2 : transpositionalDefect δx3 δv3 t 2 = b t := by
          simp [transpositionalDefect_apply, δv3]
        change transpositionalDefect δx3 δv3 t 2 = _
        rw [hdef2, hcurv, hγ3_d]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, δx3]
        linear_combination -b t * (Real.cos_sq_add_sin_sq t)
    refine ⟨A3, γ3, hγ3_cd, hv3, hdet3, hcon3, hWA3, δx3, δv3, hδx3_cd, hδv3_cd,
      by ext k; fin_cases k <;> simp [δx3, b], by ext k; fin_cases k <;> simp [δx3, b],
      hChet3, hrel3,
      by simp [transpositionalDefect_apply, δv3],
      by simp [transpositionalDefect_apply, δv3],
      by simp [transpositionalDefect_apply, δv3, b]; norm_num⟩
  · -- Part 2: Unconstrained Lagrangian systems (`M = 0`, `L_j = v_j`)
    intro N L₀ A lam γ t hγ hWA
    have hmvm :=
      mvm_unconstrained_lagrangian_specialization (L₀ := L₀) (lam := lam) hγ hWA
    exact ⟨hmvm.2.2.2.1, hmvm.2.2.1, hmvm.2.2.2.2⟩

end CorollaryCCAndConjecture

end Papers.arxiv_1402_5827
