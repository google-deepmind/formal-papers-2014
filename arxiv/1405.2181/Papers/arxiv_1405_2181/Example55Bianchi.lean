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

public import Papers.arxiv_1405_2181.Example55

import Papers.arxiv_1405_2181.WeakSymmetry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Example 5.5 Covariant Derivatives, Non-Chaki, and `(B1)–(B4)` (`arXiv:1405.2181v1`)

Formalizes covariant derivative formulas on `f55`, non-conformally flat (`weyl04 ≠ 0`),
non-Einstein, cyclic parallel Ricci tensor, failure of Chaki pseudosymmetry, and the complete
status of recurrence conditions `(B1)–(B4)` for `R, C, P, K, conh(R), S` in Example 5.5
(`main.tex`, lines 795–803 and 828–829) under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open LinearMap (BilinForm)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Pure Integer Tables on `Fin 5` for Covariant Derivatives and `(B1)–(B4)` -/

private def skewPairB (a b p₁ q₁ p₂ q₂ : Fin 5) (s₂ : ℤ) : ℤ :=
  if a = p₁ ∧ b = q₁ then 1 else if a = q₁ ∧ b = p₁ then -1
  else if a = p₂ ∧ b = q₂ then s₂ else if a = q₂ ∧ b = p₂ then -s₂ else 0

private def omegaB (a b c : Fin 5) : ℤ :=
  if (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 0 ∧ c = 3) ∨ (a = 3 ∧ b = 0 ∧ c = 2) ∨
      (a = 1 ∧ b = 4 ∧ c = 2) ∨ (a = 2 ∧ b = 4 ∧ c = 1) ∨ (a = 4 ∧ b = 2 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 3 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 0) ∨
      (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 1 ∧ c = 4) ∨ (a = 4 ∧ b = 1 ∧ c = 2) then -1
  else 0

private def kdB (a b : Fin 5) : ℤ := if a = b then 1 else 0
private def p2B (a b : Fin 5) : ℤ := if a = 2 ∧ b = 2 then 1 else 0
private def sig1B (a b : Fin 5) : ℤ := skewPairB a b 0 1 3 4 1
private def sig2B (a b : Fin 5) : ℤ := skewPairB a b 0 3 1 4 (-1)
private def sig3B (a b : Fin 5) : ℤ := skewPairB a b 0 4 1 3 1
private def ricciB (b c : Fin 5) : ℤ := if b = c then (if b = 2 then -4 else 2) else 0
private def weylB (a b c d : Fin 5) : ℤ :=
  sig1B a b * sig1B c d - 2 * sig2B a b * sig2B c d + sig3B a b * sig3B c d
private def knB (A B : Fin 5 → Fin 5 → ℤ) (a b c d : Fin 5) : ℤ :=
  A a d * B b c + A b c * B a d - A a c * B b d - A b d * B a c
private def riemannB (a b c d : Fin 5) : ℤ :=
  (knB kdB kdB a b c d) / 2 - 2 * knB kdB p2B a b c d + weylB a b c d
private def concircularB (a b c d : Fin 5) : ℤ :=
  5 * riemannB a b c d - (kdB a d * kdB b c - kdB a c * kdB b d)
private def conharmonicB (a b c d : Fin 5) : ℤ :=
  3 * weylB a b c d - (kdB a d * kdB b c - kdB a c * kdB b d)
private def projectiveB (a b c d : Fin 5) : ℤ :=
  4 * riemannB a b c d - (ricciB b c * kdB a d - ricciB a c * kdB b d)

private def nablaB (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) (h a b c d : Fin 5) : ℤ :=
  -∑ m : Fin 5, (omegaB h a m * T m b c d + omegaB h b m * T a m c d +
    omegaB h c m * T a b m d + omegaB h d m * T a b c m)

private theorem riemannB_eq : ∀ a b c d : Fin 5,
    6 * riemannB a b c d = 6 * weylB a b c d +
      2 * (kdB a d * ricciB b c + kdB b c * ricciB a d -
        kdB a c * ricciB b d - kdB b d * ricciB a c) -
      2 * (kdB a d * kdB b c - kdB a c * kdB b d) := by decide

private theorem ricciCyclicB_eq : ∀ a b c : Fin 5,
    (∑ m : Fin 5, (omegaB a b m * ricciB m c + omegaB a c m * ricciB b m)) +
    (∑ m : Fin 5, (omegaB b c m * ricciB m a + omegaB b a m * ricciB c m)) +
    (∑ m : Fin 5, (omegaB c a m * ricciB m b + omegaB c b m * ricciB a m)) = 0 := by decide

private theorem concircularB_cyc_eq : ∀ h i j k l : Fin 5,
    nablaB concircularB h i j k l + nablaB concircularB i j h k l +
      nablaB concircularB j h i k l = 0 := by decide

noncomputable section

/-! ### 2. Covariant Derivatives on `f55`, Non-Einstein, Cyclic Parallelism, Non-Chaki -/

/-- Covariant derivative `(∇_{f_h} T)(f_{idx 0}, ...)` for any smooth `(0, p + 1)` tensor `T`
whose components on the orthonormal frame `f55` are constant across `U`. -/
theorem covDeriv0k_f55_const (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (p : ℕ)
    {T : Π y : U, CovForm 𝓘(ℝ, Eucl 5) U p y} (hT : SmoothCovForm (I := 𝓘(ℝ, Eucl 5)) p T)
    (x : U) (Tcomp : (Fin (p + 1) → Fin 5) → ℝ)
    (hTeq : ∀ (y : U) (idx : Fin (p + 1) → Fin 5),
      evalCov 𝓘(ℝ, Eucl 5) U p (T y) (fun s ↦ f55 U ρ (idx s) y) = Tcomp idx)
    (h : Fin 5) (idx : Fin (p + 1) → Fin 5) :
    covDeriv0k (lc55 U ρ hρ) p T x (f55 U ρ h x) (fun s ↦ f55 U ρ (idx s) x) =
      -∑ s : Fin (p + 1), ∑ m : Fin 5,
        omega55 ρ h (idx s) m * Tcomp (Function.update idx s m) := by
  rw [covDeriv0k_def, evalCov_covFormConnOfCov 𝓘(ℝ, Eucl 5) U (lc55 U ρ hρ) p
      (((smoothCovForm_def p T).mp hT x).mdifferentiableAt (by simp))
      (fun s ↦ (contMDiff_f55 U ρ (idx s) x).mdifferentiableAt (by simp)) (f55 U ρ h x),
    show (fun y : U ↦ evalCov 𝓘(ℝ, Eucl 5) U p (T y) (fun s ↦ f55 U ρ (idx s) y)) =
      fun _ : U ↦ Tcomp idx from funext fun y ↦ hTeq y idx,
    mvfderiv_const, _root_.zero_apply, zero_sub]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [lc55_f55 U hρ h (idx s) x, ← toMultilinear_apply, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul, toMultilinear_apply,
    show Function.update (fun r ↦ f55 U ρ (idx r) x) s (f55 U ρ m x) =
      fun r ↦ f55 U ρ (Function.update idx s m r) x from
      funext fun r ↦ by by_cases hr : r = s <;> simp [hr],
    hTeq x (Function.update idx s m)]

/-- Covariant derivative `(∇_{f_h} Z)(f_a, f_b)` for a smooth `(0, 2)` tensor `Z` with constant
frame components `Zcomp` on `f55`. -/
theorem covDeriv0k_p1_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {Z : Π y : U, CovForm 𝓘(ℝ, Eucl 5) U 1 y} (hZ : SmoothCovForm (I := 𝓘(ℝ, Eucl 5)) 1 Z)
    (x : U) (Zcomp : Fin 5 → Fin 5 → ℝ)
    (hZeq : ∀ (y : U) (a b : Fin 5),
      evalCov 𝓘(ℝ, Eucl 5) U 1 (Z y) ![f55 U ρ a y, f55 U ρ b y] = Zcomp a b)
    (h a b : Fin 5) :
    covDeriv0k (lc55 U ρ hρ) 1 Z x (f55 U ρ h x) ![f55 U ρ a x, f55 U ρ b x] =
      -∑ m : Fin 5, (omega55 ρ h a m * Zcomp m b + omega55 ρ h b m * Zcomp a m) := by
  have hvec (y : U) (idx : Fin 2 → Fin 5) :
      (fun s : Fin 2 ↦ f55 U ρ (idx s) y) = ![f55 U ρ (idx 0) y, f55 U ρ (idx 1) y] := by
    ext s; fin_cases s <;> rfl
  have hvec0 : ![f55 U ρ a x, f55 U ρ b x] = fun s : Fin 2 ↦ f55 U ρ (![a, b] s) x :=
    (hvec x ![a, b]).symm
  rw [hvec0, covDeriv0k_f55_const U hρ 1 hZ x (fun idx ↦ Zcomp (idx 0) (idx 1))
      (fun y idx ↦ by rw [hvec y idx, hZeq]) h ![a, b],
    Fin.sum_univ_two, ← Finset.sum_add_distrib]
  rfl

/-- Covariant derivative `(∇_{f_h} T)(f_a, f_b, f_c, f_d)` for a smooth `(0, 4)` tensor `T` with
constant frame components `Tcomp` on `f55`. -/
theorem covDeriv0k_p3_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {T : Π y : U, CovForm 𝓘(ℝ, Eucl 5) U 3 y} (hT : SmoothCovForm (I := 𝓘(ℝ, Eucl 5)) 3 T)
    (x : U) (Tcomp : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hTeq : ∀ (y : U) (a b c d : Fin 5),
      evalCov 𝓘(ℝ, Eucl 5) U 3 (T y)
        ![f55 U ρ a y, f55 U ρ b y, f55 U ρ c y, f55 U ρ d y] = Tcomp a b c d)
    (h a b c d : Fin 5) :
    covDeriv0k (lc55 U ρ hρ) 3 T x (f55 U ρ h x)
        ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] =
      -∑ m : Fin 5,
        (omega55 ρ h a m * Tcomp m b c d + omega55 ρ h b m * Tcomp a m c d +
          omega55 ρ h c m * Tcomp a b m d + omega55 ρ h d m * Tcomp a b c m) := by
  have hvec (y : U) (idx : Fin 4 → Fin 5) :
      (fun s : Fin 4 ↦ f55 U ρ (idx s) y) =
        ![f55 U ρ (idx 0) y, f55 U ρ (idx 1) y, f55 U ρ (idx 2) y, f55 U ρ (idx 3) y] := by
    ext s; fin_cases s <;> rfl
  have hvec0 : ![f55 U ρ a x, f55 U ρ b x, f55 U ρ c x, f55 U ρ d x] =
      fun s : Fin 4 ↦ f55 U ρ (![a, b, c, d] s) x := (hvec x ![a, b, c, d]).symm
  rw [hvec0, covDeriv0k_f55_const U hρ 3 hT x (fun idx ↦ Tcomp (idx 0) (idx 1) (idx 2) (idx 3))
      (fun y idx ↦ by rw [hvec y idx, hTeq]) h ![a, b, c, d], Fin.sum_univ_four]
  simp only [Finset.sum_add_distrib]; rfl

private theorem omega55_eq_int (ρ : ℝ) (a b c : Fin 5) :
    omega55 ρ a b c = (ρ / 2) * (omegaB a b c : ℝ) := by
  rw [omega55_apply, omegaB]; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

private theorem ricci55_eq_int (ρ : ℝ) (b c : Fin 5) :
    ricci55 ρ b c = (ρ ^ 2 / 4) * (ricciB b c : ℝ) := by
  rw [ricci55_apply, ricciB]; fin_cases b <;> fin_cases c <;> simp <;> ring

private theorem kdB_cast (a b : Fin 5) :
    (if a = b then (1 : ℝ) else 0) = (kdB a b : ℝ) := by
  rw [kdB]; split_ifs <;> simp

private theorem sig1B_cast (a b : Fin 5) :
    (if a = 0 ∧ b = 1 then (1 : ℝ) else if a = 1 ∧ b = 0 then -1
      else if a = 3 ∧ b = 4 then 1 else if a = 4 ∧ b = 3 then -1 else 0) = (sig1B a b : ℝ) := by
  simp only [sig1B, skewPairB]; split_ifs <;> norm_num

private theorem sig2B_cast (a b : Fin 5) :
    (if a = 0 ∧ b = 3 then (1 : ℝ) else if a = 3 ∧ b = 0 then -1
      else if a = 1 ∧ b = 4 then -1 else if a = 4 ∧ b = 1 then 1 else 0) = (sig2B a b : ℝ) := by
  simp only [sig2B, skewPairB]; split_ifs <;> norm_num

private theorem sig3B_cast (a b : Fin 5) :
    (if a = 0 ∧ b = 4 then (1 : ℝ) else if a = 4 ∧ b = 0 then -1
      else if a = 1 ∧ b = 3 then 1 else if a = 3 ∧ b = 1 then -1 else 0) = (sig3B a b : ℝ) := by
  simp only [sig3B, skewPairB]; split_ifs <;> norm_num

private theorem weyl55_eq_int (ρ : ℝ) (a b c d : Fin 5) :
    weyl55 ρ a b c d = (ρ ^ 2 / 4) * (weylB a b c d : ℝ) := by
  rw [weyl55_apply, sig1B_cast a b, sig1B_cast c d, sig2B_cast a b, sig2B_cast c d,
    sig3B_cast a b, sig3B_cast c d, weylB]
  push_cast; ring

private theorem riemann55_eq_int (ρ : ℝ) (a b c d : Fin 5) :
    riemann55 ρ a b c d = (ρ ^ 2 / 4) * (riemannB a b c d : ℝ) := by
  rw [riemann55_apply, weyl55_eq_int, ricci55_eq_int, ricci55_eq_int, ricci55_eq_int,
    ricci55_eq_int, kdB_cast a d, kdB_cast b c, kdB_cast a c, kdB_cast b d]
  have h := congrArg (Int.cast : ℤ → ℝ) (riemannB_eq a b c d)
  push_cast at h; linear_combination -(ρ ^ 2 / 24 : ℝ) * h

/-- Example 5.5 is not conformally flat: `C(f₀, f₃, f₁, f₄) = ρ² / 2 ≠ 0`. -/
theorem weyl04_ne_zero_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) :
    weyl04 (metric55 U ρ hρ) (lc55 U ρ hρ) x
        ![f55 U ρ 0 x, f55 U ρ 3 x, f55 U ρ 1 x, f55 U ρ 4 x] ≠ 0 := by
  have hw : weylB 0 3 1 4 = 2 := by decide
  rw [weyl04_f55 U hρ x, weyl55_eq_int, hw]; push_cast
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hρ) (by norm_num)) (by norm_num)

/-- At every point `x : U`, the Ricci tensor is not a scalar multiple of `metric55`. -/
theorem paperRicci_ne_smul_metric_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (x : U) (c : ℝ) :
    paperRicci (lc55 U ρ hρ) x ≠ c • (metric55 U ρ hρ x).toBilinForm := by
  intro h
  have h0 := congrArg (fun B : BilinForm ℝ _ ↦ B (f55 U ρ 0 x) (f55 U ρ 0 x)) h
  have h2 := congrArg (fun B : BilinForm ℝ _ ↦ B (f55 U ρ 2 x) (f55 U ρ 2 x)) h
  simp [paperRicci_f55 U hρ, ricci55_apply, metric55_apply_f55 U hρ] at h0 h2
  exact pow_ne_zero 2 hρ (by linarith)

/-- When `U` is nonempty, `(U, metric55 U ρ hρ)` is not Einstein. -/
theorem not_einstein_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ ∃ c : ℝ, ∀ x : U, paperRicci (lc55 U ρ hρ) x = c • (metric55 U ρ hρ x).toBilinForm :=
  fun ⟨c, hc⟩ ↦ let ⟨x₀, hx₀⟩ := hU; paperRicci_ne_smul_metric_55 U hρ ⟨x₀, hx₀⟩ c (hc ⟨x₀, hx₀⟩)

/-- The Ricci tensor `S` of Example 5.5 is cyclic parallel (`IsCyclicParallel02`). -/
theorem isCyclicParallel02_ricci_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsCyclicParallel02 (lc55 U ρ hρ) (paperRicciCovForm (lc55 U ρ hρ)) := by
  rw [isCyclicParallel02_iff]; intro x X Y W
  let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ TangentSpace 𝓘(ℝ, Eucl 5) x) ℝ :=
    toMultilinear 𝓘(ℝ, Eucl 5) U 2
      (covFormConnOfCov 𝓘(ℝ, Eucl 5) U (lc55 U ρ hρ) 1 (paperRicciCovForm (lc55 U ρ hρ)) x)
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hM (u v w : TangentSpace 𝓘(ℝ, Eucl 5) x) :
      (M + M.domDomCongr σ₁ + M.domDomCongr σ₂) ![u, v, w] =
        covDeriv0k (lc55 U ρ hρ) 1 (paperRicciCovForm (lc55 U ρ hρ)) x u ![v, w] +
        covDeriv0k (lc55 U ρ hρ) 1 (paperRicciCovForm (lc55 U ρ hρ)) x v ![w, u] +
        covDeriv0k (lc55 U ρ hρ) 1 (paperRicciCovForm (lc55 U ρ hρ)) x w ![u, v] := by
    have h1 : ![u, v, w] ∘ σ₁ = ![v, w, u] := by ext s; fin_cases s <;> rfl
    have h2 : ![u, v, w] ∘ σ₂ = ![w, u, v] := by ext s; fin_cases s <;> rfl
    simp only [_root_.add_apply, MultilinearMap.domDomCongr_apply]
    change M ![u, v, w] + M (![u, v, w] ∘ σ₁) + M (![u, v, w] ∘ σ₂) = _
    rw [h1, h2]; simp only [M, toMultilinear_apply, evalCov_succ, covDeriv0k_def]; rfl
  have hzero : M + M.domDomCongr σ₁ + M.domDomCongr σ₂ = 0 := by
    refine Module.Basis.ext_multilinear (fun _ ↦ f55Basis U hρ x) fun idx ↦ ?_
    rw [show (fun s : Fin 3 ↦ f55Basis U hρ x (idx s)) =
      ![f55 U ρ (idx 0) x, f55 U ρ (idx 1) x, f55 U ρ (idx 2) x] by ext s; fin_cases s <;> simp,
      hM, _root_.zero_apply]
    have hcd := fun a b c ↦ covDeriv0k_p1_f55 U hρ
      (smoothCovForm_paperRicciCovForm (lc55 U ρ hρ)) x (ricci55 ρ)
      (fun y p q ↦ by rw [evalCov_paperRicciCovForm]; exact paperRicci_f55 U hρ y p q) a b c
    rw [hcd (idx 0) (idx 1) (idx 2), hcd (idx 1) (idx 2) (idx 0), hcd (idx 2) (idx 0) (idx 1)]
    have hmul (u v : ℝ) : (ρ / 2 * u) * (ρ ^ 2 / 4 * v) = (ρ ^ 3 / 8) * (u * v) := by ring
    simp only [omega55_eq_int, ricci55_eq_int, hmul, ← mul_add, ← Finset.mul_sum]
    have hint := congrArg (Int.cast : ℤ → ℝ) (ricciCyclicB_eq (idx 0) (idx 1) (idx 2))
    push_cast at hint; linear_combination -(ρ ^ 3 / 8 : ℝ) * hint
  have hev := DFunLike.congr_fun hzero ![X, Y, W]; rwa [hM, _root_.zero_apply] at hev

/-- When `U` is nonempty, Example 5.5 is not Chaki pseudosymmetric (`main.tex` line 803). -/
theorem not_isChakiPseudosymmetric_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ}
    (hρ : ρ ≠ 0) :
    ¬ IsChakiPseudosymmetric (lc55 U ρ hρ) 3
      (paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) := by
  intro h; obtain ⟨φ, hφ⟩ := (isChakiPseudosymmetric_iff _ _ _).mp h
  rcases hU with ⟨x₀, hx₀⟩; let x : U := ⟨x₀, hx₀⟩
  have hcd := covDeriv0k_p3_f55 U hρ
    (smoothCovForm_paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) x (riemann55 ρ)
    (fun y a b c d ↦ by rw [evalCov_paperRiemann04CovForm]; exact paperRiemann04_f55 U hρ y a b c d)
    0 0 1 2 4
  have hInt : ∑ m : Fin 5, (omegaB 0 0 m * riemannB m 1 2 4 +
      omegaB 0 1 m * riemannB 0 m 2 4 + omegaB 0 2 m * riemannB 0 1 m 4 +
      omegaB 0 4 m * riemannB 0 1 2 m) = 1 := by decide
  have hval : covDeriv0k (lc55 U ρ hρ) 3
      (paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) x (f55 U ρ 0 x)
      ![f55 U ρ 0 x, f55 U ρ 1 x, f55 U ρ 2 x, f55 U ρ 4 x] = -(ρ ^ 3 / 8) := by
    rw [hcd]
    have hmul (u v : ℝ) : (ρ / 2 * u) * (ρ ^ 2 / 4 * v) = (ρ ^ 3 / 8) * (u * v) := by ring
    simp only [omega55_eq_int, riemann55_eq_int, hmul, ← mul_add, ← Finset.mul_sum]
    have hr := congrArg (Int.cast : ℤ → ℝ) hInt; push_cast at hr
    linear_combination -(ρ ^ 3 / 8 : ℝ) * hr
  have hx_mem : x ∈ NonParallelLocus (lc55 U ρ hρ) 3
      (paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) :=
    (mem_nonParallelLocus_iff _ _ _ x).mpr
      ⟨f55 U ρ 0 x, ![f55 U ρ 0 x, f55 U ρ 1 x, f55 U ρ 2 x, f55 U ρ 4 x],
        by rw [hval]; exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 3 hρ) (by norm_num))⟩
  have heq := (isWeaklyTSymmetricIIIAt_iff _ _ _ _ _ _).mp
    ((isChakiPseudosymmetricAt_iff _ _ _ φ x).mp (hφ x hx_mem))
    (f55 U ρ 0 x) ![f55 U ρ 0 x, f55 U ρ 1 x, f55 U ρ 2 x, f55 U ρ 4 x]
  let F : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  have hw : ![f55 U ρ 0 x, f55 U ρ 1 x, f55 U ρ 2 x, f55 U ρ 4 x] =
      fun t ↦ f55 U ρ (F t) x := by ext t; fin_cases t <;> rfl
  have hv (s : Fin 4) :
      Function.update (fun t : Fin 4 ↦ f55 U ρ (F t) x) s (f55 U ρ 0 x) =
        fun t ↦ f55 U ρ (Function.update F s 0 t) x := by
    ext t; by_cases ht : t = s <;> simp [ht]
  have hR (g : Fin 4 → Fin 5) :
      toMultilinear 𝓘(ℝ, Eucl 5) U 3 (paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ) x)
          (fun t ↦ f55 U ρ (g t) x) = riemann55 ρ (g 0) (g 1) (g 2) (g 3) := by
    rw [toMultilinear_apply, evalCov_paperRiemann04CovForm,
      show (fun t ↦ f55 U ρ (g t) x) =
        ![f55 U ρ (g 0) x, f55 U ρ (g 1) x, f55 U ρ (g 2) x, f55 U ρ (g 3) x] by
        ext t; fin_cases t <;> rfl, paperRiemann04_f55 U hρ]
  have hz : riemannB 0 1 2 4 = 0 ∧ riemannB 0 0 2 4 = 0 ∧
      riemannB 0 1 0 4 = 0 ∧ riemannB 0 1 2 0 = 0 := by decide
  rw [hval, evalCov_paperRiemann04CovForm, paperRiemann04_f55 U hρ, covectorActML_apply, hw,
    Fin.sum_univ_four] at heq
  simp only [hv, hR, F, Function.update_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, riemann55_eq_int, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2,
    Int.cast_zero, mul_zero, add_zero, sub_self, neg_zero] at heq
  exact div_ne_zero (pow_ne_zero 3 hρ) (by norm_num) (neg_eq_zero.mp heq)

/-! ### 3. Orthonormal Frame Characterization and Conditions `(B1)–(B4)` -/

private def covDeriv0kML55 (U : Opens (Eucl 5))
    (cov : CovariantDerivative 𝓘(ℝ, Eucl 5) (Eucl 5) (TangentSpace 𝓘(ℝ, Eucl 5) : U → Type _))
    (p : ℕ) (T : Π y : U, CovForm 𝓘(ℝ, Eucl 5) U p y) (x : U) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (p + 2) ↦ TangentSpace 𝓘(ℝ, Eucl 5) x) ℝ :=
  toMultilinear 𝓘(ℝ, Eucl 5) U (p + 1) (covFormConnOfCov 𝓘(ℝ, Eucl 5) U cov p T x)

private theorem covDeriv0kML55_apply (U : Opens (Eucl 5))
    (cov : CovariantDerivative 𝓘(ℝ, Eucl 5) (Eucl 5) (TangentSpace 𝓘(ℝ, Eucl 5) : U → Type _))
    (p : ℕ) (T : Π y : U, CovForm 𝓘(ℝ, Eucl 5) U p y) (x : U)
    (v : Fin (p + 2) → TangentSpace 𝓘(ℝ, Eucl 5) x) :
    covDeriv0kML55 U cov p T x v = covDeriv0k cov p T x (v 0) (Fin.tail v) := by
  rw [covDeriv0kML55, toMultilinear_apply, evalCov_succ, covDeriv0k_def]

private def cycSum55 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 5 ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 5 ↦ V) ℝ :=
  M + M.domDomCongr (Equiv.swap 0 2 * Equiv.swap 0 1) +
    M.domDomCongr (Equiv.swap 0 1 * Equiv.swap 0 2)

private theorem cycSum55_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 5 ↦ V) ℝ) (v : Fin 5 → V) :
    cycSum55 M v = M v + M ![v 1, v 2, v 0, v 3, v 4] + M ![v 2, v 0, v 1, v 3, v 4] := by
  let σ₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 2
  have h1 : v ∘ σ₁ = ![v 1, v 2, v 0, v 3, v 4] := by
    ext s; fin_cases s <;> exact congrArg v (by decide)
  have h2 : v ∘ σ₂ = ![v 2, v 0, v 1, v 3, v 4] := by
    ext s; fin_cases s <;> exact congrArg v (by decide)
  simp only [cycSum55, _root_.add_apply, MultilinearMap.domDomCongr_apply]
  change M v + M (v ∘ σ₁) + M (v ∘ σ₂) = _; rw [h1, h2]

private theorem tail_vec5_55 {α : Type*} (a b c d e : α) :
    Fin.tail ![a, b, c, d, e] = ![b, c, d, e] := by ext s; fin_cases s <;> rfl

/-- Orthonormal frame characterization of `CondB1` with respect to `f55`. -/
theorem condB1_iff_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (cov : CovariantDerivative 𝓘(ℝ, Eucl 5) (Eucl 5) (TangentSpace 𝓘(ℝ, Eucl 5) : U → Type _))
    (T : Π y : U, CovForm 𝓘(ℝ, Eucl 5) U 3 y) :
    CondB1 cov T ↔
      ∀ (x : U) (h i j k l : Fin 5),
        covDeriv0k cov 3 T x (f55 U ρ h x) ![f55 U ρ i x, f55 U ρ j x, f55 U ρ k x, f55 U ρ l x] +
        covDeriv0k cov 3 T x (f55 U ρ i x) ![f55 U ρ j x, f55 U ρ h x, f55 U ρ k x, f55 U ρ l x] +
        covDeriv0k cov 3 T x (f55 U ρ j x) ![f55 U ρ h x, f55 U ρ i x, f55 U ρ k x, f55 U ρ l x] =
          0 := by
  rw [condB1_iff]
  refine ⟨fun H x h i j k l ↦ H x _ _ _ _ _, fun H x vh vi vj vk vl ↦ ?_⟩
  have hM : cycSum55 (covDeriv0kML55 U cov 3 T x) = 0 := by
    refine Module.Basis.ext_multilinear (fun _ ↦ f55Basis U hρ x) fun idx ↦ ?_
    rw [show (fun s : Fin 5 ↦ f55Basis U hρ x (idx s)) =
      ![f55 U ρ (idx 0) x, f55 U ρ (idx 1) x, f55 U ρ (idx 2) x, f55 U ρ (idx 3) x,
        f55 U ρ (idx 4) x] by ext s; fin_cases s <;> simp,
      cycSum55_apply, _root_.zero_apply]
    simp only [covDeriv0kML55_apply, Matrix.cons_val_zero, tail_vec5_55]
    exact H x (idx 0) (idx 1) (idx 2) (idx 3) (idx 4)
  have hv := DFunLike.congr_fun hM ![vh, vi, vj, vk, vl]
  rw [cycSum55_apply, _root_.zero_apply] at hv
  simpa only [covDeriv0kML55_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, tail_vec5_55]
    using hv

private theorem oneForm_eq_zero_of_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1)
    (h : ∀ (x : U) (a : Fin 5), evalOneForm α x (f55 U ρ a x) = 0) : α = 0 := by
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [show v = ![v 0] by ext s; fin_cases s; rfl]
  have h1 : evalOneForm α x (v 0) = oneFormToCovForm α x (v 0) := by
    rw [evalOneForm_def, oneFormToCovForm_apply]
  rw [← evalOneForm_def α x (v 0), ← evalOneForm_def 0 x (v 0), evalOneForm_zero, h1,
    ← sum_f55Proj_smul_f55 U hρ x (v 0), map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul, oneFormToCovForm_apply, ← evalOneForm_def, h x a, mul_zero]

private theorem evalCov_paperRiemann04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (y : U)
    (a b c d : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U 3 (paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ) y)
        ![f55 U ρ a y, f55 U ρ b y, f55 U ρ c y, f55 U ρ d y] =
      (ρ ^ 2 * (1 / 4 : ℝ)) * (riemannB a b c d : ℝ) := by
  rw [evalCov_paperRiemann04CovForm, paperRiemann04_f55 U hρ, riemann55_eq_int]; ring

private theorem evalCov_weyl04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (y : U)
    (a b c d : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U 3 (weyl04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ) y)
        ![f55 U ρ a y, f55 U ρ b y, f55 U ρ c y, f55 U ρ d y] =
      (ρ ^ 2 * (1 / 4 : ℝ)) * (weylB a b c d : ℝ) := by
  rw [evalCov_weyl04CovForm, weyl04_f55 U hρ, weyl55_eq_int]; ring

private theorem evalCov_concircular04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (y : U)
    (a b c d : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U 3 (concircular04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ) y)
        ![f55 U ρ a y, f55 U ρ b y, f55 U ρ c y, f55 U ρ d y] =
      (ρ ^ 2 * (1 / 20 : ℝ)) * (concircularB a b c d : ℝ) := by
  rw [evalCov_concircular04CovForm, concircular04_f55 U hρ, riemann55_eq_int,
    kdB_cast a d, kdB_cast b c, kdB_cast a c, kdB_cast b d, concircularB]
  push_cast; ring

private theorem evalCov_conharmonic04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (y : U)
    (a b c d : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U 3 (conharmonic04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ) y)
        ![f55 U ρ a y, f55 U ρ b y, f55 U ρ c y, f55 U ρ d y] =
      (ρ ^ 2 * (1 / 12 : ℝ)) * (conharmonicB a b c d : ℝ) := by
  rw [evalCov_conharmonic04CovForm, conharmonic04_f55 U hρ, weyl55_eq_int,
    kdB_cast a d, kdB_cast b c, kdB_cast a c, kdB_cast b d, conharmonicB]
  push_cast; ring

private theorem evalCov_projective04_f55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) (y : U)
    (a b c d : Fin 5) :
    evalCov 𝓘(ℝ, Eucl 5) U 3 (projective04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ) y)
        ![f55 U ρ a y, f55 U ρ b y, f55 U ρ c y, f55 U ρ d y] =
      (ρ ^ 2 * (1 / 16 : ℝ)) * (projectiveB a b c d : ℝ) := by
  rw [evalCov_projective04CovForm, projective04_f55 U hρ, riemann55_eq_int, ricci55_eq_int,
    ricci55_eq_int, kdB_cast a d, kdB_cast b d, projectiveB]
  push_cast; ring

/-- Condition `(B1)` holds for `R` on Example 5.5 (`main.tex:828-829`). -/
theorem condB1_riemann_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) :
    CondB1 (lc55 U ρ hρ) (paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) := by
  have hp := (isProperGenCurvTensor_iff (lc55 U ρ hρ) (metric55 U ρ hρ)
    (paperRiemann (lc55 U ρ hρ))).mp (isProperGenCurvTensor_paperRiemann (metric55 U ρ hρ)
      (lc55 U ρ hρ) (isLeviCivita_lc55 U ρ hρ))
  have heq : (fun y : U ↦ mlToCovForm 3 (lower13 (metric55 U ρ hρ)
      (paperRiemann (lc55 U ρ hρ)) y)) =
      paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ) := by
    funext y; refine covForm_ext 𝓘(ℝ, Eucl 5) U 3 fun w ↦ ?_
    rw [evalCov_mlToCovForm, evalCov_paperRiemann04CovForm, lower13_apply, paperRiemann04_apply]
  rw [← heq]; exact hp.2

/-- Condition `(B1)` holds for the concircular curvature tensor `K` on Example 5.5
(`main.tex:828-829`). -/
theorem condB1_concircular_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0) :
    CondB1 (lc55 U ρ hρ) (concircular04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) := by
  rw [condB1_iff_f55 U hρ]; intro x h i j k l
  have hcd := covDeriv0k_p3_f55 U hρ (smoothCovForm_concircular04CovForm (metric55 U ρ hρ)
    (lc55 U ρ hρ)) x (fun a b c d ↦ (ρ ^ 2 * (1 / 20 : ℝ)) * (concircularB a b c d : ℝ))
    (evalCov_concircular04_f55 U hρ)
  rw [hcd h i j k l, hcd i j h k l, hcd j h i k l]
  have hmul (u v : ℝ) : (ρ / 2 * u) * (ρ ^ 2 * (1 / 20 : ℝ) * v) = (ρ ^ 3 / 40) * (u * v) := by
    ring
  simp only [omega55_eq_int, hmul, ← mul_add, ← Finset.mul_sum]
  have hint := congrArg (Int.cast : ℤ → ℝ) (concircularB_cyc_eq h i j k l)
  simp only [nablaB] at hint; push_cast at hint
  linear_combination (ρ ^ 3 / 40 : ℝ) * hint

private theorem not_condB1_B3_of_witness (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ}
    (hρ : ρ ≠ 0) {T : Π y : U, CovForm 𝓘(ℝ, Eucl 5) U 3 y}
    (hT : SmoothCovForm (I := 𝓘(ℝ, Eucl 5)) 3 T)
    (Tcomp : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) (c : ℝ) (hc : c ≠ 0)
    (hTeq : ∀ (y : U) (a b c' d : Fin 5),
      evalCov 𝓘(ℝ, Eucl 5) U 3 (T y) ![f55 U ρ a y, f55 U ρ b y, f55 U ρ c' y, f55 U ρ d y] =
        (ρ ^ 2 * c) * (Tcomp a b c' d : ℝ))
    (h i j k l : Fin 5)
    (hcyc : nablaB Tcomp h i j k l + nablaB Tcomp i j h k l + nablaB Tcomp j h i k l ≠ 0)
    (hz1 : Tcomp i j k l = 0) (hz2 : Tcomp j h k l = 0) (hz3 : Tcomp h i k l = 0) :
    ¬ CondB1 (lc55 U ρ hρ) T ∧ ∀ α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1, ¬ CondB3 (lc55 U ρ hρ) T α := by
  rcases hU with ⟨x₀, hx₀⟩; let x : U := ⟨x₀, hx₀⟩
  have hsum :
      covDeriv0k (lc55 U ρ hρ) 3 T x (f55 U ρ h x)
          ![f55 U ρ i x, f55 U ρ j x, f55 U ρ k x, f55 U ρ l x] +
        covDeriv0k (lc55 U ρ hρ) 3 T x (f55 U ρ i x)
          ![f55 U ρ j x, f55 U ρ h x, f55 U ρ k x, f55 U ρ l x] +
        covDeriv0k (lc55 U ρ hρ) 3 T x (f55 U ρ j x)
          ![f55 U ρ h x, f55 U ρ i x, f55 U ρ k x, f55 U ρ l x] =
        (ρ ^ 3 * c / 2) *
          ((nablaB Tcomp h i j k l + nablaB Tcomp i j h k l + nablaB Tcomp j h i k l : ℤ) : ℝ) := by
    have hcd := covDeriv0k_p3_f55 U hρ hT x (fun a b c' d ↦ (ρ ^ 2 * c) * (Tcomp a b c' d : ℝ))
      hTeq
    rw [hcd h i j k l, hcd i j h k l, hcd j h i k l]
    have hmul (u v : ℝ) : (ρ / 2 * u) * (ρ ^ 2 * c * v) = (ρ ^ 3 * c / 2) * (u * v) := by ring
    simp only [omega55_eq_int, hmul, ← mul_add, ← Finset.mul_sum, nablaB]
    push_cast; ring
  have hne0 : (ρ ^ 3 * c / 2) *
      ((nablaB Tcomp h i j k l + nablaB Tcomp i j h k l + nablaB Tcomp j h i k l : ℤ) : ℝ) ≠
      0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 3 hρ) hc) (by norm_num))
      (Int.cast_ne_zero.mpr hcyc)
  refine ⟨fun hB1 ↦ ?_, fun α hB3 ↦ ?_⟩
  · have hb := (condB1_iff (lc55 U ρ hρ) T).mp hB1 x (f55 U ρ h x) (f55 U ρ i x) (f55 U ρ j x)
      (f55 U ρ k x) (f55 U ρ l x)
    exact hne0 (hsum.symm.trans hb)
  · have hb := (condB3_iff (lc55 U ρ hρ) T α).mp hB3 x (f55 U ρ h x) (f55 U ρ i x) (f55 U ρ j x)
      (f55 U ρ k x) (f55 U ρ l x)
    rw [hsum, hTeq, hTeq, hTeq, hz1, hz2, hz3] at hb
    simp only [Int.cast_zero, mul_zero, add_zero] at hb
    exact hne0 hb

/-- On nonempty `U`, Example 5.5 fails `(B1)` and `(B3)` for `C` (`main.tex:828-829`). -/
theorem not_condB1_weyl_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ CondB1 (lc55 U ρ hρ) (weyl04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) :=
  (not_condB1_B3_of_witness U hU hρ (smoothCovForm_weyl04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ))
    weylB (1 / 4) (by norm_num) (evalCov_weyl04_f55 U hρ) 0 1 2 0 4
    (by decide) (by decide) (by decide) (by decide)).1

/-- On nonempty `U`, `(B3)` fails for `C` for every `1`-form `α` (`main.tex:828-829`). -/
theorem not_condB3_weyl_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1) :
    ¬ CondB3 (lc55 U ρ hρ) (weyl04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α :=
  (not_condB1_B3_of_witness U hU hρ (smoothCovForm_weyl04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ))
    weylB (1 / 4) (by norm_num) (evalCov_weyl04_f55 U hρ) 0 1 2 0 4
    (by decide) (by decide) (by decide) (by decide)).2 α

/-- On nonempty `U`, Example 5.5 fails `(B1)` for `conh(R)` (`main.tex:828-829`). -/
theorem not_condB1_conharmonic_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ CondB1 (lc55 U ρ hρ) (conharmonic04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) :=
  (not_condB1_B3_of_witness U hU hρ
    (smoothCovForm_conharmonic04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ))
    conharmonicB (1 / 12) (by norm_num) (evalCov_conharmonic04_f55 U hρ) 0 1 2 0 4
    (by decide) (by decide) (by decide) (by decide)).1

/-- On nonempty `U`, `(B3)` fails for `conh(R)` for every `1`-form `α` (`main.tex:828-829`). -/
theorem not_condB3_conharmonic_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1) :
    ¬ CondB3 (lc55 U ρ hρ) (conharmonic04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α :=
  (not_condB1_B3_of_witness U hU hρ
    (smoothCovForm_conharmonic04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ))
    conharmonicB (1 / 12) (by norm_num) (evalCov_conharmonic04_f55 U hρ) 0 1 2 0 4
    (by decide) (by decide) (by decide) (by decide)).2 α

/-- On nonempty `U`, Example 5.5 fails `(B1)` for `P` (`main.tex:828-829`). -/
theorem not_condB1_projective_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ CondB1 (lc55 U ρ hρ) (projective04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) :=
  (not_condB1_B3_of_witness U hU hρ
    (smoothCovForm_projective04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ))
    projectiveB (1 / 16) (by norm_num) (evalCov_projective04_f55 U hρ) 0 1 2 3 1
    (by decide) (by decide) (by decide) (by decide)).1

/-- On nonempty `U`, `(B3)` fails for `P` for every `1`-form `α` (`main.tex:828-829`). -/
theorem not_condB3_projective_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1) :
    ¬ CondB3 (lc55 U ρ hρ) (projective04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α :=
  (not_condB1_B3_of_witness U hU hρ
    (smoothCovForm_projective04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ))
    projectiveB (1 / 16) (by norm_num) (evalCov_projective04_f55 U hρ) 0 1 2 3 1
    (by decide) (by decide) (by decide) (by decide)).2 α

private theorem eq_zero_of_condB2_f55_witness (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {T : Π y : U, CovForm 𝓘(ℝ, Eucl 5) U 3 y}
    (Tcomp : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) (c : ℝ) (hc : c ≠ 0)
    (hTeq : ∀ (y : U) (a b c' d : Fin 5),
      evalCov 𝓘(ℝ, Eucl 5) U 3 (T y) ![f55 U ρ a y, f55 U ρ b y, f55 U ρ c' y, f55 U ρ d y] =
        (ρ ^ 2 * c) * (Tcomp a b c' d : ℝ))
    (hw : Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hne : ∀ h : Fin 5, (let w := hw h; Tcomp w.1 w.2.1 w.2.2.1 w.2.2.2) ≠ 0)
    (hz1 : ∀ h : Fin 5, (let w := hw h; Tcomp w.2.1 h w.2.2.1 w.2.2.2) = 0)
    (hz2 : ∀ h : Fin 5, (let w := hw h; Tcomp h w.1 w.2.2.1 w.2.2.2) = 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1} (hB2 : CondB2 T α) : α = 0 := by
  refine oneForm_eq_zero_of_f55 U hρ α fun x h ↦ ?_
  let w := hw h
  have hb := (condB2_iff T α).mp hB2 x (f55 U ρ h x) (f55 U ρ w.1 x) (f55 U ρ w.2.1 x)
    (f55 U ρ w.2.2.1 x) (f55 U ρ w.2.2.2 x)
  rw [hTeq, hTeq, hTeq, hz1 h, hz2 h] at hb
  simp only [Int.cast_zero, mul_zero, add_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hρ) hc) (Int.cast_ne_zero.mpr (hne h)))

/-- Condition `(B2)` for `R` forces `α = 0` on `U` (`main.tex:828-829`). -/
theorem eq_zero_of_condB2_riemann_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1}
    (h : CondB2 (paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α) : α = 0 :=
  eq_zero_of_condB2_f55_witness U hρ riemannB (1 / 4) (by norm_num)
    (evalCov_paperRiemann04_f55 U hρ)
    ![(1, 2, 1, 2), (0, 2, 0, 2), (0, 1, 3, 4), (0, 1, 3, 4), (0, 1, 3, 4)]
    (by decide) (by decide) (by decide) h

/-- Condition `(B2)` for `C` forces `α = 0` on `U` (`main.tex:828-829`). -/
theorem eq_zero_of_condB2_weyl_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1}
    (h : CondB2 (weyl04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α) : α = 0 :=
  eq_zero_of_condB2_f55_witness U hρ weylB (1 / 4) (by norm_num) (evalCov_weyl04_f55 U hρ)
    ![(1, 3, 0, 4), (0, 3, 0, 3), (0, 1, 0, 1), (0, 1, 0, 1), (0, 1, 0, 1)]
    (by decide) (by decide) (by decide) h

/-- Condition `(B2)` for `conh(R)` forces `α = 0` on `U` (`main.tex:828-829`). -/
theorem eq_zero_of_condB2_conharmonic_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1}
    (h : CondB2 (conharmonic04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α) : α = 0 :=
  eq_zero_of_condB2_f55_witness U hρ conharmonicB (1 / 12) (by norm_num)
    (evalCov_conharmonic04_f55 U hρ)
    ![(1, 2, 1, 2), (0, 2, 0, 2), (0, 1, 0, 1), (0, 1, 0, 1), (0, 1, 0, 1)]
    (by decide) (by decide) (by decide) h

/-- Condition `(B2)` for `K` forces `α = 0` on `U` (`main.tex:828-829`). -/
theorem eq_zero_of_condB2_concircular_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1}
    (h : CondB2 (concircular04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α) : α = 0 :=
  eq_zero_of_condB2_f55_witness U hρ concircularB (1 / 20) (by norm_num)
    (evalCov_concircular04_f55 U hρ)
    ![(1, 2, 1, 2), (0, 2, 0, 2), (0, 1, 0, 1), (0, 1, 0, 1), (0, 1, 0, 1)]
    (by decide) (by decide) (by decide) h

/-- Condition `(B2)` for `P` forces `α = 0` on `U` (`main.tex:828-829`). -/
theorem eq_zero_of_condB2_projective_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1}
    (h : CondB2 (projective04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α) : α = 0 :=
  eq_zero_of_condB2_f55_witness U hρ projectiveB (1 / 16) (by norm_num)
    (evalCov_projective04_f55 U hρ)
    ![(1, 2, 1, 2), (0, 2, 0, 2), (0, 1, 0, 1), (0, 1, 0, 1), (0, 1, 0, 1)]
    (by decide) (by decide) (by decide) h

/-- Condition `(B3)` for `R` forces `α = 0` on `U` (`main.tex:828-829`). -/
theorem eq_zero_of_condB3_riemann_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1}
    (h : CondB3 (lc55 U ρ hρ) (paperRiemann04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α) :
    α = 0 := by
  refine eq_zero_of_condB2_riemann_55 U hρ ((condB2_iff _ _).mpr fun x u v w y z ↦ ?_)
  have h1 := (condB1_iff (lc55 U ρ hρ) _).mp (condB1_riemann_55 U hρ) x u v w y z
  have h3 := (condB3_iff (lc55 U ρ hρ) _ α).mp h x u v w y z
  linarith

/-- Condition `(B3)` for `K` forces `α = 0` on `U` (`main.tex:828-829`). -/
theorem eq_zero_of_condB3_concircular_55 (U : Opens (Eucl 5)) {ρ : ℝ} (hρ : ρ ≠ 0)
    {α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1}
    (h : CondB3 (lc55 U ρ hρ) (concircular04CovForm (metric55 U ρ hρ) (lc55 U ρ hρ)) α) :
    α = 0 := by
  refine eq_zero_of_condB2_concircular_55 U hρ ((condB2_iff _ _).mpr fun x u v w y z ↦ ?_)
  have h1 := (condB1_iff (lc55 U ρ hρ) _).mp (condB1_concircular_55 U hρ) x u v w y z
  have h3 := (condB3_iff (lc55 U ρ hρ) _ α).mp h x u v w y z
  linarith

/-- On nonempty `U`, condition `(B4)` fails for `S` for every `1`-form `α` (`main.tex:828-829`). -/
theorem not_condB4_ricci_55 (U : Opens (Eucl 5)) (hU : U.1.Nonempty) {ρ : ℝ} (hρ : ρ ≠ 0)
    (α : SmoothForm 𝓘(ℝ, Eucl 5) U ℝ 1) :
    ¬ CondB4 (lc55 U ρ hρ) (paperRicciCovForm (lc55 U ρ hρ)) α := by
  intro hB4
  rcases hU with ⟨x₀, hx₀⟩; let x : U := ⟨x₀, hx₀⟩
  have hb := (condB4_iff (lc55 U ρ hρ) _ α).mp hB4 x (f55 U ρ 0 x) (f55 U ρ 2 x) (f55 U ρ 3 x)
  have hcd := fun a b c ↦ covDeriv0k_p1_f55 U hρ
    (smoothCovForm_paperRicciCovForm (lc55 U ρ hρ)) x (ricci55 ρ)
    (fun y p q ↦ by rw [evalCov_paperRicciCovForm]; exact paperRicci_f55 U hρ y p q) a b c
  rw [hcd 0 2 3, hcd 2 0 3, evalCov_paperRicciCovForm, evalCov_paperRicciCovForm] at hb
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hb
  rw [paperRicci_f55 U hρ, paperRicci_f55 U hρ] at hb
  have hdiff : -(∑ m : Fin 5, (omegaB 0 2 m * ricciB m 3 + omegaB 0 3 m * ricciB 2 m)) -
      -(∑ m : Fin 5, (omegaB 2 0 m * ricciB m 3 + omegaB 2 3 m * ricciB 0 m)) = -6 := by decide
  have hz : ricciB 2 3 = 0 ∧ ricciB 0 3 = 0 := by decide
  have hmul (u v : ℝ) : (ρ / 2 * u) * (ρ ^ 2 / 4 * v) = (ρ ^ 3 / 8) * (u * v) := by ring
  simp only [omega55_eq_int, ricci55_eq_int, hmul, ← mul_add, ← Finset.mul_sum,
    hz.1, hz.2, Int.cast_zero, mul_zero, sub_self] at hb
  have hdr := congrArg (Int.cast : ℤ → ℝ) hdiff; push_cast at hdr
  have hval : (ρ ^ 3 / 8 : ℝ) * (-6) = 0 := by linear_combination -(ρ ^ 3 / 8 : ℝ) * hdr + hb
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hρ) (by norm_num)) (by norm_num) hval

end

end Papers.arxiv_1405_2181
