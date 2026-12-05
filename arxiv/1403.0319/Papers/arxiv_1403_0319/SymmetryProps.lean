module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youjiang Lin, Gangsong Leng, Lujun Guo, "A
   new approach to Steiner symmetrization of coercive convex functions", arXiv:1403.0319v1,
   https://arxiv.org/abs/1403.0319. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1403_0319.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetry, Monotonicity, and Comparison Properties of Functional Steiner Symmetrization

Symmetry preservation, unconditionality via iterated Steiner symmetrization, monotonicity,
evenness about projected centers, equality with the Artstein–Klartag–Milman transformation under
axis symmetry, and the explicit one-dimensional comparison example for functional Steiner
symmetrization.

## Main declarations

- `Papers.«arxiv-1403.0319».convex_epigraph_of_symm_mono_halfspace`: hyperplane symmetry, radial
  monotonicity along `u`, and convexity on the closed half-space `{x | 0 ≤ ⟪u, x⟫}` imply global
  epigraph convexity.
- `Papers.«arxiv-1403.0319».steinerSymm_isSymmetricAboutHyperplane`: `steinerSymm u f` is symmetric
  about `u^\perp`.
- `Papers.«arxiv-1403.0319».steinerSymm_preserves_orth_symmetry`: Steiner symmetrization along an
  orthogonal unit direction `u₂` preserves hyperplane symmetry about `u₁^\perp`.
- `Papers.«arxiv-1403.0319».iterSteinerSymm`, `Papers.«arxiv-1403.0319».stdBasisSteinerSymm`,
  `Papers.«arxiv-1403.0319».stdBasisSteinerSymm_isUnconditional`,
  `Papers.«arxiv-1403.0319».exists_iterated_steinerSymm_unconditional`: `n` Steiner
  symmetrizations along the standard orthonormal basis produce an unconditional function.
- `Papers.«arxiv-1403.0319».steinerSymm_mono`: monotonicity of `steinerSymm u`.
- `Papers.«arxiv-1403.0319».steinerSymm_isEvenAbout_orthProj`,
  `Papers.«arxiv-1403.0319».steinerSymm_even_of_even`: evenness about `z` transfers to evenness
  about `orthProj u z`.
- `Papers.«arxiv-1403.0319».steinerSymm1D_eq_tildeSteinerSymm1D_of_symm`,
  `Papers.«arxiv-1403.0319».steinerSymm_eq_tildeSteinerSymm_of_slice_symm`: equality of `S_u f` and
  `\widetilde{S}_u f` under slicewise axis symmetry.
- `Papers.«arxiv-1403.0319».example1Fun`,
  `Papers.«arxiv-1403.0319».example1Fun_isCoerciveConvexReal`,
  `Papers.«arxiv-1403.0319».example1TildeFormula`,
  `Papers.«arxiv-1403.0319».example1_tildeSteinerSymm1D_eq`,
  `Papers.«arxiv-1403.0319».example1G`, `Papers.«arxiv-1403.0319».example1_steinerSymm1D_char`,
  `Papers.«arxiv-1403.0319».example1_equality_at_ten_div_twentyseven`,
  `Papers.«arxiv-1403.0319».example1_tildeSteiner_lt_steiner_iff`: explicit formulas and sharp
  comparison for `f(x) = x^3` (`x ≥ 0`), `x^2` (`x ≤ 0`).

## Source correspondence

- `new3.tex` (`arXiv:1403.0319v1`):
  - Lemma 2: `convex_epigraph_of_symm_mono_halfspace`
  - Lemma 3: `steinerSymm_preserves_orth_symmetry`
  - Proposition 2.3: `iterSteinerSymm`, `stdBasisSteinerSymm`,
    `stdBasisSteinerSymm_isUnconditional`, `exists_iterated_steinerSymm_unconditional`
  - Proposition 2.4: `steinerSymm_mono`
  - Proposition 2.5: `steinerSymm_isEvenAbout_orthProj`
  - Section 3.1 (ii)–(iii): `steinerSymm1D_eq_tildeSteinerSymm1D_of_symm`,
    `steinerSymm_eq_tildeSteinerSymm_of_slice_symm`
  - Example 1 (eqs. (3.1)–(3.4)): `example1Fun`, `example1TildeFormula`,
    `example1_tildeSteinerSymm1D_eq`, `example1G`, `example1_steinerSymm1D_char`,
    `example1_equality_at_ten_div_twentyseven`, `example1_tildeSteiner_lt_steiner_iff`

## Formalization notes

In `new3.tex` (line 1216), the commentary after Example 1 states `$Sf > \widetilde{S}f$`. In fact,
`example1_equality_at_ten_div_twentyseven` and `example1_tildeSteiner_lt_steiner_iff` prove that
equality holds at `x = 0` (value `0`) and at `|x| = 10 / 27` (value `64 / 729`), while strict
inequality `\widetilde{S} f(x) < S f(x)` holds for all other `x ∈ ℝ`.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_1403_0319

private lemma ereal_coe_mul_le_mul {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · exact (EReal.coe_mul_le_coe_mul_iff hc_pos x y).mpr hxy

private lemma ereal_convex_comb_self {lam : Set.Icc (0 : ℝ) 1} {y : EReal} (hbot : y ≠ ⊥) :
    ((lam : ℝ) : EReal) * y + ((1 - (lam : ℝ) : ℝ) : EReal) * y = y := by
  rcases eq_or_ne y ⊤ with rfl | htop
  · rcases eq_or_lt_of_le lam.2.1 with h0 | hpos
    · rw [← h0]; simp
    · rw [EReal.coe_mul_top_of_pos hpos]
      rcases eq_or_lt_of_le (sub_nonneg.mpr lam.2.2) with h1 | h1pos
      · rw [← h1]; simp
      · rw [EReal.coe_mul_top_of_pos h1pos]; rfl
  · rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring

section HalfspaceConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function symmetric about `u^\perp`, nondecreasing in `|t|` along lines `x' + t u`, and
having a convex epigraph on the closed half-space `{x | 0 ≤ ⟪u, x⟫}` has a globally convex
epigraph. -/
theorem convex_epigraph_of_symm_mono_halfspace {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hsymm : IsSymmetricAboutHyperplane u f)
    (hmono : ∀ x' : E, ⟪u, x'⟫ = 0 → ∀ t₁ t₂ : ℝ, |t₁| ≤ |t₂| →
      f (x' + t₁ • u) ≤ f (x' + t₂ • u))
    (hhalf : Convex ℝ {p : E × ℝ | 0 ≤ ⟪u, p.1⟫ ∧ f p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ (epigraph f) := by
  have hsymm_abs : ∀ z : E, f (orthProj u z + |⟪u, z⟫| • u) = f z := by
    intro z
    have hz' : ⟪u, orthProj u z⟫ = 0 := inner_orthProj_eq_zero hu z
    rcases le_or_gt 0 ⟪u, z⟫ with hpos | hneg
    · rw [abs_of_nonneg hpos, orthProj_add_inner_smul]
    · rw [abs_of_neg hneg, neg_smul, ← sub_eq_add_neg,
        ← (isSymmetricAboutHyperplane_def u f).mp hsymm (orthProj u z) hz' ⟪u, z⟫,
        orthProj_add_inner_smul]
  intro ⟨x, r⟩ hr ⟨y, s⟩ hs a b ha hb hab
  simp only [epigraph_def, mem_ofPred_eq] at hr hs ⊢
  set x' : E := orthProj u x
  set y' : E := orthProj u y
  set tx : ℝ := ⟪u, x⟫
  set ty : ℝ := ⟪u, y⟫
  set xpos : E := x' + |tx| • u
  set ypos : E := y' + |ty| • u
  have hx' : ⟪u, x'⟫ = 0 := inner_orthProj_eq_zero hu x
  have hy' : ⟪u, y'⟫ = 0 := inner_orthProj_eq_zero hu y
  have hxpos_mem : (xpos, r) ∈ {p : E × ℝ | 0 ≤ ⟪u, p.1⟫ ∧ f p.1 ≤ (p.2 : EReal)} := by
    refine ⟨?_, ?_⟩
    · rw [inner_add_smul hu hx' |tx|]
      exact abs_nonneg tx
    · rw [hsymm_abs x]
      exact hr
  have hypos_mem : (ypos, s) ∈ {p : E × ℝ | 0 ≤ ⟪u, p.1⟫ ∧ f p.1 ≤ (p.2 : EReal)} := by
    refine ⟨?_, ?_⟩
    · rw [inner_add_smul hu hy' |ty|]
      exact abs_nonneg ty
    · rw [hsymm_abs y]
      exact hs
  have hcomb := (hhalf hxpos_mem hypos_mem ha hb hab).2
  change f (a • xpos + b • ypos) ≤ ((a * r + b * s : ℝ) : EReal) at hcomb
  have hz' : ⟪u, a • x' + b • y'⟫ = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, hx', hy']
    ring
  have hxy_eq : a • x + b • y = (a • x' + b • y') + (a * tx + b * ty) • u := by
    have hx_eq : x = x' + tx • u := (orthProj_add_inner_smul u x).symm
    have hy_eq : y = y' + ty • u := (orthProj_add_inner_smul u y).symm
    conv_lhs => rw [hx_eq, hy_eq]
    module
  have hpos_eq : a • xpos + b • ypos = (a • x' + b • y') + (a * |tx| + b * |ty|) • u := by
    dsimp only [xpos, ypos]
    module
  have habs_le : |a * tx + b * ty| ≤ abs (a * |tx| + b * |ty|) := by
    have hnonneg : 0 ≤ a * |tx| + b * |ty| := by positivity
    rw [abs_of_nonneg hnonneg]
    calc |a * tx + b * ty|
        ≤ |a * tx| + |b * ty| := abs_add_le _ _
      _ = |a| * |tx| + |b| * |ty| := by rw [abs_mul, abs_mul]
      _ = a * |tx| + b * |ty| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  change f (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal)
  rw [hxy_eq]
  refine (hmono (a • x' + b • y') hz' (a * tx + b * ty) (a * |tx| + b * |ty|) habs_le).trans ?_
  rwa [← hpos_eq]

/-- Half-space Jensen formulation of global epigraph convexity under hyperplane symmetry and radial
monotonicity along `u`. -/
theorem convex_epigraph_of_symm_mono_halfspace_jensen {u : E} (hu : ‖u‖ = 1) {f : E → EReal}
    (hsymm : IsSymmetricAboutHyperplane u f)
    (hmono : ∀ x' : E, ⟪u, x'⟫ = 0 → ∀ t₁ t₂ : ℝ, |t₁| ≤ |t₂| →
      f (x' + t₁ • u) ≤ f (x' + t₂ • u))
    (hhalf : ∀ x y : E, 0 ≤ ⟪u, x⟫ → 0 ≤ ⟪u, y⟫ → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y) :
    Convex ℝ (epigraph f) := by
  refine convex_epigraph_of_symm_mono_halfspace hu hsymm hmono ?_
  intro ⟨x, r⟩ ⟨hx0, hxr⟩ ⟨y, s⟩ ⟨hy0, hys⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · change 0 ≤ ⟪u, a • x + b • y⟫
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    positivity
  · change f (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal)
    calc f (a • x + b • y)
        ≤ (a : EReal) * f x + (b : EReal) * f y := hhalf x y hx0 hy0 a b ha hb hab
      _ ≤ (a : EReal) * (r : EReal) + (b : EReal) * (s : EReal) :=
          add_le_add (ereal_coe_mul_le_mul ha hxr) (ereal_coe_mul_le_mul hb hys)
      _ = ((a * r + b * s : ℝ) : EReal) := by
          simp only [EReal.coe_add, EReal.coe_mul]

end HalfspaceConvexity

section SymmetryAndMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Functional Steiner symmetrization `steinerSymm u f` is symmetric about the hyperplane
`u^\perp`. -/
theorem steinerSymm_isSymmetricAboutHyperplane {u : E} (hu : ‖u‖ = 1) (f : E → EReal) :
    IsSymmetricAboutHyperplane u (steinerSymm u f) := by
  rw [isSymmetricAboutHyperplane_def]
  intro x' hx' t
  rw [sub_eq_add_neg, ← neg_smul, steinerSymm_apply_add_smul hu f hx' t,
    steinerSymm_apply_add_smul hu f hx' (-t), steinerSymm1D_neg]

/-- Steiner symmetrization along an orthogonal unit direction `u₂` preserves symmetry about
`u₁^\perp` and produces symmetry about `u₂^\perp`. -/
theorem steinerSymm_preserves_orth_symmetry {u₁ u₂ : E} (hu₂ : ‖u₂‖ = 1)
    (horth : ⟪u₁, u₂⟫ = 0) {f : E → EReal} (hf : IsSymmetricAboutHyperplane u₁ f) :
    IsSymmetricAboutHyperplane u₁ (steinerSymm u₂ f) ∧
      IsSymmetricAboutHyperplane u₂ (steinerSymm u₂ f) := by
  refine ⟨?_, steinerSymm_isSymmetricAboutHyperplane hu₂ f⟩
  rw [isSymmetricAboutHyperplane_def]
  intro x' hx' t
  set x'' : E := orthProj u₂ x'
  set t₀ : ℝ := ⟪u₂, x'⟫
  have hx''₂ : ⟪u₂, x''⟫ = 0 := inner_orthProj_eq_zero hu₂ x'
  have hx'eq : x' = x'' + t₀ • u₂ := (orthProj_add_inner_smul u₂ x').symm
  have horth' : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm, horth]
  have hx''₁ : ⟪u₁, x''⟫ = 0 := by
    have hx''_eq : x'' = x' - t₀ • u₂ := by
      dsimp only [x'', t₀]
      rw [orthProj_def]
    rw [hx''_eq, inner_sub_right, inner_smul_right, hx', horth]
    ring
  have hplus₂ : ⟪u₂, x'' + t • u₁⟫ = 0 := by
    rw [inner_add_right, inner_smul_right, hx''₂, horth']
    ring
  have hminus₂ : ⟪u₂, x'' - t • u₁⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hx''₂, horth']
    ring
  have h1 : x' + t • u₁ = (x'' + t • u₁) + t₀ • u₂ := by
    rw [hx'eq]
    module
  have h2 : x' - t • u₁ = (x'' - t • u₁) + t₀ • u₂ := by
    rw [hx'eq]
    module
  rw [h1, h2, steinerSymm_apply_add_smul hu₂ f hplus₂ t₀,
    steinerSymm_apply_add_smul hu₂ f hminus₂ t₀]
  congr 1
  ext s
  have hs₁ : ⟪u₁, x'' + s • u₂⟫ = 0 := by
    rw [inner_add_right, inner_smul_right, hx''₁, horth]
    ring
  have hswap1 : x'' + t • u₁ + s • u₂ = (x'' + s • u₂) + t • u₁ := by module
  have hswap2 : x'' - t • u₁ + s • u₂ = (x'' + s • u₂) - t • u₁ := by module
  rw [hswap1, hswap2]
  exact (isSymmetricAboutHyperplane_def u₁ f).mp hf (x'' + s • u₂) hs₁ t

/-- Iterated functional Steiner symmetrization along a finite family `u : Fin n → E`, applying
`steinerSymm (u 0)` first and `steinerSymm (u (Fin.last _))` last. -/
def iterSteinerSymm : ∀ {n : ℕ}, (Fin n → E) → (E → EReal) → (E → EReal)
  | 0, _, f => f
  | _ + 1, u, f => steinerSymm (u (Fin.last _)) (iterSteinerSymm (Fin.init u) f)

@[simp]
theorem iterSteinerSymm_zero (u : Fin 0 → E) (f : E → EReal) :
    iterSteinerSymm u f = f := by rfl

@[simp]
theorem iterSteinerSymm_succ {n : ℕ} (u : Fin (n + 1) → E) (f : E → EReal) :
    iterSteinerSymm u f = steinerSymm (u (Fin.last n)) (iterSteinerSymm (Fin.init u) f) := by rfl

/-- Iterated Steiner symmetrization along a pairwise orthogonal family of unit vectors is
symmetric about every hyperplane `(u i)^\perp`. -/
theorem iterSteinerSymm_isSymmetricAboutHyperplane :
    ∀ {n : ℕ} (u : Fin n → E), (∀ i, ‖u i‖ = 1) →
      Pairwise (fun i j ↦ ⟪u i, u j⟫ = 0) →
      ∀ (f : E → EReal) (i : Fin n),
        IsSymmetricAboutHyperplane (u i) (iterSteinerSymm u f)
  | 0, _, _, _, _, i => i.elim0
  | n + 1, u, hu, horth, f, i => by
      rw [iterSteinerSymm_succ]
      refine Fin.lastCases ?_ ?_ i
      · exact steinerSymm_isSymmetricAboutHyperplane (hu (Fin.last n)) _
      · intro j
        have hu' : ∀ k : Fin n, ‖Fin.init u k‖ = 1 := fun k ↦ hu k.castSucc
        have horth' : Pairwise (fun k l : Fin n ↦ ⟪Fin.init u k, Fin.init u l⟫ = 0) :=
          fun k l hkl ↦ horth (Fin.castSucc_injective n |>.ne hkl)
        have hih := iterSteinerSymm_isSymmetricAboutHyperplane (Fin.init u) hu' horth' f j
        have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
        exact (steinerSymm_preserves_orth_symmetry (hu (Fin.last n)) (horth hne) hih).1

/-- Iterated Steiner symmetrization on `EuclideanSpace ℝ (Fin n)` along the standard orthonormal
basis `e_i = EuclideanSpace.single i 1`. -/
def stdBasisSteinerSymm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  iterSteinerSymm (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) f

theorem stdBasisSteinerSymm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    stdBasisSteinerSymm f =
      iterSteinerSymm (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) f := by rfl

private lemma isUnconditional_of_symm_stdBasis {n : ℕ} {α : Type*}
    {g : EuclideanSpace ℝ (Fin n) → α}
    (hsymm : ∀ i : Fin n, IsSymmetricAboutHyperplane (EuclideanSpace.single i (1 : ℝ)) g) :
    IsUnconditional g := by
  have hflip : ∀ (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
      g (WithLp.toLp 2 (fun i ↦ if i ∈ S then -x i else x i)) = g x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x
      simp
    | @insert a s ha ih =>
      intro x
      set y : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun i ↦ if i ∈ s then -x i else x i)
      have hnorm : ‖(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 a
      have href := (isSymmetricAboutHyperplane_iff_reflect hnorm g).mp (hsymm a) y
      have heq : y - (2 * ⟪EuclideanSpace.single a (1 : ℝ), y⟫) •
          EuclideanSpace.single a (1 : ℝ) =
          WithLp.toLp 2 (fun i ↦ if i ∈ insert a s then -x i else x i) := by
        ext i
        have hinner : ⟪(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin n)), y⟫ = x a := by
          rw [EuclideanSpace.inner_single_left]
          simp [y, ha]
        rw [hinner]
        by_cases hia : i = a
        · subst hia
          simp [y, ha, EuclideanSpace.single]
          ring
        · simp [y, hia, EuclideanSpace.single]
      rw [← ih x, ← href, heq]
  rw [isUnconditional_def]
  intro x
  set S : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i < 0)
  have heq : WithLp.toLp 2 (fun i ↦ |x i|) =
      WithLp.toLp 2 (fun i ↦ if i ∈ S then -x i else x i) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact abs_of_neg h
    · exact abs_of_nonneg (not_lt.mp h)
  rw [heq, hflip S x]

/-- Applying `n` Steiner symmetrizations along the standard orthonormal basis yields an
unconditional function. -/
theorem stdBasisSteinerSymm_isUnconditional {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsUnconditional (stdBasisSteinerSymm f) := by
  rw [stdBasisSteinerSymm_def]
  refine isUnconditional_of_symm_stdBasis (fun i ↦ ?_)
  refine iterSteinerSymm_isSymmetricAboutHyperplane
    (fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) ?_ ?_ f i
  · exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1
  · intro j k hjk
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).2 hjk

/-- Any function on `EuclideanSpace ℝ (Fin n)` can be transformed into an unconditional function
by `n` Steiner symmetrizations along unit vectors. -/
theorem exists_iterated_steinerSymm_unconditional {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖u i‖ = 1) ∧ IsUnconditional (iterSteinerSymm u f) := by
  refine ⟨fun i ↦ EuclideanSpace.single i (1 : ℝ), ?_, ?_⟩
  · exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1
  · simpa only [stdBasisSteinerSymm_def] using stdBasisSteinerSymm_isUnconditional f

/-- One-dimensional functional Steiner symmetrization is monotone. -/
theorem steinerSymm1D_mono : Monotone steinerSymm1D := by
  intro f₁ f₂ hf x
  rw [steinerSymm1D_def, steinerSymm1D_def]
  refine iSup_mono fun lam ↦ iInf_mono fun t₁ ↦ ?_
  exact add_le_add
    (ereal_coe_mul_le_mul lam.2.1 (hf (2 * t₁)))
    (ereal_coe_mul_le_mul (sub_nonneg.mpr lam.2.2) (hf (2 * t₁ - 2 * x)))

/-- One-dimensional Artstein–Klartag–Milman functional Steiner transformation is monotone. -/
theorem tildeSteinerSymm1D_mono : Monotone tildeSteinerSymm1D := by
  intro f₁ f₂ hf x
  rw [tildeSteinerSymm1D_def, tildeSteinerSymm1D_def]
  refine iInf_mono fun t₁ ↦ ?_
  exact add_le_add
    (ereal_coe_mul_le_mul (by norm_num) (hf (2 * t₁)))
    (ereal_coe_mul_le_mul (by norm_num) (hf (2 * t₁ - 2 * x)))

/-- Functional Steiner symmetrization along any direction `u` is monotone. -/
theorem steinerSymm_mono (u : E) : Monotone (steinerSymm u) := by
  intro f₁ f₂ hf x
  rw [steinerSymm_def, steinerSymm_def]
  exact steinerSymm1D_mono (fun s ↦ hf (orthProj u x + s • u)) ⟪u, x⟫

/-- One-dimensional Steiner symmetrization is invariant under reflection `s ↦ c - s` of the
input. -/
theorem steinerSymm1D_comp_sub (g : ℝ → EReal) (c x : ℝ) :
    steinerSymm1D (fun s ↦ g (c - s)) x = steinerSymm1D g x := by
  rw [steinerSymm1D_eq_iSup_iInf_shift, steinerSymm1D_eq_iSup_iInf_shift]
  apply le_antisymm
  · refine iSup_le fun lam ↦ ?_
    let lam' : Set.Icc (0 : ℝ) 1 :=
      ⟨1 - lam.1, sub_nonneg.mpr lam.2.2, sub_le_self 1 lam.2.1⟩
    refine le_trans ?_ (le_iSup _ lam')
    refine le_iInf fun s ↦ ?_
    have h1 : 1 - lam'.1 = lam.1 := by simp [lam']
    refine (iInf_le _ (c + 2 * x - s)).trans ?_
    have h2 : c - (c + 2 * x - s) = s - 2 * x := by ring
    have h3 : c - (c + 2 * x - s - 2 * x) = s := by ring
    rw [h1, h2, h3, add_comm]
  · refine iSup_le fun lam ↦ ?_
    let lam' : Set.Icc (0 : ℝ) 1 :=
      ⟨1 - lam.1, sub_nonneg.mpr lam.2.2, sub_le_self 1 lam.2.1⟩
    refine le_trans ?_ (le_iSup _ lam')
    refine le_iInf fun s ↦ ?_
    have h1 : 1 - lam'.1 = lam.1 := by simp [lam']
    refine (iInf_le _ (c - (s - 2 * x))).trans ?_
    have h2 : c - (s - 2 * x) - 2 * x = c - s := by ring
    rw [h1, h2, add_comm]

/-- If `f` is even about `z`, then `steinerSymm u f` is even about `orthProj u z`. -/
theorem steinerSymm_isEvenAbout_orthProj {u : E} (hu : ‖u‖ = 1) {z : E} {f : E → EReal}
    (hf : IsEvenAbout z f) : IsEvenAbout (orthProj u z) (steinerSymm u f) := by
  rw [isEvenAbout_def]
  intro x
  set z' : E := orthProj u z
  set r : ℝ := ⟪u, z⟫
  set x' : E := orthProj u x
  set t : ℝ := ⟪u, x⟫
  have hz' : ⟪u, z'⟫ = 0 := inner_orthProj_eq_zero hu z
  have hx' : ⟪u, x'⟫ = 0 := inner_orthProj_eq_zero hu x
  have hz_eq : z = z' + r • u := (orthProj_add_inner_smul u z).symm
  have hx_eq : x = x' + t • u := (orthProj_add_inner_smul u x).symm
  have hplus_orth : ⟪u, z' + x'⟫ = 0 := by rw [inner_add_right, hz', hx', add_zero]
  have hminus_orth : ⟪u, z' - x'⟫ = 0 := by rw [inner_sub_right, hz', hx', sub_zero]
  have hplus : z' + x = (z' + x') + t • u := by
    rw [hx_eq]
    module
  have hminus : z' - x = (z' - x') + (-t) • u := by
    rw [hx_eq]
    module
  rw [hplus, hminus, steinerSymm_apply_add_smul hu f hplus_orth t,
    steinerSymm_apply_add_smul hu f hminus_orth (-t), ← steinerSymm1D_neg _ t]
  have hslice : (fun s : ℝ ↦ f ((z' - x') + s • u)) =
      (fun s : ℝ ↦ f ((z' + x') + (2 * r - s) • u)) := by
    ext s
    have hleft : (z' - x') + s • u = z - (x' + (r - s) • u) := by
      rw [hz_eq]
      module
    have hright : (z' + x') + (2 * r - s) • u = z + (x' + (r - s) • u) := by
      rw [hz_eq]
      module
    rw [hleft, hright, ← (isEvenAbout_def z f).mp hf (x' + (r - s) • u)]
  rw [hslice]
  exact (steinerSymm1D_comp_sub (fun s : ℝ ↦ f ((z' + x') + s • u)) (2 * r) (-t)).symm

/-- Functional Steiner symmetrization preserves evenness about the origin. -/
theorem steinerSymm_even_of_even {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hf : Function.Even f) :
    Function.Even (steinerSymm u f) := by
  have h0 : orthProj u (0 : E) = 0 := by
    rw [orthProj_def]
    simp
  have hev := steinerSymm_isEvenAbout_orthProj hu ((isEvenAbout_zero_iff f).mpr hf)
  rw [h0] at hev
  exact (isEvenAbout_zero_iff _).mp hev

end SymmetryAndMonotonicity

section ComparisonWithTilde

/-- One-dimensional Artstein–Klartag–Milman functional Steiner transformation is even. -/
theorem tildeSteinerSymm1D_neg (f : ℝ → EReal) (x : ℝ) :
    tildeSteinerSymm1D f (-x) = tildeSteinerSymm1D f x := by
  rw [tildeSteinerSymm1D_def, tildeSteinerSymm1D_def]
  apply le_antisymm
  · refine le_iInf fun t₁ ↦ ?_
    refine (iInf_le _ (t₁ - x)).trans ?_
    have h1 : 2 * (t₁ - x) = 2 * t₁ - 2 * x := by ring
    have h2 : 2 * (t₁ - x) - 2 * (-x) = 2 * t₁ := by ring
    rw [h2, h1, add_comm]
  · refine le_iInf fun t₁ ↦ ?_
    refine (iInf_le _ (t₁ + x)).trans ?_
    have h1 : 2 * (t₁ + x) = 2 * t₁ - 2 * (-x) := by ring
    have h2 : 2 * (t₁ + x) - 2 * x = 2 * t₁ := by ring
    rw [h2, h1, add_comm]

/-- For a convex `f : ℝ → EReal` never taking `⊥` and symmetric about an axis `x = x₀`, both
`steinerSymm1D f` and `tildeSteinerSymm1D f` equal the translate `x ↦ f (x₀ + x)`. -/
theorem steinerSymm1D_eq_of_symm {f : ℝ → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hconv : Convex ℝ (epigraph f)) {x₀ : ℝ} (hsym : ∀ x, f (x₀ - x) = f (x₀ + x)) (x : ℝ) :
    steinerSymm1D f x = f (x₀ + x) ∧ tildeSteinerSymm1D f x = f (x₀ + x) := by
  have hj := (convex_epigraph_iff_jensen hbot).mp hconv
  have hlower : f (x₀ + x) ≤ tildeSteinerSymm1D f x := by
    rw [tildeSteinerSymm1D_def]
    refine le_iInf fun t₁ ↦ ?_
    have hsym' : f (2 * t₁ - 2 * x) = f (2 * x₀ - 2 * t₁ + 2 * x) := by
      have h1 : 2 * t₁ - 2 * x = x₀ - (x₀ - 2 * t₁ + 2 * x) := by ring
      have h2 : 2 * x₀ - 2 * t₁ + 2 * x = x₀ + (x₀ - 2 * t₁ + 2 * x) := by ring
      rw [h1, h2, hsym]
    rw [hsym']
    have hmid : (1 / 2 : ℝ) • (2 * t₁) + (1 / 2 : ℝ) • (2 * x₀ - 2 * t₁ + 2 * x) = x₀ + x := by
      simp only [smul_eq_mul]
      ring
    simpa only [hmid] using
      hj (2 * t₁) (2 * x₀ - 2 * t₁ + 2 * x) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num)
  have hupper : steinerSymm1D f x ≤ f (x₀ + x) := by
    rw [steinerSymm1D_eq_iSup_iInf_shift]
    refine iSup_le fun lam ↦ ?_
    refine (iInf_le _ (x₀ + x)).trans ?_
    have hsub : x₀ + x - 2 * x = x₀ - x := by ring
    rw [hsub, hsym x, ereal_convex_comb_self (hbot (x₀ + x))]
  have hle : tildeSteinerSymm1D f x ≤ steinerSymm1D f x := tildeSteinerSymm1D_le_steinerSymm1D f x
  exact ⟨le_antisymm hupper (hlower.trans hle), le_antisymm (hle.trans hupper) hlower⟩

/-- For a convex `f : ℝ → EReal` never taking `⊥` and symmetric about an axis `x = x₀`,
`steinerSymm1D f = tildeSteinerSymm1D f`. -/
theorem steinerSymm1D_eq_tildeSteinerSymm1D_of_symm {f : ℝ → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hconv : Convex ℝ (epigraph f)) {x₀ : ℝ} (hsym : ∀ x, f (x₀ - x) = f (x₀ + x)) :
    steinerSymm1D f = tildeSteinerSymm1D f := by
  ext x
  have h := steinerSymm1D_eq_of_symm hbot hconv hsym x
  rw [h.1, h.2]

/-- If `f : E → EReal` has a convex epigraph, never takes `⊥`, and every 1D slice along `u` is
symmetric about some axis, then `steinerSymm u f = tildeSteinerSymm u f`. -/
theorem steinerSymm_eq_tildeSteinerSymm_of_slice_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ‖u‖ = 1) {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥)
    (hconv : Convex ℝ (epigraph f))
    (hsym : ∀ x' : E, ⟪u, x'⟫ = 0 →
      ∃ t₀ : ℝ, ∀ t : ℝ, f (x' + (t₀ - t) • u) = f (x' + (t₀ + t) • u)) :
    steinerSymm u f = tildeSteinerSymm u f := by
  ext x
  rw [steinerSymm_def, tildeSteinerSymm_def]
  set x' : E := orthProj u x
  have hx' : ⟪u, x'⟫ = 0 := inner_orthProj_eq_zero hu x
  obtain ⟨t₀, ht₀⟩ := hsym x' hx'
  have hslice_conv : Convex ℝ (epigraph (fun s : ℝ ↦ f (x' + s • u))) := by
    intro ⟨s₁, r₁⟩ hr₁ ⟨s₂, r₂⟩ hr₂ a b ha hb hab
    rw [mem_epigraph_iff] at hr₁ hr₂ ⊢
    have hmem := hconv (x := (x' + s₁ • u, r₁)) (mem_epigraph_iff.mpr hr₁)
      (y := (x' + s₂ • u, r₂)) (mem_epigraph_iff.mpr hr₂) ha hb hab
    rw [mem_epigraph_iff] at hmem
    have hpt : a • (x' + s₁ • u) + b • (x' + s₂ • u) = x' + (a * s₁ + b * s₂) • u := by
      calc a • (x' + s₁ • u) + b • (x' + s₂ • u)
          = (a + b) • x' + (a * s₁ + b * s₂) • u := by module
        _ = x' + (a * s₁ + b * s₂) • u := by rw [hab, one_smul]
    simpa only [hpt, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using
      hmem
  exact congrFun
    (steinerSymm1D_eq_tildeSteinerSymm1D_of_symm (fun s ↦ hbot _) hslice_conv ht₀) ⟪u, x⟫

end ComparisonWithTilde

section ComparisonExample

/-- The one-dimensional piecewise coercive convex test function `x ↦ x^3` for `x ≥ 0` and `x^2`
for `x ≤ 0`. -/
def example1Fun (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ 3 else x ^ 2

theorem example1Fun_def (x : ℝ) :
    example1Fun x = if 0 ≤ x then x ^ 3 else x ^ 2 := by rfl

@[simp]
theorem example1Fun_of_nonneg {x : ℝ} (hx : 0 ≤ x) : example1Fun x = x ^ 3 := by
  rw [example1Fun_def, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]

@[simp]
theorem example1Fun_of_nonpos {x : ℝ} (hx : x ≤ 0) : example1Fun x = x ^ 2 := by
  rw [example1Fun_def]
  split_ifs with h
  · have h0 : x = 0 := le_antisymm hx h
    subst h0
    norm_num
  · rfl

theorem example1Fun_nonneg (x : ℝ) : 0 ≤ example1Fun x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [example1Fun_of_nonneg hx]
    positivity
  · rw [example1Fun_of_nonpos hx.le]
    positivity

private lemma example1Fun_subgradient_nonneg {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (x : ℝ) :
    x₀ ^ 3 + 3 * x₀ ^ 2 * (x - x₀) ≤ example1Fun x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [example1Fun_of_nonneg hx]
    have hdiff : x ^ 3 - (x₀ ^ 3 + 3 * x₀ ^ 2 * (x - x₀)) = (x - x₀) ^ 2 * (x + 2 * x₀) := by ring
    have hnn : 0 ≤ (x - x₀) ^ 2 * (x + 2 * x₀) := by positivity
    linarith
  · rw [example1Fun_of_nonpos hx.le]
    nlinarith [sq_nonneg x, sq_nonneg x₀]

private lemma example1Fun_subgradient_nonpos {x₀ : ℝ} (hx₀ : x₀ ≤ 0) (x : ℝ) :
    x₀ ^ 2 + 2 * x₀ * (x - x₀) ≤ example1Fun x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [example1Fun_of_nonneg hx]
    have hmul : 0 ≤ (-x₀) * x := mul_nonneg (neg_nonneg.mpr hx₀) hx
    have hcube : 0 ≤ x ^ 3 := by positivity
    nlinarith [sq_nonneg x₀]
  · rw [example1Fun_of_nonpos hx.le]
    nlinarith [sq_nonneg (x - x₀)]

/-- The test function `example1Fun` is a real-valued coercive convex function on `ℝ`. -/
theorem example1Fun_isCoerciveConvexReal : IsCoerciveConvexReal example1Fun := by
  rw [isCoerciveConvexReal_def]
  refine ⟨⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    set z : ℝ := a * x + b * y
    change example1Fun z ≤ a * example1Fun x + b * example1Fun y
    rcases le_or_gt 0 z with hz | hz
    · have hx := example1Fun_subgradient_nonneg hz x
      have hy := example1Fun_subgradient_nonneg hz y
      rw [example1Fun_of_nonneg hz]
      have hlin : a * (x - z) + b * (y - z) = 0 := by
        dsimp only [z]
        linear_combination -(a * x + b * y) * hab
      nlinarith
    · have hx := example1Fun_subgradient_nonpos hz.le x
      have hy := example1Fun_subgradient_nonpos hz.le y
      rw [example1Fun_of_nonpos hz.le]
      have hlin : a * (x - z) + b * (y - z) = 0 := by
        dsimp only [z]
        linear_combination -(a * x + b * y) * hab
      nlinarith
  · intro t
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max 1 (|t| + 1))).subset
      fun x hx ↦ ?_
    have hxt : example1Fun x ≤ t := EReal.coe_le_coe_iff.mp hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    have hsq : x ^ 2 - 1 ≤ example1Fun x := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [example1Fun_of_nonneg hx0]
        rcases le_or_gt 1 x with hx1 | hx1
        · nlinarith [sq_nonneg x]
        · nlinarith [sq_nonneg x, pow_nonneg hx0 3]
      · rw [example1Fun_of_nonpos hx0.le]
        linarith
    rcases le_or_gt |x| 1 with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · have habs : |x| ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      exact (show |x| ≤ |t| + 1 by linarith [le_abs_self t]).trans (le_max_right _ _)

/-- Closed-form expression for the Artstein–Klartag–Milman transformation of `example1Fun`. -/
def example1TildeFormula (x : ℝ) : ℝ :=
  if 0 ≤ x then
    ((-12 * x - 1) * Real.sqrt (1 + 12 * x) + 18 * x + 1) / 27 + 2 * x ^ 2
  else
    ((12 * x - 1) * Real.sqrt (1 - 12 * x) - 18 * x + 1) / 27 + 2 * x ^ 2

theorem example1TildeFormula_def (x : ℝ) :
    example1TildeFormula x =
      if 0 ≤ x then
        ((-12 * x - 1) * Real.sqrt (1 + 12 * x) + 18 * x + 1) / 27 + 2 * x ^ 2
      else
        ((12 * x - 1) * Real.sqrt (1 - 12 * x) - 18 * x + 1) / 27 + 2 * x ^ 2 := by rfl

theorem example1TildeFormula_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    example1TildeFormula x =
      ((-12 * x - 1) * Real.sqrt (1 + 12 * x) + 18 * x + 1) / 27 + 2 * x ^ 2 := by
  rw [example1TildeFormula_def, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]

theorem example1TildeFormula_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    example1TildeFormula x =
      ((12 * x - 1) * Real.sqrt (1 - 12 * x) - 18 * x + 1) / 27 + 2 * x ^ 2 := by
  rw [example1TildeFormula_def]
  split_ifs with h
  · have h0 : x = 0 := le_antisymm hx h
    subst h0
    norm_num
  · rfl

theorem example1TildeFormula_neg (x : ℝ) :
    example1TildeFormula (-x) = example1TildeFormula x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [example1TildeFormula_of_nonpos (neg_nonpos.mpr hx), example1TildeFormula_of_nonneg hx]
    ring_nf
  · rw [example1TildeFormula_of_nonneg (neg_nonneg.mpr hx.le), example1TildeFormula_of_nonpos hx.le]
    ring_nf

private lemma example1_half_sum_min {x : ℝ} (hx : 0 ≤ x) :
    let u₀ : ℝ := (Real.sqrt (1 + 12 * x) - 1) / 3
    0 ≤ u₀ ∧ u₀ ≤ 2 * x ∧
      (1 / 2) * example1Fun u₀ + (1 / 2) * example1Fun (u₀ - 2 * x) = example1TildeFormula x ∧
      ∀ u : ℝ,
        (1 / 2) * example1Fun u₀ + (1 / 2) * example1Fun (u₀ - 2 * x) ≤
          (1 / 2) * example1Fun u + (1 / 2) * example1Fun (u - 2 * x) := by
  intro u₀
  set r : ℝ := Real.sqrt (1 + 12 * x)
  have hr_sq : r ^ 2 = 1 + 12 * x := Real.sq_sqrt (by linarith)
  have hr_ge : 1 ≤ r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu₀_nn : 0 ≤ u₀ := by
    dsimp only [u₀]
    linarith
  have h4x : 3 * u₀ ^ 2 + 2 * u₀ = 4 * x := by
    dsimp only [u₀]
    linear_combination (1 / 3 : ℝ) * hr_sq
  have hu₀_le : u₀ ≤ 2 * x := by
    nlinarith [sq_nonneg u₀]
  have hval : (1 / 2) * example1Fun u₀ + (1 / 2) * example1Fun (u₀ - 2 * x) =
      example1TildeFormula x := by
    rw [example1Fun_of_nonneg hu₀_nn, example1Fun_of_nonpos (sub_nonpos.mpr hu₀_le),
      example1TildeFormula_of_nonneg hx]
    dsimp only [u₀]
    linear_combination (r / 54 : ℝ) * hr_sq
  have hmid : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * x →
      (1 / 2) * example1Fun u₀ + (1 / 2) * example1Fun (u₀ - 2 * x) ≤
        (1 / 2) * example1Fun u + (1 / 2) * example1Fun (u - 2 * x) := by
    intro u hu0 hu2
    rw [example1Fun_of_nonneg hu₀_nn, example1Fun_of_nonpos (sub_nonpos.mpr hu₀_le),
      example1Fun_of_nonneg hu0, example1Fun_of_nonpos (sub_nonpos.mpr hu2)]
    have hdiff :
        (1 / 2) * u ^ 3 + (1 / 2) * (u - 2 * x) ^ 2 -
          ((1 / 2) * u₀ ^ 3 + (1 / 2) * (u₀ - 2 * x) ^ 2) =
          (1 / 2) * (u - u₀) ^ 2 * (u + 2 * u₀ + 1) := by
      linear_combination (1 / 2 : ℝ) * (u - u₀) * h4x
    have hnn : 0 ≤ (1 / 2) * (u - u₀) ^ 2 * (u + 2 * u₀ + 1) := by positivity
    linarith
  refine ⟨hu₀_nn, hu₀_le, hval, fun u ↦ ?_⟩
  rcases lt_or_ge u 0 with hu_neg | hu_nn
  · refine (hmid 0 le_rfl (by linarith)).trans ?_
    rw [example1Fun_of_nonneg le_rfl, example1Fun_of_nonpos (by linarith : 0 - 2 * x ≤ 0),
      example1Fun_of_nonpos hu_neg.le, example1Fun_of_nonpos (by linarith : u - 2 * x ≤ 0)]
    nlinarith
  · rcases le_or_gt u (2 * x) with hu_le | hu_gt
    · exact hmid u hu_nn hu_le
    · refine (hmid (2 * x) (by linarith) le_rfl).trans ?_
      rw [example1Fun_of_nonneg (by linarith : 0 ≤ 2 * x),
        example1Fun_of_nonpos (by linarith : 2 * x - 2 * x ≤ 0),
        example1Fun_of_nonneg hu_nn, example1Fun_of_nonneg (by linarith : 0 ≤ u - 2 * x)]
      have hcube : (2 * x) ^ 3 ≤ u ^ 3 :=
        pow_le_pow_left₀ (by linarith) hu_gt.le 3
      have hpos : 0 ≤ (u - 2 * x) ^ 3 := by positivity
      linarith

/-- Explicit closed form for `tildeSteinerSymm1D` applied to `example1Fun`. -/
theorem example1_tildeSteinerSymm1D_eq (x : ℝ) :
    tildeSteinerSymm1D (fun t ↦ (example1Fun t : EReal)) x = (example1TildeFormula x : EReal) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y →
      tildeSteinerSymm1D (fun t ↦ (example1Fun t : EReal)) y = (example1TildeFormula y : EReal) by
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · rw [← tildeSteinerSymm1D_neg, ← example1TildeFormula_neg]
      exact hnonneg (-x) (neg_nonneg.mpr hx.le)
  intro y hy
  obtain ⟨_, _, hval, hmin⟩ := example1_half_sum_min hy
  set u₀ : ℝ := (Real.sqrt (1 + 12 * y) - 1) / 3
  rw [tildeSteinerSymm1D_def]
  apply le_antisymm
  · refine (iInf_le _ (u₀ / 2)).trans ?_
    have h2 : 2 * (u₀ / 2) = u₀ := by ring
    rw [h2, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, hval]
  · refine le_iInf fun t₁ ↦ ?_
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, ← hval]
    exact hmin (2 * t₁)

/-- Auxiliary function `g(y) = (y^(1/3) + √y) / 2` whose inverse on `[0, ∞)` gives
`steinerSymm1D` of `example1Fun`. -/
def example1G (y : ℝ) : ℝ :=
  (y ^ (1 / 3 : ℝ) + Real.sqrt y) / 2

theorem example1G_def (y : ℝ) :
    example1G y = (y ^ (1 / 3 : ℝ) + Real.sqrt y) / 2 := by rfl

@[simp]
theorem example1G_zero : example1G 0 = 0 := by
  rw [example1G_def]
  norm_num

theorem example1G_strictMonoOn : StrictMonoOn example1G (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [example1G_def, example1G_def]
  have h1 : y₁ ^ (1 / 3 : ℝ) < y₂ ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow hy₁ hlt (by norm_num)
  have h2 : Real.sqrt y₁ < Real.sqrt y₂ := Real.sqrt_lt_sqrt hy₁ hlt
  linarith

theorem example1G_continuous : Continuous example1G := by
  have heq : example1G = fun y : ℝ ↦ (y ^ (1 / 3 : ℝ) + Real.sqrt y) / 2 := by
    ext y
    exact example1G_def y
  rw [heq]
  exact ((Real.continuous_rpow_const (by norm_num)).add Real.continuous_sqrt).div_const 2

/-- For every `y ≥ 0`, `steinerSymm1D` of `example1Fun` evaluated at `example1G y` equals `y`. -/
theorem example1_steinerSymm1D_apply_example1G {y : ℝ} (hy : 0 ≤ y) :
    steinerSymm1D (fun t ↦ (example1Fun t : EReal)) (example1G y) = (y : EReal) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [example1G_zero, steinerSymm1D_zero]
    apply le_antisymm
    · refine (iInf_le _ (0 : ℝ)).trans ?_
      simp
    · refine le_iInf fun s ↦ ?_
      exact EReal.coe_le_coe_iff.mpr (example1Fun_nonneg s)
  · set x : ℝ := example1G y
    set u' : ℝ := y ^ (1 / 3 : ℝ)
    set w : ℝ := Real.sqrt y
    have hu'_pos : 0 < u' := Real.rpow_pos_of_pos hy_pos _
    have hw_pos : 0 < w := Real.sqrt_pos.mpr hy_pos
    have hu'_cube : u' ^ 3 = y := by
      dsimp only [u']
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
      norm_num
    have hw_sq : w ^ 2 = y := Real.sq_sqrt hy_pos.le
    have h2x : u' - 2 * x = -w := by
      dsimp only [x]
      rw [example1G_def]
      ring
    apply le_antisymm
    · rw [steinerSymm1D_eq_iSup_iInf_shift]
      refine iSup_le fun lam ↦ ?_
      refine (iInf_le _ u').trans ?_
      rw [h2x, example1Fun_of_nonneg hu'_pos.le, example1Fun_of_nonpos (neg_nonpos.mpr hw_pos.le),
        hu'_cube, neg_sq, hw_sq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by ring_nf; rfl)
    · rw [steinerSymm1D_eq_iSup_iInf_shift]
      set d : ℝ := 3 * u' ^ 2 + 2 * w
      have hd_pos : 0 < d := by positivity
      set lam₀ : ℝ := (2 * w) / d
      have hlam_mem : lam₀ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hd_pos]
        nlinarith [sq_nonneg u']
      refine le_trans ?_ (le_iSup _ (⟨lam₀, hlam_mem⟩ : Set.Icc (0 : ℝ) 1))
      refine le_iInf fun s ↦ ?_
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsub1 : y + 3 * u' ^ 2 * (s - u') ≤ example1Fun s := by
        simpa only [hu'_cube] using example1Fun_subgradient_nonneg hu'_pos.le s
      have hsub2 : y - 2 * w * (s - u') ≤ example1Fun (s - 2 * x) := by
        have hstep : s - 2 * x - (-w) = s - u' := by linarith
        have h := example1Fun_subgradient_nonpos (neg_nonpos.mpr hw_pos.le) (s - 2 * x)
        rw [neg_sq, hw_sq, hstep] at h
        linarith
      have h1m : 1 - lam₀ = (3 * u' ^ 2) / d := by
        dsimp only [lam₀, d]
        field_simp
        ring
      have hcancel : lam₀ * (3 * u' ^ 2) - (1 - lam₀) * (2 * w) = 0 := by
        rw [h1m]
        dsimp only [lam₀]
        field_simp
        ring
      have hcomb :
          lam₀ * (y + 3 * u' ^ 2 * (s - u')) + (1 - lam₀) * (y - 2 * w * (s - u')) = y := by
        linear_combination (s - u') * hcancel
      nlinarith [hlam_mem.1, sub_nonneg.mpr hlam_mem.2]

/-- Inverse-function characterization of `steinerSymm1D` on `example1Fun`: for every `x ∈ ℝ`,
there is a unique `y ≥ 0` with `example1G y = |x|`, and `steinerSymm1D` at `x` equals `y`. -/
theorem example1_steinerSymm1D_char (x : ℝ) :
    ∃! y : ℝ, 0 ≤ y ∧ example1G y = |x| ∧
      steinerSymm1D (fun t ↦ (example1Fun t : EReal)) x = (y : EReal) := by
  have hex : ∃ y : ℝ, 0 ≤ y ∧ example1G y = |x| := by
    have h0 : example1G 0 ≤ |x| := by
      rw [example1G_zero]
      exact abs_nonneg x
    have htop : |x| ≤ example1G (4 * |x| ^ 2) := by
      rw [example1G_def]
      have hsqrt : Real.sqrt (4 * |x| ^ 2) = 2 * |x| := by
        rw [show 4 * |x| ^ 2 = (2 * |x|) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have hrpow : 0 ≤ (4 * |x| ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
      linarith
    have hmem : |x| ∈ Icc (example1G 0) (example1G (4 * |x| ^ 2)) := ⟨h0, htop⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 4 * |x| ^ 2)
      example1G_continuous.continuousOn hmem
    exact ⟨y, hy_mem.1, hy_eq⟩
  obtain ⟨y, hy0, hyg⟩ := hex
  refine ⟨y, ⟨hy0, hyg, ?_⟩, ?_⟩
  · have hsym : steinerSymm1D (fun t ↦ (example1Fun t : EReal)) x =
        steinerSymm1D (fun t ↦ (example1Fun t : EReal)) |x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, steinerSymm1D_neg]
    rw [hsym, ← hyg, example1_steinerSymm1D_apply_example1G hy0]
  · intro y' ⟨hy'0, hy'g, _⟩
    exact example1G_strictMonoOn.injOn hy'0 hy0 (hy'g.trans hyg.symm)

private lemma example1G_sixtyfour_div_729 : example1G (64 / 729) = 10 / 27 := by
  rw [example1G_def]
  have hcbrt : (64 / 729 : ℝ) ^ (1 / 3 : ℝ) = 4 / 9 := by
    rw [show (64 / 729 : ℝ) = (4 / 9 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt : Real.sqrt (64 / 729) = 8 / 27 := by
    rw [show (64 / 729 : ℝ) = (8 / 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcbrt, hsqrt]
  norm_num

/-- Counterexample to strict inequality everywhere in the comparison of `steinerSymm1D` and
`tildeSteinerSymm1D` on `example1Fun`: both equal `64 / 729` at `x = 10 / 27`. -/
theorem example1_equality_at_ten_div_twentyseven :
    steinerSymm1D (fun t ↦ (example1Fun t : EReal)) (10 / 27) = ((64 / 729 : ℝ) : EReal) ∧
      tildeSteinerSymm1D (fun t ↦ (example1Fun t : EReal)) (10 / 27) =
        ((64 / 729 : ℝ) : EReal) := by
  refine ⟨?_, ?_⟩
  · rw [← example1G_sixtyfour_div_729]
    exact example1_steinerSymm1D_apply_example1G (by norm_num)
  · rw [example1_tildeSteinerSymm1D_eq, example1TildeFormula_of_nonneg (by norm_num)]
    have hsqrt : Real.sqrt (1 + 12 * (10 / 27 : ℝ)) = 7 / 3 := by
      rw [show (1 + 12 * (10 / 27 : ℝ)) = (7 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num

/-- Sharp comparison between `tildeSteinerSymm1D` and `steinerSymm1D` on `example1Fun`: strict
inequality holds if and only if `x ≠ 0` and `|x| ≠ 10 / 27`. -/
theorem example1_tildeSteiner_lt_steiner_iff (x : ℝ) :
    tildeSteinerSymm1D (fun t ↦ (example1Fun t : EReal)) x <
        steinerSymm1D (fun t ↦ (example1Fun t : EReal)) x ↔
      x ≠ 0 ∧ |x| ≠ 10 / 27 := by
  obtain ⟨y, ⟨hy0, hyg, hSy⟩, _⟩ := example1_steinerSymm1D_char x
  have hTy : tildeSteinerSymm1D (fun t ↦ (example1Fun t : EReal)) x =
      (example1TildeFormula |x| : EReal) := by
    rw [example1_tildeSteinerSymm1D_eq]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, example1TildeFormula_neg]
  rw [hTy, hSy, EReal.coe_lt_coe_iff]
  set u' : ℝ := y ^ (1 / 3 : ℝ)
  set w : ℝ := Real.sqrt y
  set u₀ : ℝ := (Real.sqrt (1 + 12 * |x|) - 1) / 3
  have hu'_nn : 0 ≤ u' := Real.rpow_nonneg hy0 _
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg y
  have hu'_cube : u' ^ 3 = y := by
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · simp [u']
    · dsimp only [u']
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
      norm_num
  have hw_sq : w ^ 2 = y := Real.sq_sqrt hy0
  have h2abs : 2 * |x| = u' + w := by
    rw [← hyg, example1G_def]
    ring
  have hr_sq : (Real.sqrt (1 + 12 * |x|)) ^ 2 = 1 + 12 * |x| :=
    Real.sq_sqrt (by linarith [abs_nonneg x])
  have h4abs : 3 * u₀ ^ 2 + 2 * u₀ = 4 * |x| := by
    dsimp only [u₀]
    linear_combination (1 / 3 : ℝ) * hr_sq
  obtain ⟨hu₀_nn, hu₀_le, hval, _⟩ := example1_half_sum_min (abs_nonneg x)
  have hdiff : y - example1TildeFormula |x| = (1 / 2) * (u' - u₀) ^ 2 * (u' + 2 * u₀ + 1) := by
    have hT : example1TildeFormula |x| = (1 / 2) * u₀ ^ 3 + (1 / 2) * (u₀ - 2 * |x|) ^ 2 := by
      rw [← hval, example1Fun_of_nonneg hu₀_nn, example1Fun_of_nonpos (sub_nonpos.mpr hu₀_le)]
    have hy_half : y = (1 / 2) * u' ^ 3 + (1 / 2) * (u' - 2 * |x|) ^ 2 := by
      have hsub : u' - 2 * |x| = -w := by linarith
      rw [hsub, neg_sq, hu'_cube, hw_sq]
      ring
    rw [hy_half, hT]
    linear_combination (1 / 2 : ℝ) * (u' - u₀) * h4abs
  have hu₀_nn' : 0 ≤ u₀ := hu₀_nn
  have hfac_pos : 0 < u' + 2 * u₀ + 1 := by linarith
  have hlt_iff_ne : example1TildeFormula |x| < y ↔ u' ≠ u₀ := by
    constructor
    · intro hlt heq
      rw [heq] at hdiff
      linarith
    · intro hne
      have hsq : 0 < (u' - u₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hpos : 0 < (1 / 2) * (u' - u₀) ^ 2 * (u' + 2 * u₀ + 1) := by positivity
      linarith
  have heq_iff : u' = u₀ ↔ x = 0 ∨ |x| = 10 / 27 := by
    have hpoly : u' = u₀ ↔ 3 * u' ^ 2 + 2 * u' = 3 * u₀ ^ 2 + 2 * u₀ := by
      constructor
      · intro h
        rw [h]
      · intro h
        have hfact : (u' - u₀) * (3 * (u' + u₀) + 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h0 | h0
        · linarith
        · linarith
    have hstep1 : u' = u₀ ↔ 3 * u' ^ 2 = 2 * w := by
      rw [hpoly, h4abs]
      constructor <;> intro h <;> linarith
    have hstep2 : 3 * u' ^ 2 = 2 * w ↔ u' = 0 ∨ u' = 4 / 9 := by
      constructor
      · intro h
        have hsq : (3 * u' ^ 2) ^ 2 = (2 * w) ^ 2 := by rw [h]
        have hfact : u' ^ 3 * (9 * u' - 4) = 0 := by
          linear_combination hsq + 4 * hw_sq - 4 * hu'_cube
        rcases mul_eq_zero.mp hfact with h0 | h0
        · left
          exact eq_zero_of_pow_eq_zero h0
        · right
          linarith
      · intro h
        rcases h with h0 | h4
        · have hyz : y = 0 := by rw [← hu'_cube, h0]; norm_num
          have hwz : w = 0 := by simp [w, hyz]
          rw [h0, hwz]
          norm_num
        · have hy64 : y = 64 / 729 := by rw [← hu'_cube, h4]; norm_num
          have hw8 : w = 8 / 27 := by
            dsimp only [w]
            rw [hy64, show (64 / 729 : ℝ) = (8 / 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4, hw8]
          norm_num
    rw [hstep1, hstep2]
    constructor
    · rintro (h0 | h4)
      · left
        have hyz : y = 0 := by rw [← hu'_cube, h0]; norm_num
        rw [hyz, example1G_zero] at hyg
        exact abs_eq_zero.mp hyg.symm
      · right
        have hy64 : y = 64 / 729 := by rw [← hu'_cube, h4]; norm_num
        rw [← hyg, hy64, example1G_sixtyfour_div_729]
    · rintro (hx0 | hx10)
      · left
        have hyz : y = 0 := by
          have hg0 : example1G y = example1G 0 := by rw [hyg, hx0, abs_zero, example1G_zero]
          exact example1G_strictMonoOn.injOn hy0 le_rfl hg0
        simp [u', hyz]
      · right
        have hy64 : y = 64 / 729 := by
          have hg : example1G y = example1G (64 / 729) := by
            rw [hyg, hx10, example1G_sixtyfour_div_729]
          exact example1G_strictMonoOn.injOn hy0 (by norm_num) hg
        dsimp only [u']
        rw [hy64, show (64 / 729 : ℝ) = (4 / 9 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
  rw [hlt_iff_ne, ne_eq, heq_iff, not_or]

end ComparisonExample

end Papers.arxiv_1403_0319
