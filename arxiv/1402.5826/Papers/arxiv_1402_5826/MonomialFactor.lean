module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RingTheory.StanleyDepth.MonomialCone
public import Mathlib.Data.List.Intervals

import Mathlib.Algebra.MvPolynomial.Division

/-!
# Canonical Form of Monomial Factors: Factor Carrier, Grading, and Equivalences

Foundations for the monomial factor `I / J` (`MonomialFactor K σ I J`) in `MvPolynomial σ K`:

1. **Monomial factor carrier and induced multigrading**: `MonomialFactor K σ I J` as the
   quotient `↥I ⧸ Submodule.comap I.subtype J` with its induced `ℤ^σ`-multigrading
   `monomialFactorPiece K I J`.
2. **Degree-preserving linear equivalences**: explicit `MvPolynomial σ K`-linear equivalences
   identifying `I / J` with `I / (I ⊓ J)`, `I / ⊥` with `I`, and `⊤ / J` with `S / J`, together
   with congruence theorems transferring `stanleyDepth`, `mvPolyGradedDepth`, and
   `SatisfiesStanleyConjecture`.

## Main declarations

- `Papers.arxiv_1402_5826.MonomialFactor`, `Papers.arxiv_1402_5826.monomialFactorPiece`:
  factor module `I / J` and its induced `ℤ^σ`-graded homogeneous pieces.
- `Papers.arxiv_1402_5826.monomialFactorInfEquiv`,
  `Papers.arxiv_1402_5826.monomialFactorBotEquiv`,
  `Papers.arxiv_1402_5826.monomialFactorTopEquiv`: degree-preserving equivalences for
  `I / (I ⊓ J)`, `I / ⊥`, and `⊤ / J`.
- `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_eq_inf`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_monomialFactor_eq_inf`,
  `Papers.arxiv_1402_5826.satisfiesStanleyConjecture_monomialFactor_iff_inf`,
  `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_bot`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_monomialFactor_bot`,
  `Papers.arxiv_1402_5826.satisfiesStanleyConjecture_monomialFactor_bot_iff`,
  `Papers.arxiv_1402_5826.stanleyDepth_monomialFactor_top`,
  `Papers.arxiv_1402_5826.mvPolyGradedDepth_monomialFactor_top`,
  `Papers.arxiv_1402_5826.satisfiesStanleyConjecture_monomialFactor_top_iff`: invariant transfers.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`), Section 2 (monomial factors
`I / J`, `stanleyDepth`, `depth`, and the `I / (I ∩ J)`, `I / 0`, `S / J` reductions).
-/

@[expose] public section

namespace Papers.arxiv_1402_5826

open MvPolynomial

universe u v

/-! ### 1. Monomial factor carrier, induced multigrading, and invariant equivalences -/

section MonomialFactor

/-- The factor module `I / (I ∩ J)`, realized as the quotient of the `MvPolynomial σ K`-submodule
`I` by `Submodule.comap I.subtype J`. -/
abbrev MonomialFactor (K : Type u) (σ : Type v) [CommRing K]
    (I J : Ideal (MvPolynomial σ K)) : Type (max u v) :=
  ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
    Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))

/-- Definitional unfolding of `Papers.arxiv_1402_5826.MonomialFactor`. -/
lemma monomialFactor_def (K : Type u) (σ : Type v) [CommRing K]
    (I J : Ideal (MvPolynomial σ K)) :
    MonomialFactor K σ I J =
      (↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := rfl

section Ring

variable (K : Type u) {σ : Type v} [CommRing K]

/-- Induced `ℤ^σ`-graded homogeneous pieces on `MonomialFactor K σ I J`. -/
noncomputable def monomialFactorPiece (I J : Ideal (MvPolynomial σ K)) :
    (σ →₀ ℤ) → Submodule K (MonomialFactor K σ I J) :=
  MvPolynomial.quotientMultigradedPiece
    (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
    (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))

/-- Definitional unfolding of `Papers.arxiv_1402_5826.monomialFactorPiece`. -/
lemma monomialFactorPiece_def (I J : Ideal (MvPolynomial σ K)) :
    monomialFactorPiece K I J =
      MvPolynomial.quotientMultigradedPiece
        (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := rfl

@[simp, grind =]
lemma monomialFactorPiece_apply (I J : Ideal (MvPolynomial σ K)) (a : σ →₀ ℤ) :
    monomialFactorPiece K I J a =
      MvPolynomial.quotientMultigradedPiece
        (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) a := rfl

variable {K}

lemma comap_subtype_inf_eq (I J : Ideal (MvPolynomial σ K)) :
    Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
      ((I ⊓ J : Ideal (MvPolynomial σ K)) :
        Submodule (MvPolynomial σ K) (MvPolynomial σ K)) =
      Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
  ext ⟨p, hp⟩
  simp [Submodule.mem_comap]

/-- Degree-preserving `MvPolynomial σ K`-linear equivalence between `MonomialFactor K σ I J` and
`MonomialFactor K σ I (I ⊓ J)`. -/
noncomputable def monomialFactorInfEquiv (I J : Ideal (MvPolynomial σ K)) :
    MonomialFactor K σ I J ≃ₗ[MvPolynomial σ K] MonomialFactor K σ I (I ⊓ J) :=
  Submodule.quotEquivOfEq _ _ (comap_subtype_inf_eq I J).symm

/-- Definitional unfolding of `Papers.arxiv_1402_5826.monomialFactorInfEquiv`. -/
lemma monomialFactorInfEquiv_def (I J : Ideal (MvPolynomial σ K)) :
    monomialFactorInfEquiv I J = Submodule.quotEquivOfEq _ _ (comap_subtype_inf_eq I J).symm := rfl

@[simp, grind =]
lemma monomialFactorInfEquiv_apply (I J : Ideal (MvPolynomial σ K))
    (x : ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :
    monomialFactorInfEquiv I J (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

@[simp, grind =]
lemma monomialFactorInfEquiv_symm_apply (I J : Ideal (MvPolynomial σ K))
    (x : ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :
    (monomialFactorInfEquiv I J).symm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- `monomialFactorInfEquiv` preserves the induced multigrading piece by piece. -/
theorem monomialFactorInfEquiv_mem_piece_iff (I J : Ideal (MvPolynomial σ K)) (a : σ →₀ ℤ)
    (q : MonomialFactor K σ I J) :
    q ∈ monomialFactorPiece K I J a ↔
      monomialFactorInfEquiv I J q ∈ monomialFactorPiece K I (I ⊓ J) a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxq⟩
    refine ⟨x, hx, (monomialFactorInfEquiv I J).injective ?_⟩
    exact hxq

/-- `stanleyDepth` of `I / J` equals `stanleyDepth` of `I / (I ⊓ J)`. -/
theorem stanleyDepth_monomialFactor_eq_inf (I J : Ideal (MvPolynomial σ K)) :
    stanleyDepth (monomialFactorPiece K I J) =
      stanleyDepth (monomialFactorPiece K I (I ⊓ J)) :=
  stanleyDepth_congr (monomialFactorInfEquiv I J) (monomialFactorInfEquiv_mem_piece_iff I J)

/-- `mvPolyGradedDepth` of `I / J` equals `mvPolyGradedDepth` of `I / (I ⊓ J)`. -/
theorem mvPolyGradedDepth_monomialFactor_eq_inf (I J : Ideal (MvPolynomial σ K)) :
    mvPolyGradedDepth K σ (MonomialFactor K σ I J) =
      mvPolyGradedDepth K σ (MonomialFactor K σ I (I ⊓ J)) :=
  mvPolyGradedDepth_congr (monomialFactorInfEquiv I J)

/-- `SatisfiesStanleyConjecture` holds for `I / J` iff it holds for `I / (I ⊓ J)`. -/
theorem satisfiesStanleyConjecture_monomialFactor_iff_inf (I J : Ideal (MvPolynomial σ K)) :
    SatisfiesStanleyConjecture (monomialFactorPiece K I J) ↔
      SatisfiesStanleyConjecture (monomialFactorPiece K I (I ⊓ J)) := by
  simp only [satisfiesStanleyConjecture_iff,
    mvPolyGradedDepth_monomialFactor_eq_inf (K := K) (σ := σ) I J,
    stanleyDepth_monomialFactor_eq_inf (K := K) (σ := σ) I J]

lemma comap_subtype_bot_eq (I : Ideal (MvPolynomial σ K)) :
    Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
      ((⊥ : Ideal (MvPolynomial σ K)) :
        Submodule (MvPolynomial σ K) (MvPolynomial σ K)) = ⊥ := by
  ext ⟨p, _⟩
  simp

/-- Degree-preserving `MvPolynomial σ K`-linear equivalence `MonomialFactor K σ I ⊥ ≃ₗ I`. -/
noncomputable def monomialFactorBotEquiv (I : Ideal (MvPolynomial σ K)) :
    MonomialFactor K σ I ⊥ ≃ₗ[MvPolynomial σ K]
      ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) :=
  Submodule.quotEquivOfEqBot _ (comap_subtype_bot_eq I)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.monomialFactorBotEquiv`. -/
lemma monomialFactorBotEquiv_def (I : Ideal (MvPolynomial σ K)) :
    monomialFactorBotEquiv I = Submodule.quotEquivOfEqBot _ (comap_subtype_bot_eq I) := rfl

@[simp, grind =]
lemma monomialFactorBotEquiv_apply (I : Ideal (MvPolynomial σ K))
    (x : ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :
    monomialFactorBotEquiv I (Submodule.Quotient.mk x) = x := rfl

@[simp, grind =]
lemma monomialFactorBotEquiv_symm_apply (I : Ideal (MvPolynomial σ K))
    (x : ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :
    (monomialFactorBotEquiv I).symm x = Submodule.Quotient.mk x := rfl

/-- `monomialFactorBotEquiv` preserves the induced multigrading piece by piece. -/
theorem monomialFactorBotEquiv_mem_piece_iff (I : Ideal (MvPolynomial σ K)) (a : σ →₀ ℤ)
    (q : MonomialFactor K σ I ⊥) :
    q ∈ monomialFactorPiece K I ⊥ a ↔
      monomialFactorBotEquiv I q ∈
        MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hx
    refine ⟨monomialFactorBotEquiv I q, hx, ?_⟩
    exact (monomialFactorBotEquiv I).injective rfl

/-- `stanleyDepth` of `I / ⊥` equals `stanleyDepth` of `I`. -/
theorem stanleyDepth_monomialFactor_bot (I : Ideal (MvPolynomial σ K)) :
    stanleyDepth (monomialFactorPiece K I ⊥) =
      stanleyDepth (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :=
  stanleyDepth_congr (monomialFactorBotEquiv I) (monomialFactorBotEquiv_mem_piece_iff I)

/-- `mvPolyGradedDepth` of `I / ⊥` equals `mvPolyGradedDepth` of `I`. -/
theorem mvPolyGradedDepth_monomialFactor_bot (I : Ideal (MvPolynomial σ K)) :
    mvPolyGradedDepth K σ (MonomialFactor K σ I ⊥) =
      mvPolyGradedDepth K σ ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) :=
  mvPolyGradedDepth_congr (monomialFactorBotEquiv I)

/-- `SatisfiesStanleyConjecture` holds for `I / ⊥` iff it holds for `I`. -/
theorem satisfiesStanleyConjecture_monomialFactor_bot_iff (I : Ideal (MvPolynomial σ K)) :
    SatisfiesStanleyConjecture (monomialFactorPiece K I ⊥) ↔
      SatisfiesStanleyConjecture
        (MvPolynomial.submoduleMultigradedPiece (MvPolynomial.multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  simp only [satisfiesStanleyConjecture_iff,
    mvPolyGradedDepth_monomialFactor_bot (K := K) (σ := σ) I,
    stanleyDepth_monomialFactor_bot (K := K) (σ := σ) I]

/-- Degree-preserving `MvPolynomial σ K`-linear equivalence
`MonomialFactor K σ ⊤ J ≃ₗ MvPolynomial σ K ⧸ J`. -/
noncomputable def monomialFactorTopEquiv (J : Ideal (MvPolynomial σ K)) :
    MonomialFactor K σ ⊤ J ≃ₗ[MvPolynomial σ K]
      (MvPolynomial σ K ⧸ (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ ((J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).mkQ.comp
      (⊤ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype) (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_comap.mp hx))
    (Submodule.liftQ _ ((Submodule.comap (⊤ : Submodule (MvPolynomial σ K)
      (MvPolynomial σ K)).subtype (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))).mkQ.comp
      Submodule.topEquiv.symm.toLinearMap) (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_comap.mpr hx))
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H p => rfl)
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | H y =>
        rcases y with ⟨p, _⟩
        rfl)

/-- Definitional unfolding of `Papers.arxiv_1402_5826.monomialFactorTopEquiv`. -/
lemma monomialFactorTopEquiv_def (J : Ideal (MvPolynomial σ K)) :
    monomialFactorTopEquiv J =
      LinearEquiv.ofLinearMap
        (Submodule.liftQ _ ((J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).mkQ.comp
          (⊤ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype) (by
            intro x hx
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            exact Submodule.mem_comap.mp hx))
        (Submodule.liftQ _ ((Submodule.comap (⊤ : Submodule (MvPolynomial σ K)
          (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))).mkQ.comp
          Submodule.topEquiv.symm.toLinearMap) (by
            intro x hx
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            exact Submodule.mem_comap.mpr hx))
        (LinearMap.ext fun q ↦ by
          induction q using Submodule.Quotient.induction_on with | H p => rfl)
        (LinearMap.ext fun q ↦ by
          induction q using Submodule.Quotient.induction_on with | H y =>
            rcases y with ⟨p, _⟩
            rfl) := rfl

@[simp, grind =]
lemma monomialFactorTopEquiv_apply (J : Ideal (MvPolynomial σ K))
    (x : ↥((⊤ : Ideal (MvPolynomial σ K)) : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :
    monomialFactorTopEquiv J (Submodule.Quotient.mk x) = Ideal.Quotient.mk J x.1 := rfl

@[simp, grind =]
lemma monomialFactorTopEquiv_symm_apply (J : Ideal (MvPolynomial σ K))
    (p : MvPolynomial σ K) :
    (monomialFactorTopEquiv J).symm (Ideal.Quotient.mk J p) =
      Submodule.Quotient.mk ⟨p, trivial⟩ := rfl

/-- `monomialFactorTopEquiv` preserves the induced multigrading piece by piece. -/
theorem monomialFactorTopEquiv_mem_piece_iff (J : Ideal (MvPolynomial σ K)) (a : σ →₀ ℤ)
    (q : MonomialFactor K σ ⊤ J) :
    q ∈ monomialFactorPiece K ⊤ J a ↔
      monomialFactorTopEquiv J q ∈
        MvPolynomial.quotientMultigradedPiece (MvPolynomial.multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨p, _⟩, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, hpq⟩
    refine ⟨⟨p, trivial⟩, hp, (monomialFactorTopEquiv J).injective ?_⟩
    exact hpq

/-- `stanleyDepth` of `⊤ / J` equals `stanleyDepth` of `MvPolynomial σ K ⧸ J`. -/
theorem stanleyDepth_monomialFactor_top (J : Ideal (MvPolynomial σ K)) :
    stanleyDepth (monomialFactorPiece K ⊤ J) =
      stanleyDepth (MvPolynomial.quotientMultigradedPiece (MvPolynomial.multigradedPiece K σ)
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :=
  stanleyDepth_congr (monomialFactorTopEquiv J) (monomialFactorTopEquiv_mem_piece_iff J)

/-- `mvPolyGradedDepth` of `⊤ / J` equals `mvPolyGradedDepth` of `MvPolynomial σ K ⧸ J`. -/
theorem mvPolyGradedDepth_monomialFactor_top (J : Ideal (MvPolynomial σ K)) :
    mvPolyGradedDepth K σ (MonomialFactor K σ ⊤ J) =
      mvPolyGradedDepth K σ
        (MvPolynomial σ K ⧸ (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :=
  mvPolyGradedDepth_congr (monomialFactorTopEquiv J)

/-- `SatisfiesStanleyConjecture` holds for `⊤ / J` iff it holds for `MvPolynomial σ K ⧸ J`. -/
theorem satisfiesStanleyConjecture_monomialFactor_top_iff (J : Ideal (MvPolynomial σ K)) :
    SatisfiesStanleyConjecture (monomialFactorPiece K ⊤ J) ↔
      SatisfiesStanleyConjecture
        (MvPolynomial.quotientMultigradedPiece (MvPolynomial.multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  simp only [satisfiesStanleyConjecture_iff,
    mvPolyGradedDepth_monomialFactor_top (K := K) (σ := σ) J,
    stanleyDepth_monomialFactor_top (K := K) (σ := σ) J]

end Ring

end MonomialFactor

end Papers.arxiv_1402_5826

