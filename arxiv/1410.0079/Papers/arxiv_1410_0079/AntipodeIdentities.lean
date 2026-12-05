module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Dual immaculate creation
   operators and a dendriform algebra structure on the quasisymmetric functions",
   arXiv:1410.0079v10, https://arxiv.org/abs/1410.0079, DOI:
   https://doi.org/10.4153/CJM-2016-018-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_0079.QSymClosure
public import Papers.arxiv_1410_0079.FundamentalProducts
public import PaperLib.Combinatorics.NoncommSymmetricFunction.HopfAlgebra

/-!
# Antipode Identities for Restricted Products and Epilogue Factorizations

Formalizes Theorem 3.7 (`thm.beldend`), `verlong` Theorem 3.15 (`thm.tvidend`), their
cutoff-homomorphism machinery, and the Section 7 (`sect.epilogue`) antipode identity for
`qsymTvimadur` and `qsymBelgthor` from Darij Grinberg, *"Dual immaculate creation operators and a
dendriform algebra structure on the quasisymmetric functions"* (`arXiv:1410.0079v10`) under
standard Lean axioms.

Note on Theorem 3.7 (`thm.beldend`): in `v10`, Theorem 3.7 assumes that the constant term of `a`
is `0`. Here `belgthor_antipode_comul_eq_prec_add` establishes the exact unconditional identity for
all `a, b` with the constant-term summand
`MvPowerSeries.C (MvPowerSeries.constantCoeff a * Coalgebra.counit (R := R) b)`,
`belgthor_antipode_comul_eq_prec` strictly generalizes Theorem 3.7 to
`MvPowerSeries.constantCoeff a = 0 ∨ Coalgebra.counit (R := R) b = 0`, and
`belgthor_antipode_comul_one_one_ne_prec` witnesses sharpness of the `v10` hypothesis at
`a = 1, b = 1` (since `1 ⧴ 1 = 1` while `1 ≺ 1 = 0`). By contrast, `verlong` Theorem 3.15
(`thm.tvidend`) holds unconditionally for all `a, b`.

## Main declarations

- Cutoff homomorphisms: `cutoffLeHom`, `cutoffLtHom`, with `_apply_coeff`, `_monomial`, and
  continuity (`continuous_cutoffLeHom`, `continuous_cutoffLtHom`).
- Monomial lemmas: `belgthor_monomial_one`, `monomial_one_mul_qsym_eq_sum_cutoffLe_prec`,
  `tvimadur_monomial_one`, `monomial_one_mul_qsym_eq_sum_cutoffLt_preceq`.
- Theorem 3.7 (`thm.beldend`): `belgthor_antipode_comul_eq_prec_add`,
  `sum_belgthor_antipode_mul_eq_prec_add`, `belgthor_antipode_comul_eq_prec`,
  `sum_belgthor_antipode_mul_eq_prec`, and sharpness witness
  `belgthor_antipode_comul_one_one_ne_prec`.
- Theorem 3.15 (`verlong`, `thm.tvidend`): `tvimadur_antipode_comul_eq_preceq`,
  `sum_tvimadur_antipode_mul_eq_preceq`, `tvimadur_antipode_comul_eq_flip_succeq`.
- Section 7 epilogue: `fundamentalQSymSeries_tvimadur`, `antipode_qsymTvimadur`,
  `antipode_qsymBelgthor`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset
open scoped MvPowerSeries.WithPiTopology TensorProduct

/-! ### 1. Cutoff Algebra Homomorphisms `𝔟_k` and `𝔟'_k` -/

section CutoffHomomorphisms

private noncomputable def cutoffFun (R : Type*) [CommSemiring R] (P : ℕ∞ → Prop)
    [DecidablePred P] (f : MvPowerSeries ℕ+ R) : MvPowerSeries ℕ+ R :=
  fun m ↦ if P (maxSupp m) then MvPowerSeries.coeff m f else 0

@[simp] private lemma coeff_cutoffFun {R : Type*} [CommSemiring R] (P : ℕ∞ → Prop) [DecidablePred P]
    (f : MvPowerSeries ℕ+ R) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (cutoffFun R P f) =
      if P (maxSupp m) then MvPowerSeries.coeff m f else 0 := rfl

private noncomputable def cutoffAlgHom (R : Type*) [CommSemiring R]
    (P : ℕ∞ → Prop) [DecidablePred P] (h0 : P 0)
    (hmax : ∀ a b : ℕ∞, P (max a b) ↔ P a ∧ P b) :
    MvPowerSeries ℕ+ R →ₐ[R] MvPowerSeries ℕ+ R where
  toFun := cutoffFun R P
  map_one' := by
    ext m; rw [coeff_cutoffFun, MvPowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · simp [hm]
  map_mul' f g := by
    ext m; rw [coeff_cutoffFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    by_cases hm : P (maxSupp m)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hsub := Finset.mem_antidiagonal.mp hp
      have hp' := (hmax (maxSupp p.1) (maxSupp p.2)).mp (by rwa [← maxSupp_add, hsub])
      rw [coeff_cutoffFun, coeff_cutoffFun]; simp [hp'.1, hp'.2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hsub := Finset.mem_antidiagonal.mp hp
      have hnot : ¬ (P (maxSupp p.1) ∧ P (maxSupp p.2)) := fun h ↦
        hm (by rw [← hsub, maxSupp_add]; exact (hmax _ _).mpr h)
      rw [coeff_cutoffFun, coeff_cutoffFun]
      by_cases h1 : P (maxSupp p.1)
      · have h2 : ¬ P (maxSupp p.2) := fun h ↦ hnot ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  map_zero' := by ext m; simp [coeff_cutoffFun]
  map_add' f g := by
    ext m; simp only [coeff_cutoffFun, map_add]
    by_cases hm : P (maxSupp m) <;> simp [hm]
  commutes' r := by
    ext m; rw [coeff_cutoffFun, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · simp [hm]

/-- Cutoff algebra homomorphism `𝔟_k` setting `x_i ↦ 0` for `i > k` (`maxSupp m ≤ k`). -/
noncomputable def cutoffLeHom (R : Type*) [CommSemiring R] (k : ℕ∞) :
    MvPowerSeries ℕ+ R →ₐ[R] MvPowerSeries ℕ+ R :=
  cutoffAlgHom R (· ≤ k) bot_le fun _ _ ↦ max_le_iff

@[simp, grind =] theorem cutoffLeHom_apply_coeff {R : Type*} [CommSemiring R] (k : ℕ∞)
    (f : MvPowerSeries ℕ+ R) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (cutoffLeHom R k f) =
      if maxSupp m ≤ k then MvPowerSeries.coeff m f else 0 := by rfl

/-- Definitional expansion of `cutoffLeHom`. -/
theorem cutoffLeHom_def (R : Type*) [CommSemiring R] (k : ℕ∞) (f : MvPowerSeries ℕ+ R) :
    (cutoffLeHom R k f : MvPowerSeries ℕ+ R) =
      fun m ↦ if maxSupp m ≤ k then MvPowerSeries.coeff m f else 0 := by rfl

@[simp] theorem cutoffLeHom_monomial {R : Type*} [CommSemiring R] (k : ℕ∞) (m : ℕ+ →₀ ℕ)
    (c : R) :
    cutoffLeHom R k (MvPowerSeries.monomial m c) =
      if maxSupp m ≤ k then MvPowerSeries.monomial m c else 0 := by
  ext q; rw [cutoffLeHom_apply_coeff]
  by_cases hqm : q = m
  · subst hqm; by_cases hmk : maxSupp q ≤ k <;> simp [hmk]
  · by_cases hmk : maxSupp m ≤ k <;> simp [hmk, MvPowerSeries.coeff_monomial_ne hqm]

theorem continuous_cutoffLeHom {R : Type*} [CommSemiring R] [TopologicalSpace R] (k : ℕ∞) :
    Continuous (cutoffLeHom R k) := by
  refine continuous_pi fun m ↦ ?_
  change Continuous fun f : MvPowerSeries ℕ+ R ↦ MvPowerSeries.coeff m (cutoffLeHom R k f)
  simp_rw [cutoffLeHom_apply_coeff]
  by_cases hm : maxSupp m ≤ k
  · simp only [hm, ↓reduceIte]; exact MvPowerSeries.WithPiTopology.continuous_coeff R m
  · simp only [hm, ↓reduceIte]; exact continuous_const

theorem cutoffLeHom_top (R : Type*) [CommSemiring R] :
    cutoffLeHom R ⊤ = AlgHom.id R (MvPowerSeries ℕ+ R) := by
  ext f m; simp

/-- Strict cutoff algebra homomorphism `𝔟'_k` setting `x_i ↦ 0` for `i ≥ k`
(`maxSupp m < k`), defined for `0 < k : ℕ∞`. -/
noncomputable def cutoffLtHom (R : Type*) [CommSemiring R] (k : ℕ∞) (hk : 0 < k) :
    MvPowerSeries ℕ+ R →ₐ[R] MvPowerSeries ℕ+ R :=
  cutoffAlgHom R (· < k) hk fun _ _ ↦ max_lt_iff

@[simp, grind =] theorem cutoffLtHom_apply_coeff {R : Type*} [CommSemiring R] {k : ℕ∞}
    (hk : 0 < k) (f : MvPowerSeries ℕ+ R) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (cutoffLtHom R k hk f) =
      if maxSupp m < k then MvPowerSeries.coeff m f else 0 := by rfl

/-- Definitional expansion of `cutoffLtHom`. -/
theorem cutoffLtHom_def (R : Type*) [CommSemiring R] (k : ℕ∞) (hk : 0 < k)
    (f : MvPowerSeries ℕ+ R) :
    (cutoffLtHom R k hk f : MvPowerSeries ℕ+ R) =
      fun m ↦ if maxSupp m < k then MvPowerSeries.coeff m f else 0 := by rfl

@[simp] theorem cutoffLtHom_monomial {R : Type*} [CommSemiring R] {k : ℕ∞} (hk : 0 < k)
    (m : ℕ+ →₀ ℕ) (c : R) :
    cutoffLtHom R k hk (MvPowerSeries.monomial m c) =
      if maxSupp m < k then MvPowerSeries.monomial m c else 0 := by
  ext q; rw [cutoffLtHom_apply_coeff]
  by_cases hqm : q = m
  · subst hqm; by_cases hmk : maxSupp q < k <;> simp [hmk]
  · by_cases hmk : maxSupp m < k <;> simp [hmk, MvPowerSeries.coeff_monomial_ne hqm]

theorem continuous_cutoffLtHom {R : Type*} [CommSemiring R] [TopologicalSpace R] {k : ℕ∞}
    (hk : 0 < k) : Continuous (cutoffLtHom R k hk) := by
  refine continuous_pi fun m ↦ ?_
  change Continuous fun f : MvPowerSeries ℕ+ R ↦ MvPowerSeries.coeff m (cutoffLtHom R k hk f)
  simp_rw [cutoffLtHom_apply_coeff]
  by_cases hm : maxSupp m < k
  · simp only [hm, ↓reduceIte]; exact MvPowerSeries.WithPiTopology.continuous_coeff R m
  · simp only [hm, ↓reduceIte]; exact continuous_const

theorem cutoffLtHom_top (R : Type*) [CommSemiring R] :
    cutoffLtHom R ⊤ (by decide) = AlgHom.id R (MvPowerSeries ℕ+ R) := by
  ext f m; simp [maxSupp_lt_top]

end CutoffHomomorphisms

/-! ### 2. Monomial-Cutoff Splitting Lemmas (`pf.thm.beldend.B`, `mainlem` and `tvidend`) -/

section MonomialLemmas

private noncomputable def upperCutoff (R : Type*) [CommSemiring R]
    (Q : (ℕ+ →₀ ℕ) → Prop) [DecidablePred Q] :
    MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R where
  toFun f m := if Q m then MvPowerSeries.coeff m f else 0
  map_add' f g := by
    ext m
    change (if Q m then MvPowerSeries.coeff m (f + g) else 0) =
      (if Q m then MvPowerSeries.coeff m f else 0) +
        (if Q m then MvPowerSeries.coeff m g else 0)
    rw [map_add]; by_cases hm : Q m <;> simp [hm]
  map_smul' c f := by
    ext m
    change (if Q m then MvPowerSeries.coeff m (c • f) else 0) =
      c • (if Q m then MvPowerSeries.coeff m f else 0)
    rw [map_smul]; by_cases hm : Q m <;> simp [hm]

private lemma coeff_upperCutoff {R : Type*} [CommSemiring R]
    (Q : (ℕ+ →₀ ℕ) → Prop) [DecidablePred Q] (f : MvPowerSeries ℕ+ R) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (upperCutoff R Q f) = if Q m then MvPowerSeries.coeff m f else 0 := rfl

private lemma prec_monomial_one_eq_mul_upperCutoff {R : Type*} [CommSemiring R] (n : ℕ+ →₀ ℕ)
    (g : MvPowerSeries ℕ+ R) :
    prec R (MvPowerSeries.monomial n 1) g =
      MvPowerSeries.monomial n 1 *
        upperCutoff R (fun m ↦ minSupp n < minSupp m) g := by
  classical
  ext q; rw [coeff_prec, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MvPowerSeries.coeff_monomial, coeff_upperCutoff]
  by_cases hp1 : p.1 = n
  · subst hp1; simp
  · simp [hp1]

private lemma preceq_monomial_one_eq_mul_upperCutoff {R : Type*} [CommSemiring R] (n : ℕ+ →₀ ℕ)
    (g : MvPowerSeries ℕ+ R) :
    preceq R (MvPowerSeries.monomial n 1) g =
      MvPowerSeries.monomial n 1 *
        upperCutoff R (fun m ↦ minSupp n ≤ minSupp m) g := by
  classical
  ext q; rw [coeff_preceq, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MvPowerSeries.coeff_monomial, coeff_upperCutoff]
  by_cases hp1 : p.1 = n
  · subst hp1; simp
  · simp [hp1]

private lemma parikhComp_add_of_forall_lt {u v : ℕ+ →₀ ℕ}
    (hlt : ∀ x ∈ u.support, ∀ y ∈ v.support, x < y) :
    NSym.parikhComp (u + v) = NSym.parikhComp u ++ NSym.parikhComp v := by
  have hdisj : Disjoint u.support v.support := Finset.disjoint_left.mpr fun x hxu hxv ↦
    lt_irrefl x (hlt x hxu x hxv)
  have hsupp : (u + v).support = u.support ∪ v.support := by
    ext x; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, mem_union]; omega
  let su := u.support.sort (· ≤ ·)
  let sv := v.support.sort (· ≤ ·)
  have hperm : ((u + v).support.sort (· ≤ ·)).Perm (su ++ sv) := by
    have hnd_uv : ((u + v).support.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hnd_app : (su ++ sv).Nodup :=
      List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun x hxu y hyv hxy ↦
        (hlt x (by simpa [su] using hxu) y (by simpa [sv] using hyv)).ne hxy⟩
    refine (List.perm_ext_iff_of_nodup hnd_uv hnd_app).mpr fun x ↦ ?_
    simp [su, sv, hsupp]
  have hpair : (su ++ sv).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
      fun x hxu y hyv ↦ (hlt x (by simpa [su] using hxu) y (by simpa [sv] using hyv)).le⟩
  have hsort : (u + v).support.sort (· ≤ ·) = su ++ sv :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) hpair hperm
  refine (List.map_injective_iff.mpr (fun _ _ h ↦ PNat.eq h)) ?_
  rw [NSym.parikhComp_def, hsort, List.map_append, List.map_append, NSym.parikhComp_def,
    NSym.parikhComp_def]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun x hx ↦ ?_)
    (List.map_congr_left fun y hy ↦ ?_)
  · have hxv : x ∉ v.support := Finset.disjoint_left.mp hdisj (by simpa [su] using hx)
    simp [Finsupp.notMem_support_iff.mp hxv]
  · have hyu : y ∉ u.support := Finset.disjoint_right.mp hdisj (by simpa [sv] using hy)
    simp [Finsupp.notMem_support_iff.mp hyu]

private lemma sum_cut_split_qsymMonomial {R : Type*} [CommSemiring R] (cut : ℕ+ → Prop)
    (hcut : ∀ x y : ℕ+, cut x → ¬ cut y → x < y)
    (P₁ P₂ : (ℕ+ →₀ ℕ) → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hP₁ : ∀ u, P₁ u ↔ ∀ x ∈ u.support, cut x)
    (hP₂ : ∀ v, P₂ v ↔ ∀ x ∈ v.support, ¬ cut x)
    (γ : List ℕ+) :
    (∑ i : Fin (γ.length + 1),
      upperCutoff R P₁ (NSym.qsymMonomial R (γ.take i.1) : MvPowerSeries ℕ+ R) *
        upperCutoff R P₂ (NSym.qsymMonomial R (γ.drop i.1) : MvPowerSeries ℕ+ R)) =
      (NSym.qsymMonomial R γ : MvPowerSeries ℕ+ R) := by
  classical
  ext m
  rw [MvPowerSeries.coeff_apply]
  change MvPowerSeries.coeff m (∑ i : Fin (γ.length + 1),
      upperCutoff R P₁ (NSym.qsymMonomial R (γ.take i.1) : MvPowerSeries ℕ+ R) *
        upperCutoff R P₂ (NSym.qsymMonomial R (γ.drop i.1) : MvPowerSeries ℕ+ R)) =
    MvPowerSeries.coeff m (NSym.qsymMonomial R γ : MvPowerSeries ℕ+ R)
  rw [map_sum, NSym.coeff_qsymMonomial]
  simp_rw [MvPowerSeries.coeff_mul, coeff_upperCutoff, NSym.coeff_qsymMonomial]
  let u₀ : ℕ+ →₀ ℕ := m.filter cut
  let v₀ : ℕ+ →₀ ℕ := m.filter (fun x ↦ ¬ cut x)
  have huv₀ : u₀ + v₀ = m := by
    ext x; simp only [u₀, v₀, Finsupp.add_apply, Finsupp.filter_apply]
    by_cases hx : cut x <;> simp [hx]
  have hu₀ : P₁ u₀ := (hP₁ u₀).mpr fun x hx ↦ by
    have hnz : u₀ x ≠ 0 := Finsupp.mem_support_iff.mp hx
    by_contra hc; simp [u₀, hc] at hnz
  have hv₀ : P₂ v₀ := (hP₂ v₀).mpr fun x hx ↦ by
    have hnz : v₀ x ≠ 0 := Finsupp.mem_support_iff.mp hx
    by_contra hc; simp [v₀, hc] at hnz
  have huniq : ∀ p ∈ Finset.antidiagonal m, P₁ p.1 → P₂ p.2 → p = (u₀, v₀) := by
    intro p hp hp1 hp2
    have hsum := Finset.mem_antidiagonal.mp hp
    refine Prod.ext (Finsupp.ext fun x ↦ ?_) (Finsupp.ext fun x ↦ ?_)
    · have hmx := congrArg (fun f : ℕ+ →₀ ℕ ↦ f x) hsum
      rw [Finsupp.add_apply] at hmx
      by_cases hx : cut x
      · have hvx : p.2 x = 0 := by
          by_contra hnz
          exact (hP₂ p.2).mp hp2 x (Finsupp.mem_support_iff.mpr hnz) hx
        simp [u₀, hx, ← hmx, hvx]
      · have hux : p.1 x = 0 := by
          by_contra hnz
          exact hx ((hP₁ p.1).mp hp1 x (Finsupp.mem_support_iff.mpr hnz))
        simp [u₀, hx, hux]
    · have hmx := congrArg (fun f : ℕ+ →₀ ℕ ↦ f x) hsum
      rw [Finsupp.add_apply] at hmx
      by_cases hx : cut x
      · have hvx : p.2 x = 0 := by
          by_contra hnz
          exact (hP₂ p.2).mp hp2 x (Finsupp.mem_support_iff.mpr hnz) hx
        simp [v₀, hx, hvx]
      · have hux : p.1 x = 0 := by
          by_contra hnz
          exact hx ((hP₁ p.1).mp hp1 x (Finsupp.mem_support_iff.mpr hnz))
        simp [v₀, hx, ← hmx, hux]
  have hterm (i : Fin (γ.length + 1)) :
      (∑ p ∈ Finset.antidiagonal m,
        (if P₁ p.1 then if NSym.parikhComp p.1 = γ.take i.1 then (1 : R) else 0 else 0) *
          (if P₂ p.2 then if NSym.parikhComp p.2 = γ.drop i.1 then 1 else 0 else 0)) =
      if NSym.parikhComp u₀ = γ.take i.1 ∧ NSym.parikhComp v₀ = γ.drop i.1 then 1 else 0 := by
    rw [Finset.sum_eq_single (u₀, v₀)]
    · by_cases h1 : NSym.parikhComp u₀ = γ.take i.1 <;>
        by_cases h2 : NSym.parikhComp v₀ = γ.drop i.1 <;> simp [hu₀, hv₀, h1, h2]
    · intro p hp hpne
      by_cases hp1 : P₁ p.1
      · by_cases hp2 : P₂ p.2
        · exact absurd (huniq p hp hp1 hp2) hpne
        · simp [hp2]
      · simp [hp1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr huv₀) hnot
  simp_rw [hterm]
  have hpar : NSym.parikhComp m = NSym.parikhComp u₀ ++ NSym.parikhComp v₀ := by
    rw [← huv₀]
    exact parikhComp_add_of_forall_lt fun x hx y hy ↦
      hcut x y ((hP₁ u₀).mp hu₀ x hx) ((hP₂ v₀).mp hv₀ y hy)
  by_cases hm : NSym.parikhComp m = γ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hm' : NSym.parikhComp u₀ ++ NSym.parikhComp v₀ = γ := hpar.symm.trans hm
    have hlen : (NSym.parikhComp u₀).length ≤ γ.length := by
      rw [← hm', List.length_append]; omega
    let i₀ : Fin (γ.length + 1) := ⟨(NSym.parikhComp u₀).length, Nat.lt_succ_of_le hlen⟩
    rw [Finset.sum_eq_single i₀]
    · have htake : γ.take i₀.1 = NSym.parikhComp u₀ := by
        change γ.take (NSym.parikhComp u₀).length = NSym.parikhComp u₀
        rw [← hm']; exact List.take_left' rfl
      have hdrop : γ.drop i₀.1 = NSym.parikhComp v₀ := by
        change γ.drop (NSym.parikhComp u₀).length = NSym.parikhComp v₀
        rw [← hm']; exact List.drop_left' rfl
      simp [htake, hdrop]
    · intro i _ hne
      refine ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd (Fin.ext ?_) hne
      have hl := congrArg List.length h1
      rw [List.length_take, min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at hl
      exact hl.symm
    · intro hnot; exact absurd (mem_univ i₀) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd ?_ hm
    rw [hpar, h1, h2, List.take_append_drop]

private lemma upperCutoff_maxSupp_le_eq_cutoffLeHom {R : Type*} [CommSemiring R] (k : ℕ∞)
    [DecidablePred fun u : ℕ+ →₀ ℕ ↦ maxSupp u ≤ k] (f : MvPowerSeries ℕ+ R) :
    upperCutoff R (fun u ↦ maxSupp u ≤ k) f = cutoffLeHom R k f := by
  ext m; rw [coeff_upperCutoff, cutoffLeHom_apply_coeff]
  by_cases hm : maxSupp m ≤ k <;> simp [hm]

private lemma upperCutoff_maxSupp_lt_eq_cutoffLtHom {R : Type*} [CommSemiring R] {k : ℕ∞}
    (hk : 0 < k) [DecidablePred fun u : ℕ+ →₀ ℕ ↦ maxSupp u < k] (f : MvPowerSeries ℕ+ R) :
    upperCutoff R (fun u ↦ maxSupp u < k) f = cutoffLtHom R k hk f := by
  ext m; rw [coeff_upperCutoff, cutoffLtHom_apply_coeff]
  by_cases hm : maxSupp m < k <;> simp [hm]

/-- `pf.thm.beldend.B`: `p ⧴ x^n = x^n * 𝔟_k(p)` where `k = minSupp n`. -/
theorem belgthor_monomial_one {R : Type*} [CommSemiring R] (p : MvPowerSeries ℕ+ R)
    (n : ℕ+ →₀ ℕ) :
    belgthor R p (MvPowerSeries.monomial n 1) =
      MvPowerSeries.monomial n 1 * cutoffLeHom R (minSupp n) p := by
  classical
  ext q; rw [coeff_belgthor, mul_comm, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MvPowerSeries.coeff_monomial, cutoffLeHom_apply_coeff]
  by_cases hr2 : r.2 = n
  · subst hr2; simp
  · simp [hr2]

/-- `pf.thm.beldend.mainlem` (tensor-lift form) for `n ≠ 0`:
`x^n * f = ∑_{(f)} 𝔟_k(f_{(1)}) * (x^n ≺ f_{(2)})` with `k = minSupp n`. -/
theorem monomial_one_mul_qsym_eq_lift_cutoffLe_prec {R : Type*} [CommSemiring R]
    {n : ℕ+ →₀ ℕ} (hn : n ≠ 0) (f : NSym.QSymSeries R) :
    MvPowerSeries.monomial n (1 : R) * (f : MvPowerSeries ℕ+ R) =
      TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
        ((cutoffLeHom R (minSupp n)).toLinearMap ∘ₗ
          (NSym.qsymSeriesSubalgebra R).val.toLinearMap)
        (prec R (MvPowerSeries.monomial n 1) ∘ₗ
          (NSym.qsymSeriesSubalgebra R).val.toLinearMap))
        (Coalgebra.comul (R := R) f) := by
  classical
  let L₁ : NSym.QSymSeries R →ₗ[R] MvPowerSeries ℕ+ R :=
    (LinearMap.mul R (MvPowerSeries ℕ+ R) (MvPowerSeries.monomial n 1)).comp
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap
  let L₂ : NSym.QSymSeries R →ₗ[R] MvPowerSeries ℕ+ R :=
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      ((cutoffLeHom R (minSupp n)).toLinearMap ∘ₗ
        (NSym.qsymSeriesSubalgebra R).val.toLinearMap)
      (prec R (MvPowerSeries.monomial n 1) ∘ₗ
        (NSym.qsymSeriesSubalgebra R).val.toLinearMap)) ∘ₗ Coalgebra.comul
  suffices hEq : L₁ = L₂ from LinearMap.congr_fun hEq f
  refine (NSym.basisQSymMonomial R).ext fun γ ↦ ?_
  simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply,
    Subalgebra.coe_val, NSym.basisQSymMonomial_apply, NSym.comul_QSymSeries_apply,
    NSym.comulQSymSeries_qsymMonomial, map_sum, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply]
  have hlt_top : minSupp n < ⊤ := lt_top_iff_ne_top.mpr (mt minSupp_eq_top_iff.mp hn)
  have hP₂ (v : ℕ+ →₀ ℕ) : minSupp n < minSupp v ↔ ∀ x ∈ v.support, ¬ (x.val : ℕ∞) ≤ minSupp n := by
    rw [minSupp_def v, Finset.lt_inf_iff hlt_top]
    exact forall₂_congr fun _ _ ↦ not_le.symm
  have hsplit := sum_cut_split_qsymMonomial (R := R) (fun x : ℕ+ ↦ (x.val : ℕ∞) ≤ minSupp n)
    (fun x y hx hy ↦ by
      have hxy : (x.val : ℕ∞) < (y.val : ℕ∞) := lt_of_le_of_lt hx (lt_of_not_ge hy)
      exact (PNat.coe_lt_coe x y).mp (ENat.natCast_lt_natCast.mp hxy))
    (fun u ↦ maxSupp u ≤ minSupp n) (fun v ↦ minSupp n < minSupp v)
    (fun u ↦ maxSupp_le_iff) hP₂ γ
  simp_rw [prec_monomial_one_eq_mul_upperCutoff, ← mul_assoc,
    mul_comm _ (MvPowerSeries.monomial n (1 : R)), mul_assoc, ← Finset.mul_sum]
  simp_rw [upperCutoff_maxSupp_le_eq_cutoffLeHom] at hsplit
  rw [hsplit]

/-- `pf.thm.beldend.mainlem` (Sweedler representation form) for `n ≠ 0`:
`x^n * f = ∑_{(f)} 𝔟_k(f_{(1)}) * (x^n ≺ f_{(2)})` with `k = minSupp n`. -/
theorem monomial_one_mul_qsym_eq_sum_cutoffLe_prec {R : Type*} [CommSemiring R]
    {n : ℕ+ →₀ ℕ} (hn : n ≠ 0) {ι : Type*} {f : NSym.QSymSeries R}
    (repr : Coalgebra.Repr R f ι) :
    MvPowerSeries.monomial n (1 : R) * (f : MvPowerSeries ℕ+ R) =
      ∑ i ∈ repr.index,
        cutoffLeHom R (minSupp n) (repr.left i : MvPowerSeries ℕ+ R) *
          prec R (MvPowerSeries.monomial n 1) (repr.right i : MvPowerSeries ℕ+ R) := by
  rw [monomial_one_mul_qsym_eq_lift_cutoffLe_prec hn f, ← repr.eq, map_sum]
  rfl

/-- `pf.thm.tvidend.B`: `p ⧵ x^n = x^n * 𝔟'_k(p)` where `k = minSupp n`. -/
theorem tvimadur_monomial_one {R : Type*} [CommSemiring R] (p : MvPowerSeries ℕ+ R)
    (n : ℕ+ →₀ ℕ) :
    tvimadur R p (MvPowerSeries.monomial n 1) =
      MvPowerSeries.monomial n 1 * cutoffLtHom R (minSupp n) (pos_minSupp n) p := by
  classical
  ext q; rw [coeff_tvimadur, mul_comm, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MvPowerSeries.coeff_monomial, cutoffLtHom_apply_coeff]
  by_cases hr2 : r.2 = n
  · subst hr2; simp
  · simp [hr2]

/-- `pf.thm.tvidend.mainlem` (tensor-lift form) for all `n : ℕ+ →₀ ℕ`:
`x^n * f = ∑_{(f)} 𝔟'_k(f_{(1)}) * (x^n ≼ f_{(2)})` with `k = minSupp n`. -/
theorem monomial_one_mul_qsym_eq_lift_cutoffLt_preceq {R : Type*} [CommSemiring R]
    (n : ℕ+ →₀ ℕ) (f : NSym.QSymSeries R) :
    MvPowerSeries.monomial n (1 : R) * (f : MvPowerSeries ℕ+ R) =
      TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
        ((cutoffLtHom R (minSupp n) (pos_minSupp n)).toLinearMap ∘ₗ
          (NSym.qsymSeriesSubalgebra R).val.toLinearMap)
        (preceq R (MvPowerSeries.monomial n 1) ∘ₗ
          (NSym.qsymSeriesSubalgebra R).val.toLinearMap))
        (Coalgebra.comul (R := R) f) := by
  classical
  let L₁ : NSym.QSymSeries R →ₗ[R] MvPowerSeries ℕ+ R :=
    (LinearMap.mul R (MvPowerSeries ℕ+ R) (MvPowerSeries.monomial n 1)).comp
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap
  let L₂ : NSym.QSymSeries R →ₗ[R] MvPowerSeries ℕ+ R :=
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      ((cutoffLtHom R (minSupp n) (pos_minSupp n)).toLinearMap ∘ₗ
        (NSym.qsymSeriesSubalgebra R).val.toLinearMap)
      (preceq R (MvPowerSeries.monomial n 1) ∘ₗ
        (NSym.qsymSeriesSubalgebra R).val.toLinearMap)) ∘ₗ Coalgebra.comul
  suffices hEq : L₁ = L₂ from LinearMap.congr_fun hEq f
  refine (NSym.basisQSymMonomial R).ext fun γ ↦ ?_
  simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply,
    Subalgebra.coe_val, NSym.basisQSymMonomial_apply, NSym.comul_QSymSeries_apply,
    NSym.comulQSymSeries_qsymMonomial, map_sum, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply]
  have hP₁ (u : ℕ+ →₀ ℕ) : maxSupp u < minSupp n ↔ ∀ x ∈ u.support, (x.val : ℕ∞) < minSupp n := by
    cases hk : minSupp n with
    | top => simp [maxSupp_lt_top]
    | coe c =>
        have hc : 0 < c := by
          have := pos_minSupp n; rw [hk] at this; exact Nat.cast_pos.mp this
        rw [maxSupp_def, ENat.natCast_lt_natCast, Finset.sup_lt_iff hc]
        exact forall₂_congr fun _ _ ↦ ENat.natCast_lt_natCast.symm
  have hsplit := sum_cut_split_qsymMonomial (R := R) (fun x : ℕ+ ↦ (x.val : ℕ∞) < minSupp n)
    (fun x y hx hy ↦ by
      have hxy : (x.val : ℕ∞) < (y.val : ℕ∞) := lt_of_lt_of_le hx (not_lt.mp hy)
      exact (PNat.coe_lt_coe x y).mp (ENat.natCast_lt_natCast.mp hxy))
    (fun u ↦ maxSupp u < minSupp n) (fun v ↦ minSupp n ≤ minSupp v)
    hP₁ (fun v ↦ le_minSupp_iff.trans <| forall₂_congr fun _ _ ↦ not_lt.symm) γ
  simp_rw [preceq_monomial_one_eq_mul_upperCutoff, ← mul_assoc,
    mul_comm _ (MvPowerSeries.monomial n (1 : R)), mul_assoc, ← Finset.mul_sum]
  simp_rw [upperCutoff_maxSupp_lt_eq_cutoffLtHom (pos_minSupp n)] at hsplit
  rw [hsplit]

/-- `pf.thm.tvidend.mainlem` (Sweedler representation form) for all `n : ℕ+ →₀ ℕ`:
`x^n * f = ∑_{(f)} 𝔟'_k(f_{(1)}) * (x^n ≼ f_{(2)})` with `k = minSupp n`. -/
theorem monomial_one_mul_qsym_eq_sum_cutoffLt_preceq {R : Type*} [CommSemiring R]
    (n : ℕ+ →₀ ℕ) {ι : Type*} {f : NSym.QSymSeries R} (repr : Coalgebra.Repr R f ι) :
    MvPowerSeries.monomial n (1 : R) * (f : MvPowerSeries ℕ+ R) =
      ∑ i ∈ repr.index,
        cutoffLtHom R (minSupp n) (pos_minSupp n) (repr.left i : MvPowerSeries ℕ+ R) *
          preceq R (MvPowerSeries.monomial n 1) (repr.right i : MvPowerSeries ℕ+ R) := by
  rw [monomial_one_mul_qsym_eq_lift_cutoffLt_preceq n f, ← repr.eq, map_sum]
  rfl

end MonomialLemmas

/-! ### 3. Theorems `thm.beldend` and `thm.tvidend` -/

section AntipodeIdentities

/-- For any formal power series `f`, `1 ≺ f = 0` (`minSupp 0 = ⊤` is never `< minSupp n`). -/
@[simp] theorem prec_one_left {R : Type*} [CommSemiring R] (f : MvPowerSeries ℕ+ R) :
    prec R 1 f = 0 := by
  classical
  ext q; rw [coeff_prec, map_zero]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p.1 = 0
  · rw [hp]; simp
  · simp [MvPowerSeries.coeff_one, hp]

private lemma antipode_cutoff_main_aux {R : Type*} [CommRing R]
    (op dend : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (B : MvPowerSeries ℕ+ R →ₐ[R] MvPowerSeries ℕ+ R) (a : MvPowerSeries ℕ+ R)
    (hB : ∀ p : MvPowerSeries ℕ+ R, op p a = a * B p)
    (hmul : ∀ y : NSym.QSymSeries R, a * (y : MvPowerSeries ℕ+ R) =
      TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
        (B.toLinearMap ∘ₗ (NSym.qsymSeriesSubalgebra R).val.toLinearMap)
        (dend a ∘ₗ (NSym.qsymSeriesSubalgebra R).val.toLinearMap))
        (Coalgebra.comul (R := R) y))
    (b : NSym.QSymSeries R) :
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      (op.flip a ∘ₗ (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ HopfAlgebra.antipode R)
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) =
      dend a (b : MvPowerSeries ℕ+ R) := by
  let Q := NSym.QSymSeries R
  let P := MvPowerSeries ℕ+ R
  let val : Q →ₗ[R] P := (NSym.qsymSeriesSubalgebra R).val.toLinearMap
  let mulP : P →ₗ[R] P →ₗ[R] P := LinearMap.mul R P
  let S : Q →ₗ[R] Q := HopfAlgebra.antipode R
  let BQ : Q →ₗ[R] P := B.toLinearMap ∘ₗ val
  let BS : Q →ₗ[R] P := BQ ∘ₗ S
  let D : Q →ₗ[R] P := dend a ∘ₗ val
  let M : Q ⊗[R] Q →ₗ[R] P := TensorProduct.lift (mulP.compl₁₂ BQ D)
  let T₃ : Q ⊗[R] (Q ⊗[R] Q) →ₗ[R] P := TensorProduct.lift (mulP.compl₁₂ BS M)
  have hL : T₃ ∘ₗ (Coalgebra.comul (R := R)).lTensor Q =
      TensorProduct.lift (mulP.compl₁₂ (op.flip a ∘ₗ val ∘ₗ S) val) := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [T₃, M, BS, BQ, D, val, mulP, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      AlgHom.toLinearMap_apply, LinearMap.flip_apply]
    rw [← hmul y, ← mul_assoc, mul_comm (B ((NSym.qsymSeriesSubalgebra R).val (S x))) a, ← hB]
    rfl
  have hR : T₃ ∘ₗ ↑(TensorProduct.assoc R Q Q Q) =
      M ∘ₗ (LinearMap.mul' R Q ∘ₗ S.rTensor Q).rTensor Q := by
    refine TensorProduct.ext' fun xy z ↦ ?_
    induction xy using TensorProduct.inductionOn with
    | tmul x y =>
        simp only [T₃, M, BS, BQ, D, val, mulP, LinearMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.assoc_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
          LinearMap.mul_apply', LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          AlgHom.toLinearMap_apply]
        rw [← mul_assoc, ← map_mul B, ← map_mul (NSym.qsymSeriesSubalgebra R).val]
    | add u v hu hv =>
        simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
        rw [hu, hv]
  have hlin : TensorProduct.lift (mulP.compl₁₂ (op.flip a ∘ₗ val ∘ₗ S) val) ∘ₗ
      Coalgebra.comul = dend a ∘ₗ val := by
    calc
      TensorProduct.lift (mulP.compl₁₂ (op.flip a ∘ₗ val ∘ₗ S) val) ∘ₗ Coalgebra.comul
        = (T₃ ∘ₗ (Coalgebra.comul (R := R)).lTensor Q) ∘ₗ Coalgebra.comul := by
          rw [hL]
      _ = T₃ ∘ₗ ((Coalgebra.comul (R := R)).lTensor Q ∘ₗ Coalgebra.comul) := by
          exact LinearMap.comp_assoc _ _ _
      _ = T₃ ∘ₗ (↑(TensorProduct.assoc R Q Q Q) ∘ₗ
            ((Coalgebra.comul (R := R)).rTensor Q ∘ₗ Coalgebra.comul)) := by
          rw [Coalgebra.coassoc]
      _ = (T₃ ∘ₗ ↑(TensorProduct.assoc R Q Q Q)) ∘ₗ
            (Coalgebra.comul (R := R)).rTensor Q ∘ₗ Coalgebra.comul := by
          simp only [LinearMap.comp_assoc]
      _ = M ∘ₗ ((LinearMap.mul' R Q ∘ₗ S.rTensor Q).rTensor Q ∘ₗ
            (Coalgebra.comul (R := R)).rTensor Q) ∘ₗ Coalgebra.comul := by
          rw [hR]; simp only [LinearMap.comp_assoc]
      _ = M ∘ₗ (LinearMap.mul' R Q ∘ₗ S.rTensor Q ∘ₗ Coalgebra.comul).rTensor Q ∘ₗ
            Coalgebra.comul := by
          simp only [← LinearMap.rTensor_comp, LinearMap.comp_assoc]
      _ = M ∘ₗ (Algebra.linearMap R Q ∘ₗ Coalgebra.counit).rTensor Q ∘ₗ Coalgebra.comul := by
          rw [HopfAlgebra.mul_antipode_rTensor_comul]
      _ = M ∘ₗ (Algebra.linearMap R Q).rTensor Q ∘ₗ
            ((Coalgebra.counit (R := R)).rTensor Q ∘ₗ Coalgebra.comul) := by
          simp only [LinearMap.rTensor_comp, LinearMap.comp_assoc]
      _ = M ∘ₗ (Algebra.linearMap R Q).rTensor Q ∘ₗ TensorProduct.mk R R Q 1 := by
          rw [Coalgebra.rTensor_counit_comp_comul]
      _ = dend a ∘ₗ val := by
          ext x
          simp [M, BQ, D, val, mulP]
  exact LinearMap.congr_fun hlin b

private lemma belgthor_antipode_comul_one {R : Type*} [CommRing R] (b : NSym.QSymSeries R) :
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      ((belgthor R).flip 1 ∘ₗ (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ
        HopfAlgebra.antipode R)
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) =
      MvPowerSeries.C (Coalgebra.counit (R := R) b) := by
  let repr := Coalgebra.Repr.arbitrary R b
  rw [← repr.eq, map_sum]
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
    belgthor_one]
  change (∑ i ∈ repr.index,
      ((HopfAlgebra.antipode R (repr.left i) * repr.right i : NSym.QSymSeries R) :
        MvPowerSeries ℕ+ R)) = _
  rw [← AddSubmonoidClass.coe_finsetSum, HopfAlgebra.sum_antipode_mul_eq_smul repr,
    Subalgebra.coe_smul, OneMemClass.coe_one, Algebra.smul_def, mul_one,
    MvPowerSeries.algebraMap_apply]
  rfl

/-- Unconditional generalization of Theorem 3.7 (`thm.beldend`, tensor-lift form) for all
`a : MvPowerSeries ℕ+ R` and `b : NSym.QSymSeries R`, with the exact constant-term summand
`C (constantCoeff a * ε(b))`. -/
theorem belgthor_antipode_comul_eq_prec_add {R : Type*} [CommRing R]
    (a : MvPowerSeries ℕ+ R) (b : NSym.QSymSeries R) :
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      ((belgthor R).flip a ∘ₗ (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ
        HopfAlgebra.antipode R)
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) =
      prec R a (b : MvPowerSeries ℕ+ R) +
        MvPowerSeries.C (MvPowerSeries.constantCoeff a * Coalgebra.counit (R := R) b) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have _ : ContinuousAdd R := ⟨continuous_of_discreteTopology⟩
  have _ : ContinuousMul R := ⟨continuous_of_discreteTopology⟩
  let repr := Coalgebra.Repr.arbitrary R b
  let L : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
    { toFun := fun x ↦ ∑ i ∈ repr.index,
        belgthor R ((HopfAlgebra.antipode R (repr.left i) : NSym.QSymSeries R) :
          MvPowerSeries ℕ+ R) x * (repr.right i : MvPowerSeries ℕ+ R)
      map_add' := fun x y ↦ by
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, smul_mul_assoc, ← Finset.smul_sum, RingHom.id_apply] }
  let K : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
    { toFun := fun x ↦ prec R x (b : MvPowerSeries ℕ+ R) +
        MvPowerSeries.C (MvPowerSeries.constantCoeff x * Coalgebra.counit (R := R) b)
      map_add' := fun x y ↦ by
        simp only [map_add, LinearMap.add_apply, add_mul]; abel
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply, smul_add]
        congr 1
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, map_smul,
          MvPowerSeries.coeff_zero_eq_constantCoeff, smul_eq_mul, mul_assoc, map_mul,
          ← MvPowerSeries.smul_eq_C_mul] }
  have hmon_one (d : ℕ+ →₀ ℕ) :
      L (MvPowerSeries.monomial d 1) = K (MvPowerSeries.monomial d 1) := by
    have hLrepr : L (MvPowerSeries.monomial d 1) =
        TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
          ((belgthor R).flip (MvPowerSeries.monomial d 1) ∘ₗ
            (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ HopfAlgebra.antipode R)
          (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) := by
      conv_rhs => rw [← repr.eq, map_sum]
      rfl
    rw [hLrepr]
    by_cases hd : d = 0
    · subst hd
      change TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
          ((belgthor R).flip (1 : MvPowerSeries ℕ+ R) ∘ₗ
            (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ HopfAlgebra.antipode R)
          (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) = _
      rw [belgthor_antipode_comul_one]
      change _ = K 1
      simp [K]
    · rw [antipode_cutoff_main_aux (belgthor R) (prec R) (cutoffLeHom R (minSupp d))
        (MvPowerSeries.monomial d 1) (fun p ↦ belgthor_monomial_one p d)
        (monomial_one_mul_qsym_eq_lift_cutoffLe_prec hd) b]
      change _ = prec R (MvPowerSeries.monomial d 1) (b : MvPowerSeries ℕ+ R) +
        MvPowerSeries.C (MvPowerSeries.constantCoeff (MvPowerSeries.monomial d (1 : R)) *
          Coalgebra.counit (R := R) b)
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_monomial_ne
        (Ne.symm hd), zero_mul, map_zero, add_zero]
  have hmon (d : ℕ+ →₀ ℕ) (c : R) :
      L (MvPowerSeries.monomial d c) = K (MvPowerSeries.monomial d c) := by
    have hsm : MvPowerSeries.monomial d c = c • MvPowerSeries.monomial (R := R) d 1 := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, hmon_one d]
  have hLcont : Continuous L := by
    change Continuous fun x : MvPowerSeries ℕ+ R ↦ ∑ i ∈ repr.index,
      belgthor R ((HopfAlgebra.antipode R (repr.left i) : NSym.QSymSeries R) :
        MvPowerSeries ℕ+ R) x * (repr.right i : MvPowerSeries ℕ+ R)
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_belgthor.comp (continuous_const.prodMk continuous_id)).mul continuous_const
  have hKcont : Continuous K := by
    change Continuous fun x : MvPowerSeries ℕ+ R ↦ prec R x (b : MvPowerSeries ℕ+ R) +
      MvPowerSeries.C (MvPowerSeries.constantCoeff x * Coalgebra.counit (R := R) b)
    have hconst : Continuous (MvPowerSeries.constantCoeff (σ := ℕ+) (R := R)) := by
      simpa [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
        MvPowerSeries.WithPiTopology.continuous_coeff R 0
    exact (continuous_prec.comp (continuous_id.prodMk continuous_const)).add
      (MvPowerSeries.WithPiTopology.continuous_C.comp (hconst.mul continuous_const))
  have hsumL := (MvPowerSeries.WithPiTopology.hasSum_of_monomials_self a).map
    L.toAddMonoidHom hLcont
  have hsumK := (MvPowerSeries.WithPiTopology.hasSum_of_monomials_self a).map
    K.toAddMonoidHom hKcont
  simp_rw [Function.comp_def, LinearMap.toAddMonoidHom_coe, hmon] at hsumL
  have hLa : L a = K a := hsumL.unique hsumK
  conv_lhs => rw [← repr.eq, map_sum]
  exact hLa

/-- Unconditional generalization of Theorem 3.7 (`thm.beldend`, Sweedler representation form) for
all `a : MvPowerSeries ℕ+ R`, `b : NSym.QSymSeries R`, and any `repr : Coalgebra.Repr R b ι`. -/
theorem sum_belgthor_antipode_mul_eq_prec_add {R : Type*} [CommRing R]
    (a : MvPowerSeries ℕ+ R) {b : NSym.QSymSeries R} {ι : Type*} (repr : Coalgebra.Repr R b ι) :
    (∑ i ∈ repr.index,
      belgthor R ((HopfAlgebra.antipode R (repr.left i) : NSym.QSymSeries R) :
        MvPowerSeries ℕ+ R) a * (repr.right i : MvPowerSeries ℕ+ R)) =
      prec R a (b : MvPowerSeries ℕ+ R) +
        MvPowerSeries.C (MvPowerSeries.constantCoeff a * Coalgebra.counit (R := R) b) := by
  rw [← belgthor_antipode_comul_eq_prec_add a b, ← repr.eq, map_sum]
  rfl

/-- Theorem 3.7 (`thm.beldend`, tensor-lift form), generalized from `constantCoeff a = 0` to
`constantCoeff a = 0 ∨ counit b = 0`: `∑_{(b)} (S(b_{(1)}) ⧴ a) * b_{(2)} = a ≺ b`. -/
theorem belgthor_antipode_comul_eq_prec {R : Type*} [CommRing R]
    (a : MvPowerSeries ℕ+ R) (b : NSym.QSymSeries R)
    (hzero : MvPowerSeries.constantCoeff a = 0 ∨ Coalgebra.counit (R := R) b = 0) :
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      ((belgthor R).flip a ∘ₗ (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ
        HopfAlgebra.antipode R)
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) =
      prec R a (b : MvPowerSeries ℕ+ R) := by
  rw [belgthor_antipode_comul_eq_prec_add a b]
  rcases hzero with h | h <;> simp [h]

/-- Theorem 3.7 (`thm.beldend`, Sweedler representation form), generalized from
`constantCoeff a = 0` to `constantCoeff a = 0 ∨ counit b = 0`:
`∑_{(b)} (S(b_{(1)}) ⧴ a) * b_{(2)} = a ≺ b`. -/
theorem sum_belgthor_antipode_mul_eq_prec {R : Type*} [CommRing R]
    (a : MvPowerSeries ℕ+ R) {b : NSym.QSymSeries R} {ι : Type*} (repr : Coalgebra.Repr R b ι)
    (hzero : MvPowerSeries.constantCoeff a = 0 ∨ Coalgebra.counit (R := R) b = 0) :
    (∑ i ∈ repr.index,
      belgthor R ((HopfAlgebra.antipode R (repr.left i) : NSym.QSymSeries R) :
        MvPowerSeries ℕ+ R) a * (repr.right i : MvPowerSeries ℕ+ R)) =
      prec R a (b : MvPowerSeries ℕ+ R) := by
  rw [← belgthor_antipode_comul_eq_prec a b hzero, ← repr.eq, map_sum]
  rfl

/-- Sharpness witness for the zero-constant-term hypothesis of Theorem 3.7 (`thm.beldend`) at
`a = 1, b = 1`: over any nontrivial commutative ring `R`, the LHS equals `1` whereas
`1 ≺ 1 = 0`. -/
theorem belgthor_antipode_comul_one_one_ne_prec (R : Type*) [CommRing R] [Nontrivial R] :
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      ((belgthor R).flip (1 : MvPowerSeries ℕ+ R) ∘ₗ
        (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ HopfAlgebra.antipode R)
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap)
        (Coalgebra.comul (R := R) (1 : NSym.QSymSeries R)) ≠
      prec R (1 : MvPowerSeries ℕ+ R) ((1 : NSym.QSymSeries R) : MvPowerSeries ℕ+ R) := by
  rw [belgthor_antipode_comul_eq_prec_add, prec_one_left, zero_add, Bialgebra.counit_one,
    map_one, mul_one, map_one]
  exact one_ne_zero

/-- Theorem `thm.tvidend` (tensor-lift form), unconditional for all `a : MvPowerSeries ℕ+ R`
and `b : NSym.QSymSeries R`: `∑_{(b)} (S(b_{(1)}) ⧵ a) * b_{(2)} = a ≼ b`. -/
theorem tvimadur_antipode_comul_eq_preceq {R : Type*} [CommRing R]
    (a : MvPowerSeries ℕ+ R) (b : NSym.QSymSeries R) :
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      ((tvimadur R).flip a ∘ₗ (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ
        HopfAlgebra.antipode R)
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) =
      preceq R a (b : MvPowerSeries ℕ+ R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have _ : ContinuousAdd R := ⟨continuous_of_discreteTopology⟩
  have _ : ContinuousMul R := ⟨continuous_of_discreteTopology⟩
  let repr := Coalgebra.Repr.arbitrary R b
  let L : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
    { toFun := fun x ↦ ∑ i ∈ repr.index,
        tvimadur R ((HopfAlgebra.antipode R (repr.left i) : NSym.QSymSeries R) :
          MvPowerSeries ℕ+ R) x * (repr.right i : MvPowerSeries ℕ+ R)
      map_add' := fun x y ↦ by
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, smul_mul_assoc, ← Finset.smul_sum, RingHom.id_apply] }
  let K : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R :=
    (preceq R).flip (b : MvPowerSeries ℕ+ R)
  have hmon_one (d : ℕ+ →₀ ℕ) :
      L (MvPowerSeries.monomial d 1) = K (MvPowerSeries.monomial d 1) := by
    have hLrepr : L (MvPowerSeries.monomial d 1) =
        TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
          ((tvimadur R).flip (MvPowerSeries.monomial d 1) ∘ₗ
            (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ HopfAlgebra.antipode R)
          (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) := by
      conv_rhs => rw [← repr.eq, map_sum]
      rfl
    rw [hLrepr]
    exact antipode_cutoff_main_aux (tvimadur R) (preceq R)
      (cutoffLtHom R (minSupp d) (pos_minSupp d)) (MvPowerSeries.monomial d 1)
      (fun p ↦ tvimadur_monomial_one p d) (monomial_one_mul_qsym_eq_lift_cutoffLt_preceq d) b
  have hmon (d : ℕ+ →₀ ℕ) (c : R) :
      L (MvPowerSeries.monomial d c) = K (MvPowerSeries.monomial d c) := by
    have hsm : MvPowerSeries.monomial d c = c • MvPowerSeries.monomial (R := R) d 1 := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hsm, map_smul, map_smul, hmon_one d]
  have hLcont : Continuous L := by
    change Continuous fun x : MvPowerSeries ℕ+ R ↦ ∑ i ∈ repr.index,
      tvimadur R ((HopfAlgebra.antipode R (repr.left i) : NSym.QSymSeries R) :
        MvPowerSeries ℕ+ R) x * (repr.right i : MvPowerSeries ℕ+ R)
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_tvimadur.comp (continuous_const.prodMk continuous_id)).mul continuous_const
  have hKcont : Continuous K := by
    change Continuous fun x : MvPowerSeries ℕ+ R ↦ preceq R x (b : MvPowerSeries ℕ+ R)
    exact continuous_preceq.comp (continuous_id.prodMk continuous_const)
  have hsumL := (MvPowerSeries.WithPiTopology.hasSum_of_monomials_self a).map
    L.toAddMonoidHom hLcont
  have hsumK := (MvPowerSeries.WithPiTopology.hasSum_of_monomials_self a).map
    K.toAddMonoidHom hKcont
  simp_rw [Function.comp_def, LinearMap.toAddMonoidHom_coe, hmon] at hsumL
  have hLa : L a = K a := hsumL.unique hsumK
  conv_lhs => rw [← repr.eq, map_sum]
  exact hLa

/-- Theorem `thm.tvidend` (Sweedler representation form):
`∑_{(b)} (S(b_{(1)}) ⧵ a) * b_{(2)} = a ≼ b`. -/
theorem sum_tvimadur_antipode_mul_eq_preceq {R : Type*} [CommRing R]
    (a : MvPowerSeries ℕ+ R) {b : NSym.QSymSeries R} {ι : Type*} (repr : Coalgebra.Repr R b ι) :
    (∑ i ∈ repr.index,
      tvimadur R ((HopfAlgebra.antipode R (repr.left i) : NSym.QSymSeries R) :
        MvPowerSeries ℕ+ R) a * (repr.right i : MvPowerSeries ℕ+ R)) =
      preceq R a (b : MvPowerSeries ℕ+ R) := by
  rw [← tvimadur_antipode_comul_eq_preceq a b, ← repr.eq, map_sum]
  rfl

/-- `vershort` Remark (eq. `thm.tvidend` written with `succeq`):
`∑_{(b)} (S(b_{(1)}) ⧵ a) * b_{(2)} = b ⪰ a`. -/
theorem tvimadur_antipode_comul_eq_flip_succeq {R : Type*} [CommRing R]
    (a : MvPowerSeries ℕ+ R) (b : NSym.QSymSeries R) :
    TensorProduct.lift ((LinearMap.mul R (MvPowerSeries ℕ+ R)).compl₁₂
      ((tvimadur R).flip a ∘ₗ (NSym.qsymSeriesSubalgebra R).val.toLinearMap ∘ₗ
        HopfAlgebra.antipode R)
      (NSym.qsymSeriesSubalgebra R).val.toLinearMap) (Coalgebra.comul (R := R) b) =
      succeq R (b : MvPowerSeries ℕ+ R) a := by
  rw [tvimadur_antipode_comul_eq_preceq, preceq_eq_flip_succeq]

end AntipodeIdentities

/-! ### 4. Section 7 Epilogue Identities (`S(a ⧵ b) = S(b) ⧴ S(a)`) -/

section Epilogue

/-- Fundamental basis multiplication under `qsymTvimadur`: `F_α ⧵ F_β = F_{α ++ β}`. -/
theorem fundamentalQSymSeries_tvimadur {R : Type*} [CommSemiring R] (α β : List ℕ+) :
    qsymTvimadur R (NSym.fundamentalQSymSeries R α) (NSym.fundamentalQSymSeries R β) =
      NSym.fundamentalQSymSeries R (α ++ β) := by
  induction α with
  | nil => simp
  | cons a α' ih =>
      rw [List.cons_append, ← completeHomogQSym_tvimadur_fundamentalQSymSeries,
        ← completeHomogQSym_tvimadur_fundamentalQSymSeries, qsymTvimadur_assoc, ih]

/-- Involutivity of the antipode on `NSym.QSymSeries R`: `S(S(a)) = a`. -/
@[simp] theorem antipode_antipode_qsymSeries {R : Type*} [CommRing R] (a : NSym.QSymSeries R) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = a := by
  let L : NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
    (HopfAlgebra.antipode R).comp (HopfAlgebra.antipode R)
  suffices h : L = LinearMap.id from LinearMap.congr_fun h a
  refine (NSym.basisQSymFundamental R).ext fun α ↦ ?_
  simp only [L, LinearMap.comp_apply, LinearMap.id_apply, NSym.basisQSymFundamental_apply,
    NSym.antipode_fundamentalQSymSeries, map_smul, NSym.compWeight_compOmega,
    NSym.compOmega_compOmega, smul_smul]
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Section 7 epilogue remark: `S(a ⧵ b) = S(b) ⧴ S(a)` for all `a, b : NSym.QSymSeries R`. -/
theorem antipode_qsymTvimadur {R : Type*} [CommRing R] (a b : NSym.QSymSeries R) :
    HopfAlgebra.antipode R (qsymTvimadur R a b) =
      qsymBelgthor R (HopfAlgebra.antipode R b) (HopfAlgebra.antipode R a) := by
  let L₁ : NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
    (qsymTvimadur R).compr₂ (HopfAlgebra.antipode R)
  let L₂ : NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
    (qsymBelgthor R).flip.compl₁₂ (HopfAlgebra.antipode R) (HopfAlgebra.antipode R)
  suffices h : L₁ = L₂ from LinearMap.congr_fun (LinearMap.congr_fun h a) b
  refine (NSym.basisQSymFundamental R).ext fun α ↦ (NSym.basisQSymFundamental R).ext fun β ↦ ?_
  simp only [L₁, L₂, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    NSym.basisQSymFundamental_apply, fundamentalQSymSeries_tvimadur,
    NSym.antipode_fundamentalQSymSeries, NSym.compWeight_append, NSym.compOmega_append,
    map_smul, LinearMap.smul_apply, smul_smul, fundamentalQSymSeries_belgthor]
  rw [pow_add, mul_comm ((-1 : R) ^ NSym.compWeight α)]

/-- Dual Section 7 epilogue identity: `S(a ⧴ b) = S(b) ⧵ S(a)` for all
`a, b : NSym.QSymSeries R`. -/
theorem antipode_qsymBelgthor {R : Type*} [CommRing R] (a b : NSym.QSymSeries R) :
    HopfAlgebra.antipode R (qsymBelgthor R a b) =
      qsymTvimadur R (HopfAlgebra.antipode R b) (HopfAlgebra.antipode R a) := by
  have h := congrArg (HopfAlgebra.antipode R)
    (antipode_qsymTvimadur (HopfAlgebra.antipode R b) (HopfAlgebra.antipode R a))
  simpa using h.symm

end Epilogue

end Papers.arxiv_1410_0079
