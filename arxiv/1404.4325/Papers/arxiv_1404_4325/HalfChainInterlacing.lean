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

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1404_4325.HalfChainParity

/-!
# Real Spectrum, Strict Interlacing, and Eigenstate Parity

Strict interlacing $\mu_m < \nu_m < \mu_{m+1}$ of the real Hermitian spectra of `evenHalfMatrix`
and `oddHalfMatrix`, exact eigenvalue identifications $\lambda_{2m-1} = \mu_m$ and
$\lambda_{2m} = \nu_m$, simplicity of all eigenvalues of `chainSchrodingerMatrix v`, and
alternating eigenstate reflection parity for arbitrary real even potentials, under standard Lean
axioms.

## Main declarations

- `roots_charpoly_hermitian_eq_map_eigenvaluesInc`: root multiset of a real Hermitian matrix in
  terms of `eigenvaluesInc`.
- `eigenvaluesInc_evenHalfMatrix_lt_oddHalfMatrix`,
  `eigenvaluesInc_oddHalfMatrix_lt_evenHalfMatrix_succ`,
  `strictMono_eigenvaluesInc_evenHalfMatrix`, `strictMono_eigenvaluesInc_oddHalfMatrix`:
  strict interlacing and simplicity of the half-chain eigenvalues.
- `eigenvaluesInc_chainSchrodingerMatrix_two_mul`,
  `eigenvaluesInc_chainSchrodingerMatrix_two_mul_add_one`,
  `strictMono_eigenvaluesInc_chainSchrodingerMatrix`: full-chain eigenvalue identification and
  strict ordering $\lambda_1 < \lambda_2 < \dots < \lambda_{2M}$.
- `isEvenState_of_chainSchrodingerMatrix_mulVec_evenEig`,
  `isOddState_of_chainSchrodingerMatrix_mulVec_oddEig`: reflection parity of all full-chain
  eigenstates.

## Source correspondence

Corresponds to Section 1 (line 49) and Section 2 (lines 89–97, 114, 128, 261–262) of
`main.tex` (`arXiv:1404.4325v1`).
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_1404_4325

private lemma eigenvaluesInc_isRoot_charpoly {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin M))) :
    A.charpoly.IsRoot (hA.eigenvaluesInc i) := by
  rw [Polynomial.IsRoot.def, hA.eigenvaluesInc_def]
  exact Polynomial.isRoot_of_mem_roots (by
    rw [hA.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map.mpr ⟨i.rev, Finset.mem_val.mpr (Finset.mem_univ i.rev), by simp⟩)

private lemma multiset_map_univ_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → γ) :
    Finset.univ.val.map f = Finset.univ.val.map (f ∘ e) := by
  have h : (Finset.univ.map e.toEmbedding).val = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  rw [← h, Finset.map_val, Multiset.map_map]; rfl

/-- Characterization of the characteristic polynomial root multiset of a real Hermitian matrix in
terms of its ascending eigenvalues `eigenvaluesInc`. -/
theorem roots_charpoly_hermitian_eq_map_eigenvaluesInc {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) :
    A.charpoly.roots = Finset.univ.val.map fun m : Fin M ↦
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm m) := by
  rw [hA.roots_charpoly_eq_eigenvalues₀,
    show (RCLike.ofReal ∘ hA.eigenvalues₀ : Fin (Fintype.card (Fin M)) → ℝ) =
      hA.eigenvalues₀ from rfl,
    multiset_map_univ_equiv (finCongr (Fintype.card_fin M).symm |>.trans Fin.revPerm)]
  rfl

private lemma strictMono_fin_of_step {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ k : ℕ, (hk : k + 1 < n) → f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩) : StrictMono f := by
  intro i j hij
  have haux : ∀ d : ℕ, (hd : i.1 + d + 1 < n) → f i < f ⟨i.1 + d + 1, hd⟩ := fun d ↦ by
    induction d with
    | zero => exact fun hd ↦ hstep i.1 hd
    | succ d ih =>
      exact fun hd ↦ lt_trans (ih (by omega))
        (by simpa [Nat.add_assoc] using hstep (i.1 + d + 1) hd)
  have h := haux (j.1 - i.1 - 1) (by omega)
  exact (show (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin n) = j from
    Fin.ext (by dsimp; omega)) ▸ h

private lemma strictMono_eigenvaluesInc_of_step {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.IsHermitian)
    (hstep : ∀ k : ℕ, (hk : k + 1 < M) →
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm ⟨k, by omega⟩) <
        hA.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm ⟨k + 1, hk⟩)) :
    StrictMono hA.eigenvaluesInc := by
  intro i j hij
  have hj : j.1 < M := by simpa only [Fintype.card_fin] using j.2
  have hi1 : i.1 + 1 < M := lt_of_le_of_lt hij hj
  have h1 := hstep i.1 hi1
  rw [show Fin.cast (Fintype.card_fin M).symm ⟨i.1, by omega⟩ = i from Fin.ext rfl] at h1
  exact lt_of_lt_of_le h1 (hA.eigenvaluesInc_mono
    (show Fin.cast (Fintype.card_fin M).symm ⟨i.1 + 1, hi1⟩ ≤ j from Nat.succ_le_of_lt hij))

private lemma eigenvaluesInc_evenHalfMatrix_le_oddHalfMatrix {M : ℕ} (b : Fin M → ℝ) (m : Fin M) :
    (isHermitian_evenHalfMatrix_real b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin M).symm m) ≤
      (isHermitian_oddHalfMatrix_real b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin M).symm m) := by
  set hEv := isHermitian_evenHalfMatrix_real b; set hOd := isHermitian_oddHalfMatrix_real b
  rw [hEv.eigenvaluesInc_eq_minMaxFunctional, hOd.eigenvaluesInc_eq_minMaxFunctional,
    ← Matrix.minMaxSubspaceFunctional_top, ← Matrix.minMaxSubspaceFunctional_top]
  apply Matrix.minMaxSubspaceFunctional_mono (B := ⊤)
  · omega
  · simp only [finrank_top, Module.finrank_pi, Fintype.card_fin, Fin.val_cast]; omega
  · intro x _ hx
    rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
    have hdenom : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
      fun hz ↦ hx <| funext fun i ↦ mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp
          hz.symm i (Finset.mem_univ i))
    apply div_le_div_of_nonneg_right _ hdenom.le
    have hMpos : 1 ≤ M := by have := m.2; omega
    have hsub : x ⬝ᵥ (oddHalfMatrix b *ᵥ x) - x ⬝ᵥ (evenHalfMatrix b *ᵥ x) =
        2 * (x ⟨M - 1, by omega⟩) ^ 2 := by
      rw [← dotProduct_sub, ← Matrix.sub_mulVec, oddHalfMatrix_sub_evenHalfMatrix,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_cornerProj_mulVec hMpos, sq]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (x ⟨M - 1, by omega⟩))]
  · exact hEv.bddBelow_rayleighQuotient ⊤
  · exact hOd.bddAbove_rayleighQuotient ⊤

/-- Strict inequality $\mu_m < \nu_m$ between the $m$-th sorted eigenvalues of `evenHalfMatrix b`
and `oddHalfMatrix b` for any real potential $b : \mathrm{Fin}\,M \to \mathbb{R}$. -/
theorem eigenvaluesInc_evenHalfMatrix_lt_oddHalfMatrix {M : ℕ} (b : Fin M → ℝ) (m : Fin M) :
    (isHermitian_evenHalfMatrix_real b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin M).symm m) <
      (isHermitian_oddHalfMatrix_real b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin M).symm m) := by
  refine lt_of_le_of_ne (eigenvaluesInc_evenHalfMatrix_le_oddHalfMatrix b m) fun heq ↦ ?_
  let idx := Fin.cast (Fintype.card_fin M).symm m
  refine not_exists_common_root_charpoly_evenHalfMatrix_oddHalfMatrix (K := ℝ) (by norm_num) b
    ⟨(isHermitian_evenHalfMatrix_real b).eigenvaluesInc idx,
      eigenvaluesInc_isRoot_charpoly (isHermitian_evenHalfMatrix_real b) idx, ?_⟩
  rw [heq]; exact eigenvaluesInc_isRoot_charpoly (isHermitian_oddHalfMatrix_real b) idx

/-- Strict interlacing inequality $\nu_m < \mu_{m+1}$ between consecutive sorted eigenvalues of
`oddHalfMatrix b` and `evenHalfMatrix b` for any real potential
$b : \mathrm{Fin}\,M \to \mathbb{R}$. -/
theorem eigenvaluesInc_oddHalfMatrix_lt_evenHalfMatrix_succ {M : ℕ} (b : Fin M → ℝ)
    {m : ℕ} (hm : m + 1 < M) :
    (isHermitian_oddHalfMatrix_real b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin M).symm ⟨m, by omega⟩) <
      (isHermitian_evenHalfMatrix_real b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin M).symm ⟨m + 1, hm⟩) := by
  cases M with
  | zero => omega
  | succ k =>
    set hEv := isHermitian_evenHalfMatrix_real b; set hOd := isHermitian_oddHalfMatrix_real b
    let f : Fin k ↪ Fin (k + 1) := Fin.castSuccEmb
    have hsub_eq : (evenHalfMatrix b).submatrix f f = (oddHalfMatrix b).submatrix f f := by
      ext i j; rw [Matrix.submatrix_apply, Matrix.submatrix_apply, evenHalfMatrix_apply,
        oddHalfMatrix_apply]
      by_cases hij : f i = f j
      · have hj : (f j : ℕ) ≠ k := by rw [← hij]; change (i : ℕ) ≠ k; omega
        simp [hij, hj]
      · simp [hij]
    let idx : Fin (Fintype.card (Fin k)) := Fin.cast (Fintype.card_fin k).symm ⟨m, by omega⟩
    have hle1 : hOd.eigenvaluesInc (Fin.cast (Fintype.card_fin (k + 1)).symm ⟨m, by omega⟩) ≤
        (hOd.submatrix f).eigenvaluesInc idx := by
      convert (Matrix.Interlaces.submatrix hOd f).le_eigenvaluesInc idx using 2; ext; simp [idx]
    have hle2 : (hEv.submatrix f).eigenvaluesInc idx ≤
        hEv.eigenvaluesInc (Fin.cast (Fintype.card_fin (k + 1)).symm ⟨m + 1, hm⟩) := by
      convert (Matrix.Interlaces.submatrix hEv f).eigenvaluesInc_le idx using 2; ext; simp [idx]
    have hcongr : (hOd.submatrix f).eigenvaluesInc idx = (hEv.submatrix f).eigenvaluesInc idx :=
      congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hsub_eq.symm
        (hOd.submatrix f) (hEv.submatrix f)) idx
    refine lt_of_le_of_ne (le_trans hle1 (hcongr ▸ hle2)) fun heq ↦ ?_
    refine not_exists_common_root_charpoly_evenHalfMatrix_oddHalfMatrix (K := ℝ) (by norm_num) b
      ⟨hOd.eigenvaluesInc (Fin.cast (Fintype.card_fin (k + 1)).symm ⟨m, by omega⟩), ?_,
        eigenvaluesInc_isRoot_charpoly hOd _⟩
    rw [heq]; exact eigenvaluesInc_isRoot_charpoly hEv _

/-- Strict monotonicity (simplicity of all eigenvalues) of `evenHalfMatrix b` for real `b`. -/
theorem strictMono_eigenvaluesInc_evenHalfMatrix {M : ℕ} (b : Fin M → ℝ) :
    StrictMono (isHermitian_evenHalfMatrix_real b).eigenvaluesInc :=
  strictMono_eigenvaluesInc_of_step _ fun k hk ↦
    lt_trans (eigenvaluesInc_evenHalfMatrix_lt_oddHalfMatrix b ⟨k, by omega⟩)
      (eigenvaluesInc_oddHalfMatrix_lt_evenHalfMatrix_succ b hk)

/-- Strict monotonicity (simplicity of all eigenvalues) of `oddHalfMatrix b` for real `b`. -/
theorem strictMono_eigenvaluesInc_oddHalfMatrix {M : ℕ} (b : Fin M → ℝ) :
    StrictMono (isHermitian_oddHalfMatrix_real b).eigenvaluesInc :=
  strictMono_eigenvaluesInc_of_step _ fun k hk ↦
    lt_trans (eigenvaluesInc_oddHalfMatrix_lt_evenHalfMatrix_succ b hk)
      (eigenvaluesInc_evenHalfMatrix_lt_oddHalfMatrix b ⟨k + 1, hk⟩)

private lemma eigenvaluesInc_chainSchrodingerMatrix_merged {M : ℕ} {v : Fin (2 * M) → ℝ}
    (hv : IsEvenPotential v) :
    ∀ k : Fin (2 * M),
      (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (2 * M)).symm k) =
        if k.1 % 2 = 0 then
          (isHermitian_evenHalfMatrix_real (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2)).eigenvaluesInc
            (Fin.cast (Fintype.card_fin M).symm ⟨k.1 / 2, by omega⟩)
        else
          (isHermitian_oddHalfMatrix_real (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2)).eigenvaluesInc
            (Fin.cast (Fintype.card_fin M).symm ⟨k.1 / 2, by omega⟩) := by
  set b : Fin M → ℝ := fun i ↦ v ⟨i.1, by omega⟩ + 2
  set hFull := isHermitian_chainSchrodingerMatrix_real v
  set hEv := isHermitian_evenHalfMatrix_real b; set hOd := isHermitian_oddHalfMatrix_real b
  let merged : Fin (2 * M) → ℝ := fun k ↦
    if k.1 % 2 = 0 then
      hEv.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm ⟨k.1 / 2, by omega⟩)
    else hOd.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm ⟨k.1 / 2, by omega⟩)
  have hstrict : StrictMono merged := strictMono_fin_of_step fun i hi ↦ by
    by_cases he : i % 2 = 0
    · have ho : (i + 1) % 2 ≠ 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 := by omega
      simp only [merged, he, ho, ↓reduceIte, hdiv]
      exact eigenvaluesInc_evenHalfMatrix_lt_oddHalfMatrix b ⟨i / 2, by omega⟩
    · have ho : (i + 1) % 2 = 0 := by omega
      have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
      simp only [merged, he, ho, ↓reduceIte, hdiv]
      exact eigenvaluesInc_oddHalfMatrix_lt_evenHalfMatrix_succ b (by omega)
  let mergedRev : Fin (Fintype.card (Fin (2 * M))) → ℝ :=
    fun i ↦ merged (Fin.cast (Fintype.card_fin (2 * M)) i).rev
  have hanti : Antitone mergedRev := fun i j hij ↦
    hstrict.monotone (Fin.rev_le_rev.mpr (show Fin.cast _ i ≤ Fin.cast _ j from hij))
  have hperm : (List.ofFn hFull.eigenvalues₀).Perm (List.ofFn mergedRev) := by
    rw [← Multiset.coe_eq_coe, List.ofFn_eq_map, List.ofFn_eq_map]
    change Finset.univ.val.map hFull.eigenvalues₀ = Finset.univ.val.map mergedRev
    have h1 : Finset.univ.val.map hFull.eigenvalues₀ =
        (evenHalfMatrix b).charpoly.roots + (oddHalfMatrix b).charpoly.roots := by
      rw [← show (RCLike.ofReal ∘ hFull.eigenvalues₀ : Fin (Fintype.card (Fin (2 * M))) → ℝ) =
          hFull.eigenvalues₀ from rfl, ← hFull.roots_charpoly_eq_eigenvalues₀,
        charpoly_chainSchrodingerMatrix_eq_mul hv,
        Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
          (Matrix.charpoly_monic _).ne_zero)]
    rw [h1, roots_charpoly_hermitian_eq_map_eigenvaluesInc hEv,
      roots_charpoly_hermitian_eq_map_eigenvaluesInc hOd]
    let e0 : Fin M ⊕ Fin M ≃ Fin (2 * M) :=
      { toFun := fun s ↦ match s with
          | Sum.inl m => ⟨2 * m.1, by omega⟩ | Sum.inr m => ⟨2 * m.1 + 1, by omega⟩
        invFun := fun j ↦
          if j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by omega⟩ else Sum.inr ⟨j.1 / 2, by omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl m =>
            have hm : (2 * m.1) % 2 = 0 := by omega
            simp only [hm, ↓reduceIte]; congr 1; ext; dsimp; omega
          | inr m =>
            have hm : (2 * m.1 + 1) % 2 ≠ 0 := by omega
            simp only [hm, ↓reduceIte]; congr 1; ext; dsimp; omega
        right_inv := fun j ↦ by
          by_cases hj : j.1 % 2 = 0 <;> simp only [hj, ↓reduceIte] <;> ext <;> dsimp <;> omega }
    let e : Fin M ⊕ Fin M ≃ Fin (Fintype.card (Fin (2 * M))) :=
      e0.trans (Fin.revPerm.trans (finCongr (Fintype.card_fin (2 * M)).symm))
    rw [multiset_map_univ_equiv e mergedRev]
    have hsum : (Finset.univ : Finset (Fin M ⊕ Fin M)).val =
        (Finset.univ : Finset (Fin M)).val.map Sum.inl +
          (Finset.univ : Finset (Fin M)).val.map Sum.inr := by
      have hdisj : Disjoint ((Finset.univ : Finset (Fin M)).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((Finset.univ : Finset (Fin M)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; simp
      have huniv : (Finset.univ : Finset (Fin M ⊕ Fin M)) =
          ((Finset.univ : Finset (Fin M)).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
            ((Finset.univ : Finset (Fin M)).map ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
        ext x; cases x <;> simp
      rw [huniv]; rfl
    rw [hsum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1 <;> (congr 1; funext m)
    · have hmod : (2 * m.1) % 2 = 0 := by omega
      have hrev : (Fin.cast (Fintype.card_fin (2 * M)) (e (Sum.inl m))).rev =
          (⟨2 * m.1, by omega⟩ : Fin (2 * M)) := by simp [e, e0]
      change hEv.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm m) =
        merged (Fin.cast (Fintype.card_fin (2 * M)) (e (Sum.inl m))).rev
      rw [hrev]; dsimp only [merged]; simp only [hmod, ↓reduceIte]
      exact congrArg hEv.eigenvaluesInc (congrArg (Fin.cast _) (Fin.ext (by dsimp; omega)))
    · have hmod : (2 * m.1 + 1) % 2 ≠ 0 := by omega
      have hrev : (Fin.cast (Fintype.card_fin (2 * M)) (e (Sum.inr m))).rev =
          (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * M)) := by simp [e, e0]
      change hOd.eigenvaluesInc (Fin.cast (Fintype.card_fin M).symm m) =
        merged (Fin.cast (Fintype.card_fin (2 * M)) (e (Sum.inr m))).rev
      rw [hrev]; dsimp only [merged]; simp only [hmod, ↓reduceIte]
      exact congrArg hOd.eigenvaluesInc (congrArg (Fin.cast _) (Fin.ext (by dsimp; omega)))
  have hlist_eq : List.ofFn hFull.eigenvalues₀ = List.ofFn mergedRev :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ hFull.eigenvalues₀_antitone hij.le)
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ hanti hij.le)
  intro k; rw [hFull.eigenvaluesInc_def]
  let kr := (Fin.cast (Fintype.card_fin (2 * M)).symm k).rev
  have hget := congrArg (fun l ↦ l[kr.1]?) hlist_eq
  simp only [List.getElem?_ofFn, kr.2, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
  have hrev_cast : (Fin.cast (Fintype.card_fin (2 * M)) kr).rev = k := by
    ext; simp [kr, Fin.val_rev, Fintype.card_fin]; omega
  rw [hget]; dsimp only [mergedRev]; rw [hrev_cast]

/-- Identification $\lambda_{2m-1} = \mu_m$ (0-indexed: $\lambda_{2m} = \mu_m$) of the even-index
sorted eigenvalues of `chainSchrodingerMatrix v` with those of `evenHalfMatrix b`. -/
theorem eigenvaluesInc_chainSchrodingerMatrix_two_mul {M : ℕ} {v : Fin (2 * M) → ℝ}
    (hv : IsEvenPotential v) (m : Fin M) :
    (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1, by omega⟩) =
      (isHermitian_evenHalfMatrix_real (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2)).eigenvaluesInc
        (Fin.cast (Fintype.card_fin M).symm m) := by
  have h := eigenvaluesInc_chainSchrodingerMatrix_merged hv ⟨2 * m.1, by omega⟩
  have hmod : (2 * m.1) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte] at h
  rw [h]; exact congrArg _ (congrArg (Fin.cast _) (Fin.ext (by dsimp; omega)))

/-- Identification $\lambda_{2m} = \nu_m$ (0-indexed: $\lambda_{2m+1} = \nu_m$) of the odd-index
sorted eigenvalues of `chainSchrodingerMatrix v` with those of `oddHalfMatrix b`. -/
theorem eigenvaluesInc_chainSchrodingerMatrix_two_mul_add_one {M : ℕ} {v : Fin (2 * M) → ℝ}
    (hv : IsEvenPotential v) (m : Fin M) :
    (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1 + 1, by omega⟩) =
      (isHermitian_oddHalfMatrix_real (fun i : Fin M ↦ v ⟨i.1, by omega⟩ + 2)).eigenvaluesInc
        (Fin.cast (Fintype.card_fin M).symm m) := by
  have h := eigenvaluesInc_chainSchrodingerMatrix_merged hv ⟨2 * m.1 + 1, by omega⟩
  have hmod : (2 * m.1 + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte] at h
  rw [h]; exact congrArg _ (congrArg (Fin.cast _) (Fin.ext (by dsimp; omega)))

/-- Strict monotonicity $\lambda_1 < \lambda_2 < \dots < \lambda_{2M}$ of the eigenvalues of
`chainSchrodingerMatrix v` for any real even potential `v`. -/
theorem strictMono_eigenvaluesInc_chainSchrodingerMatrix {M : ℕ} {v : Fin (2 * M) → ℝ}
    (hv : IsEvenPotential v) :
    StrictMono (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc :=
  strictMono_eigenvaluesInc_of_step _ fun k hk ↦ by
    set b : Fin M → ℝ := fun i ↦ v ⟨i.1, by omega⟩ + 2
    by_cases hmod : k % 2 = 0
    · let m : Fin M := ⟨k / 2, by omega⟩
      have h1 : (⟨k, by omega⟩ : Fin (2 * M)) = ⟨2 * m.1, by omega⟩ :=
        Fin.ext (by dsimp [m]; omega)
      have h2 : (⟨k + 1, hk⟩ : Fin (2 * M)) = ⟨2 * m.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [m]; omega)
      rw [h1, h2, eigenvaluesInc_chainSchrodingerMatrix_two_mul hv m,
        eigenvaluesInc_chainSchrodingerMatrix_two_mul_add_one hv m]
      exact eigenvaluesInc_evenHalfMatrix_lt_oddHalfMatrix b m
    · let m : Fin M := ⟨k / 2, by omega⟩; let m' : Fin M := ⟨k / 2 + 1, by omega⟩
      have h1 : (⟨k, by omega⟩ : Fin (2 * M)) = ⟨2 * m.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [m]; omega)
      have h2 : (⟨k + 1, hk⟩ : Fin (2 * M)) = ⟨2 * m'.1, by omega⟩ :=
        Fin.ext (by dsimp [m']; omega)
      rw [h1, h2, eigenvaluesInc_chainSchrodingerMatrix_two_mul_add_one hv m,
        eigenvaluesInc_chainSchrodingerMatrix_two_mul hv m']
      exact eigenvaluesInc_oddHalfMatrix_lt_evenHalfMatrix_succ b (m := m.1) (by dsimp [m]; omega)

/-- Even reflection parity of any eigenstate corresponding to an even-sector eigenvalue
$\lambda_{2m-1} = \mu_m$ of `chainSchrodingerMatrix v`. -/
theorem isEvenState_of_chainSchrodingerMatrix_mulVec_evenEig {M : ℕ} {v : Fin (2 * M) → ℝ}
    (hv : IsEvenPotential v) (m : Fin M) {ψ : Fin (2 * M) → ℝ}
    (hψ : chainSchrodingerMatrix v *ᵥ ψ =
      (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1, by omega⟩) • ψ) :
    IsEvenState ψ := by
  set b : Fin M → ℝ := fun i ↦ v ⟨i.1, by omega⟩ + 2
  set Λ : ℝ := (isHermitian_evenHalfMatrix_real b).eigenvaluesInc
    (Fin.cast (Fintype.card_fin M).symm m)
  rw [eigenvaluesInc_chainSchrodingerMatrix_two_mul hv m] at hψ
  let y : Fin M → ℝ := fun i ↦ ψ ⟨i.1, by omega⟩ + (-1) * ψ (reflectFin (2 * M) ⟨i.1, by omega⟩)
  have hodd : oddExtend y = fun i ↦ ψ i - ψ (reflectFin (2 * M) i) := by
    have ho : oddExtend y = signedExtend (-1 : ℝ) y := funext fun i ↦ by
      by_cases h : i.1 < M
      · rw [oddExtend_apply_of_lt y h, signedExtend_apply_of_lt (-1) y h]
      · rw [oddExtend_apply_of_ge y (not_lt.mp h), signedExtend_apply_of_ge (-1) y (not_lt.mp h)]
        ring
    rw [ho, signedExtend_symm_eq (by ring : (-1 : ℝ) * (-1) = 1)]; funext i; ring
  have hy_eq : oddHalfMatrix b *ᵥ y = Λ • y := by
    have h1 : chainSchrodingerMatrix v *ᵥ oddExtend y = Λ • oddExtend y := by
      rw [hodd]
      change chainSchrodingerMatrix v *ᵥ (ψ - fun i ↦ ψ (reflectFin (2 * M) i)) =
        Λ • (ψ - fun i ↦ ψ (reflectFin (2 * M) i))
      rw [Matrix.mulVec_sub, chainSchrodingerMatrix_mulVec_reflect hv, hψ, smul_sub]; rfl
    rw [chainSchrodingerMatrix_mulVec_oddExtend hv y] at h1
    funext i; have h2 := congrFun h1 ⟨i.1, by omega⟩
    have hi : (⟨i.1, by omega⟩ : Fin (2 * M)).1 < M := i.2
    rw [oddExtend_apply_of_lt _ hi, Pi.smul_apply, oddExtend_apply_of_lt _ hi] at h2; exact h2
  have hy0 : y = 0 := by
    by_contra hne
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      ((Matrix.eval_charpoly _ Λ).symm.trans
        (eigenvaluesInc_isRoot_charpoly (isHermitian_evenHalfMatrix_real b) _))
    exact disjoint_eigenvectors_evenHalfMatrix_oddHalfMatrix (by norm_num) b Λ
      ((scalar_sub_mulVec_eq_zero_iff _ _ _).mp hx) hy_eq hx0 hne
  rw [isEvenState_iff]; intro i
  have h0 : oddExtend y i = 0 := by rw [hy0]; simp [oddExtend_def]
  rw [hodd] at h0; linarith

/-- Odd reflection parity of any eigenstate corresponding to an odd-sector eigenvalue
$\lambda_{2m} = \nu_m$ of `chainSchrodingerMatrix v`. -/
theorem isOddState_of_chainSchrodingerMatrix_mulVec_oddEig {M : ℕ} {v : Fin (2 * M) → ℝ}
    (hv : IsEvenPotential v) (m : Fin M) {ψ : Fin (2 * M) → ℝ}
    (hψ : chainSchrodingerMatrix v *ᵥ ψ =
      (isHermitian_chainSchrodingerMatrix_real v).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (2 * M)).symm ⟨2 * m.1 + 1, by omega⟩) • ψ) :
    IsOddState ψ := by
  set b : Fin M → ℝ := fun i ↦ v ⟨i.1, by omega⟩ + 2
  set Λ : ℝ := (isHermitian_oddHalfMatrix_real b).eigenvaluesInc
    (Fin.cast (Fintype.card_fin M).symm m)
  rw [eigenvaluesInc_chainSchrodingerMatrix_two_mul_add_one hv m] at hψ
  let x : Fin M → ℝ :=
    fun i ↦ ψ ⟨i.1, by omega⟩ + (1 : ℝ) * ψ (reflectFin (2 * M) ⟨i.1, by omega⟩)
  have heven : evenExtend x = fun i ↦ ψ i + ψ (reflectFin (2 * M) i) := by
    have he : evenExtend x = signedExtend (1 : ℝ) x := funext fun i ↦ by
      by_cases h : i.1 < M
      · rw [evenExtend_apply_of_lt x h, signedExtend_apply_of_lt 1 x h]
      · rw [evenExtend_apply_of_ge x (not_lt.mp h), signedExtend_apply_of_ge 1 x (not_lt.mp h),
          one_mul]
    rw [he, signedExtend_symm_eq (one_mul (1 : ℝ))]; funext i; ring
  have hx_eq : evenHalfMatrix b *ᵥ x = Λ • x := by
    have h1 : chainSchrodingerMatrix v *ᵥ evenExtend x = Λ • evenExtend x := by
      rw [heven]
      change chainSchrodingerMatrix v *ᵥ (ψ + fun i ↦ ψ (reflectFin (2 * M) i)) =
        Λ • (ψ + fun i ↦ ψ (reflectFin (2 * M) i))
      rw [Matrix.mulVec_add, chainSchrodingerMatrix_mulVec_reflect hv, hψ, smul_add]; rfl
    rw [chainSchrodingerMatrix_mulVec_evenExtend hv x] at h1
    funext i; have h2 := congrFun h1 ⟨i.1, by omega⟩
    have hi : (⟨i.1, by omega⟩ : Fin (2 * M)).1 < M := i.2
    rw [evenExtend_apply_of_lt _ hi, Pi.smul_apply, evenExtend_apply_of_lt _ hi] at h2; exact h2
  have hx0 : x = 0 := by
    by_contra hne
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      ((Matrix.eval_charpoly _ Λ).symm.trans
        (eigenvaluesInc_isRoot_charpoly (isHermitian_oddHalfMatrix_real b) _))
    exact disjoint_eigenvectors_evenHalfMatrix_oddHalfMatrix (by norm_num) b Λ
      hx_eq ((scalar_sub_mulVec_eq_zero_iff _ _ _).mp hy) hne hy0
  rw [isOddState_iff]; intro i
  have h0 : evenExtend x i = 0 := by rw [hx0]; simp [evenExtend_def]
  rw [heven] at h0; linarith

end Papers.arxiv_1404_4325
