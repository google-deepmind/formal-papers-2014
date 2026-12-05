module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Qiu and Yuqun Chen,
   "Gröbner-Shirshov basis for the finitely presented algebras defined by permutation
   relations of symmetric type", arXiv:1403.8076 (v1), https://arxiv.org/abs/1403.8076.
   Original paper copyright (c) 2014 Jianjun Qiu, Yuqun Chen, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.DiamondLemma.Shirshov
public import PaperLib.RingTheory.Groebner.DiamondLemma.WordSort
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Symmetric-Type Permutation Monoids, Candidate Gröbner–Shirshov Basis, and Canonical Words

This module formalizes the core algebraic and combinatorial objects of Jianjun Qiu and Yuqun Chen,
*Gröbner-Shirshov basis for the finitely presented algebras defined by permutation relations of
symmetric type* (`arXiv:1403.8076v1`):

1. **Generator words, permutation words, and the cyclic shift**: single-letter generators
   `genWord i` ($x_i$), homogeneous permutation words `permWord σ` ($\mathbf{x}_\sigma$) and the
   ascending identity permutation word `idPermWord n` ($\mathbf{x}_\varepsilon$), `DegLex`
   minimality of `idPermWord n`, and the $n$-cycle `cyclicPerm n` ($\varsigma$) satisfying the
   cyclic shift identity $x_1 \mathbf{x}_\varsigma = \mathbf{x}_\varepsilon x_1$.
2. **Homogeneous permutation monoids**: the presentation relation `permRel H` and presented monoid
   `PermMonoid H` ($S_n(H)$) for an arbitrary subset $H \subseteq \mathrm{Sym}_n$, together with
   their symmetric-group specializations `symPermRel n` and `SymPermMonoid n`
   ($S_n(\mathrm{Sym}_n)$).
3. **Initial relation set and candidate Gröbner–Shirshov basis**: the defining binomial set
   `symInitSet k n` ($S$) and the five-family polynomial set `symGSBasis k n` ($\widetilde{S}$),
   two-sided ideal equivalence with `MonoidAlgebra.presentedMonoidRelSet k (symPermRel n)`, strict
   degree-lexicographic comparison of leading and trailing terms across all five families, monicity
   (`isMonicSet_symGSBasis`), and exact leading-word formulas.
4. **Irreducible normal-form word sets**: permutation-free words `permFreeWords n` and canonical
   sorted-tail words `canonicalPermWords n` ($x_1^{m_1} \mathbf{x}_\varepsilon x_2^{m_2} \cdots
   x_n^{m_n}$), with letter-count characterization and injectivity of the exponent parameterization.

## Main declarations

- `Papers.«arxiv-1403.8076».genWord`, `Papers.«arxiv-1403.8076».permWord`,
  `Papers.«arxiv-1403.8076».idPermWord`, `Papers.«arxiv-1403.8076».cyclicPerm`: generator words,
  permutation words $\mathbf{x}_\sigma$, identity word $\mathbf{x}_\varepsilon$, and cyclic
  permutation $\varsigma$.
- `Papers.«arxiv-1403.8076».exists_eq_permWord_iff_length_and_nodup`,
  `Papers.«arxiv-1403.8076».exists_eq_permWord_iff_perm`,
  `Papers.«arxiv-1403.8076».idPermWord_le_permWord`,
  `Papers.«arxiv-1403.8076».idPermWord_lt_permWord_iff`,
  `Papers.«arxiv-1403.8076».genWord_zero_mul_permWord_cyclicPerm`: combinatorial characterization,
  `DegLex` minimality, and cyclic shift identity for permutation words.
- `Papers.«arxiv-1403.8076».permRel`, `Papers.«arxiv-1403.8076».PermMonoid`,
  `Papers.«arxiv-1403.8076».symPermRel`, `Papers.«arxiv-1403.8076».SymPermMonoid`: homogeneous
  permutation relations and presented monoids $S_n(H)$ and $S_n(\mathrm{Sym}_n)$.
- `Papers.«arxiv-1403.8076».symInitSet`, `Papers.«arxiv-1403.8076».symType1Poly`,
  `Papers.«arxiv-1403.8076».symType2Poly`, `Papers.«arxiv-1403.8076».symType3Poly`,
  `Papers.«arxiv-1403.8076».symType4Poly`, `Papers.«arxiv-1403.8076».symType5Poly`,
  `Papers.«arxiv-1403.8076».symGSBasis`,
  `Papers.«arxiv-1403.8076».twoSidedIdeal_span_symInitSet_eq_presentedMonoidRelSet`,
  `Papers.«arxiv-1403.8076».isMonicSet_symGSBasis`,
  `Papers.«arxiv-1403.8076».exists_eq_leadingWord_mem_symGSBasis_iff`: initial binomials $S$, the
  five-family candidate Gröbner–Shirshov basis $\widetilde{S}$, monicity, and leading-word
  classification.
- `Papers.«arxiv-1403.8076».permFreeWords`, `Papers.«arxiv-1403.8076».tailPowWord`,
  `Papers.«arxiv-1403.8076».canonicalPermWord`, `Papers.«arxiv-1403.8076».canonicalPermWords`,
  `Papers.«arxiv-1403.8076».count_toList_canonicalPermWord`,
  `Papers.«arxiv-1403.8076».canonicalPermWord_injective`: normal-form word sets and exponent
  uniqueness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1403.8076v1`):

- Section 1 ($S_n(H)$ presentation and Equation (1)): `Papers.«arxiv-1403.8076».permRel`,
  `Papers.«arxiv-1403.8076».PermMonoid`, `Papers.«arxiv-1403.8076».cyclicPerm`,
  `Papers.«arxiv-1403.8076».genWord_zero_mul_permWord_cyclicPerm`.
- Section 3 ($S_n(\mathrm{Sym}_n)$, $\mathbf{x}_\sigma$, $S$, $\widetilde{S}$, and normal-form
  sets): `Papers.«arxiv-1403.8076».genWord`, `Papers.«arxiv-1403.8076».permWord`,
  `Papers.«arxiv-1403.8076».idPermWord`, `Papers.«arxiv-1403.8076».symPermRel`,
  `Papers.«arxiv-1403.8076».SymPermMonoid`, `Papers.«arxiv-1403.8076».symInitSet`,
  `Papers.«arxiv-1403.8076».symGSBasis`, `Papers.«arxiv-1403.8076».isMonicSet_symGSBasis`,
  `Papers.«arxiv-1403.8076».permFreeWords`, `Papers.«arxiv-1403.8076».canonicalPermWord`,
  `Papers.«arxiv-1403.8076».canonicalPermWords`.

## Implementation notes

The 1-indexed paper generators $x_1, \dots, x_n$ are indexed in Lean by `Fin n`
($0, \dots, n - 1$).
-/

public section

namespace Papers.arxiv_1403_8076

/-! ### 1. Generator words, permutation words, and cyclic permutation -/

section Words

/-- Single-letter generator word $x_i \in \mathrm{FreeMonoid}\,(\mathrm{Fin}\,n)$ corresponding to
`i : Fin n`. -/
def genWord {n : ℕ} (i : Fin n) : FreeMonoid (Fin n) := FreeMonoid.of i

lemma genWord_def {n : ℕ} (i : Fin n) : genWord i = FreeMonoid.of i := by rfl

@[simp, grind =] lemma toList_genWord {n : ℕ} (i : Fin n) : (genWord i).toList = [i] := by rfl

@[grind =] lemma length_toList_genWord {n : ℕ} (i : Fin n) : (genWord i).toList.length = 1 := by rfl

/-- The generator embedding `genWord : Fin n → FreeMonoid (Fin n)` is injective. -/
theorem genWord_injective {n : ℕ} : Function.Injective (@genWord n) := FreeMonoid.of_injective

@[simp, grind =] lemma genWord_inj {n : ℕ} {i j : Fin n} : genWord i = genWord j ↔ i = j :=
  genWord_injective.eq_iff

@[simp] lemma genWord_ne_one {n : ℕ} (i : Fin n) : genWord i ≠ 1 := FreeMonoid.of_ne_one i

@[simp, grind =] lemma sortWord_genWord {n : ℕ} (i : Fin n) :
    FreeMonoid.sortWord (genWord i) = genWord i := FreeMonoid.sortWord_of i

@[simp, grind =]
lemma toList_genWord_pow {n : ℕ} (i : Fin n) (m : ℕ) :
    (genWord i ^ m).toList = List.replicate m i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', FreeMonoid.toList_mul, toList_genWord, ih, List.singleton_append,
      List.replicate_succ]

@[grind =] lemma length_toList_genWord_pow {n : ℕ} (i : Fin n) (m : ℕ) :
    (genWord i ^ m).toList.length = m := by simp

/-- The homogeneous permutation word $\mathbf{x}_\sigma = x_{\sigma(1)} \cdots x_{\sigma(n)}$ in
`FreeMonoid (Fin n)` associated with a permutation `σ : Equiv.Perm (Fin n)`. -/
def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList ((List.finRange n).map σ)

lemma permWord_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permWord σ = FreeMonoid.ofList ((List.finRange n).map σ) := by rfl

@[grind =] lemma toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permWord σ).toList = (List.finRange n).map σ := by rfl

@[simp, grind =] lemma length_toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permWord σ).toList.length = n := by simp [toList_permWord]

@[simp, grind =] lemma getElem_toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k < (permWord σ).toList.length) :
    (permWord σ).toList[k] = σ ⟨k, by simpa using hk⟩ := by simp [toList_permWord]

/-- Every permutation word `permWord σ` has duplicate-free underlying letter list. -/
theorem nodup_toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : (permWord σ).toList.Nodup := by
  rw [toList_permWord]; exact (List.nodup_finRange n).map σ.injective

@[simp] lemma mem_toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ (permWord σ).toList := by
  rw [toList_permWord, List.mem_map]; exact ⟨σ.symm i, List.mem_finRange _, σ.apply_symm_apply i⟩

@[simp, grind =] lemma count_toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (permWord σ).toList.count i = 1 :=
  List.count_eq_one_of_mem (nodup_toList_permWord σ) (mem_toList_permWord σ i)

/-- The letter list of `permWord σ` is a permutation of `List.finRange n`. -/
theorem perm_toList_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permWord σ).toList.Perm (List.finRange n) :=
  List.perm_iff_count.mpr fun i ↦ by
    rw [count_toList_permWord,
      List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]

/-- Distinct permutations in `Equiv.Perm (Fin n)` yield distinct permutation words. -/
theorem permWord_injective {n : ℕ} : Function.Injective (@permWord n) := by
  intro σ τ h; ext i
  have hmap : (List.finRange n).map σ = (List.finRange n).map τ := congr_arg FreeMonoid.toList h
  exact congr_arg Fin.val (List.map_eq_map_iff.mp hmap i (List.mem_finRange i))

@[simp, grind =] lemma permWord_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    permWord σ = permWord τ ↔ σ = τ := permWord_injective.eq_iff

/-- The ascending identity permutation word $\mathbf{x}_\varepsilon = x_1 x_2 \cdots x_n$ in
`FreeMonoid (Fin n)`. -/
def idPermWord (n : ℕ) : FreeMonoid (Fin n) := permWord (1 : Equiv.Perm (Fin n))

lemma idPermWord_def (n : ℕ) : idPermWord n = permWord (1 : Equiv.Perm (Fin n)) := by rfl

@[simp, grind =] lemma permWord_one (n : ℕ) :
    permWord (1 : Equiv.Perm (Fin n)) = idPermWord n := by rfl

@[simp, grind =] lemma permWord_eq_idPermWord_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    permWord σ = idPermWord n ↔ σ = 1 := by rw [idPermWord_def, permWord_inj]

@[grind =] lemma toList_idPermWord (n : ℕ) : (idPermWord n).toList = List.finRange n := by
  rw [idPermWord_def, toList_permWord, Equiv.Perm.coe_one, List.map_id]

@[simp, grind =] lemma length_toList_idPermWord (n : ℕ) : (idPermWord n).toList.length = n :=
  length_toList_permWord 1

@[simp, grind =] lemma getElem_toList_idPermWord {n : ℕ} (k : ℕ)
    (hk : k < (idPermWord n).toList.length) :
    (idPermWord n).toList[k] = ⟨k, by simpa using hk⟩ := by simp [toList_idPermWord]

/-- The underlying letter list of `idPermWord n` is duplicate-free. -/
theorem nodup_toList_idPermWord (n : ℕ) : (idPermWord n).toList.Nodup := nodup_toList_permWord 1

@[simp] lemma mem_toList_idPermWord {n : ℕ} (i : Fin n) : i ∈ (idPermWord n).toList :=
  mem_toList_permWord 1 i

@[simp, grind =] lemma count_toList_idPermWord {n : ℕ} (i : Fin n) :
    (idPermWord n).toList.count i = 1 := count_toList_permWord 1 i

/-- The underlying letter list of `idPermWord n` is strictly increasing. -/
theorem pairwise_lt_toList_idPermWord (n : ℕ) : List.Pairwise (· < ·) (idPermWord n).toList := by
  rw [toList_idPermWord]; exact List.pairwise_lt_finRange n

/-- The underlying letter list of `idPermWord n` is pairwise non-decreasing. -/
theorem pairwise_le_toList_idPermWord (n : ℕ) : List.Pairwise (· ≤ ·) (idPermWord n).toList :=
  (pairwise_lt_toList_idPermWord n).imp le_of_lt

/-- `idPermWord n` is fixed by canonical non-decreasing sorting `FreeMonoid.sortWord`. -/
@[simp, grind =] theorem sortWord_idPermWord (n : ℕ) :
    FreeMonoid.sortWord (idPermWord n) = idPermWord n :=
  FreeMonoid.sortWord_eq_self_iff.mpr (pairwise_le_toList_idPermWord n)

/-- Every permutation word `permWord σ` sorts to `idPermWord n`. -/
@[simp, grind =] theorem sortWord_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    FreeMonoid.sortWord (permWord σ) = idPermWord n := by
  have hp : (permWord σ).toList.Perm (idPermWord n).toList := by
    rw [toList_idPermWord]; exact perm_toList_permWord σ
  exact (FreeMonoid.sortWord_eq_of_perm hp).trans (sortWord_idPermWord n)

/-- Characterization of permutation words via length and duplicate-freeness: a word
`u : FreeMonoid (Fin n)` equals `permWord σ` for some `σ : Equiv.Perm (Fin n)` if and only if
`u.toList.length = n` and `u.toList.Nodup`. -/
theorem exists_eq_permWord_iff_length_and_nodup {n : ℕ} {u : FreeMonoid (Fin n)} :
    (∃ σ : Equiv.Perm (Fin n), u = permWord σ) ↔
      u.toList.length = n ∧ u.toList.Nodup := by
  refine ⟨?_, fun ⟨hlen, hnodup⟩ ↦ ?_⟩
  · rintro ⟨σ, rfl⟩; exact ⟨length_toList_permWord σ, nodup_toList_permWord σ⟩
  · let f : Fin n → Fin n := fun i ↦ u.toList[i.val]'(by omega)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      ext; exact (hnodup.getElem_inj_iff (i := i.val) (j := j.val)).mp hij
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, FreeMonoid.ext <| List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ ↦ ?_⟩
    rw [getElem_toList_permWord σ k hk₂]
    exact (Equiv.ofBijective_apply f _ ⟨k, by omega⟩).symm

/-- Characterization of permutation words via list permutation: `u : FreeMonoid (Fin n)` equals
`permWord σ` for some `σ : Equiv.Perm (Fin n)` if and only if `u.toList.Perm (List.finRange n)`. -/
theorem exists_eq_permWord_iff_perm {n : ℕ} {u : FreeMonoid (Fin n)} :
    (∃ σ : Equiv.Perm (Fin n), u = permWord σ) ↔ u.toList.Perm (List.finRange n) := by
  refine ⟨?_, fun hp ↦ exists_eq_permWord_iff_length_and_nodup.mpr ?_⟩
  · rintro ⟨σ, rfl⟩; exact perm_toList_permWord σ
  · exact ⟨hp.length_eq.trans (List.length_finRange), hp.nodup_iff.mpr (List.nodup_finRange n)⟩

/-- Characterization of permutation words via `FreeMonoid.sortWord`: `u : FreeMonoid (Fin n)`
equals `permWord σ` for some `σ : Equiv.Perm (Fin n)` if and only if
`FreeMonoid.sortWord u = idPermWord n`. -/
theorem exists_eq_permWord_iff_sortWord_eq {n : ℕ} {u : FreeMonoid (Fin n)} :
    (∃ σ : Equiv.Perm (Fin n), u = permWord σ) ↔ FreeMonoid.sortWord u = idPermWord n := by
  rw [exists_eq_permWord_iff_perm, ← toList_idPermWord, ← FreeMonoid.sortWord_eq_iff_perm,
    sortWord_idPermWord]

section DegLexPermWord

open scoped FreeMonoid.DegLex

/-- Under `FreeMonoid.DegLex`, `idPermWord n` is less than or equal to every permutation word
`permWord σ`. -/
theorem idPermWord_le_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : idPermWord n ≤ permWord σ := by
  simpa only [sortWord_permWord] using FreeMonoid.sortWord_le_self (permWord σ)

/-- Under `FreeMonoid.DegLex`, `idPermWord n < permWord σ` holds if and only if `σ ≠ 1`. -/
@[simp, grind =]
theorem idPermWord_lt_permWord_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    idPermWord n < permWord σ ↔ σ ≠ 1 := by
  calc idPermWord n < permWord σ
      ↔ FreeMonoid.sortWord (permWord σ) < permWord σ := by rw [sortWord_permWord]
    _ ↔ FreeMonoid.sortWord (permWord σ) ≠ permWord σ := FreeMonoid.sortWord_lt_self_iff
    _ ↔ idPermWord n ≠ permWord σ := by rw [sortWord_permWord]
    _ ↔ σ ≠ 1 := by rw [ne_eq, eq_comm, permWord_eq_idPermWord_iff]

end DegLexPermWord

/-- The standard cyclic permutation $\varsigma \in \mathrm{Sym}_n$ sending $k \mapsto k + 1$ for
$k + 1 < n$ and $n - 1 \mapsto 0$ (and acting as the identity for $n \leq 1$). -/
def cyclicPerm (n : ℕ) : Equiv.Perm (Fin n) := finRotate n

lemma cyclicPerm_def (n : ℕ) : cyclicPerm n = finRotate n := by rfl

/-- On indices `k` with `k + 1 < n`, `cyclicPerm n` increments `k` by `1`. -/
theorem cyclicPerm_apply_of_lt {n k : ℕ} (hk : k + 1 < n) :
    cyclicPerm n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  match n with
  | 0 => omega
  | m + 1 => rw [cyclicPerm_def]; exact finRotate_of_lt (Nat.lt_of_succ_lt_succ hk)

/-- On `Fin (n + 1)`, `cyclicPerm (n + 1)` sends `Fin.last n` to `0`. -/
@[simp, grind =] theorem cyclicPerm_apply_last (n : ℕ) : cyclicPerm (n + 1) (Fin.last n) = 0 :=
  finRotate_last

/-- For `[NeZero n]`, `cyclicPerm n` sends the last index `n - 1` to `0`. -/
theorem cyclicPerm_apply_pred (n : ℕ) [NeZero n] :
    cyclicPerm n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact finRotate_last'

/-- For `2 ≤ n`, the cyclic permutation `cyclicPerm n` is distinct from the identity `1`. -/
theorem cyclicPerm_ne_one {n : ℕ} (hn : 2 ≤ n) : cyclicPerm n ≠ 1 := by
  intro h
  have h0 : cyclicPerm n ⟨0, by omega⟩ = (1 : Equiv.Perm (Fin n)) ⟨0, by omega⟩ :=
    congr_fun (congr_arg DFunLike.coe h) ⟨0, by omega⟩
  rw [cyclicPerm_apply_of_lt (by omega), Equiv.Perm.one_apply] at h0
  have hval := congr_arg Fin.val h0
  simp at hval

/-- Decomposition $\mathbf{x}_\varepsilon = x_1 (x_2 \cdots x_n)$ for `[NeZero n]`. -/
theorem idPermWord_eq_genWord_zero_mul_tail (n : ℕ) [NeZero n] :
    idPermWord n = genWord 0 * FreeMonoid.ofList ((List.finRange n).drop 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  apply FreeMonoid.ext
  rw [toList_idPermWord, List.finRange_succ, FreeMonoid.toList_mul, toList_genWord,
    FreeMonoid.toList_ofList, List.drop_succ_cons, List.drop_zero, List.singleton_append]

/-- Decomposition $\mathbf{x}_\varsigma = (x_2 \cdots x_n) x_1$ for `[NeZero n]`. -/
theorem permWord_cyclicPerm_eq_tail_mul_genWord_zero (n : ℕ) [NeZero n] :
    permWord (cyclicPerm n) = FreeMonoid.ofList ((List.finRange n).drop 1) * genWord 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  apply FreeMonoid.ext
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_toList_permWord _ k hk₁]
  simp only [FreeMonoid.toList_mul, toList_genWord]
  by_cases hkm : k < m
  · rw [List.getElem_append_left (by simp [hkm]), List.getElem_drop, List.getElem_finRange]
    simpa [Nat.add_comm] using cyclicPerm_apply_of_lt (n := m + 1) (k := k) (by omega)
  · have hkeq : k = m := by simp at hk₁; omega
    subst hkeq
    have hlast : (⟨k, by simp at hk₁; omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hlast, cyclicPerm_apply_last, List.getElem_append_right (by simp)]
    simp

/-- Cyclic shift identity $x_1 \mathbf{x}_\varsigma = \mathbf{x}_\varepsilon x_1$ for `[NeZero n]`.
-/
theorem genWord_zero_mul_permWord_cyclicPerm (n : ℕ) [NeZero n] :
    genWord (0 : Fin n) * permWord (cyclicPerm n) = idPermWord n * genWord (0 : Fin n) := by
  rw [permWord_cyclicPerm_eq_tail_mul_genWord_zero, ← mul_assoc,
    ← idPermWord_eq_genWord_zero_mul_tail]

end Words

/-! ### 2. Homogeneous permutation monoids $S_n(H)$ and $S_n(\mathrm{Sym}_n)$ -/

section Monoids

/-- Homogeneous permutation defining relation $\mathbf{x}_\sigma = \mathbf{x}_\varepsilon$
($\sigma \in H$) on `FreeMonoid (Fin n)` associated with a subset `H : Set (Equiv.Perm (Fin n))`.
-/
def permRel {n : ℕ} (H : Set (Equiv.Perm (Fin n))) (u v : FreeMonoid (Fin n)) : Prop :=
  ∃ σ ∈ H, u = permWord σ ∧ v = idPermWord n

lemma permRel_def {n : ℕ} (H : Set (Equiv.Perm (Fin n))) (u v : FreeMonoid (Fin n)) :
    permRel H u v = (∃ σ ∈ H, u = permWord σ ∧ v = idPermWord n) := by rfl

@[simp, grind =] lemma permRel_iff {n : ℕ} {H : Set (Equiv.Perm (Fin n))}
    {u v : FreeMonoid (Fin n)} :
    permRel H u v ↔ ∃ σ ∈ H, u = permWord σ ∧ v = idPermWord n := by rfl

/-- The finitely presented monoid $S_n(H) = \langle x_1, \dots, x_n \mid \mathbf{x}_\sigma =
\mathbf{x}_\varepsilon,\ \sigma \in H \rangle$ defined by homogeneous permutation relations over
`H : Set (Equiv.Perm (Fin n))`. -/
abbrev PermMonoid {n : ℕ} (H : Set (Equiv.Perm (Fin n))) : Type := PresentedMonoid (permRel H)

/-- Homogeneous permutation relation $\mathbf{x}_\sigma = \mathbf{x}_\varepsilon$ for the full
symmetric group $\mathrm{Sym}_n$. -/
def symPermRel (n : ℕ) : FreeMonoid (Fin n) → FreeMonoid (Fin n) → Prop :=
  permRel (Set.univ : Set (Equiv.Perm (Fin n)))

lemma symPermRel_def (n : ℕ) : symPermRel n = permRel (Set.univ : Set (Equiv.Perm (Fin n))) := by
  rfl

@[simp, grind =] lemma symPermRel_iff {n : ℕ} {u v : FreeMonoid (Fin n)} :
    symPermRel n u v ↔ ∃ σ : Equiv.Perm (Fin n), u = permWord σ ∧ v = idPermWord n := by
  simp [symPermRel_def]

/-- The finitely presented monoid $S_n(\mathrm{Sym}_n)$ defined by permutation relations of
symmetric type. -/
abbrev SymPermMonoid (n : ℕ) : Type := PermMonoid (Set.univ : Set (Equiv.Perm (Fin n)))

/-- In `PermMonoid H`, every permutation word `permWord σ` with `σ ∈ H` projects to the same
element as `idPermWord n`. -/
theorem permMonoid_mk_permWord {n : ℕ} {H : Set (Equiv.Perm (Fin n))} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ H) :
    PresentedMonoid.mk (permRel H) (permWord σ) =
      PresentedMonoid.mk (permRel H) (idPermWord n) :=
  PresentedMonoid.mk_eq_mk_of_rel ⟨σ, hσ, rfl, rfl⟩

/-- In `SymPermMonoid n`, every permutation word `permWord σ` projects to the same element as
`idPermWord n`. -/
theorem symPermMonoid_mk_permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PresentedMonoid.mk (symPermRel n) (permWord σ) =
      PresentedMonoid.mk (symPermRel n) (idPermWord n) :=
  PresentedMonoid.mk_eq_mk_of_rel (symPermRel_iff.mpr ⟨σ, rfl, rfl⟩)

end Monoids

/-! ### 3. Initial relation set $S$ and candidate Gröbner–Shirshov basis $\widetilde{S}$ -/

noncomputable section BasisSets

open scoped FreeMonoid.DegLex

/-- Type-1 binomial $\mathbf{x}_\sigma - \mathbf{x}_\varepsilon$ in
`MonoidAlgebra k (FreeMonoid (Fin n))`. -/
def symType1Poly (k : Type*) [Ring k] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MonoidAlgebra k (FreeMonoid (Fin n)) :=
  MonoidAlgebra.single (permWord σ) 1 - MonoidAlgebra.single (idPermWord n) 1

lemma symType1Poly_def (k : Type*) [Ring k] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    symType1Poly k σ =
      MonoidAlgebra.single (permWord σ) 1 - MonoidAlgebra.single (idPermWord n) 1 := by rfl

@[simp, grind =] lemma symType1Poly_one (k : Type*) [Ring k] (n : ℕ) :
    symType1Poly k (1 : Equiv.Perm (Fin n)) = 0 := by simp [symType1Poly_def]

/-- Initial defining binomial set $S = \{\mathbf{x}_\sigma - \mathbf{x}_\varepsilon \mid
\sigma \in \mathrm{Sym}_n \setminus \{1\}\}$ in `MonoidAlgebra k (FreeMonoid (Fin n))`. -/
def symInitSet (k : Type*) [Ring k] (n : ℕ) : Set (MonoidAlgebra k (FreeMonoid (Fin n))) :=
  {p | ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ p = symType1Poly k σ}

lemma symInitSet_def (k : Type*) [Ring k] (n : ℕ) :
    symInitSet k n = {p | ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ p = symType1Poly k σ} := by rfl

@[simp, grind =] lemma mem_symInitSet_iff {k : Type*} [Ring k] {n : ℕ}
    {p : MonoidAlgebra k (FreeMonoid (Fin n))} :
    p ∈ symInitSet k n ↔ ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ p = symType1Poly k σ := by rfl

/-- Over any commutative ring `k`, `symInitSet k n` and
`MonoidAlgebra.presentedMonoidRelSet k (symPermRel n)` generate the exact same two-sided ideal,
since the omitted `σ = 1` binomial equals `0`. -/
theorem twoSidedIdeal_span_symInitSet_eq_presentedMonoidRelSet (k : Type*) [CommRing k] (n : ℕ) :
    TwoSidedIdeal.span (symInitSet k n) =
      TwoSidedIdeal.span (MonoidAlgebra.presentedMonoidRelSet k (symPermRel n)) := by
  apply le_antisymm
  · refine TwoSidedIdeal.span_le.mpr ?_
    rintro _ ⟨σ, _, rfl⟩
    exact TwoSidedIdeal.subset_span
      (MonoidAlgebra.single_sub_single_mem_presentedMonoidRelSet k
        (symPermRel_iff.mpr ⟨σ, rfl, rfl⟩))
  · refine TwoSidedIdeal.span_le.mpr ?_
    intro p hp
    rcases MonoidAlgebra.mem_presentedMonoidRelSet_iff.mp hp with ⟨u, v, hrel, rfl⟩
    rcases symPermRel_iff.mp hrel with ⟨σ, rfl, rfl⟩
    by_cases hσ : σ = 1
    · subst hσ; rw [permWord_one, sub_self]; exact TwoSidedIdeal.zero_mem _
    · exact TwoSidedIdeal.subset_span ⟨σ, hσ, rfl⟩

/-- Type-1 family $\{\mathbf{x}_\sigma - \mathbf{x}_\varepsilon \mid \sigma \neq 1\}$ in
$\widetilde{S}$, coinciding with `symInitSet k n`. -/
def symType1Set (k : Type*) [Ring k] (n : ℕ) : Set (MonoidAlgebra k (FreeMonoid (Fin n))) :=
  symInitSet k n

lemma symType1Set_def (k : Type*) [Ring k] (n : ℕ) : symType1Set k n = symInitSet k n := by rfl

@[simp, grind =] lemma mem_symType1Set_iff {k : Type*} [Ring k] {n : ℕ}
    {p : MonoidAlgebra k (FreeMonoid (Fin n))} :
    p ∈ symType1Set k n ↔ ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ p = symType1Poly k σ := by rfl

/-- Type-2 binomial $x_i \mathbf{x}_\varepsilon - \mathbf{x}_\varepsilon x_i$ in
`MonoidAlgebra k (FreeMonoid (Fin n))`. -/
def symType2Poly (k : Type*) [Ring k] {n : ℕ} (i : Fin n) :
    MonoidAlgebra k (FreeMonoid (Fin n)) :=
  MonoidAlgebra.single (genWord i * idPermWord n) 1 -
    MonoidAlgebra.single (idPermWord n * genWord i) 1

lemma symType2Poly_def (k : Type*) [Ring k] {n : ℕ} (i : Fin n) :
    symType2Poly k i = MonoidAlgebra.single (genWord i * idPermWord n) 1 -
      MonoidAlgebra.single (idPermWord n * genWord i) 1 := by rfl

/-- Type-2 family $\{x_i \mathbf{x}_\varepsilon - \mathbf{x}_\varepsilon x_i \mid i \neq 0\}$ in
$\widetilde{S}$. -/
def symType2Set (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    Set (MonoidAlgebra k (FreeMonoid (Fin n))) :=
  {p | ∃ i : Fin n, i ≠ 0 ∧ p = symType2Poly k i}

lemma symType2Set_def (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symType2Set k n = {p | ∃ i : Fin n, i ≠ 0 ∧ p = symType2Poly k i} := by rfl

@[simp, grind =] lemma mem_symType2Set_iff {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {p : MonoidAlgebra k (FreeMonoid (Fin n))} :
    p ∈ symType2Set k n ↔ ∃ i : Fin n, i ≠ 0 ∧ p = symType2Poly k i := by rfl

/-- Type-3 binomial $x_i x_1^m \mathbf{x}_\varepsilon - x_1^m \mathbf{x}_\varepsilon x_i$ in
`MonoidAlgebra k (FreeMonoid (Fin n))`. -/
def symType3Poly (k : Type*) [Ring k] {n : ℕ} [NeZero n] (i : Fin n) (m : ℕ) :
    MonoidAlgebra k (FreeMonoid (Fin n)) :=
  MonoidAlgebra.single (genWord i * genWord 0 ^ m * idPermWord n) 1 -
    MonoidAlgebra.single (genWord 0 ^ m * idPermWord n * genWord i) 1

lemma symType3Poly_def (k : Type*) [Ring k] {n : ℕ} [NeZero n] (i : Fin n) (m : ℕ) :
    symType3Poly k i m = MonoidAlgebra.single (genWord i * genWord 0 ^ m * idPermWord n) 1 -
      MonoidAlgebra.single (genWord 0 ^ m * idPermWord n * genWord i) 1 := by rfl

/-- Type-3 family $\{x_i x_1^m \mathbf{x}_\varepsilon - x_1^m \mathbf{x}_\varepsilon x_i \mid
i \neq 0,\ 1 \leq m\}$ in $\widetilde{S}$. -/
def symType3Set (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    Set (MonoidAlgebra k (FreeMonoid (Fin n))) :=
  {p | ∃ i : Fin n, ∃ m : ℕ, i ≠ 0 ∧ 1 ≤ m ∧ p = symType3Poly k i m}

lemma symType3Set_def (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symType3Set k n = {p | ∃ i : Fin n, ∃ m : ℕ, i ≠ 0 ∧ 1 ≤ m ∧ p = symType3Poly k i m} := by rfl

@[simp, grind =] lemma mem_symType3Set_iff {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {p : MonoidAlgebra k (FreeMonoid (Fin n))} :
    p ∈ symType3Set k n ↔ ∃ i : Fin n, ∃ m : ℕ, i ≠ 0 ∧ 1 ≤ m ∧ p = symType3Poly k i m := by rfl

/-- Type-4 binomial $\mathbf{x}_\varepsilon u - \mathbf{x}_\varepsilon \underline{u}$ in
`MonoidAlgebra k (FreeMonoid (Fin n))`, where $\underline{u}$ is `FreeMonoid.sortWord u`. -/
def symType4Poly (k : Type*) [Ring k] (n : ℕ) (u : FreeMonoid (Fin n)) :
    MonoidAlgebra k (FreeMonoid (Fin n)) :=
  MonoidAlgebra.single (idPermWord n * u) 1 -
    MonoidAlgebra.single (idPermWord n * FreeMonoid.sortWord u) 1

lemma symType4Poly_def (k : Type*) [Ring k] (n : ℕ) (u : FreeMonoid (Fin n)) :
    symType4Poly k n u = MonoidAlgebra.single (idPermWord n * u) 1 -
      MonoidAlgebra.single (idPermWord n * FreeMonoid.sortWord u) 1 := by rfl

/-- Type-4 family $\{\mathbf{x}_\varepsilon u - \mathbf{x}_\varepsilon \underline{u} \mid
2 \leq |u|,\ \forall a \in u,\, a \neq 0,\ \underline{u} < u\}$ in $\widetilde{S}$. -/
def symType4Set (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    Set (MonoidAlgebra k (FreeMonoid (Fin n))) :=
  {p | ∃ u : FreeMonoid (Fin n), 2 ≤ u.toList.length ∧ (∀ a ∈ u.toList, a ≠ 0) ∧
    FreeMonoid.sortWord u < u ∧ p = symType4Poly k n u}

lemma symType4Set_def (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symType4Set k n = {p | ∃ u : FreeMonoid (Fin n), 2 ≤ u.toList.length ∧
      (∀ a ∈ u.toList, a ≠ 0) ∧ FreeMonoid.sortWord u < u ∧ p = symType4Poly k n u} := by rfl

@[simp, grind =] lemma mem_symType4Set_iff {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {p : MonoidAlgebra k (FreeMonoid (Fin n))} : p ∈ symType4Set k n ↔ ∃ u : FreeMonoid (Fin n),
      2 ≤ u.toList.length ∧ (∀ a ∈ u.toList, a ≠ 0) ∧ FreeMonoid.sortWord u < u ∧
        p = symType4Poly k n u := by rfl

/-- Membership helper for `symType4Set`: `FreeMonoid.sortWord u < u` implies `2 ≤ |u|`. -/
theorem symType4Poly_mem_symType4Set {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {u : FreeMonoid (Fin n)} (hu_ne : ∀ a ∈ u.toList, a ≠ 0) (hu_lt : FreeMonoid.sortWord u < u) :
    symType4Poly k n u ∈ symType4Set k n :=
  ⟨u, FreeMonoid.two_le_length_of_sortWord_lt_self hu_lt, hu_ne, hu_lt, rfl⟩

/-- Type-5 binomial $\mathbf{x}_\varepsilon u x_1 - x_1 \mathbf{x}_\varepsilon u$ in
`MonoidAlgebra k (FreeMonoid (Fin n))`. -/
def symType5Poly (k : Type*) [Ring k] (n : ℕ) [NeZero n] (u : FreeMonoid (Fin n)) :
    MonoidAlgebra k (FreeMonoid (Fin n)) :=
  MonoidAlgebra.single (idPermWord n * u * genWord 0) 1 -
    MonoidAlgebra.single (genWord 0 * idPermWord n * u) 1

lemma symType5Poly_def (k : Type*) [Ring k] (n : ℕ) [NeZero n] (u : FreeMonoid (Fin n)) :
    symType5Poly k n u = MonoidAlgebra.single (idPermWord n * u * genWord 0) 1 -
      MonoidAlgebra.single (genWord 0 * idPermWord n * u) 1 := by rfl

/-- Type-5 family $\{\mathbf{x}_\varepsilon u x_1 - x_1 \mathbf{x}_\varepsilon u \mid
1 \leq |u|,\ \forall a \in u,\, a \neq 0\}$ in $\widetilde{S}$. -/
def symType5Set (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    Set (MonoidAlgebra k (FreeMonoid (Fin n))) :=
  {p | ∃ u : FreeMonoid (Fin n), 1 ≤ u.toList.length ∧ (∀ a ∈ u.toList, a ≠ 0) ∧
    p = symType5Poly k n u}

lemma symType5Set_def (k : Type*) [Ring k] (n : ℕ) [NeZero n] : symType5Set k n =
    {p | ∃ u : FreeMonoid (Fin n), 1 ≤ u.toList.length ∧ (∀ a ∈ u.toList, a ≠ 0) ∧
      p = symType5Poly k n u} := by rfl

@[simp, grind =] lemma mem_symType5Set_iff {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {p : MonoidAlgebra k (FreeMonoid (Fin n))} : p ∈ symType5Set k n ↔
      ∃ u : FreeMonoid (Fin n), 1 ≤ u.toList.length ∧ (∀ a ∈ u.toList, a ≠ 0) ∧
        p = symType5Poly k n u := by rfl

/-- The candidate Gröbner–Shirshov basis $\widetilde{S} = S_1 \cup S_2 \cup S_3 \cup S_4 \cup S_5$
in `MonoidAlgebra k (FreeMonoid (Fin n))`. -/
def symGSBasis (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    Set (MonoidAlgebra k (FreeMonoid (Fin n))) :=
  symType1Set k n ∪ symType2Set k n ∪ symType3Set k n ∪ symType4Set k n ∪ symType5Set k n

lemma symGSBasis_def (k : Type*) [Ring k] (n : ℕ) [NeZero n] : symGSBasis k n =
    symType1Set k n ∪ symType2Set k n ∪ symType3Set k n ∪ symType4Set k n ∪ symType5Set k n := by
  rfl

/-- The initial defining binomial set `symInitSet k n` is contained in `symGSBasis k n`. -/
theorem symInitSet_subset_symGSBasis (k : Type*) [Ring k] (n : ℕ) [NeZero n] :
    symInitSet k n ⊆ symGSBasis k n := fun _ hp ↦ Or.inl (Or.inl (Or.inl (Or.inl hp)))

@[grind =] lemma mem_symGSBasis_iff {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {p : MonoidAlgebra k (FreeMonoid (Fin n))} : p ∈ symGSBasis k n ↔
      p ∈ symType1Set k n ∨ p ∈ symType2Set k n ∨ p ∈ symType3Set k n ∨
        p ∈ symType4Set k n ∨ p ∈ symType5Set k n := by
  simp only [symGSBasis_def, Set.mem_union, or_assoc]

/-- Direct membership of `symType1Poly k σ` in `symInitSet k n` when `σ ≠ 1`. -/
theorem symType1Poly_mem_symInitSet {k : Type*} [Ring k] {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ≠ 1) : symType1Poly k σ ∈ symInitSet k n := ⟨σ, hσ, rfl⟩

/-- Direct membership of `symType1Poly k σ` in `symGSBasis k n` when `σ ≠ 1`. -/
theorem symType1Poly_mem_symGSBasis {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) : symType1Poly k σ ∈ symGSBasis k n :=
  symInitSet_subset_symGSBasis k n (symType1Poly_mem_symInitSet hσ)

/-- Direct membership of `symType2Poly k i` in `symGSBasis k n` when `i ≠ 0`. -/
theorem symType2Poly_mem_symGSBasis {k : Type*} [Ring k] {n : ℕ} [NeZero n] {i : Fin n}
    (hi : i ≠ 0) : symType2Poly k i ∈ symGSBasis k n :=
  mem_symGSBasis_iff.mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩))

/-- Direct membership of `symType3Poly k i m` in `symGSBasis k n` when `i ≠ 0` and `1 ≤ m`. -/
theorem symType3Poly_mem_symGSBasis {k : Type*} [Ring k] {n : ℕ} [NeZero n] {i : Fin n}
    {m : ℕ} (hi : i ≠ 0) (hm : 1 ≤ m) : symType3Poly k i m ∈ symGSBasis k n :=
  mem_symGSBasis_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, m, hi, hm, rfl⟩)))

/-- Direct membership of `symType4Poly k n u` in `symGSBasis k n` when every letter of `u` is
nonzero and `FreeMonoid.sortWord u < u`. -/
theorem symType4Poly_mem_symGSBasis {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {u : FreeMonoid (Fin n)} (hu_ne : ∀ a ∈ u.toList, a ≠ 0) (hu_lt : FreeMonoid.sortWord u < u) :
    symType4Poly k n u ∈ symGSBasis k n :=
  mem_symGSBasis_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
    (symType4Poly_mem_symType4Set hu_ne hu_lt)))))

/-- Direct membership of `symType5Poly k n u` in `symGSBasis k n` when `1 ≤ u.toList.length` and
every letter of `u` is nonzero. -/
theorem symType5Poly_mem_symGSBasis {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {u : FreeMonoid (Fin n)} (hu_len : 1 ≤ u.toList.length) (hu_ne : ∀ a ∈ u.toList, a ≠ 0) :
    symType5Poly k n u ∈ symGSBasis k n :=
  mem_symGSBasis_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu_len, hu_ne, rfl⟩))))

/-! #### Degree-lexicographic word comparisons, monicity, and leading words -/

/-- Strict `DegLex` comparison for Type-2 binomials: $\mathbf{x}_\varepsilon x_i <
x_i \mathbf{x}_\varepsilon$ whenever `i ≠ 0`. -/
theorem idPermWord_mul_genWord_lt {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    idPermWord n * genWord i < genWord i * idPermWord n := by
  rw [FreeMonoid.DegLex.freeMonoid_lt_iff]
  refine Or.inr ⟨by simp, ?_⟩
  rw [idPermWord_eq_genWord_zero_mul_tail n]
  simp only [FreeMonoid.toList_mul, toList_genWord, List.cons_append]
  exact List.Lex.rel (Fin.pos_iff_ne_zero.mpr hi)

/-- Strict `DegLex` comparison for Type-3 binomials: $x_1^m \mathbf{x}_\varepsilon x_i <
x_i x_1^m \mathbf{x}_\varepsilon$ whenever `i ≠ 0`. -/
theorem genWord_zero_pow_mul_idPermWord_mul_genWord_lt {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0)
    (m : ℕ) :
    genWord 0 ^ m * idPermWord n * genWord i < genWord i * genWord 0 ^ m * idPermWord n := by
  cases m with
  | zero => simpa using idPermWord_mul_genWord_lt hi
  | succ m =>
    rw [FreeMonoid.DegLex.freeMonoid_lt_iff]
    refine Or.inr ⟨by simp [Nat.add_comm, Nat.add_left_comm], ?_⟩
    simp only [FreeMonoid.toList_mul, toList_genWord_pow, toList_genWord, List.replicate_succ,
      List.cons_append]
    exact List.Lex.rel (Fin.pos_iff_ne_zero.mpr hi)

/-- Strict `DegLex` comparison for Type-4 binomials: $\mathbf{x}_\varepsilon \underline{u} <
\mathbf{x}_\varepsilon u$ whenever `FreeMonoid.sortWord u < u`. -/
theorem idPermWord_mul_sortWord_lt {n : ℕ} {u : FreeMonoid (Fin n)}
    (hu : FreeMonoid.sortWord u < u) :
    idPermWord n * FreeMonoid.sortWord u < idPermWord n * u :=
  (FreeMonoid.DegLex.isMonomialOrder (Fin n)).mul_lt_mul_left (idPermWord n) hu

/-- Strict `DegLex` comparison for Type-5 words when `2 ≤ n`:
$x_1 \mathbf{x}_\varepsilon u < \mathbf{x}_\varepsilon u x_1$ for every `u : FreeMonoid (Fin n)`.
-/
theorem genWord_zero_mul_idPermWord_mul_lt_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u : FreeMonoid (Fin n)) :
    genWord 0 * idPermWord n * u < idPermWord n * u * genWord 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [FreeMonoid.DegLex.freeMonoid_lt_iff]
  refine Or.inr ⟨by simp; omega, ?_⟩
  have hfin : (idPermWord (m + 2)).toList =
      (0 : Fin (m + 2)) :: ⟨1, by omega⟩ :: (List.finRange (m + 2)).drop 2 := by
    rw [toList_idPermWord, List.finRange_succ, List.finRange_succ, List.map_cons,
      Fin.succ_zero_eq_one]
    rfl
  simp only [FreeMonoid.toList_mul, toList_genWord, hfin, List.cons_append, List.nil_append]
  exact List.Lex.cons (List.Lex.rel (show (0 : Fin (m + 2)) < ⟨1, by omega⟩ from Nat.zero_lt_one))

/-- Strict `DegLex` comparison for Type-5 binomials under the Type-5 word hypotheses: if
`1 ≤ u.toList.length` and every letter of `u` is nonzero, then `2 ≤ n` holds automatically and
$x_1 \mathbf{x}_\varepsilon u < \mathbf{x}_\varepsilon u x_1$. -/
theorem genWord_zero_mul_idPermWord_mul_lt {n : ℕ} [NeZero n] {u : FreeMonoid (Fin n)}
    (hu_len : 1 ≤ u.toList.length) (hu_ne : ∀ a ∈ u.toList, a ≠ 0) :
    genWord 0 * idPermWord n * u < idPermWord n * u * genWord 0 := by
  have hn : 2 ≤ n := by
    match hl : u.toList with
    | [] => simp [hl] at hu_len
    | a :: _ =>
      have ha0 : 0 < a.val := Fin.pos_iff_ne_zero.mpr (hu_ne a (by simp [hl]))
      have han : a.val < n := a.isLt
      omega
  exact genWord_zero_mul_idPermWord_mul_lt_of_two_le hn u

private lemma two_le_of_symType5Poly_ne_zero {k : Type*} [Ring k] {n : ℕ} [NeZero n]
    {u : FreeMonoid (Fin n)} (h : symType5Poly k n u ≠ 0) : 2 ≤ n := by
  by_contra! hn
  have hn1 : n = 1 := by have h0 : n ≠ 0 := NeZero.ne n; omega
  subst hn1
  apply h
  rw [symType5Poly_def, sub_eq_zero]
  congr 1
  exact FreeMonoid.ext (List.ext_getElem (by simp; omega) fun _ _ _ ↦ Subsingleton.elim _ _)

section MonicAndLeading

variable (k : Type*) [Ring k] [Nontrivial k]

/-- Over a nontrivial ring `k`, `symType1Poly k σ` is monic whenever `σ ≠ 1`. -/
theorem isMonicPoly_symType1Poly {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    (symType1Poly k σ).IsMonicPoly :=
  MonoidAlgebra.isMonicPoly_single_sub_of_lt (idPermWord_lt_permWord_iff.mpr hσ)

/-- Over a nontrivial ring `k`, `symType1Poly k σ` is nonzero whenever `σ ≠ 1`. -/
theorem symType1Poly_ne_zero {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    symType1Poly k σ ≠ 0 := (isMonicPoly_symType1Poly k hσ).ne_zero

@[simp, grind =] theorem leadingWord_symType1Poly {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : symType1Poly k σ ≠ 0) : (symType1Poly k σ).leadingWord h = permWord σ := by
  have hσ : σ ≠ 1 := by rintro rfl; exact h (symType1Poly_one k n)
  exact MonoidAlgebra.leadingWord_single_sub_single_of_lt (idPermWord_lt_permWord_iff.mpr hσ) h

/-- Over a nontrivial ring `k`, `symType2Poly k i` is monic whenever `i ≠ 0`. -/
theorem isMonicPoly_symType2Poly {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    (symType2Poly k i).IsMonicPoly :=
  MonoidAlgebra.isMonicPoly_single_sub_of_lt (idPermWord_mul_genWord_lt hi)

/-- Over a nontrivial ring `k`, `symType2Poly k i` is nonzero whenever `i ≠ 0`. -/
theorem symType2Poly_ne_zero {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    symType2Poly k i ≠ 0 := (isMonicPoly_symType2Poly k hi).ne_zero

@[simp, grind =] theorem leadingWord_symType2Poly {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0)
    (h : symType2Poly k i ≠ 0 := symType2Poly_ne_zero k hi) :
    (symType2Poly k i).leadingWord h = genWord i * idPermWord n :=
  MonoidAlgebra.leadingWord_single_sub_single_of_lt (idPermWord_mul_genWord_lt hi) h

/-- Over a nontrivial ring `k`, `symType3Poly k i m` is monic whenever `i ≠ 0`. -/
theorem isMonicPoly_symType3Poly {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) (m : ℕ) :
    (symType3Poly k i m).IsMonicPoly :=
  MonoidAlgebra.isMonicPoly_single_sub_of_lt
    (genWord_zero_pow_mul_idPermWord_mul_genWord_lt hi m)

/-- Over a nontrivial ring `k`, `symType3Poly k i m` is nonzero whenever `i ≠ 0`. -/
theorem symType3Poly_ne_zero {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) (m : ℕ) :
    symType3Poly k i m ≠ 0 := (isMonicPoly_symType3Poly k hi m).ne_zero

@[simp, grind =] theorem leadingWord_symType3Poly {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0)
    (m : ℕ) (h : symType3Poly k i m ≠ 0 := symType3Poly_ne_zero k hi m) :
    (symType3Poly k i m).leadingWord h = genWord i * genWord 0 ^ m * idPermWord n :=
  MonoidAlgebra.leadingWord_single_sub_single_of_lt
    (genWord_zero_pow_mul_idPermWord_mul_genWord_lt hi m) h

/-- Over a nontrivial ring `k`, `symType4Poly k n u` is monic whenever
`FreeMonoid.sortWord u < u`. -/
theorem isMonicPoly_symType4Poly {n : ℕ} {u : FreeMonoid (Fin n)} (hu : FreeMonoid.sortWord u < u) :
    (symType4Poly k n u).IsMonicPoly :=
  MonoidAlgebra.isMonicPoly_single_sub_of_lt (idPermWord_mul_sortWord_lt hu)

/-- Over a nontrivial ring `k`, `symType4Poly k n u` is nonzero whenever
`FreeMonoid.sortWord u < u`. -/
theorem symType4Poly_ne_zero {n : ℕ} {u : FreeMonoid (Fin n)} (hu : FreeMonoid.sortWord u < u) :
    symType4Poly k n u ≠ 0 := (isMonicPoly_symType4Poly k hu).ne_zero

@[simp, grind =] theorem leadingWord_symType4Poly {n : ℕ} {u : FreeMonoid (Fin n)}
    (h : symType4Poly k n u ≠ 0) : (symType4Poly k n u).leadingWord h = idPermWord n * u := by
  have hu : FreeMonoid.sortWord u < u :=
    FreeMonoid.sortWord_lt_self_iff.mpr fun heq ↦ h (by rw [symType4Poly_def, heq, sub_self])
  exact MonoidAlgebra.leadingWord_single_sub_single_of_lt (idPermWord_mul_sortWord_lt hu) h

/-- Over a nontrivial ring `k`, `symType5Poly k n u` is monic whenever `1 ≤ u.toList.length` and
every letter of `u` is nonzero. -/
theorem isMonicPoly_symType5Poly {n : ℕ} [NeZero n] {u : FreeMonoid (Fin n)}
    (hu_len : 1 ≤ u.toList.length) (hu_ne : ∀ a ∈ u.toList, a ≠ 0) :
    (symType5Poly k n u).IsMonicPoly :=
  MonoidAlgebra.isMonicPoly_single_sub_of_lt (genWord_zero_mul_idPermWord_mul_lt hu_len hu_ne)

/-- Over a nontrivial ring `k`, `symType5Poly k n u` is nonzero whenever `1 ≤ u.toList.length` and
every letter of `u` is nonzero. -/
theorem symType5Poly_ne_zero {n : ℕ} [NeZero n] {u : FreeMonoid (Fin n)}
    (hu_len : 1 ≤ u.toList.length) (hu_ne : ∀ a ∈ u.toList, a ≠ 0) :
    symType5Poly k n u ≠ 0 := (isMonicPoly_symType5Poly k hu_len hu_ne).ne_zero

@[simp, grind =] theorem leadingWord_symType5Poly {n : ℕ} [NeZero n] {u : FreeMonoid (Fin n)}
    (h : symType5Poly k n u ≠ 0) :
    (symType5Poly k n u).leadingWord h = idPermWord n * u * genWord 0 :=
  MonoidAlgebra.leadingWord_single_sub_single_of_lt
    (genWord_zero_mul_idPermWord_mul_lt_of_two_le (two_le_of_symType5Poly_ne_zero h) u) h

/-- Over a nontrivial ring `k`, the initial set `symInitSet k n` is a monic set. -/
theorem isMonicSet_symInitSet (n : ℕ) : MonoidAlgebra.IsMonicSet (symInitSet k n) := by
  rw [MonoidAlgebra.isMonicSet_iff]
  rintro _ ⟨σ, hσ, rfl⟩; exact isMonicPoly_symType1Poly k hσ

/-- Over a nontrivial ring `k`, the candidate Gröbner–Shirshov basis `symGSBasis k n` is a monic
set. -/
theorem isMonicSet_symGSBasis (n : ℕ) [NeZero n] : MonoidAlgebra.IsMonicSet (symGSBasis k n) := by
  rw [MonoidAlgebra.isMonicSet_iff]
  intro p hp
  rcases mem_symGSBasis_iff.mp hp with ⟨σ, hσ, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, m, hi, _, rfl⟩ |
    ⟨u, _, _, hu_lt, rfl⟩ | ⟨u, hu_len, hu_ne, rfl⟩
  · exact isMonicPoly_symType1Poly k hσ
  · exact isMonicPoly_symType2Poly k hi
  · exact isMonicPoly_symType3Poly k hi m
  · exact isMonicPoly_symType4Poly k hu_lt
  · exact isMonicPoly_symType5Poly k hu_len hu_ne

/-- Exact combinatorial characterization of the set of leading words of `symGSBasis k n` over any
nontrivial ring `k`. -/
theorem exists_eq_leadingWord_mem_symGSBasis_iff {n : ℕ} [NeZero n] {w : FreeMonoid (Fin n)} :
    (∃ s ∈ symGSBasis k n, ∃ hs : s ≠ 0, w = s.leadingWord hs) ↔
      (∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ w = permWord σ) ∨
      (∃ i : Fin n, i ≠ 0 ∧ w = genWord i * idPermWord n) ∨
      (∃ i : Fin n, ∃ m : ℕ, i ≠ 0 ∧ 1 ≤ m ∧ w = genWord i * genWord 0 ^ m * idPermWord n) ∨
      (∃ u : FreeMonoid (Fin n), 2 ≤ u.toList.length ∧ (∀ a ∈ u.toList, a ≠ 0) ∧
        FreeMonoid.sortWord u < u ∧ w = idPermWord n * u) ∨
      (∃ u : FreeMonoid (Fin n), 1 ≤ u.toList.length ∧ (∀ a ∈ u.toList, a ≠ 0) ∧
        w = idPermWord n * u * genWord 0) := by
  constructor
  · rintro ⟨s, hsS, hs, rfl⟩
    rcases mem_symGSBasis_iff.mp hsS with ⟨σ, hσ, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, m, hi, hm, rfl⟩ |
      ⟨u, hu_len, hu_ne, hu_lt, rfl⟩ | ⟨u, hu_len, hu_ne, rfl⟩
    · exact Or.inl ⟨σ, hσ, leadingWord_symType1Poly k hs⟩
    · exact Or.inr (Or.inl ⟨i, hi, leadingWord_symType2Poly k hi hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, m, hi, hm, leadingWord_symType3Poly k hi m hs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu_len, hu_ne, hu_lt,
        leadingWord_symType4Poly k hs⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu_len, hu_ne, leadingWord_symType5Poly k hs⟩)))
  · rintro (⟨σ, hσ, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, m, hi, hm, rfl⟩ |
      ⟨u, hu_len, hu_ne, hu_lt, rfl⟩ | ⟨u, hu_len, hu_ne, rfl⟩)
    · exact ⟨symType1Poly k σ, symType1Poly_mem_symGSBasis hσ,
        symType1Poly_ne_zero k hσ, (leadingWord_symType1Poly k _).symm⟩
    · exact ⟨symType2Poly k i, symType2Poly_mem_symGSBasis hi,
        symType2Poly_ne_zero k hi, (leadingWord_symType2Poly k hi _).symm⟩
    · exact ⟨symType3Poly k i m, symType3Poly_mem_symGSBasis hi hm,
        symType3Poly_ne_zero k hi m, (leadingWord_symType3Poly k hi m _).symm⟩
    · exact ⟨symType4Poly k n u, symType4Poly_mem_symGSBasis hu_ne hu_lt,
        symType4Poly_ne_zero k hu_lt, (leadingWord_symType4Poly k _).symm⟩
    · exact ⟨symType5Poly k n u, symType5Poly_mem_symGSBasis hu_len hu_ne,
        symType5Poly_ne_zero k hu_len hu_ne, (leadingWord_symType5Poly k _).symm⟩

end MonicAndLeading

end BasisSets

/-! ### 4. Normal-form word sets: permutation-free words and canonical permutation words -/

section NormalForms

/-- The set $X^* \setminus \bigcup_{\sigma \in \mathrm{Sym}_n} X^* \{\mathbf{x}_\sigma\} X^*$ of
words containing no permutation word `permWord σ` as a contiguous subword. -/
def permFreeWords (n : ℕ) : Set (FreeMonoid (Fin n)) :=
  Set.univ \ ⋃ σ : Equiv.Perm (Fin n), {w | ∃ a b : FreeMonoid (Fin n), w = a * permWord σ * b}

lemma permFreeWords_def (n : ℕ) : permFreeWords n =
    Set.univ \
      ⋃ σ : Equiv.Perm (Fin n), {w | ∃ a b : FreeMonoid (Fin n), w = a * permWord σ * b} := by rfl

@[simp, grind =] lemma mem_permFreeWords_iff {n : ℕ} {w : FreeMonoid (Fin n)} :
    w ∈ permFreeWords n ↔
      ∀ (σ : Equiv.Perm (Fin n)) (a b : FreeMonoid (Fin n)), w ≠ a * permWord σ * b := by
  simp [permFreeWords_def]

/-- Sorted tail power word $x_2^{m_2} \cdots x_n^{m_n}$ in `FreeMonoid (Fin n)` parameterized by
an exponent tuple `m : Fin n → ℕ` (ignoring `m 0`). -/
def tailPowWord {n : ℕ} (m : Fin n → ℕ) : FreeMonoid (Fin n) :=
  (((List.finRange n).drop 1).map (fun i ↦ genWord i ^ m i)).prod

lemma tailPowWord_def {n : ℕ} (m : Fin n → ℕ) :
    tailPowWord m = (((List.finRange n).drop 1).map (fun i ↦ genWord i ^ m i)).prod := by rfl

@[grind =] lemma toList_tailPowWord {n : ℕ} (m : Fin n → ℕ) :
    (tailPowWord m).toList =
      ((List.finRange n).drop 1).flatMap (fun i ↦ List.replicate (m i) i) := by
  rw [tailPowWord_def, FreeMonoid.toList_prod, List.map_map, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun i _ ↦ toList_genWord_pow i (m i)

private lemma mem_drop_one_finRange_iff {n : ℕ} [NeZero n] {i : Fin n} :
    i ∈ (List.finRange n).drop 1 ↔ i ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [List.finRange_succ, List.drop_succ_cons, List.drop_zero, List.mem_map]
  refine ⟨fun ⟨j, _, h⟩ ↦ h ▸ Fin.succ_ne_zero j, fun hi ↦ ?_⟩
  cases i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ j => exact ⟨j, List.mem_finRange j, rfl⟩

private lemma pairwise_le_flatMap_replicate {α : Type*} [Preorder α] (m : α → ℕ) :
    ∀ {l : List α}, List.Pairwise (· ≤ ·) l →
      List.Pairwise (· ≤ ·) (l.flatMap (fun i ↦ List.replicate (m i) i))
  | [], _ => List.Pairwise.nil
  | x :: xs, hl => by
    obtain ⟨hxs_head, hxs_pw⟩ := List.pairwise_cons.mp hl
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      pairwise_le_flatMap_replicate m hxs_pw, fun a ha b hb ↦ ?_⟩
    rcases List.mem_flatMap.mp hb with ⟨y, hy, hby⟩
    rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hby).2]
    exact hxs_head y hy

private lemma count_flatMap_replicate {α : Type*} [DecidableEq α] (m : α → ℕ) (i : α) :
    ∀ {l : List α}, l.Nodup →
      (l.flatMap (fun j ↦ List.replicate (m j) j)).count i = if i ∈ l then m i else 0
  | [], _ => by simp
  | x :: xs, hl => by
    obtain ⟨hx_notMem, hxs_nodup⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.count_append, List.count_replicate,
      count_flatMap_replicate m i hxs_nodup]
    by_cases hix : x = i
    · subst hix; simp [hx_notMem]
    · simp [hix, Ne.symm hix]

/-- Every letter appearing in `tailPowWord m` is distinct from `0 : Fin n`. -/
theorem ne_zero_of_mem_toList_tailPowWord {n : ℕ} [NeZero n] (m : Fin n → ℕ) :
    ∀ a ∈ (tailPowWord m).toList, a ≠ 0 := by
  intro a ha
  rcases List.mem_flatMap.mp (toList_tailPowWord m ▸ ha) with ⟨i, hi, hai⟩
  exact (List.mem_replicate.mp hai).2 ▸ mem_drop_one_finRange_iff.mp hi

/-- The underlying letter list of `tailPowWord m` is pairwise non-decreasing. -/
theorem pairwise_le_toList_tailPowWord {n : ℕ} (m : Fin n → ℕ) :
    List.Pairwise (· ≤ ·) (tailPowWord m).toList := by
  rw [toList_tailPowWord]
  exact pairwise_le_flatMap_replicate m (((List.pairwise_lt_finRange n).drop).imp le_of_lt)

/-- `tailPowWord m` is fixed by `FreeMonoid.sortWord`. -/
@[simp, grind =] theorem sortWord_tailPowWord {n : ℕ} (m : Fin n → ℕ) :
    FreeMonoid.sortWord (tailPowWord m) = tailPowWord m :=
  FreeMonoid.sortWord_eq_self_iff.mpr (pairwise_le_toList_tailPowWord m)

/-- Multiplicity of `i : Fin n` in `tailPowWord m`: `0` at `i = 0`, and `m i` for `i ≠ 0`. -/
@[simp, grind =] theorem count_toList_tailPowWord {n : ℕ} [NeZero n] (m : Fin n → ℕ) (i : Fin n) :
    (tailPowWord m).toList.count i = if i = 0 then 0 else m i := by
  rw [toList_tailPowWord, count_flatMap_replicate m i (List.nodup_finRange n).drop]
  by_cases hi : i = 0
  · subst hi
    have hnot : (0 : Fin n) ∉ (List.finRange n).drop 1 :=
      mt mem_drop_one_finRange_iff.mp (not_not.mpr rfl)
    simp only [hnot, ↓reduceIte]
  · have hmem : i ∈ (List.finRange n).drop 1 := mem_drop_one_finRange_iff.mpr hi
    simp only [hmem, hi, ↓reduceIte]

/-- Canonical normal-form word $x_1^{m_1} \mathbf{x}_\varepsilon x_2^{m_2} \cdots x_n^{m_n}$ in
`FreeMonoid (Fin n)` parameterized by `m : Fin n → ℕ`. -/
def canonicalPermWord {n : ℕ} [NeZero n] (m : Fin n → ℕ) : FreeMonoid (Fin n) :=
  genWord 0 ^ m 0 * idPermWord n * tailPowWord m

lemma canonicalPermWord_def {n : ℕ} [NeZero n] (m : Fin n → ℕ) :
    canonicalPermWord m = genWord 0 ^ m 0 * idPermWord n * tailPowWord m := by rfl

/-- In `canonicalPermWord m`, every generator `i : Fin n` occurs with multiplicity `m i + 1`. -/
@[simp, grind =] theorem count_toList_canonicalPermWord {n : ℕ} [NeZero n] (m : Fin n → ℕ)
    (i : Fin n) : (canonicalPermWord m).toList.count i = m i + 1 := by
  rw [canonicalPermWord_def, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.count_append,
    List.count_append, toList_genWord_pow, List.count_replicate, count_toList_idPermWord,
    count_toList_tailPowWord]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi, Ne.symm hi, Nat.add_comm]

/-- The parameterization `canonicalPermWord : (Fin n → ℕ) → FreeMonoid (Fin n)` is injective. -/
theorem canonicalPermWord_injective {n : ℕ} [NeZero n] :
    Function.Injective (@canonicalPermWord n _) := by
  intro m₁ m₂ h; ext i
  have hc := congr_arg (fun w : FreeMonoid (Fin n) ↦ w.toList.count i) h
  simp only [count_toList_canonicalPermWord] at hc
  omega

@[simp, grind =] lemma canonicalPermWord_inj {n : ℕ} [NeZero n] {m₁ m₂ : Fin n → ℕ} :
    canonicalPermWord m₁ = canonicalPermWord m₂ ↔ m₁ = m₂ :=
  canonicalPermWord_injective.eq_iff

/-- The set $\{x_1^{m_1} \mathbf{x}_\varepsilon x_2^{m_2} \cdots x_n^{m_n} \mid m_i \geq 0\}$ of
canonical normal-form words containing a permutation word. -/
def canonicalPermWords (n : ℕ) [NeZero n] : Set (FreeMonoid (Fin n)) :=
  {w | ∃ m : Fin n → ℕ, w = canonicalPermWord m}

lemma canonicalPermWords_def (n : ℕ) [NeZero n] :
    canonicalPermWords n = {w | ∃ m : Fin n → ℕ, w = canonicalPermWord m} := by rfl

@[simp, grind =] lemma mem_canonicalPermWords_iff {n : ℕ} [NeZero n] {w : FreeMonoid (Fin n)} :
    w ∈ canonicalPermWords n ↔ ∃ m : Fin n → ℕ, w = canonicalPermWord m := by rfl

/-- Every `canonicalPermWord m` contains `idPermWord n` as a factor and hence lies outside
`permFreeWords n`. -/
theorem canonicalPermWord_notMem_permFreeWords {n : ℕ} [NeZero n] (m : Fin n → ℕ) :
    canonicalPermWord m ∉ permFreeWords n := by
  rw [mem_permFreeWords_iff]; push Not
  exact ⟨1, genWord 0 ^ m 0, tailPowWord m, by simp [canonicalPermWord_def]⟩

/-- The two normal-form components `permFreeWords n` and `canonicalPermWords n` are disjoint. -/
theorem disjoint_permFreeWords_canonicalPermWords (n : ℕ) [NeZero n] :
    Disjoint (permFreeWords n) (canonicalPermWords n) := by
  rw [Set.disjoint_left]
  rintro _ hw ⟨m, rfl⟩
  exact canonicalPermWord_notMem_permFreeWords m hw

end NormalForms

end Papers.arxiv_1403_8076
end
