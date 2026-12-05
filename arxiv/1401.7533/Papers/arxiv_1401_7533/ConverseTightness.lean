module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Herzet, Angélique Drémeau, Charles
   Soussen, "Relaxed Recovery Conditions for OMP/OLS by Exploiting both Coherence and Decay",
   arXiv:1401.7533, https://arxiv.org/abs/1401.7533. Original paper copyright (c) 2014–2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1401_7533.EquiangularDictionary

/-!
# Boundary Horizon-1 Decay Vectors, Converse Tightness Theorems, and Relaxed-Regime Non-Vacuity

Constructs the boundary horizon-1 decay vectors `x^{(j)} : Fin (k + 1) → ℝ`, characterizes their
deterministic greedy prefix selection and `j`-th iteration tie-breaking ambiguity on
`equiangularDict k (1 / (2 * k - j))`, proves the two converse tightness parts of the noiseless
horizon-1 recovery characterization (worst-case necessity of `μ < 1 / k` across all `k`-sparse
signals and worst-case necessity of each individual horizon-1 decay inequality), and provides a
concrete joint non-vacuity witness in the relaxed coherence regime `1 / (2 * k - 1) < μ < 1 / k`.

## Main declarations

- `Papers.arxiv_1401_7533.IsBoundaryDecayVector`, `Papers.arxiv_1401_7533.boundaryDecayVec`,
  `Papers.arxiv_1401_7533.isBoundaryDecayVector_boundaryDecayVec`,
  `Papers.arxiv_1401_7533.boundaryDecayVector_greedy_selection`: boundary horizon-1 decay signals,
  explicit existence, and deterministic greedy selection up to iteration `j` with tie-breaking
  ambiguity at iteration `j`.
- `Papers.arxiv_1401_7533.oxx_converse_coherence_tight`,
  `Papers.arxiv_1401_7533.oxx_converse_decay_tight`: worst-case necessity of `μ < 1 / k` across
  all `k`-sparse signals and worst-case necessity of each horizon-1 decay inequality.
- `Papers.arxiv_1401_7533.exists_relaxed_horizon_witness_finFour`: concrete `4 × 4` unit-norm
  dictionary (`k = 3`, `μ = 1 / 4 > 1 / 5`) and `3`-sparse signal `![9, 3, 1, 0]` jointly satisfying
  all horizon-1 recovery hypotheses while violating `μ < 1 / (2 * k - 1)`.

## Source correspondence

Corresponds to `arXiv:1401.7533` (revised 2015-10-08;
`muvsdecay_final.tex`):
- `eq:thevampireslayer` (lines 2483–2492) and `lem:goodatomselecCN` / `eq:lemma5main`
  (lines 2496–2639): `IsBoundaryDecayVector`, `boundaryDecayVec`,
  `isBoundaryDecayVector_boundaryDecayVec`, `boundaryDecayVector_greedy_selection`.
- `th:mainresult2` converse parts (lines 760–782 and 2647–2764):
  `oxx_converse_coherence_tight`, `oxx_converse_decay_tight`.
-/

public section

namespace Papers.arxiv_1401_7533

open scoped InnerProductSpace Matrix

/-! ### Section 1: Boundary Horizon-1 Decay Vectors and Deterministic Greedy Prefix -/

section BoundaryDecayVectors

/-- Boundary horizon-1 decay vector predicate for 1-based transition index `j ∈ {1, ..., k - 1}`
(0-based transition at `j - 1`): strict horizon-1 decay holds for `i < j - 1`, equality holds at
`j - 1`, entries on `{j, ..., k - 1}` equal `1`, and the `(k + 1)`-st entry at `Fin.last k` is
`0`. -/
def IsBoundaryDecayVector (k j : ℕ) (μ : ℝ) (x : Fin (k + 1) → ℝ) : Prop :=
  2 ≤ k ∧ 1 ≤ j ∧ ∃ hjk : j ≤ k - 1,
    (∀ i : ℕ, (hi : i < j - 1) →
      x ⟨i, by omega⟩ > horizonDecayFactor μ k (i + 1) * x ⟨i + 1, by omega⟩) ∧
    x ⟨j - 1, by omega⟩ = horizonDecayFactor μ k j * x ⟨j, by omega⟩ ∧
    (∀ i : ℕ, j ≤ i → (hi : i < k) → x ⟨i, by omega⟩ = 1) ∧
    x (Fin.last k) = 0

theorem isBoundaryDecayVector_def (k j : ℕ) (μ : ℝ) (x : Fin (k + 1) → ℝ) :
    IsBoundaryDecayVector k j μ x =
      (2 ≤ k ∧ 1 ≤ j ∧ ∃ hjk : j ≤ k - 1,
        (∀ i : ℕ, (hi : i < j - 1) →
          x ⟨i, by omega⟩ > horizonDecayFactor μ k (i + 1) * x ⟨i + 1, by omega⟩) ∧
        x ⟨j - 1, by omega⟩ = horizonDecayFactor μ k j * x ⟨j, by omega⟩ ∧
        (∀ i : ℕ, j ≤ i → (hi : i < k) → x ⟨i, by omega⟩ = 1) ∧
        x (Fin.last k) = 0) := by rfl

private noncomputable def boundaryDecayAux (k j : ℕ) (μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => (horizonDecayFactor μ k (j - 1 - (r + 1) + 1) + 1) * boundaryDecayAux k j μ r

/-- Explicit canonical boundary horizon-1 decay signal `x^{(j)} : Fin (k + 1) → ℝ` with value `0`
at `Fin.last k`, `1` on `{j, ..., k - 1}`, `horizonDecayFactor μ k j` at `j - 1`, and strict
decay slack below `j - 1`. -/
noncomputable def boundaryDecayVec (k j : ℕ) (μ : ℝ) (a : Fin (k + 1)) : ℝ :=
  if a.1 = k then 0
  else if j ≤ a.1 then 1
  else if a.1 = j - 1 then horizonDecayFactor μ k j
  else boundaryDecayAux k j μ (j - 1 - a.1) * horizonDecayFactor μ k j

private lemma boundaryCoherence_bounds {k j : ℕ} (hk : 2 ≤ k) (hjk : j ≤ k - 1) :
    let μ : ℝ := 1 / (2 * (k : ℝ) - (j : ℝ))
    (j : ℝ) ≤ (k : ℝ) - 1 ∧ 0 < 2 * (k : ℝ) - (j : ℝ) ∧ 0 ≤ μ ∧ μ < 1 / (k : ℝ) := by
  have hj_le : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have h1 : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hjk
    rwa [Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k), Nat.cast_one] at h1
  have h2kj_pos : 0 < 2 * (k : ℝ) - (j : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  exact ⟨hj_le, h2kj_pos, by positivity, one_div_lt_one_div_of_lt hk_pos (by linarith)⟩

private lemma horizonDecayFactor_ge_one_of_boundary {k j i : ℕ} (hk : 2 ≤ k)
    (hjk : j ≤ k - 1) (hij : i ≤ j) :
    1 ≤ horizonDecayFactor (1 / (2 * (k : ℝ) - (j : ℝ))) k i ∧
      (i = j → horizonDecayFactor (1 / (2 * (k : ℝ) - (j : ℝ))) k i = 1) := by
  set μ : ℝ := 1 / (2 * (k : ℝ) - (j : ℝ))
  obtain ⟨hj_le, h2kj_pos, -, -⟩ := boundaryCoherence_bounds hk hjk
  have hi_le_j : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hμ_mul : μ * (2 * (k : ℝ) - (j : ℝ)) = 1 := one_div_mul_cancel h2kj_pos.ne'
  have h1i : 0 < 1 - (i : ℝ) * μ := by
    have hlt : (i : ℝ) < 2 * (k : ℝ) - (j : ℝ) := by linarith
    have hmul : (i : ℝ) * μ < 1 :=
      (mul_lt_mul_of_pos_right hlt (by positivity)).trans_eq (by rw [mul_comm, hμ_mul])
    linarith
  have hdiff : 2 * μ * ((k : ℝ) - (i : ℝ)) - (1 - (i : ℝ) * μ) = μ * ((j : ℝ) - (i : ℝ)) := by
    calc 2 * μ * ((k : ℝ) - (i : ℝ)) - (1 - (i : ℝ) * μ)
        = μ * (2 * (k : ℝ) - (j : ℝ)) - 1 + μ * ((j : ℝ) - (i : ℝ)) := by ring
      _ = μ * ((j : ℝ) - (i : ℝ)) := by rw [hμ_mul]; ring
  refine ⟨?_, fun hij_eq ↦ ?_⟩
  · rw [horizonDecayFactor_def, one_le_div h1i]
    linarith [mul_nonneg (show 0 ≤ μ by positivity) (sub_nonneg.mpr hi_le_j)]
  · subst hij_eq; rw [horizonDecayFactor_def, div_eq_one_iff_eq h1i.ne']; linarith

private lemma boundaryDecayAux_pos {k j : ℕ} {μ : ℝ}
    (hnonneg : ∀ i : ℕ, i ≤ j → 0 ≤ horizonDecayFactor μ k i) :
    ∀ r : ℕ, r ≤ j - 1 → 0 < boundaryDecayAux k j μ r
  | 0, _ => zero_lt_one
  | r + 1, hr => by
    simp only [boundaryDecayAux]
    exact mul_pos (by linarith [hnonneg (j - 1 - (r + 1) + 1) (by omega)])
      (boundaryDecayAux_pos hnonneg r (by omega))

/-- For `2 ≤ k`, `1 ≤ j ≤ k - 1`, and `μ = 1 / (2 * k - j)`, `boundaryDecayVec k j μ` satisfies
`IsBoundaryDecayVector k j μ`. -/
theorem isBoundaryDecayVector_boundaryDecayVec {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j ≤ k - 1) :
    IsBoundaryDecayVector k j (1 / (2 * (k : ℝ) - (j : ℝ)))
      (boundaryDecayVec k j (1 / (2 * (k : ℝ) - (j : ℝ)))) := by
  set μ : ℝ := 1 / (2 * (k : ℝ) - (j : ℝ))
  have hfac_ge1 : ∀ i : ℕ, i ≤ j → 1 ≤ horizonDecayFactor μ k i :=
    fun i hij ↦ (horizonDecayFactor_ge_one_of_boundary hk hjk hij).1
  have hfac_j : horizonDecayFactor μ k j = 1 :=
    (horizonDecayFactor_ge_one_of_boundary hk hjk le_rfl).2 rfl
  refine ⟨hk, hj1, hjk, fun i hi ↦ ?_, ?_, fun i hij hik ↦ ?_, by simp [boundaryDecayVec]⟩
  · have hlhs : boundaryDecayVec k j μ ⟨i, by omega⟩ =
        (horizonDecayFactor μ k (i + 1) + 1) *
          (boundaryDecayAux k j μ (j - 1 - (i + 1)) * horizonDecayFactor μ k j) := by
      simp only [boundaryDecayVec, show i ≠ k by omega, ↓reduceIte, show ¬ (j ≤ i) by omega,
        show i ≠ j - 1 by omega]
      rw [show j - 1 - i = (j - 1 - (i + 1)) + 1 by omega]
      simp only [boundaryDecayAux, show j - 1 - ((j - 1 - (i + 1)) + 1) = i by omega]; ring
    have hrhs_val : boundaryDecayVec k j μ ⟨i + 1, by omega⟩ =
        boundaryDecayAux k j μ (j - 1 - (i + 1)) * horizonDecayFactor μ k j := by
      by_cases hjm1 : i + 1 = j - 1
      · simp only [boundaryDecayVec, hjm1, show j - 1 ≠ k by omega, ↓reduceIte,
          show ¬ (j ≤ j - 1) by omega, tsub_self, boundaryDecayAux, one_mul]
      · simp only [boundaryDecayVec, show i + 1 ≠ k by omega, ↓reduceIte,
          show ¬ (j ≤ i + 1) by omega, hjm1]
    rw [hlhs, hrhs_val]
    have haux_pos : 0 < boundaryDecayAux k j μ (j - 1 - (i + 1)) :=
      boundaryDecayAux_pos (fun m hmj ↦ zero_le_one.trans (hfac_ge1 m hmj)) _ (by omega)
    linarith [show 0 < boundaryDecayAux k j μ (j - 1 - (i + 1)) * horizonDecayFactor μ k j by
      rw [hfac_j, mul_one]; exact haux_pos]
  · simp only [boundaryDecayVec, show j - 1 ≠ k by omega, ↓reduceIte, show ¬ (j ≤ j - 1) by omega,
      show j ≠ k by omega, le_rfl, mul_one]
  · simp only [boundaryDecayVec, show i ≠ k by omega, ↓reduceIte, hij]

private lemma boundaryDecayVector_pos_and_anti {k j : ℕ} {x : Fin (k + 1) → ℝ}
    (hx : IsBoundaryDecayVector k j (1 / (2 * (k : ℝ) - (j : ℝ))) x) :
    (∀ i : ℕ, (hi : i < k) → 1 ≤ x ⟨i, by omega⟩) ∧
    (∀ a b : Fin k, a ≤ b → x (firstKEnum k b) ≤ x (firstKEnum k a)) ∧
    (∀ a b : Fin (k + 1), a.1 < j - 1 → a.1 < b.1 → x b < x a) ∧
    (∀ a : Fin (k + 1), 0 ≤ x a) ∧
    IsSupportedOn x (firstKSupport k) ∧
    IsOrderedEnumeration x (firstKSupport k) (firstKEnum k) := by
  obtain ⟨hk, hj1, hjk, hgt, heq_j, hon_one, hlast⟩ := hx
  set μ : ℝ := 1 / (2 * (k : ℝ) - (j : ℝ))
  have hfac_ge1 : ∀ m : ℕ, m ≤ j → 1 ≤ horizonDecayFactor μ k m :=
    fun m hmj ↦ (horizonDecayFactor_ge_one_of_boundary hk hjk hmj).1
  have hfac_j : horizonDecayFactor μ k j = 1 :=
    (horizonDecayFactor_ge_one_of_boundary hk hjk le_rfl).2 rfl
  have hge1 : ∀ r : ℕ, ∀ i : ℕ, (hi : i < k) → k - 1 - i = r → 1 ≤ x ⟨i, by omega⟩ := by
    intro r; induction r with
    | zero =>
      intro i hi hr; obtain rfl : i = k - 1 := by omega
      rw [hon_one (k - 1) hjk (by omega)]
    | succ r ih =>
      intro i hi hr
      by_cases hij : j ≤ i
      · rw [hon_one i hij hi]
      · have hnext : 1 ≤ x ⟨i + 1, by omega⟩ := ih (i + 1) (by omega) (by omega)
        by_cases hjm1 : i = j - 1
        · subst hjm1
          rw [show (⟨j - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨j, by omega⟩ by ext; simp; omega]
            at hnext
          rwa [heq_j, hfac_j, one_mul]
        · nlinarith [hgt i (by omega), hfac_ge1 (i + 1) (by omega)]
  have hge1_all : ∀ i : ℕ, (hi : i < k) → 1 ≤ x ⟨i, by omega⟩ := fun i hi ↦ hge1 _ i hi rfl
  have hstep_adj : ∀ i : ℕ, (hi : i + 1 < k) →
      x ⟨i + 1, by omega⟩ ≤ x ⟨i, by omega⟩ := fun i hi ↦ by
    by_cases hij : j ≤ i
    · rw [hon_one i hij (by omega), hon_one (i + 1) (by omega) hi]
    · by_cases hjm1 : i = j - 1
      · subst hjm1
        rw [show (⟨j - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨j, by omega⟩ by ext; simp; omega,
          heq_j, hfac_j, one_mul]
      · nlinarith [hgt i (by omega), hge1_all (i + 1) hi, hfac_ge1 (i + 1) (by omega)]
  have hanti_nat : ∀ a b : ℕ, (ha : a < k) → (hb : b < k) → a ≤ b →
      x ⟨b, by omega⟩ ≤ x ⟨a, by omega⟩ := fun a b ha hb hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hstep_adj m hb).trans (ih (by omega))
  have hx_nonneg : ∀ a : Fin (k + 1), 0 ≤ x a := fun a ↦ by
    by_cases hak : a.1 < k
    · have ha_eq : x ⟨a.1, by omega⟩ = x a := congr_arg x (Fin.ext rfl)
      linarith [hge1_all a.1 hak]
    · rw [show a = Fin.last k by ext; simp; omega, hlast]
  have hsupp : IsSupportedOn x (firstKSupport k) := by
    rw [isSupportedOn_iff]; intro a; rw [mem_firstKSupport_iff]
    by_cases hak : a.1 < k
    · have ha_eq : x ⟨a.1, by omega⟩ = x a := congr_arg x (Fin.ext rfl)
      exact ⟨fun _ ↦ hak, fun _ ↦ by linarith [hge1_all a.1 hak]⟩
    · have ha_last : a = Fin.last k := by ext; simp; omega
      exact ⟨fun h ↦ (h (ha_last ▸ hlast)).elim, fun h ↦ (hak h).elim⟩
  have hord : IsOrderedEnumeration x (firstKSupport k) (firstKEnum k) := by
    rw [isOrderedEnumeration_iff]
    refine ⟨map_firstKEnum_univ k, fun a b hab ↦ ?_, fun a ↦ ?_⟩
    · rw [abs_of_nonneg (hx_nonneg _), abs_of_nonneg (hx_nonneg _)]
      exact hanti_nat a.1 b.1 a.2 b.2 hab
    · rw [← show x ⟨a.1, by omega⟩ = x (firstKEnum k a) from congr_arg x (Fin.ext rfl)]
      exact lt_of_lt_of_le zero_lt_one ((hge1_all a.1 a.2).trans (le_abs_self _))
  refine ⟨hge1_all, fun a b hab ↦ hanti_nat a.1 b.1 a.2 b.2 hab, fun a b ha hab ↦ ?_,
    hx_nonneg, hsupp, hord⟩
  have hstep_strict : x ⟨a.1 + 1, by omega⟩ < x a := by
    have h1 := hgt a.1 ha
    rw [show x ⟨a.1, by omega⟩ = x a from congr_arg x (Fin.ext rfl)] at h1
    nlinarith [hge1_all (a.1 + 1) (by omega), hfac_ge1 (a.1 + 1) (by omega)]
  by_cases hbk : b.1 < k
  · exact (show x ⟨b.1, by omega⟩ = x b from congr_arg x (Fin.ext rfl)) ▸
      (hanti_nat (a.1 + 1) b.1 (by omega) hbk (by omega)).trans_lt hstep_strict
  · rw [show b = Fin.last k by ext; simp; omega, hlast]
    have ha_eq : x ⟨a.1, by omega⟩ = x a := congr_arg x (Fin.ext rfl)
    linarith [hge1_all a.1 (by omega)]

private lemma card_mid_filter {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun a : Fin (k + 1) ↦ m ≤ a.1 ∧ a.1 < k).card = k - m := by
  have heq : (Finset.univ.filter fun a : Fin (k + 1) ↦ m ≤ a.1 ∧ a.1 < k) =
      prefixSupport k k \ prefixSupport k m := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      mem_prefixSupport_iff]
    omega
  have hsub : prefixSupport k m ⊆ prefixSupport k k := fun a ha ↦ by
    simp only [mem_prefixSupport_iff] at ha ⊢; omega
  rw [heq, Finset.card_sdiff_of_subset hsub, card_prefixSupport (by omega),
    card_prefixSupport (by omega)]

private lemma sum_compl_prefix_erase_eq_filter {k g : ℕ} (hg : g < k) {x : Fin (k + 1) → ℝ}
    (hlast : x (Fin.last k) = 0) :
    ∑ l ∈ (prefixSupport k g)ᶜ.erase ⟨g, by omega⟩, x l =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) ↦ g + 1 ≤ a.1 ∧ a.1 < k), x a := by
  let gFin : Fin (k + 1) := ⟨g, by omega⟩
  let Srem := Finset.univ.filter fun a : Fin (k + 1) ↦ g + 1 ≤ a.1 ∧ a.1 < k
  have hsub : Srem ⊆ (prefixSupport k g)ᶜ.erase gFin := fun a ha ↦ by
    simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [Finset.mem_erase, Finset.mem_compl, mem_prefixSupport_iff]
    exact ⟨fun h ↦ by have hv := congr_arg Fin.val h; dsimp [gFin] at hv; omega, by omega⟩
  refine (Finset.sum_subset hsub fun a ha haS ↦ ?_).symm
  rw [Finset.mem_erase, Finset.mem_compl, mem_prefixSupport_iff] at ha
  simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and] at haS
  have hne : a.1 ≠ g := fun hv ↦ ha.1 (Fin.ext hv)
  have ha_lt : a.1 < k + 1 := a.2
  rw [show a = Fin.last k from Fin.ext (by simp; omega), hlast]

private lemma sum_erase_swap {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) :
    ∑ l ∈ S.erase b, x l = (∑ l ∈ S.erase a, x l) + x a - x b := by
  linarith [Finset.add_sum_erase S x ha, Finset.add_sum_erase S x hb]

private lemma boundaryDecayVector_tail_and_gap (alg : OxxAlg) {k j : ℕ} (hjk : j ≤ k - 1)
    {x : Fin (k + 1) → ℝ} (hx : IsBoundaryDecayVector k j (1 / (2 * (k : ℝ) - (j : ℝ))) x) :
    let μ := 1 / (2 * (k : ℝ) - (j : ℝ))
    (∀ g : ℕ, (hg : g < j) →
      ∑ l ∈ (prefixSupport k g)ᶜ.erase ⟨g, by omega⟩, x l ≤
        ((k : ℝ) - (g : ℝ) - 1) * x ⟨g + 1, by omega⟩) ∧
    ∑ l ∈ (prefixSupport k (j - 1))ᶜ.erase ⟨j - 1, by omega⟩, x l =
      ((k : ℝ) - ((j - 1 : ℕ) : ℝ) - 1) * x ⟨j, by omega⟩ ∧
    ∀ g : ℕ, (hg : g < j) →
      (g + 1 < j →
        0 < (alphaG alg μ g - muG alg μ g) * x ⟨g, by omega⟩ -
          2 * muG alg μ g * ((k : ℝ) - (g : ℝ) - 1) * x ⟨g + 1, by omega⟩) ∧
      (g = j - 1 →
        (alphaG alg μ g - muG alg μ g) * x ⟨g, by omega⟩ -
          2 * muG alg μ g * ((k : ℝ) - (g : ℝ) - 1) * x ⟨g + 1, by omega⟩ = 0) := by
  obtain ⟨_, hanti, _, _, _, _⟩ := boundaryDecayVector_pos_and_anti hx
  obtain ⟨hk, hj1, _, hgt, heq_j, hon_one, hlast⟩ := hx
  set μ : ℝ := 1 / (2 * (k : ℝ) - (j : ℝ))
  obtain ⟨-, -, hμ0, hμ_lt_k⟩ := boundaryCoherence_bounds hk hjk
  refine ⟨fun g hg ↦ ?_, ?_, fun g hg ↦ ?_⟩
  · rw [sum_compl_prefix_erase_eq_filter (by omega) hlast]
    let Srem := Finset.univ.filter fun a : Fin (k + 1) ↦ g + 1 ≤ a.1 ∧ a.1 < k
    have hle_each : ∀ a ∈ Srem, x a ≤ x ⟨g + 1, by omega⟩ := fun a ha ↦ by
      simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact hanti ⟨g + 1, by omega⟩ ⟨a.1, ha.2⟩ ha.1
    calc ∑ a ∈ Srem, x a ≤ ∑ _a ∈ Srem, x ⟨g + 1, by omega⟩ := Finset.sum_le_sum hle_each
      _ = (Srem.card : ℝ) * x ⟨g + 1, by omega⟩ := by simp
      _ = ((k : ℝ) - (g : ℝ) - 1) * x ⟨g + 1, by omega⟩ := by
          rw [card_mid_filter (m := g + 1) (by omega), Nat.cast_sub (R := ℝ) (by omega : g + 1 ≤ k)]
          push_cast; ring
  · rw [sum_compl_prefix_erase_eq_filter (by omega) hlast]
    have hsub1 : j - 1 + 1 = j := by omega
    simp_rw [hsub1]
    let Srem := Finset.univ.filter fun a : Fin (k + 1) ↦ j ≤ a.1 ∧ a.1 < k
    have heq_one : ∀ a ∈ Srem, x a = 1 := fun a ha ↦ by
      simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact (congr_arg x (Fin.ext rfl : (⟨a.1, by omega⟩ : Fin (k + 1)) = a)).symm.trans
        (hon_one a.1 ha.1 ha.2)
    rw [Finset.sum_congr rfl heq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_mid_filter (m := j) (by omega), hon_one j le_rfl (by omega), mul_one,
      Nat.cast_sub (R := ℝ) (by omega : j ≤ k), Nat.cast_sub (R := ℝ) hj1]
    push_cast; ring
  · have hμ_g1 : μ < 1 / ((g : ℝ) + 1) :=
      hμ_lt_k.trans_le (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : g + 1 ≤ k)))
    have hdiff_pos : 0 < alphaG alg μ g - muG alg μ g := alphaG_sub_muG_pos alg hμ0 hμ_g1
    have hfac_id : 2 * muG alg μ g * ((k : ℝ) - (g : ℝ) - 1) =
        (alphaG alg μ g - muG alg μ g) * horizonDecayFactor μ k (g + 1) := by
      have h1 : muG alg μ g =
          (alphaG alg μ g - muG alg μ g) * (μ / (1 - ((g : ℝ) + 1) * μ)) := by
        rw [← muG_div_alphaG_sub_muG alg hμ0 hμ_g1, mul_div_cancel₀ _ hdiff_pos.ne']
      set d := alphaG alg μ g - muG alg μ g
      calc 2 * muG alg μ g * ((k : ℝ) - (g : ℝ) - 1)
          = 2 * (d * (μ / (1 - ((g : ℝ) + 1) * μ))) * ((k : ℝ) - (g : ℝ) - 1) := by rw [h1]
        _ = d * horizonDecayFactor μ k (g + 1) := by
            rw [horizonDecayFactor_def]; push_cast; simp only [div_eq_mul_inv]; ring
    refine ⟨fun hlt ↦ ?_, fun heq_g ↦ ?_⟩
    · calc 0 < (alphaG alg μ g - muG alg μ g) *
              (x ⟨g, by omega⟩ - horizonDecayFactor μ k (g + 1) * x ⟨g + 1, by omega⟩) :=
            mul_pos hdiff_pos (by linarith [hgt g (by omega)])
        _ = (alphaG alg μ g - muG alg μ g) * x ⟨g, by omega⟩ -
              2 * muG alg μ g * ((k : ℝ) - (g : ℝ) - 1) * x ⟨g + 1, by omega⟩ := by
            rw [hfac_id]; ring
    · subst heq_g
      calc (alphaG alg μ (j - 1) - muG alg μ (j - 1)) * x ⟨j - 1, by omega⟩ -
            2 * muG alg μ (j - 1) * ((k : ℝ) - ((j - 1 : ℕ) : ℝ) - 1) * x ⟨j - 1 + 1, by omega⟩
          = (alphaG alg μ (j - 1) - muG alg μ (j - 1)) *
              (x ⟨j - 1, by omega⟩ -
                horizonDecayFactor μ k (j - 1 + 1) * x ⟨j - 1 + 1, by omega⟩) := by
              rw [hfac_id]; ring
        _ = 0 := by
            rw [show (⟨j - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨j, by omega⟩ by ext; simp; omega,
              show j - 1 + 1 = j by omega, heq_j, sub_self, mul_zero]

/-- Support, ordering, and greedy-iteration behavior for any boundary decay vector `x^{(j)}` at
`μ = 1 / (2 * k - j)`: `x` is supported on `firstKSupport k`, ordered along `firstKEnum k`,
`Oxx` uniquely selects `⟨g, _⟩` for `g + 1 < j`, and at `g = j - 1` both `⟨j - 1, _⟩` and the
non-support atom `Fin.last k` are valid greedy choices. -/
theorem boundaryDecayVector_greedy_selection (alg : OxxAlg) {k j : ℕ} {x : Fin (k + 1) → ℝ}
    (hx : IsBoundaryDecayVector k j (1 / (2 * (k : ℝ) - (j : ℝ))) x) :
    let μ := 1 / (2 * (k : ℝ) - (j : ℝ))
    let A := equiangularDict k μ
    IsSupportedOn x (firstKSupport k) ∧
    IsOrderedEnumeration x (firstKSupport k) (firstKEnum k) ∧
    (∀ (g : ℕ) (hg : g < j),
      let Q := prefixSupport k g
      let gFin : Fin (k + 1) := ⟨g, by obtain ⟨_, _, hjk, _⟩ := hx; omega⟩
      0 ≤ ⟪oxxAtom alg A Q gFin, residual A Q (noiselessMeasurement A x)⟫_ℝ ∧
      IsOxxStep alg A (noiselessMeasurement A x) Q gFin ∧
      (g + 1 < j →
        ∀ l : Fin (k + 1), IsOxxStep alg A (noiselessMeasurement A x) Q l → l = gFin)) ∧
    IsOxxStep alg A (noiselessMeasurement A x) (prefixSupport k (j - 1)) (Fin.last k) := by
  obtain ⟨_, hanti, hstrict, hx_nonneg, hsupp, hord⟩ := boundaryDecayVector_pos_and_anti hx
  have hx_copy : IsBoundaryDecayVector k j (1 / (2 * (k : ℝ) - (j : ℝ))) x := hx
  obtain ⟨hk, hj1, hjk, _, _, _, hlast⟩ := hx_copy
  obtain ⟨htail_le, htail_eq_at_jm1, hkey_gap⟩ := boundaryDecayVector_tail_and_gap alg hjk hx
  set μ : ℝ := 1 / (2 * (k : ℝ) - (j : ℝ))
  set A := equiangularDict k μ
  obtain ⟨-, -, hμ0, hμ_lt_k⟩ := boundaryCoherence_bounds hk hjk
  have hmain_step : ∀ (g : ℕ) (hg : g < j),
      let Q := prefixSupport k g
      let gFin : Fin (k + 1) := ⟨g, by omega⟩
      0 ≤ ⟪oxxAtom alg A Q gFin, residual A Q (noiselessMeasurement A x)⟫_ℝ ∧
      IsOxxStep alg A (noiselessMeasurement A x) Q gFin ∧
      (g + 1 < j →
        ∀ l : Fin (k + 1), IsOxxStep alg A (noiselessMeasurement A x) Q l → l = gFin) := by
    intro g hg
    set Q := prefixSupport k g
    let gFin : Fin (k + 1) := ⟨g, by omega⟩
    have hg_notQ : gFin ∉ Q := by simp [Q, gFin]
    have hg_mul : (g : ℝ) * μ < 1 := by
      have hle : (g : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : g ≤ k)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      nlinarith [(lt_div_iff₀' hk_pos).mp hμ_lt_k]
    have hα_pos : 0 < alphaG alg μ g := alphaG_pos alg hμ0 hg_mul
    have hμg_nonneg : 0 ≤ muG alg μ g := muG_nonneg alg hμ0 hg_mul
    have hgap_nonneg : 0 ≤ (alphaG alg μ g - muG alg μ g) * x gFin -
        2 * muG alg μ g * ((k : ℝ) - (g : ℝ) - 1) * x ⟨g + 1, by omega⟩ := by
      by_cases hlt : g + 1 < j
      · exact ((hkey_gap g hg).1 hlt).le
      · exact ((hkey_gap g hg).2 (by omega)).ge
    have htail : ∑ l ∈ Qᶜ.erase gFin, x l ≤
        ((k : ℝ) - (g : ℝ) - 1) * x ⟨g + 1, by omega⟩ := htail_le g hg
    have hg_corr := corr_prefixSupport_equiangular alg (by omega) hμ0 hμ_lt_k.le x (by omega)
      hg_notQ
    have hg_nonneg : 0 ≤ ⟪oxxAtom alg A Q gFin, residual A Q (noiselessMeasurement A x)⟫_ℝ := by
      rw [hg_corr]
      nlinarith [mul_le_mul_of_nonneg_left htail hμg_nonneg, hx_nonneg gFin,
        Finset.sum_nonneg fun l (_ : l ∈ Qᶜ.erase gFin) ↦ hx_nonneg l]
    have hpair_id : ∀ i : Fin (k + 1), i ∉ Q →
        ⟪oxxAtom alg A Q gFin, residual A Q (noiselessMeasurement A x)⟫_ℝ -
          ⟪oxxAtom alg A Q i, residual A Q (noiselessMeasurement A x)⟫_ℝ =
          (alphaG alg μ g + muG alg μ g) * (x gFin - x i) ∧
        ⟪oxxAtom alg A Q gFin, residual A Q (noiselessMeasurement A x)⟫_ℝ +
          ⟪oxxAtom alg A Q i, residual A Q (noiselessMeasurement A x)⟫_ℝ =
          (alphaG alg μ g + muG alg μ g) * x i + (alphaG alg μ g - muG alg μ g) * x gFin -
            2 * muG alg μ g * ∑ l ∈ Qᶜ.erase gFin, x l := fun i hi ↦ by
      have hi_corr := corr_prefixSupport_equiangular alg (by omega) hμ0 hμ_lt_k.le x (by omega) hi
      have hsw := sum_erase_swap Qᶜ x (Finset.mem_compl.mpr hg_notQ) (Finset.mem_compl.mpr hi)
      exact ⟨by rw [hg_corr, hi_corr, hsw]; ring, by rw [hg_corr, hi_corr, hsw]; ring⟩
    have h2tail : 2 * muG alg μ g * ∑ l ∈ Qᶜ.erase gFin, x l ≤
        2 * muG alg μ g * ((k : ℝ) - (g : ℝ) - 1) * x ⟨g + 1, by omega⟩ := by
      linarith [mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * muG alg μ g by positivity)]
    have hstep_g : IsOxxStep alg A (noiselessMeasurement A x) Q gFin := by
      rw [isOxxStep_iff_oxxAtom]
      refine ⟨hg_notQ, fun i hi ↦ ?_⟩
      by_cases hne : i = gFin
      · subst hne; exact le_rfl
      · rw [abs_of_nonneg hg_nonneg]
        have hi_gt : g < i.1 := by
          simp only [Q, mem_prefixSupport_iff] at hi
          have hne_val : i.1 ≠ g := fun hv ↦ hne (Fin.ext hv); omega
        have hxi_le_xg : x i ≤ x gFin := by
          by_cases hik : i.1 < k
          · exact hanti ⟨g, by omega⟩ ⟨i.1, hik⟩ hi_gt.le
          · have hi_lt : i.1 < k + 1 := i.2
            rw [show i = Fin.last k from Fin.ext (by simp; omega), hlast]; exact hx_nonneg gFin
        obtain ⟨hf1, hf2⟩ := hpair_id i hi
        have hp1 : 0 ≤ (alphaG alg μ g + muG alg μ g) * (x gFin - x i) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr hxi_le_xg)
        have hxi_term : 0 ≤ (alphaG alg μ g + muG alg μ g) * x i :=
          mul_nonneg (by linarith) (hx_nonneg i)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨hg_nonneg, hstep_g, fun hlt l hl_step ↦ ?_⟩
    by_contra hne
    obtain ⟨hl_notQ, hl_max⟩ := (isOxxStep_iff_oxxAtom alg A _ Q l).mp hl_step
    have hle_back := hl_max gFin hg_notQ
    rw [abs_of_nonneg hg_nonneg] at hle_back
    have hl_gt : g < l.1 := by
      simp only [Q, mem_prefixSupport_iff] at hl_notQ
      have hne_val : l.1 ≠ g := fun hv ↦ hne (Fin.ext hv); omega
    have hxl_lt_xg : x l < x gFin := hstrict gFin l (by change g < j - 1; omega) hl_gt
    obtain ⟨hid1, hid2⟩ := hpair_id l hl_notQ
    have hf1_strict : 0 < (alphaG alg μ g + muG alg μ g) * (x gFin - x l) :=
      mul_pos (by linarith) (by linarith)
    have hgap_pos := (hkey_gap g hg).1 hlt
    have hxl_term : 0 ≤ (alphaG alg μ g + muG alg μ g) * x l :=
      mul_nonneg (by linarith) (hx_nonneg l)
    exact ((abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le hle_back).false
  refine ⟨hsupp, hord, hmain_step, ?_⟩
  set Q := prefixSupport k (j - 1)
  let jm1Fin : Fin (k + 1) := ⟨j - 1, by omega⟩
  have hlast_notQ : Fin.last k ∉ Q := by simp [Q]; omega
  have hjm1_notQ : jm1Fin ∉ Q := by simp [Q, jm1Fin]
  obtain ⟨_, hjm1_step, -⟩ := hmain_step (j - 1) (by omega)
  have hjm1_corr := corr_prefixSupport_equiangular alg (by omega) hμ0 hμ_lt_k.le x (by omega)
    hjm1_notQ
  have hlast_corr := corr_prefixSupport_equiangular alg (by omega) hμ0 hμ_lt_k.le x (by omega)
    hlast_notQ
  have hsw := sum_erase_swap Qᶜ x (Finset.mem_compl.mpr hjm1_notQ) (Finset.mem_compl.mpr hlast_notQ)
  have hsum_zero : ⟪oxxAtom alg A Q jm1Fin, residual A Q (noiselessMeasurement A x)⟫_ℝ +
      ⟪oxxAtom alg A Q (Fin.last k), residual A Q (noiselessMeasurement A x)⟫_ℝ = 0 := by
    rw [hjm1_corr, hlast_corr, hsw, hlast, htail_eq_at_jm1]
    have hgap0 := (hkey_gap (j - 1) (by omega)).2 rfl
    rw [show (⟨j - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨j, by omega⟩ by ext; simp; omega] at hgap0
    linarith
  have habs_eq : |⟪oxxAtom alg A Q (Fin.last k), residual A Q (noiselessMeasurement A x)⟫_ℝ| =
      |⟪oxxAtom alg A Q jm1Fin, residual A Q (noiselessMeasurement A x)⟫_ℝ| := by
    rw [show ⟪oxxAtom alg A Q (Fin.last k), residual A Q (noiselessMeasurement A x)⟫_ℝ =
      -⟪oxxAtom alg A Q jm1Fin, residual A Q (noiselessMeasurement A x)⟫_ℝ by
        linarith only [hsum_zero], abs_neg]
  rw [isOxxStep_iff_oxxAtom]
  exact ⟨hlast_notQ,
    fun i hi ↦ habs_eq ▸ ((isOxxStep_iff_oxxAtom alg A _ Q jm1Fin).mp hjm1_step).2 i hi⟩

end BoundaryDecayVectors

/-! ### Section 2: Converse Tightness Theorems and Relaxed-Regime Non-Vacuity -/

section ConverseTheorems

private lemma append_isOxxTrace_one (alg : OxxAlg) {n m : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {N : ℕ} {s₀ : ℕ → Finset n}
    (hs₀ : IsOxxTrace alg A y N s₀) {j₀ : n} (hj₀ : IsOxxStep alg A y (s₀ N) j₀) :
    ∃ s₁ : ℕ → Finset n,
      IsOxxTrace alg A y (N + 1) s₁ ∧ (∀ t ≤ N, s₁ t = s₀ t) ∧ s₁ (N + 1) = insert j₀ (s₀ N) := by
  obtain ⟨hs₀0, hs₀_step⟩ := (isOxxTrace_def alg A y N s₀).mp hs₀
  let s₁ : ℕ → Finset n := fun t ↦ if t = N + 1 then insert j₀ (s₀ N) else s₀ t
  refine ⟨s₁, (isOxxTrace_def alg A y (N + 1) s₁).mpr ⟨by simp [s₁, hs₀0], fun t ht ↦ ?_⟩,
    fun t ht ↦ by simp only [s₁, show t ≠ N + 1 by omega, ↓reduceIte], by simp [s₁]⟩
  by_cases htN : t < N
  · obtain ⟨j, hj, hnext⟩ := hs₀_step t htN
    exact ⟨j, by simp only [s₁, show t ≠ N + 1 by omega, ↓reduceIte]; exact hj,
      by simp only [s₁, show t ≠ N + 1 by omega, show t + 1 ≠ N + 1 by omega, ↓reduceIte, hnext]⟩
  · obtain rfl : t = N := by omega
    exact ⟨j₀, by simp only [s₁, show t ≠ t + 1 by omega, ↓reduceIte]; exact hj₀,
      by simp only [s₁, ↓reduceIte, show t ≠ t + 1 by omega]⟩

private lemma extend_isOxxTrace_from (alg : OxxAlg) {n m : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {N₁ N₂ : ℕ} (h12 : N₁ ≤ N₂)
    (hN₂ : N₂ ≤ Fintype.card n) {s₀ : ℕ → Finset n} (hs₀ : IsOxxTrace alg A y N₁ s₀) :
    ∃ s : ℕ → Finset n, IsOxxTrace alg A y N₂ s ∧ ∀ t ≤ N₁, s t = s₀ t := by
  induction h12 with
  | refl => exact ⟨s₀, hs₀, fun _ _ ↦ rfl⟩
  | @step M hN₁M ih =>
    obtain ⟨s₁, hs₁, hprefix⟩ := ih (Nat.le_of_succ_le hN₂)
    obtain ⟨j, hj⟩ := exists_isOxxStep alg A y (Q := s₁ M) (by rw [hs₁.card_eq le_rfl]; omega)
    obtain ⟨s, hs, hpre₁, -⟩ := append_isOxxTrace_one alg A y hs₁ hj
    have hle_M : N₁ ≤ M := hN₁M
    exact ⟨s, hs, fun t ht ↦ (hpre₁ t (ht.trans hle_M)).trans (hprefix t ht)⟩

private lemma extend_isOxxTrace_with_step (alg : OxxAlg) {n m : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m) {N₁ N₂ : ℕ} (h12 : N₁ + 1 ≤ N₂)
    (hN₂ : N₂ ≤ Fintype.card n) {s₀ : ℕ → Finset n} (hs₀ : IsOxxTrace alg A y N₁ s₀)
    {j₀ : n} (hj₀ : IsOxxStep alg A y (s₀ N₁) j₀) :
    ∃ s : ℕ → Finset n,
      IsOxxTrace alg A y N₂ s ∧ (∀ t ≤ N₁, s t = s₀ t) ∧ s (N₁ + 1) = insert j₀ (s₀ N₁) := by
  obtain ⟨s₁, hs₁, hpre₁, hlast₁⟩ := append_isOxxTrace_one alg A y hs₀ hj₀
  obtain ⟨s, hs, hpre₂⟩ := extend_isOxxTrace_from alg A y h12 hN₂ hs₁
  exact ⟨s, hs, fun t ht ↦ (hpre₂ t (by omega)).trans (hpre₁ t ht),
    (hpre₂ (N₁ + 1) le_rfl).trans hlast₁⟩

/-- Worst-case tightness of `μ < 1 / k`: for every `k ≥ 1`, there exists a unit-norm dictionary
`A ∈ ℝ^{(k+1)×(k+1)}` with `A.mutualCoherence = 1 / k` such that for every algorithm
`alg ∈ {.omp, .ols}` and every `k`-sparse signal `x` supported on `firstKSupport k`, there exists
a valid `k`-step `Oxx` trace selecting a wrong atom outside `firstKSupport k` (hence
`¬ OxxRecoversSupport alg A (noiselessMeasurement A x) (firstKSupport k)`). -/
theorem oxx_converse_coherence_tight {k : ℕ} (hk : 1 ≤ k) :
    ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
      IsUnitNormDictionary A ∧
      A.mutualCoherence = 1 / (k : ℝ) ∧
      ∀ (alg : OxxAlg) (x : Fin (k + 1) → ℝ),
        IsSupportedOn x (firstKSupport k) →
        (∃ s : ℕ → Finset (Fin (k + 1)),
          IsOxxTrace alg A (noiselessMeasurement A x) k s ∧
          ¬ (s k ⊆ firstKSupport k)) ∧
        ¬ OxxRecoversSupport alg A (noiselessMeasurement A x) (firstKSupport k) := by
  set μ : ℝ := 1 / (k : ℝ)
  set A := equiangularDict k μ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hμ0 : 0 ≤ μ := by positivity
  have hkmul : (k : ℝ) * μ = 1 := mul_one_div_cancel hk_pos.ne'
  refine ⟨A, isUnitNormDictionary_equiangularDict (by linarith) hkmul.le,
    mutualCoherence_equiangularDict hk hμ0 le_rfl, fun alg x hx ↦ ?_⟩
  have hex_fail : ∃ s : ℕ → Finset (Fin (k + 1)),
      IsOxxTrace alg A (noiselessMeasurement A x) k s ∧ ¬ (s k ⊆ firstKSupport k) := by
    obtain ⟨s₀, hs₀⟩ := exists_isOxxTrace alg A (noiselessMeasurement A x)
      (N := k - 1) (by rw [Fintype.card_fin]; omega)
    by_cases hsub : s₀ (k - 1) ⊆ firstKSupport k
    · set Q := s₀ (k - 1)
      have hQcard : Q.card = k - 1 := hs₀.card_eq le_rfl
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp <| by
        rw [Finset.card_sdiff_of_subset hsub, card_firstKSupport, hQcard]; omega
      have hi₀_mem_sdiff : i₀ ∈ firstKSupport k \ Q := hi₀_eq ▸ Finset.mem_singleton_self i₀
      obtain ⟨hi₀_in, hi₀_notQ⟩ := Finset.mem_sdiff.mp hi₀_mem_sdiff
      have hlast_notQ : Fin.last k ∉ Q := fun hmem ↦ last_notMem_firstKSupport k (hsub hmem)
      have hi₀_ne_last : i₀ ≠ Fin.last k := fun h ↦ last_notMem_firstKSupport k (h ▸ hi₀_in)
      have hres_eq : residual A Q (noiselessMeasurement A x) = x i₀ • projectedAtom A Q i₀ := by
        rw [residual_noiselessMeasurement_eq]
        refine Finset.sum_eq_single i₀ (fun b hb hbi₀ ↦ ?_)
          (fun h ↦ absurd (Finset.mem_compl.mpr hi₀_notQ) h)
        have hb_not_supp : b ∉ firstKSupport k := fun hbs ↦ hbi₀ <| by
          have : b ∈ firstKSupport k \ Q := Finset.mem_sdiff.mpr ⟨hbs, Finset.mem_compl.mp hb⟩
          rwa [hi₀_eq, Finset.mem_singleton] at this
        rw [hx.eq_zero_of_notMem hb_not_supp, zero_smul]
      have hcompl_cases : ∀ b : Fin (k + 1), b ∉ Q → b = i₀ ∨ b = Fin.last k := fun b hb ↦ by
        by_cases hbs : b ∈ firstKSupport k
        · left; have : b ∈ firstKSupport k \ Q := Finset.mem_sdiff.mpr ⟨hbs, hb⟩
          rwa [hi₀_eq, Finset.mem_singleton] at this
        · right; rw [mem_firstKSupport_iff] at hbs
          have hb_lt : b.1 < k + 1 := b.2; exact Fin.ext (by simp; omega)
      have hα_eq_μ : alphaG alg μ (k - 1) = muG alg μ (k - 1) := by
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
        rw [muG_eq_of_le_inv_succ alg hμ0 (by rw [hcast]), Nat.cast_sub (R := ℝ) hk, Nat.cast_one,
          show 1 - ((k : ℝ) - 1) * μ = μ by linarith, div_self (by positivity), one_mul]
      have hstep_last : IsOxxStep alg A (noiselessMeasurement A x) Q (Fin.last k) := by
        rw [isOxxStep_iff_oxxAtom]; refine ⟨hlast_notQ, fun b hb ↦ ?_⟩
        rcases hcompl_cases b hb with rfl | rfl
        · rw [hres_eq, inner_smul_right, inner_smul_right, abs_mul, abs_mul]
          have hself := equiangularDict_inner_oxxAtom_self alg hk hμ0 le_rfl hQcard.le hi₀_notQ
          have hcross := equiangularDict_inner_oxxAtom_ne alg hk hμ0 le_rfl hQcard.le
            hlast_notQ hi₀_notQ hi₀_ne_last.symm
          rw [hQcard] at hself hcross
          rw [hself, hcross, abs_neg, ← hα_eq_μ]
        · exact le_rfl
      obtain ⟨s, hs, -, hsk⟩ := extend_isOxxTrace_with_step alg A (noiselessMeasurement A x)
        (N₁ := k - 1) (N₂ := k) (by omega) (by rw [Fintype.card_fin]; omega) hs₀ hstep_last
      rw [Nat.sub_add_cancel hk] at hsk
      exact ⟨s, hs, fun hsub_k ↦
        last_notMem_firstKSupport k (hsub_k (hsk ▸ Finset.mem_insert_self _ _))⟩
    · obtain ⟨s, hs, hpre⟩ := extend_isOxxTrace_from alg A (noiselessMeasurement A x)
        (N₁ := k - 1) (N₂ := k) (by omega) (by rw [Fintype.card_fin]; omega) hs₀
      exact ⟨s, hs, fun hsub_k ↦ hsub <| by
        rw [← hpre (k - 1) le_rfl]; exact (hs.subset_of_le (by omega) le_rfl).trans hsub_k⟩
  refine ⟨hex_fail, fun hrec ↦ ?_⟩
  obtain ⟨s, hs, hnot_sub⟩ := hex_fail
  rw [oxxRecoversSupport_iff_forall_trace, card_firstKSupport] at hrec
  exact hnot_sub (hrec s hs).le

/-- Worst-case tightness of each horizon-1 decay inequality: for every `k ≥ 2` and every
`j ∈ {1, ..., k - 1}`, there exist a unit-norm dictionary `A ∈ ℝ^{(k+1)×(k+1)}` with
`A.mutualCoherence < 1 / k` and a `k`-sparse signal `x^{(j)}` supported on `firstKSupport k`
(ordered by `firstKEnum k`) such that every horizon-1 decay inequality holds strictly for
`i + 1 ≠ j`, becomes an equality at `i + 1 = j`, and for every `alg ∈ {.omp, .ols}` `Oxx`
deterministically selects `{0, ..., j - 2}` during the first `j - 1` steps and admits a valid
`j`-th step selecting the wrong atom `Fin.last k ∉ firstKSupport k` (hence
`¬ OxxRecoversSupport alg A (noiselessMeasurement A x) (firstKSupport k)`). -/
theorem oxx_converse_decay_tight {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    ∃ (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x : Fin (k + 1) → ℝ),
      IsUnitNormDictionary A ∧
      A.mutualCoherence < 1 / (k : ℝ) ∧
      IsSupportedOn x (firstKSupport k) ∧
      IsOrderedEnumeration x (firstKSupport k) (firstKEnum k) ∧
      (∀ i : Fin (k - 1), i.1 + 1 ≠ j →
        |x (firstKEnum k ⟨i.1, by omega⟩)| >
          horizonDecayFactor A.mutualCoherence k (i.1 + 1) *
            |x (firstKEnum k ⟨i.1 + 1, by omega⟩)|) ∧
      |x (firstKEnum k ⟨j - 1, by omega⟩)| =
        horizonDecayFactor A.mutualCoherence k j * |x (firstKEnum k ⟨j, by omega⟩)| ∧
      ∀ alg : OxxAlg,
        (∀ s : ℕ → Finset (Fin (k + 1)),
          IsOxxTrace alg A (noiselessMeasurement A x) (j - 1) s →
          s (j - 1) = prefixSupport k (j - 1)) ∧
        (∃ s : ℕ → Finset (Fin (k + 1)),
          IsOxxTrace alg A (noiselessMeasurement A x) k s ∧
          Fin.last k ∈ s j ∧
          ¬ OxxRecoversSupport alg A (noiselessMeasurement A x) (firstKSupport k)) := by
  set μ : ℝ := 1 / (2 * (k : ℝ) - (j : ℝ))
  set A := equiangularDict k μ
  set x := boundaryDecayVec k j μ
  obtain ⟨-, h2kj_pos, hμ0, hμ_lt_k⟩ := boundaryCoherence_bounds hk hjk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < μ := one_div_pos.mpr h2kj_pos
  have hkmul : (k : ℝ) * μ ≤ 1 := (le_div_iff₀' hk_pos).mp hμ_lt_k.le
  have hunit : IsUnitNormDictionary A := isUnitNormDictionary_equiangularDict (by linarith) hkmul
  have hcoh : A.mutualCoherence = μ := mutualCoherence_equiangularDict (by omega) hμ0 hμ_lt_k.le
  have hbx : IsBoundaryDecayVector k j μ x := isBoundaryDecayVector_boundaryDecayVec hk hj1 hjk
  obtain ⟨hge1, _, _, _, hsupp, hord⟩ := boundaryDecayVector_pos_and_anti hbx
  have hbx_copy : IsBoundaryDecayVector k j μ x := hbx
  obtain ⟨_, _, _, hgt_below, heq_at_j, hon_one, _⟩ := hbx_copy
  have hx_abs_eq : ∀ a : Fin k, |x (firstKEnum k a)| = x ⟨a.1, by omega⟩ := fun a ↦ by
    rw [show firstKEnum k a = ⟨a.1, by omega⟩ from Fin.ext rfl,
      abs_of_nonneg (by linarith [hge1 a.1 a.2])]
  refine ⟨A, x, hunit, by rwa [hcoh], hsupp, hord, ?_, ?_, fun alg ↦ ?_⟩
  · intro i hi_ne
    rw [hcoh, hx_abs_eq ⟨i.1, by omega⟩, hx_abs_eq ⟨i.1 + 1, by omega⟩]
    by_cases hlt : i.1 < j - 1
    · exact hgt_below i.1 hlt
    · have hi_lt : i.1 < k - 1 := i.2
      rw [hon_one i.1 (by omega) (by omega), hon_one (i.1 + 1) (by omega) (by omega), mul_one]
      have hfac_j : horizonDecayFactor μ k j = 1 :=
        (horizonDecayFactor_ge_one_of_boundary hk hjk le_rfl).2 rfl
      have hk_mul : (k : ℝ) * μ < 1 := (lt_div_iff₀' hk_pos).mp hμ_lt_k
      have hi1_le_k : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ k)
      have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
      have hj_lt_i1 : (j : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j < i.1 + 1)
      have hanti_fac : horizonDecayFactor μ k (i.1 + 1) < horizonDecayFactor μ k j := by
        rw [horizonDecayFactor_def, horizonDecayFactor_def,
          div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
        have hdiff : (2 * μ * ((k : ℝ) - (j : ℝ))) * (1 - ((i.1 + 1 : ℕ) : ℝ) * μ) -
            (2 * μ * ((k : ℝ) - ((i.1 + 1 : ℕ) : ℝ))) * (1 - (j : ℝ) * μ) =
            2 * μ * (((i.1 + 1 : ℕ) : ℝ) - (j : ℝ)) * (1 - (k : ℝ) * μ) := by ring
        have hp : 0 < 2 * μ * (((i.1 + 1 : ℕ) : ℝ) - (j : ℝ)) * (1 - (k : ℝ) * μ) :=
          mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
        linarith
      linarith
  · rw [hcoh, hx_abs_eq ⟨j - 1, by omega⟩, hx_abs_eq ⟨j, by omega⟩]; exact heq_at_j
  · obtain ⟨_, _, hstep_alg, hlast_step⟩ := boundaryDecayVector_greedy_selection alg hbx
    have hdet_prefix : ∀ s : ℕ → Finset (Fin (k + 1)),
        IsOxxTrace alg A (noiselessMeasurement A x) (j - 1) s →
        ∀ t ≤ j - 1, s t = prefixSupport k t := by
      intro s hs t ht
      obtain ⟨hs_zero, hs_steps⟩ := (isOxxTrace_def alg A _ (j - 1) s).mp hs
      induction t with
      | zero => simp [hs_zero]
      | succ t ih =>
        obtain ⟨l, hl_step, hnext⟩ := hs_steps t (Nat.lt_of_succ_le ht)
        have hprev : s t = prefixSupport k t := ih (Nat.le_of_succ_le ht)
        rw [hprev] at hl_step
        rw [hnext, hprev, (hstep_alg t (by omega)).2.2 (by omega) l hl_step,
          prefixSupport_succ (by omega)]
    refine ⟨fun s hs ↦ hdet_prefix s hs (j - 1) le_rfl, ?_⟩
    let s₀ : ℕ → Finset (Fin (k + 1)) := fun t ↦ prefixSupport k t
    have hs₀ : IsOxxTrace alg A (noiselessMeasurement A x) (j - 1) s₀ := by
      rw [isOxxTrace_def]
      exact ⟨prefixSupport_zero k, fun t ht ↦
        ⟨⟨t, by omega⟩, (hstep_alg t (by omega)).2.1, prefixSupport_succ (by omega)⟩⟩
    obtain ⟨s, hs, -, hsj⟩ := extend_isOxxTrace_with_step alg A (noiselessMeasurement A x)
      (N₁ := j - 1) (N₂ := k) (by omega) (by rw [Fintype.card_fin]; omega) hs₀ hlast_step
    rw [Nat.sub_add_cancel hj1] at hsj
    have hlast_in_sj : Fin.last k ∈ s j := hsj ▸ Finset.mem_insert_self _ _
    refine ⟨s, hs, hlast_in_sj, fun hrec ↦ ?_⟩
    rw [oxxRecoversSupport_iff_forall_trace, card_firstKSupport] at hrec
    have hlast_in_sk : Fin.last k ∈ s k := (hs.subset_of_le (by omega) le_rfl) hlast_in_sj
    exact last_notMem_firstKSupport k ((hrec s hs) ▸ hlast_in_sk)

/-- Concrete joint non-vacuity witness on `Fin 4` (`k = 3`): `A = equiangularDict 3 (1 / 4)` and
`x = ![9, 3, 1, 0]` jointly satisfy unit-norm columns, `A.mutualCoherence < 1 / 3`, exact `3`-sparse
support, nonincreasing positive ordering, and strict horizon-1 decay at every step while strictly
exceeding the classical uniform coherence threshold `1 / (2 * 3 - 1) = 1 / 5`. -/
theorem exists_relaxed_horizon_witness_finFour :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ),
      IsUnitNormDictionary A ∧
      1 / (2 * (3 : ℝ) - 1) < A.mutualCoherence ∧
      A.mutualCoherence < 1 / (3 : ℝ) ∧
      IsSupportedOn x (firstKSupport 3) ∧
      ¬ IsFlatOn x (firstKSupport 3) ∧
      IsOrderedEnumeration x (firstKSupport 3) (firstKEnum 3) ∧
      ∀ i : Fin 2,
        |x (firstKEnum 3 ⟨i.1, by omega⟩)| >
          horizonDecayFactor A.mutualCoherence 3 (i.1 + 1) *
            |x (firstKEnum 3 ⟨i.1 + 1, by omega⟩)| := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := equiangularDict 3 (1 / 4)
  let x : Fin 4 → ℝ := ![9, 3, 1, 0]
  have hunit : IsUnitNormDictionary A :=
    isUnitNormDictionary_equiangularDict (by norm_num) (by norm_num)
  have hcoh : A.mutualCoherence = 1 / 4 :=
    mutualCoherence_equiangularDict (by decide) (by norm_num) (by norm_num)
  refine ⟨A, x, hunit, by rw [hcoh]; norm_num, by rw [hcoh]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isSupportedOn_iff]; intro i; fin_cases i <;> simp [x, firstKSupport_def]
  · rw [isFlatOn_iff]; push Not
    exact ⟨0, by simp [firstKSupport_def], 1, by simp [firstKSupport_def], by norm_num [x]⟩
  · rw [isOrderedEnumeration_iff]
    refine ⟨map_firstKEnum_univ 3, fun a b hab ↦ ?_, fun a ↦ by fin_cases a <;> norm_num [x]⟩
    fin_cases a <;> fin_cases b <;>
      first | exact le_rfl | exact absurd hab (by decide) | norm_num [x]
  · intro i; rw [hcoh, horizonDecayFactor_def]; fin_cases i <;> norm_num [x]

end ConverseTheorems

end Papers.arxiv_1401_7533
