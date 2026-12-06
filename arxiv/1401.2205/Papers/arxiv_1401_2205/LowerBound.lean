module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Berthet, "Optimal Testing for
   Planted Satisfiability Problems", arXiv:1401.2205 (v3), https://arxiv.org/abs/1401.2205.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_2205.LikelihoodRatio

/-!
# Information-Theoretic Minimax Lower Bound in the Square-Root Regime

This module formalizes Section 2.2 of Quentin Berthet,
*Optimal Testing for Planted Satisfiability Problems* (`arXiv:1401.2205v3`, Theorem 2.4):

1. The event $F = \mathrm{disjointVarsSet}\,n\,m\,k \subseteq \mathcal{F}_{n,m}^k$ of formulas in
   which no variable appears in two different clauses.
2. Exact satisfying-assignment count
   $Z(\phi) = (2^k - 1)^m 2^{n - km} = \mathbb{E}_{\mathrm{unif}}[Z]$
   for every $\phi \in F$, implying
   $\mathbf{P}_{\mathrm{planted}}(\phi) = \mathbf{P}_{\mathrm{unif}}(\phi)$ on $F$ and
   $d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}}) \le
   \mathbf{P}_{\mathrm{unif}}(F^c)$.
3. The sequential birthday-type collision bound
   $\mathbf{P}_{\mathrm{unif}}(F^c) \le \frac{k^2 m^2}{2n}$.
4. The minimax lower bound (`minimax_lower_bound_sqrt_regime`): for $\nu \in (0, 1/2)$ and
   $m \le 2\sqrt{\nu n}/k$, every statistical test $\Psi : \mathcal{F}_{n,m}^k \to \mathrm{Bool}$
   has minimax risk $\mathrm{testRisk}(\Psi) \ge \frac{1}{2} - \nu$.

## Main declarations

* `Papers.«arxiv-1401.2205».OrderedKClause.varSet`,
  `Papers.«arxiv-1401.2205».disjointVarsSet`:
  variable support of an ordered $k$-clause and the disjoint-variable formula event $F$.
* `Papers.«arxiv-1401.2205».satCount_eq_of_mem_disjointVarsSet`,
  `Papers.«arxiv-1401.2205».satCount_cast_eq_expected_of_mem_disjointVarsSet`:
  exact count $Z(\phi) = (2^k - 1)^m 2^{n - km} = \mathbb{E}_{\mathrm{unif}}[Z]$ on $F$.
* `Papers.«arxiv-1401.2205».half_tvDist_unifDist_plantedDist_le_compl_disjointVarsSet`:
  total variation bound $d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}})
  \le \mathbf{P}_{\mathrm{unif}}(F^c)$.
* `Papers.«arxiv-1401.2205».unifDist_compl_disjointVarsSet_le`:
  birthday collision bound $\mathbf{P}_{\mathrm{unif}}(F^c) \le \frac{k^2 m^2}{2n}$.
* `Papers.«arxiv-1401.2205».minimax_lower_bound_sqrt_regime`:
  Theorem 2.4, $\inf_{\Psi} \mathrm{testRisk}(\Psi) \ge \frac{1}{2} - \nu$ for
  $m \le 2\sqrt{\nu n}/k$.

## Source correspondence

From `Ber14_arxiv_v3.tex` (`arXiv:1401.2205v3`):

* Section 2.2, Theorem 2.4 (lines 410–443):
  `OrderedKClause.varSet`, `disjointVarsSet`, `satCount_eq_of_mem_disjointVarsSet`,
  `satCount_cast_eq_expected_of_mem_disjointVarsSet`,
  `half_tvDist_unifDist_plantedDist_le_compl_disjointVarsSet`,
  `unifDist_compl_disjointVarsSet_le`, `minimax_lower_bound_sqrt_regime`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_1401_2205

/-! ### Disjoint-Variable Formulas and Exact Satisfying Assignment Count -/

section DisjointVariables

/-- Helper expressing `μ.real (s : Set α)` as a finite sum over `s : Finset α`. -/
private theorem sum_measureReal_singleton' {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    ∑ x ∈ s, μ.real {x} = μ.real (s : Set α) := by
  simp_rw [Measure.real_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _),
    ← MeasureTheory.sum_measure_singleton]

/-- The set of variable indices occurring in an ordered $k$-clause `c`. -/
def OrderedKClause.varSet {n k : ℕ} (c : OrderedKClause n k) : Finset (Fin n) :=
  Finset.univ.image fun j ↦ (c.1 j).var

/-- Definitional unfolding of `OrderedKClause.varSet`. -/
theorem OrderedKClause.varSet_def {n k : ℕ} (c : OrderedKClause n k) :
    c.varSet = Finset.univ.image fun j ↦ (c.1 j).var := rfl

/-- Every ordered $k$-clause contains exactly `k` distinct variables. -/
@[simp]
theorem OrderedKClause.card_varSet {n k : ℕ} (c : OrderedKClause n k) :
    c.varSet.card = k := by
  rw [varSet_def, Finset.card_image_of_injective _ c.2, Finset.card_univ, Fintype.card_fin]

/-- Event $F \subseteq \mathcal{F}_{n,m}^k$ of formulas whose $m$ clauses have pairwise disjoint
variable sets. -/
def disjointVarsSet (n m k : ℕ) : Set (KFormula n m k) :=
  {φ | Pairwise fun i₁ i₂ : Fin m ↦ Disjoint (φ i₁).varSet (φ i₂).varSet}

/-- Definitional unfolding of `disjointVarsSet`. -/
theorem disjointVarsSet_def (n m k : ℕ) :
    disjointVarsSet n m k =
      {φ | Pairwise fun i₁ i₂ : Fin m ↦ Disjoint (φ i₁).varSet (φ i₂).varSet} := rfl

/-- If `φ ∈ disjointVarsSet n m k`, then $k m \le n$. -/
theorem mul_le_of_mem_disjointVarsSet {n m k : ℕ} {φ : KFormula n m k}
    (hφ : φ ∈ disjointVarsSet n m k) :
    k * m ≤ n := by
  have hcard :
      (Finset.univ.biUnion fun i : Fin m ↦ (φ i).varSet).card = k * m := by
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hφ hne)]
    simp [mul_comm]
  have hle :
      (Finset.univ.biUnion fun i : Fin m ↦ (φ i).varSet).card ≤
        (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simpa [hcard] using hle

/-- Local satisfying assignments on the variable block of a single ordered $k$-clause `c`. -/
private abbrev SatLocalBlock {n k : ℕ} (c : OrderedKClause n k) : Type :=
  {f : c.varSet → Bool //
    ∃ j : Fin k,
      f ⟨(c.1 j).var, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ = (c.1 j).polarity}

private theorem block_apply_eq {n m k : ℕ} {φ : KFormula n m k}
    (p : ∀ i : Fin m, SatLocalBlock (φ i)) {i₁ i₂ : Fin m} (hi : i₁ = i₂)
    {v : Fin n} (h₁ : v ∈ (φ i₁).varSet) (h₂ : v ∈ (φ i₂).varSet) :
    (p i₁).1 ⟨v, h₁⟩ = (p i₂).1 ⟨v, h₂⟩ := by
  subst hi
  rfl

private theorem card_satLocalBlock {n k : ℕ} (c : OrderedKClause n k) :
    Fintype.card (SatLocalBlock c) = 2 ^ k - 1 := by
  let ev : Fin k ≃ c.varSet :=
    Equiv.ofBijective
      (fun j ↦ ⟨(c.1 j).var, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun j₁ j₂ h ↦ c.2 (congrArg Subtype.val h), fun v ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp v.2
        exact ⟨j, Subtype.ext hj⟩⟩
  let eb : SatLocalBlock c ≃ {g : Fin k → Bool // ∃ j : Fin k, g j = (c.1 j).polarity} :=
    { toFun := fun f ↦
        ⟨fun j ↦ f.1 (ev j), by
          obtain ⟨j, hj⟩ := f.2
          exact ⟨j, hj⟩⟩
      invFun := fun g ↦
        ⟨fun v ↦ g.1 (ev.symm v), by
          obtain ⟨j, hj⟩ := g.2
          refine ⟨j, ?_⟩
          have heq :
              (⟨(c.1 j).var, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : c.varSet) =
                ev j := Subtype.ext rfl
          dsimp only
          rw [heq, ev.symm_apply_apply]
          exact hj⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        funext v
        simp
      right_inv := fun g ↦ by
        apply Subtype.ext
        funext j
        simp }
  rw [Fintype.card_congr eb, Fintype.card_subtype]
  have hcomp :=
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k → Bool)))
      (p := fun g : Fin k → Bool ↦ ∃ j : Fin k, g j = (c.1 j).polarity)
  have hunsat :
      (Finset.univ.filter fun g : Fin k → Bool ↦
        ¬ ∃ j : Fin k, g j = (c.1 j).polarity).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨fun j ↦ !((c.1 j).polarity), ?_⟩
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, Finset.mem_singleton]
    refine ⟨fun hg ↦ funext fun j ↦ Bool.eq_not_of_ne (hg j), fun hg j ↦ ?_⟩
    rw [hg]
    simp
  rw [hunsat, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcomp
  omega

/-- Exact count of satisfying assignments for any formula $\phi \in F$ whose clauses have
pairwise disjoint variable sets: $Z(\phi) = (2^k - 1)^m 2^{n - km}$. -/
theorem satCount_eq_of_mem_disjointVarsSet {n m k : ℕ} {φ : KFormula n m k}
    (hφ : φ ∈ disjointVarsSet n m k) :
    φ.satCount = (2 ^ k - 1) ^ m * 2 ^ (n - k * m) := by
  classical
  let U : Finset (Fin n) := Finset.univ.biUnion fun i : Fin m ↦ (φ i).varSet
  let R : Finset (Fin n) := Finset.univ \ U
  have hUcard : U.card = k * m := by
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hφ hne)]
    simp [mul_comm]
  have hRcard : R.card = n - k * m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hUcard]
  have h_uniq :
      ∀ {v : Fin n} {i₁ i₂ : Fin m}, v ∈ (φ i₁).varSet → v ∈ (φ i₂).varSet → i₁ = i₂ := by
    intro v i₁ i₂ h1 h2
    by_contra hne
    exact Finset.disjoint_left.mp (hφ hne) h1 h2
  let e : φ.satSet ≃ (∀ i : Fin m, SatLocalBlock (φ i)) × (R → Bool) :=
    { toFun := fun x ↦
        (fun i ↦
          ⟨fun v ↦ x.1 v.1, by
            have hxi : (φ i).eval x.1 = true :=
              (KFormula.eval_eq_true_iff _ _).mp ((KFormula.mem_satSet_iff _ _).mp x.2) i
            obtain ⟨j, hj⟩ := (OrderedKClause.eval_eq_true_iff _ _).mp hxi
            rw [BooleanFunction.Literal.eval_def, beq_iff_eq] at hj
            exact ⟨j, by dsimp; exact hj⟩⟩,
          fun r ↦ x.1 r.1)
      invFun := fun p ↦
        ⟨fun v ↦
          if hv : ∃ i : Fin m, v ∈ (φ i).varSet then
            (p.1 hv.choose).1 ⟨v, hv.choose_spec⟩
          else
            p.2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simpa [U] using hv⟩⟩,
          by
            rw [KFormula.mem_satSet_iff, KFormula.eval_eq_true_iff]
            intro i
            rw [OrderedKClause.eval_eq_true_iff]
            obtain ⟨j, hj⟩ := (p.1 i).2
            refine ⟨j, ?_⟩
            have hmem : ((φ i).1 j).var ∈ (φ i).varSet :=
              Finset.mem_image_of_mem _ (Finset.mem_univ j)
            have hv : ∃ i' : Fin m, ((φ i).1 j).var ∈ (φ i').varSet := ⟨i, hmem⟩
            have hch : hv.choose = i := h_uniq hv.choose_spec hmem
            rw [BooleanFunction.Literal.eval_def, beq_iff_eq]
            simp only [dite_eq_left hv]
            rw [block_apply_eq p.1 hch hv.choose_spec hmem, hj]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        funext v
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        ext i v
        · dsimp only
          have hv : ∃ i' : Fin m, v.1 ∈ (φ i').varSet := ⟨i, v.2⟩
          have hch : hv.choose = i := h_uniq hv.choose_spec v.2
          rw [dite_eq_left hv]
          exact block_apply_eq p.1 hch hv.choose_spec v.2
        · dsimp only
          have hnot : ¬ ∃ i' : Fin m, i.1 ∈ (φ i').varSet := by
            have hnotU := (Finset.mem_sdiff.mp i.2).2
            simpa [U] using hnotU
          rw [dite_eq_right hnot] }
  rw [KFormula.satCount_def, ← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hRcard]
  simp_rw [card_satLocalBlock]
  simp

/-- For every formula $\phi \in F$ whose clauses have pairwise disjoint variable sets,
$Z(\phi) = \mathbb{E}_{\mathrm{unif}}[Z]$. -/
theorem satCount_cast_eq_expected_of_mem_disjointVarsSet {n m k : ℕ} {φ : KFormula n m k}
    (hφ : φ ∈ disjointVarsSet n m k) :
    (φ.satCount : ℝ) = expectedSatCountUnif n m k := by
  have hkm : k * m ≤ n := mul_le_of_mem_disjointVarsSet hφ
  rw [satCount_eq_of_mem_disjointVarsSet hφ, expectedSatCountUnif_def, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_sub (Nat.one_le_two_pow (n := k)), Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat]
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h1sub : (1 : ℝ) - (2 : ℝ)⁻¹ ^ k = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k := by
    rw [inv_pow, ← one_div, one_sub_div h2k_ne]
  rw [h1sub, div_pow, ← pow_mul]
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k * m) * (2 : ℝ) ^ (k * m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2n]
  have h2km_ne : (2 : ℝ) ^ (k * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2km_ne]

end DisjointVariables

/-! ### Total Variation Bound and Sequential Birthday Collision Estimate -/

section BirthdayAndLowerBound

/-- On `disjointVarsSet n m k`, `plantedDist` and `unifDist` assign identical point masses, so
$d_{\mathrm{TV}}(\mathbf{P}_{\mathrm{unif}}, \mathbf{P}_{\mathrm{planted}}) \le
\mathbf{P}_{\mathrm{unif}}(F^c)$. -/
theorem half_tvDist_unifDist_plantedDist_le_compl_disjointVarsSet {n m k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) ≤
      (unifDist n m k).real (disjointVarsSet n m k)ᶜ := by
  classical
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ := isProbabilityMeasure_plantedDist (m := m) hk hkn
  have hEpos := expectedSatCountUnif_pos n m hk
  have heq_on_F :
      ∀ φ ∈ disjointVarsSet n m k,
        (plantedDist n m k).real {φ} = (unifDist n m k).real {φ} := by
    intro φ hφ
    rw [plantedDist_real_singleton_eq_mul_unifDist hk hkn φ,
      satCount_cast_eq_expected_of_mem_disjointVarsSet hφ, div_self hEpos.ne', one_mul]
  have hF_meas : MeasurableSet (disjointVarsSet n m k) := (Set.toFinite _).measurableSet
  let F_fin : Finset (KFormula n m k) := Finset.univ.filter fun φ ↦ φ ∈ disjointVarsSet n m k
  have hF_coe : (F_fin : Set (KFormula n m k)) = disjointVarsSet n m k := by
    ext φ; simp [F_fin]
  have hF_eq :
      (plantedDist n m k).real (disjointVarsSet n m k) =
        (unifDist n m k).real (disjointVarsSet n m k) := by
    rw [← hF_coe, ← sum_measureReal_singleton', ← sum_measureReal_singleton']
    refine Finset.sum_congr rfl fun φ hφ ↦ heq_on_F φ (Finset.mem_filter.mp hφ).2
  have hFc_eq :
      (plantedDist n m k).real (disjointVarsSet n m k)ᶜ =
        (unifDist n m k).real (disjointVarsSet n m k)ᶜ := by
    have h1 := measureReal_add_measureReal_compl (μ := plantedDist n m k) hF_meas
    have h2 := measureReal_add_measureReal_compl (μ := unifDist n m k) hF_meas
    rw [probReal_univ] at h1 h2
    linarith
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  have hterm :
      ∀ φ : KFormula n m k,
        |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| ≤
          if φ ∈ disjointVarsSet n m k then 0
          else (unifDist n m k).real {φ} + (plantedDist n m k).real {φ} := by
    intro φ
    by_cases hφ : φ ∈ disjointVarsSet n m k
    · simp [hφ, heq_on_F φ hφ]
    · simp only [hφ, ↓reduceIte]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
  have hsum_le :
      ∑ φ : KFormula n m k, |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| ≤
        ∑ φ : KFormula n m k,
          if φ ∈ disjointVarsSet n m k then 0
          else (unifDist n m k).real {φ} + (plantedDist n m k).real {φ} :=
    Finset.sum_le_sum fun φ _ ↦ hterm φ
  let Fc_fin : Finset (KFormula n m k) := Finset.univ.filter fun φ ↦ φ ∉ disjointVarsSet n m k
  have hfin_Fc : (Fc_fin : Set (KFormula n m k)) = (disjointVarsSet n m k)ᶜ := by
    ext φ; simp [Fc_fin]
  have hsum_Fc :
      (∑ φ : KFormula n m k,
        if φ ∈ disjointVarsSet n m k then (0 : ℝ)
        else (unifDist n m k).real {φ} + (plantedDist n m k).real {φ}) =
      (unifDist n m k).real (disjointVarsSet n m k)ᶜ +
        (plantedDist n m k).real (disjointVarsSet n m k)ᶜ := by
    have hrew :
        (∑ φ : KFormula n m k,
          if φ ∈ disjointVarsSet n m k then (0 : ℝ)
          else (unifDist n m k).real {φ} + (plantedDist n m k).real {φ}) =
        ∑ φ ∈ Fc_fin,
          ((unifDist n m k).real {φ} + (plantedDist n m k).real {φ}) := by
      dsimp [Fc_fin]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      split_ifs <;> rfl
    rw [hrew, Finset.sum_add_distrib, sum_measureReal_singleton', sum_measureReal_singleton',
      hfin_Fc]
  linarith

/-- For any single slot `j : Fin k` and target set `U : Finset (Fin n)`, the number of ordered
$k$-clauses `c : OrderedKClause n k` whose `j`-th variable lands in `U` satisfies
`n * #{c | (c.1 j).var ∈ U} = U.card * Fintype.card (OrderedKClause n k)`. -/
private theorem mul_card_slot_mem_eq {n k : ℕ} (j : Fin k) (U : Finset (Fin n)) :
    n * (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var ∈ U).card =
      U.card * Fintype.card (OrderedKClause n k) := by
  classical
  have hfiber_eq :
      ∀ u₁ u₂ : Fin n,
        (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var = u₁).card =
          (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var = u₂).card := by
    intro u₁ u₂
    let σ := Equiv.swap u₁ u₂
    let act : OrderedKClause n k → OrderedKClause n k := fun c ↦
      ⟨fun i ↦ ⟨σ (c.1 i).var, (c.1 i).polarity⟩, fun i₁ i₂ h ↦ c.2 (σ.injective h)⟩
    refine Finset.card_bij (fun c _ ↦ act c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      simp [act, hc, σ]
    · intro c₁ _ c₂ _ h
      apply Subtype.ext
      funext i
      have hv := congrArg (fun c : OrderedKClause n k ↦ (c.1 i).var) h
      have hp := congrArg (fun c : OrderedKClause n k ↦ (c.1 i).polarity) h
      exact BooleanFunction.Literal.ext (σ.injective hv) hp
    · intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      refine ⟨act c', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp [act, hc', σ]
      · apply Subtype.ext
        funext i
        exact BooleanFunction.Literal.ext (Equiv.swap_apply_self u₁ u₂ _) rfl
  have hsum_U :
      (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var ∈ U).card =
        ∑ u ∈ U, (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var = u).card := by
    have hbi :
        (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var ∈ U) =
          U.biUnion (fun u ↦ Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var = u) := by
      ext c; simp
    rw [hbi, Finset.card_biUnion]
    intro u₁ _ u₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hsum_univ :
      Fintype.card (OrderedKClause n k) =
        ∑ u : Fin n, (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var = u).card := by
    have hbi :
        (Finset.univ : Finset (OrderedKClause n k)) =
          Finset.univ.biUnion
            (fun u : Fin n ↦ Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var = u) := by
      ext c; simp
    conv_lhs => rw [← Finset.card_univ, hbi]
    rw [Finset.card_biUnion]
    intro u₁ _ u₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hU0 : U.card = 0 := by
      have : U = ∅ := Finset.eq_empty_of_isEmpty U
      simp [this]
    simp [hU0]
  · let u₀ : Fin n := ⟨0, hn⟩
    have hU_mul :
        (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var ∈ U).card =
          U.card * (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var = u₀).card := by
      rw [hsum_U, Finset.sum_congr rfl fun u _ ↦ hfiber_eq u u₀, Finset.sum_const, smul_eq_mul]
    have huniv_mul :
        Fintype.card (OrderedKClause n k) =
          n * (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var = u₀).card := by
      rw [hsum_univ, Finset.sum_congr rfl fun u _ ↦ hfiber_eq u u₀, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hU_mul, huniv_mul]
    ring

/-- Upper bound on the number of ordered $k$-clauses intersecting a fixed set `U` of size `u`:
`n * #{c | ¬ Disjoint c.varSet U} ≤ k * u * Fintype.card (OrderedKClause n k)`. -/
private theorem mul_card_not_disjoint_varSet_le {n k : ℕ} (U : Finset (Fin n)) :
    n * (Finset.univ.filter fun c : OrderedKClause n k ↦ ¬ Disjoint c.varSet U).card ≤
      k * U.card * Fintype.card (OrderedKClause n k) := by
  classical
  have hsub :
      (Finset.univ.filter fun c : OrderedKClause n k ↦ ¬ Disjoint c.varSet U) ⊆
        Finset.univ.biUnion
          (fun j : Fin k ↦ Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var ∈ U) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff,
      OrderedKClause.varSet_def, Finset.mem_image] at hc
    obtain ⟨_, ⟨j, _, rfl⟩, hvU⟩ := hc
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, hvU⟩⟩
  calc
    n * (Finset.univ.filter fun c : OrderedKClause n k ↦ ¬ Disjoint c.varSet U).card
        ≤ n * (Finset.univ.biUnion fun j : Fin k ↦
            Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var ∈ U).card :=
          Nat.mul_le_mul_left n (Finset.card_le_card hsub)
    _ ≤ n * ∑ j : Fin k,
          (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var ∈ U).card :=
          Nat.mul_le_mul_left n Finset.card_biUnion_le
    _ = ∑ j : Fin k,
          n * (Finset.univ.filter fun c : OrderedKClause n k ↦ (c.1 j).var ∈ U).card :=
          Finset.mul_sum _ _ _
    _ = ∑ _j : Fin k, U.card * Fintype.card (OrderedKClause n k) := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_card_slot_mem_eq j U
    _ = k * U.card * Fintype.card (OrderedKClause n k) := by
          simp [mul_assoc]

/-- Prefix disjointness event: the first `r` clauses (`i.val < r`) have pairwise disjoint
variable sets. -/
private def prefixDisjointSet (n m k r : ℕ) : Set (KFormula n m k) :=
  {φ | ∀ i₁ i₂ : Fin m, i₁.val < r → i₂.val < r → i₁ ≠ i₂ →
    Disjoint (φ i₁).varSet (φ i₂).varSet}

/-- Inductive step for the birthday collision bound: for `r < m`,
`(1 - k^2 * r / n) * P(prefixDisjoint r) ≤ P(prefixDisjoint (r + 1))`. -/
private theorem prefixDisjoint_step_real {n m k r : ℕ} (hkn : k ≤ n) (hr : r < m) :
    (1 - (k : ℝ) ^ 2 * (r : ℝ) / (n : ℝ)) *
      (unifDist n m k).real (prefixDisjointSet n m k r) ≤
      (unifDist n m k).real (prefixDisjointSet n m k (r + 1)) := by
  classical
  let _ : Nonempty (KFormula n m k) := nonempty_kFormula hkn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    have h0 : prefixDisjointSet 0 m 0 r = Set.univ := by
      ext φ
      simp only [prefixDisjointSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i₁ i₂ _ _ _
      simp [OrderedKClause.varSet]
    have h1 : prefixDisjointSet 0 m 0 (r + 1) = Set.univ := by
      ext φ
      simp only [prefixDisjointSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i₁ i₂ _ _ _
      simp [OrderedKClause.varSet]
    simp [h0, h1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let idxR : Fin m := ⟨r, hr⟩
  let Rest := {i : Fin m // i ≠ idxR}
  let splitIdx : KFormula n m k ≃ (Rest → OrderedKClause n k) × OrderedKClause n k :=
    { toFun := fun φ ↦ (fun i ↦ φ i.1, φ idxR)
      invFun := fun p i ↦ if h : i = idxR then p.2 else p.1 ⟨i, h⟩
      left_inv := fun φ ↦ by
        funext i
        by_cases h : i = idxR
        · subst h; simp
        · simp [h]
      right_inv := fun p ↦ by
        apply Prod.ext
        · funext i
          simp [i.2]
        · simp }
  let goodRest : Finset (Rest → OrderedKClause n k) :=
    Finset.univ.filter fun ψ ↦
      ∀ i₁ i₂ : Rest, i₁.1.val < r → i₂.1.val < r → i₁ ≠ i₂ →
        Disjoint (ψ i₁).varSet (ψ i₂).varSet
  let U_of (ψ : Rest → OrderedKClause n k) : Finset (Fin n) :=
    (Finset.univ.filter fun i : Rest ↦ i.1.val < r).biUnion fun i ↦ (ψ i).varSet
  have hU_card : ∀ ψ ∈ goodRest, (U_of ψ).card = k * r := by
    intro ψ hψ
    have hψ' := (Finset.mem_filter.mp hψ).2
    rw [Finset.card_biUnion]
    · have hcnt : (Finset.univ.filter fun i : Rest ↦ i.1.val < r).card = r := by
        refine (Finset.card_bij
          (fun (i : Rest) hi ↦ (⟨i.1.val, (Finset.mem_filter.mp hi).2⟩ : Fin r))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin r)
        · intro i₁ _ i₂ _ h
          have hv := congrArg Fin.val h
          apply Subtype.ext
          exact Fin.ext hv
        · intro j _
          have hne : (⟨j.val, by omega⟩ : Fin m) ≠ idxR := by
            intro h
            have := congrArg Fin.val h
            dsimp [idxR] at this
            omega
          refine ⟨⟨⟨j.val, by omega⟩, hne⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      simp [hcnt, mul_comm]
    · intro i₁ hi₁ i₂ hi₂ hne
      exact hψ' i₁ i₂ (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 hne
  have hcard_r :
      (Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ prefixDisjointSet n m k r).card =
        goodRest.card * Fintype.card (OrderedKClause n k) := by
    have hbij :
        (Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ prefixDisjointSet n m k r).card =
          (goodRest ×ˢ (Finset.univ : Finset (OrderedKClause n k))).card := by
      refine Finset.card_bij (fun φ _ ↦ splitIdx φ) ?_ ?_ ?_
      · intro φ hφ
        have hφ' := (Finset.mem_filter.mp hφ).2
        rw [prefixDisjointSet, Set.mem_ofPred_eq] at hφ'
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        intro i₁ i₂ h1 h2 hne
        exact hφ' i₁.1 i₂.1 h1 h2 (fun h ↦ hne (Subtype.ext h))
      · intro φ₁ _ φ₂ _ h
        exact splitIdx.injective h
      · intro p hp
        rw [Finset.mem_product] at hp
        have hp' := (Finset.mem_filter.mp hp.1).2
        refine ⟨splitIdx.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          splitIdx.apply_symm_apply p⟩
        rw [prefixDisjointSet, Set.mem_ofPred_eq]
        intro i₁ i₂ h1 h2 hne
        have hne1 : i₁ ≠ idxR := fun h ↦ by subst h; dsimp [idxR] at h1; omega
        have hne2 : i₂ ≠ idxR := fun h ↦ by subst h; dsimp [idxR] at h2; omega
        simp only [splitIdx, Equiv.coe_fn_symm_mk, hne1, hne2, ↓reduceDIte]
        exact hp' ⟨i₁, hne1⟩ ⟨i₂, hne2⟩ h1 h2 (fun h ↦ hne (congrArg Subtype.val h))
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hcard_r1 :
      (Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ prefixDisjointSet n m k (r + 1)).card =
        ∑ ψ ∈ goodRest,
          (Finset.univ.filter fun c : OrderedKClause n k ↦ Disjoint c.varSet (U_of ψ)).card := by
    let S_all :=
      goodRest.sigma fun ψ ↦
        Finset.univ.filter fun c : OrderedKClause n k ↦ Disjoint c.varSet (U_of ψ)
    have hbij :
        (Finset.univ.filter fun φ : KFormula n m k ↦
          φ ∈ prefixDisjointSet n m k (r + 1)).card = S_all.card := by
      refine Finset.card_bij (fun φ _ ↦ ⟨(splitIdx φ).1, (splitIdx φ).2⟩) ?_ ?_ ?_
      · intro φ hφ
        have hφ' := (Finset.mem_filter.mp hφ).2
        rw [prefixDisjointSet, Set.mem_ofPred_eq] at hφ'
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · intro i₁ i₂ h1 h2 hne
          exact hφ' i₁.1 i₂.1 (by omega) (by omega) (fun h ↦ hne (Subtype.ext h))
        · rw [Finset.disjoint_biUnion_right]
          intro i hi
          have hi_lt : i.1.val < r := (Finset.mem_filter.mp hi).2
          exact hφ' idxR i.1 (by dsimp [idxR]; omega) (by omega) (Ne.symm i.2)
      · intro φ₁ _ φ₂ _ h
        have hpair : splitIdx φ₁ = splitIdx φ₂ := by
          rcases h1 : splitIdx φ₁ with ⟨a₁, b₁⟩
          rcases h2 : splitIdx φ₂ with ⟨a₂, b₂⟩
          simp only [h1, h2, Sigma.mk.injEq] at h
          rcases h with ⟨rfl, hb⟩
          rw [eq_of_heq hb]
        exact splitIdx.injective hpair
      · intro s hs
        rw [Finset.mem_sigma] at hs
        have hs1 := (Finset.mem_filter.mp hs.1).2
        have hs2 := (Finset.mem_filter.mp hs.2).2
        dsimp [U_of] at hs2
        rw [Finset.disjoint_biUnion_right] at hs2
        refine ⟨splitIdx.symm (s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [prefixDisjointSet, Set.mem_ofPred_eq]
          intro i₁ i₂ h1 h2 hne
          have hidx : idxR.val = r := rfl
          by_cases hi1 : i₁ = idxR
          · subst hi1
            have hi2 : i₂ ≠ idxR := Ne.symm hne
            simp only [splitIdx, Equiv.coe_fn_symm_mk, ↓reduceDIte, hi2]
            exact hs2 ⟨i₂, hi2⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          · by_cases hi2 : i₂ = idxR
            · subst hi2
              simp only [splitIdx, Equiv.coe_fn_symm_mk, hi1, ↓reduceDIte]
              exact (hs2 ⟨i₁, hi1⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)).symm
            · simp only [splitIdx, Equiv.coe_fn_symm_mk, hi1, hi2, ↓reduceDIte]
              exact hs1 ⟨i₁, hi1⟩ ⟨i₂, hi2⟩ (by dsimp only; omega) (by dsimp only; omega)
                (fun h ↦ hne (congrArg Subtype.val h))
        · apply Sigma.ext
          · funext i
            simp [splitIdx, i.2]
          · simp [splitIdx]
    rw [hbij, Finset.card_sigma]
  have hfiber_nat :
      ∀ ψ ∈ goodRest,
        n * Fintype.card (OrderedKClause n k) ≤
          n * (Finset.univ.filter fun c : OrderedKClause n k ↦ Disjoint c.varSet (U_of ψ)).card +
            k ^ 2 * r * Fintype.card (OrderedKClause n k) := by
    intro ψ hψ
    have hcomp :=
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (OrderedKClause n k)))
        (p := fun c : OrderedKClause n k ↦ Disjoint c.varSet (U_of ψ))
    have hnot := mul_card_not_disjoint_varSet_le (k := k) (U_of ψ)
    rw [hU_card ψ hψ] at hnot
    have hmul_comp :
        n * Fintype.card (OrderedKClause n k) =
          n * (Finset.univ.filter fun c : OrderedKClause n k ↦
            Disjoint c.varSet (U_of ψ)).card +
          n * (Finset.univ.filter fun c : OrderedKClause n k ↦
            ¬ Disjoint c.varSet (U_of ψ)).card := by
      rw [← mul_add, hcomp, Finset.card_univ]
    have hsq : k * (k * r) = k ^ 2 * r := by ring
    rw [hsq] at hnot
    omega
  have htot_nat :
      n * (Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ prefixDisjointSet n m k r).card ≤
        n * (Finset.univ.filter fun φ : KFormula n m k ↦
          φ ∈ prefixDisjointSet n m k (r + 1)).card +
        k ^ 2 * r *
          (Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ prefixDisjointSet n m k r).card := by
    rw [hcard_r, hcard_r1, Finset.mul_sum]
    have hsum_ineq :
        ∑ ψ ∈ goodRest, n * Fintype.card (OrderedKClause n k) ≤
          ∑ ψ ∈ goodRest,
            (n * (Finset.univ.filter fun c : OrderedKClause n k ↦
              Disjoint c.varSet (U_of ψ)).card +
            k ^ 2 * r * Fintype.card (OrderedKClause n k)) :=
      Finset.sum_le_sum fun ψ hψ ↦ hfiber_nat ψ hψ
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_ineq
    have h1 :
        n * (goodRest.card * Fintype.card (OrderedKClause n k)) =
          goodRest.card * (n * Fintype.card (OrderedKClause n k)) := by ring
    have h2 :
        goodRest.card * (k ^ 2 * r * Fintype.card (OrderedKClause n k)) =
          k ^ 2 * r * (goodRest.card * Fintype.card (OrderedKClause n k)) := by ring
    linarith
  have htot_real :
      ((n : ℝ) - (k : ℝ) ^ 2 * (r : ℝ)) *
        ((Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ prefixDisjointSet n m k r).card : ℝ) ≤
      (n : ℝ) *
        ((Finset.univ.filter fun φ : KFormula n m k ↦
          φ ∈ prefixDisjointSet n m k (r + 1)).card : ℝ) := by
    have hcast :
        (n : ℝ) *
          ((Finset.univ.filter fun φ : KFormula n m k ↦
            φ ∈ prefixDisjointSet n m k r).card : ℝ) ≤
        (n : ℝ) *
          ((Finset.univ.filter fun φ : KFormula n m k ↦
            φ ∈ prefixDisjointSet n m k (r + 1)).card : ℝ) +
        (k : ℝ) ^ 2 * (r : ℝ) *
          ((Finset.univ.filter fun φ : KFormula n m k ↦
            φ ∈ prefixDisjointSet n m k r).card : ℝ) := by
      exact_mod_cast htot_nat
    linarith
  have hreal_apply :
      ∀ s : Set (KFormula n m k),
        (unifDist n m k).real s =
          ((Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ s).card : ℝ) /
            (Fintype.card (KFormula n m k) : ℝ) := by
    intro s
    have hfin :
        (Set.toFinite s).toFinset = Finset.univ.filter fun φ : KFormula n m k ↦ φ ∈ s := by
      ext φ; simp
    rw [unifDist_def, Measure.real_def, uniformOn_univ,
      Measure.count_apply_finite _ (Set.toFinite _), ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, hfin]
  rw [hreal_apply (prefixDisjointSet n m k r), hreal_apply (prefixDisjointSet n m k (r + 1))]
  have htot_pos : (0 : ℝ) < (Fintype.card (KFormula n m k) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h1sub :
      1 - (k : ℝ) ^ 2 * (r : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ) ^ 2 * (r : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [h1sub, div_mul_div_comm, ← div_div, div_le_div_iff_of_pos_right htot_pos, div_le_iff₀ hn_pos]
  linarith

/-- Birthday collision bound for random $k$-CNF formulas under $\mathbf{P}_{\mathrm{unif}}$:
$\mathbf{P}_{\mathrm{unif}}(F^c) \le \frac{k^2 m^2}{2n}$. -/
theorem unifDist_compl_disjointVarsSet_le {n m k : ℕ} (hkn : k ≤ n) (hn : 0 < n) :
    (unifDist n m k).real (disjointVarsSet n m k)ᶜ ≤
      (k : ℝ) ^ 2 * (m : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprefix :
      ∀ r ≤ m,
        1 - (k : ℝ) ^ 2 * (r : ℝ) * ((r : ℝ) - 1) / (2 * (n : ℝ)) ≤
          (unifDist n m k).real (prefixDisjointSet n m k r) := by
    intro r hr
    induction r with
    | zero =>
      have huniv : prefixDisjointSet n m k 0 = Set.univ := by
        ext φ; simp [prefixDisjointSet]
      rw [huniv, probReal_univ]
      norm_num
    | succ r ih =>
      have ih' := ih (Nat.le_of_succ_le hr)
      have hstep := prefixDisjoint_step_real (n := n) (m := m) (k := k) hkn (Nat.lt_of_succ_le hr)
      have hprob_le1 : (unifDist n m k).real (prefixDisjointSet n m k r) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      let a : ℝ := (k : ℝ) ^ 2 * (r : ℝ) / (n : ℝ)
      let b : ℝ := (k : ℝ) ^ 2 * (r : ℝ) * ((r : ℝ) - 1) / (2 * (n : ℝ))
      have ha_nn : 0 ≤ a := by positivity
      have hb_nn : 0 ≤ b := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp [b]
        · have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hrpos
          have : 0 ≤ (r : ℝ) - 1 := by linarith
          dsimp [b]
          positivity
      have hnext :
          1 - (k : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / (2 * (n : ℝ)) =
            1 - a - b := by
        dsimp [a, b]
        push_cast
        field_simp [hnpos.ne']
        ring
      by_cases ha1 : a ≤ 1
      · have h1a_nn : 0 ≤ 1 - a := by linarith
        have hmul_le : (1 - a) * (1 - b) ≤
            (1 - a) * (unifDist n m k).real (prefixDisjointSet n m k r) :=
          mul_le_mul_of_nonneg_left ih' h1a_nn
        have hab : 0 ≤ a * b := mul_nonneg ha_nn hb_nn
        linarith
      · have h1a_neg : 1 - a ≤ 0 := by linarith
        have hmul_le : (1 - a) * 1 ≤
            (1 - a) * (unifDist n m k).real (prefixDisjointSet n m k r) :=
          mul_le_mul_of_nonpos_left hprob_le1 h1a_neg
        linarith
  have hm_eq : prefixDisjointSet n m k m = disjointVarsSet n m k := by
    ext φ
    simp only [prefixDisjointSet, disjointVarsSet, Pairwise, Set.mem_ofPred_eq]
    exact ⟨fun h i₁ i₂ hne ↦ h i₁ i₂ i₁.isLt i₂.isLt hne,
      fun h i₁ i₂ _ _ hne ↦ h hne⟩
  have hF_ge := hprefix m le_rfl
  rw [hm_eq] at hF_ge
  have hcompl := measureReal_add_measureReal_compl (μ := unifDist n m k)
    (Set.toFinite (disjointVarsSet n m k)).measurableSet
  rw [probReal_univ] at hcompl
  have hquad :
      (k : ℝ) ^ 2 * (m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ)) ≤
        (k : ℝ) ^ 2 * (m : ℝ) ^ 2 / (2 * (n : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [sq_nonneg (k : ℝ)]
  linarith

/-- **Information-theoretic minimax lower bound** (Theorem 2.4): for every
$\nu \in (0, 1/2)$, $1 \le k \le n$, and $m \le 2\sqrt{\nu n} / k$, every statistical test
$\Psi : \mathcal{F}_{n,m}^k \to \mathrm{Bool}$ satisfies
$\mathrm{testRisk}(\Psi) \ge \frac{1}{2} - \nu$. -/
theorem minimax_lower_bound_sqrt_regime {n m k : ℕ} {ν : ℝ}
    (hν0 : 0 < ν) (hνhalf : ν < 1 / 2) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : (m : ℝ) ≤ 2 * Real.sqrt (ν * (n : ℝ)) / (k : ℝ))
    (ψ : KFormula n m k → Bool) :
    1 / 2 - ν ≤ testRisk n m k ψ := by
  let _ := isProbabilityMeasure_unifDist (m := m) hkn
  let _ := isProbabilityMeasure_plantedDist (m := m) hk hkn
  have hgap : 0 < 1 / 2 - ν := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : Finset (KFormula n m k) := Finset.univ.filter fun φ ↦ ψ φ = true
  have hA_coe : (A : Set (KFormula n m k)) = {φ | ψ φ = true} := by
    ext φ; simp [A]
  have hAc_coe : ((Finset.univ \ A : Finset (KFormula n m k)) : Set (KFormula n m k)) =
      {φ | ψ φ = false} := by
    ext φ; simp [A]
  have htv_eq :
      MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) =
        ∑ φ : KFormula n m k,
          |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| := by
    rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  have h_one_sub_tv :
      1 - (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) ≤
        (unifDist n m k).real {φ | ψ φ = true} +
          (plantedDist n m k).real {φ | ψ φ = false} := by
    rw [← hA_coe, ← hAc_coe, ← sum_measureReal_singleton', ← sum_measureReal_singleton', htv_eq]
    have htot0 :
        ∑ φ : KFormula n m k, (unifDist n m k).real {φ} = 1 := by
      have huniv : ((Finset.univ : Finset (KFormula n m k)) : Set (KFormula n m k)) = Set.univ := by
        ext φ; simp
      rw [sum_measureReal_singleton', huniv, probReal_univ]
    have htot1 :
        ∑ φ : KFormula n m k, (plantedDist n m k).real {φ} = 1 := by
      have huniv : ((Finset.univ : Finset (KFormula n m k)) : Set (KFormula n m k)) = Set.univ := by
        ext φ; simp
      rw [sum_measureReal_singleton', huniv, probReal_univ]
    have hsplit0 :
        (∑ φ ∈ A, (unifDist n m k).real {φ}) +
          (∑ φ ∈ Finset.univ \ A, (unifDist n m k).real {φ}) = 1 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A), htot0]
    have hsplit1 :
        (∑ φ ∈ A, (plantedDist n m k).real {φ}) +
          (∑ φ ∈ Finset.univ \ A, (plantedDist n m k).real {φ}) = 1 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A), htot1]
    have hsplit_tv :
        (∑ φ ∈ A, |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}|) +
          (∑ φ ∈ Finset.univ \ A,
            |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}|) =
          ∑ φ : KFormula n m k,
            |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
    have hleA :
        ∑ φ ∈ A, ((plantedDist n m k).real {φ} - (unifDist n m k).real {φ}) ≤
          ∑ φ ∈ A, |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| :=
      Finset.sum_le_sum fun φ _ ↦ (le_abs_self _).trans_eq (abs_sub_comm _ _)
    have hleAc :
        ∑ φ ∈ Finset.univ \ A, ((unifDist n m k).real {φ} - (plantedDist n m k).real {φ}) ≤
          ∑ φ ∈ Finset.univ \ A,
            |(unifDist n m k).real {φ} - (plantedDist n m k).real {φ}| :=
      Finset.sum_le_sum fun φ _ ↦ le_abs_self _
    rw [Finset.sum_sub_distrib] at hleA hleAc
    linarith
  have hrisk_ge_tv :
      (1 / 2) * (1 - (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k)) ≤
        testRisk n m k ψ := by
    rw [testRisk_def]
    cases le_total ((unifDist n m k).real {φ | ψ φ = true})
        ((plantedDist n m k).real {φ | ψ φ = false}) with
    | inl h =>
      rw [max_eq_right h]
      linarith
    | inr h =>
      rw [max_eq_left h]
      linarith
  have hmsq : (k : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ 4 * ν * (n : ℝ) := by
    have hkm : (k : ℝ) * (m : ℝ) ≤ 2 * Real.sqrt (ν * (n : ℝ)) := by
      rw [mul_comm]
      exact (le_div_iff₀ hk_pos).mp hm
    have hsq := pow_le_pow_left₀ (by positivity) hkm 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have htv_le :
      (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k) ≤ 2 * ν := by
    calc
      (1 / 2) * MeasureTheory.tvDist (unifDist n m k) (plantedDist n m k)
          ≤ (unifDist n m k).real (disjointVarsSet n m k)ᶜ :=
            half_tvDist_unifDist_plantedDist_le_compl_disjointVarsSet hk hkn
      _ ≤ (k : ℝ) ^ 2 * (m : ℝ) ^ 2 / (2 * (n : ℝ)) :=
            unifDist_compl_disjointVarsSet_le hkn (by omega)
      _ ≤ (4 * ν * (n : ℝ)) / (2 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hmsq (by positivity)
      _ = 2 * ν := by field_simp [hn_pos.ne']; ring
  linarith

end BirthdayAndLowerBound

end Papers.arxiv_1401_2205
