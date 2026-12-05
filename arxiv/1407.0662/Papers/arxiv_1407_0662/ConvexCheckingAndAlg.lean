module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Al-Radhawi, David Angeli, "New
   Approach to the Stability of Chemical Reaction Networks: Piecewise Linear in Rates Lyapunov
   Functions", arXiv:1407.0662 (v2), https://arxiv.org/abs/1407.0662, DOI:
   https://doi.org/10.1109/TAC.2015.2427691. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0662.PWLRDefs
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Section III.D & Section V.B: Checking and Constructing Convex PWLR Lyapunov Functions

Formalizes Section III.D (`Theorem \ref{th.checkcvx}`) and Section V.B (Algorithm 1 and
`Theorem \ref{th_alg}`) of M. A. Al-Radhawi and D. Angeli (`arXiv:1407.0662v2`).
-/

public section

namespace Papers.arxiv_1407_0662

open Filter Matrix Set Topology

/-! ## Active-Cone Characterizations and Permissible Regions -/

/-- A rate vector $r$ lies in $\mathcal{W}_0(c_q)$ iff $c_q^T r = \|C r\|_\infty$ (L450, L620). -/
theorem mem_cvxActiveCone_iff_eq_cvxPWL {K R : Type*} [Fintype R] [Fintype K] [Nonempty K]
    {C : Matrix K R ℝ} {q : K ⊕ K} {r : R → ℝ} :
    r ∈ cvxActiveCone C q ↔ fullCoeff C q ⬝ᵥ r = cvxPWL C r := by
  rw [mem_cvxActiveCone_iff]
  refine ⟨fun hr ↦ ?_, fun hq ℓ ↦ hq ▸ fullCoeff_dotProduct_le_cvxPWL C ℓ r⟩
  obtain ⟨q₀, hq₀⟩ := exists_fullCoeff_dotProduct_eq_cvxPWL C r
  exact le_antisymm (fullCoeff_dotProduct_le_cvxPWL C q r) (hq₀ ▸ hr q₀)

/-- Antipodal symmetry of convex active cones: $\mathcal{W}_0(c_{-q}) = -\mathcal{W}_0(c_q)$. -/
theorem cvxActiveCone_swap {K R : Type*} [Fintype R] (C : Matrix K R ℝ) (q : K ⊕ K) (r : R → ℝ) :
    r ∈ cvxActiveCone C (Sum.swap q) ↔ -r ∈ cvxActiveCone C q := by
  simp only [mem_cvxActiveCone_iff, fullCoeff_swap, neg_dotProduct, dotProduct_neg]
  exact ⟨fun h ℓ ↦ by simpa [fullCoeff_swap] using h (Sum.swap ℓ),
    fun h ℓ ↦ by simpa [fullCoeff_swap] using h (Sum.swap ℓ)⟩

private lemma realSign_mul_abs (a : ℝ) : realSign a * |a| = a := by
  rcases lt_trichotomy 0 a with h | rfl | h
  · rw [realSign_of_pos h, abs_of_pos h, one_mul]
  · simp
  · rw [realSign_of_neg h, abs_of_neg h]; ring

private lemma hasConsistentReactantSigns_neg {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (h : HasConsistentReactantSigns N c) : HasConsistentReactantSigns N (-c) := by
  rw [hasConsistentReactantSigns_def] at h ⊢; intro i hi j₁ hj₁ j₂ hj₂
  simp only [mem_activeReactantSpecies_iff, mem_activeReactantReactions_iff, Pi.neg_apply,
    neg_ne_zero] at hi hj₁ hj₂
  simpa [Pi.neg_apply, realSign_neg] using h i (mem_activeReactantSpecies_iff.mpr hi)
    j₁ (mem_activeReactantReactions_iff.mpr hj₁) j₂ (mem_activeReactantReactions_iff.mpr hj₂)

private lemma commonReactantSign_neg {S R : Type*} {N : ReactionNetwork S R} {c : R → ℝ}
    (hcons : HasConsistentReactantSigns N c) (i : S) :
    commonReactantSign N (-c) i = -commonReactantSign N c i := by
  by_cases hi : i ∈ activeReactantSpecies N c
  · obtain ⟨j, hj_ne, hj_pos⟩ := mem_activeReactantSpecies_iff.mp hi
    rw [commonReactantSign_eq_realSign (hasConsistentReactantSigns_neg hcons)
        (mem_activeReactantReactions_iff.mpr ⟨neg_ne_zero.mpr hj_ne, hj_pos⟩),
      commonReactantSign_eq_realSign hcons (mem_activeReactantReactions_iff.mpr ⟨hj_ne, hj_pos⟩),
      Pi.neg_apply, realSign_neg]
  · rw [commonReactantSign_of_not_mem (by simpa [mem_activeReactantSpecies_iff] using hi),
      commonReactantSign_of_not_mem hi, neg_zero]

/-- Permissible region $\mathcal{P}(c) = \{r \in \mathbb{R}^R \mid \forall i \in I(c),
\nu_i \gamma_i^T r \le 0\}$ (`\eqref{e.permissible}`, Section V.B L625). -/
def permissibleRegion {S R : Type*} [Fintype R] (N : ReactionNetwork S R) (c : R → ℝ) :
    Set (R → ℝ) :=
  {r | ∀ i ∈ activeReactantSpecies N c, commonReactantSign N c i * (N.stoichMatrix *ᵥ r) i ≤ 0}

lemma permissibleRegion_def {S R : Type*} [Fintype R] (N : ReactionNetwork S R) (c : R → ℝ) :
    permissibleRegion N c = {r | ∀ i ∈ activeReactantSpecies N c,
      commonReactantSign N c i * (N.stoichMatrix *ᵥ r) i ≤ 0} := by rfl

@[simp]
lemma mem_permissibleRegion_iff {S R : Type*} [Fintype R] {N : ReactionNetwork S R} {c r : R → ℝ} :
    r ∈ permissibleRegion N c ↔ ∀ i ∈ activeReactantSpecies N c,
      commonReactantSign N c i * (N.stoichMatrix *ᵥ r) i ≤ 0 := by rfl

/-- Inclusion `\eqref{e.permissible}` (Section V.B, L625): if $c$ has consistent reactant signs and
$R(x) \in \mathcal{P}(c)$, then $c^T \dot{R}(x) \le 0$. -/
theorem permissibleRegion_nonincreasing {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} {c : R → ℝ} (hcons : HasConsistentReactantSigns N c)
    {R_rate : (S → ℝ) → (R → ℝ)} (hR : IsAdmissibleKinetics N R_rate)
    {x : S → ℝ} (hx : x ∈ nonnegOrthant S) (hperm : R_rate x ∈ permissibleRegion N c) :
    c ⬝ᵥ rateTimeDeriv N R_rate x ≤ 0 := by
  rw [mem_permissibleRegion_iff] at hperm; rw [rateTimeDeriv_def, ReactionNetwork.drift_def]
  set d : S → ℝ := N.stoichMatrix *ᵥ R_rate x
  rw [show c ⬝ᵥ (rateJacobian R_rate x *ᵥ d) =
      ∑ i : S, (∑ j : R, c j * rateJacobian R_rate x j i) * d i by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hterm : ∀ j : R, c j * rateJacobian R_rate x j i =
      commonReactantSign N c i * (|c j| * rateJacobian R_rate x j i) ∧
      0 ≤ |c j| * rateJacobian R_rate x j i := fun j ↦ by
    by_cases hal : 0 < N.alpha i j
    · refine ⟨?_, mul_nonneg (abs_nonneg _) ((hR.monotone_reactants x hx i j).1 hal)⟩
      by_cases hcj : c j = 0
      · simp [hcj]
      · rw [commonReactantSign_eq_realSign hcons (mem_activeReactantReactions_iff.mpr ⟨hcj, hal⟩),
          ← mul_assoc, realSign_mul_abs]
    · rw [(hR.monotone_reactants x hx i j).2 (Nat.eq_zero_of_not_pos hal)]; simp
  simp_rw [fun j ↦ (hterm j).1, ← Finset.mul_sum, mul_comm (commonReactantSign N c i), mul_assoc]
  refine mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun j _ ↦ (hterm j).2) ?_
  by_cases hi : i ∈ activeReactantSpecies N c
  · exact hperm i hi
  · rw [commonReactantSign_of_not_mem hi, zero_mul]

/-! ## Section III.D: Theorem 5 (`th.checkcvx`) — Sufficiency, Necessity, and Minimal Support -/

private lemma mem_permissibleRegion_of_c4Prime_inl {S R K : Type*} [Fintype R] [Fintype K]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ} (hC4 : SatisfiesC4Prime N C)
    (k : K) {r : R → ℝ} (hr : r ∈ cvxActiveCone C (Sum.inl k)) :
    r ∈ permissibleRegion N (C k) := by
  rw [mem_permissibleRegion_iff]; rw [mem_cvxActiveCone_iff] at hr; intro i hi
  obtain ⟨lam, hlam_nn, hcomb⟩ := ((satisfiesC4Prime_def N C).mp hC4).2 k i hi
  have hnn : 0 ≤ ((-commonReactantSign N (C k) i) • N.stoichMatrix i) ⬝ᵥ r := by
    rw [hcomb, sum_dotProduct]; refine Finset.sum_nonneg fun ℓ _ ↦ ?_
    rw [smul_dotProduct, sub_dotProduct, smul_eq_mul]
    exact mul_nonneg (hlam_nn ℓ) (sub_nonneg.mpr (hr ℓ))
  rw [smul_dotProduct, smul_eq_mul, neg_mul] at hnn
  change commonReactantSign N (C k) i * (N.stoichMatrix i ⬝ᵥ r) ≤ 0; linarith

/-- **Theorem 5 (Sufficiency, `Theorem \ref{th.checkcvx}`)**: under **AG2**, conditions **C2$'$**
and **C4$'$** unconditionally imply that $V(x) = \|C R(x)\|_\infty$ is a convex PWLR Lyapunov
function for the network family $\mathscr{N}_\Gamma$. -/
theorem theorem5_cvx_sufficiency {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K] {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    {C : Matrix K R ℝ} (hC2 : SatisfiesC2 N C) (hC4 : SatisfiesC4Prime N C) :
    IsCvxPWLRLyapunovForFamily N C := by
  obtain ⟨v, hv_pos, hΓv⟩ := N.hasPositiveFluxInKer_def.mp hAG2; rw [satisfiesC2_def] at hC2
  have hCv : C *ᵥ v = 0 := (hC2 v).mpr hΓv; rw [isCvxPWLRLyapunovForFamily_def]
  refine ⟨‹Nonempty K›, ⟨v, hv_pos, hCv⟩, fun R_rate hR ↦
    ⟨‹Nonempty K›, ⟨v, hv_pos, hCv⟩, fun x _ ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [cvxPWL_def, norm_eq_zero]; exact hC2 (R_rate x)
  · rw [cvxPwlrDot_le_iff]; intro q hq
    have hcone := mem_cvxActiveCone_iff_eq_cvxPWL.mpr hq
    have hcons := ((satisfiesC4Prime_def N C).mp hC4).1
    cases q with
    | inl k =>
        rw [fullCoeff_inl]; exact permissibleRegion_nonincreasing (hcons k) hR hx
          (mem_permissibleRegion_of_c4Prime_inl hC4 k hcone)
    | inr k =>
        have hperm := mem_permissibleRegion_of_c4Prime_inl hC4 k
          ((cvxActiveCone_swap C (Sum.inl k) (R_rate x)).mp hcone)
        rw [fullCoeff_inr]
        refine permissibleRegion_nonincreasing (hasConsistentReactantSigns_neg (hcons k)) hR hx ?_
        rw [mem_permissibleRegion_iff] at hperm ⊢; intro i hi
        have h1 := hperm i (by simpa [mem_activeReactantSpecies_iff] using hi)
        rw [commonReactantSign_neg (hcons k) i]; rw [Matrix.mulVec_neg, Pi.neg_apply, mul_neg] at h1
        linarith

private lemma shift_mem_posOrthant {R : Type*} [Finite R]
    (r : R → ℝ) {v : R → ℝ} (hv : v ∈ posOrthant R) :
    ∃ t : ℝ, 0 < t ∧ r + t • v ∈ posOrthant R := by
  let _ := Fintype.ofFinite R; let f : R → ℝ := fun j ↦ max (-r j / v j) 0
  have hsum : 0 ≤ ∑ j : R, f j := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨1 + ∑ j : R, f j, by linarith, fun j ↦ ?_⟩
  have h2 := Finset.single_le_sum (f := f) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
  have hmul : -r j < (1 + ∑ j' : R, f j') * v j :=
    (div_lt_iff₀ (hv j)).mp (by linarith [le_max_left (-r j / v j) 0])
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

/-- **Theorem 5 (Necessity of C2$'$, `Theorem \ref{th.checkcvx}`)**: if $V(x) = \|C R(x)\|_\infty$
is a convex PWLR Lyapunov function for $\mathscr{N}_\Gamma$, then $\ker C = \ker \Gamma$
unconditionally. -/
theorem satisfiesC2_of_isCvxPWLRLyapunovForFamily {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    (hLyap : IsCvxPWLRLyapunovForFamily N C) : SatisfiesC2 N C := by
  obtain ⟨_, ⟨v, hv_pos, hCv⟩, hFam⟩ := (isCvxPWLRLyapunovForFamily_def N C).mp hLyap
  rw [satisfiesC2_def]
  let D₀ : Matrix R S ℝ := Matrix.of fun j i ↦ if 0 < N.alpha i j then 1 else 0
  have hD₀_pos : ∀ i j, 0 < N.alpha i j → 0 < D₀ j i := fun i j h ↦ by simp [D₀, h]
  have hD₀_zero : ∀ i j, N.alpha i j = 0 → D₀ j i = 0 := fun i j h ↦ by simp [D₀, h]
  obtain ⟨R₀, x₀, hAdm₀, hx₀, hRx₀, -⟩ :=
    exists_admissibleKinetics_with_rate_and_jacobian N hv_pos hD₀_pos hD₀_zero
  have hΓv : N.stoichMatrix *ᵥ v = 0 := by
    have hpd := (hFam R₀ hAdm₀).posDef x₀ (posOrthant_subset_nonnegOrthant S hx₀)
    rw [hRx₀, cvxPWL_def, hCv, norm_zero] at hpd; exact hpd.mp rfl
  intro r; obtain ⟨t, -, hr'⟩ := shift_mem_posOrthant r hv_pos
  obtain ⟨R₁, x₁, hAdm₁, hx₁, hRx₁, -⟩ :=
    exists_admissibleKinetics_with_rate_and_jacobian N hr' hD₀_pos hD₀_zero
  simpa [hRx₁, cvxPWL_def, norm_eq_zero, Matrix.mulVec_add, Matrix.mulVec_smul, hCv, hΓv] using
    (hFam R₁ hAdm₁).posDef x₁ (posOrthant_subset_nonnegOrthant S hx₁)

private lemma termwise_nonpos_on_cvxActiveCone {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    (hLyap : IsCvxPWLRLyapunovForFamily N C) (k : K) {r : R → ℝ}
    (hr : r ∈ cvxActiveCone C (Sum.inl k)) {i₀ : S} {j₀ : R} (hal : 0 < N.alpha i₀ j₀) :
    C k j₀ * (N.stoichMatrix *ᵥ r) i₀ ≤ 0 := by
  classical
  have hC2 := (satisfiesC2_def N C).mp (satisfiesC2_of_isCvxPWLRLyapunovForFamily hLyap)
  obtain ⟨hneK, ⟨v, hv_pos, hCv⟩, hFam⟩ := (isCvxPWLRLyapunovForFamily_def N C).mp hLyap
  have hΓv : N.stoichMatrix *ᵥ v = 0 := (hC2 v).mp hCv
  by_contra hgt; replace hgt : 0 < C k j₀ * (N.stoichMatrix *ᵥ r) i₀ := not_le.mp hgt
  obtain ⟨t, -, hr'⟩ := shift_mem_posOrthant r hv_pos
  have hr'_cone : r + t • v ∈ cvxActiveCone C (Sum.inl k) := by
    have hfv : ∀ q : K ⊕ K, fullCoeff C q ⬝ᵥ v = 0 := fun q ↦ by
      cases q with
      | inl k' => exact congrFun hCv k'
      | inr k' => rw [fullCoeff_inr, neg_dotProduct, neg_eq_zero]; exact congrFun hCv k'
    rw [mem_cvxActiveCone_iff] at hr ⊢; intro ℓ
    simp only [dotProduct_add, dotProduct_smul, hfv, smul_zero, add_zero]; exact hr ℓ
  set d : S → ℝ := N.stoichMatrix *ᵥ r
  let rest : ℝ := ∑ p ∈ (Finset.univ : Finset (R × S)).erase (j₀, i₀),
    if 0 < N.alpha p.2 p.1 then C k p.1 * d p.2 else 0
  let M : ℝ := 1 + max (-rest) 0 / (C k j₀ * d i₀)
  have hM_pos : 0 < M := by linarith [div_nonneg (le_max_right (-rest) 0) hgt.le]
  let D : Matrix R S ℝ := Matrix.of fun j i ↦
    if 0 < N.alpha i j then (if (j, i) = (j₀, i₀) then M else 1) else 0
  have hD_pos : ∀ i j, 0 < N.alpha i j → 0 < D j i := fun i j _ ↦ by
    dsimp [D]; split_ifs <;> [exact hM_pos; exact zero_lt_one]
  have hD_zero : ∀ i j, N.alpha i j = 0 → D j i = 0 := fun i j h0 ↦ by simp [D, h0]
  obtain ⟨R_rate, xStar, hAdm, hxStar, hRx, hJac⟩ :=
    exists_admissibleKinetics_with_rate_and_jacobian N hr' hD_pos hD_zero
  have hle0 : fullCoeff C (Sum.inl k) ⬝ᵥ rateTimeDeriv N R_rate xStar ≤ 0 :=
    (le_cvxPwlrDot_of_eq C N R_rate xStar (hRx ▸
      (@mem_cvxActiveCone_iff_eq_cvxPWL K R _ _ hneK C (Sum.inl k) _).mp hr'_cone)).trans
      ((hFam R_rate hAdm).nonincreasing xStar (posOrthant_subset_nonnegOrthant S hxStar))
  have hexp : fullCoeff C (Sum.inl k) ⬝ᵥ rateTimeDeriv N R_rate xStar =
      M * (C k j₀ * d i₀) + rest := by
    rw [fullCoeff_inl, rateTimeDeriv_def, ReactionNetwork.drift_def, hRx,
      show N.stoichMatrix *ᵥ (r + t • v) = d by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hΓv, smul_zero, add_zero], hJac]
    rw [show C k ⬝ᵥ (D *ᵥ d) = ∑ p : R × S, C k p.1 * (D p.1 p.2 * d p.2) by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [← Fintype.sum_prod_type'],
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j₀, i₀))]
    refine congrArg₂ (· + ·) (by simp [D, hal]; ring) (Finset.sum_congr rfl fun p hp ↦ ?_)
    have hne : (p.1, p.2) ≠ (j₀, i₀) := by simpa using Finset.ne_of_mem_erase hp
    simp only [D, Matrix.of_apply, hne, ↓reduceIte]; split_ifs <;> ring
  have hM_mul : M * (C k j₀ * d i₀) = C k j₀ * d i₀ + max (-rest) 0 := by
    dsimp [M]; rw [add_mul, one_mul, div_mul_cancel₀ _ hgt.ne']
  linarith [le_max_left (-rest) 0]

/-- **Theorem 5 (Necessity of C4$'$, `Theorem \ref{th.checkcvx}`)**: for a well-posed network
$\mathscr{N}_\Gamma$ (**AG1--AG2**) and `HasNonemptyActiveCones C`, if $V(x) = \|C R(x)\|_\infty$
is a convex PWLR Lyapunov function for $\mathscr{N}_\Gamma$, then **C4$'$** holds. -/
theorem satisfiesC4Prime_of_isCvxPWLRLyapunovForFamily {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {C : Matrix K R ℝ} (hCones : HasNonemptyActiveCones C)
    (hLyap : IsCvxPWLRLyapunovForFamily N C) : SatisfiesC4Prime N C := by
  classical
  have hAG1 := N.noAutocatalysis_def.mp (N.isWellPosedNetwork_def.mp hN).1
  rw [hasNonemptyActiveCones_def] at hCones
  have hcons : ∀ k : K, HasConsistentReactantSigns N (C k) := by
    intro k; rw [hasConsistentReactantSigns_def]; intro i _ j₁ hj₁ j₂ hj₂
    rw [mem_activeReactantReactions_iff] at hj₁ hj₂
    by_contra hneg; replace hneg : realSign (C k j₁) * realSign (C k j₂) < 0 := not_le.mp hneg
    have hprod_neg : C k j₁ * C k j₂ < 0 := by
      rw [← realSign_mul_abs (C k j₁), ← realSign_mul_abs (C k j₂), mul_mul_mul_comm]
      exact mul_neg_of_neg_of_pos hneg (mul_pos (abs_pos.mpr hj₁.1) (abs_pos.mpr hj₂.1))
    obtain ⟨r₀, hr₀⟩ := hCones k
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hr₀)
    have hr₁_mem : r₀ + (ε / 2) • Pi.single j₁ (1 : ℝ) ∈ cvxActiveCone C (Sum.inl k) := by
      apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hle1 : ‖(Pi.single j₁ (1 : ℝ) : R → ℝ)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by by_cases hj : j = j₁ <;> simp [hj]
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ ε / 2) hle1]
    have hvanish : ∀ r ∈ cvxActiveCone C (Sum.inl k), (N.stoichMatrix *ᵥ r) i = 0 := fun r hr ↦ by
      by_contra hd_ne
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (termwise_nonpos_on_cvxActiveCone hLyap k hr hj₁.2)
          (termwise_nonpos_on_cvxActiveCone hLyap k hr hj₂.2),
        mul_neg_of_neg_of_pos hprod_neg (mul_self_pos.mpr hd_ne)]
    have h0 := hvanish r₀ (interior_subset hr₀); have h1 := hvanish _ hr₁_mem
    have hexp : (N.stoichMatrix *ᵥ (r₀ + (ε / 2) • Pi.single j₁ (1 : ℝ))) i =
        (N.stoichMatrix *ᵥ r₀) i + (ε / 2) * N.stoichMatrix i j₁ := by simp [Matrix.mulVec]
    have hst0 : N.stoichMatrix i j₁ = 0 :=
      (mul_eq_zero.mp (by linarith : (ε / 2) * N.stoichMatrix i j₁ = 0)).resolve_left (by linarith)
    have hb0 : N.beta i j₁ = 0 := (Nat.mul_eq_zero.mp (hAG1 i j₁)).resolve_left hj₁.2.ne'
    rw [ReactionNetwork.stoichMatrix_apply, hb0, Nat.cast_zero, zero_sub] at hst0
    linarith [Nat.cast_pos (α := ℝ) |>.mpr hj₁.2]
  rw [satisfiesC4Prime_def]; refine ⟨hcons, fun k i hi ↦ ?_⟩
  obtain ⟨j, hj_ne, hj_pos⟩ := mem_activeReactantSpecies_iff.mp hi
  let A : Matrix (K ⊕ K) R ℝ := Matrix.of fun ℓ ↦ fullCoeff C ℓ - C k
  let c_vec : R → ℝ := commonReactantSign N (C k) i • N.stoichMatrix i
  have himp : ∀ r : R → ℝ, A *ᵥ r ≤ 0 → c_vec ⬝ᵥ r ≤ 0 := fun r hAr ↦ by
    have hr_cone : r ∈ cvxActiveCone C (Sum.inl k) := (mem_cvxActiveCone_iff).mpr fun ℓ ↦
      sub_nonpos.mp (sub_dotProduct (fullCoeff C ℓ) (C k) r ▸
        (hAr ℓ : (fullCoeff C ℓ - C k) ⬝ᵥ r ≤ 0))
    have hterm := termwise_nonpos_on_cvxActiveCone hLyap k hr_cone hj_pos
    rw [show C k j = |C k j| * commonReactantSign N (C k) i by
      rw [commonReactantSign_eq_realSign (hcons k) (mem_activeReactantReactions_iff.mpr
        ⟨hj_ne, hj_pos⟩), mul_comm, realSign_mul_abs], mul_assoc] at hterm
    have hsign := nonpos_of_mul_nonpos_right hterm (abs_pos.mpr hj_ne)
    change commonReactantSign N (C k) i * (N.stoichMatrix i ⬝ᵥ r) ≤ 0 at hsign
    dsimp only [c_vec]; rw [smul_dotProduct, smul_eq_mul]; exact hsign
  obtain ⟨lam, hlam_nn, hAt⟩ := (A.farkas_homogeneous c_vec).mpr himp
  refine ⟨lam, hlam_nn, ?_⟩; ext j'; have hAt_j := congrFun hAt j'
  simp only [A, c_vec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hAt_j ⊢
  linarith [show (∑ ℓ : K ⊕ K, (fullCoeff C ℓ j' - C k j') * lam ℓ) =
      -(∑ ℓ : K ⊕ K, lam ℓ * (C k j' - fullCoeff C ℓ j')) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]

private lemma sum_subtype_vecSupport_eq {M E : Type*} [Fintype M] [AddCommMonoid E]
    (lam : M → ℝ) [DecidablePred (· ∈ vecSupport lam)]
    (f : {ℓ : M // ℓ ∈ vecSupport lam} → E) (F : M → E)
    (hf : ∀ s, f s = F s.1) (hzero : ∀ ℓ, ℓ ∉ vecSupport lam → F ℓ = 0) :
    (∑ s : {ℓ : M // ℓ ∈ vecSupport lam}, f s) = ∑ ℓ : M, F ℓ := by
  rw [Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun ℓ hℓ ↦ ⟨⟨ℓ, (Finset.mem_filter.mp hℓ).2⟩, Finset.mem_univ _, rfl⟩) (fun s _ ↦ hf s)]
  exact Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hn ↦
    hzero ℓ fun hs ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hs⟩)

private lemma exists_linearIndependent_conic_rep {M R : Type*} [Fintype M]
    (v : M → R → ℝ) (y : R → ℝ) :
    ∀ n : ℕ, ∀ lam : M → ℝ,
      (by classical exact (Finset.univ.filter (fun ℓ ↦ lam ℓ ≠ 0)).card = n) →
      (∀ ℓ, 0 ≤ lam ℓ) → y = ∑ ℓ : M, lam ℓ • v ℓ →
      ∃ lam' : M → ℝ, (∀ ℓ, 0 ≤ lam' ℓ) ∧ y = ∑ ℓ : M, lam' ℓ • v ℓ ∧
        LinearIndependent ℝ (fun ℓ : {ℓ : M // ℓ ∈ vecSupport lam'} ↦ v ℓ.1) := by
  classical
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lam hcard hlam_nn hy
    by_cases hli : LinearIndependent ℝ (fun ℓ : {ℓ : M // ℓ ∈ vecSupport lam} ↦ v ℓ.1)
    · exact ⟨lam, hlam_nn, hy, hli⟩
    · rw [Fintype.linearIndependent_iff] at hli; push Not at hli
      obtain ⟨g, hg0, i₀, hgi₀⟩ := hli
      let sgn : ℝ := if 0 < g i₀ then 1 else -1
      let μ : M → ℝ := fun ℓ ↦ if h : ℓ ∈ vecSupport lam then sgn * g ⟨ℓ, h⟩ else 0
      have hμ_mem : ∀ s : {ℓ : M // ℓ ∈ vecSupport lam}, μ s.1 = sgn * g s := fun s ↦ by
        have hs := s.2; dsimp [μ]; split_ifs; rfl
      have hμ_zero : ∀ ℓ, ℓ ∉ vecSupport lam → μ ℓ = 0 := fun ℓ h ↦ by dsimp [μ]; split_ifs; rfl
      have hμ_i₀ : 0 < μ i₀.1 := by
        rw [hμ_mem i₀]; dsimp [sgn]; split_ifs with hp
        · simpa using hp
        · linarith [lt_of_le_of_ne (not_lt.mp hp) hgi₀]
      have hμ_sum : ∑ ℓ : M, μ ℓ • v ℓ = 0 := by
        rw [← sum_subtype_vecSupport_eq lam (fun i ↦ (sgn * g i) • v i.1) (fun ℓ ↦ μ ℓ • v ℓ)
          (fun s ↦ by rw [hμ_mem s]) (fun ℓ h ↦ by rw [hμ_zero ℓ h, zero_smul])]
        simp_rw [mul_smul, ← Finset.smul_sum, hg0, smul_zero]
      obtain ⟨ℓStar, hℓStar_mem, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter (fun ℓ ↦ 0 < μ ℓ)) (fun ℓ ↦ lam ℓ / μ ℓ)
        ⟨i₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ_i₀⟩⟩
      have hμ_star : 0 < μ ℓStar := (Finset.mem_filter.mp hℓStar_mem).2
      let lam1 : M → ℝ := fun ℓ ↦ lam ℓ - (lam ℓStar / μ ℓStar) * μ ℓ
      have hlam1_nn : ∀ ℓ, 0 ≤ lam1 ℓ := fun ℓ ↦ by
        by_cases hpos : 0 < μ ℓ
        · have := (le_div_iff₀ hpos).mp (hmin ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
          dsimp [lam1]; linarith
        · have := mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (hlam_nn ℓStar) hμ_star.le) (not_lt.mp hpos)
          dsimp [lam1]; linarith [hlam_nn ℓ]
      have hy1 : y = ∑ ℓ : M, lam1 ℓ • v ℓ := by
        simp_rw [lam1, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hμ_sum,
          smul_zero, sub_zero]; exact hy
      have hssub : Finset.univ.filter (fun ℓ ↦ lam1 ℓ ≠ 0) ⊂
          Finset.univ.filter (fun ℓ ↦ lam ℓ ≠ 0) := by
        rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun ℓ hℓ ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
          exact fun h0 ↦ hℓ (by simp [lam1, h0, hμ_zero ℓ (by simp [h0])])
        · have hmem : ℓStar ∈ Finset.univ.filter (fun ℓ ↦ lam1 ℓ ≠ 0) := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦
              by linarith [hμ_zero ℓStar (by simp [h0])]⟩
          exact (Finset.mem_filter.mp hmem).2
            (sub_eq_zero.mpr (div_mul_cancel₀ (lam ℓStar) hμ_star.ne').symm)
      exact ih _ (hcard ▸ Finset.card_lt_card hssub) lam1 rfl hlam1_nn hy1

/-- **Minimal-Support Refinement in Theorem 5 (`Theorem \ref{th.checkcvx}`, L463)**: whenever
**C4$'$** holds, each $\lambda^{(ki)} \ge 0$ can be chosen so $\{c_k - c_\ell \mid \ell \in
\mathrm{supp}(\lambda^{(ki)})\}$ is linearly independent with inclusion-minimal support. -/
theorem satisfiesC4Prime_minimal_support {S R K : Type*} [Fintype K]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ} (hC4 : SatisfiesC4Prime N C)
    (k : K) {i : S} (hi : i ∈ activeReactantSpecies N (C k)) :
    ∃ lam : K ⊕ K → ℝ, (∀ ℓ, 0 ≤ lam ℓ) ∧
      (-commonReactantSign N (C k) i) • N.stoichMatrix i =
        ∑ ℓ : K ⊕ K, lam ℓ • (C k - fullCoeff C ℓ) ∧
      LinearIndependent ℝ (fun ℓ : {ℓ : K ⊕ K // ℓ ∈ vecSupport lam} ↦ C k - fullCoeff C ℓ.1) ∧
      ∀ lam' : K ⊕ K → ℝ, (∀ ℓ, 0 ≤ lam' ℓ) →
        (-commonReactantSign N (C k) i) • N.stoichMatrix i =
          ∑ ℓ : K ⊕ K, lam' ℓ • (C k - fullCoeff C ℓ) →
        ¬ (vecSupport lam' ⊂ vecSupport lam) := by
  classical
  obtain ⟨lam₀, hlam₀_nn, hcomb₀⟩ := ((satisfiesC4Prime_def N C).mp hC4).2 k i hi
  obtain ⟨lam, hlam_nn, hcomb, hli⟩ := exists_linearIndependent_conic_rep
    (fun ℓ : K ⊕ K ↦ C k - fullCoeff C ℓ) ((-commonReactantSign N (C k) i) • N.stoichMatrix i)
    (Finset.univ.filter (fun ℓ ↦ lam₀ ℓ ≠ 0)).card lam₀ rfl hlam₀_nn hcomb₀
  refine ⟨lam, hlam_nn, hcomb, hli, fun lam' _ hcomb' hssub ↦ ?_⟩
  obtain ⟨hsub, hnot_sub⟩ := Set.ssubset_def.mp hssub
  obtain ⟨ℓ₀, hℓ₀_in, hℓ₀_out⟩ := Set.not_subset.mp hnot_sub
  have hdiff0 : ∑ s : {ℓ : K ⊕ K // ℓ ∈ vecSupport lam},
      (lam s.1 - lam' s.1) • (C k - fullCoeff C s.1) = 0 := by
    rw [sum_subtype_vecSupport_eq lam _ (fun ℓ ↦ (lam ℓ - lam' ℓ) • (C k - fullCoeff C ℓ))
      (fun _ ↦ rfl)]
    · simp_rw [sub_smul, Finset.sum_sub_distrib, ← hcomb, ← hcomb', sub_self]
    · intro ℓ hnot; simp [not_not.mp (mt mem_vecSupport_iff.mpr hnot),
        not_not.mp (mt (fun h ↦ hsub (mem_vecSupport_iff.mpr h)) hnot)]
  have hcoeff0 :=
    Fintype.linearIndependent_iff.mp hli (fun s ↦ lam s.1 - lam' s.1) hdiff0 ⟨ℓ₀, hℓ₀_in⟩
  have hl'0 : lam' ℓ₀ = 0 := not_not.mp (mt mem_vecSupport_iff.mpr hℓ₀_out)
  exact (mem_vecSupport_iff.mp hℓ₀_in) (by linarith)

/-- **Theorem 5 (`Theorem \ref{th.checkcvx}`, Sharp Equivalence)**: for a well-posed network
$\mathscr{N}_\Gamma$ (**AG1--AG2**) and a nonempty-row matrix $C$ with `HasNonemptyActiveCones C`,
$V(x) = \|C R(x)\|_\infty$ is a convex PWLR Lyapunov function iff **C2$'$** and **C4$'$** hold. -/
theorem theorem5_checkcvx_iff {S R K : Type*} [Fintype S] [DecidableEq S]
    [Fintype R] [Fintype K] [Nonempty K]
    {N : ReactionNetwork S R} (hN : N.IsWellPosedNetwork)
    {C : Matrix K R ℝ} (hCones : HasNonemptyActiveCones C) :
    IsCvxPWLRLyapunovForFamily N C ↔ SatisfiesC2 N C ∧ SatisfiesC4Prime N C :=
  ⟨fun hLyap ↦ ⟨satisfiesC2_of_isCvxPWLRLyapunovForFamily hLyap,
    satisfiesC4Prime_of_isCvxPWLRLyapunovForFamily hN hCones hLyap⟩,
   fun ⟨hC2, hC4⟩ ↦ theorem5_cvx_sufficiency (N.isWellPosedNetwork_def.mp hN).2 hC2 hC4⟩

/-! ## Counterexample to Necessity of C4$'$ on LP-Dominated Pairwise-Independent Rows -/

/-- Reversible 3-species, 4-reaction star network $X_1 \xrightleftharpoons X_0 \xrightleftharpoons
X_2$ (`S = Fin 3`, `R = Fin 4`). -/
def starCRN : ReactionNetwork (Fin 3) (Fin 4) where
  alpha := !![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
  beta := !![0, 1, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0]

/-- Four-row matrix $C \in \mathbb{R}^{4 \times 4}$ with pairwise linearly independent rows whose
row `3` ($\frac{1}{10}[1, -1, -1, 1]$) is LP-dominated by rows `0, 1, 2`. -/
noncomputable def starRedundantMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k ↦ match k with
    | 0 => ![-2, 2, -2, 2] | 1 => ![2, -2, 0, 0] | 2 => ![0, 0, 2, -2]
    | 3 => ![(1 / 10 : ℝ), -1 / 10, -1 / 10, 1 / 10]

private def starBaseMatrix : Matrix (Fin 3) (Fin 4) ℝ := (2 : ℝ) • starCRN.stoichMatrix

private lemma starBase_apply (k : Fin 3) (j : Fin 4) :
    starBaseMatrix k j = !![-2, 2, -2, 2; 2, -2, 0, 0; 0, 0, 2, -2] k j := by
  fin_cases k <;> fin_cases j <;>
    norm_num [starBaseMatrix, starCRN, ReactionNetwork.stoichMatrix_apply]

private lemma starRedundant_castSucc (k : Fin 3) :
    starRedundantMatrix (Fin.castSucc k) = starBaseMatrix k := by
  ext j; rw [starBase_apply]; fin_cases k <;> fin_cases j <;> norm_num [starRedundantMatrix]

private lemma starBase_c4Prime : SatisfiesC4Prime starCRN starBaseMatrix := by
  have hdiag : ∀ (k : Fin 3) (j : Fin 4), 0 < starCRN.alpha k j → starBaseMatrix k j < 0 :=
    fun k j h ↦ by fin_cases k <;> fin_cases j <;> rw [starBase_apply] <;>
      first | (exfalso; revert h; decide) | norm_num
  have hoff : ∀ (k i : Fin 3) (j : Fin 4),
      k ≠ i → starBaseMatrix k j ≠ 0 → 0 < starCRN.alpha i j → 0 < starBaseMatrix k j :=
    fun k i j hki h1 h2 ↦ by fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hki | (exfalso; revert h2; decide) |
        (rw [starBase_apply] at h1 ⊢; first | (exfalso; norm_num at h1; done) | norm_num)
  have hcons : ∀ k : Fin 3, HasConsistentReactantSigns starCRN (starBaseMatrix k) := by
    intro k; rw [hasConsistentReactantSigns_def]; intro i _ j₁ hj₁ j₂ hj₂
    rw [mem_activeReactantReactions_iff] at hj₁ hj₂; by_cases hki : k = i
    · subst hki; rw [realSign_of_neg (hdiag k j₁ hj₁.2), realSign_of_neg (hdiag k j₂ hj₂.2)]
      norm_num
    · rw [realSign_of_pos (hoff k i j₁ hki hj₁.1 hj₁.2),
        realSign_of_pos (hoff k i j₂ hki hj₂.1 hj₂.2)]; norm_num
  have hwit : ∀ (k i : Fin 3) (ℓ : Fin 3 ⊕ Fin 3) (w : ℝ), 0 ≤ w →
      (-commonReactantSign starCRN (starBaseMatrix k) i) • starCRN.stoichMatrix i =
        w • (starBaseMatrix k - fullCoeff starBaseMatrix ℓ) →
      ∃ lam : Fin 3 ⊕ Fin 3 → ℝ, (∀ q, 0 ≤ lam q) ∧
        (-commonReactantSign starCRN (starBaseMatrix k) i) • starCRN.stoichMatrix i =
          ∑ q, lam q • (starBaseMatrix k - fullCoeff starBaseMatrix q) := fun k i ℓ w hw heq ↦
    ⟨Pi.single ℓ w, fun q ↦ by by_cases h : q = ℓ <;> simp [h, hw],
      by rw [Fintype.sum_eq_single ℓ fun q hne ↦ by simp [Pi.single_eq_of_ne hne],
        Pi.single_eq_same, heq]⟩
  refine (satisfiesC4Prime_def _ _).mpr ⟨hcons, fun k i hi ↦ ?_⟩
  obtain ⟨j, hj1, hj2⟩ := mem_activeReactantSpecies_iff.mp hi
  by_cases hki : k = i
  · subst hki
    have hν : commonReactantSign starCRN (starBaseMatrix k) k = -1 := by
      rw [commonReactantSign_eq_realSign (hcons k) (mem_activeReactantReactions_iff.mpr ⟨hj1, hj2⟩),
        realSign_of_neg (hdiag k j hj2)]
    refine hwit k k (Sum.inr k) (1 / 4) (by norm_num) ?_
    rw [hν, neg_neg, fullCoeff_inr, sub_neg_eq_add]; ext q; dsimp [starBaseMatrix]; ring
  · have hν : commonReactantSign starCRN (starBaseMatrix k) i = 1 := by
      rw [commonReactantSign_eq_realSign (hcons k) (mem_activeReactantReactions_iff.mpr ⟨hj1, hj2⟩),
        realSign_of_pos (hoff k i j hki hj1 hj2)]
    have hsum0 : ∀ q : Fin 4,
        starCRN.stoichMatrix 0 q + starCRN.stoichMatrix 1 q + starCRN.stoichMatrix 2 q = 0 :=
      fun q ↦ by fin_cases q <;> norm_num [starCRN, ReactionNetwork.stoichMatrix_apply]
    have hpair : ∀ (k' i' m : Fin 3),
        (∀ q, starCRN.stoichMatrix k' q + starCRN.stoichMatrix i' q +
          starCRN.stoichMatrix m q = 0) →
        commonReactantSign starCRN (starBaseMatrix k') i' = 1 →
        ∃ lam : Fin 3 ⊕ Fin 3 → ℝ, (∀ q, 0 ≤ lam q) ∧
          (-commonReactantSign starCRN (starBaseMatrix k') i') • starCRN.stoichMatrix i' =
            ∑ q, lam q • (starBaseMatrix k' - fullCoeff starBaseMatrix q) := fun k' i' m hs h1 ↦
      hwit k' i' (Sum.inr m) (1 / 2) (by norm_num) (by
        rw [h1, fullCoeff_inr, sub_neg_eq_add]; ext q; have hq := hs q
        dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, starBaseMatrix, Matrix.smul_apply]
        linarith)
    fin_cases k <;> fin_cases i
    all_goals first | exact absurd rfl hki | exact hpair 0 1 2 hsum0 hν |
      exact hpair 0 2 1 (fun q ↦ by linarith [hsum0 q]) hν |
      exact hpair 1 0 2 (fun q ↦ by linarith [hsum0 q]) hν |
      exact hpair 2 0 1 (fun q ↦ by linarith [hsum0 q]) hν |
      (exfalso; fin_cases j <;> rw [starBase_apply] at hj1 <;>
        first | (norm_num at hj1; done) | (revert hj2; decide))

private lemma abs_sum_three_le_two_max (a b M : ℝ)
    (h1 : 2 * |a| ≤ M) (h2 : 2 * |b| ≤ M) (h3 : 2 * |a + b| ≤ M) :
    |-(a + b)| + |a| + |b| ≤ M := by
  rw [abs_neg]; rcases abs_choice (a + b) with h | h <;> rcases abs_choice a with ha | ha <;>
    rcases abs_choice b with hb | hb <;> rw [h, ha, hb] <;>
    linarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b,
      le_abs_self (a + b), neg_le_abs (a + b)]

/-- **Counterexample (`Theorem \ref{th.checkcvx}` without `HasNonemptyActiveCones`)**: on
`starCRN`, `starRedundantMatrix` has pairwise linearly independent rows, satisfies
`cvxPWL C r = ∑ i, |(Γ r)_i|`, `IsCvxPWLRLyapunovForFamily`, and `SatisfiesC2`, yet fails
`HasConsistentReactantSigns` on row `3` and therefore fails `SatisfiesC4Prime`. -/
theorem theorem5_redundant_row_counterexample :
    starCRN.IsWellPosedNetwork ∧
      (∀ a b : Fin 4, a ≠ b →
        LinearIndependent ℝ ![starRedundantMatrix a, starRedundantMatrix b]) ∧
      (∀ r : Fin 4 → ℝ,
        cvxPWL starRedundantMatrix r = ∑ i : Fin 3, |(starCRN.stoichMatrix *ᵥ r) i|) ∧
      IsCvxPWLRLyapunovForFamily starCRN starRedundantMatrix ∧
      SatisfiesC2 starCRN starRedundantMatrix ∧
      ¬ HasConsistentReactantSigns starCRN (starRedundantMatrix 3) ∧
      ¬ SatisfiesC4Prime starCRN starRedundantMatrix := by
  have hWP : starCRN.IsWellPosedNetwork := by
    rw [ReactionNetwork.isWellPosedNetwork_def, ReactionNetwork.noAutocatalysis_def,
      ReactionNetwork.hasPositiveFluxInKer_def]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by ext i; fin_cases i <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, starCRN,
          ReactionNetwork.stoichMatrix_apply]⟩⟩
  have hPairLI : ∀ a b : Fin 4, a ≠ b →
      LinearIndependent ℝ ![starRedundantMatrix a, starRedundantMatrix b] := by
    intro a b hab; rw [Fintype.linearIndependent_iff]; intro g hg idx
    have h0 := congrFun hg 0; have h2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, starRedundantMatrix] at h0 h2
    fin_cases a <;> fin_cases b <;> dsimp at h0 h2 hab
    all_goals first | exact absurd rfl hab |
      ((have hg0 : g 0 = 0 := by linarith); (have hg1 : g 1 = 0 := by linarith);
       fin_cases idx <;> simp [hg0, hg1])
  have hrow3 : ∀ r : Fin 4 → ℝ,
      |(starRedundantMatrix *ᵥ r) 3| ≤ (1 / 10) * ‖starBaseMatrix *ᵥ r‖ := fun r ↦ by
    have hid : (starRedundantMatrix *ᵥ r) 3 =
        (1 / 20) * ((starBaseMatrix *ᵥ r) 1 - (starBaseMatrix *ᵥ r) 2) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, starRedundantMatrix, starBaseMatrix,
        starCRN, ReactionNetwork.stoichMatrix_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply]
      norm_num; ring
    have h1 := Real.norm_eq_abs _ ▸ norm_le_pi_norm (starBaseMatrix *ᵥ r) (1 : Fin 3)
    have h2 := Real.norm_eq_abs _ ▸ norm_le_pi_norm (starBaseMatrix *ᵥ r) (2 : Fin 3)
    rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    linarith [abs_sub ((starBaseMatrix *ᵥ r) (1 : Fin 3)) ((starBaseMatrix *ᵥ r) (2 : Fin 3))]
  have hPWL_eq_base : ∀ r : Fin 4 → ℝ, cvxPWL starRedundantMatrix r = cvxPWL starBaseMatrix r := by
    intro r; rw [cvxPWL_def, cvxPWL_def]; refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro k; rw [Real.norm_eq_abs]
      rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
      · simpa [← starRedundant_castSucc k', Matrix.mulVec] using
          norm_le_pi_norm (starBaseMatrix *ᵥ r) k'
      · have h3 := hrow3 r; have := norm_nonneg (starBaseMatrix *ᵥ r)
        change |(starRedundantMatrix *ᵥ r) 3| ≤ _ at h3 ⊢; linarith
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro k; rw [Real.norm_eq_abs]
      simpa [starRedundant_castSucc k, Matrix.mulVec] using
        norm_le_pi_norm (starRedundantMatrix *ᵥ r) (Fin.castSucc k)
  have hPWL_l1 : ∀ r : Fin 4 → ℝ,
      cvxPWL starRedundantMatrix r = ∑ i : Fin 3, |(starCRN.stoichMatrix *ᵥ r) i| := fun r ↦ by
    rw [hPWL_eq_base r, cvxPWL_def, Fin.sum_univ_three]
    set a : ℝ := (starCRN.stoichMatrix *ᵥ r) 1; set b : ℝ := (starCRN.stoichMatrix *ᵥ r) 2
    have hg0 : (starCRN.stoichMatrix *ᵥ r) 0 = -(a + b) := by
      simp only [a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four, starCRN,
        ReactionNetwork.stoichMatrix_apply]; norm_num; ring
    have hb0 : (starBaseMatrix *ᵥ r) (0 : Fin 3) = -2 * (a + b) := by
      rw [starBaseMatrix, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hg0]; ring
    have hb1 : (starBaseMatrix *ᵥ r) (1 : Fin 3) = 2 * a := by
      rw [starBaseMatrix, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hb2 : (starBaseMatrix *ᵥ r) (2 : Fin 3) = 2 * b := by
      rw [starBaseMatrix, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [hg0]; refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k; rw [Real.norm_eq_abs]
      fin_cases k <;> dsimp
      · rw [hb0, show -2 * (a + b) = -(a + b) + -(a + b) by ring]
        linarith [abs_add_le (-(a + b)) (-(a + b)), abs_add_le a b, abs_neg (a + b)]
      · rw [hb1, show 2 * a = a + ((a + b) + -b) by ring]
        linarith [abs_add_le a ((a + b) + -b), abs_add_le (a + b) (-b), abs_neg (a + b), abs_neg b]
      · rw [hb2, show 2 * b = b + ((a + b) + -a) by ring]
        linarith [abs_add_le b ((a + b) + -a), abs_add_le (a + b) (-a), abs_neg (a + b), abs_neg a]
    · have hle0 := Real.norm_eq_abs _ ▸ norm_le_pi_norm (starBaseMatrix *ᵥ r) (0 : Fin 3)
      have hle1 := Real.norm_eq_abs _ ▸ norm_le_pi_norm (starBaseMatrix *ᵥ r) (1 : Fin 3)
      have hle2 := Real.norm_eq_abs _ ▸ norm_le_pi_norm (starBaseMatrix *ᵥ r) (2 : Fin 3)
      rw [hb0, abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hle0
      rw [hb1, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hle1
      rw [hb2, abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hle2
      exact abs_sum_three_le_two_max a b ‖starBaseMatrix *ᵥ r‖ hle1 hle2 hle0
  have hC2_base : SatisfiesC2 starCRN starBaseMatrix := by
    rw [satisfiesC2_def]; intro r; simp [starBaseMatrix, Matrix.smul_mulVec]
  have hLyap_base := theorem5_cvx_sufficiency (starCRN.isWellPosedNetwork_def.mp hWP).2
    hC2_base starBase_c4Prime
  have hC2_red : SatisfiesC2 starCRN starRedundantMatrix := by
    rw [satisfiesC2_def]; intro r
    rw [← norm_eq_zero, ← cvxPWL_def, hPWL_eq_base r, cvxPWL_def, norm_eq_zero]
    exact (satisfiesC2_def _ _).mp hC2_base r
  have hLyap_red : IsCvxPWLRLyapunovForFamily starCRN starRedundantMatrix := by
    obtain ⟨_, ⟨v, hv_pos, hBv⟩, hFam_base⟩ := (isCvxPWLRLyapunovForFamily_def _ _).mp hLyap_base
    have hRv : starRedundantMatrix *ᵥ v = 0 :=
      ((satisfiesC2_def _ _).mp hC2_red v).mpr (((satisfiesC2_def _ _).mp hC2_base v).mp hBv)
    rw [isCvxPWLRLyapunovForFamily_def]
    refine ⟨inferInstance, ⟨v, hv_pos, hRv⟩, fun R_rate hR ↦
      ⟨inferInstance, ⟨v, hv_pos, hRv⟩, fun x _ ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rw [cvxPWL_def, norm_eq_zero]; exact (satisfiesC2_def _ _).mp hC2_red (R_rate x)
    · rw [cvxPwlrDot_le_iff]; intro q hq
      by_cases hker : starCRN.stoichMatrix *ᵥ R_rate x = 0
      · rw [rateTimeDeriv_def, ReactionNetwork.drift_def, hker, Matrix.mulVec_zero, dotProduct_zero]
      · have hnot3 : ∀ s : ℝ, |s| = 1 →
            s * ((starRedundantMatrix *ᵥ R_rate x) 3) ≠ cvxPWL starRedundantMatrix (R_rate x) := by
          intro s hs heq
          have habs : |(starRedundantMatrix *ᵥ R_rate x) 3| = ‖starBaseMatrix *ᵥ R_rate x‖ := by
            rw [← one_mul |(starRedundantMatrix *ᵥ R_rate x) 3|, ← hs, ← abs_mul, heq,
              hPWL_eq_base, cvxPWL_def, abs_of_nonneg (norm_nonneg _)]
          have hpos : 0 < ‖starBaseMatrix *ᵥ R_rate x‖ :=
            norm_pos_iff.mpr (mt ((satisfiesC2_def _ _).mp hC2_base (R_rate x)).mp hker)
          linarith [hrow3 (R_rate x)]
        have hbase_le := (hFam_base R_rate hR).nonincreasing x hx
        rcases q with k | k <;> rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
        · have hq' : fullCoeff starBaseMatrix (Sum.inl k') ⬝ᵥ R_rate x =
              cvxPWL starBaseMatrix (R_rate x) := by
            simpa [fullCoeff_inl, starRedundant_castSucc k', hPWL_eq_base] using hq
          simpa [fullCoeff_inl, starRedundant_castSucc k'] using
            (le_cvxPwlrDot_of_eq starBaseMatrix starCRN R_rate x hq').trans hbase_le
        · exact absurd (by simpa [Matrix.mulVec] using hq) (hnot3 1 (by norm_num))
        · have hq' : fullCoeff starBaseMatrix (Sum.inr k') ⬝ᵥ R_rate x =
              cvxPWL starBaseMatrix (R_rate x) := by
            simpa [fullCoeff_inr, starRedundant_castSucc k', hPWL_eq_base] using hq
          simpa [fullCoeff_inr, starRedundant_castSucc k'] using
            (le_cvxPwlrDot_of_eq starBaseMatrix starCRN R_rate x hq').trans hbase_le
        · exact absurd (by simpa [Matrix.mulVec, neg_dotProduct] using hq)
            (hnot3 (-1) (by norm_num))
  have hNotCons3 : ¬ HasConsistentReactantSigns starCRN (starRedundantMatrix 3) := by
    rw [hasConsistentReactantSigns_def]; intro hcons
    have h0pos : (0 : ℝ) < starRedundantMatrix 3 0 := by norm_num [starRedundantMatrix]
    have h2neg : starRedundantMatrix 3 2 < 0 := by norm_num [starRedundantMatrix]
    have hge := hcons 0 (mem_activeReactantSpecies_iff.mpr ⟨0, h0pos.ne', by decide⟩)
      0 (mem_activeReactantReactions_iff.mpr ⟨h0pos.ne', by decide⟩)
      2 (mem_activeReactantReactions_iff.mpr ⟨h2neg.ne, by decide⟩)
    rw [realSign_of_pos h0pos, realSign_of_neg h2neg] at hge; linarith
  exact ⟨hWP, hPairLI, hPWL_l1, hLyap_red, hC2_red, hNotCons3,
    fun hC4 ↦ hNotCons3 (((satisfiesC4Prime_def _ _).mp hC4).1 3)⟩

/-! ## Section V.B: Iterative Algorithm 1 and Theorem 12 (`th_alg`) -/

/-- Closure condition of Algorithm 1 (Section V.B, `\eqref{e.alg_new}`, L630--638): every
augmented vector $c_k + \nu_{ki} \gamma_i$ ($i \in I_k$) vanishes or is dominated up to scale
$\alpha \ge 1$ by some signed row $c_\ell$ of $C$. -/
def IsAlg1Closed {S R K : Type*} (N : ReactionNetwork S R) (C : Matrix K R ℝ) : Prop :=
  ∀ (k : K) (i : S), i ∈ activeReactantSpecies N (C k) →
    C k + commonReactantSign N (C k) i • N.stoichMatrix i = 0 ∨
      ∃ ℓ : K ⊕ K, ∃ α : ℝ, 1 ≤ α ∧
        fullCoeff C ℓ = α • (C k + commonReactantSign N (C k) i • N.stoichMatrix i)

lemma isAlg1Closed_def {S R K : Type*} (N : ReactionNetwork S R) (C : Matrix K R ℝ) :
    IsAlg1Closed N C ↔ ∀ (k : K) (i : S), i ∈ activeReactantSpecies N (C k) →
      C k + commonReactantSign N (C k) i • N.stoichMatrix i = 0 ∨
        ∃ ℓ : K ⊕ K, ∃ α : ℝ, 1 ≤ α ∧
          fullCoeff C ℓ = α • (C k + commonReactantSign N (C k) i • N.stoichMatrix i) := by rfl

/-- Inclusion $\mathcal{W}_0(c_k) \subseteq \mathcal{P}(c_k)$ (`Theorem \ref{th_alg}`, L1111)
whenever $C$ is closed under Algorithm 1 row augmentation. -/
theorem cvxActiveCone_subset_permissibleRegion_of_isAlg1Closed
    {S R K : Type*} [Fintype R] [Finite K] [Nonempty K]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ} (hClosed : IsAlg1Closed N C) (k : K) :
    cvxActiveCone C (Sum.inl k) ⊆ permissibleRegion N (C k) := by
  let _ := Fintype.ofFinite K; intro r hr
  have hck_nn : 0 ≤ C k ⬝ᵥ r := (mem_cvxActiveCone_iff_eq_cvxPWL.mp hr) ▸ cvxPWL_nonneg C r
  rw [mem_cvxActiveCone_iff] at hr; rw [mem_permissibleRegion_iff]; intro i hi
  change commonReactantSign N (C k) i * (N.stoichMatrix i ⬝ᵥ r) ≤ 0
  rcases hClosed k i hi with hzero | ⟨ℓ, α, hα1, hscale⟩
  · have hdot0 : (C k + commonReactantSign N (C k) i • N.stoichMatrix i) ⬝ᵥ r = 0 := by
      rw [hzero, zero_dotProduct]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at hdot0; linarith
  · have hle := hr ℓ
    rw [fullCoeff_inl, hscale, smul_dotProduct, add_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul] at hle
    exact nonpos_of_mul_nonpos_right
      (by linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - α ≤ 0) hck_nn])
      (by linarith : 0 < α)

/-- An Algorithm 1 closed matrix $C$ with consistent reactant signs satisfies **C4$'$**. -/
theorem satisfiesC4Prime_of_isAlg1Closed {S R K : Type*} [Fintype K]
    {N : ReactionNetwork S R} {C : Matrix K R ℝ}
    (hClosed : IsAlg1Closed N C) (hcons : ∀ k : K, HasConsistentReactantSigns N (C k)) :
    SatisfiesC4Prime N C := by
  classical
  rw [satisfiesC4Prime_def]; refine ⟨hcons, fun k i hi ↦ ?_⟩
  have hsing : ∀ (q : K ⊕ K) {w : ℝ}, 0 ≤ w → ∀ ℓ, 0 ≤ (Pi.single q w : K ⊕ K → ℝ) ℓ :=
    fun q w hw ℓ ↦ by by_cases h : ℓ = q <;> simp [h, hw]
  rcases hClosed k i hi with hzero | ⟨ℓ₀, α, hα1, hscale⟩
  · refine ⟨Pi.single (Sum.inr k) (1 / 2), hsing _ (by norm_num), ?_⟩
    rw [Fintype.sum_eq_single (Sum.inr k) fun ℓ hne ↦ by simp [Pi.single_eq_of_ne hne],
      Pi.single_eq_same, fullCoeff_inr]
    ext j; have hj := congrFun hzero j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, Pi.neg_apply,
      smul_eq_mul] at hj ⊢; linarith
  · have hα_pos : 0 < α := by linarith
    refine ⟨Pi.single (Sum.inr k) ((α - 1) / (2 * α)) + Pi.single ℓ₀ (1 / α),
      fun ℓ ↦ add_nonneg (hsing _ (div_nonneg (by linarith) (by linarith)) ℓ)
        (hsing _ (div_nonneg zero_le_one hα_pos.le) ℓ), ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [Fintype.sum_eq_single (Sum.inr k) fun ℓ hne ↦ by simp [Pi.single_eq_of_ne hne],
      Fintype.sum_eq_single ℓ₀ fun ℓ hne ↦ by simp [Pi.single_eq_of_ne hne],
      Pi.single_eq_same, Pi.single_eq_same, fullCoeff_inr, hscale]
    ext j; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    have hα_ne : α ≠ 0 := hα_pos.ne'; field_simp; ring

private noncomputable def insertNonzeroCollinear {R : Type*} [Fintype R]
    (w : R → ℝ) : List (R → ℝ) → List (R → ℝ)
  | [] => [w]
  | u :: rest => by
      classical
      exact if ∃ α : ℝ, α ≠ 0 ∧ w = α • u then if ‖u‖ < ‖w‖ then w :: rest else u :: rest
      else u :: insertNonzeroCollinear w rest

private noncomputable def insertCollinearMax {R : Type*} [Fintype R]
    (rows : List (R → ℝ)) (w : R → ℝ) : List (R → ℝ) := by
  classical
  exact if w = 0 then rows else insertNonzeroCollinear w rows

private def rowScore {R : Type*} [Fintype R] (rows : List (R → ℝ)) : ℝ :=
  (rows.map fun u ↦ 1 + ‖u‖).sum

private lemma insertCollinearMax_mem {R : Type*} [Fintype R]
    (rows : List (R → ℝ)) (w u : R → ℝ) (hu : u ∈ insertCollinearMax rows w) :
    u ∈ rows ∨ u = w := by
  dsimp [insertCollinearMax] at hu; split_ifs at hu
  · exact Or.inl hu
  · induction rows with
    | nil => rcases List.mem_singleton.mp hu with rfl; exact Or.inr rfl
    | cons v tl ih =>
        dsimp [insertNonzeroCollinear] at hu; split_ifs at hu
        · exact (List.mem_cons.mp hu).elim Or.inr fun h ↦ Or.inl (List.mem_cons_of_mem v h)
        · exact Or.inl hu
        · exact (List.mem_cons.mp hu).elim (fun h ↦ Or.inl (h ▸ List.mem_cons_self ..))
            fun h ↦ (ih h).imp (List.mem_cons_of_mem v) id

private lemma foldl_insertCollinearMax_score {R : Type*} [Fintype R] (ws rows : List (R → ℝ)) :
    rowScore rows ≤ rowScore (ws.foldl insertCollinearMax rows) ∧
      (ws.foldl insertCollinearMax rows = rows → ∀ w ∈ ws, insertCollinearMax rows w = rows) := by
  have h1step : ∀ (rs : List (R → ℝ)) (w : R → ℝ),
      rowScore rs ≤ rowScore (insertCollinearMax rs w) ∧
        (rowScore (insertCollinearMax rs w) = rowScore rs → insertCollinearMax rs w = rs) := by
    intro rs w; dsimp [insertCollinearMax]; split_ifs
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · induction rs with
      | nil => refine ⟨?_, fun h ↦ ?_⟩ <;> simp only [rowScore, insertNonzeroCollinear,
          List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero] at * <;>
          linarith [norm_nonneg w]
      | cons u rest ih =>
          dsimp [insertNonzeroCollinear]; split_ifs
          · refine ⟨?_, fun h ↦ ?_⟩ <;>
              simp only [rowScore, List.map_cons, List.sum_cons] at * <;> linarith
          · exact ⟨le_rfl, fun _ ↦ rfl⟩
          · dsimp [rowScore] at ih ⊢; simp only [List.map_cons, List.sum_cons] at ih ⊢
            exact ⟨by linarith [ih.1], fun h ↦ by rw [ih.2 (by linarith)]⟩
  induction ws generalizing rows with
  | nil => exact ⟨le_rfl, fun _ _ h ↦ by cases h⟩
  | cons w rest ih =>
      dsimp only [List.foldl]; have hp1 := h1step rows w; have hp2 := ih (insertCollinearMax rows w)
      refine ⟨hp1.1.trans hp2.1, fun heq v hv ↦ ?_⟩
      have hw_eq := hp1.2 (le_antisymm ((congrArg rowScore heq) ▸ hp2.1) hp1.1)
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact hw_eq
      · rw [hw_eq] at hp2; exact hp2.2 (by rwa [hw_eq] at heq) v hmem

private lemma foldl_insertCollinearMax_dotProduct_zero {R : Type*} [Fintype R]
    (ws rows : List (R → ℝ)) {r : R → ℝ}
    (hrows : ∀ u ∈ rows, u ⬝ᵥ r = 0) (hws : ∀ w ∈ ws, w ⬝ᵥ r = 0) :
    ∀ u ∈ ws.foldl insertCollinearMax rows, u ⬝ᵥ r = 0 := by
  induction ws generalizing rows with
  | nil => exact hrows
  | cons w rest ih =>
      refine ih (insertCollinearMax rows w) (fun u hu ↦ (insertCollinearMax_mem rows w u hu).elim
        (hrows u) fun h ↦ h ▸ hws w (List.mem_cons_self ..))
        (fun v hv ↦ hws v (List.mem_cons_of_mem w hv))

private lemma exists_scale_of_insertCollinearMax_eq {R : Type*} [Fintype R]
    {rows : List (R → ℝ)} {w : R → ℝ} (heq : insertCollinearMax rows w = rows) :
    w = 0 ∨ ∃ u ∈ rows, ∃ β : ℝ, 1 ≤ |β| ∧ u = β • w := by
  dsimp [insertCollinearMax] at heq; split_ifs at heq with hw0
  · exact Or.inl hw0
  · right
    have hmem : ∃ u ∈ rows, ∃ α : ℝ, α ≠ 0 ∧ w = α • u ∧ ‖w‖ ≤ ‖u‖ := by
      induction rows with
      | nil => simp [insertNonzeroCollinear] at heq
      | cons u rest ih =>
          dsimp [insertNonzeroCollinear] at heq; split_ifs at heq with hcol hlt
          · exact absurd ((List.cons.inj heq).1 ▸ hlt) (lt_irrefl _)
          · obtain ⟨α, hα, hwu⟩ := hcol
            exact ⟨u, List.mem_cons_self .., α, hα, hwu, not_lt.mp hlt⟩
          · obtain ⟨v, hv, α, hα, hwu, hle⟩ := ih (List.cons.inj heq).2
            exact ⟨v, List.mem_cons_of_mem u hv, α, hα, hwu, hle⟩
    obtain ⟨u, hu, α, hα, hwu, hle⟩ := hmem
    refine ⟨u, hu, α⁻¹, ?_, hwu ▸ (inv_smul_smul₀ hα u).symm⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    rw [hwu, norm_smul, Real.norm_eq_abs] at hw_pos hle
    have hu_pos : 0 < ‖u‖ := pos_of_mul_pos_right hw_pos (abs_nonneg α)
    rw [abs_inv]
    exact (one_le_inv₀ (abs_pos.mpr hα)).mpr (le_of_mul_le_mul_right (by simpa using hle) hu_pos)

private noncomputable def alg1RowCands {S R : Type*} [Fintype S]
    (N : ReactionNetwork S R) (c : R → ℝ) : List (R → ℝ) :=
  (List.ofFn (Fintype.equivFin S).symm).map fun i ↦ c + commonReactantSign N c i • N.stoichMatrix i

/-- Single-row augmentation & collinear-pair elimination step of Algorithm 1 (Section V.B,
`\eqref{e.alg_new}`, L630, L636--637). -/
noncomputable def alg1AugmentRow {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (st : Σ m : ℕ, Matrix (Fin m) R ℝ) (c : R → ℝ) :
    Σ m : ℕ, Matrix (Fin m) R ℝ := by
  classical
  let rows₀ : List (R → ℝ) := List.ofFn st.2
  let rows₁ : List (R → ℝ) := (alg1RowCands N c).foldl insertCollinearMax rows₀
  exact if rows₁ = rows₀ then st else ⟨rows₁.length, Matrix.of fun k ↦ rows₁.get k⟩

private noncomputable def alg1StepCands {S R : Type*} [Fintype S]
    (N : ReactionNetwork S R) (st : Σ m : ℕ, Matrix (Fin m) R ℝ) : List (R → ℝ) :=
  (List.ofFn st.2).flatMap (alg1RowCands N)

private noncomputable def alg1StepRows {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (st : Σ m : ℕ, Matrix (Fin m) R ℝ) : List (R → ℝ) :=
  (alg1StepCands N st).foldl insertCollinearMax (List.ofFn st.2)

/-- One sweep of Algorithm 1 augmenting rows of `st` via `\eqref{e.alg_new}` and eliminating
linearly dependent row pairs (Steps 2--3, L636--637). -/
noncomputable def alg1Step {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) (st : Σ m : ℕ, Matrix (Fin m) R ℝ) :
    Σ m : ℕ, Matrix (Fin m) R ℝ := by
  classical
  exact if alg1StepRows N st = List.ofFn st.2 then st
  else ⟨(alg1StepRows N st).length, Matrix.of fun k ↦ (alg1StepRows N st).get k⟩

/-- Bounded-iteration **Algorithm 1** (Section V.B, Steps 1--5, L633--641) starting from $C_0$
with maximum iteration bound `maxIter`. -/
noncomputable def alg1Iter {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) {m₀ : ℕ} (C₀ : Matrix (Fin m₀) R ℝ) (maxIter : ℕ) :
    ℕ → Σ m : ℕ, Matrix (Fin m) R ℝ
  | 0 => ⟨m₀, C₀⟩
  | k + 1 =>
      if k < maxIter then alg1Step N (alg1Iter N C₀ maxIter k) else alg1Iter N C₀ maxIter k

@[simp]
lemma alg1Iter_zero {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) {m₀ : ℕ} (C₀ : Matrix (Fin m₀) R ℝ) (maxIter : ℕ) :
    alg1Iter N C₀ maxIter 0 = ⟨m₀, C₀⟩ := by rfl

lemma alg1Iter_succ {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) {m₀ : ℕ} (C₀ : Matrix (Fin m₀) R ℝ) (maxIter k : ℕ) :
    alg1Iter N C₀ maxIter (k + 1) =
      if k < maxIter then alg1Step N (alg1Iter N C₀ maxIter k)
      else alg1Iter N C₀ maxIter k := by rfl

lemma alg1Iter_succ_of_lt {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) {m₀ : ℕ} (C₀ : Matrix (Fin m₀) R ℝ) {maxIter k : ℕ}
    (hk : k < maxIter) :
    alg1Iter N C₀ maxIter (k + 1) = alg1Step N (alg1Iter N C₀ maxIter k) := by
  rw [alg1Iter_succ]; split_ifs; rfl

private lemma insertNonzeroCollinear_eq_self {R : Type*} [Fintype R]
    {rows : List (R → ℝ)} {w : R → ℝ}
    (hex : ∃ u ∈ rows, ∃ α : ℝ, α ≠ 0 ∧ w = α • u)
    (hle : ∀ u ∈ rows, ∀ α : ℝ, α ≠ 0 → w = α • u → ‖w‖ ≤ ‖u‖) :
    insertNonzeroCollinear w rows = rows := by
  induction rows with
  | nil => obtain ⟨_, hu, _⟩ := hex; cases hu
  | cons u rest ih =>
      dsimp [insertNonzeroCollinear]; split_ifs with hcol hlt
      · obtain ⟨α, hα, hwu⟩ := hcol
        exact absurd hlt (not_lt.mpr (hle u (List.mem_cons_self ..) α hα hwu))
      · rfl
      · congr 1
        refine ih ?_ fun v hv ↦ hle v (List.mem_cons_of_mem u hv)
        obtain ⟨v, hv, α, hα, hwu⟩ := hex
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd ⟨α, hα, hwu⟩ hcol
        · exact ⟨v, hv', α, hα, hwu⟩

private lemma foldl_eq_self_of_forall {α β : Type*} (f : α → β → α) (a : α) (ws : List β)
    (h : ∀ w ∈ ws, f a w = a) : ws.foldl f a = a := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
      simp only [List.foldl_cons, h w (List.mem_cons_self ..)]
      exact ih fun v hv ↦ h v (List.mem_cons_of_mem w hv)

/-- If `st.2` is closed under Algorithm 1 augmentation (`IsAlg1Closed`) and has pairwise
non-collinear nonzero rows, then `st` is a fixed point of `alg1Step`. -/
theorem alg1Step_eq_self_of_isAlg1Closed {S R : Type*} [Fintype S] [Fintype R]
    {N : ReactionNetwork S R} {st : Σ m : ℕ, Matrix (Fin m) R ℝ}
    (hClosed : IsAlg1Closed N st.2)
    (hIndep : ∀ k₁ k₂ : Fin st.1, k₁ ≠ k₂ → ∀ α : ℝ, α ≠ 0 → st.2 k₁ ≠ 0 →
      st.2 k₁ ≠ α • st.2 k₂) :
    alg1Step N st = st := by
  classical
  have hrows : alg1StepRows N st = List.ofFn st.2 := by
    refine foldl_eq_self_of_forall insertCollinearMax (List.ofFn st.2) (alg1StepCands N st) ?_
    intro w hw
    obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hw
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hi
    set w' : R → ℝ := st.2 k + commonReactantSign N (st.2 k) i • N.stoichMatrix i
    dsimp [insertCollinearMax]; split_ifs with hw0
    · rfl
    · have hdom : ∃ (r : Fin st.1) (β : ℝ), 1 ≤ |β| ∧ st.2 r = β • w' := by
        by_cases hact : i ∈ activeReactantSpecies N (st.2 k)
        · rcases hClosed k i hact with hzero | ⟨ℓ, α, hα1, hscale⟩
          · exact absurd hzero hw0
          · rcases ℓ with r | r
            · refine ⟨r, α, ?_, by rwa [fullCoeff_inl] at hscale⟩
              rwa [abs_of_nonneg (zero_le_one.trans hα1)]
            · refine ⟨r, -α, ?_, ?_⟩
              · rw [abs_neg, abs_of_nonneg (zero_le_one.trans hα1)]; exact hα1
              · rw [fullCoeff_inr] at hscale
                calc st.2 r = -(-st.2 r) := (neg_neg _).symm
                  _ = -(α • w') := by rw [hscale]
                  _ = (-α) • w' := (neg_smul α w').symm
        · refine ⟨k, 1, by norm_num, ?_⟩
          simp [w', commonReactantSign_of_not_mem hact]
      obtain ⟨r, β, hβ1, hr_eq⟩ := hdom
      have hβ_ne : β ≠ 0 := by intro h0; rw [h0, abs_zero] at hβ1; norm_num at hβ1
      have hr_ne : st.2 r ≠ 0 :=
        fun h0 ↦ hw0 ((smul_eq_zero.mp (hr_eq.symm.trans h0)).resolve_left hβ_ne)
      have hw'_eq : w' = β⁻¹ • st.2 r := by rw [hr_eq, inv_smul_smul₀ hβ_ne]
      have hnorm_le : ‖w'‖ ≤ ‖st.2 r‖ := by
        rw [hr_eq, norm_smul, Real.norm_eq_abs]
        exact le_mul_of_one_le_left (norm_nonneg w') hβ1
      refine insertNonzeroCollinear_eq_self
        ⟨st.2 r, List.mem_ofFn.mpr ⟨r, rfl⟩, β⁻¹, inv_ne_zero hβ_ne, hw'_eq⟩ ?_
      intro u hu α hα hwu
      obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hu
      have hrk' : st.2 r = (β * α) • st.2 k' := by rw [hr_eq, hwu, smul_smul]
      have heq_idx : r = k' := by
        by_contra hne
        exact hIndep r k' hne (β * α) (mul_ne_zero hβ_ne hα) hr_ne hrk'
      exact heq_idx ▸ hnorm_le
  dsimp only [alg1Step]; split_ifs; rfl

/-- Kernel inclusion invariant $\ker \Gamma \subseteq \ker C_0 \implies \ker \Gamma \subseteq
\ker C_k$ across all iterations of Algorithm 1 (Section V.B L635, L1114). -/
theorem alg1Iter_ker_subset {S R : Type*} [Fintype S] [Fintype R]
    (N : ReactionNetwork S R) {m₀ : ℕ} (C₀ : Matrix (Fin m₀) R ℝ) (maxIter : ℕ)
    (hker₀ : ∀ r : R → ℝ, N.stoichMatrix *ᵥ r = 0 → C₀ *ᵥ r = 0) :
    ∀ (k : ℕ) (r : R → ℝ), N.stoichMatrix *ᵥ r = 0 → (alg1Iter N C₀ maxIter k).2 *ᵥ r = 0 := by
  classical
  have hstep_ker : ∀ (st : Σ m : ℕ, Matrix (Fin m) R ℝ) {r : R → ℝ},
      N.stoichMatrix *ᵥ r = 0 → st.2 *ᵥ r = 0 → (alg1Step N st).2 *ᵥ r = 0 := by
    intro st r hΓr hst; by_cases heq : alg1StepRows N st = List.ofFn st.2
    · rw [show alg1Step N st = st by dsimp only [alg1Step]; split_ifs; rfl]; exact hst
    · rw [show alg1Step N st =
          ⟨(alg1StepRows N st).length, Matrix.of fun k ↦ (alg1StepRows N st).get k⟩ by
        dsimp only [alg1Step]; split_ifs; rfl]
      ext idx; change (alg1StepRows N st).get idx ⬝ᵥ r = 0
      refine foldl_insertCollinearMax_dotProduct_zero _ _ ?_ ?_ _ (List.get_mem _ idx)
      · intro u hu; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu; exact congrFun hst j
      · intro w hw; obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hw
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hi; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
        have hj : st.2 j ⬝ᵥ r = 0 := congrFun hst j
        have hi0 : N.stoichMatrix i ⬝ᵥ r = 0 := congrFun hΓr i
        rw [add_dotProduct, smul_dotProduct, hj, hi0, smul_zero, add_zero]
  intro k; induction k with
  | zero => exact hker₀
  | succ k ih =>
      intro r hΓr; by_cases hk : k < maxIter
      · rw [show alg1Iter N C₀ maxIter (k + 1) = alg1Step N (alg1Iter N C₀ maxIter k) by
          dsimp only [alg1Iter]; split_ifs; rfl]; exact hstep_ker _ hΓr (ih r hΓr)
      · rw [show alg1Iter N C₀ maxIter (k + 1) = alg1Iter N C₀ maxIter k by
          dsimp only [alg1Iter]; split_ifs; rfl]; exact ih r hΓr

/-- Any fixed point `alg1Step N st = st` (Step 4 termination $C_k = C_{k-1}$) satisfies
`IsAlg1Closed N st.2`. -/
theorem isAlg1Closed_of_alg1Step_eq {S R : Type*} [Fintype S] [Fintype R]
    {N : ReactionNetwork S R} {st : Σ m : ℕ, Matrix (Fin m) R ℝ}
    (hfix : alg1Step N st = st) : IsAlg1Closed N st.2 := by
  classical
  have hrows_eq : alg1StepRows N st = List.ofFn st.2 := by
    by_contra hne
    have hstep : alg1Step N st =
        ⟨(alg1StepRows N st).length, Matrix.of fun k ↦ (alg1StepRows N st).get k⟩ := by
      dsimp only [alg1Step]; split_ifs; rfl
    have hfn_eq := congrArg (fun s : Σ m : ℕ, Matrix (Fin m) R ℝ ↦ List.ofFn s.2)
      (hfix.symm.trans hstep)
    change List.ofFn st.2 =
        List.ofFn (fun k : Fin (alg1StepRows N st).length ↦ (alg1StepRows N st).get k) at hfn_eq
    rw [List.ofFn_get] at hfn_eq; exact hne hfn_eq.symm
  have hall := (foldl_insertCollinearMax_score (alg1StepCands N st) (List.ofFn st.2)).2 hrows_eq
  intro k i _
  have hw_mem : st.2 k + commonReactantSign N (st.2 k) i • N.stoichMatrix i ∈
      alg1StepCands N st :=
    List.mem_flatMap.mpr ⟨st.2 k, List.mem_ofFn.mpr ⟨k, rfl⟩, List.mem_map.mpr
      ⟨i, List.mem_ofFn.mpr ⟨Fintype.equivFin S i, (Fintype.equivFin S).symm_apply_apply i⟩, rfl⟩⟩
  rcases exists_scale_of_insertCollinearMax_eq (hall _ hw_mem) with hw0 | ⟨u, hu, β, hβ, huw⟩
  · exact Or.inl hw0
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hu
    rcases le_or_gt 0 β with hβ_nn | hβ_neg
    · rw [abs_of_nonneg hβ_nn] at hβ; exact Or.inr ⟨Sum.inl r, β, hβ, huw⟩
    · rw [abs_of_neg hβ_neg] at hβ
      exact Or.inr ⟨Sum.inr r, -β, hβ, by rw [fullCoeff_inr, huw, neg_smul, smul_add]⟩

/-- For any matrix with pairwise non-collinear nonzero rows, being a fixed point of `alg1Step`
is equivalent to `IsAlg1Closed`. -/
theorem alg1Step_eq_self_iff_isAlg1Closed {S R : Type*} [Fintype S] [Fintype R]
    {N : ReactionNetwork S R} {st : Σ m : ℕ, Matrix (Fin m) R ℝ}
    (hIndep : ∀ k₁ k₂ : Fin st.1, k₁ ≠ k₂ → ∀ α : ℝ, α ≠ 0 → st.2 k₁ ≠ 0 →
      st.2 k₁ ≠ α • st.2 k₂) :
    alg1Step N st = st ↔ IsAlg1Closed N st.2 :=
  ⟨isAlg1Closed_of_alg1Step_eq, fun h ↦ alg1Step_eq_self_of_isAlg1Closed h hIndep⟩

/-- **Theorem 12 (`Theorem \ref{th_alg}`, Section V.B L645--646)**: if Algorithm 1 terminates at
iteration $k < N$ on a matrix $C$ with nonempty row set, consistent reactant signs, and **C2$'$**,
then $V(x) = \|C R(x)\|_\infty$ is a convex PWLR Lyapunov function for $\mathscr{N}_\Gamma$. -/
theorem theorem12_alg {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    {N : ReactionNetwork S R} (hAG2 : N.HasPositiveFluxInKer)
    {m₀ : ℕ} (C₀ : Matrix (Fin m₀) R ℝ) (maxIter k : ℕ) (hk : k < maxIter)
    (hterm : alg1Iter N C₀ maxIter (k + 1) = alg1Iter N C₀ maxIter k)
    [Nonempty (Fin (alg1Iter N C₀ maxIter k).1)]
    (hC2 : SatisfiesC2 N (alg1Iter N C₀ maxIter k).2)
    (hcons : ∀ r : Fin (alg1Iter N C₀ maxIter k).1,
      HasConsistentReactantSigns N ((alg1Iter N C₀ maxIter k).2 r)) :
    IsCvxPWLRLyapunovForFamily N (alg1Iter N C₀ maxIter k).2 := by
  have h1 : alg1Iter N C₀ maxIter (k + 1) = alg1Step N (alg1Iter N C₀ maxIter k) := by
    dsimp only [alg1Iter]; split_ifs; rfl
  exact theorem5_cvx_sufficiency hAG2 hC2
    (satisfiesC4Prime_of_isAlg1Closed (isAlg1Closed_of_alg1Step_eq (h1.symm.trans hterm)) hcons)

end Papers.arxiv_1407_0662
