module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v7, https://arxiv.org/abs/1407.3343v7. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.GeneralizedQStirling
public import Papers.arxiv_1407_3343.PreWeightRook
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Real-Parameter Generalized $q$-Stirling Identities and Rook Factorization

This module extends the generalized $q$-Stirling identities of Section 2, the word normal-ordering
composition formulas of Section 3, and Goldman--Haglund's rook factorization theorem to real
parameters $s \in \mathbb{R}$ (`0 < q`), together with the $q \to 1$ limit of `[x]_q`, following
Sections 2 and 5 of Corcino, Celeste, and Gonzales (`arXiv:1407.3343v7`), proved under standard
Lean axioms.

## Main declarations

- `tendsto_qIntReal_one`, `tendsto_qIntReal_nhdsWithin_Iio_one`, `qIntReal_neg`,
  `qIntReal_sub_eq_rpow_mul`, `qIntReal_mul`, `qIntReal_ne_zero`, `qIntReal_eq_zero_iff`.
- `realRookNumber_eq_pow_mul_one`, `realGenQStirlingSecond_natCast_eq`,
  `realGenQStirlingSecond_self`, `realWordGenQStirling` (+ APIs).
- `genStirlingA_realStirlingWeight`, `realGenQStirlingSecond_bnkrec`,
  `realGenQStirlingSecond_eq_sum_tildeQStirling`,
  `realGenQStirlingSecond_one_left_eq_sum_stirling`, `realGenQStirlingFirst`,
  `sum_realGenQStirlingSecond_mul_first`, `sum_realGenQStirlingFirst_mul_second`,
  `realGenQStirlingSecond_recx`, `realGenQStirlingSecond_recy`, `realGenQStirlingSecond_recz`,
  `sub_one_pow_mul_realGenQStirlingSecond_eq_sum_qBinom`, `realGenQStirlingSecond_eq_sum_qBinom`.
- `realWordGamma`, `prependConstCols`, `realRookNumber_prependConstCols`,
  `realWordGenQStirling_eq_sum_realWordGamma`, `realGenQStirlingSecond_eq_sum_qBinom_prod`,
  `realRookNumber_factorization`, `realWordOmega_eq_sum_realWordGenQStirling`.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v7`), Sections 2 and 5 (Eq. (30)).

## Formalization Notes

- For Corollary 6 (`main.tex:227-232`, `arXiv:1407.3343v7`), `realGenQStirlingSecond_recx`
  requires `1 ≤ k` (Eq. (16)) and `realGenQStirlingSecond_recz` requires `k < n` (Eq. (18)).
- For Corollary 11, Eq. (28) (`main.tex:365-369`, `arXiv:1407.3343v7`),
  `realGenQStirlingSecond_eq_sum_qBinom_prod` enforces the binary-composition constraint
  $j_i \le 1$ (encoding `1 ≤ n` and `k ≤ n` as tuple/sum bounds over `0 < q`).
- For Corollary 8 (`main.tex:261-270`, `arXiv:1407.3343v7`), `realGenQStirlingSecond_eq_sum_qBinom`
  uses the complete triple sum $k \le t_1 \le t_2 \le t_3 \le n$ (and `0 < q`).
-/

public section

namespace Papers.arxiv_1407_3343

section RealQAnalogueLimitsAndAlgebra

/-- Limit $[x]_q \to x$ as $q \to 1$. -/
theorem tendsto_qIntReal_one (x : ℝ) :
    Filter.Tendsto (fun q ↦ qIntReal q x) (nhds 1) (nhds x) := by
  have hd : HasDerivAt (fun q : ℝ ↦ q ^ x) (x * 1 ^ (x - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  simp only [Real.one_rpow, mul_one] at hd
  have hw : Filter.Tendsto (fun q ↦ qIntReal q x) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds x) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd).congr'
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun q hq ↦ ?_))
    dsimp only; rw [slope_def_field, Real.one_rpow, qIntReal_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Set.mem_compl_singleton_iff.mp hq)]
  have hc : ContinuousWithinAt (fun q ↦ qIntReal q x) {(1 : ℝ)}ᶜ 1 := by
    rw [ContinuousWithinAt, qIntReal_one_left]; exact hw
  simpa [qIntReal_one_left] using (continuousWithinAt_compl_self.mp hc).tendsto

/-- Left-hand limit $[x]_q \to x$ as $q \to 1^-$. -/
theorem tendsto_qIntReal_nhdsWithin_Iio_one (x : ℝ) :
    Filter.Tendsto (fun q ↦ qIntReal q x) (nhdsWithin 1 (Set.Iio 1)) (nhds x) :=
  (tendsto_qIntReal_one x).mono_left nhdsWithin_le_nhds

private lemma rpow_ne_one_of_pos {q x : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (hx : x ≠ 0) :
    q ^ x ≠ 1 := by
  rcases lt_or_gt_of_ne hq1 with hqlt | hqgt <;> rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · exact ne_of_gt ((Real.one_lt_rpow_iff_of_pos hq).mpr (Or.inr ⟨hqlt, hxlt⟩))
  · exact ne_of_lt ((Real.rpow_lt_one_iff_of_pos hq).mpr (Or.inr ⟨hqlt, hxgt⟩))
  · exact ne_of_lt ((Real.rpow_lt_one_iff_of_pos hq).mpr (Or.inl ⟨hqgt, hxlt⟩))
  · exact ne_of_gt ((Real.one_lt_rpow_iff_of_pos hq).mpr (Or.inl ⟨hqgt, hxgt⟩))

/-- Negation identity $[-x]_q = -q^{-x}[x]_q$ for `0 < q`. -/
theorem qIntReal_neg {q : ℝ} (hq : 0 < q) (x : ℝ) :
    qIntReal q (-x) = -q ^ (-x) * qIntReal q x := by
  rw [qIntReal_def, qIntReal_def]; split_ifs with hq1
  · subst hq1; simp
  · have hqx := (Real.rpow_pos_of_pos hq x).ne'; have hsub := sub_ne_zero.mpr hq1
    rw [Real.rpow_neg hq.le]; field_simp; ring

/-- Difference identity $[b - c]_q = q^{b - 1} ([b]_{1/q} - [c]_{1/q})$ for `0 < q`. -/
theorem qIntReal_sub_eq_rpow_mul {q : ℝ} (hq : 0 < q) (b c : ℝ) :
    qIntReal q (b - c) = q ^ (b - 1) * (qIntReal q⁻¹ b - qIntReal q⁻¹ c) := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · have hqi1 : q⁻¹ ≠ 1 := fun h ↦ hq1 (inv_eq_one.mp h)
    have hq0 := hq.ne'; have hs := sub_ne_zero.mpr hq1; have hsi := sub_ne_zero.mpr hqi1
    have hqb := (Real.rpow_pos_of_pos hq b).ne'; have hqc := (Real.rpow_pos_of_pos hq c).ne'
    rw [qIntReal_def, qIntReal_def, qIntReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hqi1, ite_eq_right_iff.mpr fun h ↦ absurd h hqi1,
      Real.rpow_sub hq, Real.rpow_sub hq, Real.inv_rpow hq.le, Real.inv_rpow hq.le, Real.rpow_one]
    field_simp; ring

/-- Product identity $[a b]_q = [a]_q [b]_{q^a}$ for `0 < q`. -/
theorem qIntReal_mul {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    qIntReal q (a * b) = qIntReal q a * qIntReal (q ^ a) b := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · by_cases ha : a = 0
    · subst ha; simp
    · have hqa1 := rpow_ne_one_of_pos hq hq1 ha
      have hsub1 := sub_ne_zero.mpr hq1; have hsuba := sub_ne_zero.mpr hqa1
      rw [qIntReal_def, qIntReal_def, qIntReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hq1, ite_eq_right_iff.mpr fun h ↦ absurd h hqa1,
        ← Real.rpow_mul hq.le]; field_simp

/-- Nonvanishing of $[x]_q$ for `0 < q` and `x ≠ 0`. -/
theorem qIntReal_ne_zero {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : x ≠ 0) : qIntReal q x ≠ 0 := by
  rw [qIntReal_def]; split_ifs with hq1
  · exact hx
  · exact div_ne_zero (sub_ne_zero.mpr (rpow_ne_one_of_pos hq hq1 hx)) (sub_ne_zero.mpr hq1)
/-- Characterization of `[x]_q = 0` for `0 < q`. -/
@[simp, grind =] lemma qIntReal_eq_zero_iff {q : ℝ} (hq : 0 < q) (x : ℝ) :
    qIntReal q x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact qIntReal_ne_zero hq hx h, fun h ↦ by subst h; simp⟩
end RealQAnalogueLimitsAndAlgebra

section RealRookHomogeneityAndWordStirling
private lemma ferrersBoard_eq_cons {B : FerrersBoard} {n : ℕ} (hn : B.numCols = n + 1) :
    ∃ (H : ℕ) (B' : FerrersBoard) (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H),
      B = FerrersBoard.cons H B' hH := by
  let H := B.colHeight ⟨0, by omega⟩
  let B' : FerrersBoard :=
    { numCols := n, colHeight := fun c ↦ B.colHeight ⟨c.val + 1, by omega⟩
      colHeight_anti := fun _ _ hab ↦
        B.colHeight_anti (Fin.mk_le_mk.mpr (Nat.add_le_add_right hab 1)) }
  refine ⟨H, B', fun _ ↦ B.colHeight_anti (Fin.mk_le_mk.mpr (Nat.zero_le _)),
    FerrersBoard.ext_of_eq (by simp [hn, B']) fun c ↦ ?_⟩
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (n + 1), c = c₀.cast hn.symm := ⟨c.cast hn, by ext; rfl⟩
  induction c₀ using Fin.cases <;> rfl
private lemma realRookNumber_nil_zero_local (s h q : ℝ) :
    realRookNumber (boardOfWord []) s h q 0 = 1 := by
  let u : Unique (ColPlacement (boardOfWord [])) :=
    { default := fun c ↦ Fin.elim0 c, uniq := fun _ ↦ funext fun c ↦ Fin.elim0 c }
  rw [realRookNumber_def, realRookNumberWith_def, Finset.filter_true_of_mem (fun _ _ ↦ by
    simp [ColPlacement.numRooks_def, boardOfWord_numCols]),
    Fintype.sum_eq_single u.default fun rc hne ↦ absurd (u.uniq rc) hne]
  simp [preWeightTotalWith_def, boardOfWord_numCols]
/-- Homogeneity of `realRookNumber` in `h`:
$R_{s, h, q}[B, k] = h^k R_{s, 1, q}[B, k]$ for `0 < q`. -/
theorem realRookNumber_eq_pow_mul_one (B : FerrersBoard) (s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realRookNumber B s h q k = h ^ k * realRookNumber B s 1 q k := by
  suffices key : ∀ n B, B.numCols = n → ∀ k,
      realRookNumber B s h q k = h ^ k * realRookNumber B s 1 q k from key B.numCols B rfl k
  intro n; induction n with
  | zero =>
    intro B hB k
    obtain rfl : B = boardOfWord [] :=
      FerrersBoard.ext_of_eq (by rw [hB, boardOfWord_numCols]; rfl) fun c ↦ Fin.elim0 (c.cast hB)
    cases k with
    | zero => simp [realRookNumber_nil_zero_local]
    | succ k' =>
      have hk : (boardOfWord []).numCols < k' + 1 := by simp [boardOfWord_numCols]
      rw [realRookNumber_eq_zero_of_numCols_lt _ s h q hk,
        realRookNumber_eq_zero_of_numCols_lt _ s 1 q hk, mul_zero]
  | succ n ih =>
    intro B hB k; obtain ⟨H, B', hH, rfl⟩ := ferrersBoard_eq_cons hB
    have hB' : B'.numCols = n := by have := FerrersBoard.cons_numCols H B' hH; omega
    cases k with
    | zero => rw [realRookNumber_cons_zero H B' hH s h hq,
        realRookNumber_cons_zero H B' hH s 1 hq, ih B' hB' 0]; ring
    | succ k' => rw [realRookNumber_cons_succ H B' hH s h hq k',
        realRookNumber_cons_succ H B' hH s 1 hq k', ih B' hB' (k' + 1), ih B' hB' k', one_mul,
        pow_succ']; ring
/-- Agreement between `realGenQStirlingSecond` and `genQStirlingSecond` when `s : ℕ` and
`0 < q`. -/
theorem realGenQStirlingSecond_natCast_eq (s : ℕ) (h : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    realGenQStirlingSecond (s : ℝ) h q n k = genQStirlingSecond s h q n k := by
  rcases le_or_gt k n with hkn | hnk
  · rw [realGenQStirlingSecond_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hkn hnot,
      realRookNumber_natCast_eq_rookNumber _ s h q hq, genQStirlingSecond_eq_rookNumber s h q hkn]
  · rw [realGenQStirlingSecond_of_lt _ _ _ hnk, genQStirlingSecond_of_lt _ _ _ hnk]
/-- Diagonal evaluation $S_{s, h, q}[n, n] = q^{\binom{n}{2}}$ for `s, h : ℝ` and `0 < q`. -/
@[simp, grind =] theorem realGenQStirlingSecond_self (s h : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    realGenQStirlingSecond s h q n n = q ^ (n.choose 2 : ℝ) := by
  induction n with
  | zero => simp [realGenQStirlingSecond_zero_zero]
  | succ n ih =>
    rw [realGenQStirlingSecond_succ_succ s h hq n n,
      realGenQStirlingSecond_of_lt s h q (Nat.lt_succ_self n), mul_zero, add_zero, ih,
      ← Real.rpow_add hq, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]; congr 1; ring
/-- Real-parameter word generalized $q$-Stirling number
$S^{\mathbf{r}, \mathbf{s}}_{s, h, q}[k] = R_{s, h, q}[B(H_{\mathbf{r}, \mathbf{s}}),
|\mathbf{s}| - k]$ for `k ≤ |s|` and `0` otherwise. -/
noncomputable def realWordGenQStirling (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q : ℝ) (k : ℕ) : ℝ :=
  if k ≤ ∑ i ∈ Finset.range n, s_vec i then
    realRookNumber (boardOfWord (wordH r_vec s_vec n)) s h q ((∑ i ∈ Finset.range n, s_vec i) - k)
  else 0
/-- Unapplied unfolding of `realWordGenQStirling`. -/
lemma realWordGenQStirling_def (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q : ℝ) :
    realWordGenQStirling r_vec s_vec n s h q = fun k ↦
      if k ≤ ∑ i ∈ Finset.range n, s_vec i then
        realRookNumber (boardOfWord (wordH r_vec s_vec n)) s h q
          ((∑ i ∈ Finset.range n, s_vec i) - k)
      else 0 := by rfl
/-- Rook-number evaluation of `realWordGenQStirling` for `k ≤ |s|`. -/
@[grind =] theorem realWordGenQStirling_eq_realRookNumber (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    (s h q : ℝ) {k : ℕ} (hk : k ≤ ∑ i ∈ Finset.range n, s_vec i) :
    realWordGenQStirling r_vec s_vec n s h q k =
      realRookNumber (boardOfWord (wordH r_vec s_vec n)) s h q
        ((∑ i ∈ Finset.range n, s_vec i) - k) := by
  rw [realWordGenQStirling, ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]
/-- Vanishing of `realWordGenQStirling` when `k` exceeds `∑ i ∈ Finset.range n, s_vec i`. -/
@[simp, grind =] theorem realWordGenQStirling_eq_zero_of_gt (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    (s h q : ℝ) {k : ℕ} (hk : (∑ i ∈ Finset.range n, s_vec i) < k) :
    realWordGenQStirling r_vec s_vec n s h q k = 0 := by
  rw [realWordGenQStirling, ite_eq_right_iff.mpr fun hle ↦ absurd hk (not_lt_of_ge hle)]

private lemma boardOfWord_append_replicate_U_height_right_local (w : List WordStep) (m : ℕ)
    (c : Fin (boardOfWord (w ++ List.replicate m .U)).numCols)
    (hge : (boardOfWord w).numCols ≤ c.val) :
    (boardOfWord (w ++ List.replicate m .U)).colHeight c = 0 := by
  induction w with
  | nil =>
    have hc := boardOfWord_colHeight_le ([] ++ List.replicate m WordStep.U) c
    simp only [List.nil_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hc
    exact Nat.eq_zero_of_le_zero hc
  | cons x w ih => cases x with
    | V => exact ih c hge
    | U =>
      have hnum : (boardOfWord ((.U :: w) ++ List.replicate m .U)).numCols =
          (boardOfWord (w ++ List.replicate m .U)).numCols + 1 := rfl
      obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin (_ + 1), c = c₀.cast hnum.symm := ⟨c.cast hnum, by ext; rfl⟩
      induction c₀ using Fin.cases with
      | zero => simp [boardOfWord_numCols] at hge
      | succ c' =>
        have h1 : (boardOfWord (.U :: w)).numCols = (boardOfWord w).numCols + 1 := by
          simp [boardOfWord_numCols]
        exact ih c' (by simp only [Fin.val_cast, Fin.val_succ] at hge; omega)
private lemma card_posCols_append_replicate_U_local (w : List WordStep) (m : ℕ) :
    (Finset.univ.filter fun c : Fin (boardOfWord (w ++ List.replicate m .U)).numCols ↦
      0 < (boardOfWord (w ++ List.replicate m .U)).colHeight c).card ≤
      (boardOfWord w).numCols := by
  let S := Finset.univ.filter fun c : Fin (boardOfWord (w ++ List.replicate m .U)).numCols ↦
    0 < (boardOfWord (w ++ List.replicate m .U)).colHeight c
  have hlt : ∀ c ∈ S, c.val < (boardOfWord w).numCols := fun c hc ↦ by
    have hpos := (Finset.mem_filter.mp hc).2; by_contra! hge
    exact Nat.lt_irrefl 0 (boardOfWord_append_replicate_U_height_right_local w m c hge ▸ hpos)
  exact (Fintype.card_coe S).symm.trans_le ((Fintype.card_le_of_injective
    (fun c : S ↦ (⟨c.1.val, hlt c.1 c.2⟩ : Fin (boardOfWord w).numCols))
    fun _ _ hij ↦ Subtype.ext (Fin.ext (by simpa using hij))).trans_eq (Fintype.card_fin _))
private lemma wordH_split_right_local (r s : ℕ → ℕ) (n : ℕ) :
    ∃ w₀ : List WordStep, wordH r s (n + 1) = w₀ ++ List.replicate (s 0) .U := by
  induction n with
  | zero => exact ⟨List.replicate (r 0) .V, by simp [wordH_succ]⟩
  | succ m ih =>
    obtain ⟨w₀, hw₀⟩ := ih
    exact ⟨List.replicate (r (m + 1)) .V ++ List.replicate (s (m + 1)) .U ++ w₀,
      by rw [wordH_succ, hw₀]; simp only [List.append_assoc]⟩

/-- Vanishing of `realWordGenQStirling` below the rightmost `U`-block size `s_vec 0` when
`1 ≤ n`. -/
theorem realWordGenQStirling_eq_zero_of_lt_first (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (s h q : ℝ) {k : ℕ} (hk : k < s_vec 0) :
    realWordGenQStirling r_vec s_vec n s h q k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs0 := Finset.single_le_sum (f := s_vec) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.succ_pos m))
  rw [realWordGenQStirling_eq_realRookNumber r_vec s_vec (m + 1) s h q (le_trans hk.le hs0)]
  obtain ⟨w₀, hw₀⟩ := wordH_split_right_local r_vec s_vec m
  rw [hw₀]; refine realRookNumber_eq_zero_of_posRows_lt _ s h q _ ?_
  have hle := card_posCols_append_replicate_U_local w₀ (s_vec 0)
  have hcols : (boardOfWord (w₀ ++ List.replicate (s_vec 0) .U)).numCols =
      (boardOfWord w₀).numCols + s_vec 0 := by simp [boardOfWord_numCols, List.count_append]
  have hnum : (boardOfWord w₀).numCols + s_vec 0 = ∑ i ∈ Finset.range (m + 1), s_vec i := by
    rw [← hcols, ← hw₀, boardOfWord_numCols, wordH_count_U]
  omega

private lemma wordH_ones_eq_wordVU_local (n : ℕ) :
    wordH (fun _ ↦ 1) (fun _ ↦ 1) n = wordVU n := by
  induction n with | zero => rfl | succ n ih => simp [wordH_succ, wordVU_succ, ih]

/-- Specialization of `realWordGenQStirling` at constant unit exponent vectors to
`realGenQStirlingSecond`. -/
@[simp, grind =] theorem realWordGenQStirling_ones_eq (n : ℕ) (s h q : ℝ) (k : ℕ) :
    realWordGenQStirling (fun _ ↦ 1) (fun _ ↦ 1) n s h q k =
      realGenQStirlingSecond s h q n k := by
  rcases le_or_gt k n with hkn | hnk
  · have hsum : (∑ _i ∈ Finset.range n, (1 : ℕ)) = n := by simp
    rw [realWordGenQStirling_eq_realRookNumber _ _ n s h q (by simpa [hsum] using hkn), hsum,
      wordH_ones_eq_wordVU_local, realGenQStirlingSecond_def,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hkn hnot]
  · rw [realWordGenQStirling_eq_zero_of_gt _ _ n s h q (by simpa using hnk),
      realGenQStirlingSecond_of_lt s h q hnk]

/-- Homogeneity of `realWordGenQStirling` in `h` for `0 < q`. -/
theorem realWordGenQStirling_eq_pow_mul_one (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h : ℝ)
    {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realWordGenQStirling r_vec s_vec n s h q k =
      h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) *
        realWordGenQStirling r_vec s_vec n s 1 q k := by
  rcases le_or_gt k (∑ i ∈ Finset.range n, s_vec i) with hk | hk
  · rw [realWordGenQStirling_eq_realRookNumber _ _ n s h q hk,
      realWordGenQStirling_eq_realRookNumber _ _ n s 1 q hk,
      realRookNumber_eq_pow_mul_one _ s h hq]
  · rw [realWordGenQStirling_eq_zero_of_gt _ _ n s h q hk,
      realWordGenQStirling_eq_zero_of_gt _ _ n s 1 q hk, mul_zero]

/-- Agreement between `realWordGenQStirling` at `s : ℕ` and the row-creation rook number for
`0 < q` and `k ≤ |s|`. -/
theorem realWordGenQStirling_natCast_eq_rookNumber (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h : ℝ)
    {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : k ≤ ∑ i ∈ Finset.range n, s_vec i) :
    realWordGenQStirling r_vec s_vec n (s : ℝ) h q k =
      rookNumber (boardOfWord (wordH r_vec s_vec n)) s h q
        ((∑ i ∈ Finset.range n, s_vec i) - k) := by
  rw [realWordGenQStirling_eq_realRookNumber r_vec s_vec n (s : ℝ) h q hk,
    realRookNumber_natCast_eq_rookNumber _ s h q hq]

end RealRookHomogeneityAndWordStirling
section RealSection1Extensions

/-- Unscaled real weight function $v^{(0)}_i = [s i]_{1/q}$. -/
noncomputable def realStirlingWeightV0 (q s : ℝ) (i : ℕ) : ℝ := qIntReal q⁻¹ (s * (i : ℝ))
/-- Unapplied unfolding of `realStirlingWeightV0`. -/
lemma realStirlingWeightV0_def (q s : ℝ) :
    realStirlingWeightV0 q s = fun i : ℕ ↦ qIntReal q⁻¹ (s * (i : ℝ)) := by rfl
/-- Evaluation of `realStirlingWeightV0` at `i`. -/
@[simp, grind =] lemma realStirlingWeightV0_apply (q s : ℝ) (i : ℕ) :
    realStirlingWeightV0 q s i = qIntReal q⁻¹ (s * (i : ℝ)) := by rfl
/-- Unscaled real weight function $w^{(0)}_i = -[(s - 1) i]_{1/q}$. -/
noncomputable def realStirlingWeightW0 (q s : ℝ) (i : ℕ) : ℝ := -qIntReal q⁻¹ ((s - 1) * (i : ℝ))
/-- Unapplied unfolding of `realStirlingWeightW0`. -/
lemma realStirlingWeightW0_def (q s : ℝ) :
    realStirlingWeightW0 q s = fun i : ℕ ↦ -qIntReal q⁻¹ ((s - 1) * (i : ℝ)) := by rfl
/-- Evaluation of `realStirlingWeightW0` at `i`. -/
@[simp, grind =] lemma realStirlingWeightW0_apply (q s : ℝ) (i : ℕ) :
    realStirlingWeightW0 q s i = -qIntReal q⁻¹ ((s - 1) * (i : ℝ)) := by rfl
/-- Scaled real weight function $v_i = (h / q) [s i]_{1/q}$. -/
noncomputable def realStirlingWeightV (q s h : ℝ) (i : ℕ) : ℝ :=
  (h * q⁻¹) * realStirlingWeightV0 q s i
/-- Unapplied unfolding of `realStirlingWeightV`. -/
lemma realStirlingWeightV_def (q s h : ℝ) :
    realStirlingWeightV q s h = fun i ↦ (h * q⁻¹) * realStirlingWeightV0 q s i := by rfl
/-- Evaluation of `realStirlingWeightV` at `i`. -/
@[simp, grind =] lemma realStirlingWeightV_apply (q s h : ℝ) (i : ℕ) :
    realStirlingWeightV q s h i = (h * q⁻¹) * qIntReal q⁻¹ (s * (i : ℝ)) := by rfl
/-- Scaled real weight function $w_i = -(h / q) [(s - 1) i]_{1/q}$. -/
noncomputable def realStirlingWeightW (q s h : ℝ) (i : ℕ) : ℝ :=
  (h * q⁻¹) * realStirlingWeightW0 q s i
/-- Unapplied unfolding of `realStirlingWeightW`. -/
lemma realStirlingWeightW_def (q s h : ℝ) :
    realStirlingWeightW q s h = fun i ↦ (h * q⁻¹) * realStirlingWeightW0 q s i := by rfl
/-- Evaluation of `realStirlingWeightW` at `i`. -/
@[simp, grind =] lemma realStirlingWeightW_apply (q s h : ℝ) (i : ℕ) :
    realStirlingWeightW q s h i = (h * q⁻¹) * (-qIntReal q⁻¹ ((s - 1) * (i : ℝ))) := by rfl

private lemma rpow_cancel_eq {q : ℝ} (hq : 0 < q) (a : ℝ) {x y : ℝ}
    (h : q ^ a * x = y) : x = q ^ (-a) * y := by
  rw [← h, ← mul_assoc, ← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero, one_mul]
private lemma rpow_inv_sub_qIntReal_eq {q : ℝ} (hq : 0 < q) (b c : ℝ) :
    q⁻¹ * (qIntReal q⁻¹ b - qIntReal q⁻¹ c) = q ^ (-b) * qIntReal q (b - c) := by
  rw [rpow_cancel_eq hq (b - 1) (qIntReal_sub_eq_rpow_mul hq b c).symm, ← mul_assoc,
    ← Real.rpow_neg_one, ← Real.rpow_add hq]; congr 2; ring
private lemma rpow_mul3_eq {q : ℝ} (hq : 0 < q) {a b c d : ℝ} (h : a + b + c = d) :
    q ^ a * q ^ b * q ^ c = q ^ d := by rw [← Real.rpow_add hq, ← Real.rpow_add hq, h]
private lemma choose_two_succ_real (n : ℕ) :
    ((n + 1).choose 2 : ℝ) = (n.choose 2 : ℝ) + (n : ℝ) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]; push_cast; ring
private lemma genStirlingA_real_bridge {q : ℝ} (hq : 0 < q) (a b h : ℝ) (F : ℕ → ℕ → ℝ)
    (h00 : F 0 0 = 1) (h0s : ∀ k, F 0 (k + 1) = 0) (hs0 : ∀ n, F (n + 1) 0 = 0)
    (hss : ∀ n k, F (n + 1) (k + 1) =
      q ^ (a * n - b * k) * F n k + h * qIntReal q (a * n - b * (k + 1)) * F n (k + 1))
    (n k : ℕ) :
    genStirlingA (fun i ↦ h * q⁻¹ * qIntReal q⁻¹ (a * i))
        (fun i ↦ h * q⁻¹ * (-qIntReal q⁻¹ (b * i))) n k =
      q ^ (b * (k.choose 2 : ℝ) - a * (n.choose 2 : ℝ)) * F n k := by
  induction n generalizing k with
  | zero => cases k with | zero => simp [h00] | succ k' => simp [h0s]
  | succ n ih => cases k with
    | zero =>
      rw [genStirlingA_succ_zero, hs0, mul_zero, ih 0]; rcases n with _ | n' <;> simp [hs0]
    | succ k =>
      rw [genStirlingA_succ_succ, ih k, ih (k + 1), hss n k,
        show h * q⁻¹ * qIntReal q⁻¹ (a * n) + h * q⁻¹ * (-qIntReal q⁻¹ (b * ((k + 1 : ℕ) : ℝ))) =
          h * (q ^ (-(a * n)) * qIntReal q (a * n - b * ((k : ℝ) + 1))) by
          rw [← mul_add, mul_assoc h q⁻¹, ← sub_eq_add_neg,
            show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, rpow_inv_sub_qIntReal_eq hq],
        mul_add (q ^ (b * ((k + 1).choose 2 : ℝ) - a * ((n + 1).choose 2 : ℝ)))]
      refine congr_arg₂ (· + ·) ?_ ?_
      · rw [← mul_assoc, ← Real.rpow_add hq, choose_two_succ_real k, choose_two_succ_real n]
        congr 2; ring
      · have hq2 : q ^ (-(a * n)) * q ^ (b * ((k + 1).choose 2 : ℝ) - a * (n.choose 2 : ℝ)) =
            q ^ (b * ((k + 1).choose 2 : ℝ) - a * ((n + 1).choose 2 : ℝ)) := by
          rw [← Real.rpow_add hq, choose_two_succ_real n]; congr 1; ring
        linear_combination (h * qIntReal q (a * n - b * ((k : ℝ) + 1)) * F n (k + 1)) * hq2
/-- Bridge between `genStirlingA` with scaled real weights and `realGenQStirlingSecond` for
all `s, h : ℝ` and `0 < q`:
$A^{\mathbf{v}, \mathbf{w}}_{n, k} = q^{(s - 1)\binom{k}{2} - s\binom{n}{2}} S_{s,h,q}[n, k]$. -/
theorem genStirlingA_realStirlingWeight {q : ℝ} (hq : 0 < q) (s h : ℝ) (n k : ℕ) :
    genStirlingA (realStirlingWeightV q s h) (realStirlingWeightW q s h) n k =
      q ^ ((s - 1) * (k.choose 2 : ℝ) - s * (n.choose 2 : ℝ)) *
        realGenQStirlingSecond s h q n k :=
  genStirlingA_real_bridge hq s (s - 1) h (realGenQStirlingSecond s h q)
    (realGenQStirlingSecond_zero_zero s h q) (realGenQStirlingSecond_zero_succ s h q)
    (realGenQStirlingSecond_succ_zero s h q)
    (fun n k ↦ realGenQStirlingSecond_succ_succ s h hq n k) n k
private lemma realGenQStirlingSecond_eq_rpow_mul_genStirlingA {q : ℝ} (hq : 0 < q)
    (s h : ℝ) (n k : ℕ) :
    realGenQStirlingSecond s h q n k =
      q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) *
        genStirlingA (realStirlingWeightV q s h) (realStirlingWeightW q s h) n k := by
  rw [rpow_cancel_eq hq _ (genStirlingA_realStirlingWeight hq s h n k).symm]; congr 2; ring
private lemma genStirlingA_realStirlingWeight_eq_smul (q s h : ℝ) (n k : ℕ) :
    genStirlingA (realStirlingWeightV q s h) (realStirlingWeightW q s h) n k =
      (h * q⁻¹) ^ (n - k) *
        genStirlingA (realStirlingWeightV0 q s) (realStirlingWeightW0 q s) n k :=
  genStirlingA_smul (h * q⁻¹) (realStirlingWeightV0 q s) (realStirlingWeightW0 q s) n k
/-- Real-parameter recurrence for
$b_{n, k} = q^{(s - 1)\binom{k}{2} - s\binom{n}{2}} S_{s,h,q}[n, k]$ when `0 < q`. -/
theorem realGenQStirlingSecond_bnkrec {q : ℝ} (hq : 0 < q) (s h : ℝ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let b : ℕ → ℕ → ℝ := fun n k ↦
      q ^ ((s - 1) * (k.choose 2 : ℝ) - s * (n.choose 2 : ℝ)) * realGenQStirlingSecond s h q n k
    b n k = b (n - 1) (k - 1) +
      h * q⁻¹ * (qIntReal q⁻¹ (s * ((n - 1 : ℕ) : ℝ)) -
        qIntReal q⁻¹ ((s - 1) * (k : ℝ))) * b (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  dsimp only; simp only [Nat.add_sub_cancel, ← genStirlingA_realStirlingWeight hq s h]
  rw [genStirlingA_succ_succ, realStirlingWeightV_apply, realStirlingWeightW_apply]; congr 1; ring
/-- Real-parameter Médicis--Leroux expansion of `realGenQStirlingSecond` for all `s, h : ℝ`
and `0 < q`. -/
theorem realGenQStirlingSecond_eq_sum_tildeQStirling {q : ℝ} (hq : 0 < q) (s h : ℝ) (n k : ℕ) :
    realGenQStirlingSecond s h q n k =
      h ^ (n - k) * q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ) - n + k) *
        ∑ j ∈ Finset.Icc k n,
          qIntReal q⁻¹ s ^ (n - j) * (-qIntReal q⁻¹ (s - 1)) ^ (j - k) *
            tildeQStirlingFirst (q ^ (-s)) n j *
            QAnalogue.tildeQStirlingSecond (q ^ (-(s - 1))) j k := by
  rcases lt_or_ge n k with hnk | hkn
  · simp [realGenQStirlingSecond_of_lt s h q hnk, Finset.Icc_eq_empty (not_le_of_gt hnk)]
  · have hqinv : 0 < q⁻¹ := inv_pos.mpr hq
    have hv0 : realStirlingWeightV0 q s = fun i ↦ qIntReal q⁻¹ s * QAnalogue.qInt (q ^ (-s)) i :=
      funext fun i ↦ by rw [realStirlingWeightV0_apply, qIntReal_mul hqinv s (i : ℝ),
        qIntReal_natCast, Real.inv_rpow hq.le, Real.rpow_neg hq.le]
    have hw0 : realStirlingWeightW0 q s = fun i ↦
        (-qIntReal q⁻¹ (s - 1)) * QAnalogue.qInt (q ^ (-(s - 1))) i :=
      funext fun i ↦ by rw [realStirlingWeightW0_apply, qIntReal_mul hqinv (s - 1) (i : ℝ),
        qIntReal_natCast, Real.inv_rpow hq.le, Real.rpow_neg hq.le, neg_mul]
    rw [realGenQStirlingSecond_eq_rpow_mul_genStirlingA hq s h n k,
      genStirlingA_realStirlingWeight_eq_smul, genStirlingA_eq_sum_mul, hv0, hw0, ← mul_assoc,
      show q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) * (h * q⁻¹) ^ (n - k) =
        h ^ (n - k) * q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ) - n + k) by
        rw [mul_pow, ← Real.rpow_natCast q⁻¹, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le,
          ← mul_assoc, mul_comm _ (h ^ (n - k)), mul_assoc (h ^ (n - k)), ← Real.rpow_add hq,
          Nat.cast_sub hkn]; congr 2; ring]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [genStirlingA_smul_left, genStirlingA_smul_right, ← tildeQStirlingFirst_eq_genStirlingA,
      ← tildeQStirlingSecond_eq_genStirlingA]; ring
/-- Classical specialization at $q = 1$ of `realGenQStirlingSecond` for real parameter
$s \in \mathbb{R}$:
$S_{s, h, 1}[n, k] = h^{n - k} \sum_{j = k}^n s^{n - j} (1 - s)^{j - k} c(n, j) S(j, k)$. -/
theorem realGenQStirlingSecond_one_left_eq_sum_stirling (s h : ℝ) (n k : ℕ) :
    realGenQStirlingSecond s h 1 n k =
      h ^ (n - k) * ∑ j ∈ Finset.Icc k n,
        s ^ (n - j) * (1 - s) ^ (j - k) *
          (Nat.stirlingFirst n j : ℝ) * (Nat.stirlingSecond j k : ℝ) := by
  have h1 := realGenQStirlingSecond_eq_sum_tildeQStirling one_pos s h n k
  simp only [inv_one, Real.one_rpow, qIntReal_one_left, neg_sub,
    tildeQStirlingFirst_one_left_eq_stirlingFirst, QAnalogue.tildeQStirlingSecond_one_left] at h1
  simpa using h1
/-- Dual real-parameter generalized $q$-Stirling numbers $c_{s, h, q}[n, k]$ defined by the dual
triangular recurrence over `ℝ` (`0 < q`). -/
noncomputable def realGenQStirlingFirst (s h q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      q ^ ((s - 1) * (n : ℝ) - s * (k : ℝ)) * realGenQStirlingFirst s h q n k +
        h * qIntReal q ((s - 1) * (n : ℝ) - s * ((k : ℝ) + 1)) *
          realGenQStirlingFirst s h q n (k + 1)
/-- Structural unfolding of `realGenQStirlingFirst`. -/
lemma realGenQStirlingFirst_def (s h q : ℝ) (n k : ℕ) :
    realGenQStirlingFirst s h q n k = match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 => q ^ ((s - 1) * (n : ℝ) - s * (k : ℝ)) * realGenQStirlingFirst s h q n k +
          h * qIntReal q ((s - 1) * (n : ℝ) - s * ((k : ℝ) + 1)) *
            realGenQStirlingFirst s h q n (k + 1) := by cases n <;> cases k <;> rfl
/-- Base case $c_{s, h, q}[0, 0] = 1$. -/
@[simp, grind =] lemma realGenQStirlingFirst_zero_zero (s h q : ℝ) :
    realGenQStirlingFirst s h q 0 0 = 1 := by rw [realGenQStirlingFirst_def]
/-- Top-row vanishing $c_{s, h, q}[0, k + 1] = 0$. -/
@[grind =] lemma realGenQStirlingFirst_zero_succ (s h q : ℝ) (k : ℕ) :
    realGenQStirlingFirst s h q 0 (k + 1) = 0 := by rw [realGenQStirlingFirst_def]
/-- Left-column vanishing $c_{s, h, q}[n + 1, 0] = 0$. -/
@[simp, grind =] lemma realGenQStirlingFirst_succ_zero (s h q : ℝ) (n : ℕ) :
    realGenQStirlingFirst s h q (n + 1) 0 = 0 := by rw [realGenQStirlingFirst_def]
/-- Triangular recurrence for `realGenQStirlingFirst`. -/
@[simp, grind =] lemma realGenQStirlingFirst_succ_succ (s h q : ℝ) (n k : ℕ) :
    realGenQStirlingFirst s h q (n + 1) (k + 1) =
      q ^ ((s - 1) * (n : ℝ) - s * (k : ℝ)) * realGenQStirlingFirst s h q n k +
        h * qIntReal q ((s - 1) * (n : ℝ) - s * ((k : ℝ) + 1)) *
          realGenQStirlingFirst s h q n (k + 1) := by rw [realGenQStirlingFirst_def]
/-- Vanishing of `realGenQStirlingFirst` above the diagonal (`n < k`). -/
@[simp, grind =] lemma realGenQStirlingFirst_of_lt (s h q : ℝ) {n k : ℕ} (hkn : n < k) :
    realGenQStirlingFirst s h q n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkn.ne'; rw [realGenQStirlingFirst_zero_succ]
  | succ n ih => cases k with
    | zero => exact absurd hkn (Nat.not_lt_zero _)
    | succ k => have hnk := Nat.lt_of_succ_lt_succ hkn
                simp [realGenQStirlingFirst_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk)]
/-- Diagonal evaluation $c_{s, h, q}[n, n] = q^{-\binom{n}{2}}$ for `0 < q`. -/
@[simp, grind =] lemma realGenQStirlingFirst_self (s h : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    realGenQStirlingFirst s h q n n = q ^ (-(n.choose 2 : ℝ)) := by
  induction n with | zero => simp | succ n ih =>
    rw [realGenQStirlingFirst_succ_succ, ih,
      realGenQStirlingFirst_of_lt s h q (Nat.lt_succ_self n), mul_zero, add_zero,
      ← Real.rpow_add hq, choose_two_succ_real]; congr 1; ring
/-- Agreement between `realGenQStirlingFirst` and `genQStirlingFirst` when `s : ℕ` and
`0 < q`. -/
theorem realGenQStirlingFirst_natCast_eq (s : ℕ) (h : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    realGenQStirlingFirst (s : ℝ) h q n k =
      genQStirlingFirst s h (Units.mk0 q hq.ne') n k := by
  induction n generalizing k with
  | zero => cases k with
    | zero => rw [realGenQStirlingFirst_zero_zero, genQStirlingFirst_zero_zero]
    | succ _ => rw [realGenQStirlingFirst_zero_succ, genQStirlingFirst_zero_succ]
  | succ n ih => cases k with | zero => simp | succ k =>
    rw [realGenQStirlingFirst_succ_succ, genQStirlingFirst_succ_succ, ih k, ih (k + 1),
      Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Real.rpow_intCast q, ← qIntReal_zpow hq]
    congr 2 <;> [congr 1; congr 2] <;> push_cast <;> ring
/-- Dual bridge between `genStirlingA` with negated real weights and `realGenQStirlingFirst`
for `0 < q`. -/
theorem genStirlingA_neg_realStirlingWeight {q : ℝ} (hq : 0 < q) (s h : ℝ) (n k : ℕ) :
    genStirlingA (-realStirlingWeightW q s h) (-realStirlingWeightV q s h) n k =
      q ^ (s * (k.choose 2 : ℝ) - (s - 1) * (n.choose 2 : ℝ)) *
        realGenQStirlingFirst s h q n k := by
  rw [show -realStirlingWeightW q s h = fun i : ℕ ↦ h * q⁻¹ * qIntReal q⁻¹ ((s - 1) * (i : ℝ))
      from funext fun _ ↦ by simp,
    show -realStirlingWeightV q s h = fun i : ℕ ↦ h * q⁻¹ * (-qIntReal q⁻¹ (s * (i : ℝ))) from
      funext fun _ ↦ by simp]
  exact genStirlingA_real_bridge hq (s - 1) s h (realGenQStirlingFirst s h q)
    (realGenQStirlingFirst_zero_zero s h q) (realGenQStirlingFirst_zero_succ s h q)
    (realGenQStirlingFirst_succ_zero s h q) (realGenQStirlingFirst_succ_succ s h q) n k
private lemma real_orthog_of_bridges {q : ℝ} (hq : 0 < q) (a b : ℝ) (v w : ℕ → ℝ)
    (F G : ℕ → ℕ → ℝ)
    (hF : ∀ n k, genStirlingA v w n k = q ^ (b * (k.choose 2 : ℝ) - a * (n.choose 2 : ℝ)) * F n k)
    (hG : ∀ n k, genStirlingA (-w) (-v) n k =
      q ^ (a * (k.choose 2 : ℝ) - b * (n.choose 2 : ℝ)) * G n k)
    {n m : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, F n k * G k m = if n = m then 1 else 0 := by
  have horth := sum_genStirlingA_mul_neg v w hmn; simp_rw [hF, hG] at horth
  have hterm : ∀ k ∈ Finset.Icc m n,
      q ^ (b * (k.choose 2 : ℝ) - a * (n.choose 2 : ℝ)) * F n k *
        (q ^ (a * (m.choose 2 : ℝ) - b * (k.choose 2 : ℝ)) * G k m) =
        q ^ (a * (m.choose 2 : ℝ) - a * (n.choose 2 : ℝ)) * (F n k * G k m) := fun k _ ↦ by
    rw [mul_mul_mul_comm, ← Real.rpow_add hq]; congr 2; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at horth
  rw [rpow_cancel_eq hq _ horth]; split_ifs with heq <;> simp [heq]
/-- First triangular orthogonality relation for real parameter `s` (`0 < q`, `m ≤ n`):
$\sum_{k = m}^n S_{s, h, q}[n, k] c_{s, h, q}[k, m] = \delta_{m, n}$. -/
theorem sum_realGenQStirlingSecond_mul_first (s h : ℝ) {q : ℝ} (hq : 0 < q) {n m : ℕ}
    (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, realGenQStirlingSecond s h q n k * realGenQStirlingFirst s h q k m =
      if n = m then 1 else 0 :=
  real_orthog_of_bridges hq s (s - 1) (realStirlingWeightV q s h) (realStirlingWeightW q s h)
    (realGenQStirlingSecond s h q) (realGenQStirlingFirst s h q)
    (genStirlingA_realStirlingWeight hq s h) (genStirlingA_neg_realStirlingWeight hq s h) hmn
/-- Second triangular orthogonality relation for real parameter `s` (`0 < q`, `m ≤ n`):
$\sum_{k = m}^n c_{s, h, q}[n, k] S_{s, h, q}[k, m] = \delta_{m, n}$. -/
theorem sum_realGenQStirlingFirst_mul_second (s h : ℝ) {q : ℝ} (hq : 0 < q) {n m : ℕ}
    (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, realGenQStirlingFirst s h q n k * realGenQStirlingSecond s h q k m =
      if n = m then 1 else 0 :=
  real_orthog_of_bridges hq (s - 1) s (-realStirlingWeightW q s h) (-realStirlingWeightV q s h)
    (realGenQStirlingFirst s h q) (realGenQStirlingSecond s h q)
    (genStirlingA_neg_realStirlingWeight hq s h)
    (fun n k ↦ by rw [neg_neg, neg_neg]; exact genStirlingA_realStirlingWeight hq s h n k) hmn
private lemma real_weight_sum_eq_rpow_mul_qIntReal {q : ℝ} (hq : 0 < q) (s h : ℝ) (a b : ℕ) :
    realStirlingWeightV q s h a + realStirlingWeightW q s h b =
      h * q ^ (-(s * (a : ℝ))) * qIntReal q (s * (a : ℝ) - (s - 1) * (b : ℝ)) := by
  simp only [realStirlingWeightV_apply, realStirlingWeightW_apply]
  rw [← mul_add, mul_assoc h q⁻¹, ← sub_eq_add_neg, rpow_inv_sub_qIntReal_eq hq, ← mul_assoc]
private lemma prod_rpow_eq_rpow_sum_real {ι : Type*} (S : Finset ι) {q : ℝ} (hq : 0 < q)
    (f : ι → ℝ) : (∏ i ∈ S, q ^ f i) = q ^ (∑ i ∈ S, f i) := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hq]
private lemma sum_Ico_nat_cast_real {j n : ℕ} (hjn : j ≤ n) :
    (∑ i ∈ Finset.Ico j n, (i : ℝ)) = (n.choose 2 : ℝ) - (j.choose 2 : ℝ) := by
  induction n with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjn; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · simp
    · have hle := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hle, ih hle, choose_two_succ_real n]; ring
private lemma choose_two_sub_choose_two_real {k j : ℕ} (hjk : j ≤ k) :
    (k.choose 2 : ℝ) - ((k - j).choose 2 : ℝ) = (j : ℝ) * (k : ℝ) - ((j + 1).choose 2 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk; rw [Nat.add_sub_cancel_left]; clear hjk
  induction j with | zero => simp | succ j ih =>
    have hm : ((m + (j + 1)).choose 2 : ℝ) = ((m + j).choose 2 : ℝ) + (m + j : ℝ) := by
      rw [← Nat.add_assoc, choose_two_succ_real (m + j)]; push_cast; ring
    rw [Nat.add_comm (j + 1) m, hm, choose_two_succ_real (j + 1), Nat.add_comm m j]
    push_cast at ih ⊢; linarith
/-- Real-parameter column-sum recurrence for `1 ≤ k` and all `n : ℕ` (`0 < q`). -/
theorem realGenQStirlingSecond_recx (s h : ℝ) {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : 1 ≤ k) :
    realGenQStirlingSecond s h q n k =
      ∑ j ∈ Finset.Icc k n,
        h ^ (n - j) * q ^ (s * ((j - 1 : ℕ) : ℝ) - (s - 1) * ((k - 1 : ℕ) : ℝ)) *
          realGenQStirlingSecond s h q (j - 1) (k - 1) *
          ∏ i ∈ Finset.Ico j n, qIntReal q (s * (i : ℝ) - (s - 1) * (k : ℝ)) := by
  rcases lt_or_ge n k with hnk | hkn
  · simp [realGenQStirlingSecond_of_lt s h q hnk, Finset.Icc_eq_empty (not_le_of_gt hnk)]
  · rw [realGenQStirlingSecond_eq_rpow_mul_genStirlingA hq,
      genStirlingA_eq_sum_succ_left (realStirlingWeightV q s h)
        (realStirlingWeightW q s h) hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj := (Finset.mem_Icc.mp hj).1; have hjn := (Finset.mem_Icc.mp hj).2
    have hprod : ∏ i ∈ Finset.Ico j n,
          (realStirlingWeightV q s h i + realStirlingWeightW q s h k) =
        h ^ (n - j) * q ^ (-(s * ((n.choose 2 : ℝ) - (j.choose 2 : ℝ)))) *
          ∏ i ∈ Finset.Ico j n, qIntReal q (s * (i : ℝ) - (s - 1) * (k : ℝ)) := by
      simp_rw [real_weight_sum_eq_rpow_mul_qIntReal hq, Finset.prod_mul_distrib,
        Finset.prod_const, Nat.card_Ico, prod_rpow_eq_rpow_sum_real _ hq]
      congr 2; rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sum_Ico_nat_cast_real hjn]
    have hq3 : q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) *
        q ^ ((s - 1) * ((k - 1).choose 2 : ℝ) - s * ((j - 1).choose 2 : ℝ)) *
        q ^ (-(s * ((n.choose 2 : ℝ) - (j.choose 2 : ℝ)))) =
        q ^ (s * ((j - 1 : ℕ) : ℝ) - (s - 1) * ((k - 1 : ℕ) : ℝ)) := rpow_mul3_eq hq (by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans hk hkj)
      simp only [Nat.add_sub_cancel, choose_two_succ_real]; ring)
    rw [genStirlingA_realStirlingWeight hq, hprod, ← hq3]; ring
/-- Real-parameter alternating upper-row recurrence for all `n, k : ℕ` (`0 < q`). -/
theorem realGenQStirlingSecond_recy (s h : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    realGenQStirlingSecond s h q n k =
      ∑ j ∈ Finset.Icc k n,
        (-h) ^ (j - k) *
          q ^ (s * (n : ℝ) * ((k : ℝ) - (j : ℝ) - 1) + (s - 1) * ((j + 1).choose 2 : ℝ) -
            (s - 1) * (k.choose 2 : ℝ)) *
          realGenQStirlingSecond s h q (n + 1) (j + 1) *
          ∏ i ∈ Finset.Icc (k + 1) j, qIntReal q (s * (n : ℝ) - (s - 1) * (i : ℝ)) := by
  rcases lt_or_ge n k with hnk | hkn
  · simp [realGenQStirlingSecond_of_lt s h q hnk, Finset.Icc_eq_empty (not_le_of_gt hnk)]
  · rw [realGenQStirlingSecond_eq_rpow_mul_genStirlingA hq,
      genStirlingA_eq_sum_alternating (realStirlingWeightV q s h)
        (realStirlingWeightW q s h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj := (Finset.mem_Icc.mp hj).1
    have hprod : ∏ i ∈ Finset.Icc (k + 1) j,
          (realStirlingWeightV q s h n + realStirlingWeightW q s h i) =
        h ^ (j - k) * q ^ (-(s * (n : ℝ) * ((j - k : ℕ) : ℝ))) *
          ∏ i ∈ Finset.Icc (k + 1) j, qIntReal q (s * (n : ℝ) - (s - 1) * (i : ℝ)) := by
      simp_rw [real_weight_sum_eq_rpow_mul_qIntReal hq, Finset.prod_mul_distrib,
        Finset.prod_const, show (Finset.Icc (k + 1) j).card = j - k by rw [Nat.card_Icc]; omega]
      congr 2; rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; congr 1; ring
    have hq3 : q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) *
        q ^ ((s - 1) * ((j + 1).choose 2 : ℝ) - s * ((n + 1).choose 2 : ℝ)) *
        q ^ (-(s * (n : ℝ) * ((j - k : ℕ) : ℝ))) =
        q ^ (s * (n : ℝ) * ((k : ℝ) - (j : ℝ) - 1) + (s - 1) * ((j + 1).choose 2 : ℝ) -
          (s - 1) * (k.choose 2 : ℝ)) :=
      rpow_mul3_eq hq (by rw [choose_two_succ_real n, Nat.cast_sub hkj]; ring)
    rw [genStirlingA_realStirlingWeight hq, hprod, ← hq3,
      show (-h) ^ (j - k) = (-1 : ℝ) ^ (j - k) * h ^ (j - k) by rw [← mul_pow, neg_one_mul]]; ring
/-- Real-parameter diagonal-step recurrence for `k < n` (`0 < q`). -/
theorem realGenQStirlingSecond_recz (s h : ℝ) {q : ℝ} (hq : 0 < q) {n k : ℕ} (hkn : k < n) :
    realGenQStirlingSecond s h q n k =
      ∑ j ∈ Finset.range (k + 1),
        h * q ^ ((j : ℝ) * (s * (n : ℝ) - (s - 1) * (k : ℝ)) - ((j + 1).choose 2 : ℝ)) *
          qIntReal q (s * ((n - j - 1 : ℕ) : ℝ) - (s - 1) * ((k - j : ℕ) : ℝ)) *
          realGenQStirlingSecond s h q (n - j - 1) (k - j) := by
  rw [realGenQStirlingSecond_eq_rpow_mul_genStirlingA hq,
    genStirlingA_eq_sum_diag_step (realStirlingWeightV q s h) (realStirlingWeightW q s h) hkn,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch_n : (n.choose 2 : ℝ) - ((n - j - 1).choose 2 : ℝ) - ((n - j - 1 : ℕ) : ℝ) =
      (j : ℝ) * (n : ℝ) - ((j + 1).choose 2 : ℝ) := by
    have hn1 : ((n - j).choose 2 : ℝ) = ((n - j - 1).choose 2 : ℝ) + ((n - j - 1 : ℕ) : ℝ) := by
      conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, choose_two_succ_real]
    rw [← choose_two_sub_choose_two_real (Nat.le_trans hjk hkn.le), hn1]; ring
  have hq3 : q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) *
      q ^ (-(s * ((n - j - 1 : ℕ) : ℝ))) *
      q ^ ((s - 1) * ((k - j).choose 2 : ℝ) - s * ((n - j - 1).choose 2 : ℝ)) =
      q ^ ((j : ℝ) * (s * (n : ℝ) - (s - 1) * (k : ℝ)) - ((j + 1).choose 2 : ℝ)) :=
    rpow_mul3_eq hq (by
      have hch_k := choose_two_sub_choose_two_real hjk
      linear_combination s * hch_n - (s - 1) * hch_k)
  rw [real_weight_sum_eq_rpow_mul_qIntReal hq, genStirlingA_realStirlingWeight hq, ← hq3]; ring
private lemma qBinom_rpow_inv_eq {p : ℝ} (hp : 0 < p) {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom p⁻¹ n k =
      QAnalogue.qBinom p n k *
        p ^ (((k.choose 2 : ℕ) : ℝ) + ((n - k).choose 2 : ℝ) - (n.choose 2 : ℝ)) := by
  let pu : ℝˣ := Units.mk0 p hp.ne'
  have hpu3 : ((pu ^ ((k.choose 2 : ℤ) + ((n - k).choose 2 : ℤ) - (n.choose 2 : ℤ)) : ℝˣ) : ℝ) =
      p ^ (((k.choose 2 : ℕ) : ℝ) + ((n - k).choose 2 : ℝ) - (n.choose 2 : ℝ)) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Real.rpow_intCast p]
    congr 1; push_cast; ring
  simpa [pu, hpu3] using qBinom_inv_eq pu hk
private lemma rpow_mul_sub_one_eq {Q : ℝ} (hQ : 0 < Q) (a : ℝ) (i : ℕ) :
    (Q ^ a) ^ i - 1 = (Q - 1) * qIntReal Q (a * (i : ℝ)) := by
  rw [← Real.rpow_natCast (Q ^ a), ← Real.rpow_mul hQ.le, qIntReal_def]
  split_ifs with hQ1; · simp [hQ1]
  · have hsubQ : Q - 1 ≠ 0 := sub_ne_zero.mpr hQ1; field_simp
/-- Denominator-cleared real-parameter Gaussian $q$-binomial expansion for all `s, h : ℝ`,
`0 < q`, and `n, k : ℕ`. -/
theorem sub_one_pow_mul_realGenQStirlingSecond_eq_sum_qBinom (s h : ℝ) {q : ℝ} (hq : 0 < q)
    (n k : ℕ) :
    (1 - q) ^ (n - k) * realGenQStirlingSecond s h q n k =
      h ^ (n - k) * ∑ t₃ ∈ Finset.Icc k n, ∑ t₂ ∈ Finset.Icc k t₃, ∑ t₁ ∈ Finset.Icc k t₂,
        (-1 : ℝ) ^ (t₃ - t₂ + t₁ - k) *
          q ^ ((s - 1) * ((t₁ - k).choose 2 : ℝ) - (s - 1) * (t₁.choose 2 : ℝ) +
            s * (t₃.choose 2 : ℝ)) *
          (t₃.choose t₂ : ℝ) * (t₂.choose t₁ : ℝ) *
          QAnalogue.qBinom (q ^ s) n t₃ * QAnalogue.qBinom (q ^ (s - 1)) t₁ k := by
  rcases lt_or_ge n k with hnk | hk
  · simp [realGenQStirlingSecond_of_lt s h q hnk, Finset.Icc_eq_empty (not_le_of_gt hnk)]
  · let Q : ℝ := q⁻¹; have hQpos : 0 < Q := inv_pos.mpr hq
    let v : ℕ → ℝ := fun i ↦ (Q ^ s) ^ i; let w : ℕ → ℝ := fun i ↦ -((Q ^ (s - 1)) ^ i)
    let v' : ℕ → ℝ := fun i ↦ v i - 1; let w' : ℕ → ℝ := fun i ↦ w i + 1
    have hsub := genStirlingA_sub_const (1 : ℝ) (-1 : ℝ) v w v' w'
      (fun _ ↦ by dsimp [v']; ring) (fun _ ↦ by dsimp [w']; ring) (n := n) (k := k)
    have hv' : v' = fun i ↦ (Q - 1) * realStirlingWeightV0 q s i :=
      funext fun i ↦ rpow_mul_sub_one_eq hQpos s i
    have hw' : w' = fun i ↦ (Q - 1) * realStirlingWeightW0 q s i := funext fun i ↦ by
      dsimp [w', w, realStirlingWeightW0]
      rw [show -(Q ^ (s - 1)) ^ i + 1 = -((Q ^ (s - 1)) ^ i - 1) by ring,
        rpow_mul_sub_one_eq hQpos (s - 1) i]; ring
    have hQsub : Q - 1 = q⁻¹ * (1 - q) := by
      dsimp [Q]; rw [mul_sub, mul_one, inv_mul_cancel₀ hq.ne']
    have hLHS : (1 - q) ^ (n - k) * realGenQStirlingSecond s h q n k =
        h ^ (n - k) * q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) *
          genStirlingA v' w' n k := by
      rw [hv', hw', genStirlingA_smul, realGenQStirlingSecond_eq_rpow_mul_genStirlingA hq,
        genStirlingA_realStirlingWeight_eq_smul, hQsub, mul_pow, mul_pow]; ring
    rw [hLHS, hsub, mul_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun t₃ ht₃ ↦ ?_
    have ht₃n := (Finset.mem_Icc.mp ht₃).2; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_; have hkt₁ := (Finset.mem_Icc.mp ht₁).1
    have hqs := Real.rpow_pos_of_pos hq s; have hqs1 := Real.rpow_pos_of_pos hq (s - 1)
    have hgv : genStirlingA v 0 n t₃ =
        q ^ (-(s * ((n - t₃).choose 2 : ℝ))) * QAnalogue.qBinom (q ^ s) n t₃ *
          q ^ (s * ((t₃.choose 2 : ℝ) + ((n - t₃).choose 2 : ℝ) - (n.choose 2 : ℝ))) := by
      rw [genStirlingA_zero_right_pow, Real.inv_rpow hq.le s, ← Real.rpow_natCast,
        Real.inv_rpow hqs.le, ← Real.rpow_neg hqs.le, ← Real.rpow_mul hq.le,
        qBinom_rpow_inv_eq hqs ht₃n, ← Real.rpow_mul hq.le, mul_neg]; ring
    have hgw : genStirlingA 0 w t₁ k = (-1 : ℝ) ^ (t₁ - k) * QAnalogue.qBinom (q ^ (s - 1)) t₁ k *
        q ^ ((s - 1) * ((k.choose 2 : ℝ) + ((t₁ - k).choose 2 : ℝ) - (t₁.choose 2 : ℝ))) := by
      rw [show w = fun i ↦ (-1 : ℝ) * (Q ^ (s - 1)) ^ i from funext fun _ ↦ by dsimp [w]; ring,
        genStirlingA_smul_right, genStirlingA_zero_left_pow, Real.inv_rpow hq.le (s - 1),
        qBinom_rpow_inv_eq hqs1 hkt₁, ← Real.rpow_mul hq.le]; ring
    have hneg1 : (-1 : ℝ) ^ (t₃ - t₂) * (-(-1 : ℝ)) ^ (t₂ - t₁) * (-1 : ℝ) ^ (t₁ - k) =
        (-1 : ℝ) ^ (t₃ - t₂ + t₁ - k) := by
      rw [neg_neg, one_pow, mul_one, ← pow_add,
        show t₃ - t₂ + t₁ - k = t₃ - t₂ + (t₁ - k) by omega]
    have hq_prod : q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) *
          q ^ (-(s * ((n - t₃).choose 2 : ℝ))) *
          q ^ (s * ((t₃.choose 2 : ℝ) + ((n - t₃).choose 2 : ℝ) - (n.choose 2 : ℝ))) *
          q ^ ((s - 1) * ((k.choose 2 : ℝ) + ((t₁ - k).choose 2 : ℝ) - (t₁.choose 2 : ℝ))) =
        q ^ ((s - 1) * ((t₁ - k).choose 2 : ℝ) - (s - 1) * (t₁.choose 2 : ℝ) +
          s * (t₃.choose 2 : ℝ)) := by
      rw [← Real.rpow_add hq, ← Real.rpow_add hq, ← Real.rpow_add hq]; congr 1; ring
    rw [hgv, hgw, ← hq_prod, ← hneg1]; ring
/-- Real-parameter Gaussian $q$-binomial expansion for all `s, h : ℝ`, `0 < q`, `q ≠ 1`,
and all `n, k : ℕ`. -/
theorem realGenQStirlingSecond_eq_sum_qBinom (s h : ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (n k : ℕ) :
    realGenQStirlingSecond s h q n k =
      h ^ (n - k) * (1 - q) ^ ((k : ℤ) - n) *
        ∑ t₃ ∈ Finset.Icc k n, ∑ t₂ ∈ Finset.Icc k t₃, ∑ t₁ ∈ Finset.Icc k t₂,
          (-1 : ℝ) ^ (t₃ - t₂ + t₁ - k) *
            q ^ ((s - 1) * ((t₁ - k).choose 2 : ℝ) - (s - 1) * (t₁.choose 2 : ℝ) +
              s * (t₃.choose 2 : ℝ)) *
            (t₃.choose t₂ : ℝ) * (t₂.choose t₁ : ℝ) *
            QAnalogue.qBinom (q ^ s) n t₃ * QAnalogue.qBinom (q ^ (s - 1)) t₁ k := by
  rcases lt_or_ge n k with hnk | hk
  · simp [realGenQStirlingSecond_of_lt s h q hnk, Finset.Icc_eq_empty (not_le_of_gt hnk)]
  · have hsub := congrArg (fun x ↦ (1 - q) ^ ((k : ℤ) - n) * x)
      (sub_one_pow_mul_realGenQStirlingSecond_eq_sum_qBinom s h hq n k)
    have hcancel : (1 - q) ^ ((k : ℤ) - n) * (1 - q) ^ (n - k) = 1 := by
      rw [← zpow_natCast (1 - q) (n - k), ← zpow_add₀ (sub_ne_zero.mpr hq1.symm),
        show ((k : ℤ) - n) + ((n - k : ℕ) : ℤ) = 0 by rw [Int.ofNat_sub hk]; ring, zpow_zero]
    rw [← mul_assoc, hcancel, one_mul] at hsub; simpa [mul_left_comm, mul_assoc] using hsub

end RealSection1Extensions

section RealWordCompositionAndRookFactorization

/-- Pre-weight block transition factor
$\Gamma_{q, s}[j, r', s'] = q^{r'(s' - j)} \begin{bmatrix} s' \\ j \end{bmatrix}_{q^{s - 1}}
\prod_{i = 0}^{j - 1} [r' + i(s - 1)]_q$ for real parameters `q, s, r' : ℝ` and `j, s' : ℕ`. -/
noncomputable def realWordGamma (q s : ℝ) (j : ℕ) (r' : ℝ) (s' : ℕ) : ℝ :=
  q ^ (r' * ((s' : ℝ) - (j : ℝ))) * QAnalogue.qBinom (q ^ (s - 1)) s' j *
    ∏ i ∈ Finset.range j, qIntReal q (r' + (i : ℝ) * (s - 1))
/-- Unapplied unfolding of `realWordGamma`. -/
lemma realWordGamma_def (q s : ℝ) (j : ℕ) (r' : ℝ) :
    realWordGamma q s j r' = fun s' : ℕ ↦
      q ^ (r' * ((s' : ℝ) - (j : ℝ))) * QAnalogue.qBinom (q ^ (s - 1)) s' j *
        ∏ i ∈ Finset.range j, qIntReal q (r' + (i : ℝ) * (s - 1)) := by rfl
/-- Evaluation of `realWordGamma` at `s'`. -/
@[simp, grind =] lemma realWordGamma_apply (q s : ℝ) (j : ℕ) (r' : ℝ) (s' : ℕ) :
    realWordGamma q s j r' s' =
      q ^ (r' * ((s' : ℝ) - (j : ℝ))) * QAnalogue.qBinom (q ^ (s - 1)) s' j *
        ∏ i ∈ Finset.range j, qIntReal q (r' + (i : ℝ) * (s - 1)) := by rfl

private def prependConstColsWithBound (H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) : ℕ →
    { B' : FerrersBoard // ∀ c : Fin B'.numCols, B'.colHeight c ≤ H }
  | 0 => ⟨B, hH⟩
  | s' + 1 => let p := prependConstColsWithBound H B hH s'
    ⟨FerrersBoard.cons H p.1 p.2, Fin.cases le_rfl p.2⟩

/-- Prepend `s'` columns of constant height `H` to a Ferrers board `B`, where every column of
`B` has height at most `H`. -/
def prependConstCols (s' H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) : FerrersBoard :=
  (prependConstColsWithBound H B hH s').1
/-- Every column height of `prependConstCols s' H B hH` is at most `H`. -/
lemma prependConstCols_colHeight_le (s' H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) :
    ∀ c : Fin (prependConstCols s' H B hH).numCols,
      (prependConstCols s' H B hH).colHeight c ≤ H := (prependConstColsWithBound H B hH s').2
/-- Base case `prependConstCols 0 H B hH = B`. -/
@[simp, grind =] lemma prependConstCols_zero (H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) : prependConstCols 0 H B hH = B := by rfl
/-- Step unfolding of `prependConstCols`. -/
lemma prependConstCols_succ (s' H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) :
    prependConstCols (s' + 1) H B hH = FerrersBoard.cons H (prependConstCols s' H B hH)
      (prependConstCols_colHeight_le s' H B hH) := by rfl
/-- Number of columns of `prependConstCols s' H B hH`. -/
@[simp, grind =] lemma prependConstCols_numCols (s' H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) :
    (prependConstCols s' H B hH).numCols = s' + B.numCols := by
  induction s' with | zero => simp | succ s' ih =>
    rw [prependConstCols_succ, FerrersBoard.cons_numCols, ih]; ring

private lemma realRookNumber_cons_of_all_le (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realRookNumber (FerrersBoard.cons H B' hH) s h q k =
      (if k = 0 then 0 else h * qIntReal q ((H : ℝ) + ((k - 1 : ℕ) : ℝ) * (s - 1)) *
        realRookNumber B' s h q (k - 1)) +
        q ^ ((H : ℝ) + (k : ℝ) * (s - 1)) * realRookNumber B' s h q k := by
  cases k with
  | zero => simp [realRookNumber_cons_zero H B' hH s h hq]
  | succ k' =>
    rw [realRookNumber_cons_succ H B' hH s h hq k']
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring

/-- Pre-weight block transition lemma: prepending `s'` columns of constant height `H` onto `B`
transforms `realRookNumber` via `realWordGamma`:
$R_{s,h,q}[B', m] = \sum_{j = 0}^{s'} h^j \Gamma_{q, s}[j, H + (m - j)(s - 1), s']
R_{s,h,q}[B, m - j]$ for all `0 < q` and `s, h : ℝ`. -/
theorem realRookNumber_prependConstCols (s' H : ℕ) (B : FerrersBoard)
    (hH : ∀ c : Fin B.numCols, B.colHeight c ≤ H) (s h : ℝ) {q : ℝ} (hq : 0 < q) (m : ℕ) :
    realRookNumber (prependConstCols s' H B hH) s h q m =
      ∑ j ∈ Finset.Iic (min s' m),
        h ^ j * realWordGamma q s j ((H : ℝ) + ((m - j : ℕ) : ℝ) * (s - 1)) s' *
          realRookNumber B s h q (m - j) := by
  induction s' generalizing m with
  | zero => rw [show Finset.Iic (min 0 m) = {0} from by ext; simp]; simp [prependConstCols_zero]
  | succ s' ih =>
    let R : ℕ → ℝ := fun j ↦ (H : ℝ) + ((m - j : ℕ) : ℝ) * (s - 1)
    let term (j : ℕ) : ℝ := h ^ j * realWordGamma q s j (R j) s' * realRookNumber B s h q (m - j)
    let prev (j : ℕ) : ℝ := h * qIntReal q ((H : ℝ) + ((m - 1 : ℕ) : ℝ) * (s - 1)) *
      (h ^ (j - 1) * realWordGamma q s (j - 1) (R j) s' * realRookNumber B s h q (m - j))
    rw [prependConstCols_succ, realRookNumber_cons_of_all_le H _ _ s h hq m, ih m]
    have hsplit_main : q ^ ((H : ℝ) + (m : ℝ) * (s - 1)) * ∑ j ∈ Finset.Iic (min s' m), term j =
        ∑ j ∈ Finset.Iic (min (s' + 1) m),
          if j ≤ s' then q ^ ((H : ℝ) + (m : ℝ) * (s - 1)) * term j else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_Iic, Finset.mem_filter]; omega)
        fun _ _ ↦ rfl
    have hsplit_prev : (if m = 0 then 0 else h * qIntReal q ((H : ℝ) + ((m - 1 : ℕ) : ℝ) *
          (s - 1)) * realRookNumber (prependConstCols s' H B hH) s h q (m - 1)) =
        ∑ j ∈ Finset.Iic (min (s' + 1) m), if j ≠ 0 then prev j else 0 := by
      cases m with
      | zero => rw [show Finset.Iic (min (s' + 1) 0) = {0} from by ext; simp]; simp
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih m', Finset.mul_sum]
        have hshift :
            (∑ j ∈ Finset.Iic (min s' m'), h * qIntReal q ((H : ℝ) + (m' : ℝ) * (s - 1)) *
              (h ^ j * realWordGamma q s j ((H : ℝ) + ((m' - j : ℕ) : ℝ) * (s - 1)) s' *
                realRookNumber B s h q (m' - j))) =
            ∑ j ∈ Finset.Icc 1 (min (s' + 1) (m' + 1)), prev j :=
          Finset.sum_nbij (· + 1)
            (fun _ hj ↦ by simp only [Finset.mem_Iic, Finset.mem_Icc, le_min_iff] at hj ⊢; omega)
            (fun _ _ _ _ hab ↦ Nat.succ.inj hab) (fun j hj ↦ by
              simp only [Finset.mem_coe, Finset.mem_Icc, le_min_iff] at hj
              exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Iic.mpr (by omega)), by
                dsimp only; omega⟩) (fun _ _ ↦ by simp [prev, R])
        rw [hshift]; symm; rw [← Finset.sum_filter]
        exact Finset.sum_congr
          (by ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic]; omega)
          fun _ _ ↦ rfl
    rw [hsplit_prev, hsplit_main, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le := le_trans (Finset.mem_Iic.mp hj) (min_le_left _ _)
    have hj_m := le_trans (Finset.mem_Iic.mp hj) (min_le_right _ _)
    have hRm : (H : ℝ) + (m : ℝ) * (s - 1) = R j + (j : ℝ) * (s - 1) := by
      dsimp only [R]; rw [Nat.cast_sub hj_m]; ring
    cases j with
    | zero =>
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.zero_le, zero_add, term,
        realWordGamma_apply, pow_zero, one_mul, Nat.cast_zero, sub_zero,
        QAnalogue.qBinom_zero_right, mul_one, Finset.prod_range_zero, hRm, zero_mul, add_zero]
      rw [← mul_assoc (q ^ R 0), ← Real.rpow_add hq]; congr 2; dsimp only [R]; push_cast; ring
    | succ j' =>
      set Rj : ℝ := R (j' + 1)
      have hR1 : (H : ℝ) + ((m - 1 : ℕ) : ℝ) * (s - 1) = Rj + (j' : ℝ) * (s - 1) := by
        dsimp only [Rj, R]; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub hj_m]
        push_cast; ring
      have hprod_succ := Finset.prod_range_succ (fun i ↦ qIntReal q (Rj + (i : ℝ) * (s - 1))) j'
      have hRj_eq : (H : ℝ) + ((m - (j' + 1) : ℕ) : ℝ) * (s - 1) = Rj := rfl
      by_cases hjs : j' + 1 ≤ s'
      · simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte, hjs, prev, term,
          Nat.add_sub_cancel, realWordGamma_apply, hR1, hRm, pow_succ',
          QAnalogue.qBinom_succ_succ, hRj_eq]
        rw [show q ^ (s - 1) * (q ^ (s - 1)) ^ j' = q ^ ((s - 1) * ((j' + 1 : ℕ) : ℝ)) by
            rw [← pow_succ', ← Real.rpow_natCast (q ^ (s - 1)), ← Real.rpow_mul hq.le],
          show Rj * ((s' : ℝ) - (j' : ℝ)) = Rj * (((s' + 1 : ℕ) : ℝ) - ((j' + 1 : ℕ) : ℝ)) by
            push_cast; ring, show R (j' + 1) = Rj from rfl, hprod_succ]
        push_cast
        have hr1 : q ^ (Rj + ((j' : ℝ) + 1) * (s - 1)) * q ^ (Rj * ((s' : ℝ) - ((j' : ℝ) + 1))) =
            q ^ (Rj * ((s' : ℝ) + 1 - ((j' : ℝ) + 1))) * q ^ ((s - 1) * ((j' : ℝ) + 1)) := by
          rw [← Real.rpow_add hq, ← Real.rpow_add hq]; congr 1; ring
        linear_combination (h * h ^ j' * qIntReal q (Rj + (j' : ℝ) * (s - 1)) *
          (∏ x ∈ Finset.range j', qIntReal q (Rj + (x : ℝ) * (s - 1))) *
          realRookNumber B s h q (m - (j' + 1)) *
          QAnalogue.qBinom (q ^ (s - 1)) s' (j' + 1)) * hr1
      · obtain rfl : s' = j' := by omega
        simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte, Nat.not_succ_le_self,
          add_zero, Nat.add_sub_cancel, prev, realWordGamma_apply, hR1, QAnalogue.qBinom_self,
          pow_succ', hRj_eq]
        rw [hprod_succ, show Rj * ((s' : ℝ) - (s' : ℝ)) = 0 by ring,
          show Rj * (((s' + 1 : ℕ) : ℝ) - ((s' + 1 : ℕ) : ℝ)) = 0 by simp]; ring

private lemma boardOfWord_drop_V (r : ℕ) (w : List WordStep) :
    boardOfWord (List.replicate r .V ++ w) = boardOfWord w := by
  induction r with | zero => rfl | succ r ih => simp [List.replicate_succ, boardOfWord_V_cons, ih]
private lemma ferrersBoard_cons_congr {H₁ H₂ : ℕ} {B₁ B₂ : FerrersBoard} (hH : H₁ = H₂)
    (hB : B₁ = B₂) (h₁ : ∀ c, B₁.colHeight c ≤ H₁) (h₂ : ∀ c, B₂.colHeight c ≤ H₂) :
    FerrersBoard.cons H₁ B₁ h₁ = FerrersBoard.cons H₂ B₂ h₂ := by subst hH; subst hB; rfl
private lemma boardOfWord_prependConstCols_append (s' H : ℕ) (w : List WordStep)
    (hw : H = w.count .V) (hH : ∀ c, (boardOfWord w).colHeight c ≤ H) :
    boardOfWord (List.replicate s' .U ++ w) = prependConstCols s' H (boardOfWord w) hH := by
  subst hw; induction s' with | zero => simp [prependConstCols_zero] | succ s' ih =>
    rw [List.replicate_succ, List.cons_append, boardOfWord_U_cons, prependConstCols_succ]
    exact ferrersBoard_cons_congr (by simp [List.count_append, List.count_replicate]) ih _ _
private lemma boardOfWord_wordH_succ (r_vec s_vec : ℕ → ℕ) (n : ℕ) :
    boardOfWord (wordH r_vec s_vec (n + 1)) =
      prependConstCols (s_vec n) (∑ i ∈ Finset.range n, r_vec i)
        (boardOfWord (wordH r_vec s_vec n))
        (fun c ↦ (wordH_count_V r_vec s_vec n) ▸ boardOfWord_colHeight_le _ c) := by
  rw [show wordH r_vec s_vec (n + 1) = List.replicate (r_vec n) .V ++
    (List.replicate (s_vec n) .U ++ wordH r_vec s_vec n) by rw [wordH_succ, List.append_assoc],
    boardOfWord_drop_V]
  exact boardOfWord_prependConstCols_append _ _ _ (wordH_count_V _ _ _).symm _

/-- Real-parameter explicit weak-composition formula for `realWordGenQStirling` when `1 ≤ n`,
`k ≤ ∑ i ∈ Finset.range n, s_vec i`, `0 < q`, and `s, h : ℝ`. -/
theorem realWordGenQStirling_eq_sum_realWordGamma (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (s h : ℝ) {q : ℝ} (hq : 0 < q) {k : ℕ} (hk : k ≤ ∑ i ∈ Finset.range n, s_vec i) :
    realWordGenQStirling r_vec s_vec n s h q k =
      h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) *
        ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1)))
            ((∑ i ∈ Finset.range n, s_vec i) - k),
          ∏ i : Fin (n - 1),
            realWordGamma q s (j i)
              ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℝ)) +
                (∑ u ∈ Finset.univ.filter (· < i), (j u : ℝ)) * (s - 1))
              (s_vec (i.val + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  rw [Nat.add_sub_cancel, realWordGenQStirling_eq_realRookNumber r_vec s_vec (m + 1) s h q hk,
    realRookNumber_eq_pow_mul_one _ s h hq]; congr 1
  let G : ∀ m : ℕ, (Fin m → ℕ) → ℝ := fun m j ↦ ∏ i : Fin m, realWordGamma q s (j i)
    ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℝ)) +
      (∑ u ∈ Finset.univ.filter (· < i), (j u : ℝ)) * (s - 1)) (s_vec (i.val + 1))
  suffices key : ∀ (m M : ℕ), realRookNumber (boardOfWord (wordH r_vec s_vec (m + 1))) s 1 q M =
      ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) M, G m j from
    key m ((∑ i ∈ Finset.range (m + 1), s_vec i) - k)
  intro m'; induction m' with
  | zero =>
    intro M; rw [boardOfWord_wordH_succ, realRookNumber_prependConstCols _ _ _ _ s 1 hq M]
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add, one_pow, one_mul,
      wordH_zero]
    cases M with
    | zero =>
      rw [show Finset.Iic (min (s_vec 0) 0) = {0} from by ext; simp,
        show Finset.piAntidiag (Finset.univ : Finset (Fin 0)) 0 = {Fin.elim0} by
          ext; simp [funext_iff]]
      simp [realRookNumber_nil_zero_local, G]
    | succ M' =>
      rw [show Finset.piAntidiag (Finset.univ : Finset (Fin 0)) (M' + 1) = ∅ by ext; simp,
        Finset.sum_empty]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases lt_or_eq_of_le (le_trans (Finset.mem_Iic.mp hj) (min_le_right _ _)) with hlt | rfl
      · rw [realRookNumber_eq_zero_of_numCols_lt _ s 1 q (by simp [boardOfWord_numCols]; omega),
          mul_zero]
      · simp [realWordGamma_apply, Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos M'))]
  | succ m' ih =>
    intro M; rw [boardOfWord_wordH_succ, realRookNumber_prependConstCols _ _ _ _ s 1 hq M]
    simp_rw [one_pow, one_mul, ih]; set Rprev : ℕ := ∑ t ∈ Finset.range (m' + 1), r_vec t
    let gam (j : ℕ) : ℝ :=
      realWordGamma q s j ((Rprev : ℝ) + ((M - j : ℕ) : ℝ) * (s - 1)) (s_vec (m' + 1))
    rw [Finset.sum_subset (fun j hj ↦ Finset.mem_Iic.mpr
        (le_trans (Finset.mem_Iic.mp hj) (min_le_right _ _))) fun j hj hnot ↦ by
      have hgt : s_vec (m' + 1) < j := by
        have hjm := Finset.mem_Iic.mp hj; by_contra! hle
        exact hnot (Finset.mem_Iic.mpr (le_min hle hjm))
      exact mul_eq_zero_of_left
        (by rw [realWordGamma_apply, QAnalogue.qBinom_eq_zero_of_lt _ hgt, mul_zero, zero_mul]) _]
    simp_rw [Finset.mul_sum, mul_comm _ (G m' _)]
    change ∑ j ∈ Finset.Iic M, ∑ j' ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m')) (M - j),
      G m' j' * gam j = _
    rw [Finset.sum_sigma']; symm
    refine Finset.sum_bij' (fun f _ ↦ ⟨f (Fin.last m'), fun i ↦ f i.castSucc⟩)
      (fun p _ ↦ Fin.snoc (α := fun _ ↦ ℕ) p.2 p.1)
      (fun f hf ↦ by
        simp only [Finset.mem_piAntidiag, Fin.sum_univ_castSucc, Finset.mem_sigma,
          Finset.mem_Iic] at hf ⊢
        exact ⟨by omega, by omega, fun _ _ ↦ Finset.mem_univ _⟩)
      (fun p hp ↦ by
        have hp' := Finset.mem_sigma.mp hp
        simp only [Finset.mem_Iic, Finset.mem_piAntidiag] at hp'
        simp only [Finset.mem_piAntidiag, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨by rw [hp'.2.1, Nat.sub_add_cancel hp'.1], fun _ _ ↦ Finset.mem_univ _⟩)
      (fun f _ ↦ by ext i; induction i using Fin.lastCases <;> simp)
      (fun p _ ↦ Sigma.ext (by simp) (heq_of_eq (by ext; simp)))
      (fun f hf ↦ by
        simp only [Finset.mem_piAntidiag, Fin.sum_univ_castSucc] at hf
        dsimp only [G, gam]; rw [Fin.prod_univ_castSucc]; congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Fin.val_castSucc, show (∑ u ∈ Finset.univ.filter (· < i.castSucc), (f u : ℝ)) =
              ∑ u ∈ Finset.univ.filter (· < i), (f u.castSucc : ℝ) by
            simp only [Finset.sum_filter, Fin.sum_univ_castSucc, not_lt_of_ge (Fin.le_last _),
              ↓reduceIte, add_zero, Fin.castSucc_lt_castSucc_iff]]
        · have hf_last : (∑ u ∈ Finset.univ.filter (· < Fin.last m'), (f u : ℝ)) =
              ∑ u : Fin m', (f u.castSucc : ℝ) := by
            simp only [Finset.sum_filter, Fin.sum_univ_castSucc, lt_irrefl, ↓reduceIte, add_zero,
              Fin.castSucc_lt_last]
          have hsum_cast : (M - f (Fin.last m') : ℕ) = ∑ i : Fin m', f i.castSucc := by omega
          simp [Fin.val_last, hf_last, hsum_cast, Rprev])

private lemma sum_filter_lt_le_val_real {m : ℕ} {j : Fin m → ℕ} (hj : ∀ u, j u ≤ 1)
    (i : Fin m) : ∑ u ∈ Finset.univ.filter (· < i), j u ≤ i.val := by
  let S := Finset.univ.filter (· < i)
  have hf : Function.Injective (fun u : S ↦ (⟨u.1.val, (Finset.mem_filter.mp u.2).2⟩ :
      Fin i.val)) := fun _ _ h ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))
  exact (Finset.sum_le_sum fun u _ ↦ hj u).trans (by
    simpa using (Fintype.card_le_of_injective _ hf).trans_eq (Fintype.card_fin i.val))

/-- Real-parameter binary-composition product formula for `realGenQStirlingSecond s h q n k`
(`1 ≤ n`, `k ≤ n`, `0 < q`, and all `s, h : ℝ`). -/
theorem realGenQStirlingSecond_eq_sum_qBinom_prod (s h : ℝ) {q : ℝ} (hq : 0 < q)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    realGenQStirlingSecond s h q n k =
      h ^ (n - k) *
        ∑ j ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1))) (n - k)).filter
            (fun j ↦ ∀ i, j i ≤ 1),
          ∏ i : Fin (n - 1),
            let M : ℝ := (i.val + 1 : ℝ) +
              (∑ u ∈ Finset.univ.filter (· < i), (j u : ℝ)) * (s - 1)
            if j i = 0 then q ^ M else qIntReal q M := by
  have hsum1 : (∑ _i ∈ Finset.range n, (1 : ℕ)) = n := by simp
  rw [← realWordGenQStirling_ones_eq, realWordGenQStirling_eq_sum_realWordGamma (fun _ ↦ 1)
      (fun _ ↦ 1) hn s h hq (by simpa [hsum1] using hk)]
  simp only [hsum1, Nat.cast_one]; congr 1
  rw [← Finset.sum_subset (Finset.filter_subset (fun j ↦ ∀ i, j i ≤ 1) _) ?_]
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hj1 := (Finset.mem_filter.mp hj).2
    rw [show (∑ _t ∈ Finset.range (i.val + 1), (1 : ℝ)) = (i.val + 1 : ℝ) by simp,
      realWordGamma_apply]
    have hji := hj1 i; interval_cases (j i) <;> simp
  · intro j hjA hnot
    have hnot1 : ¬ ∀ i, j i ≤ 1 := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hjA, h1⟩)
    push Not at hnot1; obtain ⟨i₀, hi₀⟩ := hnot1
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      rw [realWordGamma_apply, QAnalogue.qBinom_eq_zero_of_lt _ hi₀, mul_zero, zero_mul])

/-- Agreement of `realGenQStirlingSecond_eq_sum_qBinom_prod` with `QAnalogue.qBinom` when
`s : ℕ` (`1 ≤ n`, `k ≤ n`, `0 < q`). -/
theorem realGenQStirlingSecond_natCast_eq_sum_qBinom_prod (s : ℕ) (h : ℝ) {q : ℝ} (hq : 0 < q)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    realGenQStirlingSecond (s : ℝ) h q n k =
      h ^ (n - k) *
        ∑ j ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1))) (n - k)).filter
            (fun j ↦ ∀ i, j i ≤ 1),
          ∏ i : Fin (n - 1),
            q ^ (((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * s -
                  ∑ u ∈ Finset.univ.filter (· < i), j u) * (1 - j i)) *
              QAnalogue.qBinom q ((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * s -
                ∑ u ∈ Finset.univ.filter (· < i), j u) (j i) := by
  rw [realGenQStirlingSecond_eq_sum_qBinom_prod (s : ℝ) h hq hn hk]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hj1 := (Finset.mem_filter.mp hj).2; set Ju := ∑ u ∈ Finset.univ.filter (· < i), j u
  have hJu_le : Ju ≤ (i.val + 1) + Ju * s :=
    le_trans (le_trans (sum_filter_lt_le_val_real hj1 i) (Nat.le_succ _)) (Nat.le_add_right _ _)
  have hM : (i.val + 1 : ℝ) + (∑ u ∈ Finset.univ.filter (· < i), (j u : ℝ)) * ((s : ℝ) - 1) =
      (((i.val + 1) + Ju * s - Ju : ℕ) : ℝ) := by rw [Nat.cast_sub hJu_le]; push_cast [Ju]; ring
  have hji := hj1 i
  interval_cases (j i) <;> simp [hM, Real.rpow_natCast, QAnalogue.qBinom_one_right]

private lemma prod_cols_congr {B₁ B₂ : FerrersBoard} (h : B₁ = B₂) (s q x : ℝ) :
    (∏ c : Fin B₁.numCols,
      qIntReal q ((x - ((B₁.numCols - 1 - c.val : ℕ) : ℝ)) * (1 - s) + (B₁.colHeight c : ℝ))) =
    ∏ c : Fin B₂.numCols,
      qIntReal q ((x - ((B₂.numCols - 1 - c.val : ℕ) : ℝ)) * (1 - s) + (B₂.colHeight c : ℝ)) := by
  subst h; rfl
private lemma prod_cols_cons (H : ℕ) (B' : FerrersBoard)
    (hH : ∀ c : Fin B'.numCols, B'.colHeight c ≤ H) (s q x : ℝ) :
    (∏ c : Fin (FerrersBoard.cons H B' hH).numCols,
      qIntReal q ((x - (((FerrersBoard.cons H B' hH).numCols - 1 - c.val : ℕ) : ℝ)) *
        (1 - s) + ((FerrersBoard.cons H B' hH).colHeight c : ℝ))) =
    qIntReal q ((x - (B'.numCols : ℝ)) * (1 - s) + (H : ℝ)) *
      ∏ c : Fin B'.numCols, qIntReal q
        ((x - ((B'.numCols - 1 - c.val : ℕ) : ℝ)) * (1 - s) + (B'.colHeight c : ℝ)) := by
  change (∏ c : Fin (B'.numCols + 1), qIntReal q ((x - ((B'.numCols + 1 - 1 - c.val : ℕ) : ℝ)) *
    (1 - s) + ((FerrersBoard.cons H B' hH).colHeight c : ℝ))) = _
  rw [Fin.prod_univ_succ]; congr 1; refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [FerrersBoard.cons_colHeight_succ, Fin.val_succ,
    show B'.numCols + 1 - 1 - (c.val + 1) = B'.numCols - 1 - c.val by omega]

/-- Goldman--Haglund rook factorization theorem for ANY Ferrers board `B`, real parameters
`s, x : ℝ`, and `0 < q`:
$$\prod_{c = 0}^{M - 1} [(x - (M - 1 - c))(1 - s) + h_c]_q =
\sum_{k = 0}^M R_{s, 1, q}[B, M - k] \prod_{m = 0}^{k - 1} [(x - m)(1 - s)]_q.$$ -/
theorem realRookNumber_factorization (B : FerrersBoard) (s : ℝ) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    (∏ c : Fin B.numCols,
      qIntReal q ((x - ((B.numCols - 1 - c.val : ℕ) : ℝ)) * (1 - s) + (B.colHeight c : ℝ))) =
    ∑ k ∈ Finset.range (B.numCols + 1),
      realRookNumber B s 1 q (B.numCols - k) *
        ∏ m ∈ Finset.range k, qIntReal q ((x - (m : ℝ)) * (1 - s)) := by
  suffices key : ∀ M : ℕ, ∀ B : FerrersBoard, B.numCols = M →
      (∏ c : Fin B.numCols,
        qIntReal q ((x - ((B.numCols - 1 - c.val : ℕ) : ℝ)) * (1 - s) + (B.colHeight c : ℝ))) =
      ∑ k ∈ Finset.range (B.numCols + 1),
        realRookNumber B s 1 q (B.numCols - k) *
          ∏ m ∈ Finset.range k, qIntReal q ((x - (m : ℝ)) * (1 - s)) from key B.numCols B rfl
  intro M; induction M with
  | zero =>
    intro B hB
    obtain rfl : B = boardOfWord [] :=
      FerrersBoard.ext_of_eq (by rw [hB, boardOfWord_numCols]; rfl) fun c ↦ Fin.elim0 (c.cast hB)
    simp [boardOfWord_numCols, realRookNumber_nil_zero_local]
  | succ M ih =>
    intro B hB; obtain ⟨H, B', hH, rfl⟩ := ferrersBoard_eq_cons hB
    have hnum := FerrersBoard.cons_numCols H B' hH; have hB' : B'.numCols = M := by omega
    rw [prod_cols_cons, ih B' hB', hnum, hB']
    set P : ℕ → ℝ := fun k ↦ ∏ m ∈ Finset.range k, qIntReal q ((x - (m : ℝ)) * (1 - s))
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k hk ↦ show qIntReal q ((x - (M : ℝ)) * (1 - s) +
        (H : ℝ)) * (realRookNumber B' s 1 q (M - k) * P k) =
        realRookNumber B' s 1 q (M - k) * (qIntReal q ((H : ℝ) + ((M - k : ℕ) : ℝ) * (s - 1)) *
          P k) + (q ^ ((H : ℝ) + ((M - k : ℕ) : ℝ) * (s - 1)) * realRookNumber B' s 1 q (M - k)) *
          P (k + 1) by
      have hexp : (x - (M : ℝ)) * (1 - s) + (H : ℝ) =
          ((H : ℝ) + ((M - k : ℕ) : ℝ) * (s - 1)) + (x - (k : ℝ)) * (1 - s) := by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
      rw [hexp, qIntReal_add hq, show P (k + 1) = P k * qIntReal q ((x - (k : ℝ)) * (1 - s)) from
        Finset.prod_range_succ (fun m ↦ qIntReal q ((x - (m : ℝ)) * (1 - s))) k]; ring,
      Finset.sum_add_distrib, show (∑ k ∈ Finset.range (M + 1), realRookNumber B' s 1 q (M - k) *
          (qIntReal q ((H : ℝ) + ((M - k : ℕ) : ℝ) * (s - 1)) * P k)) =
        ∑ k ∈ Finset.range (M + 2), (if k = M + 1 then 0 else
          qIntReal q ((H : ℝ) + ((M - k : ℕ) : ℝ) * (s - 1)) *
            realRookNumber B' s 1 q (M - k)) * P k by
      rw [Finset.sum_range_succ _ (M + 1)]; simp only [↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk_ne : k ≠ M + 1 := by have := Finset.mem_range.mp hk; omega
        simp only [hk_ne, ↓reduceIte]; ring,
      show (∑ k ∈ Finset.range (M + 1), (q ^ ((H : ℝ) + ((M - k : ℕ) : ℝ) * (s - 1)) *
          realRookNumber B' s 1 q (M - k)) * P (k + 1)) =
        ∑ k ∈ Finset.range (M + 2), (if k = 0 then 0 else
          q ^ ((H : ℝ) + ((M + 1 - k : ℕ) : ℝ) * (s - 1)) *
            realRookNumber B' s 1 q (M + 1 - k)) * P k by
      symm; rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); rw [← add_mul]; congr 1
    by_cases hk0 : k = 0
    · subst hk0; simp [realRookNumber_cons_succ H B' hH s 1 hq M,
        realRookNumber_eq_zero_of_numCols_lt B' s 1 q (by omega : B'.numCols < M + 1)]
    · by_cases hkM : k = M + 1
      · subst hkM; simp [realRookNumber_cons_zero H B' hH s 1 hq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkM, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
          show M + 1 - k = (M - k) + 1 by omega, realRookNumber_cons_succ H B' hH s 1 hq (M - k),
          one_mul, show M - k + 1 = M + 1 - k by omega]; ring
private lemma boardOfWord_wordH_cols_prod (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s q x : ℝ) :
    (∏ c : Fin (boardOfWord (wordH r_vec s_vec n)).numCols,
      qIntReal q ((x - (((boardOfWord (wordH r_vec s_vec n)).numCols - 1 - c.val : ℕ) : ℝ)) *
        (1 - s) + ((boardOfWord (wordH r_vec s_vec n)).colHeight c : ℝ))) =
    ∏ t ∈ Finset.range n, ∏ m ∈ Finset.range (s_vec t),
      qIntReal q (((x - (∑ i ∈ Finset.range t, (s_vec i : ℝ)) - (m : ℝ)) * (1 - s)) +
        ∑ i ∈ Finset.range t, (r_vec i : ℝ)) := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero]; exact Finset.prod_eq_one fun c _ ↦
      Fin.elim0 (c.cast (by rw [boardOfWord_numCols, wordH_zero]; rfl))
  | succ n ih =>
    rw [prod_cols_congr (boardOfWord_wordH_succ r_vec s_vec n), Finset.prod_range_succ, ← ih,
      mul_comm]; clear ih
    induction (s_vec n) with
    | zero => rw [prependConstCols_zero, Finset.prod_range_zero, one_mul]
    | succ k ihk =>
      have hnum : (prependConstCols k (∑ i ∈ Finset.range n, r_vec i)
          (boardOfWord (wordH r_vec s_vec n))
          (fun c ↦ (wordH_count_V r_vec s_vec n) ▸ boardOfWord_colHeight_le _ c)).numCols =
          k + ∑ i ∈ Finset.range n, s_vec i := by
        rw [prependConstCols_numCols, boardOfWord_numCols, wordH_count_U]
      rw [prependConstCols_succ, prod_cols_cons, ihk, Finset.prod_range_succ, hnum,
        show qIntReal q ((x - (k + ∑ i ∈ Finset.range n, s_vec i : ℕ)) * (1 - s) +
            (∑ i ∈ Finset.range n, r_vec i : ℕ)) =
          qIntReal q ((x - ∑ i ∈ Finset.range n, (s_vec i : ℝ) - (k : ℝ)) * (1 - s) +
            ∑ i ∈ Finset.range n, (r_vec i : ℝ)) by congr 1; push_cast; ring]; ring

/-- Real-parameter product-to-word-Stirling expansion deduced directly from Goldman--Haglund
rook factorization for `0 < q` and all `s, h, x : ℝ`:
$$h^{|\mathbf{s}|} \prod_{t = 0}^{n - 1} \prod_{m = 0}^{s_t - 1}
[(x - \sum_{i < t} s_i - m)(1 - s) + \sum_{i < t} r_i]_q =
\sum_{k = 0}^{|\mathbf{s}|} h^k S^{\mathbf{r}, \mathbf{s}}_{s, h, q}[k]
\prod_{m = 0}^{k - 1} [(x - m)(1 - s)]_q.$$ -/
theorem realWordOmega_eq_sum_realWordGenQStirling (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    (s h : ℝ) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    h ^ (∑ i ∈ Finset.range n, s_vec i) *
      (∏ t ∈ Finset.range n, ∏ m ∈ Finset.range (s_vec t),
        qIntReal q (((x - (∑ i ∈ Finset.range t, (s_vec i : ℝ)) - (m : ℝ)) * (1 - s)) +
          ∑ i ∈ Finset.range t, (r_vec i : ℝ))) =
    ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
      h ^ k * realWordGenQStirling r_vec s_vec n s h q k *
        ∏ m ∈ Finset.range k, qIntReal q ((x - (m : ℝ)) * (1 - s)) := by
  set S : ℕ := ∑ i ∈ Finset.range n, s_vec i
  have hfac := realRookNumber_factorization (boardOfWord (wordH r_vec s_vec n)) s hq x
  rw [boardOfWord_wordH_cols_prod, boardOfWord_numCols, wordH_count_U] at hfac
  rw [hfac, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [realWordGenQStirling_eq_realRookNumber r_vec s_vec n s h q hk_le,
    realRookNumber_eq_pow_mul_one _ s h hq,
    ← show h ^ k * h ^ (S - k) = h ^ S by rw [← pow_add, Nat.add_sub_cancel' hk_le]]; ring

end RealWordCompositionAndRookFactorization
end Papers.arxiv_1407_3343
end
