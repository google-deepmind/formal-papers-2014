module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongmin Xu and Xu You, "Inequalities for
   Euler-Mascheroni constant", arXiv:1407.3865 (v1), https://arxiv.org/abs/1407.3865. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1407_3865.Defs

import Papers.arxiv_1407_3865.Preliminaries

/-!
# Sharp Two-Sided Bounds and Monotonicity Across Orders `1 ≤ k ≤ 13` (`arXiv:1407.3865v1`)

Unified sharp two-sided error bounds, strict monotonicity, and Lu-type comparison inequalities for
the continued-fraction Euler-Mascheroni approximants `xuYouSeq k n` across all orders
`1 ≤ k ≤ 13` in Hongmin Xu and Xu You, *"Inequalities for Euler-Mascheroni constant"*
(`arXiv:1407.3865v1`, https://arxiv.org/abs/1407.3865), together with a counterexample showing
that the wider upper bound `1 / (120 * (n - 1) ^ 4)` alone does not imply monotonicity of a
sequence on `n ≥ 2`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-1407.3865»`:

- **Error-constant sign classification**: `xuYouConst_ne_zero`, `xuYouConst_neg_iff`,
  `xuYouConst_pos_iff`.
- **Signed and absolute sharp bounds (`1 ≤ k ≤ 13`)**: `xuYouSeq_sub_bounds_of_const_neg`,
  `xuYouSeq_sub_bounds_of_const_pos`, `abs_xuYouSeq_sub_eulerMascheroni_bounds`.
- **Strict monotonicity (`1 ≤ k ≤ 13`)**: `strictMonoOn_xuYouSeq_of_const_neg`,
  `strictAntiOn_xuYouSeq_of_const_pos`.
- **Lu's bounds for `k = 2, 3` and `r_3` monotonicity analysis**: `lu_xuYouSeq_two_bounds`,
  `sharp_xuYouSeq_three_bounds`, `lu_xuYouSeq_three_bounds`, `strictAntiOn_xuYouSeq_three`,
  `exists_neither_mono_nor_anti_satisfying_lu_three_bounds`,
  `exists_not_antitoneOn_satisfying_lu_three_bounds`.

## Source correspondence

- `main.tex`, Eq. (1.3) (line 99): `lu_xuYouSeq_two_bounds`.
- `main.tex`, Eq. (1.4) (line 100, with domain guard `2 ≤ n` so
  `n - 1 > 0`): `lu_xuYouSeq_three_bounds`, refined to `1 / (120 * n ^ 4)` for all `1 ≤ n` by
  `sharp_xuYouSeq_three_bounds`.
- `main.tex`, Remark 1 (lines 154-157): `xuYouConst_ne_zero`,
  `xuYouConst_neg_iff`, `xuYouConst_pos_iff`, `xuYouSeq_sub_bounds_of_const_neg`,
  `xuYouSeq_sub_bounds_of_const_pos`, `abs_xuYouSeq_sub_eulerMascheroni_bounds`,
  `strictMonoOn_xuYouSeq_of_const_neg`, `strictAntiOn_xuYouSeq_of_const_pos`,
  `strictAntiOn_xuYouSeq_three`, `exists_neither_mono_nor_anti_satisfying_lu_three_bounds`,
  `exists_not_antitoneOn_satisfying_lu_three_bounds`.
-/

public section

open Filter Topology
open Real (eulerMascheroniConstant)

namespace Papers.arxiv_1407_3865

/-! ### Univariate Integer Polynomial and Rational-Derivative Evaluator -/

private def polyEval (p : List ℤ) (x : ℝ) : ℝ :=
  p.foldr (fun c acc ↦ (c : ℝ) + x * acc) 0

private lemma polyEval_nil (x : ℝ) : polyEval [] x = 0 := rfl

private lemma polyEval_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (c :: p) x = (c : ℝ) + x * polyEval p x := rfl

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Int.add a b :: polyAdd p q

private def polyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => Int.mul c a :: polyScale c p

private def polySub : List ℤ → List ℤ → List ℤ
  | [], q => polyScale (-1) q
  | p, [] => p
  | a :: p, b :: q => Int.sub a b :: polySub p q

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private def mulLinearAux (c acc : ℤ) : List ℤ → List ℤ
  | [] => [acc]
  | a :: q => Int.add acc (Int.mul c a) :: mulLinearAux c a q

private def linPow (c : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulLinearAux c 0 (linPow c n)

private def prependZeros : ℕ → List ℤ → List ℤ
  | 0, p => p
  | n + 1, p => 0 :: prependZeros n p

private def mulQuadAux (acc0 acc1 : ℤ) : List ℤ → List ℤ
  | [] => [acc0, acc1]
  | a :: q => Int.add acc0 (Int.mul 2 a) :: mulQuadAux (Int.add acc1 (Int.mul 3 a)) a q

private def quadPow12 : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulQuadAux 0 0 (quadPow12 n)

private def mulXAddOne (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | a :: q => Int.add c a :: mulXAddOne a q

private def polyShift1 : List ℤ → List ℤ
  | [] => []
  | c :: p => mulXAddOne c (polyShift1 p)

private def polyDerivAux (i : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => Int.mul i a :: polyDerivAux (Int.add i 1) p

private def polyDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: p => polyDerivAux 1 p

private lemma polyEval_polyAdd (p q : List ℤ) (x : ℝ) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAdd, polyEval_nil]
  | cons a p ih => cases q with
    | nil => simp [polyAdd, polyEval_nil]
    | cons b q => simp only [polyAdd, Int.add_def, polyEval_cons, Int.cast_add, ih]; ring

private lemma polyEval_polyScale (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (polyScale c p) x = (c : ℝ) * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval_nil]
  | cons a p ih => simp only [polyScale, Int.mul_def, polyEval_cons, Int.cast_mul, ih]; ring

private lemma polyEval_polySub (p q : List ℤ) (x : ℝ) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  induction p generalizing q with
  | nil =>
    cases q <;>
      simp only [polySub, polyEval_nil, polyEval_polyScale, Int.cast_neg, Int.cast_one] <;> ring
  | cons a p ih => cases q with
    | nil => simp [polySub, polyEval_nil]
    | cons b q =>
      rw [polySub, show Int.sub a b = a - b from rfl]
      simp only [polyEval_cons, Int.cast_sub, ih]; ring

private lemma polyEval_polyMul (p q : List ℤ) (x : ℝ) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval_nil]
  | cons a p ih =>
    simp only [polyMul, polyEval_polyAdd, polyEval_polyScale, polyEval_cons, Int.cast_zero,
      zero_add, ih]
    ring

private lemma polyEval_mulLinearAux (c acc : ℤ) (q : List ℤ) (x : ℝ) :
    polyEval (mulLinearAux c acc q) x = (acc : ℝ) + (x + (c : ℝ)) * polyEval q x := by
  induction q generalizing acc with
  | nil => simp [mulLinearAux, polyEval_cons, polyEval_nil]
  | cons a q ih =>
    simp only [mulLinearAux, Int.add_def, Int.mul_def, polyEval_cons, Int.cast_add, Int.cast_mul,
      ih]
    ring

private lemma polyEval_linPow (c : ℤ) (n : ℕ) (x : ℝ) :
    polyEval (linPow c n) x = (x + (c : ℝ)) ^ n := by
  induction n with
  | zero => simp [linPow, polyEval_cons, polyEval_nil]
  | succ n ih => rw [linPow, polyEval_mulLinearAux, Int.cast_zero, zero_add, ih, pow_succ']

private lemma polyEval_prependZeros (n : ℕ) (p : List ℤ) (x : ℝ) :
    polyEval (prependZeros n p) x = x ^ n * polyEval p x := by
  induction n with
  | zero => simp [prependZeros]
  | succ n ih =>
    simp only [prependZeros, polyEval_cons, Int.cast_zero, zero_add, ih, pow_succ']
    ring

private lemma polyEval_mulQuadAux (acc0 acc1 : ℤ) (q : List ℤ) (x : ℝ) :
    polyEval (mulQuadAux acc0 acc1 q) x =
      (acc0 : ℝ) + x * (acc1 : ℝ) + ((x + 1) * (x + 2)) * polyEval q x := by
  induction q generalizing acc0 acc1 with
  | nil => simp [mulQuadAux, polyEval_cons, polyEval_nil]
  | cons a q ih =>
    simp only [mulQuadAux, Int.add_def, Int.mul_def, polyEval_cons, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, ih]
    ring

private lemma polyEval_quadPow12 (n : ℕ) (x : ℝ) :
    polyEval (quadPow12 n) x = (x + 1) ^ n * (x + 2) ^ n := by
  induction n with
  | zero => simp [quadPow12, polyEval_cons, polyEval_nil]
  | succ n ih =>
    rw [quadPow12, polyEval_mulQuadAux, Int.cast_zero, mul_zero, add_zero, zero_add, ih,
      pow_succ', pow_succ']
    ring

private lemma polyEval_mulXAddOne (c : ℤ) (q : List ℤ) (y : ℝ) :
    polyEval (mulXAddOne c q) y = (c : ℝ) + (y + 1) * polyEval q y := by
  induction q generalizing c with
  | nil => simp [mulXAddOne, polyEval_cons, polyEval_nil]
  | cons a q ih =>
    simp only [mulXAddOne, Int.add_def, polyEval_cons, Int.cast_add, ih]
    ring

private lemma polyEval_polyShift1 (p : List ℤ) (y : ℝ) :
    polyEval (polyShift1 p) y = polyEval p (y + 1) := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [polyShift1, polyEval_mulXAddOne, ih, polyEval_cons]

private lemma polyEval_polyDerivAux (p : List ℤ) (x : ℝ) :
    ∀ i : ℤ, polyEval (polyDerivAux i p) x =
      (i : ℝ) * polyEval p x + x * polyEval (polyDeriv p) x := by
  induction p with
  | nil => intro i; simp [polyDerivAux, polyDeriv, polyEval_nil]
  | cons a q ih =>
    intro i
    have ih1 := ih 1
    have ihi := ih (i + 1)
    simp only [polyDerivAux, polyDeriv, Int.add_def, Int.mul_def, polyEval_cons, Int.cast_mul,
      Int.cast_add, Int.cast_one] at ih1 ihi ⊢
    rw [ihi, ih1]
    ring

private lemma hasDerivAt_polyEval (p : List ℤ) (x : ℝ) :
    HasDerivAt (polyEval p) (polyEval (polyDeriv p) x) x := by
  induction p with
  | nil =>
    change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x
    exact hasDerivAt_const x (0 : ℝ)
  | cons c p ih =>
    have hm : HasDerivAt (fun y : ℝ ↦ (c : ℝ) + y * polyEval p y)
        (1 * polyEval p x + x * polyEval (polyDeriv p) x) x :=
      ((hasDerivAt_id x).mul ih).const_add (c : ℝ)
    refine hm.congr_deriv ?_
    have hd := polyEval_polyDerivAux p x 1
    simp only [polyDeriv, Int.cast_one] at hd ⊢
    exact hd.symm

private def polyAllNonneg : List ℤ → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && polyAllNonneg p

private def polyPosOnNonneg : List ℤ → Bool
  | [] => false
  | c :: p => decide (0 < c) && polyAllNonneg p

private lemma polyEval_nonneg_of_allNonneg {p : List ℤ} (h : polyAllNonneg p = true)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ polyEval p y := by
  induction p with
  | nil => simp [polyEval_nil]
  | cons a p ih =>
    simp only [polyAllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    have hp : 0 ≤ polyEval p y := ih h.2
    rw [polyEval_cons]
    positivity

private lemma polyEval_pos_of_polyPosOnNonneg {p : List ℤ} (h : polyPosOnNonneg p = true)
    {y : ℝ} (hy : 0 ≤ y) : 0 < polyEval p y := by
  cases p with
  | nil => simp [polyPosOnNonneg] at h
  | cons c p =>
    simp only [polyPosOnNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast h.1
    have hp : 0 ≤ polyEval p y := polyEval_nonneg_of_allNonneg h.2 hy
    have hmul : 0 ≤ y * polyEval p y := mul_nonneg hy hp
    rw [polyEval_cons]
    linarith

private lemma polyEval_pos_of_nonneg_last {p : List ℤ} {x : ℝ} (hx : 0 < x)
    (hne : p ≠ []) (hnonneg : ∀ c ∈ p, 0 ≤ c) (hlast : 0 < p.getLast hne) :
    0 < polyEval p x := by
  induction p with
  | nil => contradiction
  | cons a p ih => cases p with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hlast
      simp only [polyEval_cons, polyEval_nil, mul_zero, add_zero, ha]
    | cons b p =>
      have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnonneg a List.mem_cons_self
      have hne' : b :: p ≠ [] := List.cons_ne_nil b p
      have hnonneg' : ∀ c ∈ b :: p, 0 ≤ c := fun c hc ↦ hnonneg c (List.mem_cons_of_mem a hc)
      have hlast' : 0 < (b :: p).getLast hne' := by
        simpa [List.getLast_cons hne'] using hlast
      have hmul : 0 < x * polyEval (b :: p) x := mul_pos hx (ih hne' hnonneg' hlast')
      rw [polyEval_cons]
      linarith

private def ratAdd (r s : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (polyAdd (polyMul r.1 s.2) (polyMul s.1 r.2), polyMul r.2 s.2)

private def ratSub (r s : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (polySub (polyMul r.1 s.2) (polyMul s.1 r.2), polyMul r.2 s.2)

private def ratDeriv (r : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (polySub (polyMul (polyDeriv r.1) r.2) (polyMul r.1 (polyDeriv r.2)), polyMul r.2 r.2)

private lemma ratAdd_eval (r s : List ℤ × List ℤ) {x : ℝ}
    (hr : polyEval r.2 x ≠ 0) (hs : polyEval s.2 x ≠ 0) :
    polyEval r.1 x / polyEval r.2 x + polyEval s.1 x / polyEval s.2 x =
      polyEval (ratAdd r s).1 x / polyEval (ratAdd r s).2 x := by
  simp only [ratAdd, polyEval_polyAdd, polyEval_polyMul]
  field_simp

private lemma ratSub_eval (r s : List ℤ × List ℤ) {x : ℝ}
    (hr : polyEval r.2 x ≠ 0) (hs : polyEval s.2 x ≠ 0) :
    polyEval r.1 x / polyEval r.2 x - polyEval s.1 x / polyEval s.2 x =
      polyEval (ratSub r s).1 x / polyEval (ratSub r s).2 x := by
  simp only [ratSub, polyEval_polySub, polyEval_polyMul]
  field_simp

/-! ### Exact Rational Data and Derivative Certificates for `1 ≤ k ≤ 13` -/

private def ratND : ℕ → List ℤ × List ℤ
  | 1 => ([1], [0, 2])
  | 2 => ([3], [1, 6])
  | 3 => ([-1, 6], [0, 0, 12])
  | 4 => ([13, 30], [6, 36, 60])
  | 5 => ([3, -5, 30], [0, 6, 0, 60])
  | 6 => ([1405, 1740, 3780], [474, 3600, 4740, 7560])
  | 7 => ([-79, 600, -210, 1260], [0, 0, 1200, 0, 2520])
  | 8 => ([964337, 2646000, 2599730, 2621220], [380780, 2892000, 6304200, 6073200, 5242440])
  | 9 => ([2410, -6097, 39900, -5530, 33180], [0, 4820, 0, 79800, 0, 66360])
  | 10 => ([757663907, 1462202322, 3663389030, 1473250800, 1610005320],
      [252996980, 2155378680, 4188622200, 7907306400, 3483170040, 3220010640])
  | 11 => ([-262445, 2235870, -1311429, 8202600, -556710, 3340260],
      [0, 0, 4471740, 0, 16405200, 0, 6680520])
  | 12 => ([3604759235968501, 11032319618513046, 17366281558290420, 19958033982902400,
        7661417445218460, 4964130389017800],
      [1333929635059140, 11364260142657240, 28730241581806800, 41691368570695200,
        42745658802489720, 16977545020109520, 9928260778035600])
  | 13 => ([12706754130, -39577260671, 273678690600, -66288226620, 407186827740,
        -15762446700, 94574680200],
      [0, 25413508260, 0, 547357381200, 0, 814373655480, 0, 189149360400])
  | _ => ([0], [1])

private def constND : ℕ → ℤ × ℤ
  | 1 => (-1, 12) | 2 => (-1, 72) | 3 => (1, 120) | 4 => (1, 200)
  | 5 => (-79, 25200) | 6 => (-6241, 3175200) | 7 => (241, 105840)
  | 8 => (58081, 22018248) | 9 => (-262445, 91974960)
  | 10 => (-2755095121, 892586949408) | 11 => (20169451, 3821257440)
  | 12 => (406806753641401, 45071152103463200) | 13 => (-71521421431, 5152068292800)
  | _ => (0, 1)

private def constSign (k : ℕ) : ℤ := if (constND k).1 < 0 then -1 else 1
private def constAbsNum (k : ℕ) : ℤ := Int.mul (constSign k) (constND k).1

private lemma ratND_snd_pos_data :
    ∀ k ∈ Finset.Icc 1 13,
      let q := (ratND k).2
      q ≠ [] ∧ (∀ c ∈ q, 0 ≤ c) ∧ q.getLast?.any (0 < ·) := by decide

private lemma polyEval_ratND_snd_pos {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) : 0 < polyEval (ratND k).2 x := by
  rcases ratND_snd_pos_data k (Finset.mem_Icc.mpr ⟨hk1, hk13⟩) with ⟨hne, hnonneg, hlast_opt⟩
  have hlast : 0 < (ratND k).2.getLast hne := by
    rw [List.getLast?_eq_some_getLast hne] at hlast_opt
    simpa using hlast_opt
  exact polyEval_pos_of_nonneg_last hx hne hnonneg hlast

private lemma xuYouRat_eq_polyEval {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) :
    xuYouRat k x = polyEval (ratND k).1 x / polyEval (ratND k).2 x := by
  interval_cases k <;>
    simp only [xuYouRat_one, xuYouRat_two, xuYouRat_three, xuYouRat_four, xuYouRat_five,
      xuYouRat_six, xuYouRat_seven, xuYouRat_eight, xuYouRat_nine, xuYouRat_ten,
      xuYouRat_eleven, xuYouRat_twelve, xuYouRat_thirteen, ratND, polyEval_cons,
      polyEval_nil] <;> norm_num <;> field_simp <;> ring

private lemma xuYouConst_eq_constND {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    (xuYouConst k : ℝ) = ((constND k).1 : ℝ) / ((constND k).2 : ℝ) ∧
      0 < constAbsNum k ∧ 0 < (constND k).2 ∧
      |(xuYouConst k : ℝ)| = (constAbsNum k : ℝ) / ((constND k).2 : ℝ) := by
  interval_cases k <;>
    simp only [xuYouConst_one, xuYouConst_two, xuYouConst_three, xuYouConst_four,
      xuYouConst_five, xuYouConst_six, xuYouConst_seven, xuYouConst_eight, xuYouConst_nine,
      xuYouConst_ten, xuYouConst_eleven, xuYouConst_twelve, xuYouConst_thirteen,
      constND, constAbsNum, constSign, Int.mul_def] <;> norm_num

private def stepRawDerivRat (k : ℕ) : List ℤ × List ℤ :=
  let d0 := ratDeriv (ratND k)
  let d1 := (polyShift1 d0.1, polyShift1 d0.2)
  ratAdd (ratSub ([1], [0, 1, 2, 1]) d1) d0

private def derivCheckCert (k : ℕ) : Bool :=
  let srd := stepRawDerivRat k
  let nhNum := polyScale (constSign k) srd.1
  let nhDen := srd.2
  let anum := constAbsNum k
  let cden := (constND k).2
  let p0 := prependZeros (k + 2) [1]
  let p1 := linPow 1 (k + 2)
  let p2 := linPow 2 (k + 2)
  let loNum := polyScale (anum * ((k : ℤ) + 1)) (polySub p2 p1)
  let loDen := polyScale cden (quadPow12 (k + 2))
  let hiNum := polyScale (anum * ((k : ℤ) + 1)) (polySub p1 p0)
  let hiDen := polyScale cden (prependZeros (k + 2) p1)
  let diffLo := polyShift1 (polySub (polyMul nhNum loDen) (polyMul nhDen loNum))
  let diffHi := polyShift1 (polySub (polyMul nhDen hiNum) (polyMul nhNum hiDen))
  polyPosOnNonneg diffLo && polyPosOnNonneg diffHi

private lemma derivCheckCert_list :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].all derivCheckCert) = true := by decide

private lemma derivCheckCert_all {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    derivCheckCert k = true :=
  List.all_eq_true.mp derivCheckCert_list k (by interval_cases k <;> simp)

private noncomputable def xuYouStepRaw (k : ℕ) (x : ℝ) : ℝ :=
  1 / (x + 1) - Real.log (1 + 1 / x) - xuYouRat k (x + 1) + xuYouRat k x

private lemma tendsto_xuYouStepRaw_atTop_zero {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    Tendsto (xuYouStepRaw k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 / (x + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr
      fun _ ↦ (one_div _).symm
  have hinv : Tendsto (fun x : ℝ ↦ 1 + 1 / x) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.congr fun x : ℝ ↦ (one_div x).symm)
    rwa [add_zero] at h0
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 + 1 / x)) atTop (𝓝 0) := by
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
    rw [Real.log_one] at hl
    exact hl.congr fun _ ↦ rfl
  have hr1 : Tendsto (fun x : ℝ ↦ xuYouRat k (x + 1)) atTop (𝓝 0) :=
    (tendsto_xuYouRat_atTop_zero hk1 hk13).comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hr0 : Tendsto (xuYouRat k) atTop (𝓝 0) := tendsto_xuYouRat_atTop_zero hk1 hk13
  have hcomb := ((h1.sub hlog).sub hr1).add hr0
  simp only [sub_zero, add_zero] at hcomb
  exact hcomb.congr fun _ ↦ rfl

private lemma hasDerivAt_xuYouRat {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (xuYouRat k)
      (polyEval (ratDeriv (ratND k)).1 x / polyEval (ratDeriv (ratND k)).2 x) x := by
  have hv_pos : 0 < polyEval (ratND k).2 x := polyEval_ratND_snd_pos hk1 hk13 hx
  have hev : xuYouRat k =ᶠ[𝓝 x] fun t ↦ polyEval (ratND k).1 t / polyEval (ratND k).2 t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact xuYouRat_eq_polyEval hk1 hk13 ht
  have hdiv := (hasDerivAt_polyEval (ratND k).1 x).div
    (hasDerivAt_polyEval (ratND k).2 x) hv_pos.ne'
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [ratDeriv, polyEval_polySub, polyEval_polyMul, sq]

private lemma hasDerivAt_inv_succ_sub_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ 1 / (t + 1) - Real.log (1 + 1 / t))
      (polyEval [1] x / polyEval [0, 1, 2, 1] x) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hev : (fun t : ℝ ↦ 1 / (t + 1) - Real.log (1 + 1 / t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (t + 1)⁻¹ - (Real.log (t + 1) - Real.log t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    have ht1 : 0 < t + 1 := by linarith
    have hdiv_eq : 1 + 1 / t = (t + 1) / t := by field_simp
    rw [one_div, hdiv_eq, Real.log_div ht1.ne' ht.ne']
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (t + 1)⁻¹) (-1 / (x + 1) ^ 2) x :=
    ((hasDerivAt_id x).add_const (1 : ℝ)).inv hx1.ne'
  have hd_log1 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (x + 1)) x :=
    ((hasDerivAt_id x).add_const (1 : ℝ)).log hx1.ne'
  have hd_log0 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  refine ((hd_inv.sub (hd_log1.sub hd_log0)).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [polyEval_cons, polyEval_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat,
    mul_zero, add_zero, zero_add]
  field_simp
  ring

private lemma stepRawDerivRat_snd_pos {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) : 0 < polyEval (stepRawDerivRat k).2 x := by
  have hbase : 0 < polyEval [0, 1, 2, 1] x := by
    have heq : polyEval [0, 1, 2, 1] x = x * (x + 1) ^ 2 := by
      simp only [polyEval_cons, polyEval_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat]
      ring
    rw [heq]
    positivity
  have hv0 : 0 < polyEval (ratND k).2 x := polyEval_ratND_snd_pos hk1 hk13 hx
  have hv1 : 0 < polyEval (ratND k).2 (x + 1) :=
    polyEval_ratND_snd_pos hk1 hk13 (by linarith)
  simp only [stepRawDerivRat, ratAdd, ratSub, ratDeriv, polyEval_polyMul, polyEval_polyShift1]
  positivity

private lemma hasDerivAt_xuYouStepRaw {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (xuYouStepRaw k)
      (polyEval (stepRawDerivRat k).1 x / polyEval (stepRawDerivRat k).2 x) x := by
  let d0 := ratDeriv (ratND k)
  let d1 : List ℤ × List ℤ := (polyShift1 d0.1, polyShift1 d0.2)
  have hd_base := hasDerivAt_inv_succ_sub_log hx
  have hd_r0 := hasDerivAt_xuYouRat hk1 hk13 hx
  have hd_r1 : HasDerivAt (fun t : ℝ ↦ xuYouRat k (t + 1))
      (polyEval d1.1 x / polyEval d1.2 x) x := by
    have hc := (hasDerivAt_xuYouRat hk1 hk13 (x := x + 1) (by linarith)).comp x
      ((hasDerivAt_id x).add_const (1 : ℝ))
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [d1, d0]
    rw [polyEval_polyShift1, polyEval_polyShift1, mul_one]
  have hbase_pos : 0 < polyEval [0, 1, 2, 1] x := by
    have heq : polyEval [0, 1, 2, 1] x = x * (x + 1) ^ 2 := by
      simp only [polyEval_cons, polyEval_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat]
      ring
    rw [heq]
    positivity
  have hv0 : 0 < polyEval d0.2 x := by
    simp only [d0, ratDeriv, polyEval_polyMul]
    exact mul_pos (polyEval_ratND_snd_pos hk1 hk13 hx) (polyEval_ratND_snd_pos hk1 hk13 hx)
  have hv1 : 0 < polyEval d1.2 x := by
    simp only [d1, d0, polyEval_polyShift1, ratDeriv, polyEval_polyMul]
    exact mul_pos (polyEval_ratND_snd_pos hk1 hk13 (by linarith))
      (polyEval_ratND_snd_pos hk1 hk13 (by linarith))
  have hsub1_pos : 0 < polyEval (ratSub ([1], [0, 1, 2, 1]) d1).2 x := by
    simp only [ratSub, polyEval_polyMul]
    exact mul_pos hbase_pos hv1
  refine (((hd_base.sub hd_r1).add hd_r0).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change polyEval ([1], [0, 1, 2, 1]).1 x / polyEval ([1], [0, 1, 2, 1]).2 x -
      polyEval d1.1 x / polyEval d1.2 x + polyEval d0.1 x / polyEval d0.2 x =
    polyEval (stepRawDerivRat k).1 x / polyEval (stepRawDerivRat k).2 x
  rw [ratSub_eval ([1], [0, 1, 2, 1]) d1 hbase_pos.ne' hv1.ne',
    ratAdd_eval (ratSub ([1], [0, 1, 2, 1]) d1) d0 hsub1_pos.ne' hv0.ne']
  rfl

private lemma signed_stepRaw_deriv_bounds {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    {x : ℝ} (hx : 1 ≤ x) :
    let C := |(xuYouConst k : ℝ)|
    let val := (constSign k : ℝ) *
      (polyEval (stepRawDerivRat k).1 x / polyEval (stepRawDerivRat k).2 x)
    C * (k + 1 : ℝ) * (1 / (x + 1) ^ (k + 2) - 1 / (x + 2) ^ (k + 2)) < val ∧
      val < C * (k + 1 : ℝ) * (1 / x ^ (k + 2) - 1 / (x + 1) ^ (k + 2)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy_nn : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have hxy : (x - 1) + 1 = x := sub_add_cancel x 1
  rcases xuYouConst_eq_constND hk1 hk13 with ⟨_, _, hcden_pos, hC_eq⟩
  have hcden_r : (0 : ℝ) < ((constND k).2 : ℝ) := by exact_mod_cast hcden_pos
  have hsrd_pos : 0 < polyEval (stepRawDerivRat k).2 x := stepRawDerivRat_snd_pos hk1 hk13 hx_pos
  have hcert := derivCheckCert_all hk1 hk13
  simp only [derivCheckCert, Bool.and_eq_true] at hcert
  have hp0 : polyEval (prependZeros (k + 2) [1]) x = x ^ (k + 2) := by
    simp [polyEval_prependZeros, polyEval_cons, polyEval_nil]
  have hp1 : polyEval (linPow 1 (k + 2)) x = (x + 1) ^ (k + 2) := by
    simp [polyEval_linPow]
  have hp2 : polyEval (linPow 2 (k + 2)) x = (x + 2) ^ (k + 2) := by
    simp [polyEval_linPow]
  have hval_eq : (constSign k : ℝ) *
      (polyEval (stepRawDerivRat k).1 x / polyEval (stepRawDerivRat k).2 x) =
      polyEval (polyScale (constSign k) (stepRawDerivRat k).1) x /
        polyEval (stepRawDerivRat k).2 x := by
    rw [polyEval_polyScale, mul_div_assoc]
  refine ⟨?_, ?_⟩
  · have hpos_lo := polyEval_pos_of_polyPosOnNonneg hcert.1 hy_nn
    rw [polyEval_polyShift1, hxy, polyEval_polySub, polyEval_polyMul, polyEval_polyMul] at hpos_lo
    let loNum := polyScale (constAbsNum k * ((k : ℤ) + 1))
      (polySub (linPow 2 (k + 2)) (linPow 1 (k + 2)))
    let loDen := polyScale (constND k).2 (quadPow12 (k + 2))
    have hloDen_eq : polyEval loDen x =
        ((constND k).2 : ℝ) * ((x + 1) ^ (k + 2) * (x + 2) ^ (k + 2)) := by
      simp only [loDen, polyEval_polyScale, polyEval_quadPow12]
    have hloDen_pos : 0 < polyEval loDen x := by rw [hloDen_eq]; positivity
    have hlt_mul : polyEval loNum x * polyEval (stepRawDerivRat k).2 x <
        polyEval (polyScale (constSign k) (stepRawDerivRat k).1) x * polyEval loDen x := by
      linarith [hpos_lo]
    have hlt_div : polyEval loNum x / polyEval loDen x <
        polyEval (polyScale (constSign k) (stepRawDerivRat k).1) x /
          polyEval (stepRawDerivRat k).2 x :=
      (div_lt_div_iff₀ hloDen_pos hsrd_pos).mpr hlt_mul
    have hlo_eq : polyEval loNum x / polyEval loDen x =
        |(xuYouConst k : ℝ)| * (k + 1 : ℝ) *
          (1 / (x + 1) ^ (k + 2) - 1 / (x + 2) ^ (k + 2)) := by
      rw [hC_eq, hloDen_eq]
      simp only [loNum, polyEval_polyScale, polyEval_polySub, hp1, hp2, Int.cast_mul,
        Int.cast_add, Int.cast_natCast, Int.cast_one]
      field_simp
    rwa [← hlo_eq, hval_eq]
  · have hpos_hi := polyEval_pos_of_polyPosOnNonneg hcert.2 hy_nn
    rw [polyEval_polyShift1, hxy, polyEval_polySub, polyEval_polyMul, polyEval_polyMul] at hpos_hi
    let hiNum := polyScale (constAbsNum k * ((k : ℤ) + 1))
      (polySub (linPow 1 (k + 2)) (prependZeros (k + 2) [1]))
    let hiDen := polyScale (constND k).2 (prependZeros (k + 2) (linPow 1 (k + 2)))
    have hhiDen_eq : polyEval hiDen x =
        ((constND k).2 : ℝ) * (x ^ (k + 2) * (x + 1) ^ (k + 2)) := by
      simp only [hiDen, polyEval_polyScale, polyEval_prependZeros, hp1]
    have hhiDen_pos : 0 < polyEval hiDen x := by rw [hhiDen_eq]; positivity
    have hlt_mul : polyEval (polyScale (constSign k) (stepRawDerivRat k).1) x * polyEval hiDen x <
        polyEval hiNum x * polyEval (stepRawDerivRat k).2 x := by
      linarith [hpos_hi]
    have hlt_div : polyEval (polyScale (constSign k) (stepRawDerivRat k).1) x /
          polyEval (stepRawDerivRat k).2 x <
        polyEval hiNum x / polyEval hiDen x :=
      (div_lt_div_iff₀ hsrd_pos hhiDen_pos).mpr hlt_mul
    have hhi_eq : polyEval hiNum x / polyEval hiDen x =
        |(xuYouConst k : ℝ)| * (k + 1 : ℝ) *
          (1 / x ^ (k + 2) - 1 / (x + 1) ^ (k + 2)) := by
      rw [hC_eq, hhiDen_eq]
      simp only [hiNum, polyEval_polyScale, polyEval_polySub, hp0, hp1, Int.cast_mul,
        Int.cast_add, Int.cast_natCast, Int.cast_one]
      field_simp
    rwa [← hhi_eq, hval_eq]

private lemma xuYouSeq_succ_sub_eq_stepRaw {k m : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) (hm : 1 ≤ m) :
    xuYouSeq k (m + 1) - xuYouSeq k m = xuYouStepRaw k m := by
  have hr0 : xuYouRem k (m : ℝ) = xuYouRat k (m : ℝ) := xuYouRem_nat_eq_xuYouRat hk1 hk13 hm
  have hr1 : xuYouRem k ((m : ℝ) + 1) = xuYouRat k ((m : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      xuYouRem_nat_eq_xuYouRat (k := k) (n := m + 1) hk1 hk13 (by omega)
  rw [xuYouSeq_succ_sub k hm, hr0, hr1, xuYouStepRaw]

private lemma signed_xuYouSeq_tail_bounds {k n : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) (hn : 1 ≤ n) :
    |(xuYouConst k : ℝ)| * (1 / ((n : ℝ) + 1) ^ (k + 1)) <
        (constSign k : ℝ) * (xuYouSeq k n - eulerMascheroniConstant) ∧
      (constSign k : ℝ) * (xuYouSeq k n - eulerMascheroniConstant) <
        |(xuYouConst k : ℝ)| * (1 / (n : ℝ) ^ (k + 1)) := by
  let σ : ℝ := (constSign k : ℝ)
  let h : ℝ → ℝ := fun x ↦ -σ * xuYouStepRaw k x
  let h' : ℝ → ℝ := fun x ↦ -σ *
    (polyEval (stepRawDerivRat k).1 x / polyEval (stepRawDerivRat k).2 x)
  let u : ℕ → ℝ := fun m ↦ -σ * xuYouSeq k m
  let γ : ℝ := -σ * eulerMascheroniConstant
  rcases xuYouConst_eq_constND hk1 hk13 with ⟨_, hanum_pos, hcden_pos, hC_eq⟩
  have hC_pos : 0 < |(xuYouConst k : ℝ)| := by
    rw [hC_eq]
    exact div_pos (by exact_mod_cast hanum_pos) (by exact_mod_cast hcden_pos)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    simpa [h, mul_zero] using (tendsto_xuYouStepRaw_atTop_zero hk1 hk13).const_mul (-σ)
  have hd : ∀ x : ℝ, 1 ≤ x → HasDerivAt h (h' x) x := fun x hx ↦
    (hasDerivAt_xuYouStepRaw hk1 hk13 (lt_of_lt_of_le zero_lt_one hx)).const_mul (-σ)
  have hlo : ∀ x : ℝ, 1 ≤ x →
      |(xuYouConst k : ℝ)| * ((k + 1 : ℕ) : ℝ) *
        (1 / (x + 1) ^ (k + 1 + 1) - 1 / (x + 2) ^ (k + 1 + 1)) < -h' x := fun x hx ↦ by
    have hb := (signed_stepRaw_deriv_bounds hk1 hk13 hx).1
    dsimp only [h', σ] at hb ⊢
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hhi : ∀ x : ℝ, 1 ≤ x →
      -h' x < |(xuYouConst k : ℝ)| * ((k + 1 : ℕ) : ℝ) *
        (1 / x ^ (k + 1 + 1) - 1 / (x + 1) ^ (k + 1 + 1)) := fun x hx ↦ by
    have hb := (signed_stepRaw_deriv_bounds hk1 hk13 hx).2
    dsimp only [h', σ] at hb ⊢
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hu : Tendsto u atTop (𝓝 γ) :=
    (tendsto_xuYouSeq hk1 hk13).const_mul (-σ)
  have hstep : ∀ m : ℕ, 1 ≤ m → u (m + 1) - u m = h m := fun m hm ↦ by
    dsimp only [u, h]
    rw [← xuYouSeq_succ_sub_eq_stepRaw hk1 hk13 hm]
    ring
  have hbounds := two_sided_tail_bounds_of_direct_deriv_bounds
    hh0 hC_pos (Nat.le_add_left 1 k) hd hlo hhi hu hstep hn
  have hγu : γ - u n = (constSign k : ℝ) * (xuYouSeq k n - eulerMascheroniConstant) := by
    dsimp only [γ, u, σ]
    ring
  rwa [hγu] at hbounds

/-! ### Sign Classification of `xuYouConst` -/

/-- Every leading error constant `xuYouConst k` for `1 ≤ k ≤ 13` is nonzero. -/
theorem xuYouConst_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    xuYouConst k ≠ 0 := by
  interval_cases k <;> simp

/-- For `1 ≤ k ≤ 13`, `xuYouConst k < 0` holds if and only if `k ≡ 1` or `2` modulo `4`. -/
theorem xuYouConst_neg_iff {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    xuYouConst k < 0 ↔ k % 4 = 1 ∨ k % 4 = 2 := by
  interval_cases k <;> simp <;> norm_num

/-- For `1 ≤ k ≤ 13`, `0 < xuYouConst k` holds if and only if `k ≡ 3` or `0` modulo `4`. -/
theorem xuYouConst_pos_iff {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13) :
    0 < xuYouConst k ↔ k % 4 = 3 ∨ k % 4 = 0 := by
  interval_cases k <;> simp

/-! ### Sharp Two-Sided Error Bounds Across All Orders `1 ≤ k ≤ 13` -/

/-- Sharp two-sided error bounds on `Real.eulerMascheroniConstant - xuYouSeq k n` for every
`1 ≤ k ≤ 13` with `xuYouConst k < 0` and every `1 ≤ n`. -/
theorem xuYouSeq_sub_bounds_of_const_neg {k n : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    (hneg : xuYouConst k < 0) (hn : 1 ≤ n) :
    -(xuYouConst k : ℝ) * (1 / ((n : ℝ) + 1) ^ (k + 1)) <
        eulerMascheroniConstant - xuYouSeq k n ∧
      eulerMascheroniConstant - xuYouSeq k n <
        -(xuYouConst k : ℝ) * (1 / (n : ℝ) ^ (k + 1)) := by
  have hneg_r : (xuYouConst k : ℝ) < 0 := by exact_mod_cast hneg
  rcases xuYouConst_eq_constND hk1 hk13 with ⟨hc_eq, _, hcden_pos, _⟩
  have hcnum_neg : (constND k).1 < 0 := by
    have hcden_r : (0 : ℝ) < ((constND k).2 : ℝ) := by exact_mod_cast hcden_pos
    have hdiv : ((constND k).1 : ℝ) / ((constND k).2 : ℝ) < 0 := hc_eq ▸ hneg_r
    have hmul : ((constND k).1 : ℝ) < 0 := by linarith [(div_lt_iff₀ hcden_r).mp hdiv]
    exact_mod_cast hmul
  have hsgn : (constSign k : ℝ) = -1 := by simp [constSign, hcnum_neg]
  have habs : |(xuYouConst k : ℝ)| = -(xuYouConst k : ℝ) := abs_of_neg hneg_r
  have hb := signed_xuYouSeq_tail_bounds hk1 hk13 hn
  rw [hsgn, habs] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Sharp two-sided error bounds on `xuYouSeq k n - Real.eulerMascheroniConstant` for every
`1 ≤ k ≤ 13` with `0 < xuYouConst k` and every `1 ≤ n`. -/
theorem xuYouSeq_sub_bounds_of_const_pos {k n : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    (hpos : 0 < xuYouConst k) (hn : 1 ≤ n) :
    (xuYouConst k : ℝ) * (1 / ((n : ℝ) + 1) ^ (k + 1)) <
        xuYouSeq k n - eulerMascheroniConstant ∧
      xuYouSeq k n - eulerMascheroniConstant <
        (xuYouConst k : ℝ) * (1 / (n : ℝ) ^ (k + 1)) := by
  have hpos_r : (0 : ℝ) < (xuYouConst k : ℝ) := by exact_mod_cast hpos
  rcases xuYouConst_eq_constND hk1 hk13 with ⟨hc_eq, _, hcden_pos, _⟩
  have hcnum_not_neg : ¬ (constND k).1 < 0 := by
    intro hlt
    have hlt_r : ((constND k).1 : ℝ) < 0 := by exact_mod_cast hlt
    have hcden_r : (0 : ℝ) < ((constND k).2 : ℝ) := by exact_mod_cast hcden_pos
    have hdiv : ((constND k).1 : ℝ) / ((constND k).2 : ℝ) < 0 :=
      div_neg_of_neg_of_pos hlt_r hcden_r
    linarith
  have hsgn : (constSign k : ℝ) = 1 := by simp [constSign, hcnum_not_neg]
  have habs : |(xuYouConst k : ℝ)| = (xuYouConst k : ℝ) := abs_of_pos hpos_r
  have hb := signed_xuYouSeq_tail_bounds hk1 hk13 hn
  rw [hsgn, habs, one_mul] at hb
  exact hb

/-- Unified sharp two-sided absolute-error bounds on
`|xuYouSeq k n - Real.eulerMascheroniConstant|` across all orders `1 ≤ k ≤ 13` and all
`1 ≤ n`. -/
theorem abs_xuYouSeq_sub_eulerMascheroni_bounds {k n : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    (hn : 1 ≤ n) :
    |(xuYouConst k : ℝ)| * (1 / ((n : ℝ) + 1) ^ (k + 1)) <
        |xuYouSeq k n - eulerMascheroniConstant| ∧
      |xuYouSeq k n - eulerMascheroniConstant| <
        |(xuYouConst k : ℝ)| * (1 / (n : ℝ) ^ (k + 1)) := by
  rcases lt_trichotomy (xuYouConst k) 0 with hneg | hzero | hpos
  · obtain ⟨hlo, hhi⟩ := xuYouSeq_sub_bounds_of_const_neg hk1 hk13 hneg hn
    have hneg_r : (xuYouConst k : ℝ) < 0 := by exact_mod_cast hneg
    have hdiff_pos : 0 < eulerMascheroniConstant - xuYouSeq k n :=
      lt_trans (mul_pos (neg_pos.mpr hneg_r) (by positivity)) hlo
    rw [abs_of_neg hneg_r, ← abs_neg (xuYouSeq k n - eulerMascheroniConstant), neg_sub,
      abs_of_pos hdiff_pos]
    exact ⟨hlo, hhi⟩
  · exact absurd hzero (xuYouConst_ne_zero hk1 hk13)
  · obtain ⟨hlo, hhi⟩ := xuYouSeq_sub_bounds_of_const_pos hk1 hk13 hpos hn
    have hpos_r : (0 : ℝ) < (xuYouConst k : ℝ) := by exact_mod_cast hpos
    have hdiff_pos : 0 < xuYouSeq k n - eulerMascheroniConstant :=
      lt_trans (mul_pos hpos_r (by positivity)) hlo
    rw [abs_of_pos hpos_r, abs_of_pos hdiff_pos]
    exact ⟨hlo, hhi⟩

/-! ### Strict Monotonicity Across All Orders `1 ≤ k ≤ 13` -/

private lemma strictMonoOn_ici_of_lt_succ {u : ℕ → ℝ} (h : ∀ n : ℕ, 1 ≤ n → u n < u (n + 1)) :
    StrictMonoOn u (Set.Ici 1) := by
  intro a ha b hb hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  clear hb hab
  subst hd
  induction d with
  | zero => simpa using h a ha
  | succ d ih => exact ih.trans (by simpa [Nat.add_assoc] using h (a + d + 1) (by omega))

/-- For every `1 ≤ k ≤ 13` with `xuYouConst k < 0`, `xuYouSeq k` is strictly increasing
on `{n : ℕ | 1 ≤ n}`. -/
theorem strictMonoOn_xuYouSeq_of_const_neg {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    (hneg : xuYouConst k < 0) :
    StrictMonoOn (xuYouSeq k) (Set.Ici 1) := by
  refine strictMonoOn_ici_of_lt_succ fun n hn ↦ ?_
  have hlo := (xuYouSeq_sub_bounds_of_const_neg hk1 hk13 hneg hn).1
  have hhi := (xuYouSeq_sub_bounds_of_const_neg hk1 hk13 hneg (n := n + 1) (by omega)).2
  rw [Nat.cast_add, Nat.cast_one] at hhi
  linarith

/-- For every `1 ≤ k ≤ 13` with `0 < xuYouConst k`, `xuYouSeq k` is strictly decreasing
on `{n : ℕ | 1 ≤ n}`. -/
theorem strictAntiOn_xuYouSeq_of_const_pos {k : ℕ} (hk1 : 1 ≤ k) (hk13 : k ≤ 13)
    (hpos : 0 < xuYouConst k) :
    StrictAntiOn (xuYouSeq k) (Set.Ici 1) := by
  have hmono : StrictMonoOn (fun n ↦ -xuYouSeq k n) (Set.Ici 1) := by
    refine strictMonoOn_ici_of_lt_succ fun n hn ↦ ?_
    have hlo := (xuYouSeq_sub_bounds_of_const_pos hk1 hk13 hpos hn).1
    have hhi := (xuYouSeq_sub_bounds_of_const_pos hk1 hk13 hpos (n := n + 1) (by omega)).2
    rw [Nat.cast_add, Nat.cast_one] at hhi
    linarith
  intro a ha b hb hab
  exact neg_lt_neg_iff.mp (hmono ha hb hab)

/-! ### Lu's Inequalities for `k = 2, 3` and Non-Deducibility of Monotonicity -/

/-- Two-sided cubic error bounds on `Real.eulerMascheroniConstant - xuYouSeq 2 n` for every
`1 ≤ n`. -/
theorem lu_xuYouSeq_two_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (72 * ((n : ℝ) + 1) ^ 3) < eulerMascheroniConstant - xuYouSeq 2 n ∧
      eulerMascheroniConstant - xuYouSeq 2 n < 1 / (72 * (n : ℝ) ^ 3) := by
  obtain ⟨hlo, hhi⟩ := xuYouSeq_sub_bounds_of_const_neg (k := 2) (by omega) (by omega)
    (by norm_num) hn
  rw [xuYouConst_two] at hlo hhi
  refine ⟨?_, ?_⟩
  · convert hlo using 1
    push_cast
    simp only [one_div, mul_inv]
    ring
  · convert hhi using 1
    push_cast
    simp only [one_div, mul_inv]
    ring

/-- Sharp two-sided quartic error bounds on `xuYouSeq 3 n - Real.eulerMascheroniConstant` for
every `1 ≤ n`. -/
theorem sharp_xuYouSeq_three_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (120 * ((n : ℝ) + 1) ^ 4) < xuYouSeq 3 n - eulerMascheroniConstant ∧
      xuYouSeq 3 n - eulerMascheroniConstant < 1 / (120 * (n : ℝ) ^ 4) := by
  obtain ⟨hlo, hhi⟩ := xuYouSeq_sub_bounds_of_const_pos (k := 3) (by omega) (by omega)
    (by norm_num) hn
  rw [xuYouConst_three] at hlo hhi
  refine ⟨?_, ?_⟩
  · convert hlo using 1
    push_cast
    simp only [one_div, mul_inv]
  · convert hhi using 1
    push_cast
    simp only [one_div, mul_inv]

/-- Two-sided quartic error bounds on `xuYouSeq 3 n - Real.eulerMascheroniConstant` with upper
denominator `120 * (n - 1) ^ 4` for `2 ≤ n`. -/
theorem lu_xuYouSeq_three_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 / (120 * ((n : ℝ) + 1) ^ 4) < xuYouSeq 3 n - eulerMascheroniConstant ∧
      xuYouSeq 3 n - eulerMascheroniConstant < 1 / (120 * ((n : ℝ) - 1) ^ 4) := by
  obtain ⟨hlo, hhi⟩ := sharp_xuYouSeq_three_bounds (by omega : 1 ≤ n)
  refine ⟨hlo, hhi.trans ?_⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hpow : ((n : ℝ) - 1) ^ 4 < (n : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) hnm1_pos.le (by norm_num)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- `xuYouSeq 3` is strictly decreasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictAntiOn_xuYouSeq_three : StrictAntiOn (xuYouSeq 3) (Set.Ici 1) :=
  strictAntiOn_xuYouSeq_of_const_pos (by omega) (by omega) (by norm_num)

/-- Witness that the two-sided inequality
`1 / (120 * (n + 1) ^ 4) < s n - Real.eulerMascheroniConstant < 1 / (120 * (n - 1) ^ 4)` for all
`2 ≤ n` implies neither `AntitoneOn s (Set.Ici 2)` nor `MonotoneOn s (Set.Ici 2)`. -/
theorem exists_neither_mono_nor_anti_satisfying_lu_three_bounds :
    ∃ s : ℕ → ℝ,
      (∀ n : ℕ, 2 ≤ n →
        1 / (120 * ((n : ℝ) + 1) ^ 4) < s n - eulerMascheroniConstant ∧
          s n - eulerMascheroniConstant < 1 / (120 * ((n : ℝ) - 1) ^ 4)) ∧
      ¬ AntitoneOn s (Set.Ici 2) ∧ ¬ MonotoneOn s (Set.Ici 2) := by
  let s : ℕ → ℝ := fun n ↦
    if n = 2 then eulerMascheroniConstant + 1 / 5000
    else if n = 3 then eulerMascheroniConstant + 1 / 2000
    else eulerMascheroniConstant +
      (1 / (120 * ((n : ℝ) + 1) ^ 4) + 1 / (120 * ((n : ℝ) - 1) ^ 4)) / 2
  refine ⟨s, ?_, ?_, ?_⟩
  · intro n hn
    rcases eq_or_ne n 2 with rfl | hn2
    · dsimp only [s]
      norm_num
    · rcases eq_or_ne n 3 with rfl | hn3
      · dsimp only [s]
        norm_num
      · simp only [s, hn2, hn3, ↓reduceIte]
        have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hlt_pow : ((n : ℝ) - 1) ^ 4 < ((n : ℝ) + 1) ^ 4 :=
          pow_lt_pow_left₀ (by linarith) hnm1_pos.le (by norm_num)
        have hlt_inv : 1 / (120 * ((n : ℝ) + 1) ^ 4) < 1 / (120 * ((n : ℝ) - 1) ^ 4) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        constructor <;> linarith
  · intro hanti
    have h23 : s 3 ≤ s 2 := hanti (by simp : (2 : ℕ) ∈ Set.Ici 2)
      (by simp : (3 : ℕ) ∈ Set.Ici 2) (by omega)
    dsimp only [s] at h23
    norm_num at h23
  · intro hmono
    have h34 : s 3 ≤ s 4 := hmono (by simp : (3 : ℕ) ∈ Set.Ici 2)
      (by simp : (4 : ℕ) ∈ Set.Ici 2) (by omega)
    dsimp only [s] at h34
    norm_num at h34

/-- Witness that the two-sided inequality
`1 / (120 * (n + 1) ^ 4) < s n - Real.eulerMascheroniConstant < 1 / (120 * (n - 1) ^ 4)` for all
`2 ≤ n` does not imply `AntitoneOn s (Set.Ici 2)`. -/
theorem exists_not_antitoneOn_satisfying_lu_three_bounds :
    ∃ s : ℕ → ℝ,
      (∀ n : ℕ, 2 ≤ n →
        1 / (120 * ((n : ℝ) + 1) ^ 4) < s n - eulerMascheroniConstant ∧
          s n - eulerMascheroniConstant < 1 / (120 * ((n : ℝ) - 1) ^ 4)) ∧
      ¬ AntitoneOn s (Set.Ici 2) := by
  obtain ⟨s, hlu, hanti, _⟩ := exists_neither_mono_nor_anti_satisfying_lu_three_bounds
  exact ⟨s, hlu, hanti⟩

end Papers.arxiv_1407_3865
