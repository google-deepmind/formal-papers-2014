module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guyslain Naves, Arnaud Spiwack, "Balancing
   lists: a proof pearl", arXiv:1401.7886, https://arxiv.org/abs/1401.7886. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_7886.CoqBalance
public import Papers.arxiv_1401_7886.Naive

/-!
# Linear-Time Complexity Analyses (Sections 2, 3.3, and 4.2)

Formalization of all complexity claims in Guyslain Naves and Arnaud Spiwack, *Balancing lists:
a proof pearl* (`arXiv:1401.7886`):

- **Section 2 (line 145)**: linear step counts for `Naive.pass`, `Naive.complete`, `Naive.loop`
  (geometric halving), and `Naive.balance`.
- **Section 3.3 (lines 360–364)**: closed-form solutions to the higher-order complexity
  recurrences for `PowerList.map` (`C(n, m, f) ≤ n · f(m) + O(n)`) and `PowerList.ofList`,
  together with concrete linear-time bounds for `PowerList.map`, `AlternatingPowerList.loop`,
  and `Total.balance`.
- **Section 4.2 (line 462)**: logarithmic worst-case cost and constant amortized cost (`≤ 2`)
  for `BinaryList.cons` via the potential function counting `tpt` (`2`-digit) constructors,
  yielding `BinaryList.ofListCost l ≤ 2 * l.length` and linear total time for the Coq
  `balance` algorithm.

## Main results

- `Papers.arxiv_1401_7886.Complexity.naiveBalanceCost_le`: linear-time bound for Section 2.
- `Papers.arxiv_1401_7886.Complexity.powerListMap_recurrence_solution`: exact solution to
  the higher-order inequation in Section 3.3 (line 362).
- `Papers.arxiv_1401_7886.Complexity.powerListOfList_recurrence_solution`: linear solution to
  the higher-order inequation for `PowerList.ofList` (Section 3.3, line 364).
- `Papers.arxiv_1401_7886.Complexity.totalBalanceCost_le`: linear-time bound for Section 3.
- `Papers.arxiv_1401_7886.Complexity.binaryList_consCost_le_log` and
  `binaryList_consCost_amortized`: logarithmic worst-case and constant amortized cost for
  `BinaryList.cons` (Section 4.2, line 462).
- `Papers.arxiv_1401_7886.Complexity.binaryList_ofListCost_le` and `coqBalanceCost_le`:
  linear-time bounds for `BinaryList.ofList` and Section 4's `balance`.
-/

public section

namespace Papers.arxiv_1401_7886.Complexity

universe u

section NaiveComplexity

variable {α : Type u}

/-- Step count of a single `Naive.pass` call (Section 2, line 145). -/
def naivePassCost : List (TreeOrElt α) → ℕ
  | .tree _ :: .elt _ :: .tree _ :: .elt _ :: others => 1 + naivePassCost others
  | _ => 1

/-- `naivePassCost` is at most `xs.length + 1`. -/
theorem naivePassCost_le : ∀ xs : List (TreeOrElt α), naivePassCost xs ≤ xs.length + 1
  | .tree _ :: .elt _ :: .tree _ :: .elt _ :: others => by
      have ih := naivePassCost_le others
      simp only [naivePassCost, List.length_cons]
      omega
  | [] => by simp [naivePassCost]
  | [_] => by simp [naivePassCost]
  | [_, _] => by simp [naivePassCost]
  | [_, _, _] => by simp [naivePassCost]
  | .elt _ :: _ :: _ :: _ :: _ => by simp [naivePassCost]
  | .tree _ :: .tree _ :: _ :: _ :: _ => by simp [naivePassCost]
  | .tree _ :: .elt _ :: .elt _ :: _ :: _ => by simp [naivePassCost]
  | .tree _ :: .elt _ :: .tree _ :: .tree _ :: _ => by simp [naivePassCost]

/-- Step count of `Naive.loop`, summing `naivePassCost` across recursive halving steps. -/
def naiveLoopCost : List (TreeOrElt α) → ℕ
  | [] => 1
  | [.tree _] => 1
  | xs =>
      match h : Naive.pass xs with
      | none => naivePassCost xs
      | some ys =>
          have : ys.length < xs.length := Naive.length_lt_of_pass_eq_some h
          naivePassCost xs + naiveLoopCost ys
termination_by xs => xs.length

/-- Because each `Naive.pass` halves the list length (`2 * ys.length + 1 = xs.length`),
`naiveLoopCost xs` is at most `2 * xs.length + 1`. -/
theorem naiveLoopCost_le (xs : List (TreeOrElt α)) :
    naiveLoopCost xs ≤ 2 * xs.length + 1 := by
  match xs with
  | [] =>
    rw [naiveLoopCost]
    omega
  | [.tree _] =>
    rw [naiveLoopCost]
    omega
  | .elt x :: [] =>
    rw [naiveLoopCost]
    · split
      · exact Nat.le_trans (naivePassCost_le _) (by simp)
      · next ys h =>
          have hlen := Naive.two_mul_length_add_one_of_pass_eq_some h
          simp only [List.length_singleton] at hlen
          have hys : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hys
          have ih := naiveLoopCost_le ([] : List (TreeOrElt α))
          have hp := naivePassCost_le [.elt x]
          dsimp only
          simp only [List.length_singleton] at hp ⊢
          omega
    · intro h; cases h
    · intro _ h; cases h
  | x :: y :: rest =>
    rw [naiveLoopCost]
    · split
      · exact Nat.le_trans (naivePassCost_le _) (by simp; omega)
      · next ys h =>
          have hlen := Naive.two_mul_length_add_one_of_pass_eq_some h
          have : ys.length < (x :: y :: rest).length := by omega
          have ih := naiveLoopCost_le ys
          have hp := naivePassCost_le (x :: y :: rest)
          dsimp only
          omega
    · intro h; cases h
    · intro _ h; cases h
termination_by xs.length

/-- Step count of `Naive.pow2 n i`. -/
def naivePow2Cost (n i : ℕ) : ℕ :=
  if 0 < i ∧ i ≤ n then 1 + naivePow2Cost n (2 * i) else 1
termination_by n + 1 - i
decreasing_by omega

/-- `naivePow2Cost n i` is at most `(n + 1 - i) + 1`. -/
theorem naivePow2Cost_le (n i : ℕ) : naivePow2Cost n i ≤ (n + 1 - i) + 1 := by
  rw [naivePow2Cost]
  split_ifs with hcond
  · have ih := naivePow2Cost_le n (2 * i)
    omega
  · omega
termination_by n + 1 - i
decreasing_by omega

/-- Step count of `Naive.pad missing l`. -/
def naivePadCost : ℕ → List α → ℕ
  | m + 1, _ :: tail => 1 + naivePadCost m tail
  | 0, _ :: _ :: others => 1 + naivePadCost 0 others
  | _, _ => 1

/-- `naivePadCost m l ≤ l.length + 1`. -/
theorem naivePadCost_le : ∀ (m : ℕ) (l : List α), naivePadCost m l ≤ l.length + 1
  | m + 1, _ :: tail => by
      have ih := naivePadCost_le m tail
      simp only [naivePadCost, List.length_cons]
      omega
  | 0, _ :: _ :: others => by
      have ih := naivePadCost_le 0 others
      simp only [naivePadCost, List.length_cons]
      omega
  | 0, [_] => by simp [naivePadCost]
  | _, [] => by simp [naivePadCost]

/-- Total step count of `Naive.complete l` (length scan + `pow2` + `pad`). -/
def naiveCompleteCost (l : List α) : ℕ :=
  l.length + naivePow2Cost l.length 1 + naivePadCost (Naive.pow2 l.length 1 - l.length - 1) l

/-- Total step count of `Naive.balance l` (`complete` followed by `loop`). -/
def naiveBalanceCost (l : List α) : ℕ :=
  naiveCompleteCost l + naiveLoopCost (Naive.complete l)

/-- Section 2 linear-time complexity bound (line 145): `Naive.balance` runs in linear time
`naiveBalanceCost l ≤ 7 * l.length + 4`. -/
theorem naiveBalanceCost_le (l : List α) : naiveBalanceCost l ≤ 7 * l.length + 4 := by
  have hpow := naivePow2Cost_le l.length 1
  have hpad := naivePadCost_le (Naive.pow2 l.length 1 - l.length - 1) l
  have hloop := naiveLoopCost_le (Naive.complete l)
  have hcomp_len : (Naive.complete l).length ≤ 2 * l.length := by
    by_cases hne : l = []
    · subst hne
      simp
    · have hspec := Naive.complete_spec_of_ne_nil hne
      have hlo : 2 ^ Nat.log 2 l.length ≤ l.length :=
        Nat.pow_log_le_self 2 (List.length_pos_iff.mpr hne).ne'
      rw [hspec.2.1, pow_succ]
      omega
  unfold naiveBalanceCost naiveCompleteCost
  omega

end NaiveComplexity

section HigherOrderRecurrences

/-- Exact solution to the higher-order complexity inequation for `PowerList.map` (Section 3.3,
lines 360–364):

If `C 0 m f ≤ c₀` and
`C (2 ^ (k + 1) - 1) m f ≤ f m + C (2 ^ k - 1) (2 * m) (r ↦ 2 * f (r / 2) + c₁) + c₂`,
then for all `k, m, f`,
`C (2 ^ k - 1) m f ≤ (2 ^ k - 1) * f m + (2 ^ k - 1 - k) * c₁ + k * c₂ + c₀`. -/
theorem powerListMap_recurrence_exact (C : ℕ → ℕ → (ℕ → ℕ) → ℕ) (c₀ c₁ c₂ : ℕ)
    (hzero : ∀ m f, C 0 m f ≤ c₀)
    (hstep : ∀ k m f,
      C (2 ^ (k + 1) - 1) m f ≤
        f m + C (2 ^ k - 1) (2 * m) (fun r ↦ 2 * f (r / 2) + c₁) + c₂) :
    ∀ k m f,
      C (2 ^ k - 1) m f ≤ (2 ^ k - 1) * f m + (2 ^ k - 1 - k) * c₁ + k * c₂ + c₀
  | 0, m, f => by
      simpa using hzero m f
  | k + 1, m, f => by
      have h1 := hstep k m f
      have ih := powerListMap_recurrence_exact C c₀ c₁ c₂ hzero hstep
        k (2 * m) (fun r ↦ 2 * f (r / 2) + c₁)
      have hdiv : (2 * m) / 2 = m := by omega
      simp only [hdiv] at ih
      have hkle : k ≤ 2 ^ k - 1 := by
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hsub1 : (2 ^ k - 1) * (2 * f m + c₁) + (2 ^ k - 1 - k) * c₁ + f m =
          (2 ^ (k + 1) - 1) * f m + (2 ^ (k + 1) - 1 - (k + 1)) * c₁ := by
        have hmul1 : (2 ^ k - 1) * (2 * f m + c₁) =
            (2 * (2 ^ k - 1)) * f m + (2 ^ k - 1) * c₁ := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ k - 1) 2]
        have hmul2 : (2 ^ k - 1) * c₁ + (2 ^ k - 1 - k) * c₁ =
            (2 ^ (k + 1) - 1 - (k + 1)) * c₁ := by
          rw [← Nat.add_mul]
          congr 1
          omega
        have hmul3 : 2 * (2 ^ k - 1) * f m + f m = (2 ^ (k + 1) - 1) * f m := by
          have : (2 ^ (k + 1) - 1) = 2 * (2 ^ k - 1) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega
      have hc2 : k * c₂ + c₂ = (k + 1) * c₂ := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Corollary (`C(n, m, f) = n · f(m) + O(n)`, Section 3.3, line 364): for `n = 2 ^ k - 1`,
`C n m f ≤ n * (f m + c₁ + c₂) + c₀`. -/
theorem powerListMap_recurrence_solution (C : ℕ → ℕ → (ℕ → ℕ) → ℕ) (c₀ c₁ c₂ : ℕ)
    (hzero : ∀ m f, C 0 m f ≤ c₀)
    (hstep : ∀ k m f,
      C (2 ^ (k + 1) - 1) m f ≤
        f m + C (2 ^ k - 1) (2 * m) (fun r ↦ 2 * f (r / 2) + c₁) + c₂)
    (k m : ℕ) (f : ℕ → ℕ) :
    C (2 ^ k - 1) m f ≤ (2 ^ k - 1) * (f m + c₁ + c₂) + c₀ := by
  have hex := powerListMap_recurrence_exact C c₀ c₁ c₂ hzero hstep k m f
  have hkle : k ≤ 2 ^ k - 1 := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have h1 : (2 ^ k - 1 - k) * c₁ ≤ (2 ^ k - 1) * c₁ :=
    Nat.mul_le_mul_right c₁ (Nat.sub_le _ _)
  have h2 : k * c₂ ≤ (2 ^ k - 1) * c₂ :=
    Nat.mul_le_mul_right c₂ hkle
  have hdist : (2 ^ k - 1) * (f m + c₁ + c₂) =
      (2 ^ k - 1) * f m + (2 ^ k - 1) * c₁ + (2 ^ k - 1) * c₂ := by
    rw [Nat.mul_add, Nat.mul_add]
  omega

/-- Linear-time solution to the higher-order complexity inequation for `PowerList.ofList`
(Section 3.3, line 364): two element-cost functions `p, q` plus a linear `pairUp` term yield
`C n m p q ≤ 2 * n * (max (p m) (q (2 * m)) + c₁ + cLin + c₂) + c₀`. -/
theorem powerListOfList_recurrence_solution
    (C : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ) (c₀ c₁ c₂ cLin : ℕ)
    (hzero : ∀ m p q, C 0 m p q ≤ c₀)
    (hodd : ∀ r m p q,
      C (2 * r + 1) m p q ≤
        p m + C r (2 * m) (fun k ↦ 2 * p (k / 2) + c₁) (fun k ↦ 2 * q (k / 2) + c₁) +
          cLin * (2 * r + 1) + c₂)
    (heven : ∀ r m p q,
      C (2 * r + 2) m p q ≤
        q (2 * m) + C r (2 * m) (fun k ↦ 2 * p (k / 2) + c₁) (fun k ↦ 2 * q (k / 2) + c₁) +
          cLin * (2 * r + 2) + c₂) :
    ∀ n m p q,
      C n m p q ≤ 2 * n * (max (p m) (q (2 * m)) + c₁ + cLin + c₂) + c₀
  | 0, m, p, q => by
      simpa using hzero m p q
  | n + 1, m, p, q => by
      set M := max (p m) (q (2 * m))
      have hpM : p m ≤ M := le_max_left _ _
      have hqM : q (2 * m) ≤ M := le_max_right _ _
      let p' : ℕ → ℕ := fun k ↦ 2 * p (k / 2) + c₁
      let q' : ℕ → ℕ := fun k ↦ 2 * q (k / 2) + c₁
      have hp' : p' (2 * m) = 2 * p m + c₁ := by
        dsimp only [p']
        have hdiv : (2 * m) / 2 = m := by omega
        rw [hdiv]
      have hq' : q' (2 * (2 * m)) = 2 * q (2 * m) + c₁ := by
        dsimp only [q']
        have hdiv : (2 * (2 * m)) / 2 = 2 * m := by omega
        rw [hdiv]
      have hM' : max (p' (2 * m)) (q' (2 * (2 * m))) ≤ 2 * M + c₁ := by
        rw [hp', hq']
        exact max_le (by omega) (by omega)
      by_cases hpar : (n + 1) % 2 = 1
      · set r := n / 2
        have hn : n + 1 = 2 * r + 1 := by omega
        have : r < n + 1 := by omega
        have hstep := hodd r m p q
        have ih := powerListOfList_recurrence_solution C c₀ c₁ c₂ cLin hzero hodd heven
          r (2 * m) p' q'
        have hbound : 2 * r * (max (p' (2 * m)) (q' (2 * (2 * m))) + c₁ + cLin + c₂) ≤
            2 * r * (2 * M + 2 * c₁ + cLin + c₂) :=
          Nat.mul_le_mul_left (2 * r) (by omega)
        have hCr : C r (2 * m) (fun k ↦ 2 * p (k / 2) + c₁) (fun k ↦ 2 * q (k / 2) + c₁) ≤
            2 * r * (2 * M + 2 * c₁ + cLin + c₂) + c₀ :=
          Nat.le_trans ih (by omega)
        have hstep' : C (n + 1) m p q ≤
            M + 2 * r * (2 * M + 2 * c₁ + cLin + c₂) + c₀ + cLin * (2 * r + 1) + c₂ := by
          rw [hn]
          omega
        have h2r : 2 * r * 2 = 4 * r := by omega
        have hexp1 : 2 * r * (2 * M + 2 * c₁ + cLin + c₂) =
            4 * r * M + 4 * r * c₁ + 2 * r * cLin + 2 * r * c₂ := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, h2r]
        have hexp2 : 2 * (n + 1) * (M + c₁ + cLin + c₂) =
            (4 * r + 2) * M + (4 * r + 2) * c₁ + (4 * r + 2) * cLin + (4 * r + 2) * c₂ := by
          have : 2 * (n + 1) = 4 * r + 2 := by omega
          rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have hlin : cLin * (2 * r + 1) = (2 * r + 1) * cLin := Nat.mul_comm _ _
        have h1 : M + 4 * r * M ≤ (4 * r + 2) * M := by
          rw [Nat.add_mul]
          omega
        have h2 : 4 * r * c₁ ≤ (4 * r + 2) * c₁ := Nat.mul_le_mul_right c₁ (by omega)
        have h3 : 2 * r * cLin + (2 * r + 1) * cLin ≤ (4 * r + 2) * cLin := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right cLin (by omega)
        have h4 : 2 * r * c₂ + c₂ ≤ (4 * r + 2) * c₂ := by
          have : 2 * r * c₂ + c₂ = (2 * r + 1) * c₂ := by rw [Nat.add_mul, Nat.one_mul]
          rw [this]
          exact Nat.mul_le_mul_right c₂ (by omega)
        omega
      · set r := (n - 1) / 2
        have hn : n + 1 = 2 * r + 2 := by omega
        have : r < n + 1 := by omega
        have hstep := heven r m p q
        have ih := powerListOfList_recurrence_solution C c₀ c₁ c₂ cLin hzero hodd heven
          r (2 * m) p' q'
        have hbound : 2 * r * (max (p' (2 * m)) (q' (2 * (2 * m))) + c₁ + cLin + c₂) ≤
            2 * r * (2 * M + 2 * c₁ + cLin + c₂) :=
          Nat.mul_le_mul_left (2 * r) (by omega)
        have hCr : C r (2 * m) (fun k ↦ 2 * p (k / 2) + c₁) (fun k ↦ 2 * q (k / 2) + c₁) ≤
            2 * r * (2 * M + 2 * c₁ + cLin + c₂) + c₀ :=
          Nat.le_trans ih (by omega)
        have hstep' : C (n + 1) m p q ≤
            M + 2 * r * (2 * M + 2 * c₁ + cLin + c₂) + c₀ + cLin * (2 * r + 2) + c₂ := by
          rw [hn]
          omega
        have h2r : 2 * r * 2 = 4 * r := by omega
        have hexp1 : 2 * r * (2 * M + 2 * c₁ + cLin + c₂) =
            4 * r * M + 4 * r * c₁ + 2 * r * cLin + 2 * r * c₂ := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, h2r]
        have hexp2 : 2 * (n + 1) * (M + c₁ + cLin + c₂) =
            (4 * r + 4) * M + (4 * r + 4) * c₁ + (4 * r + 4) * cLin + (4 * r + 4) * c₂ := by
          have : 2 * (n + 1) = 4 * r + 4 := by omega
          rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have hlin : cLin * (2 * r + 2) = (2 * r + 2) * cLin := Nat.mul_comm _ _
        have h1 : M + 4 * r * M ≤ (4 * r + 4) * M := by
          rw [Nat.add_mul]
          omega
        have h2 : 4 * r * c₁ ≤ (4 * r + 4) * c₁ := Nat.mul_le_mul_right c₁ (by omega)
        have h3 : 2 * r * cLin + (2 * r + 2) * cLin ≤ (4 * r + 4) * cLin := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right cLin (by omega)
        have h4 : 2 * r * c₂ + c₂ ≤ (4 * r + 4) * c₂ := by
          have : 2 * r * c₂ + c₂ = (2 * r + 1) * c₂ := by rw [Nat.add_mul, Nat.one_mul]
          rw [this]
          exact Nat.mul_le_mul_right c₂ (by omega)
        omega
termination_by n _ _ _ => n

end HigherOrderRecurrences

section TotalComplexity

variable {α : Type u}

/-- Concrete step-count model for `PowerList.map` at depth `k` when the mapped function costs
`fCost` per element (doubling as `2 * fCost + 1` at each recursive level, Section 3.3). -/
def powerListMapCost (fCost : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => fCost + powerListMapCost (2 * fCost + 1) k + 1

/-- Linear-time bound for `powerListMapCost`, instantiating
`powerListMap_recurrence_solution`. -/
theorem powerListMapCost_le (fCost k : ℕ) :
    powerListMapCost fCost k ≤ (2 ^ k - 1) * (fCost + 2) + 1 := by
  let C : ℕ → ℕ → (ℕ → ℕ) → ℕ := fun n m f ↦ powerListMapCost (f m) (Nat.log 2 (n + 1))
  have hzero : ∀ m f, C 0 m f ≤ 1 := fun _ _ ↦ by simp [C, powerListMapCost]
  have hstep : ∀ j m f,
      C (2 ^ (j + 1) - 1) m f ≤
        f m + C (2 ^ j - 1) (2 * m) (fun r ↦ 2 * f (r / 2) + 1) + 1 := by
    intro j m f
    have h1 : 2 ^ (j + 1) - 1 + 1 = 2 ^ (j + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
    have h2 : 2 ^ j - 1 + 1 = 2 ^ j := Nat.sub_add_cancel Nat.one_le_two_pow
    have hdiv : (2 * m) / 2 = m := by omega
    simp only [C, h1, h2, Nat.log_pow (by decide : 1 < 2), powerListMapCost, hdiv, le_refl]
  have hsol := powerListMap_recurrence_solution C 1 1 1 hzero hstep k 1 (fun _ ↦ fCost)
  have hlog : Nat.log 2 (2 ^ k - 1 + 1) = k := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.log_pow (by decide : 1 < 2)]
  simpa [C, hlog, Nat.add_assoc] using hsol

/-- Concrete step-count model for `AlternatingPowerList.loop` on an alternating power list of
depth `d` (`0` for `zero`, `k + 1` for `twicePlusOne _ rest` with `rest.depth = k`). -/
def totalLoopCost : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 1 + powerListMapCost 1 k + totalLoopCost (k + 1)

/-- Linear-time bound for `totalLoopCost`: `totalLoopCost d ≤ 4 * 2 ^ d`. -/
theorem totalLoopCost_le : ∀ d : ℕ, totalLoopCost d ≤ 4 * 2 ^ d
  | 0 => by simp [totalLoopCost]
  | 1 => by simp [totalLoopCost]
  | k + 2 => by
      have hm := powerListMapCost_le 1 k
      have ih := totalLoopCost_le (k + 1)
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hmul : (2 ^ k - 1) * (1 + 2) = 3 * 2 ^ k - 3 := by omega
      simp only [totalLoopCost, pow_succ] at ih ⊢
      omega

/-- Concrete step-count model for `PowerList.ofList` on a list of length `n` with initial
`pad`/`coerce` costs `pCost` and `qCost`, accounting for the linear `pairUp` scan (`n + 1`). -/
def powerListOfListCost (pCost qCost : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      if (n + 1) % 2 = 1 then
        pCost + powerListOfListCost (2 * pCost + 1) (2 * qCost + 1) (n / 2) + (n + 1) + 1
      else
        qCost + powerListOfListCost (2 * pCost + 1) (2 * qCost + 1) ((n - 1) / 2) + (n + 1) + 1
termination_by n => n
decreasing_by all_goals omega

/-- Linear-time bound for `powerListOfListCost`, instantiating
`powerListOfList_recurrence_solution`. -/
theorem powerListOfListCost_le (pCost qCost n : ℕ) :
    powerListOfListCost pCost qCost n ≤ 2 * n * (max pCost qCost + 3) + 1 := by
  let C : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ :=
    fun len m p q ↦ powerListOfListCost (p m) (q (2 * m)) len
  have hzero : ∀ m p q, C 0 m p q ≤ 1 := fun _ _ _ ↦ by simp [C, powerListOfListCost]
  have hodd : ∀ r m p q,
      C (2 * r + 1) m p q ≤
        p m + C r (2 * m) (fun k ↦ 2 * p (k / 2) + 1) (fun k ↦ 2 * q (k / 2) + 1) +
          1 * (2 * r + 1) + 1 := by
    intro r m p q
    simp only [C]
    rw [powerListOfListCost]
    have hpar : (2 * r + 1) % 2 = 1 := by omega
    have hdiv1 : (2 * r) / 2 = r := by omega
    have hdiv2 : (2 * m) / 2 = m := by omega
    have hdiv3 : (2 * (2 * m)) / 2 = 2 * m := by omega
    simp only [hpar, ↓reduceIte, hdiv1, hdiv2, hdiv3, Nat.one_mul, le_refl]
  have heven : ∀ r m p q,
      C (2 * r + 2) m p q ≤
        q (2 * m) + C r (2 * m) (fun k ↦ 2 * p (k / 2) + 1) (fun k ↦ 2 * q (k / 2) + 1) +
          1 * (2 * r + 2) + 1 := by
    intro r m p q
    simp only [C]
    rw [powerListOfListCost]
    have hpar : ¬(2 * r + 2) % 2 = 1 := by omega
    have hdiv1 : (2 * r + 1 - 1) / 2 = r := by omega
    have hdiv2 : (2 * m) / 2 = m := by omega
    have hdiv3 : (2 * (2 * m)) / 2 = 2 * m := by omega
    simp only [hpar, ↓reduceIte, hdiv1, hdiv2, hdiv3, Nat.one_mul, le_refl]
  have hsol := powerListOfList_recurrence_solution C 1 1 1 1 hzero hodd heven
    n 1 (fun _ ↦ pCost) (fun _ ↦ qCost)
  simpa [C, Nat.add_assoc] using hsol

/-- Total step count of Section 3's `Total.balance l`. -/
def totalBalanceCost (l : List α) : ℕ :=
  match l with
  | [] => 1
  | _ :: tail =>
      1 + powerListOfListCost 1 1 tail.length + totalLoopCost (Nat.log 2 l.length + 1)

/-- Section 3.3 linear-time complexity bound (line 364): `Total.balance` runs in linear time
`totalBalanceCost l ≤ 16 * l.length + 2`. -/
theorem totalBalanceCost_le (l : List α) : totalBalanceCost l ≤ 16 * l.length + 2 := by
  cases l with
  | nil => simp [totalBalanceCost]
  | cons a tail =>
    have hof := powerListOfListCost_le 1 1 tail.length
    have hlp := totalLoopCost_le (Nat.log 2 (tail.length + 1) + 1)
    have hpow : 2 ^ Nat.log 2 (tail.length + 1) ≤ tail.length + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hmax : max 1 1 = 1 := by decide
    rw [hmax] at hof
    simp only [totalBalanceCost, List.length_cons, pow_succ] at hlp ⊢
    omega

end TotalComplexity

section BinaryListComplexity

variable {α : Type u}

/-- Potential function counting the number of `tpt` (`2`-digit) constructors in a `BinaryList`
(Section 4.2, line 462). -/
def binaryListPotential : ∀ {β : Type u}, BinaryList β → ℕ
  | _, .zero => 0
  | _, .tpo _ l => binaryListPotential l
  | _, .tpt _ _ l => binaryListPotential l + 1

/-- Step count of `BinaryList.cons` (number of recursive steps / carry propagations). -/
def binaryListConsCost : ∀ {β : Type u}, β → BinaryList β → ℕ
  | _, _, .zero => 1
  | _, _, .tpo _ _ => 1
  | _, _, .tpt b c l => 1 + binaryListConsCost (b, c) l

/-- Worst-case cost of `BinaryList.cons a l` is at most `l.depth + 1`. -/
theorem binaryList_consCost_le_depth_add_one :
    ∀ {β : Type u} (a : β) (l : BinaryList β), binaryListConsCost a l ≤ l.depth + 1
  | _, _, .zero => by simp [binaryListConsCost]
  | _, _, .tpo _ _ => by simp [binaryListConsCost]
  | _, _, .tpt b c l => by
      have ih := binaryList_consCost_le_depth_add_one (b, c) l
      simp only [binaryListConsCost, BinaryList.depth_tpt]
      omega

/-- Section 4.2 (line 462): `BinaryList.cons` runs in logarithmic worst-case time
`O(log (|l| + 1))`. -/
theorem binaryList_consCost_le_log {β : Type u} (a : β) (l : BinaryList β) :
    binaryListConsCost a l ≤ Nat.log 2 (l.toList.length + 1) + 1 := by
  rw [← BinaryList.depth_eq_log]
  exact binaryList_consCost_le_depth_add_one a l

/-- Section 4.2 (line 462): `BinaryList.cons` has constant amortized cost `≤ 2` with respect
to `binaryListPotential`. -/
theorem binaryList_consCost_amortized :
    ∀ {β : Type u} (a : β) (l : BinaryList β),
      binaryListConsCost a l + binaryListPotential (BinaryList.cons a l) ≤
        binaryListPotential l + 2
  | _, _, .zero => by simp [binaryListConsCost, binaryListPotential]
  | _, _, .tpo _ _ => by
      simp only [binaryListConsCost, BinaryList.cons_tpo, binaryListPotential]
      omega
  | _, _, .tpt b c l => by
      have ih := binaryList_consCost_amortized (b, c) l
      simp only [binaryListConsCost, BinaryList.cons_tpt, binaryListPotential]
      omega

/-- Total step count of `BinaryList.ofList l = l.foldr BinaryList.cons .zero`. -/
def binaryListOfListCost : List α → ℕ
  | [] => 0
  | a :: tail => binaryListConsCost a (BinaryList.ofList tail) + binaryListOfListCost tail

/-- Potential-augmented invariant: `binaryListOfListCost l + potential (ofList l) ≤ 2 * l.length`.
-/
theorem binaryList_ofListCost_add_potential_le :
    ∀ l : List α,
      binaryListOfListCost l + binaryListPotential (BinaryList.ofList l) ≤ 2 * l.length
  | [] => by simp [binaryListOfListCost, binaryListPotential]
  | a :: tail => by
      have ih := binaryList_ofListCost_add_potential_le tail
      have ham := binaryList_consCost_amortized a (BinaryList.ofList tail)
      simp only [binaryListOfListCost, BinaryList.ofList_cons, List.length_cons] at ih ham ⊢
      omega

/-- Section 4.2 (line 462): repeatedly calling `BinaryList.cons` via `BinaryList.ofList` takes
at most `2 * l.length` steps (linear time). -/
theorem binaryList_ofListCost_le (l : List α) : binaryListOfListCost l ≤ 2 * l.length := by
  have h := binaryList_ofListCost_add_potential_le l
  omega

/-- Step count of `BinaryList.twice`. -/
def binaryListTwiceCost : ∀ {β : Type u}, BinaryList (β × β) → ℕ
  | _, .zero => 1
  | _, .tpo _ l => 1 + binaryListTwiceCost l
  | _, .tpt _ _ _ => 1

/-- `BinaryList.twice` runs in at most `l.depth + 1` (logarithmic) steps. -/
theorem binaryList_twiceCost_le_depth_add_one :
    ∀ {β : Type u} (l : BinaryList (β × β)), binaryListTwiceCost l ≤ l.depth + 1
  | _, .zero => by simp [binaryListTwiceCost]
  | _, .tpo _ l => by
      have ih := binaryList_twiceCost_le_depth_add_one l
      simp only [binaryListTwiceCost, BinaryList.depth_tpo]
      omega
  | _, .tpt _ _ _ => by simp [binaryListTwiceCost]

/-- Concrete step count of `IndexedPowerList.ofBinaryList` at depth `k` with unit initial
`d`/`f` costs `pCost`, `qCost`. -/
def ofBinaryListCost (pCost qCost : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => max pCost qCost + ofBinaryListCost (2 * pCost + 1) (2 * qCost + 1) k + 1

/-- `ofBinaryListCost` is bounded by `powerListMapCost (max pCost qCost) k`. -/
theorem ofBinaryListCost_le_mapCost :
    ∀ (pCost qCost k : ℕ), ofBinaryListCost pCost qCost k ≤ powerListMapCost (max pCost qCost) k
  | _, _, 0 => Nat.le_refl 1
  | pCost, qCost, k + 1 => by
      have ih := ofBinaryListCost_le_mapCost (2 * pCost + 1) (2 * qCost + 1) k
      have hmax : max (2 * pCost + 1) (2 * qCost + 1) = 2 * max pCost qCost + 1 := by omega
      rw [hmax] at ih
      simp only [ofBinaryListCost, powerListMapCost]
      omega

/-- Total step count of Section 4's Coq `balance` algorithm (`BinaryList.ofList` +
`IndexedAPL.ofBinaryList` + `loop`). -/
def coqBalanceCost (l : List α) : ℕ :=
  match l with
  | [] => 1
  | _ :: tail =>
      let d := Nat.log 2 (tail.length + 1)
      binaryListOfListCost l + (d + 1) + ofBinaryListCost 1 1 d + totalLoopCost (d + 1)

/-- Section 4 linear-time complexity bound: the structurally recursive Coq `balance` algorithm
runs in linear time `coqBalanceCost l ≤ 14 * l.length + 4`. -/
theorem coqBalanceCost_le (l : List α) : coqBalanceCost l ≤ 14 * l.length + 4 := by
  cases l with
  | nil => simp [coqBalanceCost]
  | cons a tail =>
    dsimp only [coqBalanceCost]
    set d := Nat.log 2 (tail.length + 1)
    have hbl := binaryList_ofListCost_le (a :: tail)
    have hof1 := ofBinaryListCost_le_mapCost 1 1 d
    have hof2 := powerListMapCost_le (max 1 1) d
    have hlp := totalLoopCost_le (d + 1)
    have hpow : 2 ^ d ≤ tail.length + 1 := Nat.pow_log_le_self 2 (by omega)
    have hd_le : d < 2 ^ d := Nat.lt_two_pow_self
    have hmax : max 1 1 = 1 := by decide
    rw [hmax] at hof1 hof2
    have hmul : (2 ^ d - 1) * (1 + 2) ≤ 3 * (tail.length + 1) := by omega
    simp only [List.length_cons, pow_succ] at hbl hlp ⊢
    omega

end BinaryListComplexity

end Papers.arxiv_1401_7886.Complexity

end
