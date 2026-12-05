module
/- Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Daniel Krenn, Sara Kropf,
  "Automata in SageMath---Combinatorics meets Theoretical Computer Science", arXiv:1404.7458v4,
  https://arxiv.org/abs/1404.7458v4, DOI: https://doi.org/10.46298/dmtcs.1352. Original paper
  copyright (c) 2016 the authors, licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
  mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
  original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Computability.NFA
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1404_7458.DigitExpansions

/-!
# Finite Automata, Regular Languages, Determinization, Minimization, and Counting

This module formalizes the finite-automaton constructions, equivalences, minimization,
determinization state-blowup phenomenon, and adjacency-matrix word counting of Sections 1
and 2 of Heuberger, Krenn, and Kropf (`arXiv:1404.7458v4`), building directly on Mathlib's
`DFA`, `NFA`, `Language`, `RegularExpression`, and Myhill–Nerode APIs.

## Main declarations

* `PartialDFA`, `fig1Automaton`: partial deterministic finite automata and the concrete
  3-state automaton of Figure 1 (Section 1), together with its acceptance and rejection
  traces on `[0, -1, 0, 0, 1]`, `[1, 1]`, and `[1, 1, 0]`.
* `nafRegex`, `matches_nafRegex_iff_isNAFWord`: the regular expression
  `(0 + 10 + (-1)0)* (1 + (-1) + ε)` of Section 2.1 and its exact characterization of NAF
  words.
* `nafCompleteDFA`, `IsMinimalDFA`, `isMinimalDFA_nafCompleteDFA`, `nafCoaccessibleDFA`:
  the minimal 3-state complete DFA (Figure 3A), general Myhill–Nerode state-count lower
  bound, and the 2-state coaccessible component (Figure 3B).
* `containsWordNFA`, `nafLanguage2DFA`, `nafLanguage3DFA`, `card_states_toDFA_eq_two_pow`,
  `nthFromEndNFA`: subword NFAs, intersection-of-complements and De Morgan determinized
  constructions (Section 2.2), subset-construction state bound, and an explicit family of
  `(m + 1)`-state NFAs whose minimal equivalent DFA requires at least `2^m` states.
* `dfaTransitionMatrix`, `card_words_length_accepts_eq_matrix_pow`,
  `card_nafWords_length_eq_closed_form`: general adjacency-matrix word counting and the
  exact closed-form formula `(4 / 3) * 2^n - (1 / 3) * (-1)^n` of Section 2.3.
-/

@[expose] public section

namespace Papers.arxiv_1404_7458

open scoped BigOperators Computability

/-! ### Partial deterministic finite automata and Section 1 (Figure 1) -/

/-- A deterministic finite automaton with possibly partial transition map `step : σ → α → Option σ`,
modeling automata without an explicit dead sink state (such as Figures 1 and 3B). -/
structure PartialDFA (α : Type*) (σ : Type*) where
  /-- Partial transition function returning `none` when no transition is defined. -/
  step : σ → α → Option σ
  /-- Initial state. -/
  start : σ
  /-- Set of accepting (final) states. -/
  accept : Set σ

namespace PartialDFA

variable {α σ : Type*}

/-- Evaluates a `PartialDFA` from state `q` along input word `w`, returning `none` if a missing
transition is encountered. -/
def evalFrom (M : PartialDFA α σ) : σ → List α → Option σ
  | q, [] => some q
  | q, a :: as => (M.step q a).bind (fun q' => evalFrom M q' as)

@[simp]
theorem evalFrom_nil (M : PartialDFA α σ) (q : σ) : M.evalFrom q [] = some q := rfl

@[simp]
theorem evalFrom_cons (M : PartialDFA α σ) (q : σ) (a : α) (as : List α) :
    M.evalFrom q (a :: as) = (M.step q a).bind (fun q' => M.evalFrom q' as) := rfl

/-- Evaluates a `PartialDFA` from its initial state `M.start`. -/
def eval (M : PartialDFA α σ) (w : List α) : Option σ :=
  M.evalFrom M.start w

@[simp]
theorem eval_nil (M : PartialDFA α σ) : M.eval [] = some M.start := rfl

/-- Language accepted by a `PartialDFA`: words reaching an accepting state without getting stuck. -/
def accepts (M : PartialDFA α σ) : Language α :=
  {w : List α | ∃ q ∈ M.accept, M.eval w = some q}

/-- Completes a `PartialDFA` into a Mathlib `DFA α (Option σ)` by adjoining `none` as a sink. -/
def completeWithSink (M : PartialDFA α σ) : DFA α (Option σ) where
  step
    | none, _ => none
    | some q, a => M.step q a
  start := some M.start
  accept := {oq | ∃ q ∈ M.accept, oq = some q}

theorem evalFrom_completeWithSink_none (M : PartialDFA α σ) (w : List α) :
    M.completeWithSink.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ as ih => exact ih

theorem evalFrom_completeWithSink_some (M : PartialDFA α σ) (q : σ) (w : List α) :
    M.completeWithSink.evalFrom (some q) w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a as ih =>
    simp only [DFA.evalFrom_cons, completeWithSink, evalFrom_cons]
    cases M.step q a with
    | none => exact evalFrom_completeWithSink_none M as
    | some q' => exact ih q'

@[simp]
theorem accepts_completeWithSink (M : PartialDFA α σ) :
    M.completeWithSink.accepts = M.accepts := by
  ext w
  change M.completeWithSink.evalFrom (some M.start) w ∈ {oq | ∃ q ∈ M.accept, oq = some q} ↔
    ∃ q ∈ M.accept, M.evalFrom M.start w = some q
  rw [evalFrom_completeWithSink_some]
  constructor
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, hq, heq⟩
  · rintro ⟨q, hq, heq⟩
    exact ⟨q, hq, heq⟩

end PartialDFA

/-- The 3-state example automaton of Figure 1 (Section 1): states `{0, 1, 2}`, initial state `0`,
final states `{0, 1}`, and no outgoing transitions from nonfinal state `2`. -/
def fig1Automaton : PartialDFA SignedBit (Fin 3) where
  step q a :=
    if q = 0 then
      match a with
      | .zero => some 0
      | .posOne => some 1
      | .negOne => some 1
    else if q = 1 then
      match a with
      | .zero => some 0
      | .posOne => some 2
      | .negOne => some 2
    else
      none
  start := 0
  accept := {0, 1}

/-- Section 1 trace 1: input `[0, -1, 0, 0, 1]` ends in accepting state `1` and is accepted. -/
theorem fig1Automaton_accepts_naf14 :
    fig1Automaton.eval naf14 = some 1 ∧ naf14 ∈ fig1Automaton.accepts := by
  refine ⟨rfl, ⟨1, ?_, rfl⟩⟩
  simp [fig1Automaton]

/-- Section 1 trace 2: input `[1, 1]` ends in nonfinal state `2` and is rejected. -/
theorem fig1Automaton_rejects_one_one :
    fig1Automaton.eval [.posOne, .posOne] = some 2 ∧
      [.posOne, .posOne] ∉ fig1Automaton.accepts := by
  refine ⟨rfl, ?_⟩
  rintro ⟨q, hq, hev'⟩
  have hq2 : (some 2 : Option (Fin 3)) = some q := hev'
  injection hq2 with hq_eq
  subst hq_eq
  simp [fig1Automaton] at hq

/-- Section 1 trace 3: input `[1, 1, 0]` reaches state `2` and has no valid transition on `0`. -/
theorem fig1Automaton_stuck_one_one_zero :
    fig1Automaton.eval [.posOne, .posOne, .zero] = none ∧
      [.posOne, .posOne, .zero] ∉ fig1Automaton.accepts := by
  refine ⟨rfl, ?_⟩
  rintro ⟨q, _, hev'⟩
  cases hev'

/-! ### Section 2.1: Regular expression, minimal DFA, and coaccessible component -/

/-- The language of Non-Adjacent Form words over `SignedBit`. -/
def nafLanguage : Language SignedBit :=
  {w : List SignedBit | IsNAFWord w}

@[simp]
theorem mem_nafLanguage_iff (w : List SignedBit) :
    w ∈ nafLanguage ↔ IsNAFWord w := Iff.rfl

/-- Regular expression `(0 + 10 + (-1)0)* (1 + (-1) + ε)` for NAF words (Section 2.1). -/
def nafRegex : RegularExpression SignedBit :=
  let r0 : RegularExpression SignedBit := RegularExpression.char .zero
  let r1 : RegularExpression SignedBit := RegularExpression.char .posOne
  let rm1 : RegularExpression SignedBit := RegularExpression.char .negOne
  (r0 + r1 * r0 + rm1 * r0).star * (r1 + rm1 + 1)

private theorem isNAFWord_prepend_block {blk acc : List SignedBit}
    (hblk : blk = [.zero] ∨ blk = [.posOne, .zero] ∨ blk = [.negOne, .zero])
    (hacc : IsNAFWord acc) : IsNAFWord (blk ++ acc) := by
  rcases hblk with rfl | rfl | rfl
  · exact isNAFWord_zero_cons hacc
  · exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, isNAFWord_zero_cons hacc⟩
  · exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, isNAFWord_zero_cons hacc⟩

private theorem mem_nafBlock_iff (y : List SignedBit) :
    y ∈ ((RegularExpression.char SignedBit.zero +
      RegularExpression.char SignedBit.posOne * RegularExpression.char SignedBit.zero +
      RegularExpression.char SignedBit.negOne * RegularExpression.char SignedBit.zero).matches') ↔
      y = [.zero] ∨ y = [.posOne, .zero] ∨ y = [.negOne, .zero] := by
  simp only [RegularExpression.matches'_add, RegularExpression.matches'_mul,
    RegularExpression.matches'_char, Language.mem_add, Language.mem_mul]
  constructor
  · rintro ((h0 | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩)
    · exact Or.inl h0
    · rw [show a = [.posOne] from ha, show b = [.zero] from hb]
      exact Or.inr (Or.inl rfl)
    · rw [show a = [.negOne] from ha, show b = [.zero] from hb]
      exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨[.posOne], rfl, [.zero], rfl, rfl⟩)
    · exact Or.inr ⟨[.negOne], rfl, [.zero], rfl, rfl⟩

private theorem mem_nafSuffix_iff (v : List SignedBit) :
    v ∈ ((RegularExpression.char SignedBit.posOne +
      RegularExpression.char SignedBit.negOne + 1).matches') ↔
      v = [.posOne] ∨ v = [.negOne] ∨ v = [] := by
  simp only [RegularExpression.matches'_add, RegularExpression.matches'_char,
    RegularExpression.matches'_epsilon, Language.mem_add, Language.mem_one, or_assoc]
  rfl

/-- Section 2.1 theorem: `nafRegex` matches exactly the Non-Adjacent Form words over
`{-1, 0, 1}`. -/
theorem matches_nafRegex_iff_isNAFWord (w : List SignedBit) :
    w ∈ nafRegex.matches' ↔ IsNAFWord w := by
  unfold nafRegex
  simp only [RegularExpression.matches'_mul, RegularExpression.matches'_star,
    Language.mem_mul, Language.mem_kstar]
  constructor
  · rintro ⟨u, ⟨L, rfl, hL⟩, v, hv, rfl⟩
    rw [mem_nafSuffix_iff] at hv
    have hv_naf : IsNAFWord v := by
      rcases hv with rfl | rfl | rfl
      · exact isNAFWord_singleton .posOne
      · exact isNAFWord_singleton .negOne
      · exact isNAFWord_nil
    induction L with
    | nil =>
      simpa using hv_naf
    | cons blk rest ih =>
      rw [List.flatten_cons, List.append_assoc]
      have hblk := (mem_nafBlock_iff blk).mp (hL blk List.mem_cons_self)
      have hrest := ih (fun y hy => hL y (List.mem_cons_of_mem blk hy))
      exact isNAFWord_prepend_block hblk hrest
  · intro hnaf
    suffices ∀ n : ℕ, ∀ x : List SignedBit, x.length = n → IsNAFWord x →
        ∃ a : List SignedBit,
          (∃ L : List (List SignedBit), a = L.flatten ∧
            ∀ y ∈ L, y = [.zero] ∨ y = [.posOne, .zero] ∨ y = [.negOne, .zero]) ∧
          ∃ b : List SignedBit, (b = [.posOne] ∨ b = [.negOne] ∨ b = []) ∧ a ++ b = x by
      obtain ⟨a, ⟨L, ha, hL⟩, b, hb, hab⟩ := this w.length w rfl hnaf
      refine ⟨a, ⟨L, ha, fun y hy => (mem_nafBlock_iff y).mpr (hL y hy)⟩,
        b, (mem_nafSuffix_iff b).mpr hb, hab⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hlen hx
      cases x with
      | nil =>
        refine ⟨[], ⟨[], rfl, by simp⟩, [], Or.inr (Or.inr rfl), rfl⟩
      | cons d₁ tail =>
        cases tail with
        | nil =>
          cases d₁ with
          | zero =>
            refine ⟨[.zero], ⟨[[.zero]], rfl, by simp⟩, [], Or.inr (Or.inr rfl), rfl⟩
          | posOne =>
            refine ⟨[], ⟨[], rfl, by simp⟩, [.posOne], Or.inl rfl, rfl⟩
          | negOne =>
            refine ⟨[], ⟨[], rfl, by simp⟩, [.negOne], Or.inr (Or.inl rfl), rfl⟩
        | cons d₂ ds =>
          have hpair := isNAFWord_cons_cons.mp hx
          cases d₁ with
          | zero =>
            have hlt : (d₂ :: ds).length < n := by
              rw [← hlen]
              simp
            obtain ⟨a, ⟨L, rfl, hL⟩, b, hb, hab⟩ := ih _ hlt (d₂ :: ds) rfl hpair.2
            refine ⟨[.zero] ++ L.flatten, ⟨[.zero] :: L, rfl, ?_⟩, b, hb, ?_⟩
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact Or.inl rfl
              · exact hL y hy'
            · simp [hab]
          | posOne =>
            rcases hpair.1 with h1 | rfl
            · cases h1
            · have hds_naf : IsNAFWord ds := by
                cases ds with
                | nil => exact isNAFWord_nil
                | cons d₃ rest => exact (isNAFWord_cons_cons.mp hpair.2).2
              have hlt : ds.length < n := by
                rw [← hlen]
                simp only [List.length_cons]
                omega
              obtain ⟨a, ⟨L, rfl, hL⟩, b, hb, hab⟩ := ih _ hlt ds rfl hds_naf
              refine ⟨[.posOne, .zero] ++ L.flatten, ⟨[.posOne, .zero] :: L, rfl, ?_⟩,
                b, hb, ?_⟩
              · intro y hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact Or.inr (Or.inl rfl)
                · exact hL y hy'
              · simp [hab]
          | negOne =>
            rcases hpair.1 with h1 | rfl
            · cases h1
            · have hds_naf : IsNAFWord ds := by
                cases ds with
                | nil => exact isNAFWord_nil
                | cons d₃ rest => exact (isNAFWord_cons_cons.mp hpair.2).2
              have hlt : ds.length < n := by
                rw [← hlen]
                simp only [List.length_cons]
                omega
              obtain ⟨a, ⟨L, rfl, hL⟩, b, hb, hab⟩ := ih _ hlt ds rfl hds_naf
              refine ⟨[.negOne, .zero] ++ L.flatten, ⟨[.negOne, .zero] :: L, rfl, ?_⟩,
                b, hb, ?_⟩
              · intro y hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact Or.inr (Or.inr rfl)
                · exact hL y hy'
              · simp [hab]

/-- Complete 3-state DFA `NAF_language` of Figure 3A (Section 2.1): states `{0, 1, 2}` where
`2` is the absorbing sink state. -/
def nafCompleteDFA : DFA SignedBit (Fin 3) where
  step q a :=
    match q.val, a with
    | 0, .zero => 0
    | 0, .posOne => 1
    | 0, .negOne => 1
    | 1, .zero => 0
    | 1, .posOne => 2
    | 1, .negOne => 2
    | _, _ => 2
  start := 0
  accept := {0, 1}

@[simp]
theorem nafCompleteDFA_evalFrom_two (w : List SignedBit) :
    nafCompleteDFA.evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    cases a
    · exact ih
    · exact ih
    · exact ih

theorem nafCompleteDFA_acceptsFrom_zero_and_one :
    ∀ w : List SignedBit,
      (w ∈ nafCompleteDFA.acceptsFrom 0 ↔ IsNAFWord w) ∧
      (w ∈ nafCompleteDFA.acceptsFrom 1 ↔ IsNAFWord (.posOne :: w)) := by
  intro w
  induction w with
  | nil =>
    simp [DFA.mem_acceptsFrom, nafCompleteDFA]
  | cons a as ih =>
    cases a with
    | zero =>
      have h0 : (SignedBit.zero :: as ∈ nafCompleteDFA.acceptsFrom 0) ↔
          as ∈ nafCompleteDFA.acceptsFrom 0 := Iff.rfl
      have h1 : (SignedBit.zero :: as ∈ nafCompleteDFA.acceptsFrom 1) ↔
          as ∈ nafCompleteDFA.acceptsFrom 0 := Iff.rfl
      rw [h0, h1, ih.1]
      refine ⟨?_, ?_⟩
      · constructor
        · exact isNAFWord_zero_cons
        · intro h
          cases as with
          | nil => exact isNAFWord_nil
          | cons b bs => exact (isNAFWord_cons_cons.mp h).2
      · constructor
        · intro h
          exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, isNAFWord_zero_cons h⟩
        · intro h
          have hsub := (isNAFWord_cons_cons.mp h).2
          cases as with
          | nil => exact isNAFWord_nil
          | cons b bs => exact (isNAFWord_cons_cons.mp hsub).2
    | posOne =>
      have h0 : (SignedBit.posOne :: as ∈ nafCompleteDFA.acceptsFrom 0) ↔
          as ∈ nafCompleteDFA.acceptsFrom 1 := Iff.rfl
      have h1 : SignedBit.posOne :: as ∉ nafCompleteDFA.acceptsFrom 1 := by
        rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons]
        change nafCompleteDFA.evalFrom 2 as ∉ nafCompleteDFA.accept
        rw [nafCompleteDFA_evalFrom_two]
        simp [nafCompleteDFA]
      have hnot : ¬ IsNAFWord (.posOne :: .posOne :: as) := by
        rw [isNAFWord_cons_cons]
        rintro ⟨h | h, _⟩
        · cases h
        · cases h
      exact ⟨h0.trans ih.2, iff_of_false h1 hnot⟩
    | negOne =>
      have h0 : (SignedBit.negOne :: as ∈ nafCompleteDFA.acceptsFrom 0) ↔
          as ∈ nafCompleteDFA.acceptsFrom 1 := Iff.rfl
      have h1 : SignedBit.negOne :: as ∉ nafCompleteDFA.acceptsFrom 1 := by
        rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons]
        change nafCompleteDFA.evalFrom 2 as ∉ nafCompleteDFA.accept
        rw [nafCompleteDFA_evalFrom_two]
        simp [nafCompleteDFA]
      have hneg_eq_pos : IsNAFWord (.negOne :: as) ↔ IsNAFWord (.posOne :: as) := by
        cases as with
        | nil => simp
        | cons b bs =>
          rw [isNAFWord_cons_cons, isNAFWord_cons_cons]
          simp
      have hnot : ¬ IsNAFWord (.posOne :: .negOne :: as) := by
        rw [isNAFWord_cons_cons]
        rintro ⟨h | h, _⟩
        · cases h
        · cases h
      exact ⟨(h0.trans ih.2).trans hneg_eq_pos.symm, iff_of_false h1 hnot⟩

/-- `nafCompleteDFA` accepts precisely `nafLanguage`. -/
@[simp]
theorem accepts_nafCompleteDFA :
    nafCompleteDFA.accepts = nafLanguage := by
  ext w
  exact (nafCompleteDFA_acceptsFrom_zero_and_one w).1

/-- Equivalence between `nafCompleteDFA` and the regular expression `nafRegex` (Section 2.1). -/
theorem accepts_nafCompleteDFA_eq_nafRegex :
    nafCompleteDFA.accepts = nafRegex.matches' := by
  ext w
  rw [accepts_nafCompleteDFA, mem_nafLanguage_iff, matches_nafRegex_iff_isNAFWord]

/-- Section 2.1 test cases: `[0, -1, 0, 0, 1]` is accepted (`True`) and `[0, 1, 1, 1]` is
rejected (`False`). -/
theorem nafCompleteDFA_section21_examples :
    naf14 ∈ nafCompleteDFA.accepts ∧
      binary14.map SignedBit.ofBitDigit ∉ nafCompleteDFA.accepts := by
  rw [accepts_nafCompleteDFA, mem_nafLanguage_iff, mem_nafLanguage_iff]
  exact ⟨by decide, by decide⟩

/-- A complete `DFA α σ` is minimal when every state is reachable from `start` and distinct
states have distinct residual languages (`acceptsFrom`). -/
def IsMinimalDFA {α σ : Type*} (M : DFA α σ) : Prop :=
  Function.Surjective M.eval ∧ Function.Injective M.acceptsFrom

/-- Myhill–Nerode minimality theorem: any complete finite `DFA` recognizing the same language
as a minimal `DFA` has at least as many states. -/
theorem card_le_of_isMinimalDFA {α σ τ : Type*} [Fintype σ] [Fintype τ]
    {M : DFA α σ} {M' : DFA α τ} (hM : IsMinimalDFA M) (heq : M'.accepts = M.accepts) :
    Fintype.card σ ≤ Fintype.card τ := by
  classical
  let φ : σ → τ := fun s => M'.eval (Classical.choose (hM.1 s))
  have hcomp : ∀ s : σ, M'.acceptsFrom (φ s) = M.acceptsFrom s := by
    intro s
    dsimp [φ]
    rw [← Language.leftQuotient_accepts_apply M', heq,
      Language.leftQuotient_accepts_apply M, Classical.choose_spec (hM.1 s)]
  have hφ : Function.Injective φ := by
    intro s₁ s₂ hs
    apply hM.2
    rw [← hcomp s₁, ← hcomp s₂, hs]
  exact Fintype.card_le_of_injective φ hφ

/-- `nafCompleteDFA` is minimal (3 states, matching Section 2.1). -/
theorem isMinimalDFA_nafCompleteDFA : IsMinimalDFA nafCompleteDFA := by
  refine ⟨?_, ?_⟩
  · intro q
    fin_cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[.posOne], rfl⟩
    · exact ⟨[.posOne, .posOne], rfl⟩
  · intro q₁ q₂ hq
    have hsep01 : nafCompleteDFA.acceptsFrom 0 ≠ nafCompleteDFA.acceptsFrom 1 := by
      intro heq
      have hmem := Language.ext_iff.mp heq [.posOne]
      have h0 : [.posOne] ∈ nafCompleteDFA.acceptsFrom 0 := by
        simp [DFA.mem_acceptsFrom, nafCompleteDFA]
      have h1 : [.posOne] ∉ nafCompleteDFA.acceptsFrom 1 := by
        simp [DFA.mem_acceptsFrom, nafCompleteDFA]
      exact h1 (hmem.mp h0)
    have hsep02 : nafCompleteDFA.acceptsFrom 0 ≠ nafCompleteDFA.acceptsFrom 2 := by
      intro heq
      have hmem := Language.ext_iff.mp heq []
      have h0 : [] ∈ nafCompleteDFA.acceptsFrom 0 := by
        simp [DFA.mem_acceptsFrom, nafCompleteDFA]
      have h2 : [] ∉ nafCompleteDFA.acceptsFrom 2 := by
        simp [DFA.mem_acceptsFrom, nafCompleteDFA]
      exact h2 (hmem.mp h0)
    have hsep12 : nafCompleteDFA.acceptsFrom 1 ≠ nafCompleteDFA.acceptsFrom 2 := by
      intro heq
      have hmem := Language.ext_iff.mp heq []
      have h1 : [] ∈ nafCompleteDFA.acceptsFrom 1 := by
        simp [DFA.mem_acceptsFrom, nafCompleteDFA]
      have h2 : [] ∉ nafCompleteDFA.acceptsFrom 2 := by
        simp [DFA.mem_acceptsFrom, nafCompleteDFA]
      exact h2 (hmem.mp h1)
    fin_cases q₁
    · fin_cases q₂
      · rfl
      · exact absurd hq hsep01
      · exact absurd hq hsep02
    · fin_cases q₂
      · exact absurd hq.symm hsep01
      · rfl
      · exact absurd hq hsep12
    · fin_cases q₂
      · exact absurd hq.symm hsep02
      · exact absurd hq.symm hsep12
      · rfl

/-- A state `q` of a `DFA` is coaccessible if some word leads from `q` to an accepting state. -/
def IsCoaccessibleState {α σ : Type*} (M : DFA α σ) (q : σ) : Prop :=
  ∃ w : List α, M.evalFrom q w ∈ M.accept

/-- In `nafCompleteDFA`, states `0` and `1` are coaccessible while state `2` is a sink. -/
theorem isCoaccessibleState_nafCompleteDFA_iff (q : Fin 3) :
    IsCoaccessibleState nafCompleteDFA q ↔ q = 0 ∨ q = 1 := by
  rcases q with ⟨_ | _ | _ | k, hk⟩
  · change IsCoaccessibleState nafCompleteDFA 0 ↔ (0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1
    simp only [true_or, iff_true]
    exact ⟨[], by simp [nafCompleteDFA]⟩
  · change IsCoaccessibleState nafCompleteDFA 1 ↔ (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1
    simp only [or_true, iff_true]
    exact ⟨[], by simp [nafCompleteDFA]⟩
  · change IsCoaccessibleState nafCompleteDFA 2 ↔ (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1
    constructor
    · rintro ⟨w, hw⟩
      rw [nafCompleteDFA_evalFrom_two] at hw
      simp [nafCompleteDFA] at hw
    · rintro (h | h)
      · exact absurd (congrArg Fin.val h) (by decide)
      · exact absurd (congrArg Fin.val h) (by decide)
  · omega

/-- Coaccessible 2-state automaton `NAF_language_coaccessible` of Figure 3B (Section 2.1). -/
def nafCoaccessibleDFA : PartialDFA SignedBit (Fin 2) where
  step q a :=
    if q = 0 then
      match a with
      | .zero => some 0
      | .posOne => some 1
      | .negOne => some 1
    else
      match a with
      | .zero => some 0
      | _ => none
  start := 0
  accept := Set.univ

theorem accepts_nafCoaccessibleDFA :
    nafCoaccessibleDFA.accepts = nafCompleteDFA.accepts := by
  have hchar : ∀ x : List SignedBit,
      ((∃ q, nafCoaccessibleDFA.evalFrom 0 x = some q) ↔ IsNAFWord x) ∧
      ((∃ q, nafCoaccessibleDFA.evalFrom 1 x = some q) ↔ IsNAFWord (.posOne :: x)) := by
    intro x
    induction x with
    | nil =>
      simp [PartialDFA.evalFrom]
    | cons a as ih =>
      cases a with
      | zero =>
        have hstep0 : nafCoaccessibleDFA.evalFrom 0 (.zero :: as) =
            nafCoaccessibleDFA.evalFrom 0 as := rfl
        have hstep1 : nafCoaccessibleDFA.evalFrom 1 (.zero :: as) =
            nafCoaccessibleDFA.evalFrom 0 as := rfl
        rw [hstep0, hstep1, ih.1]
        refine ⟨?_, ?_⟩
        · constructor
          · exact isNAFWord_zero_cons
          · intro h
            cases as with
            | nil => exact isNAFWord_nil
            | cons b bs => exact (isNAFWord_cons_cons.mp h).2
        · constructor
          · intro h
            exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, isNAFWord_zero_cons h⟩
          · intro h
            have hsub := (isNAFWord_cons_cons.mp h).2
            cases as with
            | nil => exact isNAFWord_nil
            | cons b bs => exact (isNAFWord_cons_cons.mp hsub).2
      | posOne =>
        have hstep0 : nafCoaccessibleDFA.evalFrom 0 (.posOne :: as) =
            nafCoaccessibleDFA.evalFrom 1 as := rfl
        have hstep1 : nafCoaccessibleDFA.evalFrom 1 (.posOne :: as) = none := rfl
        have hnot : ¬ IsNAFWord (.posOne :: .posOne :: as) := by
          rw [isNAFWord_cons_cons]
          rintro ⟨h | h, _⟩
          · cases h
          · cases h
        rw [hstep0, hstep1]
        refine ⟨ih.2, ?_⟩
        constructor
        · rintro ⟨q, hq⟩
          cases hq
        · intro h
          exact absurd h hnot
      | negOne =>
        have hstep0 : nafCoaccessibleDFA.evalFrom 0 (.negOne :: as) =
            nafCoaccessibleDFA.evalFrom 1 as := rfl
        have hstep1 : nafCoaccessibleDFA.evalFrom 1 (.negOne :: as) = none := rfl
        have hneg_eq_pos : IsNAFWord (.negOne :: as) ↔ IsNAFWord (.posOne :: as) := by
          cases as with
          | nil => simp
          | cons b bs =>
            rw [isNAFWord_cons_cons, isNAFWord_cons_cons]
            simp
        have hnot : ¬ IsNAFWord (.posOne :: .negOne :: as) := by
          rw [isNAFWord_cons_cons]
          rintro ⟨h | h, _⟩
          · cases h
          · cases h
        rw [hstep0, hstep1]
        refine ⟨ih.2.trans hneg_eq_pos.symm, ?_⟩
        constructor
        · rintro ⟨q, hq⟩
          cases hq
        · intro h
          exact absurd h hnot
  rw [accepts_nafCompleteDFA]
  ext w
  change (∃ q ∈ (Set.univ : Set (Fin 2)), nafCoaccessibleDFA.evalFrom 0 w = some q) ↔
    IsNAFWord w
  simp only [Set.mem_univ, true_and]
  exact (hchar w).1

/-! ### Section 2.2: Subword NFAs, complement, intersection, determinization, and De Morgan -/

/-- Complement of a complete `DFA` (accepting rejected words). -/
def dfaCompl {α : Type*} {σ : Type*} (M : DFA α σ) : DFA α σ where
  step := M.step
  start := M.start
  accept := M.acceptᶜ

@[simp]
theorem evalFrom_dfaCompl {α : Type*} {σ : Type*} (M : DFA α σ) (q : σ) (w : List α) :
    (dfaCompl M).evalFrom q w = M.evalFrom q w := rfl

@[simp]
theorem accepts_dfaCompl {α : Type*} {σ : Type*} (M : DFA α σ) :
    (dfaCompl M).accepts = M.acceptsᶜ := by
  ext w
  rfl

/-- Product `DFA` accepting the intersection `M₁.accepts ⊓ M₂.accepts` (`&` in Section 2.2). -/
def dfaInter {α : Type*} {σ₁ : Type*} {σ₂ : Type*}
    (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) : DFA α (σ₁ × σ₂) where
  step p a := (M₁.step p.1 a, M₂.step p.2 a)
  start := (M₁.start, M₂.start)
  accept := {p | p.1 ∈ M₁.accept ∧ p.2 ∈ M₂.accept}

@[simp]
theorem evalFrom_dfaInter {α : Type*} {σ₁ : Type*} {σ₂ : Type*}
    (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) (p : σ₁ × σ₂) (w : List α) :
    (dfaInter M₁ M₂).evalFrom p w = (M₁.evalFrom p.1 w, M₂.evalFrom p.2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a _ ih => exact ih (M₁.step p.1 a, M₂.step p.2 a)

@[simp]
theorem accepts_dfaInter {α : Type*} {σ₁ : Type*} {σ₂ : Type*}
    (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) :
    (dfaInter M₁ M₂).accepts = M₁.accepts ⊓ M₂.accepts := by
  ext w
  constructor
  · intro hw
    have hw' : ((dfaInter M₁ M₂).evalFrom (M₁.start, M₂.start) w).1 ∈ M₁.accept ∧
        ((dfaInter M₁ M₂).evalFrom (M₁.start, M₂.start) w).2 ∈ M₂.accept := hw
    rw [evalFrom_dfaInter] at hw'
    exact hw'
  · intro hw
    have hw' : w ∈ M₁.accepts ∧ w ∈ M₂.accepts := hw
    change ((dfaInter M₁ M₂).evalFrom (M₁.start, M₂.start) w).1 ∈ M₁.accept ∧
      ((dfaInter M₁ M₂).evalFrom (M₁.start, M₂.start) w).2 ∈ M₂.accept
    rw [evalFrom_dfaInter]
    exact hw'

/-- Disjoint-sum `NFA` accepting the union `N₁.accepts + N₂.accepts` (`+` in Section 2.2). -/
def nfaUnion {α : Type*} {σ₁ : Type*} {σ₂ : Type*}
    (N₁ : NFA α σ₁) (N₂ : NFA α σ₂) : NFA α (σ₁ ⊕ σ₂) where
  step s a :=
    match s with
    | Sum.inl q₁ => Sum.inl '' N₁.step q₁ a
    | Sum.inr q₂ => Sum.inr '' N₂.step q₂ a
  start := (Sum.inl '' N₁.start) ∪ (Sum.inr '' N₂.start)
  accept := (Sum.inl '' N₁.accept) ∪ (Sum.inr '' N₂.accept)

theorem evalFrom_nfaUnion {α : Type*} {σ₁ : Type*} {σ₂ : Type*}
    (N₁ : NFA α σ₁) (N₂ : NFA α σ₂) (S₁ : Set σ₁) (S₂ : Set σ₂) (w : List α) :
    (nfaUnion N₁ N₂).evalFrom ((Sum.inl '' S₁) ∪ (Sum.inr '' S₂)) w =
      (Sum.inl '' N₁.evalFrom S₁ w) ∪ (Sum.inr '' N₂.evalFrom S₂ w) := by
  induction w generalizing S₁ S₂ with
  | nil => rfl
  | cons a _ ih =>
    have hstep : (nfaUnion N₁ N₂).stepSet ((Sum.inl '' S₁) ∪ (Sum.inr '' S₂)) a =
        (Sum.inl '' N₁.stepSet S₁ a) ∪ (Sum.inr '' N₂.stepSet S₂ a) := by
      ext x
      cases x with
      | inl q₁ =>
        simp only [NFA.mem_stepSet, Set.mem_union, Set.mem_image]
        constructor
        · rintro ⟨t, ⟨s₁, hs₁, rfl⟩ | ⟨s₂, _, rfl⟩, ht⟩
          · rcases ht with ⟨u₁, hu₁, hEq⟩
            injection hEq with hEq'
            subst hEq'
            exact Or.inl ⟨u₁, ⟨s₁, hs₁, hu₁⟩, rfl⟩
          · rcases ht with ⟨_, _, hEq⟩
            cases hEq
        · rintro (⟨u₁, ⟨s₁, hs₁, hu₁⟩, hEq⟩ | ⟨_, _, hEq⟩)
          · injection hEq with hEq'
            subst hEq'
            exact ⟨Sum.inl s₁, Or.inl ⟨s₁, hs₁, rfl⟩, ⟨u₁, hu₁, rfl⟩⟩
          · cases hEq
      | inr q₂ =>
        simp only [NFA.mem_stepSet, Set.mem_union, Set.mem_image]
        constructor
        · rintro ⟨t, ⟨_, _, rfl⟩ | ⟨s₂, hs₂, rfl⟩, ht⟩
          · rcases ht with ⟨_, _, hEq⟩
            cases hEq
          · rcases ht with ⟨u₂, hu₂, hEq⟩
            injection hEq with hEq'
            subst hEq'
            exact Or.inr ⟨u₂, ⟨s₂, hs₂, hu₂⟩, rfl⟩
        · rintro (⟨_, _, hEq⟩ | ⟨u₂, ⟨s₂, hs₂, hu₂⟩, hEq⟩)
          · cases hEq
          · injection hEq with hEq'
            subst hEq'
            exact ⟨Sum.inr s₂, Or.inr ⟨s₂, hs₂, rfl⟩, ⟨u₂, hu₂, rfl⟩⟩
    rw [NFA.evalFrom_cons, hstep, ih]
    rfl

@[simp]
theorem accepts_nfaUnion {α : Type*} {σ₁ : Type*} {σ₂ : Type*}
    (N₁ : NFA α σ₁) (N₂ : NFA α σ₂) :
    (nfaUnion N₁ N₂).accepts = N₁.accepts + N₂.accepts := by
  ext w
  change (∃ x, x ∈ (nfaUnion N₁ N₂).accept ∧
      x ∈ (nfaUnion N₁ N₂).evalFrom ((Sum.inl '' N₁.start) ∪ (Sum.inr '' N₂.start)) w) ↔
    (∃ q₁, q₁ ∈ N₁.accept ∧ q₁ ∈ N₁.evalFrom N₁.start w) ∨
      (∃ q₂, q₂ ∈ N₂.accept ∧ q₂ ∈ N₂.evalFrom N₂.start w)
  rw [evalFrom_nfaUnion]
  constructor
  · rintro ⟨x, hx_acc, hx_ev⟩
    cases x with
    | inl q₁ =>
      simp only [nfaUnion, Set.mem_union, Set.mem_image, Sum.inl.injEq,
        reduceCtorEq, and_false, exists_false, or_false, exists_eq_right] at hx_acc hx_ev
      exact Or.inl ⟨q₁, hx_acc, hx_ev⟩
    | inr q₂ =>
      simp only [nfaUnion, Set.mem_union, Set.mem_image, Sum.inr.injEq,
        reduceCtorEq, and_false, exists_false, false_or, exists_eq_right] at hx_acc hx_ev
      exact Or.inr ⟨q₂, hx_acc, hx_ev⟩
  · rintro (⟨q₁, hq₁, hev₁⟩ | ⟨q₂, hq₂, hev₂⟩)
    · exact ⟨Sum.inl q₁, Or.inl ⟨q₁, hq₁, rfl⟩, Or.inl ⟨q₁, hev₁, rfl⟩⟩
    · exact ⟨Sum.inr q₂, Or.inr ⟨q₂, hq₂, rfl⟩, Or.inr ⟨q₂, hev₂, rfl⟩⟩

/-- Nondeterministic finite automaton `ContainsWord(u)` with `u.length + 1` states recognizing
words that contain `u` as a contiguous subword (`u <:+: w`, Section 2.2). -/
def containsWordNFA {α : Type*} (u : List α) : NFA α (Fin (u.length + 1)) where
  step q a :=
    {q' | (q = 0 ∧ q' = 0) ∨
      (q = Fin.last u.length ∧ q' = Fin.last u.length) ∨
      ∃ i : Fin u.length, q = i.castSucc ∧ u[i] = a ∧ q' = i.succ}
  start := {0}
  accept := {Fin.last u.length}

private theorem containsWordNFA_zero_mem_evalFrom {α : Type*} (u : List α)
    {S : Set (Fin (u.length + 1))} (h0 : (0 : Fin (u.length + 1)) ∈ S) (w : List α) :
    (0 : Fin (u.length + 1)) ∈ (containsWordNFA u).evalFrom S w := by
  induction w generalizing S with
  | nil => exact h0
  | cons a as ih =>
    apply ih
    rw [NFA.mem_stepSet]
    exact ⟨0, h0, Or.inl ⟨rfl, rfl⟩⟩

private theorem containsWordNFA_last_mem_evalFrom {α : Type*} (u : List α)
    {S : Set (Fin (u.length + 1))} (hlast : Fin.last u.length ∈ S) (w : List α) :
    Fin.last u.length ∈ (containsWordNFA u).evalFrom S w := by
  induction w generalizing S with
  | nil => exact hlast
  | cons a as ih =>
    apply ih
    rw [NFA.mem_stepSet]
    exact ⟨Fin.last u.length, hlast, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private theorem containsWordNFA_path_take {α : Type*} (u : List α) :
    ∀ (k : ℕ) (hk : k ≤ u.length) {S : Set (Fin (u.length + 1))},
      (0 : Fin (u.length + 1)) ∈ S →
      (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (u.length + 1)) ∈
        (containsWordNFA u).evalFrom S (u.take k) := by
  intro k
  induction k with
  | zero =>
    intro _ S h0
    exact h0
  | succ k ih =>
    intro hk S h0
    have hk_lt : k < u.length := Nat.lt_of_succ_le hk
    rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
      NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    refine ⟨⟨k, Nat.lt_succ_of_lt hk_lt⟩, ih (Nat.le_of_lt hk_lt) h0, ?_⟩
    exact Or.inr (Or.inr ⟨⟨k, hk_lt⟩, rfl, rfl, rfl⟩)

private theorem containsWordNFA_inv {α : Type*} (u : List α) (w : List α) :
    ∀ q ∈ (containsWordNFA u).evalFrom {0} w,
      (q = Fin.last u.length → u <:+: w) ∧
      (∀ i : Fin u.length, q = i.castSucc → ∃ p, p ++ u.take i.val = w) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro q hq
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨?_, ?_⟩
    · intro hlast
      have hlen : u.length = 0 := by
        have hv := congrArg Fin.val hlast
        simpa using hv.symm
      rw [List.length_eq_zero_iff.mp hlen]
    · intro i hi
      have hv : (0 : ℕ) = i.val := congrArg Fin.val hi
      exact ⟨[], by simp [← hv]⟩
  | append_singleton p a ih =>
    intro q hq
    rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet] at hq
    rcases hq with ⟨qPrev, hprev, hstep⟩
    have hprev_inv := ih qPrev hprev
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
    · refine ⟨?_, ?_⟩
      · intro hlast
        have hlen : u.length = 0 := by
          have hv := congrArg Fin.val hlast
          simpa using hv.symm
        rw [List.length_eq_zero_iff.mp hlen]
        exact ⟨p ++ [a], [], by simp⟩
      · intro j hj
        have hv : (0 : ℕ) = j.val := congrArg Fin.val hj
        exact ⟨p ++ [a], by simp [← hv]⟩
    · refine ⟨?_, ?_⟩
      · intro _
        rcases hprev_inv.1 rfl with ⟨s, t, hst⟩
        refine ⟨s, t ++ [a], ?_⟩
        rw [← List.append_assoc, hst]
      · intro j hj
        exfalso
        have hv := congrArg Fin.val hj
        exact Nat.ne_of_gt j.isLt hv
    · obtain ⟨pref, hpref⟩ := hprev_inv.2 i rfl
      refine ⟨?_, ?_⟩
      · intro hlast
        have hi_eq : i.val + 1 = u.length := congrArg Fin.val hlast
        refine ⟨pref, [], ?_⟩
        have htake : u.take i.val ++ [u[i]] = u := by
          have ht := List.take_add_one (l := u) (i := i.val)
          rw [List.getElem?_eq_getElem i.isLt, Option.toList_some, hi_eq,
            List.take_length] at ht
          exact ht.symm
        rw [List.append_nil]
        calc
          pref ++ u = pref ++ (u.take i.val ++ [u[i]]) := by rw [htake]
          _ = (pref ++ u.take i.val) ++ [u[i]] := (List.append_assoc _ _ _).symm
          _ = p ++ [u[i]] := by rw [hpref]
      · intro j hj
        have hj_val : i.val + 1 = j.val := congrArg Fin.val hj
        refine ⟨pref, ?_⟩
        rw [← hj_val, List.take_add_one, List.getElem?_eq_getElem i.isLt,
          Option.toList_some, ← List.append_assoc, hpref, Fin.getElem_fin]

/-- `containsWordNFA u` accepts precisely the language `{w | u <:+: w}` of words containing `u`
as a contiguous subword. -/
@[simp]
theorem accepts_containsWordNFA {α : Type*} (u : List α) :
    (containsWordNFA u).accepts = ({w : List α | u <:+: w} : Language α) := by
  ext w
  change (∃ q ∈ (containsWordNFA u).accept, q ∈ (containsWordNFA u).evalFrom {0} w) ↔
    u <:+: w
  constructor
  · rintro ⟨q, hq_acc, hq_ev⟩
    have hq_last : q = Fin.last u.length := hq_acc
    exact (containsWordNFA_inv u w q hq_ev).1 hq_last
  · rintro ⟨s, t, rfl⟩
    refine ⟨Fin.last u.length, rfl, ?_⟩
    rw [NFA.evalFrom_append, NFA.evalFrom_append]
    apply containsWordNFA_last_mem_evalFrom
    have h0 : (0 : Fin (u.length + 1)) ∈ (containsWordNFA u).evalFrom {0} s :=
      containsWordNFA_zero_mem_evalFrom u (Set.mem_singleton 0) s
    have htake := containsWordNFA_path_take u u.length le_rfl h0
    rwa [List.take_length] at htake

/-- Characterization of `IsNAFWord` by forbidding the four adjacent-nonzero blocks
`[1, 1]`, `[1, -1]`, `[-1, 1]`, and `[-1, -1]` (Section 2.2). -/
theorem isNAFWord_iff_not_infix_forbidden (w : List SignedBit) :
    IsNAFWord w ↔
      ¬ [.posOne, .posOne] <:+: w ∧
      ¬ [.posOne, .negOne] <:+: w ∧
      ¬ [.negOne, .posOne] <:+: w ∧
      ¬ [.negOne, .negOne] <:+: w := by
  induction w with
  | nil =>
    simp
  | cons d₁ tail ih =>
    cases tail with
    | nil =>
      have hlen2 : ∀ a b : SignedBit, ¬ [a, b] <:+: [d₁] := by
        rintro a b ⟨s, t, hst⟩
        have hl := congrArg List.length hst
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        omega
      exact ⟨fun _ => ⟨hlen2 _ _, hlen2 _ _, hlen2 _ _, hlen2 _ _⟩,
        fun _ => isNAFWord_singleton d₁⟩
    | cons d₂ ds =>
      rw [isNAFWord_cons_cons, ih]
      have hinfix : ∀ a b : SignedBit,
          ([a, b] <:+: d₁ :: d₂ :: ds) ↔ (d₁ = a ∧ d₂ = b) ∨ [a, b] <:+: d₂ :: ds := by
        intro a b
        constructor
        · rintro ⟨s, t, hst⟩
          cases s with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
            exact Or.inl ⟨hst.1.symm, hst.2.1.symm⟩
          | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hst
            exact Or.inr ⟨xs, t, hst.2⟩
        · rintro (⟨rfl, rfl⟩ | ⟨s, t, hst⟩)
          · exact ⟨[], ds, rfl⟩
          · exact ⟨d₁ :: s, t, by simp [hst]⟩
      rw [hinfix, hinfix, hinfix, hinfix]
      cases d₁
      · cases d₂
        · tauto
        · tauto
        · tauto
      · cases d₂
        · tauto
        · tauto
        · tauto
      · cases d₂
        · tauto
        · tauto
        · tauto

/-- Second construction `NAF_language2` (Section 2.2): intersection of complements of the four
forbidden-subword automata. -/
def nafLanguage2DFA : DFA SignedBit
    (((Set (Fin 3) × Set (Fin 3)) × Set (Fin 3)) × Set (Fin 3)) :=
  dfaInter
    (dfaInter
      (dfaInter
        (dfaCompl (containsWordNFA [SignedBit.posOne, SignedBit.posOne]).toDFA)
        (dfaCompl (containsWordNFA [SignedBit.posOne, SignedBit.negOne]).toDFA))
      (dfaCompl (containsWordNFA [SignedBit.negOne, SignedBit.posOne]).toDFA))
    (dfaCompl (containsWordNFA [SignedBit.negOne, SignedBit.negOne]).toDFA)

/-- Third construction `NAF_language3` (Section 2.2): De Morgan complement of the determinized
(`NFA.toDFA`) union of the four forbidden-subword NFAs. -/
def nafLanguage3DFA : DFA SignedBit
    (Set (((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 3)) :=
  dfaCompl
    (nfaUnion
      (nfaUnion
        (nfaUnion
          (containsWordNFA [SignedBit.posOne, SignedBit.posOne])
          (containsWordNFA [SignedBit.posOne, SignedBit.negOne]))
        (containsWordNFA [SignedBit.negOne, SignedBit.posOne]))
      (containsWordNFA [SignedBit.negOne, SignedBit.negOne])).toDFA

/-- Equivalence check `NAF_language2.is_equivalent(NAF_language) == True` (Section 2.2). -/
theorem accepts_nafLanguage2DFA_eq :
    nafLanguage2DFA.accepts = nafCompleteDFA.accepts := by
  unfold nafLanguage2DFA
  rw [accepts_dfaInter, accepts_dfaInter, accepts_dfaInter,
    accepts_dfaCompl, accepts_dfaCompl, accepts_dfaCompl, accepts_dfaCompl,
    NFA.toDFA_correct, NFA.toDFA_correct, NFA.toDFA_correct, NFA.toDFA_correct,
    accepts_containsWordNFA, accepts_containsWordNFA, accepts_containsWordNFA,
    accepts_containsWordNFA, accepts_nafCompleteDFA]
  ext w
  change ((¬ [SignedBit.posOne, SignedBit.posOne] <:+: w ∧
      ¬ [SignedBit.posOne, SignedBit.negOne] <:+: w) ∧
      ¬ [SignedBit.negOne, SignedBit.posOne] <:+: w) ∧
      ¬ [SignedBit.negOne, SignedBit.negOne] <:+: w ↔ IsNAFWord w
  rw [isNAFWord_iff_not_infix_forbidden]
  tauto

/-- Equivalence check `NAF_language3.is_equivalent(NAF_language) == True` (Section 2.2). -/
theorem accepts_nafLanguage3DFA_eq :
    nafLanguage3DFA.accepts = nafCompleteDFA.accepts := by
  unfold nafLanguage3DFA
  rw [accepts_dfaCompl, NFA.toDFA_correct, accepts_nfaUnion, accepts_nfaUnion,
    accepts_nfaUnion, accepts_containsWordNFA, accepts_containsWordNFA,
    accepts_containsWordNFA, accepts_containsWordNFA, accepts_nafCompleteDFA]
  ext w
  change ¬ ((([SignedBit.posOne, SignedBit.posOne] <:+: w ∨
      [SignedBit.posOne, SignedBit.negOne] <:+: w) ∨
      [SignedBit.negOne, SignedBit.posOne] <:+: w) ∨
      [SignedBit.negOne, SignedBit.negOne] <:+: w) ↔ IsNAFWord w
  rw [isNAFWord_iff_not_infix_forbidden]
  tauto

/-! ### Powerset determinization exponential blowup theorem (Section 2.2) -/

/-- Powerset determinization `NFA.toDFA` of an `m`-state NFA has `2^m` subset states. -/
theorem card_states_toDFA_eq_two_pow (m : ℕ) :
    Fintype.card (Set (Fin m)) = 2 ^ m := by
  rw [Fintype.card_set, Fintype.card_fin]

/-- Classic `(m + 1)`-state NFA over `{0, 1}` recognizing words whose `(m)`-th symbol from the
end is `1`, witnessing that determinization increases state count exponentially from `m + 1`
to at least `2^m` (Section 2.2). -/
def nthFromEndNFA (m : ℕ) : NFA BitDigit (Fin (m + 1)) where
  step q b :=
    {q' | (q = 0 ∧ q' = 0) ∨
      (q = 0 ∧ b = .one ∧ m > 0 ∧ q'.val = 1) ∨
      (0 < q.val ∧ q.val < m ∧ q'.val = q.val + 1)}
  start := {0}
  accept := {Fin.last m}

private theorem nthFromEndNFA_evalFrom_ofFn (m : ℕ) (hm : 0 < m) (f : Fin m → BitDigit) :
    ∀ k : ℕ, (hk : k ≤ m) →
      ∀ j : Fin (m + 1), j.val ≤ k →
        (j ∈ (nthFromEndNFA m).evalFrom {0} ((List.ofFn f).take k) ↔
          j = 0 ∨ ∃ _ : 0 < j.val,
            f ⟨k - j.val, by omega⟩ = .one) := by
  intro k
  induction k with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by
      apply Fin.ext
      simp only [Fin.val_zero]
      omega
    subst hj0
    simp
  | succ k ih =>
    intro hk j hj
    have hk_lt : k < m := Nat.lt_of_succ_le hk
    have htake : (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk_lt⟩] := by
      rw [List.take_add_one]
      simp [hk_lt]
    rw [htake, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [true_or, iff_true]
      refine ⟨0, ?_, Or.inl ⟨rfl, rfl⟩⟩
      exact (ih (Nat.le_of_lt hk_lt) 0 (Nat.zero_le k)).mpr (Or.inl rfl)
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => hj0 (Fin.ext hv))
      simp only [hj0, false_or]
      by_cases hj1 : j.val = 1
      · constructor
        · rintro ⟨q, _, ⟨_, h2⟩ | ⟨_, hb, _, _⟩ | ⟨_, _, hqv⟩⟩
          · exact absurd h2 hj0
          · refine ⟨hj_pos, ?_⟩
            have hidx : (⟨k + 1 - j.val, by omega⟩ : Fin m) = ⟨k, hk_lt⟩ := by
              apply Fin.ext
              simp only
              omega
            rwa [hidx]
          · omega
        · rintro ⟨_, hf⟩
          refine ⟨0, (ih (Nat.le_of_lt hk_lt) 0 (Nat.zero_le k)).mpr (Or.inl rfl), ?_⟩
          refine Or.inr (Or.inl ⟨rfl, ?_, hm, hj1⟩)
          have hidx : (⟨k, hk_lt⟩ : Fin m) = ⟨k + 1 - j.val, by omega⟩ := by
            apply Fin.ext
            simp only
            omega
          rwa [hidx]
      · let prev : Fin (m + 1) := ⟨j.val - 1, by omega⟩
        have hprev_le : prev.val ≤ k := by
          dsimp [prev]
          omega
        have hprev_iff := ih (Nat.le_of_lt hk_lt) prev hprev_le
        constructor
        · rintro ⟨q, hq_mem, ⟨_, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, hqv⟩⟩
          · exact absurd h2 hj0
          · omega
          · have hq_eq : q = prev := by
              ext
              dsimp [prev]
              omega
            subst hq_eq
            rcases hprev_iff.mp hq_mem with hprev0 | ⟨_, hf⟩
            · have hv : prev.val = 0 := congrArg Fin.val hprev0
              dsimp [prev] at hv
              omega
            · refine ⟨hj_pos, ?_⟩
              have hidx : (⟨k + 1 - j.val, by omega⟩ : Fin m) =
                  ⟨k - prev.val, by omega⟩ := by
                ext
                dsimp [prev]
                omega
              rwa [hidx]
        · rintro ⟨_, hf⟩
          refine ⟨prev, hprev_iff.mpr ?_, Or.inr (Or.inr ⟨by dsimp [prev]; omega,
            by dsimp [prev]; omega, by dsimp [prev]; omega⟩)⟩
          refine Or.inr ⟨by dsimp [prev]; omega, ?_⟩
          have hidx : (⟨k - prev.val, by omega⟩ : Fin m) =
              ⟨k + 1 - j.val, by omega⟩ := by
            ext
            dsimp [prev]
            omega
          rwa [hidx]

/-- Every finite complete `DFA` recognizing `(nthFromEndNFA m).accepts` (for `m ≥ 1`) requires
at least `2^m` states, demonstrating the exponential state blowup of determinization
(Section 2.2). -/
theorem card_dfa_ge_two_pow_of_accepts_nthFromEndNFA {m : ℕ} (hm : 0 < m)
    {τ : Type*} [Fintype τ] (D : DFA BitDigit τ)
    (hD : D.accepts = (nthFromEndNFA m).accepts) :
    2 ^ m ≤ Fintype.card τ := by
  have hinj : Function.Injective (fun f : Fin m → BitDigit => D.eval (List.ofFn f)) := by
    intro f₁ f₂ heval
    funext idx
    suffices (f₁ idx = .one) ↔ (f₂ idx = .one) by
      cases h1 : f₁ idx
      · cases h2 : f₂ idx
        · rfl
        · exact absurd (this.mpr h2) (by rw [h1]; decide)
      · cases h2 : f₂ idx
        · exact absurd (this.mp h1) (by rw [h2]; decide)
        · rfl
    let padLen : ℕ := idx.val
    let suffix : List BitDigit := List.replicate padLen .zero
    have hacc_eq : (List.ofFn f₁ ++ suffix ∈ D.accepts) ↔
        (List.ofFn f₂ ++ suffix ∈ D.accepts) := by
      dsimp at heval
      simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
      change (D.evalFrom (D.eval (List.ofFn f₁)) suffix ∈ D.accept) ↔
        (D.evalFrom (D.eval (List.ofFn f₂)) suffix ∈ D.accept)
      rw [heval]
    rw [hD] at hacc_eq
    have hcheck : ∀ f : Fin m → BitDigit,
        (List.ofFn f ++ suffix ∈ (nthFromEndNFA m).accepts) ↔ f idx = .one := by
      intro f
      have hpad_le : padLen < m := idx.isLt
      have hstep_pad : ∀ (t : ℕ) (ht : t ≤ padLen) (S : Set (Fin (m + 1))),
          (Fin.last m ∈ (nthFromEndNFA m).evalFrom S (List.replicate t .zero)) ↔
            (⟨m - t, by omega⟩ : Fin (m + 1)) ∈ S := by
        intro t
        induction t with
        | zero =>
          intro _ S
          simp [Fin.last]
        | succ t iht =>
          intro ht S
          rw [List.replicate_succ, NFA.evalFrom_cons,
            iht (Nat.le_of_lt (Nat.lt_of_succ_le ht)) ((nthFromEndNFA m).stepSet S .zero)]
          rw [NFA.mem_stepSet]
          constructor
          · rintro ⟨q, hq, ⟨_, h0⟩ | ⟨_, hb, _, _⟩ | ⟨_, _, hqv⟩⟩
            · have hv := congrArg Fin.val h0
              dsimp at hv
              omega
            · cases hb
            · have hq_eq : q = ⟨m - (t + 1), by omega⟩ := by
                apply Fin.ext
                simp only at hqv ⊢
                omega
              rwa [← hq_eq]
          · intro hprev
            refine ⟨⟨m - (t + 1), by omega⟩, hprev, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩
            · dsimp
              omega
            · dsimp
              omega
            · dsimp
              omega
      rw [NFA.mem_accepts]
      simp only [nthFromEndNFA, Set.mem_singleton_iff, exists_eq_left]
      change Fin.last m ∈ (nthFromEndNFA m).evalFrom {0} (List.ofFn f ++ suffix) ↔
        f idx = .one
      rw [NFA.evalFrom_append, hstep_pad padLen le_rfl]
      have hfull := nthFromEndNFA_evalFrom_ofFn m hm f m le_rfl
        ⟨m - padLen, by omega⟩ (by omega)
      rw [List.take_of_length_le (by simp)] at hfull
      rw [hfull]
      have hne0 : (⟨m - padLen, by omega⟩ : Fin (m + 1)) ≠ 0 := by
        intro h0
        have hv := congrArg Fin.val h0
        dsimp [padLen] at hv
        omega
      simp only [hne0, false_or]
      constructor
      · rintro ⟨_, hf⟩
        have hidx_eq : (⟨m - (m - padLen), by omega⟩ : Fin m) = idx := by
          ext
          dsimp [padLen]
          omega
        rwa [hidx_eq] at hf
      · intro hf
        refine ⟨by dsimp [padLen]; omega, ?_⟩
        have hidx_eq : (⟨m - (m - padLen), by omega⟩ : Fin m) = idx := by
          ext
          dsimp [padLen]
          omega
        rwa [hidx_eq]
    exact (hcheck f₁).symm.trans (hacc_eq.trans (hcheck f₂))
  calc
    2 ^ m = Fintype.card (Fin m → BitDigit) := by
      rw [Fintype.card_fun, Fintype.card_fin, BitDigit.card]
    _ ≤ Fintype.card τ := Fintype.card_le_of_injective _ hinj

/-! ### Section 2.3: Adjacency-matrix word counting and closed-form NAF count -/

/-- Transition-count adjacency matrix of a complete `DFA α σ`: entry `(p, q)` counts input
letters `a : α` sending state `p` to state `q`. -/
def dfaTransitionMatrix {α σ : Type*} [Fintype α] [DecidableEq σ] (M : DFA α σ) :
    Matrix σ σ ℕ :=
  fun p q => (Finset.univ.filter (fun a : α => M.step p a = q)).card

/-- General matrix power theorem for finite DFAs: `(dfaTransitionMatrix M ^ n) p q` equals the
number of length-`n` words over `α` carrying state `p` to state `q`. -/
theorem card_words_evalFrom_eq_matrix_pow {α σ : Type*} [Fintype α]
    [Fintype σ] [DecidableEq σ] (M : DFA α σ) (n : ℕ) (p q : σ) :
    ((Finset.univ : Finset (Fin n → α)).filter
      (fun f => M.evalFrom p (List.ofFn f) = q)).card =
      (dfaTransitionMatrix M ^ n) p q := by
  classical
  induction n generalizing p with
  | zero =>
    simp only [List.ofFn_zero, DFA.evalFrom_nil, pow_zero, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp [Finset.filter_true_of_mem]
    · simp [hpq]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hbij : ((Finset.univ : Finset (Fin (n + 1) → α)).filter
        (fun f => M.evalFrom p (List.ofFn f) = q)).card =
        ((Finset.univ : Finset (α × (Fin n → α))).filter
          (fun af => M.evalFrom (M.step p af.1) (List.ofFn af.2) = q)).card := by
      refine Finset.card_bij (fun f _ => (f 0, fun i => f i.succ)) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        rwa [List.ofFn_succ, DFA.evalFrom_cons] at hf
      · intro f₁ _ f₂ _ heq
        have h0 : f₁ 0 = f₂ 0 := congrArg Prod.fst heq
        have htail : (fun i : Fin n => f₁ i.succ) = (fun i : Fin n => f₂ i.succ) :=
          congrArg Prod.snd heq
        funext i
        exact Fin.cases h0 (fun j => congrFun htail j) i
      · rintro ⟨a, g⟩ hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨@Fin.cons n (fun _ => α) a g, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have htail_eq : (fun i : Fin n => @Fin.cons n (fun _ => α) a g i.succ) = g := by
            funext i
            exact @Fin.cons_succ n (fun _ => α) a g i
          rwa [List.ofFn_succ, @Fin.cons_zero n (fun _ => α) a g, htail_eq, DFA.evalFrom_cons]
        · ext
          · exact @Fin.cons_zero n (fun _ => α) a g
          · exact @Fin.cons_succ n (fun _ => α) a g _
    rw [hbij]
    have hpart : ((Finset.univ : Finset (α × (Fin n → α))).filter
        (fun af => M.evalFrom (M.step p af.1) (List.ofFn af.2) = q)) =
        Finset.univ.biUnion (fun r : σ =>
          (Finset.univ.filter (fun a : α => M.step p a = r)) ×ˢ
            (Finset.univ.filter (fun g : Fin n → α => M.evalFrom r (List.ofFn g) = q))) := by
      ext ⟨a, g⟩
      constructor
      · intro h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_filter]
        exact ⟨M.step p a, rfl, h⟩
      · intro h
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_filter] at h
        rcases h with ⟨r, rfl, hg⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hg
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_product, ih r]
      rfl
    · intro r₁ _ r₂ _ hne
      change Disjoint
        ((Finset.univ.filter (fun a : α => M.step p a = r₁)) ×ˢ
          (Finset.univ.filter (fun g : Fin n → α => M.evalFrom r₁ (List.ofFn g) = q)))
        ((Finset.univ.filter (fun a : α => M.step p a = r₂)) ×ˢ
          (Finset.univ.filter (fun g : Fin n → α => M.evalFrom r₂ (List.ofFn g) = q)))
      rw [Finset.disjoint_left]
      rintro ⟨a, g⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.1.symm.trans h₂.1)

/-- Number of accepted words of length `n` in a complete finite `DFA` equals the sum of
`(dfaTransitionMatrix M ^ n) M.start q` over accepting states `q`. -/
theorem card_words_length_accepts_eq_matrix_pow {α σ : Type*} [Fintype α]
    [Fintype σ] [DecidableEq σ] (M : DFA α σ) [DecidablePred (· ∈ M.accept)] (n : ℕ) :
    ((Finset.univ : Finset (Fin n → α)).filter
      (fun f => M.evalFrom M.start (List.ofFn f) ∈ M.accept)).card =
      ∑ q ∈ Finset.univ.filter (· ∈ M.accept), (dfaTransitionMatrix M ^ n) M.start q := by
  classical
  have hpart : ((Finset.univ : Finset (Fin n → α)).filter
      (fun f => M.evalFrom M.start (List.ofFn f) ∈ M.accept)) =
      (Finset.univ.filter (· ∈ M.accept)).biUnion (fun q =>
        Finset.univ.filter (fun f : Fin n → α => M.evalFrom M.start (List.ofFn f) = q)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨M.evalFrom M.start (List.ofFn f), h, rfl⟩,
      fun ⟨q, hq, heq⟩ => heq.symm ▸ hq⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    exact card_words_evalFrom_eq_matrix_pow M n M.start q
  · intro q₁ _ q₂ _ hne
    change Disjoint
      (Finset.univ.filter (fun f : Fin n → α => M.evalFrom M.start (List.ofFn f) = q₁))
      (Finset.univ.filter (fun f : Fin n → α => M.evalFrom M.start (List.ofFn f) = q₂))
    rw [Finset.disjoint_left]
    intro f h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

/-- Number of Non-Adjacent Form words of length `n` over `{-1, 0, 1}`. -/
def nafWordCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → SignedBit)).filter
    (fun f => IsNAFWord (List.ofFn f))).card

/-- Matrix representation of `nafWordCount n` via `nafCompleteDFA`. -/
theorem nafWordCount_eq_matrix_pow (n : ℕ) :
    nafWordCount n =
      (dfaTransitionMatrix nafCompleteDFA ^ n) 0 0 +
        (dfaTransitionMatrix nafCompleteDFA ^ n) 0 1 := by
  have hmem : ∀ f : Fin n → SignedBit,
      IsNAFWord (List.ofFn f) ↔
        nafCompleteDFA.evalFrom nafCompleteDFA.start (List.ofFn f) ∈ nafCompleteDFA.accept := by
    intro f
    change IsNAFWord (List.ofFn f) ↔ List.ofFn f ∈ nafCompleteDFA.accepts
    rw [accepts_nafCompleteDFA, mem_nafLanguage_iff]
  unfold nafWordCount
  let decAcc : DecidablePred (· ∈ nafCompleteDFA.accept) := fun q =>
    decidable_of_iff (q = 0 ∨ q = 1) Iff.rfl
  have hfilt : ((Finset.univ : Finset (Fin n → SignedBit)).filter
      (fun f => IsNAFWord (List.ofFn f))) =
      (@Finset.filter (Fin n → SignedBit)
        (fun f => nafCompleteDFA.evalFrom nafCompleteDFA.start (List.ofFn f) ∈
          nafCompleteDFA.accept)
        (fun f => decAcc (nafCompleteDFA.evalFrom nafCompleteDFA.start (List.ofFn f)))
        Finset.univ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem f
  rw [hfilt, @card_words_length_accepts_eq_matrix_pow SignedBit (Fin 3) _ _ _
    nafCompleteDFA decAcc n]
  have hacc : (@Finset.filter (Fin 3) (· ∈ nafCompleteDFA.accept) decAcc Finset.univ) =
      {0, 1} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rfl
  rw [hacc, Finset.sum_pair (by decide)]
  rfl

/-- Second-order linear recurrence `N(n + 2) = N(n + 1) + 2 N(n)` for `nafWordCount`. -/
theorem nafWordCount_recurrence (n : ℕ) :
    nafWordCount (n + 2) = nafWordCount (n + 1) + 2 * nafWordCount n := by
  let A := dfaTransitionMatrix nafCompleteDFA
  have hA0 : ∀ k : ℕ, (A ^ (k + 1)) 0 0 = (A ^ k) 0 0 + (A ^ k) 0 1 := by
    intro k
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    have hcol : A 0 0 = 1 ∧ A 1 0 = 1 ∧ A 2 0 = 0 := ⟨by decide, by decide, by decide⟩
    rw [hcol.1, hcol.2.1, hcol.2.2]
    omega
  have hA1 : ∀ k : ℕ, (A ^ (k + 1)) 0 1 = 2 * (A ^ k) 0 0 := by
    intro k
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    have hcol : A 0 1 = 2 ∧ A 1 1 = 0 ∧ A 2 1 = 0 := ⟨by decide, by decide, by decide⟩
    rw [hcol.1, hcol.2.1, hcol.2.2]
    omega
  rw [nafWordCount_eq_matrix_pow (n + 2), nafWordCount_eq_matrix_pow (n + 1),
    nafWordCount_eq_matrix_pow n]
  change (A ^ (n + 2)) 0 0 + (A ^ (n + 2)) 0 1 =
    ((A ^ (n + 1)) 0 0 + (A ^ (n + 1)) 0 1) + 2 * ((A ^ n) 0 0 + (A ^ n) 0 1)
  rw [hA0 (n + 1), hA1 (n + 1), hA0 n, hA1 n]

/-- **Section 2.3 Closed-Form Counting Theorem**: the number of Non-Adjacent Form words of
length `n` over `{-1, 0, 1}` is `(4 / 3) * 2^n - (1 / 3) * (-1)^n`. -/
theorem card_nafWords_length_eq_closed_form (n : ℕ) :
    (nafWordCount n : ℚ) = (4 / 3 : ℚ) * (2 : ℚ) ^ n - (1 / 3 : ℚ) * (-1 : ℚ) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · have h0 : nafWordCount 0 = 1 := by decide
      rw [h0]
      norm_num
    · have h1 : nafWordCount 1 = 3 := by decide
      rw [h1]
      norm_num
    · rw [nafWordCount_recurrence k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        ih (k + 1) (by omega), ih k (by omega)]
      ring

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness instantiating `IsMinimalDFA` and `IsCoaccessibleState` on
`nafCompleteDFA`, together with strict non-coaccessibility of its sink state `2`. -/
theorem nonvacuity_automata_minimization_and_coaccessibility :
    IsMinimalDFA nafCompleteDFA ∧
    IsCoaccessibleState nafCompleteDFA 0 ∧
    IsCoaccessibleState nafCompleteDFA 1 ∧
    ¬ IsCoaccessibleState nafCompleteDFA 2 ∧
    nafWordCount 3 = 11 := by
  refine ⟨isMinimalDFA_nafCompleteDFA, ?_, ?_, ?_, by decide⟩
  · exact (isCoaccessibleState_nafCompleteDFA_iff 0).mpr (Or.inl rfl)
  · exact (isCoaccessibleState_nafCompleteDFA_iff 1).mpr (Or.inr rfl)
  · rw [isCoaccessibleState_nafCompleteDFA_iff]
    decide

end Papers.arxiv_1404_7458
