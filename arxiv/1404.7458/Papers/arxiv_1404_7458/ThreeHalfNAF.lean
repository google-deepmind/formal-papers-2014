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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1404_7458.AutomataLanguages
public import Papers.arxiv_1404_7458.NAFTransducers

/-!
# The `3/2`–`1/2`-Non-Adjacent Form: Transducer, Recognition Automaton, and Simplification

This module formalizes Sections 4.1–4.5 of Heuberger, Krenn, and Kropf (`arXiv:1404.7458v4`):

* **Section 4.1**: Definition of the `3/2`–`1/2`-non-adjacent form over `{-2, -1, 0, 1, 2}`
  obtained by subtracting the NAF of `n / 2` from the NAF of `3n / 2`, and the explicit
  example `14 = (10101 . 0)₂ - (1001̄ . 0)₂ = (1 1̄ 1 0 2 . 0)₂`.
* **Sections 4.2 & 4.3**: Modular transducer construction `NAF3n = NAF3(Triple)`,
  `Combined_NAF_3n_n = NAF3n × NAF3`, `Minus(Combined_NAF_3n_n)`, its 9-state reachable
  realization `threeHalfNAFTransducer` (`T`, Figure 5), simulation equivalence, the `14`
  expansion `[0, 0, 2, 0, 1, -1, 1]`, and the exact base-2 value theorem
  `evalShiftedBase2 2 = evalBitDigits`.
* **Section 4.4**: Minimal 17-state complete deterministic automaton `threeHalfNAFDFA`
  (`R = T.output_projection().minimization()`), proof that `R.accepts = T.outputLanguage`,
  proof of Myhill–Nerode minimality (`17` reachable pairwise-distinguishable states), the
  7th-order linear recurrence for `N(n)`, the cyclotomic closed-form formula in any
  characteristic-zero field with `ζ^2 + ζ + 1 = 0` and over `ℂ` at `ζ = exp(2πi / 3)`, and
  the length-`≤ 5` word-count check (`∑_{i < 6} N(i) = 10`).
* **Section 4.5**: Unary Hamming-weight transducer `weightExtendedTransducer`, composition
  `rawWeightThreeHalfNAF` (`W = Weight(T)`), and Choffrut onward prefix-pushing + relabeling
  simplification `simplifiedWeightThreeHalfNAF` (`W.simplification()`).
-/

@[expose] public section

namespace Papers.arxiv_1404_7458

open scoped BigOperators Matrix

/-! ### Section 4.1: Definition Motivation and `14` Difference Example -/

/-- Section 4.1 displayed identity (lines 1343–1346):
`14 = (10101 . 0)₂ - (1001̄ . 0)₂ = (1 1̄ 1 0 2 . 0)₂`, where `21 = 3 * 14 / 2` has shifted
NAF `[0, 1, 0, 1, 0, 1]` and `7 = 14 / 2` has shifted NAF `[0, -1, 0, 0, 1]`. -/
theorem section41_fourteen_difference_example :
    let naf3Half14 : List SignedBit := [.zero, .posOne, .zero, .posOne, .zero, .posOne]
    let nafHalf14 : List SignedBit := [.zero, .negOne, .zero, .zero, .posOne]
    let diff14 : List ExtendedBit := [.zero, .posTwo, .zero, .posOne, .negOne, .posOne]
    IsNAFWord naf3Half14 ∧
    IsNAFWord nafHalf14 ∧
    evalShiftedBase2 1 (naf3Half14.map SignedBit.toInt) = 21 ∧
    evalShiftedBase2 1 (nafHalf14.map SignedBit.toInt) = 7 ∧
    evalShiftedBase2 1 (diff14.map ExtendedBit.toInt) = 14 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [evalShiftedBase2_def]
    have h : evalBase2 ([SignedBit.zero, .posOne, .zero, .posOne, .zero, .posOne].map
        SignedBit.toInt) = 42 := by decide
    rw [h]
    norm_num
  · rw [evalShiftedBase2_def]
    have h : evalBase2 ([SignedBit.zero, .negOne, .zero, .zero, .posOne].map
        SignedBit.toInt) = 14 := by decide
    rw [h]
    norm_num
  · rw [evalShiftedBase2_def]
    have h : evalBase2 ([ExtendedBit.zero, .posTwo, .zero, .posOne, .negOne, .posOne].map
        ExtendedBit.toInt) = 28 := by decide
    rw [h]
    norm_num

/-! ### Sections 4.2 & 4.3: Modular Construction of `T` and 9-State Figure 5 Realization -/

/-- Composed transducer `NAF3n = NAF3(Triple)` computing the Non-Adjacent Form of `3n`
(Section 4.2, line 1373). -/
def naf3nTransducer : SubseqTransducer BitDigit SignedBit (Fin 3 × Fin 3) :=
  naf3Subseq.comp tripleSubseq

theorem naf3nTransducer_isLetterToLetter : naf3nTransducer.IsLetterToLetter := by
  intro p b
  rcases p with ⟨q₁, q₂⟩
  obtain ⟨midBit, hmid⟩ := tripleSubseq_isLetterToLetter q₁ b
  obtain ⟨outBit, hout⟩ := naf3Subseq_isLetterToLetter q₂ midBit
  unfold naf3nTransducer
  rw [SubseqTransducer.comp_step]
  dsimp only
  rw [hmid, SubseqTransducer.traceFrom_cons, SubseqTransducer.traceFrom_nil,
    List.append_nil, hout]
  exact ⟨outBit, rfl⟩

/-- Semantic correctness of `NAF3n`: for every binary word `w`, `naf3nTransducer.transduce w` is a
valid NAF word evaluating to `6 * evalBitDigits w` (or `3 * evalBitDigits w` at shift `1`). -/
theorem naf3nTransducer_spec (w : List BitDigit) :
    IsNAFWord (naf3nTransducer.transduce w) ∧
    evalSignedBits (naf3nTransducer.transduce w) = 6 * evalBitDigits w ∧
    evalShiftedBase2 1 ((naf3nTransducer.transduce w).map SignedBit.toInt) =
      3 * (evalBitDigits w : ℚ) := by
  unfold naf3nTransducer
  rw [SubseqTransducer.transduce_comp]
  have hnaf := naf3Subseq_chang_tsao_wu (tripleSubseq.transduce w)
  refine ⟨hnaf.1, ?_, ?_⟩
  · rw [hnaf.2.1, evalBitDigits_tripleSubseq]
    ring
  · rw [hnaf.2.2, evalBitDigits_tripleSubseq]
    push_cast
    ring

/-- Synchronous product `Combined_NAF_3n_n = NAF3n.cartesian_product(NAF3)` (Section 4.2). -/
def combinedNAF3nN :
    SubseqTransducer BitDigit (Option SignedBit × Option SignedBit) ((Fin 3 × Fin 3) × Fin 3) :=
  naf3nTransducer.cartesianProduct naf3Subseq

/-- Componentwise digit difference `d_{3n} - d_n` over `{-1, 0, 1}` treating `none` as `0`,
producing an `ExtendedBit` in `{-2, -1, 0, 1, 2}` (Section 4.2). -/
def minusOptionSigned (p : Option SignedBit × Option SignedBit) : ExtendedBit :=
  ExtendedBit.subSigned (p.1.getD .zero) (p.2.getD .zero)

@[simp]
theorem toInt_minusOptionSigned (p : Option SignedBit × Option SignedBit) :
    (minusOptionSigned p).toInt =
      (p.1.map SignedBit.toInt).getD 0 - (p.2.map SignedBit.toInt).getD 0 := by
  unfold minusOptionSigned
  rw [ExtendedBit.toInt_subSigned]
  rcases p with ⟨_ | d₁, _ | d₂⟩
  · rfl
  · rfl
  · rfl
  · rfl

/-- Unrelabeled composed transducer `Minus(Combined_NAF_3n_n)` (Section 4.2, line 1389). -/
def threeHalfNAFComposed :
    SubseqTransducer BitDigit ExtendedBit (((Fin 3 × Fin 3) × Fin 3) × Unit) :=
  (mapSubseqTransducer minusOptionSigned).comp combinedNAF3nN

/-- Embedding of the 9 reachable states of `T` into `((Fin 3 × Fin 3) × Fin 3) × Unit`. -/
def threeHalfStateEmbed : Fin 9 → (((Fin 3 × Fin 3) × Fin 3) × Unit)
  | ⟨0, _⟩ => (((0, 0), 0), ())
  | ⟨1, _⟩ => (((1, 1), 1), ())
  | ⟨2, _⟩ => (((0, 2), 0), ())
  | ⟨3, _⟩ => (((2, 0), 2), ())
  | ⟨4, _⟩ => (((0, 1), 0), ())
  | ⟨5, _⟩ => (((1, 2), 1), ())
  | ⟨6, _⟩ => (((1, 0), 1), ())
  | ⟨7, _⟩ => (((2, 1), 2), ())
  | ⟨8, _⟩ => (((2, 2), 2), ())

/-- Explicit 9-state subsequential transducer `T = Minus(Combined_NAF_3n_n).relabeled()`
computing the `3/2`–`1/2`-non-adjacent form (Section 4.2–4.3, Figure 5, `@sageinline25`,
`@sageinline27`). -/
def threeHalfNAFTransducer : SubseqTransducer BitDigit ExtendedBit (Fin 9) where
  step q b :=
    match q.val, b with
    | 0, .zero => (0, [.zero])
    | 0, .one => (1, [.zero])
    | 1, .zero => (2, [.negTwo])
    | 1, .one => (3, [.posTwo])
    | 2, .zero => (4, [.zero])
    | 2, .one => (5, [.zero])
    | 3, .zero => (6, [.zero])
    | 3, .one => (7, [.zero])
    | 4, .zero => (0, [.posOne])
    | 4, .one => (5, [.negOne])
    | 5, .zero => (2, [.negOne])
    | 5, .one => (7, [.posOne])
    | 6, .zero => (4, [.negOne])
    | 6, .one => (3, [.posOne])
    | 7, .zero => (6, [.posOne])
    | 7, .one => (8, [.negOne])
    | _, .zero => (1, [.zero])
    | _, .one => (8, [.zero])
  start := 0
  finalOut q :=
    match q.val with
    | 0 => []
    | 1 => [.negTwo, .zero, .posOne]
    | 2 => [.zero, .posOne]
    | 3 => [.zero, .negOne, .posOne]
    | 4 => [.posOne]
    | 5 => [.negOne, .zero, .posOne]
    | 6 => [.negOne, .posOne]
    | 7 => [.posOne, .negOne, .posOne]
    | _ => [.zero, .negTwo, .zero, .posOne]

/-- Single digit emitted by `threeHalfNAFTransducer` on transition `(q, b)`. -/
def threeHalfStepDigit (q : Fin 9) (b : BitDigit) : ExtendedBit :=
  match q.val, b with
  | 0, _ => .zero
  | 1, .zero => .negTwo
  | 1, .one => .posTwo
  | 2, _ => .zero
  | 3, _ => .zero
  | 4, .zero => .posOne
  | 4, .one => .negOne
  | 5, .zero => .negOne
  | 5, .one => .posOne
  | 6, .zero => .negOne
  | 6, .one => .posOne
  | 7, .zero => .posOne
  | 7, .one => .negOne
  | _, _ => .zero

theorem threeHalfNAFTransducer_step_snd (q : Fin 9) (b : BitDigit) :
    (threeHalfNAFTransducer.step q b).2 = [threeHalfStepDigit q b] := by
  revert q b
  decide

theorem threeHalfNAFTransducer_isLetterToLetter : threeHalfNAFTransducer.IsLetterToLetter :=
  fun q b => ⟨threeHalfStepDigit q b, threeHalfNAFTransducer_step_snd q b⟩

/-- State count of `T` (`@sageinline25`: `Transducer with 9 states`) and reachability of all
9 states from the initial state `0`. -/
def threeHalfReachInput : Fin 9 → List BitDigit
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.one]
  | ⟨2, _⟩ => [.one, .zero]
  | ⟨3, _⟩ => [.one, .one]
  | ⟨4, _⟩ => [.one, .zero, .zero]
  | ⟨5, _⟩ => [.one, .zero, .one]
  | ⟨6, _⟩ => [.one, .one, .zero]
  | ⟨7, _⟩ => [.one, .one, .one]
  | ⟨8, _⟩ => [.one, .one, .one, .one]

theorem threeHalfNAFTransducer_all_states_reachable :
    Fintype.card (Fin 9) = 9 ∧
    ∀ q : Fin 9, (threeHalfNAFTransducer.traceFrom 0 (threeHalfReachInput q)).1 = q := by
  refine ⟨rfl, ?_⟩
  decide

/-- Simulation theorem proving `threeHalfNAFComposed` (`Minus(Combined_NAF_3n_n)`) and the
9-state Figure 5 transducer `threeHalfNAFTransducer` compute the exact same output on every
binary input word `w`. -/
theorem transduce_threeHalfNAFComposed_eq (w : List BitDigit) :
    threeHalfNAFComposed.transduce w = threeHalfNAFTransducer.transduce w := by
  refine SubseqTransducer.transduce_eq_of_simulation
    (fun p q => p = threeHalfStateEmbed q) rfl ?_ ?_ w
  · rintro _ q b rfl
    revert q b
    decide
  · rintro _ q rfl
    revert q
    decide

/-- Section 4.2 example on `14` (`@sageinline26`):
`T(14.digits(base=2)) = [0, 0, 2, 0, 1, -1, 1]`, evaluating at shift `2` (`1/4`) to `14`. -/
theorem threeHalfNAFTransducer_binary14 :
    threeHalfNAFTransducer.transduce binary14 =
      [.zero, .zero, .posTwo, .zero, .posOne, .negOne, .posOne] ∧
    evalShiftedBase2 2
      ((threeHalfNAFTransducer.transduce binary14).map ExtendedBit.toInt) = 14 := by
  refine ⟨rfl, ?_⟩
  rw [evalShiftedBase2_def]
  have h : evalBase2
      ((threeHalfNAFTransducer.transduce binary14).map ExtendedBit.toInt) = 56 := by decide
  rw [h]
  norm_num

private theorem zipPadNone_map_signed (u v : List SignedBit) :
    zipPadNone (u.map SignedBit.toInt) (v.map SignedBit.toInt) =
      (zipPadNone u v).map (fun p => (p.1.map SignedBit.toInt, p.2.map SignedBit.toInt)) := by
  induction u generalizing v with
  | nil =>
    simp [zipPadNone_nil_left, List.map_map]
  | cons x xs ih =>
    cases v with
    | nil =>
      simp [zipPadNone_cons_nil, List.map_map]
    | cons y ys =>
      simp [zipPadNone_cons_cons, ih ys]

/-- **Semantic Value Theorem for `T`** (Sections 4.1–4.2, lines 1407–1411): for every binary
word `w` evaluating to `n`, `threeHalfNAFTransducer.transduce w` evaluates to `4 * n` in
unshifted base `2`, hence to `n` when starting at digit weight `2^(-2) = 1/4`
(`evalShiftedBase2 2 = n`). -/
theorem evalExtendedBits_threeHalfNAFTransducer (w : List BitDigit) :
    evalExtendedBits (threeHalfNAFTransducer.transduce w) = 4 * evalBitDigits w ∧
    evalShiftedBase2 2 ((threeHalfNAFTransducer.transduce w).map ExtendedBit.toInt) =
      (evalBitDigits w : ℚ) := by
  have hev : evalExtendedBits (threeHalfNAFTransducer.transduce w) = 4 * evalBitDigits w := by
    rw [← transduce_threeHalfNAFComposed_eq, evalExtendedBits_def]
    unfold threeHalfNAFComposed combinedNAF3nN
    rw [SubseqTransducer.transduce_comp, transduce_mapSubseqTransducer,
      SubseqTransducer.transduce_cartesianProduct naf3nTransducer_isLetterToLetter
        naf3Subseq_isLetterToLetter, List.map_map]
    have hmap : ((zipPadNone (naf3nTransducer.transduce w) (naf3Subseq.transduce w)).map
        (ExtendedBit.toInt ∘ minusOptionSigned)) =
        (zipPadNone ((naf3nTransducer.transduce w).map SignedBit.toInt)
          ((naf3Subseq.transduce w).map SignedBit.toInt)).map
          (fun p => p.1.getD 0 - p.2.getD 0) := by
      rw [zipPadNone_map_signed, List.map_map]
      congr 1
      funext p
      exact toInt_minusOptionSigned p
    rw [hmap, evalBase2_map_sub_zipPadNone]
    change evalSignedBits (naf3nTransducer.transduce w) -
        evalSignedBits (naf3Subseq.transduce w) = 4 * evalBitDigits w
    rw [(naf3nTransducer_spec w).2.1, (naf3Subseq_chang_tsao_wu w).2.1]
    ring
  refine ⟨hev, ?_⟩
  rw [evalShiftedBase2_def]
  change (evalExtendedBits (threeHalfNAFTransducer.transduce w) : ℚ) / (2 : ℚ) ^ 2 =
    (evalBitDigits w : ℚ)
  rw [hev]
  push_cast
  ring

/-! ### Section 4.4: 17-State Minimal Recognition Automaton `R` and Word Counting -/

/-- Transition table of the 17-state minimal complete DFA `R = T.output_projection().minimization()`
over `{-2, -1, 0, 1, 2}` (Section 4.4, `@sageinline28`). -/
def threeHalfNAFDFA_step (q : Fin 17) (d : ExtendedBit) : Fin 17 :=
  match q.val, d with
  | 0, .zero => 2
  | 0, _ => 1
  | 1, _ => 1
  | 2, .negTwo => 3
  | 2, .zero => 2
  | 2, .posTwo => 4
  | 2, _ => 1
  | 3, .zero => 5
  | 3, _ => 1
  | 4, .zero => 6
  | 4, _ => 1
  | 5, .negOne => 7
  | 5, .posOne => 8
  | 5, _ => 1
  | 6, .negOne => 9
  | 6, .posOne => 10
  | 6, _ => 1
  | 7, .negOne => 3
  | 7, .zero => 5
  | 7, .posOne => 11
  | 7, _ => 1
  | 8, .negOne => 12
  | 8, .zero => 2
  | 8, .posOne => 13
  | 8, _ => 1
  | 9, .negOne => 14
  | 9, .zero => 15
  | 9, .posOne => 0
  | 9, _ => 1
  | 10, .negOne => 16
  | 10, .zero => 6
  | 10, .posOne => 4
  | 10, _ => 1
  | 11, .negOne => 12
  | 11, .posOne => 13
  | 11, _ => 1
  | 12, .zero => 15
  | 12, _ => 1
  | 13, .negOne => 16
  | 13, .posOne => 4
  | 13, _ => 1
  | 14, .negOne => 3
  | 14, .posOne => 11
  | 14, _ => 1
  | 15, .negTwo => 3
  | 15, .zero => 15
  | 15, .posTwo => 4
  | 15, _ => 1
  | _, .negOne => 14
  | _, .posOne => 0
  | _, _ => 1

/-- Decidable acceptance predicate `{0, 2, 8}` of `threeHalfNAFDFA`. -/
def isThreeHalfNAFAccept (q : Fin 17) : Bool :=
  q == 0 || q == 2 || q == 8

/-- Minimal 17-state complete deterministic automaton `R = T.output_projection().minimization()`
recognizing all `3/2`–`1/2`-non-adjacent forms (Section 4.4, `@sageinline28`). -/
def threeHalfNAFDFA : DFA ExtendedBit (Fin 17) where
  step := threeHalfNAFDFA_step
  start := 0
  accept := {q | isThreeHalfNAFAccept q = true}

/-- Configuration carrier `Fin 9 ⊕ Fin 5` for the output-projection NFA of `T`: `.inl q`
tracks active transducer state `q : Fin 9`, while `.inr t` tracks pending suffixes of
`finalOut`. -/
private abbrev OutConfig := Fin 9 ⊕ Fin 5

private def outTailWord : Fin 5 → List ExtendedBit
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.posOne]
  | ⟨2, _⟩ => [.zero, .posOne]
  | ⟨3, _⟩ => [.negOne, .posOne]
  | ⟨4, _⟩ => [.negTwo, .zero, .posOne]

private def outConfigLang : OutConfig → Set (List ExtendedBit)
  | .inl q => {u | ∃ w : List BitDigit, threeHalfNAFTransducer.transduceFrom q w = u}
  | .inr t => {outTailWord t}

private def outFinalEdge (q : Fin 9) (d : ExtendedBit) : Option (Fin 5) :=
  match q.val, d with
  | 1, .negTwo => some 2
  | 2, .zero => some 1
  | 3, .zero => some 3
  | 4, .posOne => some 0
  | 5, .negOne => some 2
  | 6, .negOne => some 1
  | 7, .posOne => some 3
  | 8, .zero => some 4
  | _, _ => none

private def outTailEdge (t : Fin 5) (d : ExtendedBit) : Option (Fin 5) :=
  match t.val, d with
  | 1, .posOne => some 0
  | 2, .zero => some 1
  | 3, .negOne => some 1
  | 4, .negTwo => some 2
  | _, _ => none

private def outConfigAccept : OutConfig → Bool
  | .inl q => q == 0
  | .inr t => t == 0

private def outConfigStep (c : OutConfig) (d : ExtendedBit) : Finset OutConfig :=
  match c with
  | .inl q =>
    let stepNext := (Finset.univ.filter (fun b : BitDigit =>
      (threeHalfNAFTransducer.step q b).2 = [d])).image
        (fun b => Sum.inl (threeHalfNAFTransducer.step q b).1)
    let finalNext := match outFinalEdge q d with
      | some t => {Sum.inr t}
      | none => ∅
    stepNext ∪ finalNext
  | .inr t =>
    match outTailEdge t d with
    | some t' => {Sum.inr t'}
    | none => ∅

private theorem outFinalOut_decomp :
    ∀ q : Fin 9,
      (threeHalfNAFTransducer.finalOut q = [] ↔ q = 0) ∧
      ∀ (d : ExtendedBit) (us : List ExtendedBit),
        (threeHalfNAFTransducer.finalOut q = d :: us ↔
          ∃ t : Fin 5, outFinalEdge q d = some t ∧ us = outTailWord t) := by
  intro q
  refine ⟨?_, fun d us => ?_⟩
  · fin_cases q
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · have htab : ∀ q₀ : Fin 9, ∀ d₀ : ExtendedBit,
        (∃ t : Fin 5, outFinalEdge q₀ d₀ = some t ∧
          threeHalfNAFTransducer.finalOut q₀ = d₀ :: outTailWord t) ∨
        (outFinalEdge q₀ d₀ = none ∧
          ∀ u₀, threeHalfNAFTransducer.finalOut q₀ ≠ d₀ :: u₀) := by
      intro q₀ d₀
      fin_cases q₀
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inl ⟨2, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨1, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨3, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨0, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨2, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨1, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨3, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨4, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
    rcases htab q d with ⟨t, hedge, hfout⟩ | ⟨hnone, hne⟩
    · rw [hfout, List.cons.injEq]
      constructor
      · rintro ⟨_, rfl⟩
        exact ⟨t, hedge, rfl⟩
      · rintro ⟨t', ht', rfl⟩
        rw [hedge, Option.some.injEq] at ht'
        subst ht'
        exact ⟨rfl, rfl⟩
    · constructor
      · intro hf
        exact False.elim (hne us hf)
      · rintro ⟨t', ht', _⟩
        rw [hnone] at ht'
        cases ht'

private theorem outTailWord_decomp :
    ∀ t : Fin 5,
      (outTailWord t = [] ↔ t = 0) ∧
      ∀ (d : ExtendedBit) (us : List ExtendedBit),
        (d :: us = outTailWord t ↔
          ∃ t' : Fin 5, outTailEdge t d = some t' ∧ us = outTailWord t') := by
  intro t
  refine ⟨?_, fun d us => ?_⟩
  · fin_cases t
    · decide
    · decide
    · decide
    · decide
    · decide
  · have htab : ∀ t₀ : Fin 5, ∀ d₀ : ExtendedBit,
        (∃ t' : Fin 5, outTailEdge t₀ d₀ = some t' ∧ outTailWord t₀ = d₀ :: outTailWord t') ∨
        (outTailEdge t₀ d₀ = none ∧ ∀ u₀, outTailWord t₀ ≠ d₀ :: u₀) := by
      intro t₀ d₀
      fin_cases t₀
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨0, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨1, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inl ⟨1, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      · cases d₀
        · exact Or.inl ⟨2, rfl, rfl⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr ⟨rfl, fun _ h => by cases h⟩
    rcases htab t d with ⟨t', hedge, htw⟩ | ⟨hnone, hne⟩
    · rw [htw, List.cons.injEq]
      constructor
      · rintro ⟨_, rfl⟩
        exact ⟨t', hedge, rfl⟩
      · rintro ⟨t'', ht'', rfl⟩
        rw [hedge, Option.some.injEq] at ht''
        subst ht''
        exact ⟨rfl, rfl⟩
    · constructor
      · intro hf
        exact False.elim (hne us hf.symm)
      · rintro ⟨t', ht', _⟩
        rw [hnone] at ht'
        cases ht'

private theorem nil_mem_outConfigLang_iff (c : OutConfig) :
    [] ∈ outConfigLang c ↔ outConfigAccept c = true := by
  cases c with
  | inl q =>
    change (∃ w : List BitDigit, threeHalfNAFTransducer.transduceFrom q w = []) ↔
      (q == 0) = true
    rw [beq_iff_eq]
    constructor
    · rintro ⟨_ | ⟨b, bs⟩, hw⟩
      · rw [SubseqTransducer.transduceFrom_nil] at hw
        exact (outFinalOut_decomp q).1.mp hw
      · rw [SubseqTransducer.transduceFrom_cons, threeHalfNAFTransducer_step_snd] at hw
        cases hw
    · rintro rfl
      exact ⟨[], rfl⟩
  | inr t =>
    change [] = outTailWord t ↔ (t == 0) = true
    rw [beq_iff_eq, eq_comm]
    exact (outTailWord_decomp t).1

private theorem cons_mem_outConfigLang_iff (c : OutConfig) (d : ExtendedBit)
    (us : List ExtendedBit) :
    d :: us ∈ outConfigLang c ↔ ∃ c' ∈ outConfigStep c d, us ∈ outConfigLang c' := by
  cases c with
  | inl q =>
    change (∃ w : List BitDigit, threeHalfNAFTransducer.transduceFrom q w = d :: us) ↔
      ∃ c' ∈ outConfigStep (.inl q) d, us ∈ outConfigLang c'
    constructor
    · rintro ⟨_ | ⟨b, ws⟩, hw⟩
      · rw [SubseqTransducer.transduceFrom_nil] at hw
        obtain ⟨t, hedge, hus⟩ := (outFinalOut_decomp q).2 d us |>.mp hw
        refine ⟨.inr t, ?_, hus⟩
        unfold outConfigStep
        simp [hedge]
      · rw [SubseqTransducer.transduceFrom_cons, threeHalfNAFTransducer_step_snd,
          List.singleton_append, List.cons.injEq] at hw
        refine ⟨.inl (threeHalfNAFTransducer.step q b).1, ?_, ⟨ws, hw.2⟩⟩
        unfold outConfigStep
        apply Finset.mem_union_left
        apply Finset.mem_image.mpr
        refine ⟨b, ?_, rfl⟩
        simp [threeHalfNAFTransducer_step_snd, hw.1]
    · rintro ⟨c', hc', hus⟩
      unfold outConfigStep at hc'
      rcases Finset.mem_union.mp hc' with hstep | hfin
      · rcases Finset.mem_image.mp hstep with ⟨b, hb, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rcases hus with ⟨ws, hws⟩
        refine ⟨b :: ws, ?_⟩
        rw [SubseqTransducer.transduceFrom_cons, hb, List.singleton_append, hws]
      · cases hedge : outFinalEdge q d with
        | none =>
          rw [hedge] at hfin
          cases hfin
        | some t =>
          rw [hedge, Finset.mem_singleton] at hfin
          subst hfin
          have hus_eq : us = outTailWord t := hus
          have hfout := (outFinalOut_decomp q).2 d us |>.mpr ⟨t, hedge, hus_eq⟩
          exact ⟨[], hfout⟩
  | inr t =>
    change d :: us = outTailWord t ↔
      ∃ c' ∈ outConfigStep (.inr t) d, us ∈ outConfigLang c'
    rw [(outTailWord_decomp t).2 d us]
    constructor
    · rintro ⟨t', hedge, hus⟩
      refine ⟨.inr t', ?_, hus⟩
      unfold outConfigStep
      simp [hedge]
    · rintro ⟨c', hc', hus⟩
      dsimp only [outConfigStep] at hc'
      cases hedge : outTailEdge t d with
      | none =>
        rw [hedge] at hc'
        cases hc'
      | some t' =>
        rw [hedge, Finset.mem_singleton] at hc'
        subst hc'
        exact ⟨t', rfl, hus⟩

private def pow18Set : Fin 18 → Finset OutConfig
  | ⟨0, _⟩ => {.inl 0}
  | ⟨1, _⟩ => ∅
  | ⟨2, _⟩ => {.inl 0, .inl 1}
  | ⟨3, _⟩ => {.inl 2, .inr 2}
  | ⟨4, _⟩ => {.inl 3}
  | ⟨5, _⟩ => {.inl 4, .inl 5, .inr 1}
  | ⟨6, _⟩ => {.inl 6, .inl 7, .inr 3}
  | ⟨7, _⟩ => {.inl 2, .inl 5, .inr 2}
  | ⟨8, _⟩ => {.inl 0, .inl 7, .inr 0}
  | ⟨9, _⟩ => {.inl 4, .inl 8, .inr 1}
  | ⟨10, _⟩ => {.inl 3, .inl 6, .inr 3}
  | ⟨11, _⟩ => {.inl 7}
  | ⟨12, _⟩ => {.inl 8}
  | ⟨13, _⟩ => {.inl 6, .inr 3}
  | ⟨14, _⟩ => {.inl 5}
  | ⟨15, _⟩ => {.inl 1, .inl 8, .inr 4}
  | ⟨16, _⟩ => {.inl 0, .inr 0}
  | ⟨_, _⟩ => {.inl 4, .inr 1}

private def pow18Step (p : Fin 18) (d : ExtendedBit) : Fin 18 :=
  match p.val, d with
  | 0, .zero => 2
  | 0, _ => 1
  | 1, _ => 1
  | 2, .negTwo => 3
  | 2, .zero => 2
  | 2, .posTwo => 4
  | 2, _ => 1
  | 3, .zero => 5
  | 3, _ => 1
  | 4, .zero => 6
  | 4, _ => 1
  | 5, .negOne => 7
  | 5, .posOne => 8
  | 5, _ => 1
  | 6, .negOne => 9
  | 6, .posOne => 10
  | 6, _ => 1
  | 7, .negOne => 3
  | 7, .zero => 5
  | 7, .posOne => 11
  | 7, _ => 1
  | 8, .negOne => 12
  | 8, .zero => 2
  | 8, .posOne => 13
  | 8, _ => 1
  | 9, .negOne => 14
  | 9, .zero => 15
  | 9, .posOne => 16
  | 9, _ => 1
  | 10, .negOne => 17
  | 10, .zero => 6
  | 10, .posOne => 4
  | 10, _ => 1
  | 11, .negOne => 12
  | 11, .posOne => 13
  | 11, _ => 1
  | 12, .zero => 15
  | 12, _ => 1
  | 13, .negOne => 17
  | 13, .posOne => 4
  | 13, _ => 1
  | 14, .negOne => 3
  | 14, .posOne => 11
  | 14, _ => 1
  | 15, .negTwo => 3
  | 15, .zero => 15
  | 15, .posTwo => 4
  | 15, _ => 1
  | 16, .zero => 2
  | 16, _ => 1
  | _, .negOne => 14
  | _, .posOne => 16
  | _, _ => 1

private def isPow18Accept (p : Fin 18) : Bool :=
  p == 0 || p == 2 || p == 8 || p == 16

private def pow18DFA : DFA ExtendedBit (Fin 18) where
  step := pow18Step
  start := 0
  accept := {p | isPow18Accept p = true}

private theorem pow18_commutes :
    (∀ p : Fin 18, isPow18Accept p = true ↔ ∃ c ∈ pow18Set p, outConfigAccept c = true) ∧
    (∀ (p : Fin 18) (d : ExtendedBit),
      pow18Set (pow18Step p d) = (pow18Set p).biUnion (fun c => outConfigStep c d)) := by
  decide

private theorem pow18DFA_evalFrom_mem_accept_iff (u : List ExtendedBit) (p : Fin 18) :
    pow18DFA.evalFrom p u ∈ pow18DFA.accept ↔ ∃ c ∈ pow18Set p, u ∈ outConfigLang c := by
  induction u generalizing p with
  | nil =>
    change isPow18Accept p = true ↔ ∃ c ∈ pow18Set p, [] ∈ outConfigLang c
    rw [pow18_commutes.1 p]
    constructor
    · rintro ⟨c, hc, hacc⟩
      exact ⟨c, hc, (nil_mem_outConfigLang_iff c).mpr hacc⟩
    · rintro ⟨c, hc, hmem⟩
      exact ⟨c, hc, (nil_mem_outConfigLang_iff c).mp hmem⟩
  | cons d us ih =>
    change pow18DFA.evalFrom (pow18Step p d) us ∈ pow18DFA.accept ↔
      ∃ c ∈ pow18Set p, d :: us ∈ outConfigLang c
    rw [ih (pow18Step p d), pow18_commutes.2 p d]
    simp only [Finset.mem_biUnion, cons_mem_outConfigLang_iff]
    constructor
    · rintro ⟨c', ⟨c, hc, hc'⟩, hus⟩
      exact ⟨c, hc, c', hc', hus⟩
    · rintro ⟨c, hc, c', hc', hus⟩
      exact ⟨c', ⟨c, hc, hc'⟩, hus⟩

private def pi18To17 : Fin 18 → Fin 17
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 6
  | ⟨7, _⟩ => 7
  | ⟨8, _⟩ => 8
  | ⟨9, _⟩ => 9
  | ⟨10, _⟩ => 10
  | ⟨11, _⟩ => 11
  | ⟨12, _⟩ => 12
  | ⟨13, _⟩ => 13
  | ⟨14, _⟩ => 14
  | ⟨15, _⟩ => 15
  | ⟨16, _⟩ => 0
  | ⟨_, _⟩ => 16

private theorem pi18To17_homomorphism :
    pi18To17 0 = 0 ∧
    (∀ (p : Fin 18) (d : ExtendedBit),
      pi18To17 (pow18Step p d) = threeHalfNAFDFA_step (pi18To17 p) d) ∧
    (∀ p : Fin 18, isPow18Accept p = isThreeHalfNAFAccept (pi18To17 p)) := by
  decide

private theorem pi18To17_evalFrom (p : Fin 18) (u : List ExtendedBit) :
    pi18To17 (pow18DFA.evalFrom p u) = threeHalfNAFDFA.evalFrom (pi18To17 p) u := by
  induction u generalizing p with
  | nil => rfl
  | cons d us ih =>
    change pi18To17 (pow18DFA.evalFrom (pow18Step p d) us) =
      threeHalfNAFDFA.evalFrom (threeHalfNAFDFA_step (pi18To17 p) d) us
    rw [ih (pow18Step p d), pi18To17_homomorphism.2.1 p d]

/-- **Section 4.4 Output-Projection Recognition Theorem**: `threeHalfNAFDFA` accepts the exact
output language of `threeHalfNAFTransducer` (`R = T.output_projection().minimization()`). -/
theorem accepts_threeHalfNAFDFA :
    threeHalfNAFDFA.accepts = threeHalfNAFTransducer.outputLanguage := by
  ext u
  have hhom : u ∈ threeHalfNAFDFA.accepts ↔ u ∈ pow18DFA.accepts := by
    change isThreeHalfNAFAccept (threeHalfNAFDFA.evalFrom 0 u) = true ↔
      isPow18Accept (pow18DFA.evalFrom 0 u) = true
    have hev := pi18To17_evalFrom 0 u
    have h0 : pi18To17 0 = 0 := rfl
    rw [h0] at hev
    rw [← hev, pi18To17_homomorphism.2.2]
  rw [hhom]
  change pow18DFA.evalFrom 0 u ∈ pow18DFA.accept ↔
    ∃ w : List BitDigit, threeHalfNAFTransducer.transduce w = u
  rw [pow18DFA_evalFrom_mem_accept_iff u 0]
  have hset0 : pow18Set 0 = {.inl 0} := rfl
  rw [hset0]
  simp only [Finset.mem_singleton, exists_eq_left]
  rfl

/-- Explicit shortest reaching words for all 17 states of `threeHalfNAFDFA`. -/
def threeHalfNAFReachWord : Fin 17 → List ExtendedBit
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.negTwo]
  | ⟨2, _⟩ => [.zero]
  | ⟨3, _⟩ => [.zero, .negTwo]
  | ⟨4, _⟩ => [.zero, .posTwo]
  | ⟨5, _⟩ => [.zero, .negTwo, .zero]
  | ⟨6, _⟩ => [.zero, .posTwo, .zero]
  | ⟨7, _⟩ => [.zero, .negTwo, .zero, .negOne]
  | ⟨8, _⟩ => [.zero, .negTwo, .zero, .posOne]
  | ⟨9, _⟩ => [.zero, .posTwo, .zero, .negOne]
  | ⟨10, _⟩ => [.zero, .posTwo, .zero, .posOne]
  | ⟨11, _⟩ => [.zero, .negTwo, .zero, .negOne, .posOne]
  | ⟨12, _⟩ => [.zero, .negTwo, .zero, .posOne, .negOne]
  | ⟨13, _⟩ => [.zero, .negTwo, .zero, .posOne, .posOne]
  | ⟨14, _⟩ => [.zero, .posTwo, .zero, .negOne, .negOne]
  | ⟨15, _⟩ => [.zero, .posTwo, .zero, .negOne, .zero]
  | ⟨_, _⟩ => [.zero, .posTwo, .zero, .posOne, .negOne]

/-- Explicit 11-word distinguishing suffix set separating all `136` state pairs of
`threeHalfNAFDFA`. -/
def threeHalfNAFSepWords : List (List ExtendedBit) :=
  [[],
   [.posOne],
   [.negOne, .posOne],
   [.zero, .posOne],
   [.negTwo, .zero, .posOne],
   [.negOne, .zero, .posOne],
   [.zero, .negOne, .posOne],
   [.posOne, .negOne, .posOne],
   [.zero, .negTwo, .zero, .posOne],
   [.zero, .negOne, .zero, .posOne],
   [.posOne, .posOne, .negOne, .posOne]]

/-- **Section 4.4 Minimality Theorem (`len(R.states()) == 17`)**: `threeHalfNAFDFA` is minimal,
so every complete deterministic finite automaton recognizing `threeHalfNAFTransducer.outputLanguage`
has at least `17` states. -/
theorem isMinimalDFA_threeHalfNAFDFA : IsMinimalDFA threeHalfNAFDFA := by
  refine ⟨?_, ?_⟩
  · intro q
    refine ⟨threeHalfNAFReachWord q, ?_⟩
    revert q
    decide
  · intro q₁ q₂ heq
    by_contra hne
    have hsep : ∀ a b : Fin 17, a ≠ b →
        ∃ w ∈ threeHalfNAFSepWords,
          isThreeHalfNAFAccept (threeHalfNAFDFA.evalFrom a w) ≠
            isThreeHalfNAFAccept (threeHalfNAFDFA.evalFrom b w) := by
      decide
    obtain ⟨w, _, hw⟩ := hsep q₁ q₂ hne
    have hmem : w ∈ threeHalfNAFDFA.acceptsFrom q₁ ↔ w ∈ threeHalfNAFDFA.acceptsFrom q₂ := by
      rw [heq]
    exact hw (Bool.eq_iff_iff.mpr hmem)

instance instDecidableMemThreeHalfNAFAccept (q : Fin 17) :
    Decidable (q ∈ threeHalfNAFDFA.accept) :=
  inferInstanceAs (Decidable (isThreeHalfNAFAccept q = true))

/-- Number of `3/2`–`1/2`-non-adjacent form words of length `n` accepted by `threeHalfNAFDFA`
(`R.number_of_words(n)` in Section 4.4). -/
def threeHalfNAFWordCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → ExtendedBit)).filter
    (fun f => threeHalfNAFDFA.evalFrom 0 (List.ofFn f) ∈ threeHalfNAFDFA.accept)).card

private def threeHalfAcceptVec : Fin 17 → ℕ :=
  fun q => if isThreeHalfNAFAccept q then 1 else 0

private def dfaPullbackStep (v : Fin 17 → ℕ) (p : Fin 17) : ℕ :=
  v (threeHalfNAFDFA_step p .negTwo) +
    v (threeHalfNAFDFA_step p .negOne) +
    v (threeHalfNAFDFA_step p .zero) +
    v (threeHalfNAFDFA_step p .posOne) +
    v (threeHalfNAFDFA_step p .posTwo)

private def krylovTable : Fin 8 → Fin 17 → ℕ
  | ⟨0, _⟩ => ![1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1]
  | ⟨2, _⟩ => ![1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1]
  | ⟨3, _⟩ => ![1, 0, 2, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 1]
  | ⟨4, _⟩ => ![2, 0, 4, 2, 2, 4, 3, 4, 3, 3, 4, 1, 1, 2, 2, 3, 2]
  | ⟨5, _⟩ => ![4, 0, 8, 4, 3, 7, 7, 7, 7, 7, 7, 3, 3, 4, 3, 7, 4]
  | ⟨6, _⟩ => ![8, 0, 15, 7, 7, 14, 14, 14, 15, 14, 14, 7, 7, 7, 7, 14, 7]
  | ⟨_, _⟩ => ![15, 0, 29, 14, 14, 29, 28, 28, 29, 29, 28, 14, 14, 14, 14, 28, 15]

private theorem dfaPullbackStep_eq_mulVec (v : Fin 17 → ℕ) :
    dfaPullbackStep v = (dfaTransitionMatrix threeHalfNAFDFA) *ᵥ v := by
  funext p
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ q : Fin 17, (dfaTransitionMatrix threeHalfNAFDFA) p q * v q =
      ∑ a : ExtendedBit, v (threeHalfNAFDFA_step p a) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset ExtendedBit))
      (t := (Finset.univ : Finset (Fin 17)))
      (g := fun a => threeHalfNAFDFA_step p a)
      (fun _ _ => Finset.mem_univ _)
      (fun a => v (threeHalfNAFDFA_step p a))
    rw [← hfib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hconst : ∀ a ∈ Finset.univ.filter
        (fun a : ExtendedBit => threeHalfNAFDFA_step p a = q),
        v (threeHalfNAFDFA_step p a) = v q := by
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rfl
  rw [hsum]
  have huniv : (Finset.univ : Finset ExtendedBit) =
      {.negTwo, .negOne, .zero, .posOne, .posTwo} := rfl
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  unfold dfaPullbackStep
  omega

private theorem krylovTable_step :
    (∀ q : Fin 17, krylovTable 0 q = threeHalfAcceptVec q) ∧
    (∀ (k : Fin 7) (q : Fin 17),
      krylovTable k.succ q = dfaPullbackStep (krylovTable k.castSucc) q) := by
  decide

private theorem krylovTable_eq_pow_mulVec (k : ℕ) (hk : k < 8) :
    krylovTable ⟨k, hk⟩ = (dfaTransitionMatrix threeHalfNAFDFA ^ k) *ᵥ threeHalfAcceptVec := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    funext q
    exact krylovTable_step.1 q
  | succ k ih =>
    have hk7 : k < 7 := by omega
    have hstep : krylovTable (Fin.succ ⟨k, hk7⟩) =
        dfaPullbackStep (krylovTable (Fin.castSucc ⟨k, hk7⟩)) := by
      funext q
      exact krylovTable_step.2 ⟨k, hk7⟩ q
    have hidx : (⟨k + 1, hk⟩ : Fin 8) = Fin.succ ⟨k, hk7⟩ := rfl
    have hcast : Fin.castSucc (⟨k, hk7⟩ : Fin 7) = ⟨k, by omega⟩ := rfl
    rw [hidx, hstep, hcast, dfaPullbackStep_eq_mulVec, ih (by omega),
      Matrix.mulVec_mulVec, ← pow_succ']

private theorem threeHalfNAFWordCount_eq_pow_mulVec (n : ℕ) :
    threeHalfNAFWordCount n =
      ((dfaTransitionMatrix threeHalfNAFDFA ^ n) *ᵥ threeHalfAcceptVec) 0 := by
  unfold threeHalfNAFWordCount
  have hstart : (0 : Fin 17) = threeHalfNAFDFA.start := rfl
  rw [hstart, card_words_length_accepts_eq_matrix_pow threeHalfNAFDFA n]
  rw [Matrix.mulVec, dotProduct]
  change ∑ q ∈ Finset.univ.filter (fun q => isThreeHalfNAFAccept q = true),
      (dfaTransitionMatrix threeHalfNAFDFA ^ n) 0 q =
    ∑ q : Fin 17, (dfaTransitionMatrix threeHalfNAFDFA ^ n) 0 q * threeHalfAcceptVec q
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold threeHalfAcceptVec
  by_cases hq : isThreeHalfNAFAccept q = true
  · simp [hq]
  · simp [hq]

private theorem threeHalfNAFWordCount_eq_krylov (k : ℕ) (hk : k < 8) :
    threeHalfNAFWordCount k = krylovTable ⟨k, hk⟩ 0 := by
  rw [threeHalfNAFWordCount_eq_pow_mulVec, ← krylovTable_eq_pow_mulVec k hk]

/-- Seventh-order linear recurrence for `threeHalfNAFWordCount`:
`N(n + 7) + 2 N(n) = 2 N(n + 6) + N(n + 1)` for all `n : ℕ`. -/
theorem threeHalfNAFWordCount_recurrence (n : ℕ) :
    threeHalfNAFWordCount (n + 7) + 2 * threeHalfNAFWordCount n =
      2 * threeHalfNAFWordCount (n + 6) + threeHalfNAFWordCount (n + 1) := by
  have hkrylov : krylovTable ⟨7, by omega⟩ + 2 • krylovTable ⟨0, by omega⟩ =
      2 • krylovTable ⟨6, by omega⟩ + krylovTable ⟨1, by omega⟩ := by
    funext q
    change krylovTable 7 q + 2 * krylovTable 0 q =
      2 * krylovTable 6 q + krylovTable 1 q
    revert q
    decide
  rw [krylovTable_eq_pow_mulVec 7 (by omega), krylovTable_eq_pow_mulVec 0 (by omega),
    krylovTable_eq_pow_mulVec 6 (by omega), krylovTable_eq_pow_mulVec 1 (by omega)] at hkrylov
  rw [threeHalfNAFWordCount_eq_pow_mulVec (n + 7), threeHalfNAFWordCount_eq_pow_mulVec n,
    threeHalfNAFWordCount_eq_pow_mulVec (n + 6), threeHalfNAFWordCount_eq_pow_mulVec (n + 1)]
  generalize dfaTransitionMatrix threeHalfNAFDFA = M at hkrylov ⊢
  have hmul := congrArg (fun v => ((M ^ n) *ᵥ v) 0) hkrylov
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_mulVec, ← pow_add, Nat.add_zero] at hmul
  exact hmul

/-- Section 4.4 check (`@sageinline30`, lines 1514–1523): the initial counts `N(0)..N(6)` are
`[1, 1, 1, 1, 2, 4, 8]`, and `∑_{i=0}^5 N(i) = 10` equals the total number of words of length
at most `5` accepted by `threeHalfNAFDFA`. -/
theorem threeHalfNAFWordCount_initial_and_sum_six :
    threeHalfNAFWordCount 0 = 1 ∧
    threeHalfNAFWordCount 1 = 1 ∧
    threeHalfNAFWordCount 2 = 1 ∧
    threeHalfNAFWordCount 3 = 1 ∧
    threeHalfNAFWordCount 4 = 2 ∧
    threeHalfNAFWordCount 5 = 4 ∧
    threeHalfNAFWordCount 6 = 8 ∧
    ∑ i ∈ Finset.range 6, threeHalfNAFWordCount i = 10 := by
  have h0 : threeHalfNAFWordCount 0 = 1 :=
    (threeHalfNAFWordCount_eq_krylov 0 (by omega)).trans rfl
  have h1 : threeHalfNAFWordCount 1 = 1 :=
    (threeHalfNAFWordCount_eq_krylov 1 (by omega)).trans rfl
  have h2 : threeHalfNAFWordCount 2 = 1 :=
    (threeHalfNAFWordCount_eq_krylov 2 (by omega)).trans rfl
  have h3 : threeHalfNAFWordCount 3 = 1 :=
    (threeHalfNAFWordCount_eq_krylov 3 (by omega)).trans rfl
  have h4 : threeHalfNAFWordCount 4 = 2 :=
    (threeHalfNAFWordCount_eq_krylov 4 (by omega)).trans rfl
  have h5 : threeHalfNAFWordCount 5 = 4 :=
    (threeHalfNAFWordCount_eq_krylov 5 (by omega)).trans rfl
  have h6 : threeHalfNAFWordCount 6 = 8 :=
    (threeHalfNAFWordCount_eq_krylov 6 (by omega)).trans rfl
  refine ⟨h0, h1, h2, h3, h4, h5, h6, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1, h2, h3, h4, h5]

/-- **Section 4.4 Cyclotomic Closed-Form Counting Theorem (`CyclotomicField(3)`)**: in any
characteristic-zero field `K` with a primitive cube root of unity `ζ : K` satisfying
`ζ ^ 2 + ζ + 1 = 0`, the number of `3/2`–`1/2`-non-adjacent form words of length `n` equals
`(1/9)*(-ζ)^n*(ζ + 2) - (1/9)*(ζ + 1)^n*(ζ - 1) + (1/9)*2^n + (1/18)*(-1)^n + 1/2`. -/
theorem threeHalfNAFWordCount_eq_cyclotomic_closed_form {K : Type*} [Field K] [CharZero K]
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (n : ℕ) :
    (threeHalfNAFWordCount n : K) =
      (1 / 9 : K) * (-ζ) ^ n * (ζ + 2) -
        (1 / 9 : K) * (ζ + 1) ^ n * (ζ - 1) +
        (1 / 9 : K) * (2 : K) ^ n +
        (1 / 18 : K) * (-1 : K) ^ n +
        (1 / 2 : K) := by
  obtain ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, _⟩ := threeHalfNAFWordCount_initial_and_sum_six
  have hz6 : (-ζ) ^ 6 = 1 := by
    calc (-ζ) ^ 6 = (ζ ^ 2 + ζ + 1) * (ζ ^ 4 - ζ ^ 3 + ζ - 1) + 1 := by ring
      _ = 1 := by
        rw [hζ]
        ring
  have hz1_6 : (ζ + 1) ^ 6 = 1 := by
    calc (ζ + 1) ^ 6 = (ζ ^ 2 + ζ + 1) * (ζ ^ 4 + 5 * ζ ^ 3 + 9 * ζ ^ 2 + 6 * ζ) + 1 := by ring
      _ = 1 := by
        rw [hζ]
        ring
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | _ | k
    · rw [hn0, Nat.cast_one]
      ring
    · rw [hn1, Nat.cast_one]
      calc (1 : K) = (1 / 9 : K) * (-ζ) ^ 1 * (ζ + 2) -
              (1 / 9 : K) * (ζ + 1) ^ 1 * (ζ - 1) +
              (1 / 9 : K) * (2 : K) ^ 1 + (1 / 18 : K) * (-1 : K) ^ 1 + (1 / 2 : K) +
              (2 / 9 : K) * (ζ ^ 2 + ζ + 1) := by ring
        _ = _ := by
          rw [hζ]
          ring
    · rw [hn2, Nat.cast_one]
      calc (1 : K) = (1 / 9 : K) * (-ζ) ^ 2 * (ζ + 2) -
              (1 / 9 : K) * (ζ + 1) ^ 2 * (ζ - 1) +
              (1 / 9 : K) * (2 : K) ^ 2 + (1 / 18 : K) * (-1 : K) ^ 2 + (1 / 2 : K) -
              (1 / 9 : K) * (ζ ^ 2 + ζ + 1) := by ring
        _ = _ := by
          rw [hζ]
          ring
    · rw [hn3, Nat.cast_one]
      calc (1 : K) = (1 / 9 : K) * (-ζ) ^ 3 * (ζ + 2) -
              (1 / 9 : K) * (ζ + 1) ^ 3 * (ζ - 1) +
              (1 / 9 : K) * (2 : K) ^ 3 + (1 / 18 : K) * (-1 : K) ^ 3 + (1 / 2 : K) +
              (ζ ^ 2 + ζ + 1) * ((2 / 9 : K) * ζ ^ 2 + (2 / 9 : K) * ζ - (4 / 9 : K)) := by ring
        _ = _ := by
          rw [hζ]
          ring
    · rw [hn4]
      push_cast
      calc (2 : K) = (1 / 9 : K) * (-ζ) ^ 4 * (ζ + 2) -
              (1 / 9 : K) * (ζ + 1) ^ 4 * (ζ - 1) +
              (1 / 9 : K) * (2 : K) ^ 4 + (1 / 18 : K) * (-1 : K) ^ 4 + (1 / 2 : K) +
              (ζ ^ 2 + ζ + 1) * ((1 / 9 : K) * ζ ^ 2 + (1 / 9 : K) * ζ - (4 / 9 : K)) := by ring
        _ = _ := by
          rw [hζ]
          ring
    · rw [hn5]
      push_cast
      calc (4 : K) = (1 / 9 : K) * (-ζ) ^ 5 * (ζ + 2) -
              (1 / 9 : K) * (ζ + 1) ^ 5 * (ζ - 1) +
              (1 / 9 : K) * (2 : K) ^ 5 + (1 / 18 : K) * (-1 : K) ^ 5 + (1 / 2 : K) +
              (ζ ^ 2 + ζ + 1) * ((2 / 9 : K) * ζ ^ 4 + (4 / 9 : K) * ζ ^ 3 -
                (1 / 9 : K) * ζ ^ 2 - (1 / 3 : K) * ζ - (1 / 9 : K)) := by ring
        _ = _ := by
          rw [hζ]
          ring
    · rw [hn6]
      push_cast
      calc (8 : K) = (1 / 9 : K) * (-ζ) ^ 6 * (ζ + 2) -
              (1 / 9 : K) * (ζ + 1) ^ 6 * (ζ - 1) +
              (1 / 9 : K) * (2 : K) ^ 6 + (1 / 18 : K) * (-1 : K) ^ 6 + (1 / 2 : K) +
              (ζ ^ 2 + ζ + 1) * ((1 / 3 : K) * ζ ^ 4 + (2 / 3 : K) * ζ ^ 3 -
                (4 / 9 : K) * ζ ^ 2 - (7 / 9 : K) * ζ + (2 / 9 : K)) := by ring
        _ = _ := by
          rw [hζ]
          ring
    · have hrec : (threeHalfNAFWordCount (k + 7) : K) =
          2 * (threeHalfNAFWordCount (k + 6) : K) +
            (threeHalfNAFWordCount (k + 1) : K) -
            2 * (threeHalfNAFWordCount k : K) := by
        have hnat := congrArg (Nat.cast : ℕ → K) (threeHalfNAFWordCount_recurrence k)
        push_cast at hnat
        calc (threeHalfNAFWordCount (k + 7) : K) =
            ((threeHalfNAFWordCount (k + 7) : K) + 2 * (threeHalfNAFWordCount k : K)) -
              2 * (threeHalfNAFWordCount k : K) := by ring
          _ = (2 * (threeHalfNAFWordCount (k + 6) : K) +
                (threeHalfNAFWordCount (k + 1) : K)) -
              2 * (threeHalfNAFWordCount k : K) := by rw [hnat]
          _ = _ := by ring
      rw [hrec, ih (k + 6) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      have hp1 : (-ζ) ^ (k + 7) = (-ζ) ^ k * ((-ζ) ^ 6 * (-ζ)) := by ring
      have hp2 : (-ζ) ^ (k + 6) = (-ζ) ^ k * (-ζ) ^ 6 := by ring
      have hp3 : (ζ + 1) ^ (k + 7) = (ζ + 1) ^ k * ((ζ + 1) ^ 6 * (ζ + 1)) := by ring
      have hp4 : (ζ + 1) ^ (k + 6) = (ζ + 1) ^ k * (ζ + 1) ^ 6 := by ring
      rw [hp1, hp2, hp3, hp4, hz6, hz1_6]
      ring

/-- Complex specialization at `ζ = exp(2πi / 3)` matching the displayed formula `@sageinline29`
of Section 4.4 verbatim. -/
theorem threeHalfNAFWordCount_eq_complex_exp_closed_form (n : ℕ) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (threeHalfNAFWordCount n : ℂ) =
      (1 / 9 : ℂ) * (-ζ) ^ n * (ζ + 2) -
        (1 / 9 : ℂ) * (ζ + 1) ^ n * (ζ - 1) +
        (1 / 9 : ℂ) * (2 : ℂ) ^ n +
        (1 / 18 : ℂ) * (-1 : ℂ) ^ n +
        (1 / 2 : ℂ) := by
  intro ζ
  apply threeHalfNAFWordCount_eq_cyclotomic_closed_form ζ
  have hcube : ζ ^ 3 = 1 := by
    unfold ζ
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hne1 : ζ ≠ 1 := by
    intro h1
    have harg : 2 * ↑Real.pi * Complex.I / 3 =
        2 * ↑Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ) := by
      push_cast
      ring
    unfold ζ at h1
    rw [harg, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by decide)] at h1
    omega
  have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
    calc (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
      _ = 0 := by rw [hcube, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

/-! ### Section 4.5: `(Heavy) Weights` and Choffrut Simplification `W = W.simplification()` -/

/-- One-state unary Hamming-weight transducer `Weight` over `{-2, -1, 0, 1, 2}` emitting `1` on
every nonzero digit and `0` on `0` (Section 4.5, lines 1540–1554). -/
def weightExtendedTransducer : SubseqTransducer ExtendedBit BitDigit Unit :=
  mapSubseqTransducer ExtendedBit.weightBit

/-- Sum of `BitDigit.valNat` along `weightExtendedTransducer.transduce u` equals
`hammingWeightExtended u`. -/
theorem sum_valNat_weightExtendedTransducer (u : List ExtendedBit) :
    ((weightExtendedTransducer.transduce u).map BitDigit.valNat).sum =
      hammingWeightExtended u := by
  unfold weightExtendedTransducer
  rw [hammingWeightExtended_def, transduce_mapSubseqTransducer]
  induction u with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, hammingWeightInt_cons, ih]
    cases d
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- Raw 9-state weight transducer `W = Weight(T)` on `Fin 9` (Section 4.5, `@sageinline31`). -/
def rawWeightThreeHalfNAF : SubseqTransducer BitDigit BitDigit (Fin 9) where
  step q b :=
    let res := threeHalfNAFTransducer.step q b
    (res.1, res.2.map ExtendedBit.weightBit)
  start := 0
  finalOut q := (threeHalfNAFTransducer.finalOut q).map ExtendedBit.weightBit

theorem transduce_rawWeightThreeHalfNAF_eq_comp (w : List BitDigit) :
    rawWeightThreeHalfNAF.transduce w =
      (weightExtendedTransducer.comp threeHalfNAFTransducer).transduce w := by
  rw [SubseqTransducer.transduce_comp]
  unfold weightExtendedTransducer
  rw [transduce_mapSubseqTransducer]
  suffices ∀ q : Fin 9,
      rawWeightThreeHalfNAF.transduceFrom q w =
        (threeHalfNAFTransducer.transduceFrom q w).map ExtendedBit.weightBit from
    this 0
  induction w with
  | nil =>
    intro q
    rfl
  | cons b bs ih =>
    intro q
    rw [SubseqTransducer.transduceFrom_cons, SubseqTransducer.transduceFrom_cons]
    change (threeHalfNAFTransducer.step q b).2.map ExtendedBit.weightBit ++
        rawWeightThreeHalfNAF.transduceFrom (threeHalfNAFTransducer.step q b).1 bs =
      ((threeHalfNAFTransducer.step q b).2 ++
        threeHalfNAFTransducer.transduceFrom (threeHalfNAFTransducer.step q b).1 bs).map
        ExtendedBit.weightBit
    rw [List.map_append, ih]

/-- Section 4.5 example on `14` (`@sageinline31`–`@sageinline33`): `W` has `9` states,
`W(14.digits(base=2)) = [0, 0, 1, 0, 1, 1, 1]`, and its sum is `4`. -/
theorem rawWeightThreeHalfNAF_binary14 :
    Fintype.card (Fin 9) = 9 ∧
    rawWeightThreeHalfNAF.transduce binary14 =
      [.zero, .zero, .one, .zero, .one, .one, .one] ∧
    ((rawWeightThreeHalfNAF.transduce binary14).map BitDigit.valNat).sum = 4 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Longest common onward output prefixes of the 9 states of `rawWeightThreeHalfNAF` for
Choffrut's `W.simplification()` algorithm (Section 4.5, line 1573). -/
def weightThreeHalfLCP : Fin 9 → List BitDigit
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.one, .zero, .one]
  | ⟨2, _⟩ => [.zero, .one]
  | ⟨3, _⟩ => [.zero, .one]
  | ⟨4, _⟩ => [.one]
  | ⟨5, _⟩ => [.one]
  | ⟨6, _⟩ => [.one]
  | ⟨7, _⟩ => [.one]
  | ⟨8, _⟩ => [.zero]

theorem isOnwardPrefix_weightThreeHalfLCP :
    rawWeightThreeHalfNAF.IsOnwardPrefix weightThreeHalfLCP := by
  refine ⟨rfl, ?_, ?_⟩
  · intro q b
    rw [← List.isPrefixOf_iff_prefix]
    revert q b
    decide
  · intro q
    rw [← List.isPrefixOf_iff_prefix]
    revert q
    decide

/-- State relabeling bijection `[2, 5, 0, 3, 8, 1, 7, 6, 4]` matching the canonical state order
of `W.simplification()` in Section 4.6 (`@sageinline34`). -/
def weightThreeHalfPermFun : Fin 9 → Fin 9
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 7
  | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 4

/-- Inverse bijection of `weightThreeHalfPermFun` on `Fin 9`. -/
def weightThreeHalfPermInv : Fin 9 → Fin 9
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 7
  | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 4

/-- Explicit equivalence `Fin 9 ≃ Fin 9` for `W.simplification()`. -/
def weightThreeHalfPerm : Fin 9 ≃ Fin 9 where
  toFun := weightThreeHalfPermFun
  invFun := weightThreeHalfPermInv
  left_inv := by decide
  right_inv := by decide

/-- Explicit simplified 9-state weight transducer `W = W.simplification()` (Section 4.5,
line 1573) whose bivariate adjacency matrix is the exact `9 × 9` matrix `A` of Section 4.6
(`@sageinline34`). -/
def simplifiedWeightThreeHalfNAF : SubseqTransducer BitDigit BitDigit (Fin 9) where
  step q b :=
    match q.val, b with
    | 0, .zero => (8, [])
    | 0, .one => (1, [])
    | 1, .zero => (0, [.zero, .one])
    | 1, .one => (6, [.one])
    | 2, .zero => (2, [.zero])
    | 2, .one => (5, [.zero, .one, .zero, .one])
    | 3, .zero => (7, [])
    | 3, .one => (6, [])
    | 4, .zero => (5, [.one, .zero, .one])
    | 4, .one => (4, [.zero])
    | 5, .zero => (0, [])
    | 5, .one => (3, [])
    | 6, .zero => (7, [.one])
    | 6, .one => (4, [.zero])
    | 7, .zero => (8, [.one])
    | 7, .one => (3, [.zero, .one])
    | _, .zero => (2, [])
    | _, .one => (1, [.one])
  start := 2
  finalOut q :=
    match q.val with
    | 0 => []
    | 1 => [.zero, .one]
    | 2 => []
    | 3 => [.one]
    | 4 => [.one, .zero, .one]
    | 5 => []
    | 6 => [.one, .one]
    | 7 => [.one]
    | _ => []

/-- **Choffrut Simplification Identity** (Section 4.5): `simplifiedWeightThreeHalfNAF` is
transition-for-transition and final-output-for-final-output equal to pushing
`weightThreeHalfLCP` along `rawWeightThreeHalfNAF` and relabeling by `weightThreeHalfPerm`. -/
theorem simplifiedWeightThreeHalfNAF_eq_pushPrefixes_relabel :
    simplifiedWeightThreeHalfNAF =
      (rawWeightThreeHalfNAF.pushPrefixes weightThreeHalfLCP).relabel weightThreeHalfPerm := by
  have hstep : simplifiedWeightThreeHalfNAF.step =
      ((rawWeightThreeHalfNAF.pushPrefixes weightThreeHalfLCP).relabel
        weightThreeHalfPerm).step := by
    funext q b
    revert q b
    decide
  have hfinal : simplifiedWeightThreeHalfNAF.finalOut =
      ((rawWeightThreeHalfNAF.pushPrefixes weightThreeHalfLCP).relabel
        weightThreeHalfPerm).finalOut := by
    funext q
    revert q
    decide
  have hstart : simplifiedWeightThreeHalfNAF.start =
      ((rawWeightThreeHalfNAF.pushPrefixes weightThreeHalfLCP).relabel
        weightThreeHalfPerm).start := rfl
  cases h1 : simplifiedWeightThreeHalfNAF
  cases h2 : (rawWeightThreeHalfNAF.pushPrefixes weightThreeHalfLCP).relabel weightThreeHalfPerm
  rw [h1, h2] at hstep hstart hfinal
  dsimp only at hstep hstart hfinal
  rw [hstep, hstart, hfinal]

/-- **Hamming-Weight Equivalence of Simplified `W`** (Section 4.5): for every binary input `w`,
`simplifiedWeightThreeHalfNAF.transduce w` equals `rawWeightThreeHalfNAF.transduce w`, and the
sum of its output digits equals `hammingWeightExtended (threeHalfNAFTransducer.transduce w)`. -/
theorem sum_valNat_simplifiedWeightThreeHalfNAF (w : List BitDigit) :
    simplifiedWeightThreeHalfNAF.transduce w = rawWeightThreeHalfNAF.transduce w ∧
    ((simplifiedWeightThreeHalfNAF.transduce w).map BitDigit.valNat).sum =
      hammingWeightExtended (threeHalfNAFTransducer.transduce w) := by
  have htrans : simplifiedWeightThreeHalfNAF.transduce w = rawWeightThreeHalfNAF.transduce w := by
    rw [simplifiedWeightThreeHalfNAF_eq_pushPrefixes_relabel, SubseqTransducer.transduce_relabel,
      SubseqTransducer.transduce_pushPrefixes isOnwardPrefix_weightThreeHalfLCP]
  refine ⟨htrans, ?_⟩
  rw [htrans, transduce_rawWeightThreeHalfNAF_eq_comp, SubseqTransducer.transduce_comp,
    sum_valNat_weightExtendedTransducer]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness instantiating `threeHalfNAFTransducer`, `threeHalfNAFDFA`,
`isMinimalDFA_threeHalfNAFDFA`, `threeHalfNAFWordCount`, and `simplifiedWeightThreeHalfNAF`. -/
theorem witness_section4_three_half_naf :
    threeHalfNAFTransducer.transduce binary14 ∈ threeHalfNAFDFA.accepts ∧
    IsMinimalDFA threeHalfNAFDFA ∧
    threeHalfNAFWordCount 6 = 8 ∧
    ((simplifiedWeightThreeHalfNAF.transduce binary14).map BitDigit.valNat).sum = 4 := by
  refine ⟨?_, isMinimalDFA_threeHalfNAFDFA, ?_, ?_⟩
  · rw [accepts_threeHalfNAFDFA]
    exact ⟨binary14, rfl⟩
  · exact threeHalfNAFWordCount_initial_and_sum_six.2.2.2.2.2.2.1
  · rw [(sum_valNat_simplifiedWeightThreeHalfNAF binary14).1]
    exact rawWeightThreeHalfNAF_binary14.2.2

end Papers.arxiv_1404_7458
