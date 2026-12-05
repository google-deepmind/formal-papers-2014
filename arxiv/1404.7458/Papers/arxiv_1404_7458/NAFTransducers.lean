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

public import Papers.arxiv_1404_7458.AutomataLanguages
public import Papers.arxiv_1404_7458.Transducers

/-!
# Three Constructions of the Non-Adjacent Form Transducer and Bellman–Ford Optimality

This module formalizes Section 1 (Figure 2) and all of Section 3 (Sections 3.1–3.6) of
Heuberger, Krenn, and Kropf (`arXiv:1404.7458v4`):

1. **Manual NAF transducer** (`nafManualDet`, `nafSubseq`, Sections 1, 3.1, and 3.2):
   Figure 2 (`NAF0`/`NAF1`), `process` vs `evalAccepted` on `14`, and `withFinalWordOut`.
2. **Transition-function NAF transducers** (`nafAlgoSubseq`, `nafAllSubseq`, Section 3.3,
   Figure 4): exact equality `nafAlgoSubseq = nafSubseq`, subgraph embedding into the
   6-state signed-binary transducer `nafAllSubseq`, and full value + NAF correctness.
3. **Output projection** (`outputLanguage_nafAllSubseq_eq`, Section 3.4): right-inverse
   identity `nafAllSubseq.transduce (w ++ [0]) = w` on NAF words and exact language
   equality `nafAllSubseq.outputLanguage = nafCompleteDFA.accepts`.
4. **Bellman–Ford shortest paths and global Hamming weight optimality** (`nafAllShortestDist`,
   `hammingWeight_intToCanonicalNAF_le`, Section 3.5): exact shortest-path weights from `I`
   (`{I: 0, 0: 0, 1: 1, 2: 1, -1: 1, -2: 1}`) and proof that NAF minimizes Hamming weight
   among all signed-binary expansions over `{-1, 0, 1}` of every integer `n : ℤ`.
5. **Chang–Tsao-Wu difference construction** (`tripleSubseq`, `combined3nN`, `naf3Subseq`,
   Section 3.6): multiplication-by-3 transducer, Cartesian product with `Id`, componentwise
   subtraction, and proof that `(3n/2) - (n/2)` produces a valid NAF of `n`.
-/

@[expose] public section

namespace Papers.arxiv_1404_7458

/-! ### Sections 1 (Figure 2), 3.1, and 3.2: Manual NAF transducer and `with_final_word_out` -/

/-- Four-state carrier `{I, 0, 1, 2}` of `NAF0` (Figure 2) and `NAF1` (Section 3.1). -/
inductive NAFManualState : Type
  | init : NAFManualState
  | s0 : NAFManualState
  | s1 : NAFManualState
  | s2 : NAFManualState
  deriving DecidableEq, Repr, Inhabited

instance : Fintype NAFManualState where
  elems := {.init, .s0, .s1, .s2}
  complete q := by
    cases q
    · simp
    · simp
    · simp
    · simp

/-- Manual deterministic transducer `NAF0` / `NAF1` (Figure 2 and Section 3.1, citing
Heuberger–Prodinger 2006, Figure 2). -/
def nafManualDet : DetTransducer BitDigit SignedBit NAFManualState where
  step q b :=
    match q, b with
    | .init, .zero => (.s0, [])
    | .init, .one => (.s1, [])
    | .s0, .zero => (.s0, [.zero])
    | .s0, .one => (.s1, [.zero])
    | .s1, .zero => (.s0, [.posOne])
    | .s1, .one => (.s2, [.negOne])
    | .s2, .zero => (.s1, [.zero])
    | .s2, .one => (.s2, [.zero])
  start := .init
  isAccept q := q == .s0

/-- Padding zero counts reaching final state `.s0` in `nafManualDet` (Section 3.2). -/
def nafManualPadSteps : NAFManualState → ℕ
  | .init => 1
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2

/-- Subsequential transducer `NAF = NAF1.with_final_word_out(0)` (Section 3.2). -/
def nafSubseq : SubseqTransducer BitDigit SignedBit NAFManualState :=
  nafManualDet.withFinalWordOut .zero nafManualPadSteps

/-- Section 1 (Figure 2) trace: input `[0, 1, 1, 1, 0, 0]` is accepted in state `0` and
writes `[0, -1, 0, 0, 1]`. -/
theorem nafManualDet_fig2_trace :
    nafManualDet.process [.zero, .one, .one, .one, .zero, .zero] = (true, .s0, naf14) := rfl

/-- Section 3.2 examples on `14 = [0, 1, 1, 1]`:
1. Unpadded `evalAccepted` returns `none` (`ValueError: Invalid input sequence`);
2. `process([0, 1, 1, 1]) = (false, s2, [0, -1, 0])`;
3. Appending `[0, 0, 0]` yields `[0, -1, 0, 0, 1, 0]`;
4. Subsequential `nafSubseq` on `[0, 1, 1, 1]` directly yields `[0, -1, 0, 0, 1]`. -/
theorem nafManual_section32_fourteen_examples :
    nafManualDet.evalAccepted binary14 = none ∧
    nafManualDet.process binary14 = (false, .s2, [.zero, .negOne, .zero]) ∧
    nafManualDet.evalAccepted (binary14 ++ [.zero, .zero, .zero]) =
      some [.zero, .negOne, .zero, .zero, .posOne, .zero] ∧
    nafSubseq.transduce binary14 = naf14 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Section 3.3: Transition-function transducers `NAF2` and `NAF_all` (Figure 4) -/

/-- Six-state carrier `{I, -2, -1, 0, 1, 2}` of `NAF_all` (Figure 4, Section 3.3). -/
inductive NAFAllState : Type
  | init : NAFAllState
  | sm2 : NAFAllState
  | sm1 : NAFAllState
  | s0 : NAFAllState
  | s1 : NAFAllState
  | s2 : NAFAllState
  deriving DecidableEq, Repr, Inhabited

instance : Fintype NAFAllState where
  elems := {.init, .sm2, .sm1, .s0, .s1, .s2}
  complete q := by
    cases q
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp

/-- Integer carry encoded by each non-initial state of `NAF_all`. -/
def NAFAllState.carryInt : NAFAllState → ℤ
  | .init => 0
  | .sm2 => -2
  | .sm1 => -1
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2

/-- Encodes a carry integer in `{-2, -1, 0, 1, 2}` back into `NAFAllState`. -/
def NAFAllState.ofCarryInt (c : ℤ) : NAFAllState :=
  if c = -2 then .sm2
  else if c = -1 then .sm1
  else if c = 0 then .s0
  else if c = 1 then .s1
  else .s2

/-- Algorithmic transition function `NAF_transition(state_from, read)` (Section 3.3,
lines 1028–1041): inspects `(2 * read + carry) mod 4` to choose output digit `write ∈ {-1, 0, 1}`
and updates `state_to = (current - write) / 2`. -/
def nafTransitionStep (q : NAFAllState) (read : SignedBit) : NAFAllState × List SignedBit :=
  match q with
  | .init =>
    (NAFAllState.ofCarryInt read.toInt, [])
  | _ =>
    let current : ℤ := 2 * read.toInt + q.carryInt
    let write : SignedBit :=
      if current % 2 = 0 then .zero
      else if current % 4 = 1 then .posOne
      else .negOne
    let nextCarry : ℤ := (current - write.toInt) / 2
    (NAFAllState.ofCarryInt nextCarry, [write])

/-- Embeds the 4 reachable binary states `NAFManualState` into `NAFAllState`. -/
def NAFManualState.toAllState : NAFManualState → NAFAllState
  | .init => .init
  | .s0 => .s0
  | .s1 => .s1
  | .s2 => .s2

/-- Projection back from `{I, 0, 1, 2}` onto `NAFManualState` for `NAF2` on `{0, 1}`. -/
def NAFAllState.toManualState : NAFAllState → NAFManualState
  | .init => .init
  | .s0 => .s0
  | .s1 => .s1
  | .s2 => .s2
  | .sm1 => .s0
  | .sm2 => .s0

/-- Algorithmic binary transducer `NAF2` built from `nafTransitionStep` on `{0, 1}`
(Section 3.3, lines 1048–1051). -/
def nafAlgoDet : DetTransducer BitDigit SignedBit NAFManualState where
  step q b :=
    let res := nafTransitionStep q.toAllState (SignedBit.ofBitDigit b)
    (res.1.toManualState, res.2)
  start := .init
  isAccept q := q == .s0

/-- Subsequential `NAF2` via `with_final_word_out(0)`. -/
def nafAlgoSubseq : SubseqTransducer BitDigit SignedBit NAFManualState :=
  nafAlgoDet.withFinalWordOut .zero nafManualPadSteps

/-- **Section 3.3 Identity (`NAF == NAF2 == True`)**: the transition-function transducer
`nafAlgoSubseq` is transition-by-transition and final-output-by-final-output equal to
`nafSubseq`. -/
theorem nafAlgoSubseq_eq_nafSubseq : nafAlgoSubseq = nafSubseq := by
  have hstep : nafAlgoDet.step = nafManualDet.step := by
    funext q b
    cases q
    · cases b
      · decide
      · decide
    · cases b
      · decide
      · decide
    · cases b
      · decide
      · decide
    · cases b
      · decide
      · decide
  have hdet : nafAlgoDet = nafManualDet :=
    congrArg (fun s => DetTransducer.mk s .init (fun q => q == .s0)) hstep
  unfold nafAlgoSubseq nafSubseq
  rw [hdet]

/-- Full 6-state deterministic signed-binary transducer before `withFinalWordOut`. -/
def nafAllDet : DetTransducer SignedBit SignedBit NAFAllState where
  step := nafTransitionStep
  start := .init
  isAccept q := q == .s0

/-- Padding zero counts reaching `.s0` from each state of `nafAllDet`. -/
def nafAllPadSteps : NAFAllState → ℕ
  | .init => 1
  | .s0 => 0
  | .s1 => 1
  | .sm1 => 1
  | .s2 => 2
  | .sm2 => 2

/-- Six-state subsequential transducer `NAF_all` on `{-1, 0, 1}` (Figure 4, Section 3.3). -/
def nafAllSubseq : SubseqTransducer SignedBit SignedBit NAFAllState :=
  nafAllDet.withFinalWordOut .zero nafAllPadSteps

/-- Subgraph embedding theorem (Section 3.3, lines 1070–1074): `nafSubseq` is a sub-transducer
of `nafAllSubseq` along `{0, 1} ↪ {-1, 0, 1}`. -/
theorem nafAllSubseq_map_ofBitDigit (w : List BitDigit) :
    nafAllSubseq.transduce (w.map SignedBit.ofBitDigit) = nafSubseq.transduce w := by
  suffices ∀ q : NAFManualState,
      nafAllSubseq.transduceFrom q.toAllState (w.map SignedBit.ofBitDigit) =
        nafSubseq.transduceFrom q w from
    this .init
  induction w with
  | nil =>
    intro q
    cases q
    · decide
    · decide
    · decide
    · decide
  | cons b bs ih =>
    intro q
    rw [List.map_cons, SubseqTransducer.transduceFrom_cons, SubseqTransducer.transduceFrom_cons]
    have hstep : nafAllSubseq.step q.toAllState (SignedBit.ofBitDigit b) =
        ((nafSubseq.step q b).1.toAllState, (nafSubseq.step q b).2) := by
      cases q
      · cases b
        · decide
        · decide
      · cases b
        · decide
        · decide
      · cases b
        · decide
        · decide
      · cases b
        · decide
        · decide
    rw [hstep, ih (nafSubseq.step q b).1]

private theorem nafAll_step_eval_carry (q : NAFAllState) (hq : q ≠ .init) (r : SignedBit) :
    let res := nafAllSubseq.step q r
    res.1 ≠ .init ∧ res.2.length = 1 ∧
      evalSignedBits res.2 + 2 * res.1.carryInt = q.carryInt + 2 * r.toInt := by
  cases q
  · contradiction
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide

private theorem evalSignedBits_nafAll_from_carry (q : NAFAllState) (hq : q ≠ .init)
    (w : List SignedBit) :
    evalSignedBits (nafAllSubseq.transduceFrom q w) = q.carryInt + 2 * evalSignedBits w := by
  induction w generalizing q with
  | nil =>
    cases q
    · contradiction
    · decide
    · decide
    · decide
    · decide
    · decide
  | cons r rs ih =>
    rw [SubseqTransducer.transduceFrom_cons, evalSignedBits_cons]
    have hst := nafAll_step_eval_carry q hq r
    dsimp only at hst
    rcases hout : (nafAllSubseq.step q r).2 with _ | ⟨d, _ | _⟩
    · rw [hout] at hst
      exact absurd hst.2.1 (by decide)
    · have hrel := hst.2.2
      rw [hout, evalSignedBits_cons, evalSignedBits_nil, mul_zero, add_zero] at hrel
      rw [List.singleton_append, evalSignedBits_cons, ih (nafAllSubseq.step q r).1 hst.1]
      linarith
    · rw [hout] at hst
      simp only [List.length_cons, Nat.add_eq_right, reduceCtorEq] at hst
      exact False.elim hst.2.1

/-- **Value Preservation of `NAF_all`** (Section 3.3): for every signed-binary word `w`,
`nafAllSubseq.transduce w` evaluates to the exact same integer as `w`. -/
theorem evalSignedBits_nafAllSubseq (w : List SignedBit) :
    evalSignedBits (nafAllSubseq.transduce w) = evalSignedBits w := by
  cases w with
  | nil => rfl
  | cons r rs =>
    rw [SubseqTransducer.transduce_def]
    have hstart : nafAllSubseq.start = .init := rfl
    rw [hstart, SubseqTransducer.transduceFrom_cons, evalSignedBits_cons]
    have hinit : nafAllSubseq.step .init r = (NAFAllState.ofCarryInt r.toInt, []) ∧
        NAFAllState.ofCarryInt r.toInt ≠ .init ∧
        (NAFAllState.ofCarryInt r.toInt).carryInt = r.toInt := by
      cases r
      · decide
      · decide
      · decide
    rw [hinit.1, List.nil_append,
      evalSignedBits_nafAll_from_carry _ hinit.2.1 rs, hinit.2.2]

private def IsEvenCarryState : NAFAllState → Prop
  | .sm2 => True
  | .s0 => True
  | .s2 => True
  | _ => False

private theorem isNAFWord_nafAll_from_state (w : List SignedBit) :
    ∀ q : NAFAllState,
      IsNAFWord (nafAllSubseq.transduceFrom q w) ∧
      (IsEvenCarryState q →
        nafAllSubseq.transduceFrom q w = [] ∨
          ∃ rest, nafAllSubseq.transduceFrom q w = .zero :: rest) := by
  induction w with
  | nil =>
    intro q
    cases q
    · exact ⟨by decide, fun h => False.elim h⟩
    · exact ⟨by decide, fun _ => Or.inr ⟨[.negOne], rfl⟩⟩
    · exact ⟨by decide, fun h => False.elim h⟩
    · exact ⟨by decide, fun _ => Or.inl rfl⟩
    · exact ⟨by decide, fun h => False.elim h⟩
    · exact ⟨by decide, fun _ => Or.inr ⟨[.posOne], rfl⟩⟩
  | cons r rs ih =>
    intro q
    rw [SubseqTransducer.transduceFrom_cons]
    cases q with
    | init =>
      have h0 : (nafAllSubseq.step .init r).2 = [] := by
        cases r
        · rfl
        · rfl
        · rfl
      rw [h0, List.nil_append]
      exact ⟨(ih (nafAllSubseq.step .init r).1).1, fun h => False.elim h⟩
    | sm2 =>
      have h0 : (nafAllSubseq.step .sm2 r).2 = [.zero] := by
        cases r
        · decide
        · decide
        · decide
      rw [h0, List.singleton_append]
      exact ⟨isNAFWord_zero_cons (ih _).1, fun _ => Or.inr ⟨_, rfl⟩⟩
    | s0 =>
      have h0 : (nafAllSubseq.step .s0 r).2 = [.zero] := by
        cases r
        · decide
        · decide
        · decide
      rw [h0, List.singleton_append]
      exact ⟨isNAFWord_zero_cons (ih _).1, fun _ => Or.inr ⟨_, rfl⟩⟩
    | s2 =>
      have h0 : (nafAllSubseq.step .s2 r).2 = [.zero] := by
        cases r
        · decide
        · decide
        · decide
      rw [h0, List.singleton_append]
      exact ⟨isNAFWord_zero_cons (ih _).1, fun _ => Or.inr ⟨_, rfl⟩⟩
    | sm1 =>
      have hev : (∃ d : SignedBit, (nafAllSubseq.step .sm1 r).2 = [d]) ∧
          IsEvenCarryState (nafAllSubseq.step .sm1 r).1 := by
        cases r
        · exact ⟨⟨.posOne, by decide⟩, trivial⟩
        · exact ⟨⟨.negOne, by decide⟩, trivial⟩
        · exact ⟨⟨.posOne, by decide⟩, trivial⟩
      rcases hev with ⟨⟨d, hd⟩, heven⟩
      rw [hd, List.singleton_append]
      have hsub := ih (nafAllSubseq.step .sm1 r).1
      refine ⟨?_, fun h => False.elim h⟩
      rcases hsub.2 heven with hnil | ⟨rest, hcons⟩
      · rw [hnil]
        exact isNAFWord_singleton d
      · rw [hcons]
        exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, hcons ▸ hsub.1⟩
    | s1 =>
      have hev : (∃ d : SignedBit, (nafAllSubseq.step .s1 r).2 = [d]) ∧
          IsEvenCarryState (nafAllSubseq.step .s1 r).1 := by
        cases r
        · exact ⟨⟨.negOne, by decide⟩, trivial⟩
        · exact ⟨⟨.posOne, by decide⟩, trivial⟩
        · exact ⟨⟨.negOne, by decide⟩, trivial⟩
      rcases hev with ⟨⟨d, hd⟩, heven⟩
      rw [hd, List.singleton_append]
      have hsub := ih (nafAllSubseq.step .s1 r).1
      refine ⟨?_, fun h => False.elim h⟩
      rcases hsub.2 heven with hnil | ⟨rest, hcons⟩
      · rw [hnil]
        exact isNAFWord_singleton d
      · rw [hcons]
        exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, hcons ▸ hsub.1⟩

/-- **Non-Adjacency Correctness of `NAF_all`** (Section 3.3): `nafAllSubseq.transduce w` is a
valid Non-Adjacent Form word for every input `w : List SignedBit`. -/
theorem isNAFWord_nafAllSubseq (w : List SignedBit) :
    IsNAFWord (nafAllSubseq.transduce w) :=
  (isNAFWord_nafAll_from_state w .init).1

/-- Complete correctness of binary `nafSubseq` (`NAF` in Section 3.2): outputs a valid NAF
evaluating to `evalBitDigits w`. -/
theorem nafSubseq_correct (w : List BitDigit) :
    IsNAFWord (nafSubseq.transduce w) ∧
      evalSignedBits (nafSubseq.transduce w) = evalBitDigits w := by
  rw [← nafAllSubseq_map_ofBitDigit]
  exact ⟨isNAFWord_nafAllSubseq _,
    (evalSignedBits_nafAllSubseq _).trans (evalSignedBits_map_ofBitDigit w)⟩

/-! ### Section 3.4: Output projection `NAF_language4` equals `NAF_language` -/

private def stateOfSignedBit : SignedBit → NAFAllState
  | .negOne => .sm1
  | .zero => .s0
  | .posOne => .s1

private theorem nafAll_right_inverse_aux :
    ∀ (w : List SignedBit) (d : SignedBit),
      IsNAFWord (d :: w) →
        nafAllSubseq.transduceFrom (stateOfSignedBit d) (w ++ [.zero]) = d :: w := by
  intro w
  induction w with
  | nil =>
    intro d _
    cases d
    · decide
    · decide
    · decide
  | cons d₂ ws ih =>
    intro d₁ hnaf
    have hpair := isNAFWord_cons_cons.mp hnaf
    rw [List.cons_append, SubseqTransducer.transduceFrom_cons]
    rcases hpair.1 with rfl | rfl
    · have hstep : nafAllSubseq.step (stateOfSignedBit .zero) d₂ =
          (stateOfSignedBit d₂, [.zero]) := by
        cases d₂
        · decide
        · decide
        · decide
      rw [hstep, List.singleton_append, ih d₂ hpair.2]
    · have hstep : nafAllSubseq.step (stateOfSignedBit d₁) .zero =
          (stateOfSignedBit .zero, [d₁]) := by
        cases d₁
        · decide
        · decide
        · decide
      rw [hstep, List.singleton_append, ih .zero hpair.2]

/-- Every NAF word `w` is fixed by `nafAllSubseq` upon appending one trailing zero `w ++ [0]`. -/
theorem nafAllSubseq_transduce_append_zero {w : List SignedBit} (hw : IsNAFWord w) :
    nafAllSubseq.transduce (w ++ [.zero]) = w := by
  cases w with
  | nil => decide
  | cons d ds =>
    rw [SubseqTransducer.transduce_def]
    have hstart : nafAllSubseq.start = .init := rfl
    rw [hstart, List.cons_append, SubseqTransducer.transduceFrom_cons]
    have hinit : nafAllSubseq.step .init d = (stateOfSignedBit d, []) := by
      cases d
      · decide
      · decide
      · decide
    rw [hinit, List.nil_append]
    exact nafAll_right_inverse_aux ds d hw

/-- **Section 3.4 Theorem (`NAF_language4.is_equivalent(NAF_language) == True`)**: the output
language of `nafAllSubseq` equals `nafCompleteDFA.accepts`. -/
theorem outputLanguage_nafAllSubseq_eq :
    nafAllSubseq.outputLanguage = nafCompleteDFA.accepts := by
  rw [accepts_nafCompleteDFA]
  ext w
  change (∃ u : List SignedBit, nafAllSubseq.transduce u = w) ↔ IsNAFWord w
  constructor
  · rintro ⟨u, rfl⟩
    exact isNAFWord_nafAllSubseq u
  · intro hw
    exact ⟨w ++ [.zero], nafAllSubseq_transduce_append_zero hw⟩

/-! ### Section 3.5: Bellman–Ford shortest paths and global Hamming weight minimality -/

/-- Edge weight `weight(word_in) - weight(word_out)` of the directed graph `G` of `NAF_all`
(Section 3.5, lines 1136–1140). -/
def nafAllEdgeWeight (q : NAFAllState) (r : SignedBit) : ℤ :=
  (hammingWeightSigned [r] : ℤ) - (hammingWeightSigned (nafAllSubseq.step q r).2 : ℤ)

/-- Accumulated edge weight along an input path `w` starting at state `q` in `G`. -/
def nafAllPathWeight : NAFAllState → List SignedBit → ℤ
  | _, [] => 0
  | q, r :: rs => nafAllEdgeWeight q r + nafAllPathWeight (nafAllSubseq.step q r).1 rs

theorem nafAllPathWeight_eq_weight_diff (q : NAFAllState) (w : List SignedBit) :
    nafAllPathWeight q w =
      (hammingWeightSigned w : ℤ) - (hammingWeightSigned (nafAllSubseq.traceFrom q w).2 : ℤ) := by
  induction w generalizing q with
  | nil => simp [nafAllPathWeight]
  | cons r rs ih =>
    unfold nafAllPathWeight nafAllEdgeWeight
    rw [ih (nafAllSubseq.step q r).1, SubseqTransducer.traceFrom_cons,
      hammingWeightSigned_append]
    have hcons : [r] ++ rs = r :: rs := rfl
    have hw : hammingWeightSigned (r :: rs) =
        hammingWeightSigned [r] + hammingWeightSigned rs := by
      rw [← hcons, hammingWeightSigned_append]
    rw [hw]
    push_cast
    ring

/-- Bellman–Ford shortest-path distance table `{I: 0, 0: 0, 1: 1, 2: 1, -1: 1, -2: 1}` from
initial state `.init` in `G` (Section 3.5, `@sageinline17`). -/
def nafAllShortestDist : NAFAllState → ℤ
  | .init => 0
  | .s0 => 0
  | .s1 => 1
  | .sm1 => 1
  | .s2 => 1
  | .sm2 => 1

/-- Bellman–Ford relaxation inequality: every transition `(q, r)` in `NAF_all` satisfies
`dist(q) + edgeWeight(q, r) ≥ dist(nextState)`. -/
theorem nafAll_bellmanFord_relaxation (q : NAFAllState) (r : SignedBit) :
    nafAllShortestDist (nafAllSubseq.step q r).1 ≤
      nafAllShortestDist q + nafAllEdgeWeight q r := by
  cases q
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide
  · cases r
    · decide
    · decide
    · decide

/-- Bellman–Ford path lower bound: every path `w` starting at state `q` in `NAF_all` satisfies
`dist(endState) ≤ dist(q) + pathWeight(q, w)`. -/
theorem nafAll_bellmanFord_path_lower_bound (q : NAFAllState) (w : List SignedBit) :
    nafAllShortestDist (nafAllSubseq.traceFrom q w).1 ≤
      nafAllShortestDist q + nafAllPathWeight q w := by
  induction w generalizing q with
  | nil => simp [nafAllPathWeight]
  | cons r rs ih =>
    unfold nafAllPathWeight
    rw [SubseqTransducer.traceFrom_cons]
    have hrel := nafAll_bellmanFord_relaxation q r
    have hsub := ih (nafAllSubseq.step q r).1
    linarith

/-- **Section 3.5 Shortest-Path Theorem** (`paths = {0: 0, 1: 1, 2: 1, 'I': 0, -2: 1, -1: 1}`,
`paths[-2] == 1`): `nafAllShortestDist q` is both a global lower bound over all paths from
`.init` to `q` and attained by an explicit path from `.init` to `q` (and is nonnegative for
every state `q`). -/
theorem nafAll_shortestPath_from_init (q : NAFAllState) :
    0 ≤ nafAllShortestDist q ∧
    (∀ w : List SignedBit, (nafAllSubseq.traceFrom .init w).1 = q →
      nafAllShortestDist q ≤ nafAllPathWeight .init w) ∧
    (∃ w : List SignedBit, (nafAllSubseq.traceFrom .init w).1 = q ∧
      nafAllPathWeight .init w = nafAllShortestDist q) := by
  refine ⟨?_, ?_, ?_⟩
  · cases q
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · intro w hq
    have hb := nafAll_bellmanFord_path_lower_bound .init w
    rw [hq] at hb
    simpa [nafAllShortestDist] using hb
  · cases q with
    | init => exact ⟨[], rfl, rfl⟩
    | s0 => exact ⟨[.zero], rfl, rfl⟩
    | s1 => exact ⟨[.posOne], rfl, rfl⟩
    | sm1 => exact ⟨[.negOne], rfl, rfl⟩
    | s2 => exact ⟨[.posOne, .posOne], rfl, rfl⟩
    | sm2 => exact ⟨[.negOne, .negOne], rfl, rfl⟩

/-- Explicit check matching Section 3.5 prose (`paths[-2] == 1`). -/
@[simp]
theorem nafAllShortestDist_sm2 : nafAllShortestDist .sm2 = 1 := rfl

private theorem nafAll_finalOut_weight_le_dist (q : NAFAllState) :
    (hammingWeightSigned (nafAllSubseq.finalOut q) : ℤ) ≤ nafAllShortestDist q := by
  cases q
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- **Transducer Weight Dominance** (Section 3.5): for every signed-binary input `w`,
`nafAllSubseq.transduce w` has Hamming weight at most that of `w`. -/
theorem hammingWeightSigned_nafAllSubseq_le (w : List SignedBit) :
    hammingWeightSigned (nafAllSubseq.transduce w) ≤ hammingWeightSigned w := by
  rw [SubseqTransducer.transduce_def, SubseqTransducer.transduceFrom_def]
  have hstart : nafAllSubseq.start = .init := rfl
  rw [hstart, hammingWeightSigned_append]
  have hpath := nafAll_bellmanFord_path_lower_bound .init w
  rw [nafAllPathWeight_eq_weight_diff] at hpath
  have hfin := nafAll_finalOut_weight_le_dist (nafAllSubseq.traceFrom .init w).1
  have hinit0 : nafAllShortestDist .init = 0 := rfl
  rw [hinit0] at hpath
  omega

/-- Strips superfluous trailing zeros from the most-significant end of a `SignedBit` word. -/
def stripTrailingZeros : List SignedBit → List SignedBit
  | [] => []
  | d :: ds =>
    let s := stripTrailingZeros ds
    if d = .zero ∧ s = [] then [] else d :: s

private theorem stripTrailingZeros_props (w : List SignedBit) :
    evalSignedBits (stripTrailingZeros w) = evalSignedBits w ∧
    hammingWeightSigned (stripTrailingZeros w) = hammingWeightSigned w ∧
    (IsNAFWord w → IsCanonicalNAF (stripTrailingZeros w)) := by
  induction w with
  | nil =>
    exact ⟨rfl, rfl, fun _ => isCanonicalNAF_nil⟩
  | cons d ds ih =>
    unfold stripTrailingZeros
    by_cases hcond : d = .zero ∧ stripTrailingZeros ds = []
    · rcases hcond with ⟨rfl, hnil⟩
      have heval_ds : evalSignedBits ds = 0 := by
        have hev := ih.1
        rw [hnil, evalSignedBits_nil] at hev
        exact hev.symm
      have hwt_ds : hammingWeightSigned ds = 0 := by
        have hwt := ih.2.1
        rw [hnil, hammingWeightSigned_nil] at hwt
        exact hwt.symm
      have hite : (if SignedBit.zero = .zero ∧ stripTrailingZeros ds = [] then []
          else SignedBit.zero :: stripTrailingZeros ds) = [] := by
        simp [hnil]
      rw [hite]
      refine ⟨?_, ?_, fun _ => isCanonicalNAF_nil⟩
      · rw [evalSignedBits_nil, evalSignedBits_cons, SignedBit.toInt_zero, heval_ds]
        ring
      · rw [hammingWeightSigned_nil, hammingWeightSigned_cons, hwt_ds]
        rfl
    · have hite : (if d = .zero ∧ stripTrailingZeros ds = [] then []
          else d :: stripTrailingZeros ds) = d :: stripTrailingZeros ds := by
        simp [hcond]
      rw [hite]
      refine ⟨?_, ?_, fun hnaf => ?_⟩
      · rw [evalSignedBits_cons, evalSignedBits_cons, ih.1]
      · rw [hammingWeightSigned_cons, hammingWeightSigned_cons, ih.2.1]
      have hds_naf : IsNAFWord ds := by
        cases ds with
        | nil => exact isNAFWord_nil
        | cons d₂ rest => exact (isNAFWord_cons_cons.mp hnaf).2
      have hcan_sub := ih.2.2 hds_naf
      refine ⟨?_, ?_⟩
      · by_cases hd0 : d = .zero
        · subst hd0
          exact isNAFWord_zero_cons hcan_sub.1
        · cases ds with
          | nil =>
            exact isNAFWord_singleton d
          | cons d₂ rest =>
            have hadj := (isNAFWord_cons_cons.mp hnaf).1
            rcases hadj with rfl | rfl
            · contradiction
            · unfold stripTrailingZeros at hcan_sub ⊢
              by_cases hrest : stripTrailingZeros rest = []
              · simp [hrest]
              · simp only [true_and, hrest, ↓reduceIte] at hcan_sub ⊢
                exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, hcan_sub.1⟩
      · by_cases hs_nil : stripTrailingZeros ds = []
        · rw [hs_nil]
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
          intro hd0
          exact hcond ⟨hd0, hs_nil⟩
        · rw [List.getLast?_cons_of_ne_nil hs_nil]
          exact hcan_sub.2

/-- **Global Optimality of the Non-Adjacent Form** (Section 3.5): for every integer `n : ℤ` and
every signed-binary expansion `w : List SignedBit` evaluating to `n`, the canonical NAF of `n`
achieves minimum possible Hamming weight (`hammingWeightSigned (intToCanonicalNAF n) ≤
hammingWeightSigned w`). -/
theorem hammingWeight_intToCanonicalNAF_le (n : ℤ) (w : List SignedBit)
    (heval : evalSignedBits w = n) :
    hammingWeightSigned (intToCanonicalNAF n) ≤ hammingWeightSigned w := by
  let u := nafAllSubseq.transduce w
  have hu_props := stripTrailingZeros_props u
  have hu_can : IsCanonicalNAF (stripTrailingZeros u) :=
    hu_props.2.2 (isNAFWord_nafAllSubseq w)
  have hu_eval : evalSignedBits (stripTrailingZeros u) = n :=
    hu_props.1.trans ((evalSignedBits_nafAllSubseq w).trans heval)
  have heq : intToCanonicalNAF n = stripTrailingZeros u :=
    canonicalNAF_unique (isCanonicalNAF_intToCanonicalNAF n) hu_can
      ((evalSignedBits_intToCanonicalNAF n).trans hu_eval.symm)
  rw [heq, hu_props.2.1]
  exact hammingWeightSigned_nafAllSubseq_le w

/-! ### Section 3.6: Third construction (`Triple`, `Id`, `Combined_3n_n`, `Minus`, `NAF3`) -/

/-- Deterministic multiplication-by-`3` transducer on binary digits (Section 3.6,
lines 1223–1236), with carry state in `Fin 3` (`{0, 1, 2}`). -/
def tripleDet : DetTransducer BitDigit BitDigit (Fin 3) where
  step q b :=
    let current : ℕ := 3 * b.valNat + q.val
    let write : BitDigit := if current % 2 = 0 then .zero else .one
    let nextCarry : ℕ := current / 2
    (⟨nextCarry % 3, Nat.mod_lt _ (by decide)⟩, [write])
  start := 0
  isAccept q := q == 0

/-- Padding zero counts `0 ↦ 0, 1 ↦ 1, 2 ↦ 2` reaching final state `0` in `tripleDet`. -/
def triplePadSteps (q : Fin 3) : ℕ :=
  q.val

/-- Subsequential multiplication-by-`3` transducer `Triple` (Section 3.6). -/
def tripleSubseq : SubseqTransducer BitDigit BitDigit (Fin 3) :=
  tripleDet.withFinalWordOut .zero triplePadSteps

theorem tripleSubseq_isLetterToLetter : tripleSubseq.IsLetterToLetter := by
  intro q b
  exact ⟨_, rfl⟩

/-- Section 3.6 test (`Triple(14.digits(base=2)) == [0, 1, 0, 1, 0, 1]`, value `42`). -/
theorem tripleSubseq_binary14 :
    tripleSubseq.transduce binary14 = [.zero, .one, .zero, .one, .zero, .one] ∧
      evalBitDigits (tripleSubseq.transduce binary14) = 42 :=
  ⟨rfl, by decide⟩

private theorem evalBitDigits_tripleSubseq_from (q : Fin 3) (w : List BitDigit) :
    evalBitDigits (tripleSubseq.transduceFrom q w) = (q.val : ℤ) + 3 * evalBitDigits w := by
  induction w generalizing q with
  | nil =>
    fin_cases q
    · decide
    · decide
    · decide
  | cons b bs ih =>
    rw [SubseqTransducer.transduceFrom_cons, evalBitDigits_cons]
    have hstep : ∃ (q' : Fin 3) (outBit : BitDigit),
        tripleSubseq.step q b = (q', [outBit]) ∧
          outBit.toInt + 2 * (q'.val : ℤ) = (q.val : ℤ) + 3 * b.toInt := by
      fin_cases q
      · cases b
        · exact ⟨0, .zero, rfl, by decide⟩
        · exact ⟨1, .one, rfl, by decide⟩
      · cases b
        · exact ⟨0, .one, rfl, by decide⟩
        · exact ⟨2, .zero, rfl, by decide⟩
      · cases b
        · exact ⟨1, .zero, rfl, by decide⟩
        · exact ⟨2, .one, rfl, by decide⟩
    rcases hstep with ⟨q', outBit, hst, heq⟩
    rw [hst, List.singleton_append, evalBitDigits_cons, ih q']
    linarith

/-- **Semantic Correctness of `Triple`** (Section 3.6): for every binary word `w`,
`tripleSubseq.transduce w` evaluates in base `2` to `3 * evalBitDigits w`. -/
theorem evalBitDigits_tripleSubseq (w : List BitDigit) :
    evalBitDigits (tripleSubseq.transduce w) = 3 * evalBitDigits w := by
  rw [SubseqTransducer.transduce_def]
  have hstart : tripleSubseq.start = 0 := rfl
  rw [hstart, evalBitDigits_tripleSubseq_from 0 w]
  simp

/-- Synchronous product `Combined_3n_n = Triple.cartesian_product(Id)` (Section 3.6). -/
def combined3nN : SubseqTransducer BitDigit (Option BitDigit × Option BitDigit) (Fin 3 × Unit) :=
  tripleSubseq.cartesianProduct (idSubseqTransducer BitDigit)

/-- Section 3.6 checks on `Combined_3n_n`:
1. `Combined_3n_n(14) = [(0,0), (1,1), (0,1), (1,1), (0,None), (1,None)]` (`@sageinline20`);
2. `final_word_out` of state `(1, ())` is `[(1, None)]` (`@sageinline23`). -/
theorem combined3nN_section36_examples :
    combined3nN.transduce binary14 =
      [(some .zero, some .zero), (some .one, some .one),
       (some .zero, some .one), (some .one, some .one),
       (some .zero, none), (some .one, none)] ∧
    combined3nN.finalOut (1, ()) = [(some .one, none)] :=
  ⟨rfl, rfl⟩

/-- Componentwise difference operator `ZZ(read_3n) - ZZ(read_n)` treating `none` as `0`
(`Minus` in Section 3.6, lines 1277–1282). -/
def minusOptionBit (p : Option BitDigit × Option BitDigit) : SignedBit :=
  let v3 : ℤ := match p.1 with | none => 0 | some b => b.toInt
  let v1 : ℤ := match p.2 with | none => 0 | some b => b.toInt
  if v3 - v1 = -1 then .negOne
  else if v3 - v1 = 1 then .posOne
  else .zero

@[simp]
theorem toInt_minusOptionBit (p : Option BitDigit × Option BitDigit) :
    (minusOptionBit p).toInt =
      (p.1.map BitDigit.toInt).getD 0 - (p.2.map BitDigit.toInt).getD 0 := by
  rcases p with ⟨_ | b₁, _ | b₂⟩
  · rfl
  · cases b₂
    · rfl
    · rfl
  · cases b₁
    · rfl
    · rfl
  · cases b₁
    · cases b₂
      · rfl
      · rfl
    · cases b₂
      · rfl
      · rfl

/-- Composed transducer `Minus(Combined_3n_n)` before state relabeling (Section 3.6). -/
def naf3Composed : SubseqTransducer BitDigit SignedBit ((Fin 3 × Unit) × Unit) :=
  (mapSubseqTransducer minusOptionBit).comp combined3nN

/-- Canonical 3-state relabeling `NAF3 = Minus(Combined_3n_n).relabeled()` on `Fin 3`
(Section 3.6, line 1300). -/
def naf3Subseq : SubseqTransducer BitDigit SignedBit (Fin 3) where
  step q b :=
    if q = 0 then
      match b with
      | .zero => (0, [.zero])
      | .one => (1, [.zero])
    else if q = 1 then
      match b with
      | .zero => (0, [.posOne])
      | .one => (2, [.negOne])
    else
      match b with
      | .zero => (1, [.zero])
      | .one => (2, [.zero])
  start := 0
  finalOut q :=
    if q = 0 then []
    else if q = 1 then [.posOne]
    else [.zero, .posOne]

theorem naf3Subseq_isLetterToLetter : naf3Subseq.IsLetterToLetter := by
  intro q b
  fin_cases q
  · cases b
    · exact ⟨.zero, rfl⟩
    · exact ⟨.zero, rfl⟩
  · cases b
    · exact ⟨.posOne, rfl⟩
    · exact ⟨.negOne, rfl⟩
  · cases b
    · exact ⟨.zero, rfl⟩
    · exact ⟨.zero, rfl⟩

/-- Relabeling equivalence between `naf3Composed` and `naf3Subseq`. -/
theorem transduce_naf3Composed_eq_naf3Subseq (w : List BitDigit) :
    naf3Composed.transduce w = naf3Subseq.transduce w := by
  refine SubseqTransducer.transduce_eq_of_simulation
    (fun p q => p = ((q, ()), ())) rfl ?_ ?_ w
  · rintro _ q b rfl
    fin_cases q
    · cases b
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · cases b
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · cases b
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · rintro _ q rfl
    fin_cases q
    · rfl
    · rfl
    · rfl

/-- Section 3.6 example on `14`: `NAF3(14) = [0, 0, -1, 0, 0, 1]` (`@sageinline24`), starting
at `2^(-1)` (`(1001̄0.0)₂ = 14`). -/
theorem naf3Subseq_binary14 :
    naf3Subseq.transduce binary14 = [.zero, .zero, .negOne, .zero, .zero, .posOne] ∧
      evalShiftedBase2 1 ((naf3Subseq.transduce binary14).map SignedBit.toInt) = 14 := by
  refine ⟨rfl, ?_⟩
  rw [evalShiftedBase2_def]
  have hev : evalBase2 ((naf3Subseq.transduce binary14).map SignedBit.toInt) = 28 := by decide
  rw [hev]
  norm_num

private theorem zipPadNone_map_map {β₁ β₂ γ₁ γ₂ : Type*}
    (f₁ : β₁ → γ₁) (f₂ : β₂ → γ₂) (u : List β₁) (v : List β₂) :
    zipPadNone (u.map f₁) (v.map f₂) =
      (zipPadNone u v).map (fun p => (p.1.map f₁, p.2.map f₂)) := by
  induction u generalizing v with
  | nil =>
    simp [zipPadNone_nil_left, List.map_map]
  | cons x xs ih =>
    cases v with
    | nil =>
      simp [zipPadNone_cons_nil, List.map_map]
    | cons y ys =>
      simp [zipPadNone_cons_cons, ih ys]

private theorem isNAFWord_naf3Subseq_from (w : List BitDigit) :
    ∀ q : Fin 3,
      IsNAFWord (naf3Subseq.transduceFrom q w) ∧
      ((q = 0 ∨ q = 2) →
        naf3Subseq.transduceFrom q w = [] ∨
          ∃ rest, naf3Subseq.transduceFrom q w = .zero :: rest) := by
  induction w with
  | nil =>
    intro q
    fin_cases q
    · exact ⟨by decide, fun _ => Or.inl rfl⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun _ => Or.inr ⟨[.posOne], rfl⟩⟩
  | cons b bs ih =>
    intro q
    rw [SubseqTransducer.transduceFrom_cons]
    fin_cases q
    · cases b
      · exact ⟨isNAFWord_zero_cons (ih 0).1, fun _ => Or.inr ⟨_, rfl⟩⟩
      · exact ⟨isNAFWord_zero_cons (ih 1).1, fun _ => Or.inr ⟨_, rfl⟩⟩
    · cases b
      · have hsub := ih 0
        refine ⟨?_, fun h => absurd h (by decide)⟩
        rcases hsub.2 (Or.inl rfl) with hnil | ⟨rest, hcons⟩
        · change IsNAFWord ([SignedBit.posOne] ++ naf3Subseq.transduceFrom 0 bs)
          rw [hnil]
          exact isNAFWord_singleton .posOne
        · change IsNAFWord ([SignedBit.posOne] ++ naf3Subseq.transduceFrom 0 bs)
          rw [hcons]
          exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, hcons ▸ hsub.1⟩
      · have hsub := ih 2
        refine ⟨?_, fun h => absurd h (by decide)⟩
        rcases hsub.2 (Or.inr rfl) with hnil | ⟨rest, hcons⟩
        · change IsNAFWord ([SignedBit.negOne] ++ naf3Subseq.transduceFrom 2 bs)
          rw [hnil]
          exact isNAFWord_singleton .negOne
        · change IsNAFWord ([SignedBit.negOne] ++ naf3Subseq.transduceFrom 2 bs)
          rw [hcons]
          exact isNAFWord_cons_cons.mpr ⟨Or.inr rfl, hcons ▸ hsub.1⟩
    · cases b
      · exact ⟨isNAFWord_zero_cons (ih 1).1, fun _ => Or.inr ⟨_, rfl⟩⟩
      · exact ⟨isNAFWord_zero_cons (ih 2).1, fun _ => Or.inr ⟨_, rfl⟩⟩

/-- **Chang–Tsao-Wu / van Lint Theorem** (Section 3.6, citing Chang–Tsao-Wu 1968 and van Lint
Theorem 10.2.4): subtracting the binary expansion of `n` from that of `3n` via `naf3Subseq`
produces a valid Non-Adjacent Form evaluating to `3n - n = 2n` (so dividing by `2`, i.e.
starting at digit weight `1/2`, yields the Non-Adjacent Form of `n`). -/
theorem naf3Subseq_chang_tsao_wu (w : List BitDigit) :
    IsNAFWord (naf3Subseq.transduce w) ∧
    evalSignedBits (naf3Subseq.transduce w) = 2 * evalBitDigits w ∧
    evalShiftedBase2 1 ((naf3Subseq.transduce w).map SignedBit.toInt) =
      (evalBitDigits w : ℚ) := by
  have hev : evalSignedBits (naf3Subseq.transduce w) = 2 * evalBitDigits w := by
    rw [← transduce_naf3Composed_eq_naf3Subseq, evalSignedBits_def]
    unfold naf3Composed combined3nN
    rw [SubseqTransducer.transduce_comp, transduce_mapSubseqTransducer,
      SubseqTransducer.transduce_cartesianProduct tripleSubseq_isLetterToLetter
        (fun _ b => ⟨b, rfl⟩),
      transduce_idSubseqTransducer, List.map_map]
    have hmap : ((zipPadNone (tripleSubseq.transduce w) w).map
        (SignedBit.toInt ∘ minusOptionBit)) =
        (zipPadNone ((tripleSubseq.transduce w).map BitDigit.toInt) (w.map BitDigit.toInt)).map
          (fun p => p.1.getD 0 - p.2.getD 0) := by
      rw [zipPadNone_map_map, List.map_map]
      congr 1
      funext p
      exact toInt_minusOptionBit p
    rw [hmap, evalBase2_map_sub_zipPadNone]
    change evalBitDigits (tripleSubseq.transduce w) - evalBitDigits w = 2 * evalBitDigits w
    rw [evalBitDigits_tripleSubseq]
    ring
  refine ⟨(isNAFWord_naf3Subseq_from w 0).1, hev, ?_⟩
  rw [evalShiftedBase2_def]
  change (evalSignedBits (naf3Subseq.transduce w) : ℚ) / (2 : ℚ) ^ 1 = (evalBitDigits w : ℚ)
  rw [hev]
  push_cast
  ring

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness exercising all three Section 3 NAF transducers (`nafSubseq`,
`nafAlgoSubseq`, `naf3Subseq`), Bellman–Ford optimality, and strict weight reduction on `14`. -/
theorem witness_section3_three_naf_constructions :
    nafSubseq.transduce binary14 = naf14 ∧
    nafAlgoSubseq.transduce binary14 = naf14 ∧
    naf3Subseq.transduce binary14 = .zero :: naf14 ∧
    hammingWeightSigned (intToCanonicalNAF 14) < hammingWeightBits binary14 := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [nafAlgoSubseq_eq_nafSubseq]
    rfl
  · rw [intToCanonicalNAF_fourteen]
    decide

end Papers.arxiv_1404_7458
