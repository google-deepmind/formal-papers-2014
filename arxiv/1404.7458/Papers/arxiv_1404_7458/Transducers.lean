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

public import Mathlib.Computability.Language
public import Papers.arxiv_1404_7458.DigitExpansions

/-!
# Finite-State and Subsequential Transducers

This module formalizes the general theory of deterministic finite-state transducers and
subsequential transducers (Schützenberger 1977) used across Sections 1, 3, and 4 of
Heuberger, Krenn, and Kropf (`arXiv:1404.7458v4`).

## Main declarations

* `DetTransducer`, `DetTransducer.process`, `DetTransducer.evalAccepted`: deterministic
  transducers with accepting states, modeling step-by-step output accumulation and
  `(accepted, stop_state, word_out)` triples (Sections 1 and 3.1–3.2).
* `SubseqTransducer`, `DetTransducer.withFinalWordOut`: subsequential transducers appending
  state-dependent final output words (`with_final_word_out`, Section 3.2).
* `idSubseqTransducer`, `mapSubseqTransducer`, `zipPadNone`,
  `SubseqTransducer.cartesianProduct`, `SubseqTransducer.comp`: identity, pointwise
  operator, synchronous Cartesian product (with `Option` padding on final outputs), and
  transducer composition, together with exact semantic preservation theorems (Sections 3.6
  and 4.2).
* `SubseqTransducer.IsOnwardPrefix`, `SubseqTransducer.pushPrefixes`,
  `minUnaryTransducerA`, `minUnaryTransducerB`,
  `exists_nonisomorphic_minimal_subseqTransducers`: Choffrut onward prefix-pushing
  simplification and concrete proof that minimal subsequential transducers without initial
  output need not be unique up to state isomorphism (Section 4.5, Choffrut 2003).
-/

@[expose] public section

namespace Papers.arxiv_1404_7458

/-! ### Deterministic transducers with accepting states (`process`) -/

/-- A deterministic finite-state transducer over input alphabet `α`, output alphabet `β`, and
state type `σ`, with explicit Boolean acceptance predicate `isAccept : σ → Bool`. -/
structure DetTransducer (α : Type*) (β : Type*) (σ : Type*) where
  /-- Transition function mapping `(state, input)` to `(next_state, word_out)`. -/
  step : σ → α → σ × List β
  /-- Initial state. -/
  start : σ
  /-- Boolean indicator of final (accepting) states. -/
  isAccept : σ → Bool

namespace DetTransducer

variable {α β σ : Type*}

/-- Runs `D` from state `q` on input `w`, returning `(final_state, accumulated_output)`. -/
def traceFrom (D : DetTransducer α β σ) : σ → List α → σ × List β
  | q, [] => (q, [])
  | q, a :: as =>
    let res₁ := D.step q a
    let res₂ := traceFrom D res₁.1 as
    (res₂.1, res₁.2 ++ res₂.2)

@[simp]
theorem traceFrom_nil (D : DetTransducer α β σ) (q : σ) :
    D.traceFrom q [] = (q, []) := rfl

@[simp]
theorem traceFrom_cons (D : DetTransducer α β σ) (q : σ) (a : α) (as : List α) :
    D.traceFrom q (a :: as) =
      ((D.traceFrom (D.step q a).1 as).1,
        (D.step q a).2 ++ (D.traceFrom (D.step q a).1 as).2) := rfl

theorem traceFrom_append (D : DetTransducer α β σ) (q : σ) (u v : List α) :
    D.traceFrom q (u ++ v) =
      ((D.traceFrom (D.traceFrom q u).1 v).1,
        (D.traceFrom q u).2 ++ (D.traceFrom (D.traceFrom q u).1 v).2) := by
  induction u generalizing q with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, traceFrom_cons, ih, List.append_assoc]

/-- Models `D.process(w)` (Section 3.2): returns `(accepted, stop_state, output_word)`. -/
def process (D : DetTransducer α β σ) (w : List α) : Bool × σ × List β :=
  let res := D.traceFrom D.start w
  (D.isAccept res.1, res.1, res.2)

/-- Partial transduction returning `some out` if `w` stops in a final state and `none`
otherwise (`ValueError: Invalid input sequence` in Section 3.2). -/
def evalAccepted (D : DetTransducer α β σ) (w : List α) : Option (List β) :=
  let res := D.process w
  if res.1 then some res.2.2 else none

end DetTransducer

/-! ### Subsequential transducers (`with_final_word_out`, composition, product) -/

/-- A total deterministic subsequential transducer (Schützenberger 1977; Section 3.2):
appends `finalOut q` when input ends in state `q`. -/
structure SubseqTransducer (α : Type*) (β : Type*) (σ : Type*) where
  /-- Transition map `(state, input) ↦ (next_state, word_out)`. -/
  step : σ → α → σ × List β
  /-- Initial state. -/
  start : σ
  /-- Final output word appended upon halting in state `q`. -/
  finalOut : σ → List β

namespace SubseqTransducer

variable {α β γ σ σ₁ σ₂ : Type*}

/-- Multi-step transition trace from state `q` without appending `finalOut`. -/
def traceFrom (T : SubseqTransducer α β σ) : σ → List α → σ × List β
  | q, [] => (q, [])
  | q, a :: as =>
    let res₁ := T.step q a
    let res₂ := T.traceFrom res₁.1 as
    (res₂.1, res₁.2 ++ res₂.2)

@[simp]
theorem traceFrom_nil (T : SubseqTransducer α β σ) (q : σ) :
    T.traceFrom q [] = (q, []) := rfl

@[simp]
theorem traceFrom_cons (T : SubseqTransducer α β σ) (q : σ) (a : α) (as : List α) :
    T.traceFrom q (a :: as) =
      ((T.traceFrom (T.step q a).1 as).1,
        (T.step q a).2 ++ (T.traceFrom (T.step q a).1 as).2) := rfl

theorem traceFrom_append (T : SubseqTransducer α β σ) (q : σ) (u v : List α) :
    T.traceFrom q (u ++ v) =
      ((T.traceFrom (T.traceFrom q u).1 v).1,
        (T.traceFrom q u).2 ++ (T.traceFrom (T.traceFrom q u).1 v).2) := by
  induction u generalizing q with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, traceFrom_cons, ih, List.append_assoc]

/-- Full output starting from state `q`, including the final output word at the halting state. -/
def transduceFrom (T : SubseqTransducer α β σ) (q : σ) (w : List α) : List β :=
  let res := T.traceFrom q w
  res.2 ++ T.finalOut res.1

/-- Full subsequential transduction from `T.start`. -/
def transduce (T : SubseqTransducer α β σ) (w : List α) : List β :=
  T.transduceFrom T.start w

theorem transduceFrom_def (T : SubseqTransducer α β σ) (q : σ) (w : List α) :
    T.transduceFrom q w = (T.traceFrom q w).2 ++ T.finalOut (T.traceFrom q w).1 := rfl

theorem transduce_def (T : SubseqTransducer α β σ) (w : List α) :
    T.transduce w = T.transduceFrom T.start w := rfl

@[simp]
theorem transduceFrom_nil (T : SubseqTransducer α β σ) (q : σ) :
    T.transduceFrom q [] = T.finalOut q := rfl

@[simp]
theorem transduce_nil (T : SubseqTransducer α β σ) :
    T.transduce [] = T.finalOut T.start := rfl

theorem transduceFrom_cons (T : SubseqTransducer α β σ) (q : σ) (a : α) (as : List α) :
    T.transduceFrom q (a :: as) =
      (T.step q a).2 ++ T.transduceFrom (T.step q a).1 as := by
  simp [transduceFrom, traceFrom_cons, List.append_assoc]

/-- Output language `Set.range T.transduce` used by `output_projection()` (Sections 3.4 & 4.4). -/
def outputLanguage (T : SubseqTransducer α β σ) : Language β :=
  Set.range T.transduce

/-- Simulation theorem: two subsequential transducers linked by a relation `R` preserving
initial states, transitions, and final outputs compute the exact same transduction. -/
theorem transduce_eq_of_simulation {T₁ : SubseqTransducer α β σ₁}
    {T₂ : SubseqTransducer α β σ₂} (R : σ₁ → σ₂ → Prop)
    (hstart : R T₁.start T₂.start)
    (hstep : ∀ q₁ q₂ a, R q₁ q₂ →
      R (T₁.step q₁ a).1 (T₂.step q₂ a).1 ∧ (T₁.step q₁ a).2 = (T₂.step q₂ a).2)
    (hfinal : ∀ q₁ q₂, R q₁ q₂ → T₁.finalOut q₁ = T₂.finalOut q₂)
    (w : List α) :
    T₁.transduce w = T₂.transduce w := by
  suffices ∀ q₁ q₂, R q₁ q₂ → T₁.transduceFrom q₁ w = T₂.transduceFrom q₂ w from
    this T₁.start T₂.start hstart
  induction w with
  | nil =>
    intro q₁ q₂ hR
    exact hfinal q₁ q₂ hR
  | cons a as ih =>
    intro q₁ q₂ hR
    obtain ⟨hR', hout⟩ := hstep q₁ q₂ a hR
    rw [transduceFrom_cons, transduceFrom_cons, hout, ih _ _ hR']

/-- Relabels states of `T` along an equivalence `e : σ₁ ≃ σ₂` (`relabeled()`). -/
def relabel (T : SubseqTransducer α β σ₁) (e : σ₁ ≃ σ₂) : SubseqTransducer α β σ₂ where
  step q₂ a :=
    let res := T.step (e.symm q₂) a
    (e res.1, res.2)
  start := e T.start
  finalOut q₂ := T.finalOut (e.symm q₂)

@[simp]
theorem transduce_relabel (T : SubseqTransducer α β σ₁) (e : σ₁ ≃ σ₂) (w : List α) :
    (T.relabel e).transduce w = T.transduce w := by
  refine transduce_eq_of_simulation (fun q₂ q₁ => q₂ = e q₁) rfl ?_ ?_ w
  · rintro _ q₁ a rfl
    simp [relabel]
  · rintro _ q₁ rfl
    simp [relabel]

end SubseqTransducer

/-- `with_final_word_out(z)` construction (Section 3.2): converts a `DetTransducer` into a
`SubseqTransducer` by reading `padSteps q` copies of padding symbol `z` from each state `q`. -/
def DetTransducer.withFinalWordOut {α β σ : Type*} (D : DetTransducer α β σ)
    (z : α) (padSteps : σ → ℕ) : SubseqTransducer α β σ where
  step := D.step
  start := D.start
  finalOut q := (D.traceFrom q (List.replicate (padSteps q) z)).2

theorem DetTransducer.traceFrom_eq_withFinalWordOut {α β σ : Type*}
    (D : DetTransducer α β σ) (z : α) (padSteps : σ → ℕ) (q : σ) (w : List α) :
    (D.withFinalWordOut z padSteps).traceFrom q w = D.traceFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a as ih =>
    rw [SubseqTransducer.traceFrom_cons, DetTransducer.traceFrom_cons]
    have hstep : (D.withFinalWordOut z padSteps).step q a = D.step q a := rfl
    rw [hstep, ih (D.step q a).1]

theorem DetTransducer.transduce_withFinalWordOut_eq_evalAccepted {α β σ : Type*}
    (D : DetTransducer α β σ) (z : α) (padSteps : σ → ℕ)
    (hacc : ∀ q : σ, D.isAccept (D.traceFrom q (List.replicate (padSteps q) z)).1 = true)
    (w : List α) :
    D.evalAccepted (w ++ List.replicate (padSteps (D.traceFrom D.start w).1) z) =
      some ((D.withFinalWordOut z padSteps).transduce w) := by
  unfold DetTransducer.evalAccepted DetTransducer.process SubseqTransducer.transduce
    SubseqTransducer.transduceFrom
  dsimp only
  rw [DetTransducer.traceFrom_append, hacc (D.traceFrom D.start w).1]
  have hstart : (D.withFinalWordOut z padSteps).start = D.start := rfl
  rw [hstart, DetTransducer.traceFrom_eq_withFinalWordOut]
  rfl

/-! ### Identity, operator, Cartesian product, and composition -/

/-- One-state identity subsequential transducer (`transducers.Identity`, Section 3.6). -/
def idSubseqTransducer (α : Type*) : SubseqTransducer α α Unit where
  step _ a := ((), [a])
  start := ()
  finalOut _ := []

@[simp]
theorem transduce_idSubseqTransducer {α : Type*} (w : List α) :
    (idSubseqTransducer α).transduce w = w := by
  suffices ∀ u : Unit, (idSubseqTransducer α).transduceFrom u w = w from this ()
  induction w with
  | nil =>
    intro _
    rfl
  | cons a as ih =>
    intro u
    rw [SubseqTransducer.transduceFrom_cons, ih ()]
    rfl

/-- One-state letterwise operator transducer (`transducers.operator`, `Weight`, `Abs`). -/
def mapSubseqTransducer {α β : Type*} (f : α → β) : SubseqTransducer α β Unit where
  step _ a := ((), [f a])
  start := ()
  finalOut _ := []

@[simp]
theorem transduce_mapSubseqTransducer {α β : Type*} (f : α → β) (w : List α) :
    (mapSubseqTransducer f).transduce w = w.map f := by
  suffices ∀ u : Unit, (mapSubseqTransducer f).transduceFrom u w = w.map f from this ()
  induction w with
  | nil =>
    intro _
    rfl
  | cons a as ih =>
    intro u
    rw [SubseqTransducer.transduceFrom_cons, ih ()]
    rfl

/-- Pairs two output lists elementwise, padding the shorter tail with `none` (matching
`cartesian_product` final outputs such as `[(1, None)]` in Section 3.6). -/
def zipPadNone {β₁ β₂ : Type*} : List β₁ → List β₂ → List (Option β₁ × Option β₂)
  | [], ys => ys.map (fun y => (none, some y))
  | x :: xs, [] => (some x, none) :: xs.map (fun z => (some z, none))
  | x :: xs, y :: ys => (some x, some y) :: zipPadNone xs ys

@[simp]
theorem zipPadNone_nil_nil {β₁ β₂ : Type*} :
    zipPadNone ([] : List β₁) ([] : List β₂) = [] := rfl

@[simp]
theorem zipPadNone_cons_cons {β₁ β₂ : Type*} (x : β₁) (xs : List β₁) (y : β₂) (ys : List β₂) :
    zipPadNone (x :: xs) (y :: ys) = (some x, some y) :: zipPadNone xs ys := rfl

@[simp]
theorem zipPadNone_singleton_singleton {β₁ β₂ : Type*} (x : β₁) (y : β₂) :
    zipPadNone [x] [y] = [(some x, some y)] := rfl

theorem zipPadNone_nil_left {β₁ β₂ : Type*} (ys : List β₂) :
    zipPadNone ([] : List β₁) ys = ys.map (fun y => (none, some y)) := rfl

theorem zipPadNone_cons_nil {β₁ β₂ : Type*} (x : β₁) (xs : List β₁) :
    zipPadNone (x :: xs) ([] : List β₂) =
      (some x, none) :: xs.map (fun z => (some z, none)) := rfl

/-- Base-2 evaluation of componentwise difference over `zipPadNone` equals exact integer
difference `evalBase2 u - evalBase2 v` (treating `none` as `0`, as in `ZZ(None) == 0` in
Section 3.6). -/
theorem evalBase2_map_sub_zipPadNone (u v : List ℤ) :
    evalBase2 ((zipPadNone u v).map (fun p => p.1.getD 0 - p.2.getD 0)) =
      evalBase2 u - evalBase2 v := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp
    | cons y ys ihy =>
      have hnil : zipPadNone ([] : List ℤ) (y :: ys) =
          (none, some y) :: zipPadNone ([] : List ℤ) ys := rfl
      rw [hnil, List.map_cons, evalBase2_cons, ihy, evalBase2_nil, evalBase2_cons]
      simp only [Option.getD_none, Option.getD_some]
      ring
  | cons x xs ihx =>
    cases v with
    | nil =>
      have hnil : zipPadNone (x :: xs) ([] : List ℤ) =
          (some x, none) :: zipPadNone xs ([] : List ℤ) := by
        cases xs
        · rfl
        · rfl
      rw [hnil, List.map_cons, evalBase2_cons, ihx [], evalBase2_nil, evalBase2_cons]
      simp only [Option.getD_some, Option.getD_none]
      ring
    | cons y ys =>
      simp only [zipPadNone_cons_cons, List.map_cons, Option.getD_some,
        evalBase2_cons, ihx ys]
      ring

/-- Predicate indicating that every transition of a `SubseqTransducer` writes exactly one
output symbol (`length = 1`). -/
def SubseqTransducer.IsLetterToLetter {α β σ : Type*} (T : SubseqTransducer α β σ) : Prop :=
  ∀ q a, ∃ b : β, (T.step q a).2 = [b]

/-- Synchronous Cartesian product (`cartesian_product`, Sections 3.6 & 4.2) of two
subsequential transducers. -/
def SubseqTransducer.cartesianProduct {α β₁ β₂ σ₁ σ₂ : Type*}
    (T₁ : SubseqTransducer α β₁ σ₁) (T₂ : SubseqTransducer α β₂ σ₂) :
    SubseqTransducer α (Option β₁ × Option β₂) (σ₁ × σ₂) where
  step p a :=
    let r₁ := T₁.step p.1 a
    let r₂ := T₂.step p.2 a
    ((r₁.1, r₂.1), zipPadNone r₁.2 r₂.2)
  start := (T₁.start, T₂.start)
  finalOut p := zipPadNone (T₁.finalOut p.1) (T₂.finalOut p.2)

@[simp]
theorem SubseqTransducer.cartesianProduct_step {α β₁ β₂ σ₁ σ₂ : Type*}
    (T₁ : SubseqTransducer α β₁ σ₁) (T₂ : SubseqTransducer α β₂ σ₂) (p : σ₁ × σ₂) (a : α) :
    (T₁.cartesianProduct T₂).step p a =
      (((T₁.step p.1 a).1, (T₂.step p.2 a).1), zipPadNone (T₁.step p.1 a).2 (T₂.step p.2 a).2) :=
  rfl

/-- For letter-to-letter subsequential transducers, `cartesianProduct` outputs `zipPadNone` of
their individual outputs on every input word. -/
theorem SubseqTransducer.transduce_cartesianProduct {α β₁ β₂ σ₁ σ₂ : Type*}
    {T₁ : SubseqTransducer α β₁ σ₁} {T₂ : SubseqTransducer α β₂ σ₂}
    (h₁ : T₁.IsLetterToLetter) (h₂ : T₂.IsLetterToLetter) (w : List α) :
    (T₁.cartesianProduct T₂).transduce w = zipPadNone (T₁.transduce w) (T₂.transduce w) := by
  suffices ∀ q₁ q₂, (T₁.cartesianProduct T₂).transduceFrom (q₁, q₂) w =
      zipPadNone (T₁.transduceFrom q₁ w) (T₂.transduceFrom q₂ w) from
    this T₁.start T₂.start
  induction w with
  | nil =>
    intro q₁ q₂
    rfl
  | cons a as ih =>
    intro q₁ q₂
    obtain ⟨b₁, hb₁⟩ := h₁ q₁ a
    obtain ⟨b₂, hb₂⟩ := h₂ q₂ a
    rw [SubseqTransducer.transduceFrom_cons, SubseqTransducer.transduceFrom_cons,
      SubseqTransducer.transduceFrom_cons, SubseqTransducer.cartesianProduct_step]
    rw [hb₁, hb₂, zipPadNone_singleton_singleton, List.singleton_append, List.singleton_append,
      List.singleton_append, zipPadNone_cons_cons, ih]

/-- Composition `T₂ ∘ T₁` (`T₂(T₁)`, `composition()` in Sections 3.6, 4.2, and 4.5) of two
subsequential transducers. -/
def SubseqTransducer.comp {α β γ σ₁ σ₂ : Type*}
    (T₂ : SubseqTransducer β γ σ₂) (T₁ : SubseqTransducer α β σ₁) :
    SubseqTransducer α γ (σ₁ × σ₂) where
  step p a :=
    let r₁ := T₁.step p.1 a
    let r₂ := T₂.traceFrom p.2 r₁.2
    ((r₁.1, r₂.1), r₂.2)
  start := (T₁.start, T₂.start)
  finalOut p := T₂.transduceFrom p.2 (T₁.finalOut p.1)

@[simp]
theorem SubseqTransducer.comp_step {α β γ σ₁ σ₂ : Type*}
    (T₂ : SubseqTransducer β γ σ₂) (T₁ : SubseqTransducer α β σ₁) (p : σ₁ × σ₂) (a : α) :
    (T₂.comp T₁).step p a =
      (((T₁.step p.1 a).1, (T₂.traceFrom p.2 (T₁.step p.1 a).2).1),
        (T₂.traceFrom p.2 (T₁.step p.1 a).2).2) := rfl

theorem SubseqTransducer.traceFrom_comp {α β γ σ₁ σ₂ : Type*}
    (T₂ : SubseqTransducer β γ σ₂) (T₁ : SubseqTransducer α β σ₁)
    (q₁ : σ₁) (q₂ : σ₂) (w : List α) :
    (T₂.comp T₁).traceFrom (q₁, q₂) w =
      let r₁ := T₁.traceFrom q₁ w
      let r₂ := T₂.traceFrom q₂ r₁.2
      ((r₁.1, r₂.1), r₂.2) := by
  induction w generalizing q₁ q₂ with
  | nil => rfl
  | cons a as ih =>
    rw [SubseqTransducer.traceFrom_cons, SubseqTransducer.comp_step]
    rw [ih (T₁.step q₁ a).1 (T₂.traceFrom q₂ (T₁.step q₁ a).2).1]
    dsimp only
    rw [T₁.traceFrom_cons, T₂.traceFrom_append]

/-- **Fundamental Composition Theorem**: `(T₂.comp T₁).transduce w = T₂.transduce (T₁.transduce w)`
for every input word `w`. -/
@[simp]
theorem SubseqTransducer.transduce_comp {α β γ σ₁ σ₂ : Type*}
    (T₂ : SubseqTransducer β γ σ₂) (T₁ : SubseqTransducer α β σ₁) (w : List α) :
    (T₂.comp T₁).transduce w = T₂.transduce (T₁.transduce w) := by
  unfold SubseqTransducer.transduce SubseqTransducer.transduceFrom
  have hstart : (T₂.comp T₁).start = (T₁.start, T₂.start) := rfl
  rw [hstart, SubseqTransducer.traceFrom_comp]
  change (T₂.traceFrom T₂.start (T₁.traceFrom T₁.start w).2).2 ++
      T₂.transduceFrom (T₂.traceFrom T₂.start (T₁.traceFrom T₁.start w).2).1
        (T₁.finalOut (T₁.traceFrom T₁.start w).1) =
    (T₂.traceFrom T₂.start ((T₁.traceFrom T₁.start w).2 ++
      T₁.finalOut (T₁.traceFrom T₁.start w).1)).2 ++
      T₂.finalOut (T₂.traceFrom T₂.start ((T₁.traceFrom T₁.start w).2 ++
        T₁.finalOut (T₁.traceFrom T₁.start w).1)).1
  unfold SubseqTransducer.transduceFrom
  rw [T₂.traceFrom_append, List.append_assoc]

/-! ### Section 4.5: Choffrut onward simplification and non-uniqueness of minimal transducers -/

/-- Valid onward prefix assignment `lcp : σ → List β` for prefix-pushing simplification
(Choffrut 2003; Section 4.5). -/
def SubseqTransducer.IsOnwardPrefix {α β σ : Type*}
    (T : SubseqTransducer α β σ) (lcp : σ → List β) : Prop :=
  lcp T.start = [] ∧
  (∀ q a, lcp q <+: (T.step q a).2 ++ lcp (T.step q a).1) ∧
  (∀ q, lcp q <+: T.finalOut q)

/-- Simplifies `T` by pushing `lcp q` backward across incoming transitions of each state `q`. -/
def SubseqTransducer.pushPrefixes {α β σ : Type*}
    (T : SubseqTransducer α β σ) (lcp : σ → List β) : SubseqTransducer α β σ where
  step q a :=
    let r := T.step q a
    (r.1, (r.2 ++ lcp r.1).drop (lcp q).length)
  start := T.start
  finalOut q := (T.finalOut q).drop (lcp q).length

@[simp]
theorem SubseqTransducer.pushPrefixes_step {α β σ : Type*}
    (T : SubseqTransducer α β σ) (lcp : σ → List β) (q : σ) (a : α) :
    (T.pushPrefixes lcp).step q a =
      ((T.step q a).1, ((T.step q a).2 ++ lcp (T.step q a).1).drop (lcp q).length) := rfl

private theorem prefix_append_drop_eq {β : Type*} {u v : List β} (h : u <+: v) :
    u ++ v.drop u.length = v := by
  rcases h with ⟨t, rfl⟩
  rw [List.drop_left]

/-- **Choffrut Prefix-Pushing Equivalence Theorem** (Section 4.5): pushing any valid onward
prefix assignment preserves the exact transduction on every input word. -/
theorem SubseqTransducer.transduceFrom_pushPrefixes {α β σ : Type*}
    {T : SubseqTransducer α β σ} {lcp : σ → List β}
    (hon : T.IsOnwardPrefix lcp) (q : σ) (w : List α) :
    lcp q ++ (T.pushPrefixes lcp).transduceFrom q w = T.transduceFrom q w := by
  induction w generalizing q with
  | nil =>
    exact prefix_append_drop_eq (hon.2.2 q)
  | cons a as ih =>
    rw [SubseqTransducer.transduceFrom_cons, SubseqTransducer.transduceFrom_cons,
      SubseqTransducer.pushPrefixes_step]
    rw [← List.append_assoc, prefix_append_drop_eq (hon.2.1 q a), List.append_assoc,
      ih (T.step q a).1]

@[simp]
theorem SubseqTransducer.transduce_pushPrefixes {α β σ : Type*}
    {T : SubseqTransducer α β σ} {lcp : σ → List β}
    (hon : T.IsOnwardPrefix lcp) (w : List α) :
    (T.pushPrefixes lcp).transduce w = T.transduce w := by
  unfold SubseqTransducer.transduce
  have h := T.transduceFrom_pushPrefixes hon T.start w
  rwa [hon.1, List.nil_append] at h

/-- State-graph isomorphism between two subsequential transducers. -/
def SubseqTransducer.AreIsomorphic {α β σ₁ σ₂ : Type*}
    (T₁ : SubseqTransducer α β σ₁) (T₂ : SubseqTransducer α β σ₂) : Prop :=
  ∃ e : σ₁ ≃ σ₂,
    e T₁.start = T₂.start ∧
    (∀ q a, e (T₁.step q a).1 = (T₂.step (e q) a).1 ∧
      (T₁.step q a).2 = (T₂.step (e q) a).2) ∧
    (∀ q, T₁.finalOut q = T₂.finalOut (e q))

/-- First minimal 2-state unary subsequential transducer realizing `[] ↦ []` and
`u (length k ≥ 1) ↦ 0^(k+1)` by emitting two zeros on the initial transition. -/
def minUnaryTransducerA : SubseqTransducer Unit BitDigit (Fin 2) where
  step q _ :=
    if q = 0 then (1, [.zero, .zero]) else (1, [.zero])
  start := 0
  finalOut _ := []

/-- Second minimal 2-state unary subsequential transducer realizing the exact same word map
by emitting one zero per transition and one final zero at state `1`. -/
def minUnaryTransducerB : SubseqTransducer Unit BitDigit (Fin 2) where
  step _ _ := (1, [.zero])
  start := 0
  finalOut q := if q = 0 then [] else [.zero]

/-- Concrete witness for Section 4.5 (citing Choffrut 2003): `minUnaryTransducerA` and
`minUnaryTransducerB` compute the exact same transduction, no 1-state subsequential transducer
can compute it, yet `minUnaryTransducerA` and `minUnaryTransducerB` are not isomorphic. -/
theorem exists_nonisomorphic_minimal_subseqTransducers :
    (∀ w : List Unit, minUnaryTransducerA.transduce w = minUnaryTransducerB.transduce w) ∧
    (¬ ∃ T : SubseqTransducer Unit BitDigit Unit,
      ∀ w : List Unit, T.transduce w = minUnaryTransducerA.transduce w) ∧
    ¬ SubseqTransducer.AreIsomorphic minUnaryTransducerA minUnaryTransducerB := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have h1 : ∀ u : List Unit,
        minUnaryTransducerA.transduceFrom 1 u = List.replicate u.length .zero ∧
        minUnaryTransducerB.transduceFrom 1 u = List.replicate (u.length + 1) .zero := by
      intro u
      induction u with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ us ih =>
        refine ⟨?_, ?_⟩
        · rw [SubseqTransducer.transduceFrom_cons]
          change [BitDigit.zero] ++ minUnaryTransducerA.transduceFrom 1 us =
            BitDigit.zero :: List.replicate us.length BitDigit.zero
          rw [ih.1]
          rfl
        · rw [SubseqTransducer.transduceFrom_cons]
          change [BitDigit.zero] ++ minUnaryTransducerB.transduceFrom 1 us =
            BitDigit.zero :: List.replicate (us.length + 1) BitDigit.zero
          rw [ih.2]
          rfl
    cases w with
    | nil => rfl
    | cons _ ws =>
      unfold SubseqTransducer.transduce
      rw [SubseqTransducer.transduceFrom_cons, SubseqTransducer.transduceFrom_cons]
      change [BitDigit.zero, BitDigit.zero] ++ minUnaryTransducerA.transduceFrom 1 ws =
        [BitDigit.zero] ++ minUnaryTransducerB.transduceFrom 1 ws
      rw [(h1 ws).1, (h1 ws).2]
      rfl
  · rintro ⟨T, hT⟩
    have h0 : T.finalOut () = [] := by
      have hnil := hT []
      have hstart : T.start = () := Subsingleton.elim _ _
      rw [SubseqTransducer.transduce_nil, hstart] at hnil
      exact hnil
    have h1 : (T.step () ()).2.length = 2 := by
      have hs := congrArg List.length (hT [()])
      have hstart : T.start = () := Subsingleton.elim _ _
      have hnext : (T.step () ()).1 = () := Subsingleton.elim _ _
      unfold SubseqTransducer.transduce at hs
      rw [hstart, SubseqTransducer.transduceFrom_cons, hnext,
        SubseqTransducer.transduceFrom_nil, h0, List.append_nil] at hs
      exact hs
    have h2 : (T.step () ()).2.length + (T.step () ()).2.length = 3 := by
      have hs := congrArg List.length (hT [(), ()])
      have hstart : T.start = () := Subsingleton.elim _ _
      have hnext : (T.step () ()).1 = () := Subsingleton.elim _ _
      unfold SubseqTransducer.transduce at hs
      rw [hstart, SubseqTransducer.transduceFrom_cons, hnext,
        SubseqTransducer.transduceFrom_cons, hnext,
        SubseqTransducer.transduceFrom_nil, h0, List.append_nil, List.length_append] at hs
      exact hs
    omega
  · rintro ⟨e, _, _, hfinal⟩
    have h1 := hfinal (e.symm 1)
    rw [Equiv.apply_symm_apply] at h1
    change ([] : List BitDigit) = [BitDigit.zero] at h1
    cases h1

end Papers.arxiv_1404_7458
