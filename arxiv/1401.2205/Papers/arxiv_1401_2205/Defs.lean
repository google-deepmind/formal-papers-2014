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

public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Combinatorics.BooleanFunction.Literal
public import PaperLib.Probability.Combinatorics.Birthday.DoubleOccupancy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Definitions, Distributions, and Tests for Planted $k$-SAT Detection

This module formalizes the mathematical setup of Quentin Berthet,
*Optimal Testing for Planted Satisfiability Problems* (`arXiv:1401.2205v3`, Sections 1–4):
ordered $k$-clauses on $n$ Boolean variables with distinct underlying variables, $m$-clause
$k$-CNF formulas $\mathcal{F}_{n,m}^k$, satisfying assignment counts $Z(\phi)$, the uniform null
distribution $\mathbf{P}_{\mathrm{unif}}$, the planted distributions $\mathbf{P}_{x^*}$ and
mixture $\mathbf{P}_{\mathrm{planted}}$, minimax testing risk, the satisfiability test
$\Psi_{\mathrm{SAT}}$, the likelihood-ratio test $\Psi_{\mathrm{LR}}$, the variable-coupling
test $\Psi_{\mathrm{COU}}$ with first-literal double-hit statistics $(T, P, D)$, and the
conditional uniform distribution $\mathbf{P}_{\mathrm{SAT}}$ on satisfiable formulas.

## Main declarations

* `Papers.«arxiv-1401.2205».OrderedKClause`, `Papers.«arxiv-1401.2205».KFormula`:
  ordered $k$-clauses on $n$ Boolean variables and $m$-clause $k$-CNF formulas
  $\mathcal{F}_{n,m}^k$, bridged to `BooleanFunction.Literal` and
  `BooleanFunction.simpleKClauses`.
* `Papers.«arxiv-1401.2205».card_orderedKClause`,
  `Papers.«arxiv-1401.2205».card_orderedKClause_satisfied`,
  `Papers.«arxiv-1401.2205».card_kFormula`,
  `Papers.«arxiv-1401.2205».card_kFormula_satisfied`:
  exact combinatorial cardinalities $2^k n^{\underline{k}}$, $(2^k - 1) n^{\underline{k}}$, and
  their $m$-fold powers.
* `Papers.«arxiv-1401.2205».unifDist`, `Papers.«arxiv-1401.2205».plantedGiven`,
  `Papers.«arxiv-1401.2205».plantedDist`, `Papers.«arxiv-1401.2205».uniformSatDist`:
  null distribution $\mathbf{P}_{\mathrm{unif}}$, planted distributions $\mathbf{P}_{x^*}$ and
  $\mathbf{P}_{\mathrm{planted}}$, and uniform distribution $\mathbf{P}_{\mathrm{SAT}}$ on
  satisfiable formulas.
* `Papers.«arxiv-1401.2205».testRisk`, `Papers.«arxiv-1401.2205».satTest`,
  `Papers.«arxiv-1401.2205».lrTest`, `Papers.«arxiv-1401.2205».couTest`,
  `Papers.«arxiv-1401.2205».couConst`, `Papers.«arxiv-1401.2205».doubleHitVarCount`,
  `Papers.«arxiv-1401.2205».sameSignPairCount`, `Papers.«arxiv-1401.2205».diffSignPairCount`:
  testing risk, candidate tests, and first-literal collision statistics.

## Source correspondence

From `Ber14_arxiv_v3.tex` (`arXiv:1401.2205v3`):

* Introduction (`Notations for k-SAT formulas`, lines 262–273): `OrderedKClause`, `KFormula`,
  `KFormula.evalSub`, `KFormula.satSet`, `KFormula.satCount`, `KFormula.IsSat`.
* Section 1 (lines 278–321): `unifDist`, `plantedGiven`, `plantedDist`, `testRisk`, `satTest`.
* Section 2.1, Eq. (1) (lines 334–337): `expectedSatCountUnif`, `lrTest`.
* Section 3.1, Theorem 3.1 (lines 471–481): `firstVarSeq`, `firstPolSeq`, `firstVarFiber`,
  `firstTwoSign`, `doubleHitVarCount`, `sameSignPairCount`, `diffSignPairCount`,
  `couThreshold`, `couTest`, `couConst`.
* Section 4 (lines 518–555): `uniformSatDist`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_1401_2205

/-! ### Ordered $k$-Clauses and $k$-SAT Formulas -/

section Formulas

/-- An ordered $k$-clause on $n$ Boolean variables: an ordered $k$-tuple of literals in
`BooleanFunction.Literal n` whose underlying variables are pairwise distinct. -/
abbrev OrderedKClause (n k : ℕ) : Type :=
  {l : Fin k → BooleanFunction.Literal n // Function.Injective (fun j ↦ (l j).var)}

namespace OrderedKClause

/-- Evaluates an ordered $k$-clause `c` at a Boolean assignment `x : Fin n → Bool`. -/
def eval {n k : ℕ} (c : OrderedKClause n k) (x : Fin n → Bool) : Bool :=
  decide (∃ j : Fin k, (c.1 j).eval x = true)

/-- Definitional unfolding of `OrderedKClause.eval`. -/
theorem eval_def {n k : ℕ} (c : OrderedKClause n k) (x : Fin n → Bool) :
    c.eval x = decide (∃ j : Fin k, (c.1 j).eval x = true) := rfl

/-- `OrderedKClause.eval` returns `true` iff at least one literal of `c` evaluates to `true`. -/
@[simp, grind =]
theorem eval_eq_true_iff {n k : ℕ} (c : OrderedKClause n k) (x : Fin n → Bool) :
    c.eval x = true ↔ ∃ j : Fin k, (c.1 j).eval x = true := decide_eq_true_iff

/-- `OrderedKClause.eval` returns `false` iff every literal of `c` evaluates to `false`. -/
@[simp, grind =]
theorem eval_eq_false_iff {n k : ℕ} (c : OrderedKClause n k) (x : Fin n → Bool) :
    c.eval x = false ↔ ∀ j : Fin k, (c.1 j).eval x = false := by
  simp [eval_def]

/-- The underlying unordered clause `Finset (BooleanFunction.Literal n)` of `c`. -/
def toClause {n k : ℕ} (c : OrderedKClause n k) : Finset (BooleanFunction.Literal n) :=
  Finset.univ.image c.1

/-- Definitional unfolding of `OrderedKClause.toClause`. -/
theorem toClause_def {n k : ℕ} (c : OrderedKClause n k) :
    c.toClause = Finset.univ.image c.1 := rfl

/-- Evaluating `c` agrees with `BooleanFunction.evalClause` on its underlying unordered clause. -/
@[simp, grind =]
theorem evalClause_toClause {n k : ℕ} (c : OrderedKClause n k) (x : Fin n → Bool) :
    BooleanFunction.evalClause c.toClause x = c.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp [toClause_def]

/-- The underlying unordered clause of any `OrderedKClause n k` lies in
`BooleanFunction.simpleKClauses n k`. -/
theorem toClause_mem_simpleKClauses {n k : ℕ} (c : OrderedKClause n k) :
    c.toClause ∈ BooleanFunction.simpleKClauses n k := by
  rw [BooleanFunction.mem_simpleKClauses_iff]
  let S : Finset (Fin n) := Finset.univ.image (fun j ↦ (c.1 j).var)
  let P : Finset (Fin n) := S.filter (fun i ↦ BooleanFunction.Literal.mk i true ∈ c.toClause)
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ c.2, Finset.card_univ, Fintype.card_fin]
  have hPS : P ⊆ S := Finset.filter_subset _ _
  refine ⟨S, hScard, P, hPS, ?_⟩
  ext l
  rw [BooleanFunction.mem_mkSimpleClause_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨hpol, hP⟩ | ⟨hpol, hSP⟩)
    · have hmem : BooleanFunction.Literal.mk l.var true ∈ c.toClause :=
        (Finset.mem_filter.mp hP).2
      have heq : l = BooleanFunction.Literal.mk l.var true :=
        BooleanFunction.Literal.ext rfl hpol
      rw [heq]
      exact hmem
    · obtain ⟨hvar, hnotP⟩ := Finset.mem_sdiff.mp hSP
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvar
      rw [toClause_def, Finset.mem_image]
      refine ⟨j, Finset.mem_univ j, BooleanFunction.Literal.ext hj ?_⟩
      cases hcj : (c.1 j).polarity
      · exact hpol.symm
      · exfalso
        apply hnotP
        refine Finset.mem_filter.mpr ⟨hvar, ?_⟩
        rw [toClause_def, Finset.mem_image]
        exact ⟨j, Finset.mem_univ j, BooleanFunction.Literal.ext hj hcj⟩
  · intro hl
    rw [toClause_def, Finset.mem_image] at hl
    obtain ⟨j, _, rfl⟩ := hl
    have hvar : (c.1 j).var ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    cases hpol : (c.1 j).polarity
    · refine Or.inr ⟨rfl, Finset.mem_sdiff.mpr ⟨hvar, fun hP ↦ ?_⟩⟩
      have hmem : BooleanFunction.Literal.mk (c.1 j).var true ∈ c.toClause :=
        (Finset.mem_filter.mp hP).2
      rw [toClause_def, Finset.mem_image] at hmem
      obtain ⟨j', _, hj'⟩ := hmem
      have hvar' : (c.1 j').var = (c.1 j).var :=
        (congrArg BooleanFunction.Literal.var hj').trans rfl
      have hjj' : j' = j := c.2 hvar'
      rw [hjj'] at hj'
      have hp := congrArg BooleanFunction.Literal.polarity hj'
      rw [hpol] at hp
      exact Bool.false_ne_true hp
    · refine Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨hvar, ?_⟩⟩
      rw [toClause_def, Finset.mem_image]
      refine ⟨j, Finset.mem_univ j, BooleanFunction.Literal.ext rfl hpol⟩

/-- Measurable space on `OrderedKClause n k` (discrete). -/
instance instMeasurableSpace {n k : ℕ} : MeasurableSpace (OrderedKClause n k) := ⊤

/-- Singletons are measurable in `OrderedKClause n k`. -/
instance instMeasurableSingletonClass {n k : ℕ} : MeasurableSingletonClass (OrderedKClause n k) :=
  ⟨fun _ ↦ trivial⟩

/-- Decomposition of `OrderedKClause n k` into an injective variable tuple `Fin k ↪ Fin n` and a
polarity tuple `Fin k → Bool`. -/
def equivEmbeddingProdBool (n k : ℕ) :
    OrderedKClause n k ≃ (Fin k ↪ Fin n) × (Fin k → Bool) where
  toFun c := (⟨fun j ↦ (c.1 j).var, c.2⟩, fun j ↦ (c.1 j).polarity)
  invFun p := ⟨fun j ↦ ⟨p.1 j, p.2 j⟩, p.1.injective⟩
  left_inv c := by
    ext j
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨v, b⟩
    rfl

end OrderedKClause

/-- The number of ordered $k$-clauses on $n$ variables is $2^k n^{\underline{k}}$. -/
theorem card_orderedKClause (n k : ℕ) :
    Fintype.card (OrderedKClause n k) = 2 ^ k * n.descFactorial k := by
  rw [Fintype.card_congr (OrderedKClause.equivEmbeddingProdBool n k), Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

/-- For a fixed assignment `x : Fin n → Bool`, the number of ordered $k$-clauses satisfied by `x`
is $(2^k - 1) n^{\underline{k}}$. -/
theorem card_orderedKClause_satisfied (n k : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter fun c : OrderedKClause n k ↦ c.eval x = true).card =
      (2 ^ k - 1) * n.descFactorial k := by
  let e := OrderedKClause.equivEmbeddingProdBool n k
  have hcard :
      (Finset.univ.filter fun c : OrderedKClause n k ↦ c.eval x = true).card =
        (Finset.univ.filter fun p : (Fin k ↪ Fin n) × (Fin k → Bool) ↦
          ∃ j : Fin k, p.2 j = x (p.1 j)).card := by
    refine Finset.card_bij (fun c _ ↦ e c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        OrderedKClause.eval_eq_true_iff] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨j, hj⟩ := hc
      refine ⟨j, ?_⟩
      rw [BooleanFunction.Literal.eval_def, beq_iff_eq] at hj
      exact hj.symm
    · intro c₁ _ c₂ _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderedKClause.eval_eq_true_iff]
      obtain ⟨j, hj⟩ := hp
      refine ⟨j, ?_⟩
      rw [BooleanFunction.Literal.eval_def, beq_iff_eq]
      exact hj.symm
  rw [hcard]
  have hcomp :=
    Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Fin k ↪ Fin n) × (Fin k → Bool))))
      (p := fun p ↦ ∃ j : Fin k, p.2 j = x (p.1 j))
  have hunsat :
      (Finset.univ.filter fun p : (Fin k ↪ Fin n) × (Fin k → Bool) ↦
        ¬ ∃ j : Fin k, p.2 j = x (p.1 j)).card = n.descFactorial k := by
    have hbij :
        (Finset.univ.filter fun p : (Fin k ↪ Fin n) × (Fin k → Bool) ↦
          ¬ ∃ j : Fin k, p.2 j = x (p.1 j)).card =
        (Finset.univ : Finset (Fin k ↪ Fin n)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at hp₁ hp₂
        refine Prod.ext h1 (funext fun j ↦ ?_)
        have h1j : p₁.2 j = !(x (p₁.1 j)) := Bool.eq_not_of_ne (hp₁ j)
        have h2j : p₂.2 j = !(x (p₂.1 j)) := Bool.eq_not_of_ne (hp₂ j)
        rw [h1j, h2j, h1]
      · intro v _
        refine ⟨(v, fun j ↦ !(x (v j))), ?_, rfl⟩
        simp
    rw [hbij, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hunsat, Finset.card_univ, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_comm (n.descFactorial k)] at hcomp
  have h1le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmul : (2 ^ k - 1) * n.descFactorial k + n.descFactorial k =
      2 ^ k * n.descFactorial k := by
    calc
      (2 ^ k - 1) * n.descFactorial k + n.descFactorial k
          = (2 ^ k - 1 + 1) * n.descFactorial k := by ring
      _ = 2 ^ k * n.descFactorial k := by rw [Nat.sub_add_cancel h1le]
  omega

/-- A $k$-CNF formula $\phi \in \mathcal{F}_{n,m}^k$ on $n$ Boolean variables with $m$ ordered
$k$-clauses. -/
abbrev KFormula (n m k : ℕ) : Type :=
  Fin m → OrderedKClause n k

namespace KFormula

/-- Evaluates a $k$-CNF formula $\phi \in \mathcal{F}_{n,m}^k$ at `x : Fin n → Bool`. -/
def eval {n m k : ℕ} (φ : KFormula n m k) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin m, (φ i).eval x = true)

/-- Definitional unfolding of `KFormula.eval`. -/
theorem eval_def {n m k : ℕ} (φ : KFormula n m k) (x : Fin n → Bool) :
    φ.eval x = decide (∀ i : Fin m, (φ i).eval x = true) := rfl

/-- `KFormula.eval` returns `true` iff every clause of `φ` evaluates to `true`. -/
@[simp, grind =]
theorem eval_eq_true_iff {n m k : ℕ} (φ : KFormula n m k) (x : Fin n → Bool) :
    φ.eval x = true ↔ ∀ i : Fin m, (φ i).eval x = true := decide_eq_true_iff

/-- `KFormula.eval` returns `false` iff some clause of `φ` evaluates to `false`. -/
@[simp, grind =]
theorem eval_eq_false_iff {n m k : ℕ} (φ : KFormula n m k) (x : Fin n → Bool) :
    φ.eval x = false ↔ ∃ i : Fin m, (φ i).eval x = false := by
  simp [eval_def]

/-- Evaluates the sub-formula $\phi_S = \bigwedge_{i \in S} C_i$ indexed by `S : Finset (Fin m)`. -/
def evalSub {n m k : ℕ} (φ : KFormula n m k) (S : Finset (Fin m)) (x : Fin n → Bool) : Bool :=
  decide (∀ i ∈ S, (φ i).eval x = true)

/-- Definitional unfolding of `KFormula.evalSub`. -/
theorem evalSub_def {n m k : ℕ} (φ : KFormula n m k) (S : Finset (Fin m)) (x : Fin n → Bool) :
    φ.evalSub S x = decide (∀ i ∈ S, (φ i).eval x = true) := rfl

/-- `KFormula.evalSub` returns `true` iff every clause in `S` evaluates to `true`. -/
@[simp, grind =]
theorem evalSub_eq_true_iff {n m k : ℕ} (φ : KFormula n m k) (S : Finset (Fin m))
    (x : Fin n → Bool) :
    φ.evalSub S x = true ↔ ∀ i ∈ S, (φ i).eval x = true := decide_eq_true_iff

/-- Evaluating the full sub-formula `Finset.univ` agrees with `KFormula.eval`. -/
@[simp]
theorem evalSub_univ {n m k : ℕ} (φ : KFormula n m k) (x : Fin n → Bool) :
    φ.evalSub Finset.univ x = φ.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp

/-- The finite set $\mathcal{S}(\phi) \subseteq (\mathrm{Fin}\,n \to \mathrm{Bool})$ of satisfying
assignments of `φ`. -/
def satSet {n m k : ℕ} (φ : KFormula n m k) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ φ.eval x = true

/-- Definitional unfolding of `KFormula.satSet`. -/
theorem satSet_def {n m k : ℕ} (φ : KFormula n m k) :
    φ.satSet = Finset.univ.filter fun x ↦ φ.eval x = true := rfl

/-- Membership characterization for `KFormula.satSet`. -/
@[simp, grind =]
theorem mem_satSet_iff {n m k : ℕ} (φ : KFormula n m k) (x : Fin n → Bool) :
    x ∈ φ.satSet ↔ φ.eval x = true := by
  simp [satSet_def]

/-- The number of satisfying assignments $Z(\phi) = |\mathcal{S}(\phi)|$. -/
def satCount {n m k : ℕ} (φ : KFormula n m k) : ℕ :=
  φ.satSet.card

/-- Definitional unfolding of `KFormula.satCount`. -/
theorem satCount_def {n m k : ℕ} (φ : KFormula n m k) :
    φ.satCount = φ.satSet.card := rfl

/-- Satisfiability predicate $\phi \in \mathsf{SAT}$ ($\mathcal{S}(\phi) \neq \emptyset$). -/
def IsSat {n m k : ℕ} (φ : KFormula n m k) : Prop :=
  ∃ x : Fin n → Bool, φ.eval x = true

/-- Definitional unfolding of `KFormula.IsSat`. -/
theorem isSat_def {n m k : ℕ} (φ : KFormula n m k) :
    φ.IsSat ↔ ∃ x : Fin n → Bool, φ.eval x = true := Iff.rfl

/-- `φ.IsSat` holds iff `1 ≤ φ.satCount`. -/
@[simp, grind =]
theorem isSat_iff_one_le_satCount {n m k : ℕ} (φ : KFormula n m k) :
    φ.IsSat ↔ 1 ≤ φ.satCount := by
  rw [isSat_def, satCount_def, Finset.one_le_card]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (mem_satSet_iff φ x).mpr hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (mem_satSet_iff φ x).mp hx⟩⟩

/-- Discrete measurable space on `KFormula n m k`. -/
instance instMeasurableSpace {n m k : ℕ} : MeasurableSpace (KFormula n m k) := ⊤

/-- Singletons are measurable in `KFormula n m k`. -/
instance instMeasurableSingletonClass {n m k : ℕ} : MeasurableSingletonClass (KFormula n m k) :=
  ⟨fun _ ↦ trivial⟩

end KFormula

/-- The total number of formulas in $\mathcal{F}_{n,m}^k$ is $(2^k n^{\underline{k}})^m$. -/
theorem card_kFormula (n m k : ℕ) :
    Fintype.card (KFormula n m k) = (2 ^ k * n.descFactorial k) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, card_orderedKClause]

/-- For a fixed assignment `x : Fin n → Bool`, the number of formulas in $\mathcal{F}_{n,m}^k$
satisfied by `x` is $((2^k - 1) n^{\underline{k}})^m$. -/
theorem card_kFormula_satisfied (n m k : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter fun φ : KFormula n m k ↦ φ.eval x = true).card =
      ((2 ^ k - 1) * n.descFactorial k) ^ m := by
  let S : Finset (OrderedKClause n k) := Finset.univ.filter fun c ↦ c.eval x = true
  have hpi :
      (Finset.univ.filter fun φ : KFormula n m k ↦ φ.eval x = true) =
        Fintype.piFinset (fun _ : Fin m ↦ S) := by
    ext φ
    simp [S]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_orderedKClause_satisfied]

end Formulas

/-! ### Null and Planted Distributions, Tests, and Collision Statistics -/

section DistributionsAndTests

/-- The uniform null distribution $\mathbf{P}_{\mathrm{unif}}$ on $\mathcal{F}_{n,m}^k$. -/
noncomputable def unifDist (n m k : ℕ) : Measure (KFormula n m k) :=
  uniformOn Set.univ

/-- Definitional unfolding of `unifDist`. -/
theorem unifDist_def (n m k : ℕ) :
    unifDist n m k = uniformOn (Set.univ : Set (KFormula n m k)) := rfl

/-- The planted distribution $\mathbf{P}_{x^*}$ on $\mathcal{F}_{n,m}^k$ conditioned on a fixed
planted satisfying assignment $x^* : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
noncomputable def plantedGiven (n m k : ℕ) (x : Fin n → Bool) : Measure (KFormula n m k) :=
  uniformOn {φ : KFormula n m k | φ.eval x = true}

/-- Definitional unfolding of `plantedGiven`. -/
theorem plantedGiven_def (n m k : ℕ) (x : Fin n → Bool) :
    plantedGiven n m k x = uniformOn {φ : KFormula n m k | φ.eval x = true} := rfl

/-- The uniform-prior planted distribution $\mathbf{P}_{\mathrm{planted}} =
2^{-n} \sum_{x \in \{0,1\}^n} \mathbf{P}_x$ on $\mathcal{F}_{n,m}^k$. -/
noncomputable def plantedDist (n m k : ℕ) : Measure (KFormula n m k) :=
  ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ x : Fin n → Bool, plantedGiven n m k x

/-- Definitional unfolding of `plantedDist`. -/
theorem plantedDist_def (n m k : ℕ) :
    plantedDist n m k = ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ x : Fin n → Bool, plantedGiven n m k x := rfl

/-- The uniform distribution $\mathbf{P}_{\mathrm{SAT}}$ on satisfiable formulas in
$\mathcal{F}_{n,m}^k$. -/
noncomputable def uniformSatDist (n m k : ℕ) : Measure (KFormula n m k) :=
  uniformOn {φ : KFormula n m k | φ.IsSat}

/-- Definitional unfolding of `uniformSatDist`. -/
theorem uniformSatDist_def (n m k : ℕ) :
    uniformSatDist n m k = uniformOn {φ : KFormula n m k | φ.IsSat} := rfl

/-- When $k \le n$, `KFormula n m k` is nonempty. -/
theorem nonempty_kFormula {n m k : ℕ} (hkn : k ≤ n) :
    Nonempty (KFormula n m k) := by
  have hpos : 0 < Fintype.card (KFormula n m k) := by
    rw [card_kFormula]
    exact Nat.pow_pos (Nat.mul_pos (Nat.two_pow_pos k) (Nat.descFactorial_pos.mpr hkn))
  exact Fintype.card_pos_iff.mp hpos

/-- When $1 \le k \le n$, the set of formulas satisfied by any fixed assignment `x` is nonempty. -/
theorem nonempty_satisfied_kFormula {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → Bool) :
    {φ : KFormula n m k | φ.eval x = true}.Nonempty := by
  have hpos : 0 < (Finset.univ.filter fun φ : KFormula n m k ↦ φ.eval x = true).card := by
    rw [card_kFormula_satisfied]
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact Nat.pow_pos (Nat.mul_pos (by omega) (Nat.descFactorial_pos.mpr hkn))
  obtain ⟨φ, hφ⟩ := Finset.card_pos.mp hpos
  exact ⟨φ, (Finset.mem_filter.mp hφ).2⟩

/-- When $k \le n$, `unifDist n m k` is a probability measure. -/
theorem isProbabilityMeasure_unifDist {n m k : ℕ} (hkn : k ≤ n) :
    IsProbabilityMeasure (unifDist n m k) := by
  let _ : Nonempty (KFormula n m k) := nonempty_kFormula hkn
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- When $1 \le k \le n$, `plantedGiven n m k x` is a probability measure. -/
theorem isProbabilityMeasure_plantedGiven {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : Fin n → Bool) :
    IsProbabilityMeasure (plantedGiven n m k x) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (nonempty_satisfied_kFormula hk hkn x)

/-- When $1 \le k \le n$, `plantedDist n m k` is a probability measure. -/
theorem isProbabilityMeasure_plantedDist {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsProbabilityMeasure (plantedDist n m k) := by
  refine ⟨?_⟩
  have huniv : ∀ x : Fin n → Bool, plantedGiven n m k x Set.univ = 1 := fun x ↦ by
    let _ := isProbabilityMeasure_plantedGiven (m := m) hk hkn x
    exact measure_univ
  simp [plantedDist_def, huniv, ENNReal.inv_mul_cancel]

/-- Maximum of type-I and type-II error probabilities
$\mathbf{P}_{\mathrm{unif}}(\Psi(\phi) = 1) \vee \mathbf{P}_{\mathrm{planted}}(\Psi(\phi) = 0)$
of a statistical test $\Psi : \mathcal{F}_{n,m}^k \to \mathrm{Bool}$. -/
noncomputable def testRisk (n m k : ℕ) (ψ : KFormula n m k → Bool) : ℝ :=
  max ((unifDist n m k).real {φ | ψ φ = true}) ((plantedDist n m k).real {φ | ψ φ = false})

/-- Definitional unfolding of `testRisk`. -/
theorem testRisk_def (n m k : ℕ) (ψ : KFormula n m k → Bool) :
    testRisk n m k ψ =
      max ((unifDist n m k).real {φ | ψ φ = true}) ((plantedDist n m k).real {φ | ψ φ = false}) :=
  rfl

/-- The satisfiability test $\Psi_{\mathrm{SAT}}(\phi) = \mathbf{1}\{\phi \in \mathsf{SAT}\}$. -/
noncomputable def satTest (n m k : ℕ) (φ : KFormula n m k) : Bool := by
  classical
  exact decide φ.IsSat

/-- Definitional unfolding of `satTest`. -/
theorem satTest_def (n m k : ℕ) (φ : KFormula n m k) :
    satTest n m k φ = @decide φ.IsSat (Classical.propDecidable _) := rfl

/-- Closed-form expected number of satisfying assignments
$\mathbb{E}_{\mathrm{unif}}[Z] = 2^n (1 - 2^{-k})^m$. -/
noncomputable def expectedSatCountUnif (n m k : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ k) ^ m

/-- Definitional unfolding of `expectedSatCountUnif`. -/
theorem expectedSatCountUnif_def (n m k : ℕ) :
    expectedSatCountUnif n m k = (2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ k) ^ m := rfl

/-- Positivity of `expectedSatCountUnif` for $k \ge 1$. -/
theorem expectedSatCountUnif_pos (n m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 < expectedSatCountUnif n m k := by
  rw [expectedSatCountUnif_def]
  have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hbase : 0 < 1 - (2 : ℝ)⁻¹ ^ k := by linarith
  positivity

/-- The likelihood-ratio test
$\Psi_{\mathrm{LR}}(\phi) = \mathbf{1}\{Z(\phi) > \mathbb{E}_{\mathrm{unif}}[Z]\}$. -/
noncomputable def lrTest (n m k : ℕ) (φ : KFormula n m k) : Bool :=
  decide (expectedSatCountUnif n m k < (φ.satCount : ℝ))

/-- Definitional unfolding of `lrTest`. -/
theorem lrTest_def (n m k : ℕ) (φ : KFormula n m k) :
    lrTest n m k φ = decide (expectedSatCountUnif n m k < (φ.satCount : ℝ)) := rfl

/-- The sequence of first variables of the $m$ clauses of `φ` (when $1 \le k$). -/
def firstVarSeq {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) : Fin m → Fin n :=
  fun j ↦ ((φ j).1 ⟨0, hk⟩).var

/-- Definitional unfolding of `firstVarSeq`. -/
theorem firstVarSeq_def {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) (j : Fin m) :
    firstVarSeq hk φ j = ((φ j).1 ⟨0, hk⟩).var := rfl

/-- The sequence of polarities of the first literals of the $m$ clauses of `φ` (when $1 \le k$). -/
def firstPolSeq {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) : Fin m → Bool :=
  fun j ↦ ((φ j).1 ⟨0, hk⟩).polarity

/-- Definitional unfolding of `firstPolSeq`. -/
theorem firstPolSeq_def {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) (j : Fin m) :
    firstPolSeq hk φ j = ((φ j).1 ⟨0, hk⟩).polarity := rfl

/-- The set $G_i(v) = \{j \in \mathrm{Fin}\,m \mid v_j = i\}$ of clause indices whose first
variable is $i$. -/
def firstVarFiber {n m : ℕ} (v : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ v j = i

/-- Definitional unfolding of `firstVarFiber`. -/
theorem firstVarFiber_def {n m : ℕ} (v : Fin m → Fin n) (i : Fin n) :
    firstVarFiber v i = Finset.univ.filter fun j ↦ v j = i := rfl

/-- The first-two-occurrence sign signature $\sigma_i(v, b) \in \{-1, 0, 1\}$ for variable $i$:
`0` if $|G_i(v)| < 2$, `1` if the first two clauses in $G_i(v)$ have equal first polarity, and `-1`
if they have opposite polarities. -/
noncomputable def firstTwoSign {n m : ℕ} (v : Fin m → Fin n) (b : Fin m → Bool) (i : Fin n) : ℤ :=
  if h : 2 ≤ (firstVarFiber v i).card then
    let emb := (firstVarFiber v i).orderEmbOfFin rfl
    if b (emb ⟨0, by omega⟩) = b (emb ⟨1, by omega⟩) then 1 else -1
  else 0

/-- Definitional unfolding of `firstTwoSign`. -/
theorem firstTwoSign_def {n m : ℕ} (v : Fin m → Fin n) (b : Fin m → Bool) (i : Fin n) :
    firstTwoSign v b i =
      if h : 2 ≤ (firstVarFiber v i).card then
        let emb := (firstVarFiber v i).orderEmbOfFin rfl
        if b (emb ⟨0, by omega⟩) = b (emb ⟨1, by omega⟩) then 1 else -1
      else 0 := rfl

/-- Number $T(\phi)$ of variables appearing at least twice as the first literal of a clause. -/
noncomputable def doubleHitVarCount {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) i ≠ 0).card

/-- Definitional unfolding of `doubleHitVarCount`. -/
theorem doubleHitVarCount_def {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    doubleHitVarCount hk φ =
      (Finset.univ.filter fun i : Fin n ↦
        firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) i ≠ 0).card := rfl

/-- Number $P(\phi)$ of double-hit variables whose first two appearances as first literal have the
same polarity. -/
noncomputable def sameSignPairCount {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) i = 1).card

/-- Definitional unfolding of `sameSignPairCount`. -/
theorem sameSignPairCount_def {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    sameSignPairCount hk φ =
      (Finset.univ.filter fun i : Fin n ↦
        firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) i = 1).card := rfl

/-- Number $D(\phi)$ of double-hit variables whose first two appearances as first literal have
opposite polarities. -/
noncomputable def diffSignPairCount {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) i = -1).card

/-- Definitional unfolding of `diffSignPairCount`. -/
theorem diffSignPairCount_def {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    diffSignPairCount hk φ =
      (Finset.univ.filter fun i : Fin n ↦
        firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) i = -1).card := rfl

/-- Identity $P(\phi) + D(\phi) = T(\phi)$. -/
theorem sameSignPairCount_add_diffSignPairCount {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    sameSignPairCount hk φ + diffSignPairCount hk φ = doubleHitVarCount hk φ := by
  classical
  rw [sameSignPairCount_def, diffSignPairCount_def, doubleHitVarCount_def,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, firstTwoSign_def]
    split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

/-- `doubleHitVarCount hk φ` coincides with `ProbabilityTheory.doubleHitCount` applied to the
first-variable sequence `firstVarSeq hk φ`. -/
theorem doubleHitVarCount_eq_doubleHitCount {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    doubleHitVarCount hk φ = PaperLib.ProbabilityTheory.doubleHitCount (firstVarSeq hk φ) := by
  classical
  rw [doubleHitVarCount_def, PaperLib.ProbabilityTheory.doubleHitCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext i
  rw [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
  simp only [Finset.mem_univ, true_and, firstTwoSign_def, firstVarFiber_def]
  have hncard : {j : Fin m | firstVarSeq hk φ j = i}.ncard =
      (Finset.univ.filter fun j : Fin m ↦ firstVarSeq hk φ j = i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j
    simp
  rw [hncard]
  by_cases h1 : 2 ≤ (Finset.univ.filter fun j : Fin m ↦ firstVarSeq hk φ j = i).card
  · simp only [h1, ↓reduceDIte, iff_true]
    split_ifs <;> omega
  · simp [h1]

/-- Critical threshold $\frac{1}{2} + \frac{1}{[2(2^k - 1)]^2}$ for the variable-coupling test
$\Psi_{\mathrm{COU}}$. -/
noncomputable def couThreshold (k : ℕ) : ℝ :=
  1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1)) ^ 2

/-- Definitional unfolding of `couThreshold`. -/
theorem couThreshold_def (k : ℕ) :
    couThreshold k = 1 / 2 + 1 / (2 * ((2 : ℝ) ^ k - 1)) ^ 2 := rfl

/-- The polynomial-time variable-coupling test
$\Psi_{\mathrm{COU}}(\phi) = \mathbf{1}\{P(\phi) / T(\phi) > 1/2 + 1/[2(2^k - 1)]^2\}$. -/
noncomputable def couTest {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) : Bool :=
  decide (couThreshold k < (sameSignPairCount hk φ : ℝ) / (doubleHitVarCount hk φ : ℝ))

/-- Definitional unfolding of `couTest`. -/
theorem couTest_def {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    couTest hk φ =
      decide (couThreshold k < (sameSignPairCount hk φ : ℝ) / (doubleHitVarCount hk φ : ℝ)) :=
  rfl

/-- Constant $\tilde{C}_{k,\delta} := [2(2^k - 1)]^2 \sqrt{2 \log(2/\delta)} \vee
\sqrt{1024/\delta}$ in the variable-coupling test theorem. -/
noncomputable def couConst (k : ℕ) (δ : ℝ) : ℝ :=
  max ((2 * ((2 : ℝ) ^ k - 1)) ^ 2 * Real.sqrt (2 * Real.log (2 / δ))) (Real.sqrt (1024 / δ))

/-- Definitional unfolding of `couConst`. -/
theorem couConst_def (k : ℕ) (δ : ℝ) :
    couConst k δ =
      max ((2 * ((2 : ℝ) ^ k - 1)) ^ 2 * Real.sqrt (2 * Real.log (2 / δ)))
        (Real.sqrt (1024 / δ)) := rfl

end DistributionsAndTests

end Papers.arxiv_1401_2205
