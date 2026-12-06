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
# Literal-Flipping Symmetry and First-Literal Fiber Decomposition

This module formalizes the literal-flipping symmetry and first-literal fiber decomposition used
in Appendix A (lines 665–696) and Section 3.1 (lines 485–496) of Quentin Berthet, *Optimal
Testing for Planted Satisfiability Problems* (`arXiv:1401.2205v3`):

1. **Literal-flipping involution (`flipFormula`)**: for every assignment
   $x \in \{0,1\}^n$, flipping polarities at coordinates where $x_v = 1$ gives an involution
   $T_x : \mathcal{F}_{n,m}^k \simeq \mathcal{F}_{n,m}^k$ satisfying $(T_x \phi)(e_0) = \phi(x)$,
   preserving both the first-variable sequence $v$ and the first-two-occurrence sign signature
   $\sigma$, leaving $\mathbf{P}_{\mathrm{unif}}$ invariant, and mapping $\mathbf{P}_{x}$ to
   $\mathbf{P}_{e_0}$.
2. **First-literal fiber decomposition (`ClauseTail`, `equivClauseWithFirstVar`,
   `equivFormulaWithFirstVars`)**: decomposing ordered $k$-clauses and $k$-CNF formulas by their
   first variables and first polarities, together with exact fiber cardinalities
   (`card_fiberOfPair`) and weighted Boolean sign-signature sums (`sum_pol_weight_fiber`).

## Main declarations

* `Papers.«arxiv-1401.2205».zeroAssign`, `Papers.«arxiv-1401.2205».flipLiteral`,
  `Papers.«arxiv-1401.2205».flipClause`, `Papers.«arxiv-1401.2205».flipFormula`:
  literal-flipping involution $T_x : \mathcal{F}_{n,m}^k \simeq \mathcal{F}_{n,m}^k$.
* `Papers.«arxiv-1401.2205».flipFormula_eval_zeroAssign`,
  `Papers.«arxiv-1401.2205».firstVarSeq_flipFormula`,
  `Papers.«arxiv-1401.2205».firstTwoSign_flipFormula`,
  `Papers.«arxiv-1401.2205».map_flipFormula_unifDist`,
  `Papers.«arxiv-1401.2205».map_flipFormula_plantedGiven`:
  evaluation, signature-preservation, and measure-pushforward properties of `flipFormula`.
* `Papers.«arxiv-1401.2205».ClauseTail`,
  `Papers.«arxiv-1401.2205».equivClauseWithFirstVar`,
  `Papers.«arxiv-1401.2205».equivFormulaWithFirstVars`:
  first-literal equivalence decompositions of clauses and formulas.
* `Papers.«arxiv-1401.2205».sum_prod_bool_eq_pow`,
  `Papers.«arxiv-1401.2205».sum_prod_bool_same_eq`,
  `Papers.«arxiv-1401.2205».sum_prod_bool_diff_eq`,
  `Papers.«arxiv-1401.2205».sum_pol_weight_fiber`:
  weighted Boolean product sums conditioned on first-two-occurrence signs.
* `Papers.«arxiv-1401.2205».fiberOfPair`, `Papers.«arxiv-1401.2205».IsValidPair`,
  `Papers.«arxiv-1401.2205».pairSameCount`, `Papers.«arxiv-1401.2205».pairDiffCount`,
  `Papers.«arxiv-1401.2205».isValidPair_of_formula`, `Papers.«arxiv-1401.2205».card_fiberOfPair`:
  fibers of $(v, \sigma)$, validity predicate, sign counts, and exact fiber cardinality.

## Source correspondence

From `Ber14_arxiv_v3.tex` (`arXiv:1401.2205v3`):

* Appendix A (lines 665–696): `flipFormula`, `flipFormula_eval_zeroAssign`,
  `firstVarSeq_flipFormula`, `firstTwoSign_flipFormula`, `card_fiberOfPair`.
* Section 3.1, Theorem 3.1 proof (lines 485–491): `map_flipFormula_plantedGiven`,
  `equivFormulaWithFirstVars`, `sum_pol_weight_fiber`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_1401_2205

/-! ### Literal-Flipping Symmetry -/

section FlipSymmetry

/-- All-zeros assignment $e_0 \in \{0,1\}^n$. -/
def zeroAssign (n : ℕ) : Fin n → Bool :=
  fun _ ↦ false

/-- Flips a literal `l` according to assignment `x`: `polarity ↦ polarity ^^ x l.var`. -/
def flipLiteral {n : ℕ} (x : Fin n → Bool) (l : BooleanFunction.Literal n) :
    BooleanFunction.Literal n :=
  ⟨l.var, Bool.xor l.polarity (x l.var)⟩

/-- Flipping twice with the same assignment `x` is the identity on literals. -/
@[simp]
theorem flipLiteral_flipLiteral {n : ℕ} (x : Fin n → Bool) (l : BooleanFunction.Literal n) :
    flipLiteral x (flipLiteral x l) = l := by
  refine BooleanFunction.Literal.ext rfl ?_
  dsimp [flipLiteral]
  cases h1 : l.polarity <;> cases h2 : x l.var <;> rfl

/-- Evaluating `flipLiteral x l` at `zeroAssign n` equals evaluating `l` at `x`. -/
@[simp]
theorem flipLiteral_eval_zeroAssign {n : ℕ} (x : Fin n → Bool) (l : BooleanFunction.Literal n) :
    (flipLiteral x l).eval (zeroAssign n) = l.eval x := by
  simp only [BooleanFunction.Literal.eval_def, flipLiteral, zeroAssign]
  cases h1 : l.polarity <;> cases h2 : x l.var <;> rfl

/-- Literal-flipping involution on ordered $k$-clauses. -/
def flipClause {n k : ℕ} (x : Fin n → Bool) : OrderedKClause n k ≃ OrderedKClause n k where
  toFun c := ⟨fun j ↦ flipLiteral x (c.1 j), c.2⟩
  invFun c := ⟨fun j ↦ flipLiteral x (c.1 j), c.2⟩
  left_inv c := by
    apply Subtype.ext
    funext j
    exact flipLiteral_flipLiteral x (c.1 j)
  right_inv c := by
    apply Subtype.ext
    funext j
    exact flipLiteral_flipLiteral x (c.1 j)

/-- Evaluating `flipClause x c` at `zeroAssign n` equals evaluating `c` at `x`. -/
@[simp]
theorem flipClause_eval_zeroAssign {n k : ℕ} (x : Fin n → Bool) (c : OrderedKClause n k) :
    (flipClause x c).eval (zeroAssign n) = c.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp [OrderedKClause.eval_eq_true_iff, flipClause]

/-- Literal-flipping involution $T_x : \mathcal{F}_{n,m}^k \simeq \mathcal{F}_{n,m}^k$. -/
def flipFormula {n m k : ℕ} (x : Fin n → Bool) : KFormula n m k ≃ KFormula n m k where
  toFun φ := fun i ↦ flipClause x (φ i)
  invFun φ := fun i ↦ flipClause x (φ i)
  left_inv φ := by
    funext i
    exact (flipClause x).left_inv (φ i)
  right_inv φ := by
    funext i
    exact (flipClause x).right_inv (φ i)

/-- Evaluating `flipFormula x φ` at `zeroAssign n` equals evaluating `φ` at `x`. -/
@[simp]
theorem flipFormula_eval_zeroAssign {n m k : ℕ} (x : Fin n → Bool) (φ : KFormula n m k) :
    (flipFormula x φ).eval (zeroAssign n) = φ.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp [KFormula.eval_eq_true_iff, flipFormula]

/-- `flipFormula x` preserves the first-variable sequence `firstVarSeq`. -/
@[simp]
theorem firstVarSeq_flipFormula {n m k : ℕ} (hk : 1 ≤ k) (x : Fin n → Bool)
    (φ : KFormula n m k) :
    firstVarSeq hk (flipFormula x φ) = firstVarSeq hk φ := rfl

/-- `flipFormula x` preserves the first-two-occurrence sign signature `firstTwoSign`. -/
theorem firstTwoSign_flipFormula {n m k : ℕ} (hk : 1 ≤ k) (x : Fin n → Bool)
    (φ : KFormula n m k) :
    firstTwoSign (firstVarSeq hk (flipFormula x φ)) (firstPolSeq hk (flipFormula x φ)) =
      firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ) := by
  funext i
  rw [firstVarSeq_flipFormula]
  simp only [firstTwoSign_def]
  by_cases hcard : 2 ≤ (firstVarFiber (firstVarSeq hk φ) i).card
  · simp only [hcard, ↓reduceDIte]
    set emb := (firstVarFiber (firstVarSeq hk φ) i).orderEmbOfFin rfl
    have hv0 : firstVarSeq hk φ (emb ⟨0, by omega⟩) = i :=
      (Finset.mem_filter.mp
        (Finset.orderEmbOfFin_mem (firstVarFiber (firstVarSeq hk φ) i) rfl ⟨0, by omega⟩)).2
    have hv1 : firstVarSeq hk φ (emb ⟨1, by omega⟩) = i :=
      (Finset.mem_filter.mp
        (Finset.orderEmbOfFin_mem (firstVarFiber (firstVarSeq hk φ) i) rfl ⟨1, by omega⟩)).2
    have hpol0 :
        firstPolSeq hk (flipFormula x φ) (emb ⟨0, by omega⟩) =
          Bool.xor (firstPolSeq hk φ (emb ⟨0, by omega⟩)) (x i) :=
      congrArg (Bool.xor _) (congrArg x hv0)
    have hpol1 :
        firstPolSeq hk (flipFormula x φ) (emb ⟨1, by omega⟩) =
          Bool.xor (firstPolSeq hk φ (emb ⟨1, by omega⟩)) (x i) :=
      congrArg (Bool.xor _) (congrArg x hv1)
    have heq_iff :
        (firstPolSeq hk (flipFormula x φ) (emb ⟨0, by omega⟩) =
          firstPolSeq hk (flipFormula x φ) (emb ⟨1, by omega⟩)) ↔
        (firstPolSeq hk φ (emb ⟨0, by omega⟩) =
          firstPolSeq hk φ (emb ⟨1, by omega⟩)) := by
      rw [hpol0, hpol1]
      cases h0 : firstPolSeq hk φ (emb ⟨0, by omega⟩) <;>
        cases h1 : firstPolSeq hk φ (emb ⟨1, by omega⟩) <;>
        cases hx : x i <;> simp
    by_cases heq :
        firstPolSeq hk φ (emb ⟨0, by omega⟩) = firstPolSeq hk φ (emb ⟨1, by omega⟩)
    · have heq' := heq_iff.mpr heq
      simp [heq, heq']
    · have heq' :
          firstPolSeq hk (flipFormula x φ) (emb ⟨0, by omega⟩) ≠
            firstPolSeq hk (flipFormula x φ) (emb ⟨1, by omega⟩) :=
        fun h ↦ heq (heq_iff.mp h)
      simp [heq, heq']
  · simp [hcard]

/-- `unifDist n m k` is invariant under the literal-flipping bijection `flipFormula x`. -/
theorem map_flipFormula_unifDist {n m k : ℕ} (hkn : k ≤ n) (x : Fin n → Bool) :
    (unifDist n m k).map (flipFormula x) = unifDist n m k := by
  let _ : Nonempty (KFormula n m k) := nonempty_kFormula hkn
  ext s hs
  rw [Measure.map_apply (measurable_of_finite _) hs, unifDist_def, uniformOn_univ,
    uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  have hcard :
      (Set.toFinite ((flipFormula x) ⁻¹' s)).toFinset.card =
        (Set.toFinite s).toFinset.card := by
    refine Finset.card_bij (fun φ _ ↦ flipFormula x φ) ?_ ?_ ?_
    · intro φ hφ
      rw [Set.Finite.mem_toFinset, Set.mem_preimage] at hφ
      exact (Set.Finite.mem_toFinset _).mpr hφ
    · intro φ₁ _ φ₂ _ h
      exact (flipFormula x).injective h
    · intro ψ hψ
      rw [Set.Finite.mem_toFinset] at hψ
      refine ⟨(flipFormula x).symm ψ, (Set.Finite.mem_toFinset _).mpr ?_,
        (flipFormula x).apply_symm_apply ψ⟩
      simpa using hψ
  simpa [Set.ncard_eq_toFinset_card] using hcard

/-- Pushing forward `plantedGiven n m k x` by `flipFormula x` gives
`plantedGiven n m k (zeroAssign n)`. -/
theorem map_flipFormula_plantedGiven {n m k : ℕ} (x : Fin n → Bool) :
    (plantedGiven n m k x).map (flipFormula x) = plantedGiven n m k (zeroAssign n) := by
  classical
  ext s hs
  simp only [Measure.map_apply (measurable_of_finite _) hs, plantedGiven_def, uniformOn,
    cond_apply (Set.toFinite _).measurableSet,
    Measure.count_apply_finite _ ((Set.toFinite _).inter_of_left _),
    Measure.count_apply_finite _ (Set.toFinite _)]
  have h_inter :
      (Set.toFinite
        ({φ : KFormula n m k | φ.eval x = true} ∩ ((flipFormula x) ⁻¹' s))).toFinset.card =
      (Set.toFinite
        ({ψ : KFormula n m k | ψ.eval (zeroAssign n) = true} ∩ s)).toFinset.card := by
    refine Finset.card_bij (fun φ _ ↦ flipFormula x φ) ?_ ?_ ?_
    · intro φ hφ
      rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_preimage] at hφ
      rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq,
        flipFormula_eval_zeroAssign]
      exact hφ
    · intro φ₁ _ φ₂ _ h
      exact (flipFormula x).injective h
    · intro ψ hψ
      rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq] at hψ
      refine ⟨(flipFormula x).symm ψ, (Set.Finite.mem_toFinset _).mpr ?_,
        (flipFormula x).apply_symm_apply ψ⟩
      rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        (flipFormula x).apply_symm_apply ψ]
      refine ⟨?_, hψ.2⟩
      have hev := flipFormula_eval_zeroAssign x ((flipFormula x).symm ψ)
      rw [(flipFormula x).apply_symm_apply ψ, hψ.1] at hev
      exact hev.symm
  have h_tot :
      (Set.toFinite {φ : KFormula n m k | φ.eval x = true}).toFinset.card =
        (Set.toFinite {ψ : KFormula n m k | ψ.eval (zeroAssign n) = true}).toFinset.card := by
    have h1 :
        (Set.toFinite {φ : KFormula n m k | φ.eval x = true}).toFinset =
          Finset.univ.filter fun φ : KFormula n m k ↦ φ.eval x = true := by
      ext φ; simp
    have h2 :
        (Set.toFinite {ψ : KFormula n m k | ψ.eval (zeroAssign n) = true}).toFinset =
          Finset.univ.filter fun ψ : KFormula n m k ↦ ψ.eval (zeroAssign n) = true := by
      ext ψ; simp
    rw [h1, h2, card_kFormula_satisfied, card_kFormula_satisfied]
  rw [h_inter, h_tot]

end FlipSymmetry

/-! ### Fiber Decomposition of $(v, \sigma)$ and Boolean Weight Identities -/

section FiberDecomposition

/-- The fiber of formulas in $\mathcal{F}_{n,m}^k$ having first-variable sequence `v` and
first-two-occurrence sign signature `σ`. -/
noncomputable def fiberOfPair {n m k : ℕ} (hk : 1 ≤ k) (v : Fin m → Fin n) (σ : Fin n → ℤ) :
    Set (KFormula n m k) :=
  {φ | firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ}

/-- Definitional unfolding of `fiberOfPair`. -/
theorem fiberOfPair_def {n m k : ℕ} (hk : 1 ≤ k) (v : Fin m → Fin n) (σ : Fin n → ℤ) :
    fiberOfPair hk v σ =
      {φ | firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ} := rfl

/-- Membership characterization for `fiberOfPair`. -/
@[simp]
theorem mem_fiberOfPair_iff {n m k : ℕ} (hk : 1 ≤ k) (v : Fin m → Fin n) (σ : Fin n → ℤ)
    (φ : KFormula n m k) :
    φ ∈ fiberOfPair hk v σ ↔
      firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ :=
  Iff.rfl

/-- Validity predicate for a signature `σ : Fin n → ℤ` relative to a first-variable sequence `v`:
`σ i ∈ {1, -1}` when variable `i` appears at least twice as first variable, and `σ i = 0`
otherwise. -/
def IsValidPair {n m : ℕ} (v : Fin m → Fin n) (σ : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, if 2 ≤ (firstVarFiber v i).card then σ i = 1 ∨ σ i = -1 else σ i = 0

/-- Number of variables $i$ with $\sigma_i = 1$. -/
def pairSameCount (n : ℕ) (σ : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card

/-- Definitional unfolding of `pairSameCount`. -/
theorem pairSameCount_def (n : ℕ) (σ : Fin n → ℤ) :
    pairSameCount n σ = (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card := rfl

/-- Number of variables $i$ with $\sigma_i = -1$. -/
def pairDiffCount (n : ℕ) (σ : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = -1).card

/-- Definitional unfolding of `pairDiffCount`. -/
theorem pairDiffCount_def (n : ℕ) (σ : Fin n → ℤ) :
    pairDiffCount n σ = (Finset.univ.filter fun i : Fin n ↦ σ i = -1).card := rfl

/-- On any formula `φ`, `pairSameCount` agrees with `sameSignPairCount`. -/
theorem pairSameCount_firstTwoSign_eq {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    pairSameCount n (firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ)) =
      sameSignPairCount hk φ := rfl

/-- On any formula `φ`, `pairDiffCount` agrees with `diffSignPairCount`. -/
theorem pairDiffCount_firstTwoSign_eq {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    pairDiffCount n (firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ)) =
      diffSignPairCount hk φ := rfl

/-- For every formula `φ`, `(firstVarSeq hk φ, firstTwoSign ...)` satisfies `IsValidPair`. -/
theorem isValidPair_of_formula {n m k : ℕ} (hk : 1 ≤ k) (φ : KFormula n m k) :
    IsValidPair (firstVarSeq hk φ) (firstTwoSign (firstVarSeq hk φ) (firstPolSeq hk φ)) := by
  intro i
  simp only [firstTwoSign_def]
  split_ifs with hcard hpol
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rfl

/-- Tail type of an ordered $k$-clause whose first variable is fixed to `u : Fin n`. -/
abbrev ClauseTail (n k : ℕ) (u : Fin n) : Type :=
  (Fin (k - 1) ↪ {w : Fin n // w ≠ u}) × (Fin (k - 1) → Bool)

/-- Cardinality of `ClauseTail n k u` is `(n - 1).descFactorial (k - 1) * 2 ^ (k - 1)`. -/
theorem card_clauseTail (n k : ℕ) (u : Fin n) :
    Fintype.card (ClauseTail n k u) = (n - 1).descFactorial (k - 1) * 2 ^ (k - 1) := by
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- Equivalence between `{c : OrderedKClause n k // (c.1 ⟨0, hk⟩).var = u}` and
`Bool × ClauseTail n k u`. -/
def equivClauseWithFirstVar {n k : ℕ} (hk : 1 ≤ k) (u : Fin n) :
    {c : OrderedKClause n k // (c.1 ⟨0, hk⟩).var = u} ≃ Bool × ClauseTail n k u where
  toFun c :=
    ((c.1.1 ⟨0, hk⟩).polarity,
     (⟨fun r : Fin (k - 1) ↦
        ⟨(c.1.1 ⟨r.val + 1, by omega⟩).var, fun h ↦ by
          have hinj := c.1.2 (h.trans c.2.symm)
          have h0 := congrArg Fin.val hinj
          dsimp at h0
          omega⟩,
       fun r₁ r₂ h ↦ by
        have hinj := c.1.2 (congrArg Subtype.val h)
        have h0 := congrArg Fin.val hinj
        dsimp at h0
        exact Fin.ext (by omega)⟩,
      fun r : Fin (k - 1) ↦ (c.1.1 ⟨r.val + 1, by omega⟩).polarity))
  invFun p :=
    ⟨⟨fun j : Fin k ↦
        if hj : j.val = 0 then
          ⟨u, p.1⟩
        else
          ⟨(p.2.1 ⟨j.val - 1, by omega⟩).1, p.2.2 ⟨j.val - 1, by omega⟩⟩,
      fun j₁ j₂ h ↦ by
        by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
        · exact Fin.ext (by omega)
        · simp only [h1, h2, ↓reduceDIte] at h
          exact False.elim ((p.2.1 ⟨j₂.val - 1, by omega⟩).2 h.symm)
        · simp only [h1, h2, ↓reduceDIte] at h
          exact False.elim ((p.2.1 ⟨j₁.val - 1, by omega⟩).2 h)
        · simp only [h1, h2, ↓reduceDIte] at h
          have hinj := p.2.1.injective (Subtype.ext h)
          have hv := congrArg Fin.val hinj
          dsimp at hv
          exact Fin.ext (by omega)⟩,
     by simp⟩
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
      subst hj0
      simp only [↓reduceDIte]
      exact BooleanFunction.Literal.ext c.2.symm rfl
    · simp only [hj, ↓reduceDIte]
      have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      refine BooleanFunction.Literal.ext ?_ ?_
      · change (c.1.1 ⟨j.val - 1 + 1, by omega⟩).var = (c.1.1 j).var
        rw [hidx]
      · change (c.1.1 ⟨j.val - 1 + 1, by omega⟩).polarity = (c.1.1 j).polarity
        rw [hidx]
  right_inv p := by
    rcases p with ⟨b, emb, pol⟩
    refine Prod.ext rfl (Prod.ext (DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl) (funext fun _ ↦ rfl))

/-- Number of tails in `ClauseTail n k u` such that the resulting clause with first literal
`(u, b)` is satisfied by `zeroAssign n`:
`(n - 1).descFactorial (k - 1) * (if b then 2 ^ (k - 1) - 1 else 2 ^ (k - 1))`. -/
theorem card_clauseTail_sat_zeroAssign {n k : ℕ} (hk : 1 ≤ k) (u : Fin n) (b : Bool) :
    (Finset.univ.filter fun t : ClauseTail n k u ↦
      ((equivClauseWithFirstVar hk u).symm (b, t)).1.eval (zeroAssign n) = true).card =
      (n - 1).descFactorial (k - 1) * (if b then 2 ^ (k - 1) - 1 else 2 ^ (k - 1)) := by
  classical
  cases hb : b
  · have hall :
        (Finset.univ.filter fun t : ClauseTail n k u ↦
          ((equivClauseWithFirstVar hk u).symm (false, t)).1.eval (zeroAssign n) = true) =
          Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        OrderedKClause.eval_eq_true_iff]
      refine ⟨⟨0, hk⟩, ?_⟩
      simp [equivClauseWithFirstVar, BooleanFunction.Literal.eval_def, zeroAssign]
    rw [hall, Finset.card_univ, card_clauseTail]
    simp
  · have hev_iff :
        ∀ t : ClauseTail n k u,
          ((equivClauseWithFirstVar hk u).symm (true, t)).1.eval (zeroAssign n) = true ↔
            ∃ r : Fin (k - 1), t.2 r = false := by
      intro t
      rw [OrderedKClause.eval_eq_true_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, hj⟩
        by_cases hj0 : j.val = 0
        · simp [equivClauseWithFirstVar, hj0, BooleanFunction.Literal.eval_def,
            zeroAssign] at hj
        · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          simpa [equivClauseWithFirstVar, hj0, BooleanFunction.Literal.eval_def,
            zeroAssign] using hj.symm
      · rintro ⟨r, hr⟩
        refine ⟨⟨r.val + 1, by omega⟩, ?_⟩
        simp [equivClauseWithFirstVar, BooleanFunction.Literal.eval_def, zeroAssign, hr]
    have hcomp :=
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (ClauseTail n k u)))
        (p := fun t : ClauseTail n k u ↦ ∃ r : Fin (k - 1), t.2 r = false)
    have hunsat :
        (Finset.univ.filter fun t : ClauseTail n k u ↦ ¬ ∃ r : Fin (k - 1), t.2 r = false).card =
          (n - 1).descFactorial (k - 1) := by
      have hbij :
          (Finset.univ.filter fun t : ClauseTail n k u ↦
            ¬ ∃ r : Fin (k - 1), t.2 r = false).card =
          (Finset.univ : Finset (Fin (k - 1) ↪ {w : Fin n // w ≠ u})).card := by
        refine Finset.card_bij
          (s := Finset.univ.filter fun t : ClauseTail n k u ↦ ¬ ∃ r : Fin (k - 1), t.2 r = false)
          (t := Finset.univ)
          (fun t _ ↦ t.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists] at ht₁ ht₂
          refine Prod.ext h1 (funext fun r ↦ ?_)
          have h1r : t₁.2 r = true := Bool.eq_true_of_not_eq_false (ht₁ r)
          have h2r : t₂.2 r = true := Bool.eq_true_of_not_eq_false (ht₂ r)
          rw [h1r, h2r]
        · intro emb _
          exact ⟨(emb, fun _ ↦ true), by simp, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hcongr :
        (Finset.univ.filter fun t : ClauseTail n k u ↦
          ((equivClauseWithFirstVar hk u).symm (true, t)).1.eval (zeroAssign n) = true).card =
        (Finset.univ.filter fun t : ClauseTail n k u ↦ ∃ r : Fin (k - 1), t.2 r = false).card := by
      congr 1
      ext t
      simp [hev_iff]
    rw [hcongr]
    rw [hunsat, Finset.card_univ, card_clauseTail] at hcomp
    have h1le : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have hmul :
        (n - 1).descFactorial (k - 1) * (2 ^ (k - 1) - 1) + (n - 1).descFactorial (k - 1) =
          (n - 1).descFactorial (k - 1) * 2 ^ (k - 1) := by
      calc
        (n - 1).descFactorial (k - 1) * (2 ^ (k - 1) - 1) + (n - 1).descFactorial (k - 1)
            = (n - 1).descFactorial (k - 1) * (2 ^ (k - 1) - 1 + 1) := by ring
        _ = (n - 1).descFactorial (k - 1) * 2 ^ (k - 1) := by rw [Nat.sub_add_cancel h1le]
    simp only [↓reduceIte]
    omega

/-- Decomposition of `{φ : KFormula n m k // firstVarSeq hk φ = v}` into
`(Fin m → Bool) × (∀ j : Fin m, ClauseTail n k (v j))`. -/
def equivFormulaWithFirstVars {n m k : ℕ} (hk : 1 ≤ k) (v : Fin m → Fin n) :
    {φ : KFormula n m k // firstVarSeq hk φ = v} ≃
      (Fin m → Bool) × (∀ j : Fin m, ClauseTail n k (v j)) where
  toFun φ :=
    (fun j ↦ (equivClauseWithFirstVar hk (v j) ⟨φ.1 j, congrFun φ.2 j⟩).1,
     fun j ↦ (equivClauseWithFirstVar hk (v j) ⟨φ.1 j, congrFun φ.2 j⟩).2)
  invFun p :=
    ⟨fun j ↦ ((equivClauseWithFirstVar hk (v j)).symm (p.1 j, p.2 j)).1,
     funext fun j ↦ ((equivClauseWithFirstVar hk (v j)).symm (p.1 j, p.2 j)).2⟩
  left_inv φ := by
    apply Subtype.ext
    funext j
    have h := (equivClauseWithFirstVar hk (v j)).left_inv ⟨φ.1 j, congrFun φ.2 j⟩
    exact congrArg Subtype.val h
  right_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · have h := (equivClauseWithFirstVar hk (v j)).right_inv (p.1 j, p.2 j)
      exact congrArg Prod.fst h
    · have h := (equivClauseWithFirstVar hk (v j)).right_inv (p.1 j, p.2 j)
      exact congrArg Prod.snd h

/-- Exact count of formulas `φ : KFormula n m k` with `firstVarSeq hk φ = v`,
`firstPolSeq hk φ ∈ S`, and `φ.eval (zeroAssign n) = true`. -/
theorem card_firstVarSeq_sat_zeroAssign_mem {n m k : ℕ} (hk : 1 ≤ k) (v : Fin m → Fin n)
    (S : Finset (Fin m → Bool)) :
    (Finset.univ.filter fun φ : KFormula n m k ↦
      firstVarSeq hk φ = v ∧ firstPolSeq hk φ ∈ S ∧ φ.eval (zeroAssign n) = true).card =
    ∑ b ∈ S,
      ∏ j : Fin m,
        (n - 1).descFactorial (k - 1) * (if b j then 2 ^ (k - 1) - 1 else 2 ^ (k - 1)) := by
  classical
  let e := equivFormulaWithFirstVars hk v
  have hbij :
      (Finset.univ.filter fun φ : KFormula n m k ↦
        firstVarSeq hk φ = v ∧ firstPolSeq hk φ ∈ S ∧ φ.eval (zeroAssign n) = true).card =
      (Finset.univ.filter fun p : (Fin m → Bool) × (∀ j : Fin m, ClauseTail n k (v j)) ↦
        p.1 ∈ S ∧
          ∀ j : Fin m,
            ((equivClauseWithFirstVar hk (v j)).symm (p.1 j, p.2 j)).1.eval
              (zeroAssign n) = true).card := by
    refine Finset.card_bij
      (fun φ hφ ↦ e ⟨φ, ((Finset.mem_filter.mp hφ).2).1⟩) ?_ ?_ ?_
    · intro φ hφ
      have hmem := (Finset.mem_filter.mp hφ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hmem.2.1, fun j ↦ ?_⟩
      have hcl : ((equivClauseWithFirstVar hk (v j)).symm
          ((e ⟨φ, hmem.1⟩).1 j, (e ⟨φ, hmem.1⟩).2 j)).1 = φ j := by
        have h := (equivClauseWithFirstVar hk (v j)).left_inv ⟨φ j, congrFun hmem.1 j⟩
        exact congrArg Subtype.val h
      rw [hcl]
      exact (KFormula.eval_eq_true_iff _ _).mp hmem.2.2 j
    · intro φ₁ _ φ₂ _ h
      exact congrArg Subtype.val (e.injective h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(e.symm p).1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(e.symm p).2, ?_, (KFormula.eval_eq_true_iff _ _).mpr hp.2⟩
        have hp1 : firstPolSeq hk (e.symm p).1 = (e ⟨(e.symm p).1, (e.symm p).2⟩).1 := rfl
        rw [hp1, e.apply_symm_apply p]
        exact hp.1
      · have hsub :
            (⟨(e.symm p).1, (e.symm p).2⟩ : {φ : KFormula n m k // firstVarSeq hk φ = v}) =
              e.symm p := Subtype.ext rfl
        rw [hsub, e.apply_symm_apply p]
  rw [hbij]
  have hbi :
      (Finset.univ.filter fun p : (Fin m → Bool) × (∀ j : Fin m, ClauseTail n k (v j)) ↦
        p.1 ∈ S ∧
          ∀ j : Fin m,
            ((equivClauseWithFirstVar hk (v j)).symm (p.1 j, p.2 j)).1.eval
              (zeroAssign n) = true) =
      S.biUnion fun b ↦
        (Finset.univ.filter fun t : ∀ j : Fin m, ClauseTail n k (v j) ↦
          ∀ j : Fin m,
            ((equivClauseWithFirstVar hk (v j)).symm (b j, t j)).1.eval
              (zeroAssign n) = true).image (fun t ↦ (b, t)) := by
    ext ⟨b, t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hbS, ht⟩
      exact ⟨b, hbS, t, ht, rfl, rfl⟩
    · rintro ⟨b', hbS, t', ht, rfl, rfl⟩
      exact ⟨hbS, ht⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    have hpi :
        (Finset.univ.filter fun t : ∀ j : Fin m, ClauseTail n k (v j) ↦
          ∀ j : Fin m,
            ((equivClauseWithFirstVar hk (v j)).symm (b j, t j)).1.eval
              (zeroAssign n) = true) =
        Fintype.piFinset fun j : Fin m ↦
          Finset.univ.filter fun tj : ClauseTail n k (v j) ↦
            ((equivClauseWithFirstVar hk (v j)).symm (b j, tj)).1.eval (zeroAssign n) = true := by
      ext t
      simp
    rw [hpi, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact card_clauseTail_sat_zeroAssign hk (v j) (b j)
  · intro b₁ _ b₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨t₁, _, rfl⟩
    rcases h2 with ⟨t₂, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

/-- Weighted sum of `∏ a : α, w (f a)` over all `f : α → Bool` equals `(w false + w true) ^ #α`. -/
theorem sum_prod_bool_eq_pow {α : Type*} [Fintype α] [DecidableEq α] (w : Bool → ℕ) :
    ∑ f : α → Bool, ∏ a : α, w (f a) = (w false + w true) ^ Fintype.card α := by
  classical
  rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ]
  congr 1
  simp [add_comm]

/-- Weighted sum of `∏ a : α, w (f a)` over `f : α → Bool` with `f a₀ = f a₁` (for `a₀ ≠ a₁`)
equals `(w false ^ 2 + w true ^ 2) * (w false + w true) ^ (Fintype.card α - 2)`. -/
theorem sum_prod_bool_same_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a₀ a₁ : α} (hne : a₀ ≠ a₁) (w : Bool → ℕ) :
    (∑ f ∈ Finset.univ.filter (fun f : α → Bool ↦ f a₀ = f a₁), ∏ a : α, w (f a)) =
      (w false ^ 2 + w true ^ 2) * (w false + w true) ^ (Fintype.card α - 2) := by
  classical
  let Rest := {a : α // a ≠ a₀ ∧ a ≠ a₁}
  have hcard_rest : Fintype.card Rest = Fintype.card α - 2 := by
    have hsub :
        (Finset.univ.filter fun a : α ↦ a ≠ a₀ ∧ a ≠ a₁) = Finset.univ \ {a₀, a₁} := by
      ext a
      simp [not_or]
    rw [Fintype.card_subtype, hsub, Finset.card_sdiff]
    have hpair : ({a₀, a₁} : Finset α).card = 2 := Finset.card_pair hne
    rw [Finset.inter_univ, Finset.card_univ, hpair]
  let e : {f : α → Bool // f a₀ = f a₁} ≃ Bool × (Rest → Bool) :=
    { toFun := fun f ↦ (f.1 a₀, fun r ↦ f.1 r.1)
      invFun := fun p ↦
        ⟨fun a ↦
          if h0 : a = a₀ then p.1
          else if h1 : a = a₁ then p.1
          else p.2 ⟨a, h0, h1⟩,
         by simp [hne.symm]⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        funext a
        by_cases h0 : a = a₀
        · subst h0; simp
        · by_cases h1 : a = a₁
          · subst h1; simp [h0, f.2]
          · simp [h0, h1]
      right_inv := fun p ↦ by
        refine Prod.ext (by simp) (funext fun r ↦ ?_)
        dsimp
        simp [r.2.1, r.2.2] }
  have hsum_sub :
      (∑ f ∈ Finset.univ.filter (fun f : α → Bool ↦ f a₀ = f a₁), ∏ a : α, w (f a)) =
        ∑ f : {f : α → Bool // f a₀ = f a₁}, ∏ a : α, w (f.1 a) :=
    Finset.sum_subtype _ (fun _ ↦ by simp) (fun f : α → Bool ↦ ∏ a : α, w (f a))
  rw [hsum_sub,
    ← Equiv.sum_comp e.symm (fun f : {f : α → Bool // f a₀ = f a₁} ↦ ∏ a : α, w (f.1 a))]
  have hterm :
      ∀ p : Bool × (Rest → Bool),
        (∏ a : α, w ((e.symm p).1 a)) =
          w p.1 ^ 2 * ∏ r : Rest, w (p.2 r) := by
    intro p
    have hsplit_a :
        (∏ a : α, w ((e.symm p).1 a)) =
          w ((e.symm p).1 a₀) * w ((e.symm p).1 a₁) *
            ∏ a ∈ Finset.univ.filter (fun a : α ↦ a ≠ a₀ ∧ a ≠ a₁), w ((e.symm p).1 a) := by
      have huniv :
          (Finset.univ : Finset α) =
            insert a₀ (insert a₁ (Finset.univ.filter fun a : α ↦ a ≠ a₀ ∧ a ≠ a₁)) := by
        ext a
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : a = a₀
        · exact Or.inl h0
        · by_cases h1 : a = a₁
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨h0, h1⟩)
      have ha0_not : a₀ ∉ insert a₁ (Finset.univ.filter fun a : α ↦ a ≠ a₀ ∧ a ≠ a₁) := by
        simp [hne]
      have ha1_not : a₁ ∉ Finset.univ.filter (fun a : α ↦ a ≠ a₀ ∧ a ≠ a₁) := by
        simp
      conv_lhs => rw [huniv, Finset.prod_insert ha0_not, Finset.prod_insert ha1_not, ← mul_assoc]
    have ha0 : (e.symm p).1 a₀ = p.1 := by simp [e]
    have ha1 : (e.symm p).1 a₁ = p.1 := by simp [e, hne.symm]
    have hrest :
        (∏ a ∈ Finset.univ.filter (fun a : α ↦ a ≠ a₀ ∧ a ≠ a₁), w ((e.symm p).1 a)) =
          ∏ r : Rest, w (p.2 r) := by
      refine Finset.prod_bij
        (fun (a : α) (ha : a ∈ Finset.univ.filter fun a : α ↦ a ≠ a₀ ∧ a ≠ a₁) ↦
          (⟨a, (Finset.mem_filter.mp ha).2⟩ : Rest))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun r _ ↦ ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
        (fun a ha ↦ ?_)
      have hmem := (Finset.mem_filter.mp ha).2
      simp [e, hmem.1, hmem.2]
    rw [hsplit_a, ha0, ha1, hrest, sq]
  simp_rw [hterm, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_prod_bool_eq_pow, hcard_rest, Fintype.sum_bool]
  ring

/-- Weighted sum of `∏ a : α, w (f a)` over `f : α → Bool` with `f a₀ ≠ f a₁` (for `a₀ ≠ a₁`)
equals `(2 * w false * w true) * (w false + w true) ^ (Fintype.card α - 2)`. -/
theorem sum_prod_bool_diff_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a₀ a₁ : α} (hne : a₀ ≠ a₁) (w : Bool → ℕ) :
    (∑ f ∈ Finset.univ.filter (fun f : α → Bool ↦ f a₀ ≠ f a₁), ∏ a : α, w (f a)) =
      (2 * w false * w true) * (w false + w true) ^ (Fintype.card α - 2) := by
  classical
  have hpart :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (α → Bool)))
      (p := fun f : α → Bool ↦ f a₀ = f a₁)
      (f := fun f : α → Bool ↦ ∏ a : α, w (f a))
  rw [sum_prod_bool_same_eq hne w, sum_prod_bool_eq_pow w] at hpart
  have h2le : 2 ≤ Fintype.card α := by
    have hcard_pair : ({a₀, a₁} : Finset α).card = 2 := Finset.card_pair hne
    have hle := Finset.card_le_univ ({a₀, a₁} : Finset α)
    omega
  have hsplit_pow :
      (w false + w true) ^ Fintype.card α =
        (w false + w true) ^ 2 * (w false + w true) ^ (Fintype.card α - 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit_pow] at hpart
  have hsq :
      (w false + w true) ^ 2 = (w false ^ 2 + w true ^ 2) + 2 * w false * w true := by ring
  rw [hsq, add_mul, add_mul, add_mul] at hpart
  simp_rw [ne_eq] at hpart ⊢
  omega

/-- Exact count of polarity vectors `b : Fin m → Bool` realizing `firstTwoSign v b = σ`,
weighted by `∏ j : Fin m, w (b j)`, for any valid pair `(v, σ)`. -/
theorem sum_pol_weight_fiber {n m : ℕ} {v : Fin m → Fin n} {σ : Fin n → ℤ}
    (hval : IsValidPair v σ) (w : Bool → ℕ) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦ firstTwoSign v b = σ),
      ∏ j : Fin m, w (b j)) =
      ∏ i : Fin n,
        let g := (firstVarFiber v i).card
        if 2 ≤ g then
          (if σ i = 1 then w false ^ 2 + w true ^ 2 else 2 * w false * w true) *
            (w false + w true) ^ (g - 2)
        else
          (w false + w true) ^ g := by
  classical
  let e_b : (Fin m → Bool) ≃ (∀ i : Fin n, firstVarFiber v i → Bool) :=
    { toFun := fun b i a ↦ b a.1
      invFun := fun f j ↦ f (v j) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      left_inv := fun b ↦ by funext j; rfl
      right_inv := fun f ↦ by
        funext i a
        rcases a with ⟨j, hj⟩
        have hv : v j = i := (Finset.mem_filter.mp hj).2
        subst hv
        rfl }
  have hprod_split :
      ∀ b : Fin m → Bool,
        (∏ j : Fin m, w (b j)) = ∏ i : Fin n, ∏ a : firstVarFiber v i, w (e_b b i a) := by
    intro b
    have hfib_prod :
        (∏ j : Fin m, w (b j)) = ∏ i : Fin n, ∏ j ∈ firstVarFiber v i, w (b j) := by
      rw [← Finset.prod_biUnion]
      · congr 1
        ext j
        simp [firstVarFiber_def]
      · intro i₁ _ i₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [firstVarFiber_def, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hfib_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_coe_sort]
    rfl
  let localPred (i : Fin n) (fi : firstVarFiber v i → Bool) : Prop :=
    if h : 2 ≤ (firstVarFiber v i).card then
      let emb := (firstVarFiber v i).orderEmbOfFin rfl
      let idx0 : firstVarFiber v i :=
        ⟨emb ⟨0, by omega⟩, Finset.orderEmbOfFin_mem _ rfl ⟨0, by omega⟩⟩
      let idx1 : firstVarFiber v i :=
        ⟨emb ⟨1, by omega⟩, Finset.orderEmbOfFin_mem _ rfl ⟨1, by omega⟩⟩
      if σ i = 1 then fi idx0 = fi idx1 else fi idx0 ≠ fi idx1
    else True
  have hsign_iff :
      ∀ b : Fin m → Bool,
        firstTwoSign v b = σ ↔ ∀ i : Fin n, localPred i (e_b b i) := by
    intro b
    refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · have hi := congrFun h i
      simp only [localPred]
      by_cases hcard : 2 ≤ (firstVarFiber v i).card
      · simp only [hcard, ↓reduceDIte]
        simp only [firstTwoSign_def, hcard, ↓reduceDIte] at hi
        by_cases hσ1 : σ i = 1
        · simp only [hσ1, ↓reduceIte]
          by_contra hne
          dsimp [e_b] at hne
          split_ifs at hi with hpol
          · exact hne hpol
          · simp [hσ1] at hi
        · simp only [hσ1, ↓reduceIte]
          dsimp [e_b]
          split_ifs at hi with hpol
          · exact False.elim (hσ1 hi.symm)
          · exact hpol
      · simp only [hcard, ↓reduceDIte]
    · have hi := h i
      have hvi := hval i
      simp only [localPred] at hi
      simp only [firstTwoSign_def]
      by_cases hcard : 2 ≤ (firstVarFiber v i).card
      · simp only [hcard, ↓reduceDIte] at hi hvi ⊢
        by_cases hσ1 : σ i = 1
        · simp only [hσ1, ↓reduceIte] at hi
          dsimp [e_b] at hi
          simp [hi, hσ1]
        · simp only [hσ1, ↓reduceIte] at hi
          dsimp [e_b] at hi
          rcases hvi with h1 | hm1
          · exact False.elim (hσ1 h1)
          · simp [hi, hm1]
      · simp only [hcard, ↓reduceDIte, ↓reduceIte] at hvi ⊢
        exact hvi.symm
  have hsum_eq :
      (∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool ↦ firstTwoSign v b = σ),
        ∏ j : Fin m, w (b j)) =
      ∑ f : ∀ i : Fin n, firstVarFiber v i → Bool,
        ∏ i : Fin n, if localPred i (f i) then (∏ a : firstVarFiber v i, w (f i a)) else 0 := by
    rw [Finset.sum_filter]
    have h_eb :
        (∑ b : Fin m → Bool, if firstTwoSign v b = σ then ∏ j : Fin m, w (b j) else 0) =
        ∑ f : ∀ i : Fin n, firstVarFiber v i → Bool,
          if ∀ i : Fin n, localPred i (f i) then
            ∏ i : Fin n, ∏ a : firstVarFiber v i, w (f i a)
          else 0 := by
      rw [← Equiv.sum_comp e_b
        (fun f ↦ if ∀ i : Fin n, localPred i (f i) then
          ∏ i : Fin n, ∏ a : firstVarFiber v i, w (f i a) else 0)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hprod_split]
      by_cases hs : firstTwoSign v b = σ
      · have hs' : ∀ i : Fin n, localPred i (e_b b i) := (hsign_iff b).mp hs
        rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hs)),
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hs'))]
      · have hs' : ¬ ∀ i : Fin n, localPred i (e_b b i) :=
          fun hall ↦ hs ((hsign_iff b).mpr hall)
        rw [ite_eq_right_iff.mpr (fun htrue ↦ False.elim (hs htrue)),
          ite_eq_right_iff.mpr (fun htrue ↦ False.elim (hs' htrue))]
    rw [h_eb]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hall : ∀ i : Fin n, localPred i (f i)
    · have hleft :
          (if ∀ i : Fin n, localPred i (f i) then
            ∏ i : Fin n, ∏ a : firstVarFiber v i, w (f i a) else 0) =
          ∏ i : Fin n, ∏ a : firstVarFiber v i, w (f i a) :=
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hall)
      rw [hleft]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hall i))).symm
    · have hleft :
          (if ∀ i : Fin n, localPred i (f i) then
            ∏ i : Fin n, ∏ a : firstVarFiber v i, w (f i a) else 0) = 0 :=
        ite_eq_right_iff.mpr fun htrue ↦ False.elim (hall htrue)
      rw [hleft]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      exact ite_eq_right_iff.mpr fun htrue ↦ False.elim (hi₀ htrue)
  rw [hsum_eq,
    ← Fintype.prod_sum (fun i (fi : firstVarFiber v i → Bool) ↦
      if localPred i fi then (∏ a : firstVarFiber v i, w (fi a)) else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  simp only [localPred]
  split_ifs with hcard hσ1
  · let emb := (firstVarFiber v i).orderEmbOfFin rfl
    let idx0 : firstVarFiber v i :=
      ⟨emb ⟨0, by omega⟩, Finset.orderEmbOfFin_mem _ rfl ⟨0, by omega⟩⟩
    let idx1 : firstVarFiber v i :=
      ⟨emb ⟨1, by omega⟩, Finset.orderEmbOfFin_mem _ rfl ⟨1, by omega⟩⟩
    have hne : idx0 ≠ idx1 := by
      intro h
      have h0 := congrArg (fun a : firstVarFiber v i ↦ a.1.val) h
      have hinj := congrArg Fin.val (emb.injective (Fin.ext h0))
      simp at hinj
    have hres := sum_prod_bool_same_eq hne w
    simpa [Fintype.card_coe] using hres
  · let emb := (firstVarFiber v i).orderEmbOfFin rfl
    let idx0 : firstVarFiber v i :=
      ⟨emb ⟨0, by omega⟩, Finset.orderEmbOfFin_mem _ rfl ⟨0, by omega⟩⟩
    let idx1 : firstVarFiber v i :=
      ⟨emb ⟨1, by omega⟩, Finset.orderEmbOfFin_mem _ rfl ⟨1, by omega⟩⟩
    have hne : idx0 ≠ idx1 := by
      intro h
      have h0 := congrArg (fun a : firstVarFiber v i ↦ a.1.val) h
      have hinj := congrArg Fin.val (emb.injective (Fin.ext h0))
      simp at hinj
    have hres := sum_prod_bool_diff_eq hne w
    simpa [Fintype.card_coe] using hres
  · have huniv :
        (Finset.univ.filter fun _ : firstVarFiber v i → Bool ↦ True) = Finset.univ := by
      ext _; simp
    rw [huniv]
    simpa [Fintype.card_coe] using sum_prod_bool_eq_pow (α := firstVarFiber v i) w

/-- Sum of `card (firstVarFiber v i)` over `i : Fin n` equals `m`. -/
theorem sum_card_firstVarFiber {n m : ℕ} (v : Fin m → Fin n) :
    ∑ i : Fin n, (firstVarFiber v i).card = m := by
  classical
  have hbi :
      (Finset.univ : Finset (Fin m)) =
        Finset.univ.biUnion (fun i : Fin n ↦ firstVarFiber v i) := by
    ext j
    simp [firstVarFiber_def]
  have hcard := congrArg Finset.card hbi
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
  · exact hcard.symm
  · intro i₁ _ i₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [firstVarFiber_def, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Cardinality of `fiberOfPair hk v σ` for any valid pair `(v, σ)`. -/
theorem card_fiberOfPair {n m k : ℕ} (hk : 1 ≤ k) {v : Fin m → Fin n} {σ : Fin n → ℤ}
    (hval : IsValidPair v σ) :
    (Finset.univ.filter fun φ : KFormula n m k ↦
      firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ).card =
      ((n - 1).descFactorial (k - 1) * 2 ^ (k - 1)) ^ m *
        ∏ i : Fin n,
          let g := (firstVarFiber v i).card
          if 2 ≤ g then 2 ^ (g - 1) else 2 ^ g := by
  classical
  let e := equivFormulaWithFirstVars hk v
  have hcard :
      (Finset.univ.filter fun φ : KFormula n m k ↦
        firstVarSeq hk φ = v ∧ firstTwoSign v (firstPolSeq hk φ) = σ).card =
        (Finset.univ.filter fun p : (Fin m → Bool) × (∀ j : Fin m, ClauseTail n k (v j)) ↦
          firstTwoSign v p.1 = σ).card := by
    refine Finset.card_bij
      (fun φ hφ ↦ e ⟨φ, ((Finset.mem_filter.mp hφ).2).1⟩) ?_ ?_ ?_
    · intro φ hφ
      have hmem := (Finset.mem_filter.mp hφ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hp1 : (e ⟨φ, hmem.1⟩).1 = firstPolSeq hk φ := rfl
      rw [hp1]
      exact hmem.2
    · intro φ₁ hφ₁ φ₂ hφ₂ h
      have hinj := e.injective h
      exact congrArg Subtype.val hinj
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(e.symm p).1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(e.symm p).2, ?_⟩
        have hp1 : firstPolSeq hk (e.symm p).1 = (e ⟨(e.symm p).1, (e.symm p).2⟩).1 := rfl
        rw [hp1, e.apply_symm_apply p]
        exact hp
      · have hsub :
            (⟨(e.symm p).1, (e.symm p).2⟩ : {φ : KFormula n m k // firstVarSeq hk φ = v}) =
              e.symm p := Subtype.ext rfl
        rw [hsub, e.apply_symm_apply p]
  rw [hcard]
  have hprod_filter :
      (Finset.univ.filter fun p : (Fin m → Bool) × (∀ j : Fin m, ClauseTail n k (v j)) ↦
        firstTwoSign v p.1 = σ) =
      (Finset.univ.filter fun b : Fin m → Bool ↦ firstTwoSign v b = σ) ×ˢ
        (Finset.univ : Finset (∀ j : Fin m, ClauseTail n k (v j))) := by
    ext p
    simp
  rw [hprod_filter, Finset.card_product, Finset.card_univ, Fintype.card_pi]
  simp_rw [card_clauseTail]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  congr 1
  have hpol := sum_pol_weight_fiber hval (fun _ ↦ 1)
  simp only [Finset.prod_const_one, Finset.sum_const, smul_eq_mul, mul_one, one_pow] at hpol
  rw [hpol]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  set g := (firstVarFiber v i).card
  split_ifs with hcard hσ1
  · have h2g : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
      have hpow : g - 1 = 1 + (g - 2) := by omega
      rw [hpow, pow_add, pow_one]
    have h11 : (1 : ℕ) + 1 = 2 := rfl
    rw [h11, h2g]
  · have h2g : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
      have hpow : g - 1 = 1 + (g - 2) := by omega
      rw [hpow, pow_add, pow_one]
    have h11 : (1 : ℕ) + 1 = 2 := rfl
    rw [h11, h2g]
  · rfl

end FiberDecomposition

end Papers.arxiv_1401_2205
