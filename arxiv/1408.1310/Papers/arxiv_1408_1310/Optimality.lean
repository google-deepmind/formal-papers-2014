module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunghsiang S. Han, Hung-Ta Pai, Po-Ning
   Chen, Ting-Yi Wu, "Maximum-likelihood Soft-decision Decoding for Binary Linear Block Codes
   Based on Their Supercodes", arXiv:1408.1310 (v1), https://arxiv.org/abs/1408.1310v1. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_1310.Algorithm

/-!
# Optimality of the Two-Phase ML Soft-Decision Decoding Algorithm

Formalizes Section IV of Han, Pai, Chen, and Wu (`arXiv:1408.1310v1`):
- `Lemma 1` (`projState_trellisState_snoc`): compatibility of state projection `β`
  with trellis transitions `β(s_{ℓ+1}) = β(s_ℓ) + x_{ℓ+1} h̄_{ℓ+1}`.
- `Lemma 2` (`fEval_le_fEval_snoc`): monotonicity of the evaluation
  function `f = g + h` along valid trellis paths `f(x_{(ℓ)}) ≤ f(x_{(ℓ+1)})`.
- `Theorem 1` (`runPFSA_isSome_and_isMLCodeword`): termination and maximum-likelihood optimality
  of the Phase 2 priority-first search decoder over any binary linear block code `C` with
  supercode `C̄`.
- Non-degenerate instantiation on the `(4, 1)` binary repetition code inside the `(4, 3)`
  single-parity-check supercode.
-/

namespace Papers.arxiv_1408_1310

open scoped BigOperators
open Matrix TauCeti

public section

/-! ### 1. Lemma 1 and Lemma 2 -/

/-- **Lemma 1**: If `x_{(ℓ+1)} = Fin.snoc x b` is an immediate successor of
`x_{(ℓ)}` on trellis `𝒯`, their projected states on super-trellis `𝒯̄` satisfy
`β(s_{ℓ+1}) = β(s_ℓ) + x_{ℓ+1} h̄_{ℓ+1}`. -/
theorem projState_trellisState_snoc {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    {L : ℕ} (hL : L + 1 ≤ n) (x : Fin L → ZMod 2) (b : ZMod 2) :
    projState (trellisState (compositeParityCheck Hbar P) hL (Fin.snoc x b)) =
      projState (trellisState (compositeParityCheck Hbar P) (Nat.le_of_succ_le hL) x) +
        b • Hbar.col ⟨L, hL⟩ := by
  rw [projState_trellisState, projState_trellisState, trellisState_snoc]

/-- Bellman inequality along a trellis branch: `c(β(s_ℓ)) ≤ c(β(s_{ℓ+1})) + M(x_{ℓ+1})`
(Section IV, Eq. in proof of Lemma 2). -/
theorem backwardViterbiCost_projState_le {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {L : ℕ} (hL : L + 1 ≤ n)
    (x : Fin L → ZMod 2) (b : ZMod 2) :
    backwardViterbiCost Hbar φ (Nat.le_of_succ_le hL)
        (projState (trellisState (compositeParityCheck Hbar P) (Nat.le_of_succ_le hL) x)) ≤
      backwardViterbiCost Hbar φ hL
          (projState (trellisState (compositeParityCheck Hbar P) hL (Fin.snoc x b))) +
        (bitMetric (φ ⟨L, hL⟩) b : WithTop ℝ) := by
  rw [projState_trellisState_snoc]
  exact backwardViterbiCost_le_branch Hbar φ hL _ b

/-- **Lemma 2**: `f` is non-decreasing along any branch of trellis `𝒯`,
i.e., `f(x_{(ℓ)}) ≤ f(x_{(ℓ+1)})` whenever `x_{(ℓ+1)} = Fin.snoc x b` is valid on `𝒯`. -/
theorem fEval_le_fEval_snoc {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {L : ℕ} (hL : L + 1 ≤ n)
    {x : Fin L → ZMod 2} {b : ZMod 2}
    (hx1 : IsValidTrellisPath (compositeParityCheck Hbar P) hL (Fin.snoc x b)) :
    fEval Hbar P φ (Nat.le_of_succ_le hL) x ≤ fEval Hbar P φ hL (Fin.snoc x b) := by
  have hx : IsValidTrellisPath (compositeParityCheck Hbar P) (Nat.le_of_succ_le hL) x := by
    simpa [Fin.init_snoc] using isValidTrellisPath_init (compositeParityCheck Hbar P) hL hx1
  rw [← WithTop.coe_le_coe]
  simp only [fEval_def, WithTop.coe_add, gEval_snoc]
  rw [coe_hEval_eq_backwardViterbiCost Hbar P φ (Nat.le_of_succ_le hL) hx,
    coe_hEval_eq_backwardViterbiCost Hbar P φ hL hx1]
  have hbell := backwardViterbiCost_projState_le Hbar P φ hL x b
  calc
    (gEval φ (Nat.le_of_succ_le hL) x : WithTop ℝ) +
        backwardViterbiCost Hbar φ (Nat.le_of_succ_le hL)
          (projState (trellisState (compositeParityCheck Hbar P) (Nat.le_of_succ_le hL) x))
      ≤ (gEval φ (Nat.le_of_succ_le hL) x : WithTop ℝ) +
          (backwardViterbiCost Hbar φ hL
              (projState (trellisState (compositeParityCheck Hbar P) hL (Fin.snoc x b))) +
            (bitMetric (φ ⟨L, hL⟩) b : WithTop ℝ)) := by gcongr
    _ = (gEval φ (Nat.le_of_succ_le hL) x : WithTop ℝ) +
          (bitMetric (φ ⟨L, hL⟩) b : WithTop ℝ) +
          backwardViterbiCost Hbar φ hL
            (projState (trellisState (compositeParityCheck Hbar P) hL (Fin.snoc x b))) := by
        ac_rfl

/-! ### 2. Priority-First Search Invariants and Theorem 1 -/

private theorem pairwise_insertSortedNode {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (node : TrellisPathNode n)
    {l : List (TrellisPathNode n)}
    (hl : l.Pairwise (fun a b => fEval Hbar P φ a.1.2 a.2 ≤ fEval Hbar P φ b.1.2 b.2)) :
    (insertSortedNode Hbar P φ node l).Pairwise
      (fun a b => fEval Hbar P φ a.1.2 a.2 ≤ fEval Hbar P φ b.1.2 b.2) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [insertSortedNode_cons]
    split_ifs with hle
    · rw [List.pairwise_cons] at hl
      refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons hl.1 hl.2)
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hle
      · exact le_trans hle (hl.1 y hy)
    · rw [List.pairwise_cons] at hl
      refine List.Pairwise.cons (fun y hy => ?_) (ih hl.2)
      rw [mem_insertSortedNode] at hy
      rcases hy with rfl | hy
      · exact le_of_not_ge hle
      · exact hl.1 y hy

private def ClosedKeyWitness {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (st : PFSAState m₁ m₂ n)
    (key : TrellisClosedKey m₁ m₂ n) : Prop :=
  ∃ (hL : key.1.1 ≤ n) (xhat : Fin key.1.1 → ZMod 2),
    IsValidTrellisPath (compositeParityCheck Hbar P) hL xhat ∧
    trellisState (compositeParityCheck Hbar P) hL xhat = key.2 ∧
    (∀ nd ∈ st.openStack,
      fEval Hbar P φ hL xhat ≤ fEval Hbar P φ nd.1.2 nd.2) ∧
    (∀ w : Fin (n - key.1.1) → ZMod 2,
      appendBits hL xhat w ∈ blockCode Hbar P →
      st.rho ≤ (forwardMetric φ le_rfl (appendBits hL xhat w) : WithTop ℝ) ∨
        ∃ nd ∈ st.openStack, ∃ w' : Fin (n - nd.1.1) → ZMod 2,
          key.1.1 < nd.1.1 ∧
          appendBits nd.1.2 nd.2 w' ∈ blockCode Hbar P ∧
          forwardMetric φ le_rfl (appendBits nd.1.2 nd.2 w') ≤
            forwardMetric φ le_rfl (appendBits hL xhat w))

private structure PFSAInvariant {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (st : PFSAState m₁ m₂ n) : Prop where
  openValid :
    ∀ nd ∈ st.openStack,
      nd.1.1 < n ∧ IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2
  openSorted :
    st.openStack.Pairwise (fun a b => fEval Hbar P φ a.1.2 a.2 ≤ fEval Hbar P φ b.1.2 b.2)
  rhoSound :
    (st.rho = ⊤ ∧ st.bestPath = none) ∨
      (∃ v ∈ blockCode Hbar P,
        st.bestPath = some v ∧ st.rho = (forwardMetric φ le_rfl v : WithTop ℝ))
  closedSound :
    ∀ key ∈ st.closedTable, ClosedKeyWitness Hbar P φ st key
  optimalWitness :
    (∃ v, st.bestPath = some v ∧ IsMLCodeword (compositeParityCheck Hbar P) φ v) ∨
      (∃ nd ∈ st.openStack, ∃ w : Fin (n - nd.1.1) → ZMod 2,
        IsMLCodeword (compositeParityCheck Hbar P) φ (appendBits nd.1.2 nd.2 w))

private theorem exists_isMLCodeword {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) :
    ∃ v : Fin n → ZMod 2, IsMLCodeword (compositeParityCheck Hbar P) φ v := by
  classical
  let S : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter (fun v => v ∈ (compositeParityCheck Hbar P).checkedBy)
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image (forwardMetric φ le_rfl) hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
  refine ⟨v, ?_⟩
  rw [isMLCodeword_def]
  refine ⟨hvS, fun w hw => hvmin w ?_⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hw

private theorem pfsaInvariant_init {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (hn : 0 < n) :
    PFSAInvariant Hbar P φ (pfsaInit m₁ m₂ n) := by
  rw [pfsaInit_def]
  refine
    { openValid := ?_
      openSorted := by simp
      rhoSound := Or.inl ⟨rfl, rfl⟩
      closedSound := by simp
      optimalWitness := ?_ }
  · intro nd hnd
    simp only [List.mem_singleton] at hnd
    subst hnd
    exact ⟨hn, isValidTrellisPath_zero _ (Nat.zero_le n) Fin.elim0⟩
  · obtain ⟨vStar, hvStar⟩ := exists_isMLCodeword Hbar P φ
    refine Or.inr ⟨⟨⟨0, Nat.zero_le n⟩, Fin.elim0⟩, by simp, vStar, ?_⟩
    have heq : appendBits (Nat.zero_le n) (Fin.elim0 : Fin 0 → ZMod 2) vStar = vStar := by
      ext j
      simp [appendBits_def]
    rwa [heq]

private theorem rhoSound_implies_ml_of_le {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {st : PFSAState m₁ m₂ n}
    (hrho : (st.rho = ⊤ ∧ st.bestPath = none) ∨
      (∃ v ∈ blockCode Hbar P,
        st.bestPath = some v ∧ st.rho = (forwardMetric φ le_rfl v : WithTop ℝ)))
    {vStar : Fin n → ZMod 2}
    (hvStar : IsMLCodeword (compositeParityCheck Hbar P) φ vStar)
    (hle : st.rho ≤ (forwardMetric φ le_rfl vStar : WithTop ℝ)) :
    ∃ v, st.bestPath = some v ∧ IsMLCodeword (compositeParityCheck Hbar P) φ v := by
  rcases hrho with ⟨hrho_top, _⟩ | ⟨v, hvC, hbp, hreq⟩
  · rw [hrho_top] at hle
    exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
  · rw [hreq, WithTop.coe_le_coe] at hle
    rw [blockCode_def] at hvC
    rw [isMLCodeword_def] at hvStar
    refine ⟨v, hbp, ?_⟩
    rw [isMLCodeword_def]
    exact ⟨hvC, fun w hw => le_trans hle (hvStar.2 w hw)⟩

private theorem foldl_bestPair_inv {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ)
    (surv : List (Fin n → ZMod 2))
    (hsurv_mem : ∀ v ∈ surv, v ∈ (compositeParityCheck Hbar P).checkedBy) :
    ∀ (init : WithTop ℝ × Option (Fin n → ZMod 2)),
      ((init.1 = ⊤ ∧ init.2 = none) ∨
        (∃ v ∈ (compositeParityCheck Hbar P).checkedBy,
          init.2 = some v ∧ init.1 = (forwardMetric φ le_rfl v : WithTop ℝ))) →
      let res := surv.foldl
        (fun acc v =>
          if (forwardMetric φ le_rfl v : WithTop ℝ) < acc.1 then
            (↑(forwardMetric φ le_rfl v), some v)
          else
            acc)
        init
      ((res.1 = ⊤ ∧ res.2 = none) ∨
        (∃ v ∈ (compositeParityCheck Hbar P).checkedBy,
          res.2 = some v ∧ res.1 = (forwardMetric φ le_rfl v : WithTop ℝ))) ∧
      res.1 ≤ init.1 ∧
      (∀ v ∈ surv, res.1 ≤ (forwardMetric φ le_rfl v : WithTop ℝ)) := by
  induction surv with
  | nil =>
    intro init hinit
    exact ⟨hinit, le_rfl, by simp⟩
  | cons u us ih =>
    intro init hinit
    simp only [List.foldl_cons]
    have huC : u ∈ (compositeParityCheck Hbar P).checkedBy := hsurv_mem u (by simp)
    have husC : ∀ v ∈ us, v ∈ (compositeParityCheck Hbar P).checkedBy :=
      fun v hv => hsurv_mem v (by simp [hv])
    split_ifs with hlt
    · have hinit' :
          ((↑(forwardMetric φ le_rfl u) : WithTop ℝ) = ⊤ ∧ some u = none) ∨
            (∃ v ∈ (compositeParityCheck Hbar P).checkedBy,
              some u = some v ∧
                (↑(forwardMetric φ le_rfl u) : WithTop ℝ) =
                  (forwardMetric φ le_rfl v : WithTop ℝ)) :=
        Or.inr ⟨u, huC, rfl, rfl⟩
      obtain ⟨h1, h2, h3⟩ := ih husC (↑(forwardMetric φ le_rfl u), some u) hinit'
      refine ⟨h1, le_trans h2 (le_of_lt hlt), ?_⟩
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact h2
      · exact h3 v hv
    · obtain ⟨h1, h2, h3⟩ := ih husC init hinit
      refine ⟨h1, h2, ?_⟩
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact le_trans h2 (le_of_not_gt hlt)
      · exact h3 v hv

private theorem pfsaInvariant_step {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) {st : PFSAState m₁ m₂ n}
    (hinv : PFSAInvariant Hbar P φ st) :
    PFSAInvariant Hbar P φ (pfsaStep Hbar P φ st) := by
  cases hstack : st.openStack with
  | nil =>
    rw [pfsaStep_nil Hbar P φ hstack]
    exact hinv
  | cons top tail =>
    have htop_mem : top ∈ st.openStack := by simp [hstack]
    obtain ⟨hL_lt, htop_val⟩ := hinv.openValid top htop_mem
    have htail_val : ∀ nd ∈ tail,
        nd.1.1 < n ∧ IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2 :=
      fun nd hnd => hinv.openValid nd (by simp [hstack, hnd])
    have hsorted_cons := hinv.openSorted
    rw [hstack, List.pairwise_cons] at hsorted_cons
    obtain ⟨htop_le_tail, htail_sorted⟩ := hsorted_cons
    set key : TrellisClosedKey m₁ m₂ n :=
      (⟨top.1.1, Nat.lt_succ_of_le top.1.2⟩,
        trellisState (compositeParityCheck Hbar P) top.1.2 top.2)
    by_cases hkey : key ∈ st.closedTable
    · -- Step 4: key already in Close Table; discard `top`
      rw [pfsaStep_cons_of_mem_closed Hbar P φ hstack hkey]
      have htop_elim : ∀ w : Fin (n - top.1.1) → ZMod 2,
          appendBits top.1.2 top.2 w ∈ blockCode Hbar P →
          st.rho ≤ (forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) : WithTop ℝ) ∨
            ∃ nd' ∈ tail, ∃ w' : Fin (n - nd'.1.1) → ZMod 2,
              top.1.1 < nd'.1.1 ∧
              appendBits nd'.1.2 nd'.2 w' ∈ blockCode Hbar P ∧
              forwardMetric φ le_rfl (appendBits nd'.1.2 nd'.2 w') ≤
                forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) := by
        intro w hwC
        rcases hinv.closedSound key hkey with ⟨hL0, xhat0, hval0, hstate0, hle0, hcomp0⟩
        have hL0_eq : hL0 = top.1.2 := Subsingleton.elim _ _
        subst hL0_eq
        have hstate_eq : trellisState (compositeParityCheck Hbar P) top.1.2 xhat0 =
            trellisState (compositeParityCheck Hbar P) top.1.2 top.2 := hstate0
        have hf0 : fEval Hbar P φ top.1.2 xhat0 ≤ fEval Hbar P φ top.1.2 top.2 :=
          hle0 top htop_mem
        have hh0 : hEval Hbar P φ top.1.2 xhat0 = hEval Hbar P φ top.1.2 top.2 := by
          simp [hEval_def, hstate_eq]
        have hg0 : forwardMetric φ top.1.2 xhat0 ≤ forwardMetric φ top.1.2 top.2 := by
          simp only [fEval_def, gEval_def] at hf0
          linarith
        have hw0C : appendBits top.1.2 xhat0 w ∈ blockCode Hbar P := by
          rw [blockCode_def, mem_checkedBy_iff_trellisState_eq_zero,
            trellisState_appendBits] at hwC ⊢
          rwa [hstate_eq]
        have hfm0 : forwardMetric φ le_rfl (appendBits top.1.2 xhat0 w) ≤
            forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) := by
          rw [forwardMetric_appendBits, forwardMetric_appendBits]
          linarith
        rcases hcomp0 w hw0C with hle_rho | ⟨nd', hnd'_mem, w', hlt_nd', hw'C, hfm'⟩
        · exact Or.inl (le_trans hle_rho (WithTop.coe_le_coe.mpr hfm0))
        · have hnd'_tail : nd' ∈ tail := by
            rw [hstack, List.mem_cons] at hnd'_mem
            rcases hnd'_mem with hnd'_eq | hnd'_tail
            · subst hnd'_eq
              exact absurd hlt_nd' (lt_irrefl _)
            · exact hnd'_tail
          exact Or.inr ⟨nd', hnd'_tail, w', hlt_nd', hw'C, le_trans hfm' hfm0⟩
      refine
        { openValid := htail_val
          openSorted := htail_sorted
          rhoSound := hinv.rhoSound
          closedSound := ?_
          optimalWitness := ?_ }
      · intro k hk
        rcases hinv.closedSound k hk with ⟨hLk, xhatk, hvalk, hstatek, hlek, hcompk⟩
        refine ⟨hLk, xhatk, hvalk, hstatek,
          fun nd hnd => hlek nd (by simp [hstack, hnd]), ?_⟩
        intro w hwC
        rcases hcompk w hwC with hle_rho | ⟨nd, hnd_old, w', hltL, hw'C, hfm⟩
        · exact Or.inl hle_rho
        · rw [hstack, List.mem_cons] at hnd_old
          rcases hnd_old with hnd_eq | hnd_tail
          · subst hnd_eq
            rcases htop_elim w' hw'C with hle_top | ⟨nd', hnd', w'', hlt', hw''C, hfm'⟩
            · exact Or.inl (le_trans hle_top (WithTop.coe_le_coe.mpr hfm))
            · exact Or.inr ⟨nd', hnd', w'', lt_trans hltL hlt', hw''C, le_trans hfm' hfm⟩
          · exact Or.inr ⟨nd, hnd_tail, w', hltL, hw'C, hfm⟩
      · rcases hinv.optimalWitness with hbp | ⟨nd, hnd, w, hml⟩
        · exact Or.inl hbp
        · rw [hstack, List.mem_cons] at hnd
          rcases hnd with hnd_eq | hnd
          · subst nd
            have hwC : appendBits top.1.2 top.2 w ∈ blockCode Hbar P := by
              rw [blockCode_def]
              rw [isMLCodeword_def] at hml
              exact hml.1
            rcases htop_elim w hwC with hle_rho | ⟨nd', hnd', w', _, hw'C, hfm'⟩
            · exact Or.inl (rhoSound_implies_ml_of_le Hbar P φ hinv.rhoSound hml hle_rho)
            · refine Or.inr ⟨nd', hnd', w', ?_⟩
              rw [blockCode_def] at hw'C
              rw [isMLCodeword_def] at hml ⊢
              exact ⟨hw'C, fun u hu => le_trans hfm' (hml.2 u hu)⟩
          · exact Or.inr ⟨nd, hnd, w, hml⟩
    · -- `key ∉ st.closedTable`: insert `key` and expand `top`
      by_cases hEnd : top.1.1 + 1 = n
      · -- Step 6: successors reach final level `n - 1` (`L + 1 = n`)
        obtain ⟨surv, hsurv_mem, hsurv_all, hstep_eq⟩ :=
          pfsaStep_cons_of_end Hbar P φ hstack hkey hEnd
        rw [hstep_eq]
        have hsurv_code : ∀ v ∈ surv, v ∈ (compositeParityCheck Hbar P).checkedBy := by
          intro v hv
          rcases hsurv_mem v hv with ⟨b, hvalb, _, rfl⟩
          rw [← isValidTrellisPath_full_iff, isValidTrellisPath_def]
          rw [isValidTrellisPath_def] at hvalb
          rcases hvalb with ⟨w0, hw0⟩
          refine ⟨0, ?_⟩
          have heq : appendBits le_rfl
              (fun j : Fin n =>
                (Fin.snoc top.2 b : Fin (top.1.1 + 1) → ZMod 2) (Fin.cast hEnd.symm j))
              0 = appendBits (by omega : top.1.1 + 1 ≤ n) (Fin.snoc top.2 b) w0 := by
            ext j
            simp only [appendBits_def, j.isLt, ↓reduceDIte]
            have hjlt : (j : ℕ) < top.1.1 + 1 := by omega
            simp only [hjlt, ↓reduceDIte]
            rfl
          rwa [heq]
        have hrho_in :
            (st.rho = ⊤ ∧ st.bestPath = none) ∨
              (∃ v ∈ (compositeParityCheck Hbar P).checkedBy,
                st.bestPath = some v ∧ st.rho = (forwardMetric φ le_rfl v : WithTop ℝ)) := by
          rcases hinv.rhoSound with h | ⟨v, hvC, hbp, hreq⟩
          · exact Or.inl h
          · rw [blockCode_def] at hvC
            exact Or.inr ⟨v, hvC, hbp, hreq⟩
        obtain ⟨hrho_out, hrho_le_old, hrho_le_surv⟩ :=
          foldl_bestPair_inv Hbar P φ surv hsurv_code (st.rho, st.bestPath) hrho_in
        let bestPair := surv.foldl
          (fun acc v =>
            if (forwardMetric φ le_rfl v : WithTop ℝ) < acc.1 then
              (↑(forwardMetric φ le_rfl v), some v)
            else
              acc)
          (st.rho, st.bestPath)
        have hrho_sound_bp :
            (bestPair.1 = ⊤ ∧ bestPair.2 = none) ∨
              (∃ v ∈ blockCode Hbar P,
                bestPair.2 = some v ∧ bestPair.1 = (forwardMetric φ le_rfl v : WithTop ℝ)) := by
          rcases hrho_out with h | ⟨v, hvC, hbp, hreq⟩
          · exact Or.inl h
          · rw [← blockCode_def] at hvC
            exact Or.inr ⟨v, hvC, hbp, hreq⟩
        have htop_comp_end : ∀ w : Fin (n - top.1.1) → ZMod 2,
            appendBits top.1.2 top.2 w ∈ blockCode Hbar P →
            bestPair.1 ≤
              (forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) : WithTop ℝ) ∨
              ∃ nd ∈ tail, ∃ w' : Fin (n - nd.1.1) → ZMod 2,
                top.1.1 < nd.1.1 ∧
                appendBits nd.1.2 nd.2 w' ∈ blockCode Hbar P ∧
                forwardMetric φ le_rfl (appendBits nd.1.2 nd.2 w') ≤
                  forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) := by
          intro w hwC
          left
          let b : ZMod 2 := w ⟨0, by omega⟩
          let vFull : Fin n → ZMod 2 :=
            fun j => (Fin.snoc top.2 b : Fin (top.1.1 + 1) → ZMod 2) (Fin.cast hEnd.symm j)
          have hvFull_eq : vFull = appendBits top.1.2 top.2 w := by
            ext j
            simp only [vFull, appendBits_def, Fin.snoc, Fin.val_cast]
            by_cases hj : (j : ℕ) < top.1.1
            · simp only [hj, ↓reduceDIte]
              rfl
            · have hsub : (j : ℕ) - top.1.1 = 0 := by omega
              simp [hj, b, hsub]
          have hvalb : IsValidTrellisPath (compositeParityCheck Hbar P)
              (by omega : top.1.1 + 1 ≤ n) (Fin.snoc top.2 b) := by
            rw [isValidTrellisPath_def]
            refine ⟨0, ?_⟩
            have heq : appendBits (by omega : top.1.1 + 1 ≤ n) (Fin.snoc top.2 b) 0 =
                appendBits top.1.2 top.2 w := by
              rw [← hvFull_eq]
              ext j
              have hjlt : (j : ℕ) < top.1.1 + 1 := by omega
              simp only [vFull, appendBits_def, hjlt, ↓reduceDIte]
              rfl
            rw [heq]
            rw [blockCode_def] at hwC
            exact hwC
          have hfeq : fEval Hbar P φ (by omega : top.1.1 + 1 ≤ n) (Fin.snoc top.2 b) =
              forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) := by
            have hf_v : fEval Hbar P φ le_rfl vFull = forwardMetric φ le_rfl vFull := by
              apply fEval_full_eq_forwardMetric
              rwa [hvFull_eq]
            have hcast : fEval Hbar P φ (by omega : top.1.1 + 1 ≤ n) (Fin.snoc top.2 b) =
                fEval Hbar P φ le_rfl vFull := by
              rcases top with ⟨⟨L0, hL0⟩, x0⟩
              dsimp only at hEnd vFull ⊢
              subst hEnd
              rfl
            rw [hcast, hf_v, hvFull_eq]
          by_cases hlt_rho :
              (fEval Hbar P φ (by omega : top.1.1 + 1 ≤ n) (Fin.snoc top.2 b) : WithTop ℝ) <
                st.rho
          · have hv_mem : vFull ∈ surv := hsurv_all b hvalb hlt_rho
            rw [← hvFull_eq]
            exact hrho_le_surv vFull hv_mem
          · have hge : st.rho ≤
                (forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) : WithTop ℝ) := by
              rw [← hfeq]
              exact le_of_not_gt hlt_rho
            exact le_trans hrho_le_old hge
        refine
          { openValid := htail_val
            openSorted := htail_sorted
            rhoSound := hrho_sound_bp
            closedSound := ?_
            optimalWitness := ?_ }
        · intro k hk
          rw [Finset.mem_insert] at hk
          rcases hk with rfl | hk
          · refine ⟨top.1.2, top.2, htop_val, rfl, htop_le_tail, htop_comp_end⟩
          · rcases hinv.closedSound k hk with ⟨hLk, xhatk, hvalk, hstatek, hlek, hcompk⟩
            refine ⟨hLk, xhatk, hvalk, hstatek,
              fun nd hnd => hlek nd (by simp [hstack, hnd]), ?_⟩
            intro w hwC
            rcases hcompk w hwC with hle_rho | ⟨nd, hnd_old, w', hltL, hw'C, hfm⟩
            · exact Or.inl (le_trans hrho_le_old hle_rho)
            · rw [hstack, List.mem_cons] at hnd_old
              rcases hnd_old with hnd_eq | hnd_tail
              · subst hnd_eq
                rcases htop_comp_end w' hw'C with hle_end | ⟨nd', hnd', w'', hlt', hw''C, hfm'⟩
                · exact Or.inl (le_trans hle_end (WithTop.coe_le_coe.mpr hfm))
                · exact Or.inr ⟨nd', hnd', w'', lt_trans hltL hlt', hw''C, le_trans hfm' hfm⟩
              · exact Or.inr ⟨nd, hnd_tail, w', hltL, hw'C, hfm⟩
        · rcases hinv.optimalWitness with ⟨v, hbp, hml⟩ | ⟨nd, hnd, w, hml⟩
          · have hreq : st.rho = (forwardMetric φ le_rfl v : WithTop ℝ) := by
              rcases hinv.rhoSound with ⟨_, hnone⟩ | ⟨v', _, hbp', hreq'⟩
              · rw [hbp] at hnone
                cases hnone
              · rw [hbp] at hbp'
                cases hbp'
                exact hreq'
            have hle_ml : bestPair.1 ≤ (forwardMetric φ le_rfl v : WithTop ℝ) := by
              rw [← hreq]
              exact hrho_le_old
            exact Or.inl (rhoSound_implies_ml_of_le Hbar P φ hrho_sound_bp hml hle_ml)
          · rw [hstack, List.mem_cons] at hnd
            rcases hnd with hnd_eq | hnd_tail
            · subst nd
              have hwC : appendBits top.1.2 top.2 w ∈ blockCode Hbar P := by
                rw [blockCode_def]
                exact (isMLCodeword_def _ _ _).mp hml |>.1
              rcases htop_comp_end w hwC with hle_end | ⟨nd', hnd', w', _, hw'C, hfm'⟩
              · exact Or.inl (rhoSound_implies_ml_of_le Hbar P φ hrho_sound_bp hml hle_end)
              · refine Or.inr ⟨nd', hnd', w', ?_⟩
                rw [blockCode_def] at hw'C
                rw [isMLCodeword_def] at hml ⊢
                exact ⟨hw'C, fun u hu => le_trans hfm' (hml.2 u hu)⟩
            · exact Or.inr ⟨nd, hnd_tail, w, hml⟩
      · -- Step 7: successors have length `L + 1 < n`; insert into Open Stack
        have hMid : top.1.1 + 1 < n := by omega
        obtain ⟨succs, hsuccs_mem, hsuccs_all, hstep_eq⟩ :=
          pfsaStep_cons_of_mid Hbar P φ hstack hkey hMid
        rw [hstep_eq]
        have hfold_props :
            ∀ (xs acc : List (TrellisPathNode n)),
              (∀ nd ∈ xs,
                nd.1.1 < n ∧
                IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2 ∧
                fEval Hbar P φ top.1.2 top.2 ≤ fEval Hbar P φ nd.1.2 nd.2) →
              (∀ nd ∈ acc,
                nd.1.1 < n ∧
                IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2 ∧
                fEval Hbar P φ top.1.2 top.2 ≤ fEval Hbar P φ nd.1.2 nd.2) →
              acc.Pairwise (fun a b => fEval Hbar P φ a.1.2 a.2 ≤ fEval Hbar P φ b.1.2 b.2) →
              (∀ nd ∈ xs.foldl (fun a nd => insertSortedNode Hbar P φ nd a) acc,
                nd.1.1 < n ∧
                IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2 ∧
                fEval Hbar P φ top.1.2 top.2 ≤ fEval Hbar P φ nd.1.2 nd.2) ∧
              (xs.foldl (fun a nd => insertSortedNode Hbar P φ nd a) acc).Pairwise
                (fun a b => fEval Hbar P φ a.1.2 a.2 ≤ fEval Hbar P φ b.1.2 b.2) ∧
              (∀ nd ∈ xs, nd ∈ xs.foldl (fun a nd => insertSortedNode Hbar P φ nd a) acc) ∧
              (∀ nd ∈ acc, nd ∈ xs.foldl (fun a nd => insertSortedNode Hbar P φ nd a) acc) := by
          intro xs
          induction xs with
          | nil =>
            intro acc _ hacc hsort
            exact ⟨hacc, hsort, by simp, fun nd h => h⟩
          | cons hd tl ih =>
            intro acc hxs hacc hsort
            simp only [List.foldl_cons]
            have hhd := hxs hd (by simp)
            have htl : ∀ nd ∈ tl,
                nd.1.1 < n ∧
                IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2 ∧
                fEval Hbar P φ top.1.2 top.2 ≤ fEval Hbar P φ nd.1.2 nd.2 :=
              fun nd hnd => hxs nd (by simp [hnd])
            have hacc' : ∀ nd ∈ insertSortedNode Hbar P φ hd acc,
                nd.1.1 < n ∧
                IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2 ∧
                fEval Hbar P φ top.1.2 top.2 ≤ fEval Hbar P φ nd.1.2 nd.2 := by
              intro nd hnd
              rw [mem_insertSortedNode] at hnd
              rcases hnd with rfl | hnd
              · exact hhd
              · exact hacc nd hnd
            obtain ⟨r1, r2, r3, r4⟩ :=
              ih (insertSortedNode Hbar P φ hd acc) htl hacc'
                (pairwise_insertSortedNode Hbar P φ hd hsort)
            refine ⟨r1, r2, ?_, ?_⟩
            · intro nd hnd
              simp only [List.mem_cons] at hnd
              rcases hnd with hnd_eq | hnd
              · subst hnd_eq
                exact r4 nd ((mem_insertSortedNode Hbar P φ nd nd acc).mpr (Or.inl rfl))
              · exact r3 nd hnd
            · intro nd hnd
              exact r4 nd ((mem_insertSortedNode Hbar P φ hd nd acc).mpr (Or.inr hnd))
        have hsuccs_props : ∀ nd ∈ succs,
            nd.1.1 < n ∧
            IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2 ∧
            fEval Hbar P φ top.1.2 top.2 ≤ fEval Hbar P φ nd.1.2 nd.2 := by
          intro nd hnd
          rcases hsuccs_mem nd hnd with ⟨b, hvalb, _, rfl⟩
          exact ⟨hMid, hvalb, fEval_le_fEval_snoc Hbar P φ (Nat.le_of_lt hMid) hvalb⟩
        have htail_props : ∀ nd ∈ tail,
            nd.1.1 < n ∧
            IsValidTrellisPath (compositeParityCheck Hbar P) nd.1.2 nd.2 ∧
            fEval Hbar P φ top.1.2 top.2 ≤ fEval Hbar P φ nd.1.2 nd.2 :=
          fun nd hnd => ⟨(htail_val nd hnd).1, (htail_val nd hnd).2, htop_le_tail nd hnd⟩
        obtain ⟨hres_props, hres_sorted, hsuccs_in_res, htail_in_res⟩ :=
          hfold_props succs tail hsuccs_props htail_props htail_sorted
        let stack' := succs.foldl (fun acc nd => insertSortedNode Hbar P φ nd acc) tail
        have htop_comp_mid : ∀ w : Fin (n - top.1.1) → ZMod 2,
            appendBits top.1.2 top.2 w ∈ blockCode Hbar P →
            st.rho ≤ (forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) : WithTop ℝ) ∨
              ∃ nd ∈ stack', ∃ w' : Fin (n - nd.1.1) → ZMod 2,
                top.1.1 < nd.1.1 ∧
                appendBits nd.1.2 nd.2 w' ∈ blockCode Hbar P ∧
                forwardMetric φ le_rfl (appendBits nd.1.2 nd.2 w') ≤
                  forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) := by
          intro w hwC
          let b : ZMod 2 := w ⟨0, by omega⟩
          let w' : Fin (n - (top.1.1 + 1)) → ZMod 2 := fun j => w ⟨(j : ℕ) + 1, by omega⟩
          have heq_bits : appendBits (Nat.le_of_lt hMid) (Fin.snoc top.2 b) w' =
              appendBits top.1.2 top.2 w := by
            ext j
            simp only [appendBits_def]
            by_cases hjL : (j : ℕ) < top.1.1
            · have hjL1 : (j : ℕ) < top.1.1 + 1 := Nat.lt_succ_of_lt hjL
              simp [hjL, hjL1, Fin.snoc]
            · by_cases hjeq : (j : ℕ) = top.1.1
              · simp [hjeq, b, Fin.snoc]
              · have hjL1 : ¬ (j : ℕ) < top.1.1 + 1 := by omega
                have hsub : (j : ℕ) - (top.1.1 + 1) + 1 = (j : ℕ) - top.1.1 := by omega
                simp [hjL, hjL1, w', hsub]
          have hvalb : IsValidTrellisPath (compositeParityCheck Hbar P)
              (Nat.le_of_lt hMid) (Fin.snoc top.2 b) := by
            rw [isValidTrellisPath_def]
            refine ⟨w', ?_⟩
            rw [heq_bits]
            rw [blockCode_def] at hwC
            exact hwC
          by_cases hlt_rho :
              (fEval Hbar P φ (Nat.le_of_lt hMid) (Fin.snoc top.2 b) : WithTop ℝ) < st.rho
          · right
            refine ⟨⟨⟨top.1.1 + 1, Nat.le_of_lt hMid⟩, Fin.snoc top.2 b⟩,
              hsuccs_in_res _ (hsuccs_all b hvalb hlt_rho), w', Nat.lt_succ_self _, ?_, ?_⟩
            · rw [heq_bits]
              exact hwC
            · rw [heq_bits]
          · left
            have hge : st.rho ≤
                (fEval Hbar P φ (Nat.le_of_lt hMid) (Fin.snoc top.2 b) : WithTop ℝ) :=
              le_of_not_gt hlt_rho
            have hf_le_full : fEval Hbar P φ (Nat.le_of_lt hMid) (Fin.snoc top.2 b) ≤
                forwardMetric φ le_rfl (appendBits top.1.2 top.2 w) := by
              rw [← heq_bits, forwardMetric_appendBits, fEval_def, gEval_def]
              have hcost : (hEval Hbar P φ (Nat.le_of_lt hMid) (Fin.snoc top.2 b) : WithTop ℝ) ≤
                  (backwardMetric φ (Nat.le_of_lt hMid) w' : WithTop ℝ) := by
                rw [coe_hEval_eq_backwardViterbiCost Hbar P φ (Nat.le_of_lt hMid) hvalb]
                apply backwardViterbiCost_le_backwardMetric
                rw [isValidBackwardSuperPath_def, projState_trellisState]
                have hw'S :
                    appendBits (Nat.le_of_lt hMid) (Fin.snoc top.2 b) w' ∈ superCode Hbar := by
                  apply blockCode_le_superCode Hbar P
                  rw [heq_bits]
                  exact hwC
                rw [mem_superCode_iff, ← trellisState_full_eq_mulVec,
                  trellisState_appendBits] at hw'S
                exact hw'S
              rw [WithTop.coe_le_coe] at hcost
              linarith
            exact le_trans hge (WithTop.coe_le_coe.mpr hf_le_full)
        refine
          { openValid := fun nd hnd => ⟨(hres_props nd hnd).1, (hres_props nd hnd).2.1⟩
            openSorted := hres_sorted
            rhoSound := hinv.rhoSound
            closedSound := ?_
            optimalWitness := ?_ }
        · intro k hk
          rw [Finset.mem_insert] at hk
          rcases hk with rfl | hk
          · exact ⟨top.1.2, top.2, htop_val, rfl,
              fun nd hnd => (hres_props nd hnd).2.2, htop_comp_mid⟩
          · rcases hinv.closedSound k hk with ⟨hLk, xhatk, hvalk, hstatek, hlek, hcompk⟩
            refine ⟨hLk, xhatk, hvalk, hstatek,
              fun nd hnd => le_trans (hlek top htop_mem) (hres_props nd hnd).2.2, ?_⟩
            intro w hwC
            rcases hcompk w hwC with hle_rho | ⟨nd, hnd_old, w', hltL, hw'C, hfm⟩
            · exact Or.inl hle_rho
            · rw [hstack, List.mem_cons] at hnd_old
              rcases hnd_old with hnd_eq | hnd_tail
              · subst hnd_eq
                rcases htop_comp_mid w' hw'C with hle_mid | ⟨nd', hnd', w'', hlt', hw''C, hfm'⟩
                · exact Or.inl (le_trans hle_mid (WithTop.coe_le_coe.mpr hfm))
                · exact Or.inr ⟨nd', hnd', w'', lt_trans hltL hlt', hw''C, le_trans hfm' hfm⟩
              · exact Or.inr ⟨nd, htail_in_res nd hnd_tail, w', hltL, hw'C, hfm⟩
        · rcases hinv.optimalWitness with hbp | ⟨nd, hnd, w, hml⟩
          · exact Or.inl hbp
          · rw [hstack, List.mem_cons] at hnd
            rcases hnd with hnd_eq | hnd_tail
            · subst nd
              have hwC : appendBits top.1.2 top.2 w ∈ blockCode Hbar P := by
                rw [blockCode_def]
                exact (isMLCodeword_def _ _ _).mp hml |>.1
              rcases htop_comp_mid w hwC with hle_mid | ⟨nd', hnd', w', _, hw'C, hfm'⟩
              · exact Or.inl (rhoSound_implies_ml_of_le Hbar P φ hinv.rhoSound hml hle_mid)
              · refine Or.inr ⟨nd', hnd', w', ?_⟩
                rw [blockCode_def] at hw'C
                rw [isMLCodeword_def] at hml ⊢
                exact ⟨hw'C, fun u hu => le_trans hfm' (hml.2 u hu)⟩
            · exact Or.inr ⟨nd, htail_in_res nd hnd_tail, w, hml⟩

private theorem pfsaInvariant_loop {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (st : PFSAState m₁ m₂ n)
    (hinv : PFSAInvariant Hbar P φ st) :
    PFSAInvariant Hbar P φ (pfsaLoop Hbar P φ st) := by
  by_cases hempty : st.openStack = []
  · rw [pfsaLoop_eq_of_nil Hbar P φ hempty]
    exact hinv
  · rw [pfsaLoop_eq_step Hbar P φ hempty]
    exact pfsaInvariant_loop Hbar P φ (pfsaStep Hbar P φ st) (pfsaInvariant_step Hbar P φ hinv)
termination_by pfsaMeasure st
decreasing_by
  exact pfsaMeasure_step_lt Hbar P φ st hempty

private theorem pfsaLoop_openStack_nil {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (st : PFSAState m₁ m₂ n)
    (hinv : PFSAInvariant Hbar P φ st) :
    (pfsaLoop Hbar P φ st).openStack = [] := by
  by_cases hempty : st.openStack = []
  · rw [pfsaLoop_eq_of_nil Hbar P φ hempty]
    exact hempty
  · rw [pfsaLoop_eq_step Hbar P φ hempty]
    exact pfsaLoop_openStack_nil Hbar P φ (pfsaStep Hbar P φ st) (pfsaInvariant_step Hbar P φ hinv)
termination_by pfsaMeasure st
decreasing_by
  exact pfsaMeasure_step_lt Hbar P φ st hempty

/-- **Theorem 1** (Section IV, lines 441–443): For any binary linear block code `C` with
parity-check decomposition `H = [H̄; P]` (`n > 0`) and any received LLR vector `φ`, the
two-phase priority-first search decoder `runPFSA Hbar P φ` terminates and outputs `some v`
where `v` is an ML codeword of `C`. -/
theorem runPFSA_isSome_and_isMLCodeword {m₁ m₂ n : ℕ}
    (Hbar : Matrix (Fin m₁) (Fin n) (ZMod 2))
    (P : Matrix (Fin m₂) (Fin n) (ZMod 2))
    (φ : Fin n → ℝ) (hn : 0 < n) :
    ∃ v : Fin n → ZMod 2,
      runPFSA Hbar P φ = some v ∧ IsMLCodeword (compositeParityCheck Hbar P) φ v := by
  have hinit := pfsaInvariant_init Hbar P φ hn
  have hfin := pfsaInvariant_loop Hbar P φ (pfsaInit m₁ m₂ n) hinit
  have hnil := pfsaLoop_openStack_nil Hbar P φ (pfsaInit m₁ m₂ n) hinit
  rcases hfin.optimalWitness with ⟨v, hbp, hml⟩ | ⟨nd, hnd, _, _⟩
  · rw [runPFSA_def]
    exact ⟨v, hbp, hml⟩
  · rw [hnil] at hnd
    cases hnd

/-! ### 3. Concrete Non-Degenerate Instantiation: `(4, 1)` Repetition Code in `(4, 3)` Supercode -/

/-- Parity-check matrix `H̄ = [1 1 1 1]` of the `(4, 3)` single-parity-check supercode. -/
def rep4SuperH : Matrix (Fin 1) (Fin 4) (ZMod 2) :=
  Matrix.of fun _ _ => 1

/-- Extra parity-check rows `P` refining the `(4, 3)` supercode to the `(4, 1)` repetition code. -/
def rep4ExtraP : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 ∨ j = 1 then 1 else 0)
    else (if j = 1 ∨ j = 2 then 1 else 0)

/-- Non-vacuity and proper supercode inclusion `⊥ < C < C̄ < ⊤` on `(n = 4, k = 1, k̄ = 3)`,
together with ML optimality of `runPFSA rep4SuperH rep4ExtraP`. -/
theorem rep4_witness_nonvacuous_and_optimal (φ : Fin 4 → ℝ) :
    blockCode rep4SuperH rep4ExtraP ≠ ⊥ ∧
    blockCode rep4SuperH rep4ExtraP < superCode rep4SuperH ∧
    superCode rep4SuperH < ⊤ ∧
    ∃ v : Fin 4 → ZMod 2,
      runPFSA rep4SuperH rep4ExtraP φ = some v ∧
        IsMLCodeword (compositeParityCheck rep4SuperH rep4ExtraP) φ v := by
  refine ⟨?_, ?_, ?_, runPFSA_isSome_and_isMLCodeword rep4SuperH rep4ExtraP φ (by decide)⟩
  · intro hbot
    have h1 : (fun _ : Fin 4 => (1 : ZMod 2)) ∈ blockCode rep4SuperH rep4ExtraP := by
      rw [mem_blockCode_iff]
      decide
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero (congrFun h1 0)
  · refine lt_of_le_of_ne (blockCode_le_superCode rep4SuperH rep4ExtraP) fun heq => ?_
    let w : Fin 4 → ZMod 2 := fun j => if j = 0 ∨ j = 1 then 1 else 0
    have hw_sup : w ∈ superCode rep4SuperH := by
      rw [mem_superCode_iff]
      decide
    rw [← heq, mem_blockCode_iff] at hw_sup
    exact absurd hw_sup.2 (by decide)
  · rw [lt_top_iff_ne_top]
    intro htop
    let e0 : Fin 4 → ZMod 2 := fun j => if j = 0 then 1 else 0
    have he0 : e0 ∈ superCode rep4SuperH := by
      rw [htop]
      exact Submodule.mem_top
    rw [mem_superCode_iff] at he0
    exact absurd he0 (by decide)

end

end Papers.arxiv_1408_1310
