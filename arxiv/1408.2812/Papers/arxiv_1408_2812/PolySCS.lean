module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wrochna, "Homomorphism
   Reconfiguration via Homotopy", arXiv:1408.2812 (v2), https://arxiv.org/abs/1408.2812, DOI:
   https://doi.org/10.1137/17m1122578. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_2812.PolyStepLoops
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Simultaneous Conjugacy Solver (`scsMode`) & Fact 7.2

Constructs uniform (varying-`H`) polynomial-time (`ComputableInPolyTime`) simultaneous conjugacy
search algorithms over fundamental-cycle step loops on `compSubgraph I.graph.2 q`, classifying
`TopoValidClass` and extracting the base witness `P` and primitive root `R`:

1. **Solver predicates and witnesses (`scsFirstNeOneEdge`, `scsAllBetaId`,
   `scsFirstNonCommEdge`, `scsShiftM`, `scsCandBound`, `scsCandAt`, `scsIsValidCand`,
   `scsFirstValidIdx`, `hasTargetWalkBool`, `targetWalkWitnessBits`, `scsMode`,
   `scsWitnessBits`, `scsRootBits`, `topoValidDecider`, `topoValidWitnessBits`)**:
   finds the first nontrivial step loop `e₀`, tests commutativity of all active step loops against
   `e₀`, searches `scsCandBound` (or uses uniform target BFS `targetReachableBool` /
   `targetBfsWalkBits` in Mode 3), and decides topological validity with explicit witness output.
2. **Polynomial-time bounds (`computableInPolyTime_scsMode`, `computableInPolyTime_scsWitnessBits`,
   `computableInPolyTime_scsRootBits`, `computableInPolyTime_topoValidDecider`,
   `computableInPolyTime_topoValidWitnessBits`)**: proves `ComputableInPolyTime`
   over `Turing.FinTM2` uniformly in `I.target`.

## Main declarations

- `Papers.arxiv_1408_2812.scsFirstNeOneEdge`, `Papers.arxiv_1408_2812.scsAllBetaId`,
  `Papers.arxiv_1408_2812.scsFirstNonCommEdge`, `Papers.arxiv_1408_2812.hasTargetWalkBool`,
  `Papers.arxiv_1408_2812.targetWalkWitnessBits`, `Papers.arxiv_1408_2812.scsMode`,
  `Papers.arxiv_1408_2812.scsWitnessBits`, `Papers.arxiv_1408_2812.scsRootBits`,
  `Papers.arxiv_1408_2812.topoValidDecider`, `Papers.arxiv_1408_2812.topoValidWitnessBits`
- `Papers.arxiv_1408_2812.computableInPolyTime_scsMode`,
  `Papers.arxiv_1408_2812.computableInPolyTime_scsWitnessBits`,
  `Papers.arxiv_1408_2812.computableInPolyTime_scsRootBits`,
  `Papers.arxiv_1408_2812.computableInPolyTime_topoValidDecider`,
  `Papers.arxiv_1408_2812.computableInPolyTime_topoValidWitnessBits`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 7, lines 679–799 (Fact 7.2 `\label{fact:topoEquivAlgo}`, Lemma 7.4
  `\label{lem:cycleTopoValid}`, and Lemma 7.5 `\label{lem:topoValidEnumeration}`).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalPolySCSCombinators
private abbrev LB : List Bool → List Bool := id
private abbrev UU := unaryUnit
private abbrev EB := encodeBool
private abbrev EP := @encodeProdList
private abbrev CP {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ
section
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CP (EP ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CP (EP ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x + g x) := (h₁.prodMk h₂).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x * g x) := (h₁.prodMk h₂).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x / g x) := (h₁.prodMk h₂).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x % g x) := (h₁.prodMk h₂).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x ≤ g x)) := (h₁.prodMk h₂).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x < g x)) := (h₁.prodMk h₂).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
private lemma plistEq {f g : α → List Bool} (h₁ : CP ea LB f) (h₂ : CP ea LB g) :
    CP ea EB (fun x ↦ listBoolEq (f x) (g x)) :=
  (h₁.prodMk h₂).comp computableInPolyTime_listBoolEq
end
end LocalPolySCSCombinators

section PolySCSSolver
/-- Smallest active-edge index `eIdx < nG * nG` whose `alpha`-step-loop is nontrivial. -/
noncomputable def scsFirstNeOneEdge (I : HomReconfInstance) (q : ℕ) : ℕ :=
  firstTrueIdx (fun p ↦ p.1.graph.1 * p.1.graph.1)
    (fun r ↦ activeEdgeBool r.1.1 r.1.2 r.2 &&
      !(hWalkIsIdBits r.1.1.target.1 (stepLoopAlphaBits r.1.1 r.1.2 r.2))) (I, q)

theorem scsFirstNeOneEdge_def (I : HomReconfInstance) (q : ℕ) :
    scsFirstNeOneEdge I q = firstTrueIdx (fun p ↦ p.1.graph.1 * p.1.graph.1)
      (fun r ↦ activeEdgeBool r.1.1 r.1.2 r.2 &&
        !(hWalkIsIdBits r.1.1.target.1 (stepLoopAlphaBits r.1.1 r.1.2 r.2))) (I, q) := by rfl

/-- True iff every active edge at `q` has trivial `beta`-step-loop. -/
noncomputable def scsAllBetaId (I : HomReconfInstance) (q : ℕ) : Bool :=
  (List.range (I.graph.1 * I.graph.1)).all fun eIdx ↦
    !activeEdgeBool I q eIdx || hWalkIsIdBits I.target.1 (stepLoopBetaBits I q eIdx)

theorem scsAllBetaId_def (I : HomReconfInstance) (q : ℕ) :
    scsAllBetaId I q = (List.range (I.graph.1 * I.graph.1)).all fun eIdx ↦
      !activeEdgeBool I q eIdx || hWalkIsIdBits I.target.1 (stepLoopBetaBits I q eIdx) := by rfl

/-- Smallest active-edge index whose `alpha`-step-loop fails to commute with `scsFirstNeOneEdge`. -/
noncomputable def scsFirstNonCommEdge (I : HomReconfInstance) (q : ℕ) : ℕ :=
  firstTrueIdx (fun p ↦ p.1.graph.1 * p.1.graph.1)
    (fun r ↦
      let nH := r.1.1.target.1
      let u₀ := stepLoopAlphaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2)
      let a := stepLoopAlphaBits r.1.1 r.1.2 r.2
      activeEdgeBool r.1.1 r.1.2 r.2 &&
        !(listBoolEq (hWalkMulBits nH a u₀) (hWalkMulBits nH u₀ a))) (I, q)

theorem scsFirstNonCommEdge_def (I : HomReconfInstance) (q : ℕ) :
    scsFirstNonCommEdge I q = firstTrueIdx (fun p ↦ p.1.graph.1 * p.1.graph.1)
      (fun r ↦
        let nH := r.1.1.target.1
        let u₀ := stepLoopAlphaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2)
        let a := stepLoopAlphaBits r.1.1 r.1.2 r.2
        activeEdgeBool r.1.1 r.1.2 r.2 &&
          !(listBoolEq (hWalkMulBits nH a u₀) (hWalkMulBits nH u₀ a))) (I, q) := by rfl

/-- Shift bound `M` in the non-commuting simultaneous conjugacy search. -/
noncomputable def scsShiftM (I : HomReconfInstance) (q : ℕ) : ℕ :=
  let nH := I.target.1
  let e₀ := scsFirstNeOneEdge I q; let e₁ := scsFirstNonCommEdge I q
  let u₀ := stepLoopAlphaBits I q e₀; let v₀ := stepLoopBetaBits I q e₀
  let u₁ := stepLoopAlphaBits I q e₁; let v₁ := stepLoopBetaBits I q e₁
  let su := hWalkCoreStemBits nH u₀; let sv := hWalkCoreStemBits nH v₀
  let cu := hWalkCoreBits nH u₀
  let A := hWalkMulBits nH (hWalkRevBits nH su) (hWalkMulBits nH u₁ su)
  let B := hWalkMulBits nH (hWalkRevBits nH sv) (hWalkMulBits nH v₁ sv)
  hWalkLenBits nH A + hWalkLenBits nH B + hWalkLenBits nH cu + 1

theorem scsShiftM_def (I : HomReconfInstance) (q : ℕ) :
    scsShiftM I q =
      let nH := I.target.1
      let e₀ := scsFirstNeOneEdge I q; let e₁ := scsFirstNonCommEdge I q
      let u₀ := stepLoopAlphaBits I q e₀; let v₀ := stepLoopBetaBits I q e₀
      let u₁ := stepLoopAlphaBits I q e₁; let v₁ := stepLoopBetaBits I q e₁
      let su := hWalkCoreStemBits nH u₀; let sv := hWalkCoreStemBits nH v₀
      let cu := hWalkCoreBits nH u₀
      let A := hWalkMulBits nH (hWalkRevBits nH su) (hWalkMulBits nH u₁ su)
      let B := hWalkMulBits nH (hWalkRevBits nH sv) (hWalkMulBits nH v₁ sv)
      hWalkLenBits nH A + hWalkLenBits nH B + hWalkLenBits nH cu + 1 := by rfl

/-- Finite search bound on candidate indices for `scsIsValidCand`. -/
noncomputable def scsCandBound (I : HomReconfInstance) (q : ℕ) : ℕ :=
  let nH := I.target.1
  let cuLen := hWalkLenBits nH (hWalkCoreBits nH (stepLoopAlphaBits I q (scsFirstNeOneEdge I q)))
  if decide (cuLen = 1) then 2
  else if decide (scsFirstNonCommEdge I q = I.graph.1 * I.graph.1) then cuLen
  else (2 * scsShiftM I q + 1) * cuLen

theorem scsCandBound_def (I : HomReconfInstance) (q : ℕ) :
    scsCandBound I q =
      let nH := I.target.1
      let cuLen := hWalkLenBits nH
        (hWalkCoreBits nH (stepLoopAlphaBits I q (scsFirstNeOneEdge I q)))
      if decide (cuLen = 1) then 2
      else if decide (scsFirstNonCommEdge I q = I.graph.1 * I.graph.1) then cuLen
      else (2 * scsShiftM I q + 1) * cuLen := by rfl

/-- `(I.target.1 + 1)`-bit candidate walk indexed by `idx < scsCandBound I q`. -/
noncomputable def scsCandAt (I : HomReconfInstance) (q idx : ℕ) : List Bool :=
  let nH := I.target.1
  let e₀ := scsFirstNeOneEdge I q
  let u₀ := stepLoopAlphaBits I q e₀; let v₀ := stepLoopBetaBits I q e₀
  let su := hWalkCoreStemBits nH u₀; let cu := hWalkCoreBits nH u₀
  let svRev := hWalkRevBits nH (hWalkCoreStemBits nH v₀)
  let cuLen := hWalkLenBits nH cu
  if decide (cuLen = 1) then
    if decide (idx = 0) then hWalkMulBits nH su svRev
    else hWalkMulBits nH su (hWalkMulBits nH cu svRev)
  else if decide (scsFirstNonCommEdge I q = I.graph.1 * I.graph.1) then
    hWalkMulBits nH su (hWalkMulBits nH (hWalkPrefixBits nH cu idx) svRev)
  else
    let M := scsShiftM I q; let i := idx / cuLen; let k := idx % cuLen
    hWalkMulBits nH su (hWalkMulBits nH
      (hWalkMulBits nH (hWalkZPowDiffBits nH cu i M) (hWalkPrefixBits nH cu k)) svRev)

theorem scsCandAt_def (I : HomReconfInstance) (q idx : ℕ) :
    scsCandAt I q idx =
      let nH := I.target.1
      let e₀ := scsFirstNeOneEdge I q
      let u₀ := stepLoopAlphaBits I q e₀; let v₀ := stepLoopBetaBits I q e₀
      let su := hWalkCoreStemBits nH u₀; let cu := hWalkCoreBits nH u₀
      let svRev := hWalkRevBits nH (hWalkCoreStemBits nH v₀)
      let cuLen := hWalkLenBits nH cu
      if decide (cuLen = 1) then
        if decide (idx = 0) then hWalkMulBits nH su svRev
        else hWalkMulBits nH su (hWalkMulBits nH cu svRev)
      else if decide (scsFirstNonCommEdge I q = I.graph.1 * I.graph.1) then
        hWalkMulBits nH su (hWalkMulBits nH (hWalkPrefixBits nH cu idx) svRev)
      else
        let M := scsShiftM I q; let i := idx / cuLen; let k := idx % cuLen
        hWalkMulBits nH su (hWalkMulBits nH
          (hWalkMulBits nH (hWalkZPowDiffBits nH cu i M) (hWalkPrefixBits nH cu k)) svRev) := by
  rfl

/-- Boolean test whether `scsCandAt I q idx` is a valid conjugator for all active step loops. -/
noncomputable def scsIsValidCand (I : HomReconfInstance) (q idx : ℕ) : Bool :=
  let nH := I.target.1
  let e₀ := scsFirstNeOneEdge I q
  let u₀ := stepLoopAlphaBits I q e₀; let v₀ := stepLoopBetaBits I q e₀
  let cu := hWalkCoreBits nH u₀; let cv := hWalkCoreBits nH v₀
  let cuLen := hWalkLenBits nH cu; let cvLen := hWalkLenBits nH cv
  let yvBits := hWalkStartBits nH cv
  let endpointOk := if decide (cuLen = 1) then
      decide (cvLen = 1) && listBoolEq (hWalkStartBits nH cu) yvBits
    else
      decide (2 ≤ cvLen) &&
        listBoolEq (hWalkEndBits nH (hWalkPrefixBits nH cu (idx % cuLen))) yvBits
  decide (e₀ < I.graph.1 * I.graph.1) && !(hWalkIsIdBits nH v₀) &&
    endpointOk && isSimulConjSolBits I q (scsCandAt I q idx)

theorem scsIsValidCand_def (I : HomReconfInstance) (q idx : ℕ) :
    scsIsValidCand I q idx =
      let nH := I.target.1
      let e₀ := scsFirstNeOneEdge I q
      let u₀ := stepLoopAlphaBits I q e₀; let v₀ := stepLoopBetaBits I q e₀
      let cu := hWalkCoreBits nH u₀; let cv := hWalkCoreBits nH v₀
      let cuLen := hWalkLenBits nH cu; let cvLen := hWalkLenBits nH cv
      let yvBits := hWalkStartBits nH cv
      let endpointOk := if decide (cuLen = 1) then
          decide (cvLen = 1) && listBoolEq (hWalkStartBits nH cu) yvBits
        else
          decide (2 ≤ cvLen) &&
            listBoolEq (hWalkEndBits nH (hWalkPrefixBits nH cu (idx % cuLen))) yvBits
      decide (e₀ < I.graph.1 * I.graph.1) && !(hWalkIsIdBits nH v₀) &&
        endpointOk && isSimulConjSolBits I q (scsCandAt I q idx) := by rfl

/-- First valid candidate index `< scsCandBound I q` (`scsCandBound I q` if none exists). -/
noncomputable def scsFirstValidIdx (I : HomReconfInstance) (q : ℕ) : ℕ :=
  firstTrueIdx (fun p ↦ scsCandBound p.1 p.2) (fun r ↦ scsIsValidCand r.1.1 r.1.2 r.2) (I, q)

theorem scsFirstValidIdx_def (I : HomReconfInstance) (q : ℕ) :
    scsFirstValidIdx I q = firstTrueIdx (fun p ↦ scsCandBound p.1 p.2)
      (fun r ↦ scsIsValidCand r.1.1 r.1.2 r.2) (I, q) := by rfl

/-- Uniform Boolean test whether `I.alpha q` and `I.beta q` are joined by a walk in `I.target`. -/
noncomputable def hasTargetWalkBool (I : HomReconfInstance) (q : ℕ) : Bool :=
  targetReachableBool I (alphaColorIdx I q) (betaColorIdx I q)

theorem hasTargetWalkBool_def (I : HomReconfInstance) (q : ℕ) :
    hasTargetWalkBool I q = targetReachableBool I (alphaColorIdx I q) (betaColorIdx I q) := by rfl

/-- Uniform reduced `(I.target.1 + 1)`-bit witness walk from `I.alpha q` to `I.beta q` in Case 3. -/
noncomputable def targetWalkWitnessBits (I : HomReconfInstance) (q : ℕ) : List Bool :=
  hWalkReduceBits I.target.1 (targetBfsWalkBits I (alphaColorIdx I q) (betaColorIdx I q))

theorem targetWalkWitnessBits_def (I : HomReconfInstance) (q : ℕ) :
    targetWalkWitnessBits I q =
      hWalkReduceBits I.target.1 (targetBfsWalkBits I (alphaColorIdx I q) (betaColorIdx I q)) := by
  rfl

/-- Topological validity class at `q` (`0 = empty`, `1 = singleton`, `2 = coset`, `3 = all`). -/
noncomputable def scsMode (I : HomReconfInstance) (q : ℕ) : ℕ :=
  let N := I.graph.1 * I.graph.1
  if decide (scsFirstNeOneEdge I q = N) then
    if scsAllBetaId I q && hasTargetWalkBool I q then 3 else 0
  else if decide (scsFirstValidIdx I q < scsCandBound I q) then
    if decide (scsFirstNonCommEdge I q = N) then 2 else 1
  else 0

theorem scsMode_def (I : HomReconfInstance) (q : ℕ) :
    scsMode I q =
      let N := I.graph.1 * I.graph.1
      if decide (scsFirstNeOneEdge I q = N) then
        if scsAllBetaId I q && hasTargetWalkBool I q then 3 else 0
      else if decide (scsFirstValidIdx I q < scsCandBound I q) then
        if decide (scsFirstNonCommEdge I q = N) then 2 else 1
      else 0 := by rfl

/-- Base valid `(I.target.1 + 1)`-bit witness `P` computed when `scsMode ∈ {1, 2, 3}`. -/
noncomputable def scsWitnessBits (I : HomReconfInstance) (q : ℕ) : List Bool :=
  if decide (scsFirstNeOneEdge I q = I.graph.1 * I.graph.1) then
    targetWalkWitnessBits I q
  else scsCandAt I q (scsFirstValidIdx I q)

theorem scsWitnessBits_def (I : HomReconfInstance) (q : ℕ) :
    scsWitnessBits I q =
      (if decide (scsFirstNeOneEdge I q = I.graph.1 * I.graph.1) then
        targetWalkWitnessBits I q
      else scsCandAt I q (scsFirstValidIdx I q)) := by rfl

/-- Minimal-length `(I.target.1 + 1)`-bit primitive root `R` when `scsMode = 2` (`coset`). -/
noncomputable def scsRootBits (I : HomReconfInstance) (q : ℕ) : List Bool :=
  hWalkPrimRootBits I.target.1 (stepLoopAlphaBits I q (scsFirstNeOneEdge I q))

theorem scsRootBits_def (I : HomReconfInstance) (q : ℕ) :
    scsRootBits I q =
      hWalkPrimRootBits I.target.1 (stepLoopAlphaBits I q (scsFirstNeOneEdge I q)) := by
  rfl

/-- Uniform polynomial-time decider for existence of a topologically valid walk at `q`
(Fact 7.2). -/
noncomputable def topoValidDecider (I : HomReconfInstance) (q : ℕ) : Bool :=
  decide (scsMode I q ≠ 0)

theorem topoValidDecider_def (I : HomReconfInstance) (q : ℕ) :
    topoValidDecider I q = decide (scsMode I q ≠ 0) := by rfl

/-- Uniform polynomial-time `(I.target.1 + 1)`-bit witness walk `Q` when
`topoValidDecider I q = true` (Fact 7.2). -/
noncomputable def topoValidWitnessBits (I : HomReconfInstance) (q : ℕ) : List Bool :=
  scsWitnessBits I q

theorem topoValidWitnessBits_def (I : HomReconfInstance) (q : ℕ) :
    topoValidWitnessBits I q = scsWitnessBits I q := by rfl

theorem computableInPolyTime_scsFirstNeOneEdge : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) unaryUnit (fun p ↦ scsFirstNeOneEdge p.1 p.2) := by
  let enc := EP encodeHomReconf UU; let encI := EP enc UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hn : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hnH : CP encI UU (fun r ↦ r.1.1.target.1) :=
    (pfst.comp pfst).comp computableInPolyTime_targetCount
  have hAct := computableInPolyTime_activeEdgeBool
  have hNotId := ((hnH.prodMk computableInPolyTime_stepLoopAlphaBits).comp
    computableInPolyTime_hWalkIsIdBits).not
  exact (computableInPolyTime_firstTrueIdx (pmul hn hn) (hAct.and hNotId)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_scsAllBetaId : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) encodeBool (fun p ↦ scsAllBetaId p.1 p.2) := by
  let enc := EP encodeHomReconf UU; let encI := EP enc UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hn : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hnH : CP encI UU (fun r ↦ r.1.1.target.1) :=
    (pfst.comp pfst).comp computableInPolyTime_targetCount
  have hAct := computableInPolyTime_activeEdgeBool
  have hId := (hnH.prodMk computableInPolyTime_stepLoopBetaBits).comp
    computableInPolyTime_hWalkIsIdBits
  exact ((pmul hn hn).forall_lt (hAct.not.or hId)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_scsFirstNonCommEdge : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) unaryUnit
    (fun p ↦ scsFirstNonCommEdge p.1 p.2) := by
  let enc := EP encodeHomReconf UU; let encI := EP enc UU
  have hI0 : CP enc encodeHomReconf Prod.fst := pfst
  have hn : CP enc UU (fun p ↦ p.1.graph.1) := hI0.comp computableInPolyTime_vertexCount
  have hI : CP encI encodeHomReconf (fun r ↦ r.1.1) := pfst.comp pfst
  have hq : CP encI UU (fun r ↦ r.1.2) := pfst.comp psnd
  have hnH : CP encI UU (fun r ↦ r.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have he0 : CP encI UU (fun r ↦ scsFirstNeOneEdge r.1.1 r.1.2) :=
    pfst.comp computableInPolyTime_scsFirstNeOneEdge
  have hu0 := ((hI.prodMk hq).prodMk he0).comp computableInPolyTime_stepLoopAlphaBits
  have ha := computableInPolyTime_stepLoopAlphaBits
  have hMul1 := (hnH.prodMk (ha.prodMk hu0)).comp computableInPolyTime_hWalkMulBits
  have hMul2 := (hnH.prodMk (hu0.prodMk ha)).comp computableInPolyTime_hWalkMulBits
  exact (computableInPolyTime_firstTrueIdx (pmul hn hn)
    (computableInPolyTime_activeEdgeBool.and (plistEq hMul1 hMul2).not)).of_eq fun _ ↦ rfl

section SCSPolyTimeProofs
private lemma cp_u0 : CP (EP encodeHomReconf UU) LB
    (fun p ↦ stepLoopAlphaBits p.1 p.2 (scsFirstNeOneEdge p.1 p.2)) :=
  ((computableInPolyTime_id _).prodMk computableInPolyTime_scsFirstNeOneEdge).comp
    computableInPolyTime_stepLoopAlphaBits
private lemma cp_v0 : CP (EP encodeHomReconf UU) LB
    (fun p ↦ stepLoopBetaBits p.1 p.2 (scsFirstNeOneEdge p.1 p.2)) :=
  ((computableInPolyTime_id _).prodMk computableInPolyTime_scsFirstNeOneEdge).comp
    computableInPolyTime_stepLoopBetaBits
private lemma cp_scsShiftM : CP (EP encodeHomReconf UU) UU (fun p ↦ scsShiftM p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hnH : CP enc UU (fun p ↦ p.1.target.1) := pfst.comp computableInPolyTime_targetCount
  have hu0 := cp_u0; have hv0 := cp_v0
  have he1 := computableInPolyTime_scsFirstNonCommEdge
  have hu1 := ((computableInPolyTime_id _).prodMk he1).comp computableInPolyTime_stepLoopAlphaBits
  have hv1 := ((computableInPolyTime_id _).prodMk he1).comp computableInPolyTime_stepLoopBetaBits
  have hsu := (hnH.prodMk hu0).comp computableInPolyTime_hWalkCoreStemBits
  have hsv := (hnH.prodMk hv0).comp computableInPolyTime_hWalkCoreStemBits
  have hcu := (hnH.prodMk hu0).comp computableInPolyTime_hWalkCoreBits
  have hsuRev := (hnH.prodMk hsu).comp computableInPolyTime_hWalkRevBits
  have hsvRev := (hnH.prodMk hsv).comp computableInPolyTime_hWalkRevBits
  have hA := (hnH.prodMk (hsuRev.prodMk
    ((hnH.prodMk (hu1.prodMk hsu)).comp computableInPolyTime_hWalkMulBits))).comp
    computableInPolyTime_hWalkMulBits
  have hB := (hnH.prodMk (hsvRev.prodMk
    ((hnH.prodMk (hv1.prodMk hsv)).comp computableInPolyTime_hWalkMulBits))).comp
    computableInPolyTime_hWalkMulBits
  exact (padd (padd (padd ((hnH.prodMk hA).comp computableInPolyTime_hWalkLenBits)
    ((hnH.prodMk hB).comp computableInPolyTime_hWalkLenBits))
    ((hnH.prodMk hcu).comp computableInPolyTime_hWalkLenBits)) (pconst 1)).of_eq fun _ ↦ rfl
private lemma cp_scsCandBound : CP (EP encodeHomReconf UU) UU (fun p ↦ scsCandBound p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hnH : CP enc UU (fun p ↦ p.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hcu := (hnH.prodMk cp_u0).comp computableInPolyTime_hWalkCoreBits
  have hcuLen := (hnH.prodMk hcu).comp computableInPolyTime_hWalkLenBits
  have hvc : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hN := pmul hvc hvc
  exact ((peq hcuLen (pconst 1)).ite (pconst 2)
    ((peq computableInPolyTime_scsFirstNonCommEdge hN).ite hcuLen
      (pmul (padd (pmul (pconst 2) cp_scsShiftM) (pconst 1)) hcuLen))).of_eq fun _ ↦ rfl
private lemma cp_scsCandAt :
    CP (EP (EP encodeHomReconf UU) UU) LB (fun r ↦ scsCandAt r.1.1 r.1.2 r.2) := by
  let enc := EP encodeHomReconf UU; let encI := EP enc UU
  have hI : CP encI encodeHomReconf (fun r ↦ r.1.1) := pfst.comp pfst
  have hnH : CP encI UU (fun r ↦ r.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hu0 : CP encI LB (fun r ↦ stepLoopAlphaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2)) :=
    pfst.comp cp_u0
  have hv0 : CP encI LB (fun r ↦ stepLoopBetaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2)) :=
    pfst.comp cp_v0
  have hsu := (hnH.prodMk hu0).comp computableInPolyTime_hWalkCoreStemBits
  have hcu := (hnH.prodMk hu0).comp computableInPolyTime_hWalkCoreBits
  have hsv := (hnH.prodMk hv0).comp computableInPolyTime_hWalkCoreStemBits
  have hsvRev := (hnH.prodMk hsv).comp computableInPolyTime_hWalkRevBits
  have hcuLen := (hnH.prodMk hcu).comp computableInPolyTime_hWalkLenBits
  have he1 : CP encI UU (fun r ↦ scsFirstNonCommEdge r.1.1 r.1.2) :=
    pfst.comp computableInPolyTime_scsFirstNonCommEdge
  have hvc : CP encI UU (fun r ↦ r.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hN := pmul hvc hvc
  have hM : CP encI UU (fun r ↦ scsShiftM r.1.1 r.1.2) := pfst.comp cp_scsShiftM
  have hc0 := (hnH.prodMk (hsu.prodMk hsvRev)).comp computableInPolyTime_hWalkMulBits
  have hc1 := (hnH.prodMk (hsu.prodMk
    ((hnH.prodMk (hcu.prodMk hsvRev)).comp computableInPolyTime_hWalkMulBits))).comp
    computableInPolyTime_hWalkMulBits
  have hcComm := (hnH.prodMk (hsu.prodMk
    ((hnH.prodMk (((hnH.prodMk (hcu.prodMk psnd)).comp
      computableInPolyTime_hWalkPrefixBits).prodMk hsvRev)).comp
      computableInPolyTime_hWalkMulBits))).comp computableInPolyTime_hWalkMulBits
  have hzpow := (hnH.prodMk (hcu.prodMk ((pdiv psnd hcuLen).prodMk hM))).comp
    computableInPolyTime_hWalkZPowDiffBits
  have hpref := (hnH.prodMk (hcu.prodMk (pmod psnd hcuLen))).comp
    computableInPolyTime_hWalkPrefixBits
  have hzpref := (hnH.prodMk (hzpow.prodMk hpref)).comp computableInPolyTime_hWalkMulBits
  have hcNon := (hnH.prodMk (hsu.prodMk
    ((hnH.prodMk (hzpref.prodMk hsvRev)).comp computableInPolyTime_hWalkMulBits))).comp
    computableInPolyTime_hWalkMulBits
  exact ((peq hcuLen (pconst 1)).ite ((peq psnd (pconst 0)).ite hc0 hc1)
    ((peq he1 hN).ite hcComm hcNon)).of_eq fun _ ↦ rfl
private lemma cp_scsFirstValidIdx :
    CP (EP encodeHomReconf UU) UU (fun p ↦ scsFirstValidIdx p.1 p.2) := by
  let enc := EP encodeHomReconf UU; let encI := EP enc UU
  have hI : CP encI encodeHomReconf (fun r ↦ r.1.1) := pfst.comp pfst
  have hnH : CP encI UU (fun r ↦ r.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hu0 : CP encI LB (fun r ↦ stepLoopAlphaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2)) :=
    pfst.comp cp_u0
  have hv0 : CP encI LB (fun r ↦ stepLoopBetaBits r.1.1 r.1.2 (scsFirstNeOneEdge r.1.1 r.1.2)) :=
    pfst.comp cp_v0
  have hcu := (hnH.prodMk hu0).comp computableInPolyTime_hWalkCoreBits
  have hcv := (hnH.prodMk hv0).comp computableInPolyTime_hWalkCoreBits
  have hcuLen := (hnH.prodMk hcu).comp computableInPolyTime_hWalkLenBits
  have hcvLen := (hnH.prodMk hcv).comp computableInPolyTime_hWalkLenBits
  have hyv := (hnH.prodMk hcv).comp computableInPolyTime_hWalkStartBits
  have hvc : CP encI UU (fun r ↦ r.1.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hN := pmul hvc hvc
  have hpref := (hnH.prodMk (hcu.prodMk (pmod psnd hcuLen))).comp
    computableInPolyTime_hWalkPrefixBits
  have hprefEnd := (hnH.prodMk hpref).comp computableInPolyTime_hWalkEndBits
  have hcuStart := (hnH.prodMk hcu).comp computableInPolyTime_hWalkStartBits
  have hep := (peq hcuLen (pconst 1)).ite
    ((peq hcvLen (pconst 1)).and (plistEq hcuStart hyv))
    ((ple (pconst 2) hcvLen).and (plistEq hprefEnd hyv))
  have hvalid := (((plt (pfst.comp computableInPolyTime_scsFirstNeOneEdge) hN).and
    ((hnH.prodMk hv0).comp computableInPolyTime_hWalkIsIdBits).not).and hep).and
    ((pfst.prodMk cp_scsCandAt).comp computableInPolyTime_isSimulConjSolBits)
  exact (computableInPolyTime_firstTrueIdx cp_scsCandBound hvalid).of_eq fun _ ↦ rfl
end SCSPolyTimeProofs

theorem computableInPolyTime_hasTargetWalkBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) encodeBool
    (fun p ↦ hasTargetWalkBool p.1 p.2) :=
  ((pfst.prodMk (computableInPolyTime_alphaColorIdx.prodMk
    computableInPolyTime_betaColorIdx)).comp computableInPolyTime_targetReachableBool).of_eq
    fun _ ↦ rfl

theorem computableInPolyTime_targetWalkWitnessBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id
    (fun p ↦ targetWalkWitnessBits p.1 p.2) :=
  (((pfst.comp computableInPolyTime_targetCount).prodMk
    ((pfst.prodMk (computableInPolyTime_alphaColorIdx.prodMk
      computableInPolyTime_betaColorIdx)).comp computableInPolyTime_targetBfsWalkBits)).comp
    computableInPolyTime_hWalkReduceBits).of_eq fun _ ↦ rfl

theorem computableInPolyTime_scsMode : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) unaryUnit (fun p ↦ scsMode p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hvc : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hN := pmul hvc hvc
  exact ((peq computableInPolyTime_scsFirstNeOneEdge hN).ite
    ((computableInPolyTime_scsAllBetaId.and
      computableInPolyTime_hasTargetWalkBool).ite (pconst 3) (pconst 0))
    ((plt cp_scsFirstValidIdx cp_scsCandBound).ite
      ((peq computableInPolyTime_scsFirstNonCommEdge hN).ite (pconst 2) (pconst 1))
      (pconst 0))).of_eq fun _ ↦ rfl

theorem computableInPolyTime_scsWitnessBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id (fun p ↦ scsWitnessBits p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hvc : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hN := pmul hvc hvc
  have hcand := ((computableInPolyTime_id enc).prodMk cp_scsFirstValidIdx).comp cp_scsCandAt
  exact ((peq computableInPolyTime_scsFirstNeOneEdge hN).ite
    computableInPolyTime_targetWalkWitnessBits hcand).of_eq fun _ ↦ rfl

theorem computableInPolyTime_scsRootBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id (fun p ↦ scsRootBits p.1 p.2) :=
  (((pfst.comp computableInPolyTime_targetCount).prodMk cp_u0).comp
    computableInPolyTime_hWalkPrimRootBits).of_eq fun _ ↦ rfl

theorem computableInPolyTime_topoValidDecider : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) encodeBool
    (fun p ↦ topoValidDecider p.1 p.2) :=
  ((peq computableInPolyTime_scsMode (pconst 0)).not).of_eq fun _ ↦ rfl

theorem computableInPolyTime_topoValidWitnessBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id (fun p ↦ topoValidWitnessBits p.1 p.2) :=
  computableInPolyTime_scsWitnessBits.of_eq fun _ ↦ rfl
end PolySCSSolver

end Papers.arxiv_1408_2812
end
