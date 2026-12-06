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

public import Papers.arxiv_1408_2812.PolySCSSpec
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Realizability Enumeration (Theorem 8.1) and Reachability (Corollary 8.2)

Combines the uniform tight-walk detector, the polynomial-time SCS solver (`scsMode`), and the
bipartite double-cover BFS parity check (`hasParityWalkBool`) into a uniform (varying-`H`)
polynomial-time classifier (`compRealizableMode`) for Theorem 8.1 (`thm:realizableEnumeration`)
and proves Corollary 8.2 (`homReconfLanguage_inP` and `looplessHomReconfLanguage_inP`):

1. **Tight closed walk verification (`tightCheckCompBool`, `tightCheckCompBool_spec`)**: checks
   consistency of the unique frozen-vertex candidate walk `tightWalkCandidateBits` across all tight
   cycle vertices in `q`'s component.
2. **Even target-walk parity check (`hasEvenWalkBool`)**: decides uniformly in `I.target` whether
   `α q` and `β q` admit an even walk in `I.target` via `hasParityWalkBool`.
3. **Theorem 8.1 classifier (`compRealizableMode`, `compRealizableWitnessBits`,
   `compRealizableRootBits`, `compRealizableMode_spec`)**: outputs `0` (`empty`), `1` (`singleton`),
   `2` (`coset`), or `3` (`allEven`) with exact `(I.target.1 + 1)`-bit witnesses in uniform
   polynomial time.
4. **Corollary 8.2 (`homReconfDecider`, `homReconfLanguage_inP`, `looplessHomReconfDecider`,
   `looplessHomReconfLanguage_inP`)**: decides both the Footnote 1 loops-allowed language
   `homReconfLanguage` and the Section 2 loopless language `looplessHomReconfLanguage` in
   `Computability.InP` with both `H` and `G` on input.

## Main declarations

- `Papers.arxiv_1408_2812.tightCheckCompBool`, `Papers.arxiv_1408_2812.tightCheckCompBool_spec`
- `Papers.arxiv_1408_2812.hasEvenWalkBool`,
  `Papers.arxiv_1408_2812.hasEvenWalkBool_eq_true_iff`
- `Papers.arxiv_1408_2812.compRealizableMode`,
  `Papers.arxiv_1408_2812.compRealizableWitnessBits`,
  `Papers.arxiv_1408_2812.compRealizableRootBits`,
  `Papers.arxiv_1408_2812.compRealizableMode_spec`
- `Papers.arxiv_1408_2812.homReconfDecider`,
  `Papers.arxiv_1408_2812.homReconfDecider_eq_true_iff`,
  `Papers.arxiv_1408_2812.homReconfLanguage_inP`,
  `Papers.arxiv_1408_2812.looplessHomReconfDecider`,
  `Papers.arxiv_1408_2812.looplessHomReconfLanguage_inP`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 8, lines 813–859 (Theorem 8.1 `\label{thm:realizableEnumeration}` and Corollary 8.2,
  uniform $H$-Coloring Reachability $\in \mathrm{P}$).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalPolyReachCombinators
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
private lemma pmod {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x % g x) := (h₁.prodMk h₂).comp computableInPolyTime_mod_unary
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
private lemma plistEq {f g : α → List Bool} (h₁ : CP ea LB f) (h₂ : CP ea LB g) :
    CP ea EB (fun x ↦ listBoolEq (f x) (g x)) :=
  (h₁.prodMk h₂).comp computableInPolyTime_listBoolEq
end

private lemma walk_eqRec_eq {V : Type*} {H : LoopGraph V} {a b c d : V} (h : c = d)
    (A₀ : ReducedWalk H c a) (B₀ : ReducedWalk H d b) (A : ReducedWalk H c a)
    (B : ReducedWalk H d b) (Q : ReducedWalk H a b)
    (hvalid : A.mul (Q.mul B.inv) = A₀.mul (Q.mul B₀.inv)) (hQ : Q = A₀.inv.mul (h ▸ B₀)) :
    Q = A.inv.mul (h ▸ B) := by
  cases h
  have h1 : A₀.mul (Q.mul B₀.inv) = ReducedWalk.id H c := by
    rw [hQ, ReducedWalk.mul_assoc A₀.inv B₀ B₀.inv, ReducedWalk.mul_inv, ReducedWalk.mul_id,
      ReducedWalk.mul_inv]
  rw [h1] at hvalid
  have h2 := congrArg (fun z ↦ A.inv.mul (z.mul B)) hvalid
  rw [ReducedWalk.mul_assoc A (Q.mul B.inv) B, ReducedWalk.mul_assoc Q B.inv B,
    ReducedWalk.inv_mul, ReducedWalk.mul_id, ← ReducedWalk.mul_assoc A.inv A Q,
    ReducedWalk.inv_mul, ReducedWalk.id_mul, ReducedWalk.id_mul] at h2
  exact h2
end LocalPolyReachCombinators

section TightCandidateCheck
/-- Reduced `(I.target.1 + 1)`-bit candidate walk `(Av v)⁻¹ · Bv v` along the BFS tree at `v`. -/
noncomputable def tightCandAtVertex (I : HomReconfInstance) (q v : ℕ) : List Bool :=
  let nH := I.target.1
  hWalkReduceBits nH (hWalkConcatBits nH (bfsTreeWalkAlphaBits I q v)
    (hWalkRevBits nH (bfsTreeWalkBetaBits I q v)))

theorem tightCandAtVertex_def (I : HomReconfInstance) (q v : ℕ) :
    tightCandAtVertex I q v =
      hWalkReduceBits I.target.1 (hWalkConcatBits I.target.1 (bfsTreeWalkAlphaBits I q v)
        (hWalkRevBits I.target.1 (bfsTreeWalkBetaBits I q v))) := by rfl

private lemma cp_tightCandAtVertex : CP (EP (EP encodeHomReconf UU) UU) LB
    (fun r ↦ tightCandAtVertex r.1.1 r.1.2 r.2) := by
  let enc0 := EP encodeHomReconf UU
  let encI := EP enc0 UU
  have hI : CP encI encodeHomReconf (fun r ↦ r.1.1) :=
    (pfst : CP encI enc0 Prod.fst).comp (pfst : CP enc0 encodeHomReconf Prod.fst)
  have hq : CP encI UU (fun r ↦ r.1.2) :=
    (pfst : CP encI enc0 Prod.fst).comp (psnd : CP enc0 UU Prod.snd)
  have hv : CP encI UU (fun r ↦ r.2) := psnd
  have hnH : CP encI UU (fun r ↦ r.1.1.target.1) := hI.comp computableInPolyTime_targetCount
  have harg : CP encI (EP encodeHomReconf (EP UU UU)) (fun r ↦ (r.1.1, (r.1.2, r.2))) :=
    hI.prodMk (hq.prodMk hv)
  have ha := harg.comp computableInPolyTime_bfsTreeWalkAlphaBits
  have hb := (hnH.prodMk (harg.comp computableInPolyTime_bfsTreeWalkBetaBits)).comp
    computableInPolyTime_hWalkRevBits
  exact ((hnH.prodMk ((hnH.prodMk (ha.prodMk hb)).comp computableInPolyTime_hWalkConcatBits)).comp
    computableInPolyTime_hWalkReduceBits).of_eq fun _ ↦ rfl

private lemma encodeHWalk_eqRec_start {nH : ℕ} {H : LoopGraph (Fin nH)} {a a' b : Fin nH}
    (h : a = a') (w : H.Walk a b) : encodeHWalk (h ▸ w) = encodeHWalk w := by
  cases h; rfl

private lemma walk_eqRec_reducedWalk_start {V : Type*} {H : LoopGraph V} {a a' b : V}
    (h : a = a') (w : H.Walk a b) : (h ▸ ReducedWalk.ofWalk w).walk = h ▸ w.reduce := by
  cases h; exact ReducedWalk.walk_ofWalk w

private lemma reduce_eqRec_start {V : Type*} {H : LoopGraph V} {a a' b : V}
    (h : a = a') (w : H.Walk a b) : (h ▸ w).reduce = h ▸ w.reduce := by
  cases h; rfl

private lemma tightCandAtVertex_eq (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
    (q : Fin I.graph.1) (v : CompVertex I.graph.2 q) (hv : I.beta v.1 = I.alpha v.1) :
    let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
    let W₀ := (((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).mapLe (bfsTree_le I q)).reverse
    have hbv : βq v = αq v := by simpa [αq, βq] using hv
    tightCandAtVertex I q.1 v.1.1 = encodeHWalk
      ((ReducedWalk.ofWalk (mapWalk αq W₀)).inv.mul
        (hbv ▸ ReducedWalk.ofWalk (mapWalk βq W₀))).walk := by
  intro αq βq W₀ hbv
  let P := ((bfsTree_isTree I q).uniquePath ⟨q, .refl q⟩ v).mapLe (bfsTree_le I q)
  have hW₀ : P = W₀.reverse := (SimpleGraph.Walk.reverse_reverse P).symm
  have ha_eq : mapWalk αq P = (mapWalk αq W₀).reverse := by rw [hW₀, mapWalk_reverse]
  have hb_eq : (mapWalk βq P).reverse = mapWalk βq W₀ := by
    rw [hW₀, mapWalk_reverse, LoopGraph.Walk.reverse_reverse]
  rw [tightCandAtVertex_def, bfsTreeWalkAlphaBits_eq I q hα v, bfsTreeWalkBetaBits_eq I q hβ v,
    hWalkRevBits_encodeHWalk, ha_eq, hb_eq, ← encodeHWalk_eqRec_start hbv (mapWalk βq W₀),
    hWalkConcatBits_encodeHWalk, hWalkReduceBits_encodeHWalk,
    ReducedWalk.walk_mul, ReducedWalk.walk_inv, ReducedWalk.walk_ofWalk,
    ← LoopGraph.Walk.reduce_reverse, walk_eqRec_reducedWalk_start hbv (mapWalk βq W₀),
    ← reduce_eqRec_start hbv (mapWalk βq W₀), LoopGraph.Walk.reduce_append_reduce]

/-- Boolean consistency check for components containing an `α`-tight closed walk. -/
noncomputable def tightCheckCompBool (I : HomReconfInstance) (q : ℕ) : Bool :=
  let u := firstTightVertex I q; let cand := tightWalkCandidateBits I q
  sameColorBool I u && decide (hWalkLenBits I.target.1 cand % 2 = 0) &&
    isSimulConjSolBits I q cand &&
    (List.range I.graph.1).all fun v ↦
      !onTightCycleBool I q v ||
        (sameColorBool I v && listBoolEq cand (tightCandAtVertex I q v))

theorem tightCheckCompBool_def (I : HomReconfInstance) (q : ℕ) :
    tightCheckCompBool I q =
      (let u := firstTightVertex I q; let cand := tightWalkCandidateBits I q
       sameColorBool I u && decide (hWalkLenBits I.target.1 cand % 2 = 0) &&
         isSimulConjSolBits I q cand &&
         (List.range I.graph.1).all fun v ↦
           !onTightCycleBool I q v ||
             (sameColorBool I v && listBoolEq cand (tightCandAtVertex I q v))) := by
  rfl

theorem computableInPolyTime_tightCheckCompBool : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) encodeBool
    (fun p ↦ tightCheckCompBool p.1 p.2) := by
  let enc := EP encodeHomReconf UU; let encI := EP enc UU
  have hI : CP enc encodeHomReconf Prod.fst := pfst
  have hn : CP enc UU (fun p ↦ p.1.graph.1) := hI.comp computableInPolyTime_vertexCount
  have hnH : CP enc UU (fun p ↦ p.1.target.1) := hI.comp computableInPolyTime_targetCount
  have hu := computableInPolyTime_firstTightVertex
  have hcand := computableInPolyTime_tightWalkCandidateBits
  have hsameU := (hI.prodMk hu).comp computableInPolyTime_sameColorBool
  have heven := peq (pmod ((hnH.prodMk hcand).comp computableInPolyTime_hWalkLenBits) (pconst 2))
    (pconst 0)
  have hsol := ((computableInPolyTime_id _).prodMk hcand).comp
    computableInPolyTime_isSimulConjSolBits
  have honV := computableInPolyTime_onTightCycleBool
  have hsameV := ((pfst.comp hI).prodMk psnd).comp computableInPolyTime_sameColorBool
  have hcandV := cp_tightCandAtVertex
  have hall := hn.forall_lt
    (honV.not.or (hsameV.and (plistEq (pfst.comp hcand) hcandV)))
  exact (((hsameU.and heven).and hsol).and hall).of_eq fun _ ↦ rfl

private lemma tight_cand_exists_of_hasTight (I : HomReconfInstance)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (q : Fin I.graph.1) (htight : hasTightClosedWalkInCompBool I q.1 = true) :
    ∃ (hu : firstTightVertex I q.1 < I.graph.1)
      (hru : I.graph.2.Reachable q ⟨firstTightVertex I q.1, hu⟩)
      (C : (compSubgraph I.graph.2 q).Walk
        ⟨⟨firstTightVertex I q.1, hu⟩, hru⟩ ⟨⟨firstTightVertex I q.1, hu⟩, hru⟩),
      onTightCycleBool I q.1 (firstTightVertex I q.1) = true ∧
      IsTightClosedWalk (compSubgraph I.graph.2 q) I.target.2
        (restrictHom hα.toLoopHom q) ⟨⟨firstTightVertex I q.1, hu⟩, hru⟩ C := by
  obtain ⟨u₀, C₀, hC₀⟩ := (hasTightClosedWalkInCompBool_eq_true_iff I hα q).mp htight
  have hon₀ := (onTightCycleBool_spec I hα q).1 u₀ C₀ hC₀ u₀ C₀.start_mem_support
  have hsp := firstTrueIdx_spec (bound := fun p : HomReconfInstance × ℕ ↦ p.1.graph.1)
    (P := fun r ↦ onTightCycleBool r.1.1 r.1.2 r.2) (x := (I, q.1)) ⟨u₀.1.1, u₀.1.2, hon₀⟩
  rw [← firstTightVertex_def I q.1] at hsp
  obtain ⟨hu, hru, C, hC⟩ := (onTightCycleBool_spec I hα q).2 (firstTightVertex I q.1) hsp.2.1
  exact ⟨hu, hru, C, hsp.2.1, hC⟩

/-- Exact characterization of `tightCheckCompBool`: when a tight closed walk exists in `q`'s
component, `tightCheckCompBool I q.1 = true` iff there is a unique realizable walk `Q`
(encoded by `tightWalkCandidateBits I q.1`). -/
theorem tightCheckCompBool_spec (I : HomReconfInstance)
    (hmnp : I.target.2.HasMonochromaticNeighborhood)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    (htight : hasTightClosedWalkInCompBool I q.1 = true) :
    let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
    let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
    have hedge : ∃ a b : CompVertex I.graph.2 q, (compSubgraph I.graph.2 q).Adj a b :=
      let ⟨u₀, C₀, hC₀⟩ := (hasTightClosedWalkInCompBool_eq_true_iff I hα q).mp htight
      match C₀ with
      | .nil => ((isTightClosedWalk_iff.mp hC₀).1 .nil).elim
      | .cons hadj _ => ⟨u₀, _, hadj⟩
    (tightCheckCompBool I q.1 = true ↔
      ∃ Q : ReducedWalk I.target.2 (αq root) (βq root),
        IsRealizable hmnp (compSubgraph_connected I.graph.2 q) hedge αq βq root Q) ∧
    (tightCheckCompBool I q.1 = true →
      ∃ Q : ReducedWalk I.target.2 (αq root) (βq root),
        tightWalkCandidateBits I q.1 = encodeHWalk Q.walk ∧
        ∀ Q' : ReducedWalk I.target.2 (αq root) (βq root),
          IsRealizable hmnp (compSubgraph_connected I.graph.2 q) hedge αq βq root Q' ↔ Q' = Q) := by
  intro αq βq root hedge
  obtain ⟨hu, hru, Cu, _, hCu⟩ := tight_cand_exists_of_hasTight I hα q htight
  let u₀ : CompVertex I.graph.2 q := ⟨⟨firstTightVertex I q.1, hu⟩, hru⟩
  let W_u := (((bfsTree_isTree I q).uniquePath root u₀).mapLe (bfsTree_le I q)).reverse
  have hcand_def : tightWalkCandidateBits I q.1 =
      tightCandAtVertex I q.1 (firstTightVertex I q.1) :=
    (tightWalkCandidateBits_def I q.1).trans (tightCandAtVertex_def I q.1 _).symm
  have hfwd : tightCheckCompBool I q.1 = true →
      ∃ Q : ReducedWalk I.target.2 (αq root) (βq root),
        tightWalkCandidateBits I q.1 = encodeHWalk Q.walk ∧
        IsRealizable hmnp (compSubgraph_connected I.graph.2 q) hedge αq βq root Q ∧
        ∀ Q' : ReducedWalk I.target.2 (αq root) (βq root),
          IsRealizable hmnp (compSubgraph_connected I.graph.2 q) hedge αq βq root Q' ↔ Q' = Q := by
    intro hchk
    rw [tightCheckCompBool_def] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨hsame, heven⟩, hsol⟩, hall⟩
    have hβu_raw : I.beta ⟨firstTightVertex I q.1, hu⟩ = I.alpha ⟨firstTightVertex I q.1, hu⟩ :=
      ((sameColorBool_eq_true_iff I ⟨firstTightVertex I q.1, hu⟩).mp hsame).symm
    have hβu : βq u₀ = αq u₀ := by simpa [αq, βq] using hβu_raw
    let Q₀ : ReducedWalk I.target.2 (αq root) (βq root) :=
      (ReducedWalk.ofWalk (mapWalk αq W_u)).inv.mul
        (hβu ▸ ReducedWalk.ofWalk (mapWalk βq W_u))
    have hcand_eq : tightWalkCandidateBits I q.1 = encodeHWalk Q₀.walk :=
      hcand_def.trans (tightCandAtVertex_eq I hα hβ q u₀ hβu_raw)
    have hQ₀_valid : IsTopologicallyValid (compSubgraph I.graph.2 q) I.target.2 αq βq root Q₀ :=
      (isSimulConjSolBits_eq_true_iff I hα hβ q Q₀).mp (hcand_eq ▸ hsol)
    have hQ₀_ev : Even Q₀.walk.length := by
      rw [hcand_eq, hWalkLenBits_encodeHWalk] at heven; exact Nat.even_iff.mpr heven
    have hQ₀_tight : ∀ (w : CompVertex I.graph.2 q)
        (C : (compSubgraph I.graph.2 q).Walk w w),
        IsTightClosedWalk (compSubgraph I.graph.2 q) I.target.2 αq w C →
        ∀ v ∈ C.support, ∀ (W : (compSubgraph I.graph.2 q).Walk v root), ∃ h : βq v = αq v,
          Q₀ = (ReducedWalk.ofWalk (mapWalk αq W)).inv.mul
            (h ▸ ReducedWalk.ofWalk (mapWalk βq W)) := by
      intro w C hC v hv W
      have honv := (onTightCycleBool_spec I hα q).1 w C hC v hv
      have hv_ok := (hall v.1.1 v.1.2).resolve_left (by simp [honv])
      have hsame_v := (sameColorBool_eq_true_iff I v.1).mp hv_ok.1
      have hβv : βq v = αq v := by simpa [αq, βq] using hsame_v.symm
      have henc_eq := hcand_eq.symm.trans ((listBoolEq_eq_true_iff _ _).mp hv_ok.2)
      rw [tightCandAtVertex_eq I hα hβ q v hsame_v.symm] at henc_eq
      have hQ₀_v := ReducedWalk.ext (eq_of_heq (encodeHWalk_injective henc_eq).2.2)
      let W₀ := (((bfsTree_isTree I q).uniquePath root v).mapLe (bfsTree_le I q)).reverse
      have hind := (isTopologicallyValid_iff_path_indep αq βq root Q₀).mp hQ₀_valid v
        W.reverse W₀.reverse
      simp only [mapWalk_reverse, ReducedWalk.ofWalk_reverse, ReducedWalk.inv_inv] at hind
      exact ⟨hβv, walk_eqRec_eq hβv.symm _ _ _ _ Q₀ hind hQ₀_v⟩
    have hQ₀_real : IsRealizable hmnp (compSubgraph_connected I.graph.2 q) hedge αq βq root Q₀ :=
      (isRealizable_iff_characterization hmnp (compSubgraph_connected I.graph.2 q) hedge
        αq βq root Q₀).mpr ⟨hQ₀_valid, hQ₀_ev, hQ₀_tight⟩
    refine ⟨Q₀, hcand_eq, hQ₀_real, fun Q' ↦ ⟨fun hQ' ↦ ?_, fun h ↦ h ▸ hQ₀_real⟩⟩
    obtain ⟨h1, hQ'1⟩ := eq_of_isRealizable_of_isTightClosedWalk hQ' hCu Cu.start_mem_support W_u
    obtain ⟨h2, hQ₀1⟩ :=
      eq_of_isRealizable_of_isTightClosedWalk hQ₀_real hCu Cu.start_mem_support W_u
    rw [hQ'1, Subsingleton.elim h1 h2, ← hQ₀1]
  refine ⟨⟨fun h ↦ let ⟨Q, _, hr, _⟩ := hfwd h; ⟨Q, hr⟩, ?_⟩,
    fun h ↦ let ⟨Q, hb, _, huq⟩ := hfwd h; ⟨Q, hb, huq⟩⟩
  rintro ⟨Q, hQ⟩
  obtain ⟨h1, hQ1⟩ := eq_of_isRealizable_of_isTightClosedWalk hQ hCu Cu.start_mem_support W_u
  have h1_raw : I.beta ⟨firstTightVertex I q.1, hu⟩ = I.alpha ⟨firstTightVertex I q.1, hu⟩ := by
    simpa [αq, βq, u₀] using h1
  have hsame_u : sameColorBool I (firstTightVertex I q.1) = true :=
    (sameColorBool_eq_true_iff I ⟨firstTightVertex I q.1, hu⟩).mpr h1_raw.symm
  have hcand_eq : tightWalkCandidateBits I q.1 = encodeHWalk Q.walk := by
    rw [hcand_def, tightCandAtVertex_eq I hα hβ q u₀ h1_raw, ← hQ1]
  have hev_b : decide (hWalkLenBits I.target.1 (tightWalkCandidateBits I q.1) % 2 = 0) = true := by
    rw [hcand_eq, hWalkLenBits_encodeHWalk, decide_eq_true_eq]
    exact Nat.even_iff.mp (even_length_of_isRealizable hQ)
  have hsol_b : isSimulConjSolBits I q.1 (tightWalkCandidateBits I q.1) = true := by
    rw [hcand_eq]; exact (isSimulConjSolBits_eq_true_iff I hα hβ q Q).mpr
      (isTopologicallyValid_of_isRealizable hQ)
  rw [tightCheckCompBool_def]; dsimp only
  rw [hsame_u, hev_b, hsol_b]; simp only [Bool.true_and, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, listBoolEq_eq_true_iff]
  intro v hv
  by_cases hon : onTightCycleBool I q.1 v = true
  · right; obtain ⟨hv', hr, Cv, hCv⟩ := (onTightCycleBool_spec I hα q).2 v hon
    let v₀ : CompVertex I.graph.2 q := ⟨⟨v, hv'⟩, hr⟩
    let W_v := (((bfsTree_isTree I q).uniquePath root v₀).mapLe (bfsTree_le I q)).reverse
    obtain ⟨hv_col, hQv⟩ := eq_of_isRealizable_of_isTightClosedWalk hQ hCv Cv.start_mem_support W_v
    have hv_raw : I.beta ⟨v, hv'⟩ = I.alpha ⟨v, hv'⟩ := by simpa [αq, βq, v₀] using hv_col
    refine ⟨(sameColorBool_eq_true_iff I ⟨v, hv'⟩).mpr hv_raw.symm, ?_⟩
    rw [hcand_eq, tightCandAtVertex_eq I hα hβ q v₀ hv_raw, ← hQv]
  · exact Or.inl (Bool.eq_false_iff.mpr hon)
end TightCandidateCheck

section AllEvenParityCheck
/-- Uniform polynomial-time test for an even walk in `I.target` from `I.alpha q` to `I.beta q`
via BFS on the bipartite double cover `I.target × K_2`. -/
noncomputable def hasEvenWalkBool (I : HomReconfInstance) (q : ℕ) : Bool :=
  hasParityWalkBool I (alphaColorIdx I q) (betaColorIdx I q) 0

theorem hasEvenWalkBool_def (I : HomReconfInstance) (q : ℕ) :
    hasEvenWalkBool I q = hasParityWalkBool I (alphaColorIdx I q) (betaColorIdx I q) 0 := by rfl

theorem computableInPolyTime_hasEvenWalkBool :
    ComputableInPolyTime (encodeProdList encodeHomReconf unaryUnit) encodeBool
      (fun p ↦ hasEvenWalkBool p.1 p.2) :=
  ((pfst.prodMk (computableInPolyTime_alphaColorIdx.prodMk
    (computableInPolyTime_betaColorIdx.prodMk (pconst 0)))).comp
    computableInPolyTime_hasParityWalkBool).of_eq fun _ ↦ rfl

theorem hasEvenWalkBool_eq_true_iff (I : HomReconfInstance) (q : Fin I.graph.1) :
    hasEvenWalkBool I q.1 = true ↔
      ∃ Q : ReducedWalk I.target.2 (I.alpha q) (I.beta q), Even Q.walk.length := by
  rw [hasEvenWalkBool_def, alphaColorIdx_eq I q, betaColorIdx_eq I q,
    hasParityWalkBool_eq_true_iff I (I.alpha q) (I.beta q) 0]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨ReducedWalk.ofWalk w, ?_⟩
    rw [ReducedWalk.walk_ofWalk, LoopGraph.Walk.even_length_reduce_iff]
    exact Nat.even_iff.mpr (by simpa using hw)
  · rintro ⟨Q, hQ⟩
    exact ⟨Q.walk, by simpa using Nat.even_iff.mp hQ⟩
end AllEvenParityCheck

section RealizableEnumerationAndCor82
/-- Uniform polynomial-time realizable-walk classifier (`0 = empty`, `1 = singleton`, `2 = coset`,
`3 = allEven`) for an edge-bearing component `compSubgraph I.graph.2 q` (Theorem 8.1). -/
noncomputable def compRealizableMode (I : HomReconfInstance) (q : ℕ) : ℕ :=
  let nH := I.target.1
  if hasTightClosedWalkInCompBool I q then
    if tightCheckCompBool I q then 1 else 0
  else
    let m := scsMode I q
    if decide (m = 0) then 0
    else if decide (m = 1) then
      if decide (hWalkLenBits nH (scsWitnessBits I q) % 2 = 0) then 1 else 0
    else if decide (m = 2) then
      if decide (hWalkLenBits nH (scsRootBits I q) % 2 = 0) then
        if decide (hWalkLenBits nH (scsWitnessBits I q) % 2 = 0) then 2 else 0
      else 2
    else if hasEvenWalkBool I q then 3 else 0

theorem compRealizableMode_def (I : HomReconfInstance) (q : ℕ) :
    compRealizableMode I q =
      (let nH := I.target.1
       if hasTightClosedWalkInCompBool I q then
         if tightCheckCompBool I q then 1 else 0
       else
         let m := scsMode I q
         if decide (m = 0) then 0
         else if decide (m = 1) then
           if decide (hWalkLenBits nH (scsWitnessBits I q) % 2 = 0) then 1 else 0
         else if decide (m = 2) then
           if decide (hWalkLenBits nH (scsRootBits I q) % 2 = 0) then
             if decide (hWalkLenBits nH (scsWitnessBits I q) % 2 = 0) then 2 else 0
           else 2
         else if hasEvenWalkBool I q then 3 else 0) := by rfl

/-- Base `(I.target.1 + 1)`-bit witness walk `P` for `compRealizableMode ∈ {1, 2}`
(Theorem 8.1). -/
noncomputable def compRealizableWitnessBits (I : HomReconfInstance) (q : ℕ) : List Bool :=
  let nH := I.target.1
  if hasTightClosedWalkInCompBool I q then tightWalkCandidateBits I q
  else if decide (scsMode I q = 2) &&
      decide (hWalkLenBits nH (scsRootBits I q) % 2 = 1) &&
      decide (hWalkLenBits nH (scsWitnessBits I q) % 2 = 1) then
    hWalkMulBits nH (scsRootBits I q) (scsWitnessBits I q)
  else scsWitnessBits I q

theorem compRealizableWitnessBits_def (I : HomReconfInstance) (q : ℕ) :
    compRealizableWitnessBits I q =
      (let nH := I.target.1
       if hasTightClosedWalkInCompBool I q then tightWalkCandidateBits I q
       else if decide (scsMode I q = 2) &&
           decide (hWalkLenBits nH (scsRootBits I q) % 2 = 1) &&
           decide (hWalkLenBits nH (scsWitnessBits I q) % 2 = 1) then
         hWalkMulBits nH (scsRootBits I q) (scsWitnessBits I q)
       else scsWitnessBits I q) := by rfl

/-- Coset generator `(I.target.1 + 1)`-bit encoding `R` (or `R²`) for `compRealizableMode = 2`
(Theorem 8.1). -/
noncomputable def compRealizableRootBits (I : HomReconfInstance) (q : ℕ) : List Bool :=
  let nH := I.target.1; let r := scsRootBits I q
  if decide (hWalkLenBits nH r % 2 = 0) then r else hWalkMulBits nH r r

theorem compRealizableRootBits_def (I : HomReconfInstance) (q : ℕ) :
    compRealizableRootBits I q =
      (let nH := I.target.1; let r := scsRootBits I q
       if decide (hWalkLenBits nH r % 2 = 0) then r else hWalkMulBits nH r r) := by rfl

theorem computableInPolyTime_compRealizableMode :
    ComputableInPolyTime (encodeProdList encodeHomReconf unaryUnit) unaryUnit
      (fun p ↦ compRealizableMode p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hnH : CP enc UU (fun p ↦ p.1.target.1) := pfst.comp computableInPolyTime_targetCount
  have ht := computableInPolyTime_hasTightClosedWalkInCompBool
  have htc := computableInPolyTime_tightCheckCompBool
  have hm := computableInPolyTime_scsMode
  have hw := computableInPolyTime_scsWitnessBits
  have hr := computableInPolyTime_scsRootBits
  have hwEv := peq (pmod ((hnH.prodMk hw).comp computableInPolyTime_hWalkLenBits) (pconst 2))
    (pconst 0)
  have hrEv := peq (pmod ((hnH.prodMk hr).comp computableInPolyTime_hWalkLenBits) (pconst 2))
    (pconst 0)
  have hs := computableInPolyTime_hasEvenWalkBool
  exact (ht.ite (htc.ite (pconst 1) (pconst 0))
    ((peq hm (pconst 0)).ite (pconst 0)
      ((peq hm (pconst 1)).ite (hwEv.ite (pconst 1) (pconst 0))
        ((peq hm (pconst 2)).ite (hrEv.ite (hwEv.ite (pconst 2) (pconst 0)) (pconst 2))
          (hs.ite (pconst 3) (pconst 0)))))).of_eq fun _ ↦ rfl

theorem computableInPolyTime_compRealizableWitnessBits :
    ComputableInPolyTime (encodeProdList encodeHomReconf unaryUnit) id
      (fun p ↦ compRealizableWitnessBits p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hnH : CP enc UU (fun p ↦ p.1.target.1) := pfst.comp computableInPolyTime_targetCount
  have ht := computableInPolyTime_hasTightClosedWalkInCompBool
  have htc := computableInPolyTime_tightWalkCandidateBits
  have hm := computableInPolyTime_scsMode
  have hr := computableInPolyTime_scsRootBits
  have hw := computableInPolyTime_scsWitnessBits
  have hrOdd := peq (pmod ((hnH.prodMk hr).comp computableInPolyTime_hWalkLenBits) (pconst 2))
    (pconst 1)
  have hwOdd := peq (pmod ((hnH.prodMk hw).comp computableInPolyTime_hWalkLenBits) (pconst 2))
    (pconst 1)
  have hmul := (hnH.prodMk (hr.prodMk hw)).comp computableInPolyTime_hWalkMulBits
  exact (ht.ite htc ((((peq hm (pconst 2)).and hrOdd).and hwOdd).ite hmul hw)).of_eq
    fun _ ↦ rfl

theorem computableInPolyTime_compRealizableRootBits : ComputableInPolyTime
    (encodeProdList encodeHomReconf unaryUnit) id
    (fun p ↦ compRealizableRootBits p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hnH : CP enc UU (fun p ↦ p.1.target.1) := pfst.comp computableInPolyTime_targetCount
  have hr := computableInPolyTime_scsRootBits
  have hrEv := peq (pmod ((hnH.prodMk hr).comp computableInPolyTime_hWalkLenBits) (pconst 2))
    (pconst 0)
  exact (hrEv.ite hr ((hnH.prodMk (hr.prodMk hr)).comp computableInPolyTime_hWalkMulBits)).of_eq
    fun _ ↦ rfl

private lemma even_reducedWalk_eqRec {V : Type*} {H : LoopGraph V} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (Q : ReducedWalk H a b) :
    Even (ha ▸ hb ▸ Q : ReducedWalk H a' b').walk.length ↔ Even Q.walk.length := by
  cases ha; cases hb; rfl

/-- Full Theorem 8.1 specification of `compRealizableMode`, `compRealizableWitnessBits`, and
`compRealizableRootBits` on every edge-bearing component `compSubgraph I.graph.2 q`. -/
theorem compRealizableMode_spec (I : HomReconfInstance)
    (hmnp : I.target.2.HasMonochromaticNeighborhood)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    (hedge_q : HasCompEdge I.graph.2 q) :
    let αq := restrictHom hα.toLoopHom q; let βq := restrictHom hβ.toLoopHom q
    let root : CompVertex I.graph.2 q := ⟨q, .refl q⟩
    let hedge : ∃ a b : CompVertex I.graph.2 q, (compSubgraph I.graph.2 q).Adj a b :=
      (exists_compSubgraph_adj_iff I.graph.2 q).mpr hedge_q
    let hconn := compSubgraph_connected I.graph.2 q
    compRealizableMode I q.1 ≤ 3 ∧
    (compRealizableMode I q.1 = 0 →
      ∀ Q : ReducedWalk I.target.2 (αq root) (βq root),
        ¬IsRealizable hmnp hconn hedge αq βq root Q) ∧
    (compRealizableMode I q.1 = 1 →
      ∃ P : ReducedWalk I.target.2 (αq root) (βq root),
        Even P.walk.length ∧ compRealizableWitnessBits I q.1 = encodeHWalk P.walk ∧
        ∀ Q : ReducedWalk I.target.2 (αq root) (βq root),
          IsRealizable hmnp hconn hedge αq βq root Q ↔ Q = P) ∧
    (compRealizableMode I q.1 = 2 →
      ∃ (R₀ : Pi1 I.target.2 (αq root)) (R : Pi1 I.target.2 (αq root))
        (P : ReducedWalk I.target.2 (αq root) (βq root)),
        R₀ ≠ 1 ∧ (R = R₀ ∨ R = R₀ ^ (2 : ℤ)) ∧ Even R.walk.length ∧ Even P.walk.length ∧
        compRealizableRootBits I q.1 = encodeHWalk R.walk ∧
        compRealizableWitnessBits I q.1 = encodeHWalk P.walk ∧
        ∀ Q : ReducedWalk I.target.2 (αq root) (βq root),
          IsRealizable hmnp hconn hedge αq βq root Q ↔ ∃ n : ℤ, Q = (R ^ n).mul P) ∧
    (compRealizableMode I q.1 = 3 →
      hasTightClosedWalkInCompBool I q.1 = false ∧ scsMode I q.1 = 3 ∧
      (∀ Q : ReducedWalk I.target.2 (αq root) (βq root),
        IsRealizable hmnp hconn hedge αq βq root Q ↔ Even Q.walk.length) ∧
      ∃ Q : ReducedWalk I.target.2 (αq root) (βq root), Even Q.walk.length) := by
  intro αq βq root hedge hconn
  let nH := I.target.1; let H := I.target.2
  by_cases htight : hasTightClosedWalkInCompBool I q.1 = true
  · have htc := tightCheckCompBool_spec I hmnp hα hβ q htight
    by_cases hchk : tightCheckCompBool I q.1 = true
    · obtain ⟨P, hP_b, hP_u⟩ := htc.2 hchk
      have hPe : Even P.walk.length := even_length_of_isRealizable ((hP_u P).mpr rfl)
      have hm1 : compRealizableMode I q.1 = 1 := by
        rw [compRealizableMode_def]; dsimp only; rw [htight, hchk]; rfl
      have hwb : compRealizableWitnessBits I q.1 = encodeHWalk P.walk := by
        rw [compRealizableWitnessBits_def]; dsimp only; rw [htight]; exact hP_b
      refine ⟨by omega, fun h ↦ by omega, fun _ ↦ ⟨P, hPe, hwb, hP_u⟩,
        fun h ↦ by omega, fun h ↦ by omega⟩
    · have hchf : tightCheckCompBool I q.1 = false := Bool.eq_false_iff.mpr hchk
      have hm0 : compRealizableMode I q.1 = 0 := by
        rw [compRealizableMode_def]; dsimp only; rw [htight, hchf]; rfl
      refine ⟨by omega, fun _ Q hQ ↦ hchk (htc.1.mpr ⟨Q, hQ⟩),
        fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have htf : hasTightClosedWalkInCompBool I q.1 = false := Bool.eq_false_iff.mpr htight
    have hno_t : ¬∃ (u : CompVertex I.graph.2 q) (C : (compSubgraph I.graph.2 q).Walk u u),
        IsTightClosedWalk (compSubgraph I.graph.2 q) H αq u C := fun hex ↦
      htight ((hasTightClosedWalkInCompBool_eq_true_iff I hα q).mpr hex)
    have hreal_iff : ∀ Q : ReducedWalk H (αq root) (βq root),
        IsRealizable hmnp hconn hedge αq βq root Q ↔
          IsTopologicallyValid (compSubgraph I.graph.2 q) H αq βq root Q ∧ Even Q.walk.length :=
      fun Q ↦ isRealizable_iff_of_no_tightClosedWalk hmnp hconn hedge αq βq root Q hno_t
    obtain ⟨hs_le, hs0, hs1, hs2, hs3⟩ := scsMode_spec I hα hβ q
    rcases Nat.lt_or_eq_of_le hs_le with hm_lt3 | hm3
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_lt3) with hm_lt2 | hm2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_lt2) with hm_lt1 | hm1
        · have hm0_scs : scsMode I q.1 = 0 := by omega
          have hm0 : compRealizableMode I q.1 = 0 := by
            rw [compRealizableMode_def]; dsimp only; rw [htf, hm0_scs]; rfl
          refine ⟨by omega, fun _ Q hQ ↦ hs0 hm0_scs Q ((hreal_iff Q).mp hQ).1,
            fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        · obtain ⟨P, hP_b, hP_v⟩ := hs1 hm1
          by_cases hPe : Even P.walk.length
          · have hPe_d :
                decide (hWalkLenBits I.target.1 (scsWitnessBits I q.1) % 2 = 0) = true := by
              rw [hP_b, hWalkLenBits_encodeHWalk, decide_eq_true_eq]; exact Nat.even_iff.mp hPe
            have hmode : compRealizableMode I q.1 = 1 := by
              rw [compRealizableMode_def]; simp [htf, hm1, hPe_d]
            have hwb : compRealizableWitnessBits I q.1 = encodeHWalk P.walk := by
              rw [compRealizableWitnessBits_def]; simp [htf, hm1, hP_b]
            refine ⟨by omega, fun h ↦ by omega, fun _ ↦ ⟨P, hPe, hwb, fun Q ↦ ?_⟩,
              fun h ↦ by omega, fun h ↦ by omega⟩
            rw [hreal_iff Q, hP_v Q]; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ hPe⟩⟩
          · have hPo_d :
                decide (hWalkLenBits I.target.1 (scsWitnessBits I q.1) % 2 = 0) = false := by
              rw [hP_b, hWalkLenBits_encodeHWalk, decide_eq_false_iff_not]
              exact Nat.even_iff.not.mp hPe
            have hmode : compRealizableMode I q.1 = 0 := by
              rw [compRealizableMode_def]; simp [htf, hm1, hPo_d]
            refine ⟨by omega, fun _ Q hQ ↦ ?_,
              fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
            obtain ⟨hv, hev⟩ := (hreal_iff Q).mp hQ; rw [(hP_v Q).mp hv] at hev; exact hPe hev
      · obtain ⟨R₀, P₀, hR₀_ne, hR₀_b, hP₀_b, hRP_v⟩ := hs2 hm2
        by_cases hRe : Even R₀.walk.length <;> by_cases hPe : Even P₀.walk.length
        · have hRe_d : decide (hWalkLenBits I.target.1 (scsRootBits I q.1) % 2 = 0) = true := by
            rw [hR₀_b, hWalkLenBits_encodeHWalk, decide_eq_true_eq]; exact Nat.even_iff.mp hRe
          have hPe_d : decide (hWalkLenBits I.target.1 (scsWitnessBits I q.1) % 2 = 0) = true := by
            rw [hP₀_b, hWalkLenBits_encodeHWalk, decide_eq_true_eq]; exact Nat.even_iff.mp hPe
          have hRo_d : decide (hWalkLenBits I.target.1 (scsRootBits I q.1) % 2 = 1) = false := by
            rw [hR₀_b, hWalkLenBits_encodeHWalk, decide_eq_false_iff_not]
            have := Nat.even_iff.mp hRe; omega
          have hmode : compRealizableMode I q.1 = 2 := by
            rw [compRealizableMode_def]; simp [htf, hm2, hRe_d, hPe_d]
          have hrb : compRealizableRootBits I q.1 = encodeHWalk R₀.walk := by
            rw [compRealizableRootBits_def]; dsimp only; rw [hRe_d]; simp [hR₀_b]
          have hwb : compRealizableWitnessBits I q.1 = encodeHWalk P₀.walk := by
            rw [compRealizableWitnessBits_def]; simp [htf, hm2, hRo_d, hP₀_b]
          refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦
              ⟨R₀, R₀, P₀, hR₀_ne, Or.inl rfl, hRe, hPe, hrb, hwb, fun Q ↦ ?_⟩,
            fun h ↦ by omega⟩
          rw [hreal_iff Q, hRP_v Q]
          refine ⟨fun ⟨h, _⟩ ↦ h, fun ⟨n, hn⟩ ↦ ⟨⟨n, hn⟩, ?_⟩⟩
          rw [hn, ReducedWalk.even_length_mul_iff]
          exact ⟨fun _ ↦ hPe, fun _ ↦ even_zpow_of_even hRe n⟩
        · have hRe_d : decide (hWalkLenBits I.target.1 (scsRootBits I q.1) % 2 = 0) = true := by
            rw [hR₀_b, hWalkLenBits_encodeHWalk, decide_eq_true_eq]; exact Nat.even_iff.mp hRe
          have hPo_d :
              decide (hWalkLenBits I.target.1 (scsWitnessBits I q.1) % 2 = 0) = false := by
            rw [hP₀_b, hWalkLenBits_encodeHWalk, decide_eq_false_iff_not]
            exact Nat.even_iff.not.mp hPe
          have hmode : compRealizableMode I q.1 = 0 := by
            rw [compRealizableMode_def]; simp [htf, hm2, hRe_d, hPo_d]
          refine ⟨by omega, fun _ Q hQ ↦ ?_,
            fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
          obtain ⟨hv, hev⟩ := (hreal_iff Q).mp hQ
          obtain ⟨n, rfl⟩ := (hRP_v Q).mp hv
          rw [ReducedWalk.even_length_mul_iff] at hev
          exact hPe (hev.mp (even_zpow_of_even hRe n))
        · have hRe_d : decide (hWalkLenBits I.target.1 (scsRootBits I q.1) % 2 = 0) = false := by
            rw [hR₀_b, hWalkLenBits_encodeHWalk, decide_eq_false_iff_not]
            exact Nat.even_iff.not.mp hRe
          have hRo_d : decide (hWalkLenBits I.target.1 (scsRootBits I q.1) % 2 = 1) = true := by
            rw [hR₀_b, hWalkLenBits_encodeHWalk, decide_eq_true_eq]
            have := Nat.even_iff.not.mp hRe; omega
          have hPo_d :
              decide (hWalkLenBits I.target.1 (scsWitnessBits I q.1) % 2 = 1) = false := by
            rw [hP₀_b, hWalkLenBits_encodeHWalk, decide_eq_false_iff_not]
            have := Nat.even_iff.mp hPe; omega
          let R := R₀ ^ (2 : ℤ)
          have hR_ev : Even R.walk.length := (even_zpow_iff_of_odd hRe 2).mpr ⟨1, rfl⟩
          have hR_b : compRealizableRootBits I q.1 = encodeHWalk R.walk := by
            rw [compRealizableRootBits_def]; dsimp only; rw [hRe_d]
            simp only [Bool.false_eq_true, ↓reduceIte, hR₀_b]
            rw [hWalkMulBits_encodeHWalk, ← Pi1.mul_eq, ← zpow_two]
          have hwb : compRealizableWitnessBits I q.1 = encodeHWalk P₀.walk := by
            rw [compRealizableWitnessBits_def]; dsimp only
            rw [htf, hm2, hRo_d, hPo_d]; simp [hP₀_b]
          have hmode : compRealizableMode I q.1 = 2 := by
            rw [compRealizableMode_def]; simp [htf, hm2, hRe_d]
          refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦
              ⟨R₀, R, P₀, hR₀_ne, Or.inr rfl, hR_ev, hPe, hR_b, hwb, fun Q ↦ ?_⟩,
            fun h ↦ by omega⟩
          rw [hreal_iff Q, hRP_v Q]
          refine ⟨fun ⟨⟨n, hn⟩, he⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
          · rw [hn, ReducedWalk.even_length_mul_iff] at he
            obtain ⟨m, rfl⟩ := (even_zpow_iff_of_odd hRe n).mp (he.mpr hPe)
            exact ⟨m, by rw [hn, ← two_mul, zpow_mul]⟩
          · have h2m : Q = (R₀ ^ (2 * m)).mul P₀ := by rwa [zpow_mul]
            refine ⟨⟨2 * m, h2m⟩, ?_⟩; rw [h2m, ReducedWalk.even_length_mul_iff]
            exact ⟨fun _ ↦ hPe, fun _ ↦ (even_zpow_iff_of_odd hRe (2 * m)).mpr ⟨m, two_mul m⟩⟩
        · have hRe_d : decide (hWalkLenBits I.target.1 (scsRootBits I q.1) % 2 = 0) = false := by
            rw [hR₀_b, hWalkLenBits_encodeHWalk, decide_eq_false_iff_not]
            exact Nat.even_iff.not.mp hRe
          have hRo_d : decide (hWalkLenBits I.target.1 (scsRootBits I q.1) % 2 = 1) = true := by
            rw [hR₀_b, hWalkLenBits_encodeHWalk, decide_eq_true_eq]
            have := Nat.even_iff.not.mp hRe; omega
          have hPo_d :
              decide (hWalkLenBits I.target.1 (scsWitnessBits I q.1) % 2 = 1) = true := by
            rw [hP₀_b, hWalkLenBits_encodeHWalk, decide_eq_true_eq]
            have := Nat.even_iff.not.mp hPe; omega
          let R := R₀ ^ (2 : ℤ); let P := R₀.mul P₀
          have hR_ev : Even R.walk.length := (even_zpow_iff_of_odd hRe 2).mpr ⟨1, rfl⟩
          have hP_ev : Even P.walk.length := by
            dsimp only [P]; rw [ReducedWalk.even_length_mul_iff]; exact iff_of_false hRe hPe
          have hR_b : compRealizableRootBits I q.1 = encodeHWalk R.walk := by
            rw [compRealizableRootBits_def]; dsimp only; rw [hRe_d]
            simp only [Bool.false_eq_true, ↓reduceIte, hR₀_b]
            rw [hWalkMulBits_encodeHWalk, ← Pi1.mul_eq, ← zpow_two]
          have hwb : compRealizableWitnessBits I q.1 = encodeHWalk P.walk := by
            rw [compRealizableWitnessBits_def]; dsimp only; rw [htf, hm2, hRo_d, hPo_d]
            simp only [Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_self, hR₀_b, hP₀_b]
            exact hWalkMulBits_encodeHWalk R₀ P₀
          have hmode : compRealizableMode I q.1 = 2 := by
            rw [compRealizableMode_def]; simp [htf, hm2, hRe_d]
          refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦
              ⟨R₀, R, P, hR₀_ne, Or.inr rfl, hR_ev, hP_ev, hR_b, hwb, fun Q ↦ ?_⟩,
            fun h ↦ by omega⟩
          rw [hreal_iff Q, hRP_v Q]
          refine ⟨fun ⟨⟨n, hn⟩, he⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
          · rw [hn, ReducedWalk.even_length_mul_iff] at he
            obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp fun hne ↦
              hPe (he.mp ((even_zpow_iff_of_odd hRe n).mpr hne))
            exact ⟨m, by rw [hn, zpow_add, zpow_one, zpow_mul, Pi1.mul_eq, ReducedWalk.mul_assoc]⟩
          · have h2m1 : Q = (R₀ ^ (2 * m + 1)).mul P₀ := by
              rw [hm, zpow_add, zpow_one, zpow_mul, Pi1.mul_eq, ReducedWalk.mul_assoc]
            refine ⟨⟨2 * m + 1, h2m1⟩, ?_⟩; rw [h2m1, ReducedWalk.even_length_mul_iff]
            rw [even_zpow_iff_of_odd hRe]; simp [hPe, Int.not_even_iff_odd.mpr ⟨m, rfl⟩]
    · have ha_iff : ∀ Q, IsRealizable hmnp hconn hedge αq βq root Q ↔ Even Q.walk.length :=
        fun Q ↦ by rw [hreal_iff Q]; exact and_iff_right ((hs3 hm3).2 Q)
      have hαq : I.alpha q = αq root := by simp [αq, root]
      have hβq : I.beta q = βq root := by simp [βq, root]
      by_cases hev_s : hasEvenWalkBool I q.1 = true
      · obtain ⟨Q₀, hQ₀⟩ := (hasEvenWalkBool_eq_true_iff I q).mp hev_s
        have hmode : compRealizableMode I q.1 = 3 := by
          rw [compRealizableMode_def]; dsimp only; rw [htf, hm3, hev_s]; rfl
        refine ⟨by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun _ ↦ ⟨htf, hm3, ha_iff, hαq ▸ hβq ▸ Q₀,
            (even_reducedWalk_eqRec hαq hβq Q₀).mpr hQ₀⟩⟩
      · have hsf : hasEvenWalkBool I q.1 = false := Bool.eq_false_iff.mpr hev_s
        have hmode : compRealizableMode I q.1 = 0 := by
          rw [compRealizableMode_def]; dsimp only; rw [htf, hm3, hsf]; rfl
        refine ⟨by omega, fun _ Q hQ ↦ ?_, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega⟩
        exact hev_s ((hasEvenWalkBool_eq_true_iff I q).mpr
          ⟨hαq.symm ▸ hβq.symm ▸ Q,
            (even_reducedWalk_eqRec hαq.symm hβq.symm Q).mpr ((ha_iff Q).mp hQ)⟩)

theorem compRealizableMode_ne_zero_iff (I : HomReconfInstance)
    (hmnp : I.target.2.HasMonochromaticNeighborhood)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    (hedge_q : HasCompEdge I.graph.2 q) :
    compRealizableMode I q.1 ≠ 0 ↔
      ∃ Q : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
          (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩),
        IsRealizable hmnp (compSubgraph_connected I.graph.2 q)
          ((exists_compSubgraph_adj_iff I.graph.2 q).mpr hedge_q)
          (restrictHom hα.toLoopHom q) (restrictHom hβ.toLoopHom q) ⟨q, .refl q⟩ Q := by
  have hsp := compRealizableMode_spec I hmnp hα hβ q hedge_q
  rcases hsp with ⟨hle, h0, h1, h2, h3⟩
  constructor
  · intro hne
    rcases Nat.lt_or_eq_of_le hle with hlt3 | hm3
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt3) with hlt2 | hm2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | hm1
        · exact (hne (by omega)).elim
        · obtain ⟨P, _, _, hP⟩ := h1 hm1; exact ⟨P, (hP P).mpr rfl⟩
      · obtain ⟨_, _, P, _, _, _, _, _, _, hRP⟩ := h2 hm2
        exact ⟨P, (hRP P).mpr ⟨0, by simp [Pi1.one_eq]⟩⟩
    · obtain ⟨_, _, ha_iff, Q₀, hQ₀⟩ := h3 hm3
      exact ⟨Q₀, (ha_iff Q₀).mpr hQ₀⟩
  · rintro ⟨Q, hQ⟩ h0'; exact h0 h0' Q hQ

/-- Uniform polynomial-time decider for `$H$-Coloring Reachability` (`homReconfLanguage`,
Footnote 1 loops-allowed MNP domain). -/
noncomputable def homReconfDecider (I : HomReconfInstance) : Bool :=
  isMnpBool I && isHomColoringBool I &&
    (List.range I.graph.1).all fun q ↦
      !(isCompRootBool I q && hasCompEdgeBool I q) || decide (compRealizableMode I q ≠ 0)

theorem homReconfDecider_def (I : HomReconfInstance) :
    homReconfDecider I =
      (isMnpBool I && isHomColoringBool I &&
        (List.range I.graph.1).all fun q ↦
          !(isCompRootBool I q && hasCompEdgeBool I q) ||
            decide (compRealizableMode I q ≠ 0)) := by rfl

theorem computableInPolyTime_homReconfDecider :
    ComputableInPolyTime encodeHomReconf encodeBool homReconfDecider := by
  have hmnp := computableInPolyTime_isMnpBool
  have hhom := computableInPolyTime_isHomColoringBool
  have hn := computableInPolyTime_vertexCount
  have hroot := computableInPolyTime_isCompRootBool
  have hedge := computableInPolyTime_hasCompEdgeBool
  have hmode := (peq computableInPolyTime_compRealizableMode (pconst 0)).not
  exact ((hmnp.and hhom).and (hn.forall_lt ((hroot.and hedge).not.or hmode))).of_eq fun I ↦ by
    simp [homReconfDecider_def]

theorem homReconfDecider_eq_true_iff (I : HomReconfInstance) :
    homReconfDecider I = true ↔ I ∈ homReconfLanguage := by
  rw [mem_homReconfLanguage_iff, homReconfDecider_def]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hmnp_b, hhom⟩, hall⟩
    have hmnp := (isMnpBool_eq_true_iff I).mp hmnp_b
    obtain ⟨hα, hβ⟩ := (isHomColoringBool_eq_true_iff I).mp hhom
    refine ⟨hmnp, hα, hβ, (reachable_iff_forall_compRoot I.graph.2 I.target.2 _ _).mpr
      fun q hq hedge_q ↦ ?_⟩
    have hq_b := (isCompRootBool_eq_true_iff I q).mpr hq
    have he_b := (hasCompEdgeBool_eq_true_iff I q).mpr hedge_q
    have hne := (hall q.1 q.2).resolve_left (by simp [hq_b, he_b])
    obtain ⟨Q, hQ⟩ := (compRealizableMode_ne_zero_iff I hmnp hα hβ q hedge_q).mp hne
    exact reachable_of_isRealizable hQ
  · rintro ⟨hmnp, hα, hβ, hr⟩
    refine ⟨⟨(isMnpBool_eq_true_iff I).mpr hmnp, (isHomColoringBool_eq_true_iff I).mpr ⟨hα, hβ⟩⟩,
      fun q hq ↦ ?_⟩
    by_cases hre : isCompRootBool I q && hasCompEdgeBool I q = true
    · right
      simp only [Bool.and_eq_true] at hre
      have hroot := (isCompRootBool_eq_true_iff I ⟨q, hq⟩).mp hre.1
      have hedge := (hasCompEdgeBool_eq_true_iff I ⟨q, hq⟩).mp hre.2
      have hrc := (reachable_iff_forall_compRoot I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom).mp
        hr ⟨q, hq⟩ hroot hedge
      let qFin : Fin I.graph.1 := ⟨q, hq⟩
      let root : CompVertex I.graph.2 qFin := ⟨qFin, .refl qFin⟩
      obtain ⟨Q, hQ⟩ := (reachable_iff_exists_isRealizable hmnp
        (compSubgraph_connected I.graph.2 ⟨q, hq⟩)
        ((exists_compSubgraph_adj_iff I.graph.2 ⟨q, hq⟩).mpr hedge)
        (restrictHom hα.toLoopHom ⟨q, hq⟩) (restrictHom hβ.toLoopHom ⟨q, hq⟩) root).mp hrc
      exact (compRealizableMode_ne_zero_iff I hmnp hα hβ ⟨q, hq⟩ hedge).mpr (Exists.intro Q hQ)
    · exact Or.inl (Bool.eq_false_iff.mpr hre)

/-- **Corollary 8.2 (loops-allowed MNP domain, Footnote 1)**: the uniform decision language
`homReconfLanguage` (with both `H` and `(G, α, β)` on input) belongs to `Computability.InP`. -/
theorem homReconfLanguage_inP :
    Computability.InP encodeHomReconf homReconfLanguage :=
  inP_iff.mpr ⟨homReconfDecider, fun I ↦ (homReconfDecider_eq_true_iff I).symm,
    computableInPolyTime_homReconfDecider⟩

/-- Uniform polynomial-time decider for the Section 2 loopless `$H$-Coloring Reachability`
language (`looplessHomReconfLanguage`, $C_4$-free loopless `H` on input). -/
noncomputable def looplessHomReconfDecider (I : HomReconfInstance) : Bool :=
  isLooplessBool I && homReconfDecider I

theorem computableInPolyTime_looplessHomReconfDecider :
    ComputableInPolyTime encodeHomReconf encodeBool looplessHomReconfDecider :=
  (computableInPolyTime_isLooplessBool.and computableInPolyTime_homReconfDecider).of_eq
    fun _ ↦ rfl

theorem looplessHomReconfDecider_eq_true_iff (I : HomReconfInstance) :
    looplessHomReconfDecider I = true ↔ I ∈ looplessHomReconfLanguage := by
  rw [looplessHomReconfDecider, Bool.and_eq_true, isLooplessBool_eq_true_iff,
    homReconfDecider_eq_true_iff, mem_looplessHomReconfLanguage_iff]

/-- **Corollary 8.2 (loopless $C_4$-free domain, Section 2)**: the uniform decision language
`looplessHomReconfLanguage` (with both `H` and `(G, α, β)` on input) belongs to
`Computability.InP`. -/
theorem looplessHomReconfLanguage_inP :
    Computability.InP encodeHomReconf looplessHomReconfLanguage :=
  inP_iff.mpr ⟨looplessHomReconfDecider, fun I ↦ (looplessHomReconfDecider_eq_true_iff I).symm,
    computableInPolyTime_looplessHomReconfDecider⟩

section ConnectedBridgeTheorem81
private def rcompToWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {q : Fin nG} :
    ∀ {u v : CompVertex G q}, (compSubgraph G q).Walk u v → G.Walk u.1 v.1
  | _, _, .nil => .nil
  | u, _, .cons (v := m) h w => .cons (show G.Adj u.1 m.1 from h) (rcompToWalk w)

private def rwalkToComp {nG : ℕ} {G : SimpleGraph (Fin nG)} (q : Fin nG)
    (hconn : G.Connected) : ∀ {u v : Fin nG}, G.Walk u v →
      (compSubgraph G q).Walk ⟨u, hconn q u⟩ ⟨v, hconn q v⟩
  | _, _, .nil => .nil
  | u, _, .cons (v := m) h w =>
    .cons (show (compSubgraph G q).Adj ⟨u, hconn q u⟩ ⟨m, hconn q m⟩ from h)
      (rwalkToComp q hconn w)

private lemma mapWalk_rcompToWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}
    (α : toLoopHom G H) {q : Fin nG} {u v : CompVertex G q} (w : (compSubgraph G q).Walk u v) :
    mapWalk α (rcompToWalk w) = mapWalk (restrictHom α q) w := by
  induction w with
  | nil => simp only [rcompToWalk, mapWalk_nil]; rfl
  | @cons u m _ h p ih =>
    have h' : G.Adj u.1 m.1 := h
    change mapWalk α (.cons h' (rcompToWalk p)) = mapWalk (restrictHom α q) (.cons h p)
    rw [mapWalk_cons, mapWalk_cons, ih]; rfl

private lemma mapWalk_rwalkToComp {nG : ℕ} {G : SimpleGraph (Fin nG)} {W : Type*} {H : LoopGraph W}
    (q : Fin nG) (α : toLoopHom G H) (hconn : G.Connected) {u v : Fin nG} (w : G.Walk u v) :
    mapWalk (restrictHom α q) (rwalkToComp q hconn w) = mapWalk α w := by
  induction w with
  | nil => simp only [rwalkToComp, mapWalk_nil]; rfl
  | cons _ _ ih => simp only [rwalkToComp, mapWalk_cons]; rw [ih]; rfl

private lemma rcompToWalk_nil_iff {nG : ℕ} {G : SimpleGraph (Fin nG)} {q : Fin nG}
    {u v : CompVertex G q} (w : (compSubgraph G q).Walk u v) :
    (rcompToWalk w).Nil ↔ w.Nil := by
  cases w <;> simp [rcompToWalk]

private lemma rwalkToComp_nil_iff {nG : ℕ} {G : SimpleGraph (Fin nG)} (q : Fin nG)
    (hconn : G.Connected) {u v : Fin nG} (w : G.Walk u v) :
    (rwalkToComp q hconn w).Nil ↔ w.Nil := by
  cases w <;> simp [rwalkToComp]

private lemma mem_support_rwalkToComp {nG : ℕ} {G : SimpleGraph (Fin nG)} (q : Fin nG)
    (hconn : G.Connected) : ∀ {u v : Fin nG} (w : G.Walk u v) (x : CompVertex G q),
      x ∈ (rwalkToComp q hconn w).support ↔ x.1 ∈ w.support
  | _, _, .nil, x => by simp [rwalkToComp, Subtype.ext_iff]
  | _, _, .cons _ w, x => by
    simp [rwalkToComp, Subtype.ext_iff, mem_support_rwalkToComp q hconn w x]

private lemma mem_support_rcompToWalk {nG : ℕ} {G : SimpleGraph (Fin nG)} {q : Fin nG} :
    ∀ {u v : CompVertex G q} (w : (compSubgraph G q).Walk u v) (x : Fin nG)
      (hx : G.Reachable q x), x ∈ (rcompToWalk w).support ↔ (⟨x, hx⟩ : CompVertex G q) ∈ w.support
  | _, _, .nil, x, hx => by simp [rcompToWalk, Subtype.ext_iff]
  | _, _, .cons _ w, x, hx => by
    simp [rcompToWalk, Subtype.ext_iff, mem_support_rcompToWalk w x hx]

private lemma tightWalk_conj_aux {W : Type*} {H : LoopGraph W} {x y a b : W} (h : x = y)
    {w₁ w₁' : H.Walk y a} (hw₁ : w₁ = w₁') {w₂ w₂' : H.Walk x b} (hw₂ : w₂ = w₂') :
    (ReducedWalk.ofWalk w₁).inv.mul (h ▸ ReducedWalk.ofWalk w₂) =
      (ReducedWalk.ofWalk w₁').inv.mul (h ▸ ReducedWalk.ofWalk w₂') := by
  subst hw₁; subst hw₂; rfl

/-- Realizability on `compSubgraph G q` agrees with realizability on `G` itself whenever `G` is
connected. -/
theorem isRealizable_compSubgraph_iff {nG : ℕ} {G : SimpleGraph (Fin nG)}
    (hconn : G.Connected) {W : Type*} {H : LoopGraph W} (hmnp : H.HasMonochromaticNeighborhood)
    (hedge : ∃ a b : Fin nG, G.Adj a b) (α β : toLoopHom G H) (q : Fin nG)
    (Q : ReducedWalk H (α q) (β q)) :
    let hcomp := compSubgraph_connected G q
    let hedge_c : ∃ a b : CompVertex G q, (compSubgraph G q).Adj a b :=
      (exists_compSubgraph_adj_iff G q).mpr (hasCompEdge_iff.mpr (by
        obtain ⟨w, _, hadj⟩ := SimpleGraph.Connected.exists_adj_ne hconn hedge q; exact ⟨w, hadj⟩))
    IsRealizable hmnp hcomp hedge_c (restrictHom α q) (restrictHom β q) ⟨q, .refl q⟩ Q ↔
      IsRealizable hmnp hconn hedge α β q Q := by
  intro hcomp hedge_c
  let Q' : ReducedWalk H (restrictHom α q ⟨q, .refl q⟩) (restrictHom β q ⟨q, .refl q⟩) := Q
  change IsRealizable hmnp hcomp hedge_c (restrictHom α q) (restrictHom β q) ⟨q, .refl q⟩ Q' ↔
    IsRealizable hmnp hconn hedge α β q Q
  rw [isRealizable_iff_characterization (Q := Q'), isRealizable_iff_characterization (Q := Q),
    isTopologicallyValid_compSubgraph_iff hconn α β q Q]
  refine ⟨fun ⟨hv, he, htight⟩ ↦ ⟨hv, he, fun u C hC v hvC W₀ ↦ ?_⟩,
    fun ⟨hv, he, htight⟩ ↦ ⟨hv, he, fun u C hC v hvC W₀ ↦ ?_⟩⟩
  · have hC' : IsTightClosedWalk (compSubgraph G q) H (restrictHom α q)
        ⟨u, hconn q u⟩ (rwalkToComp q hconn C) := by
      rw [isTightClosedWalk_iff] at hC ⊢
      refine ⟨mt (rwalkToComp_nil_iff q hconn C).mp hC.1, ?_⟩
      rw [mapWalk_rwalkToComp]; exact hC.2
    obtain ⟨h, hQ'⟩ := htight ⟨u, hconn q u⟩ (rwalkToComp q hconn C) hC' ⟨v, hconn q v⟩
      ((mem_support_rwalkToComp q hconn C ⟨v, hconn q v⟩).mpr hvC) (rwalkToComp q hconn W₀)
    refine ⟨h, hQ'.trans ?_⟩
    exact tightWalk_conj_aux h (mapWalk_rwalkToComp q α hconn W₀) (mapWalk_rwalkToComp q β hconn W₀)
  · have hC' : IsTightClosedWalk G H α u.1 (rcompToWalk C) := by
      rw [isTightClosedWalk_iff] at hC ⊢
      refine ⟨mt (rcompToWalk_nil_iff C).mp hC.1, ?_⟩
      rw [mapWalk_rcompToWalk]; exact hC.2
    obtain ⟨h, hQ'⟩ := htight u.1 (rcompToWalk C) hC' v.1
      ((mem_support_rcompToWalk C v.1 v.2).mpr hvC) (rcompToWalk W₀)
    refine ⟨h, hQ'.trans ?_⟩
    exact tightWalk_conj_aux h (mapWalk_rcompToWalk α W₀) (mapWalk_rcompToWalk β W₀)

/-- **Theorem 8.1 (`thm:realizableEnumeration`) connected-`G` specification**: when `I.graph.2` is
connected with at least one edge, `compRealizableMode I q.1` classifies
`IsRealizable hmnp hconn hedge hα.toLoopHom hβ.toLoopHom q` directly on `I.graph.2`. -/
theorem compRealizableMode_spec_of_connected (I : HomReconfInstance)
    (hmnp : I.target.2.HasMonochromaticNeighborhood)
    (hconn : I.graph.2.Connected) (hedge : ∃ a b : Fin I.graph.1, I.graph.2.Adj a b)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1) :
    compRealizableMode I q.1 ≤ 3 ∧
    (compRealizableMode I q.1 = 0 →
      ∀ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
      ¬IsRealizable hmnp hconn hedge hα.toLoopHom hβ.toLoopHom q Q) ∧
    (compRealizableMode I q.1 = 1 →
      ∃ P : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
        Even P.walk.length ∧ compRealizableWitnessBits I q.1 = encodeHWalk P.walk ∧
        ∀ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
          IsRealizable hmnp hconn hedge hα.toLoopHom hβ.toLoopHom q Q ↔ Q = P) ∧
    (compRealizableMode I q.1 = 2 →
      ∃ (R₀ : Pi1 I.target.2 (hα.toLoopHom q)) (R : Pi1 I.target.2 (hα.toLoopHom q))
        (P : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q)),
        R₀ ≠ 1 ∧ (R = R₀ ∨ R = R₀ ^ (2 : ℤ)) ∧ Even R.walk.length ∧ Even P.walk.length ∧
        compRealizableRootBits I q.1 = encodeHWalk R.walk ∧
        compRealizableWitnessBits I q.1 = encodeHWalk P.walk ∧
        ∀ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
          IsRealizable hmnp hconn hedge hα.toLoopHom hβ.toLoopHom q Q ↔
            ∃ n : ℤ, Q = (R ^ n).mul P) ∧
    (compRealizableMode I q.1 = 3 →
      hasTightClosedWalkInCompBool I q.1 = false ∧ scsMode I q.1 = 3 ∧
      (∀ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q),
        IsRealizable hmnp hconn hedge hα.toLoopHom hβ.toLoopHom q Q ↔ Even Q.walk.length) ∧
      ∃ Q : ReducedWalk I.target.2 (hα.toLoopHom q) (hβ.toLoopHom q), Even Q.walk.length) := by
  have hedge_q : HasCompEdge I.graph.2 q := hasCompEdge_iff.mpr <| by
    obtain ⟨w, _, hadj⟩ := SimpleGraph.Connected.exists_adj_ne hconn hedge q; exact ⟨w, hadj⟩
  obtain ⟨hle, h0, h1, h2, h3⟩ := compRealizableMode_spec I hmnp hα hβ q hedge_q
  let ir := fun Q ↦ isRealizable_compSubgraph_iff hconn hmnp hedge hα.toLoopHom hβ.toLoopHom q Q
  refine ⟨hle, fun hm Q ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · exact (ir Q).not.mp (h0 hm Q)
  · obtain ⟨P, hPe, hPb, hPu⟩ := h1 hm
    exact ⟨P, hPe, hPb, fun Q ↦ (ir Q).symm.trans (hPu Q)⟩
  · obtain ⟨R₀, R, P, hR1, hRR, hRe, hPe, hRb, hPb, hRP⟩ := h2 hm
    exact ⟨R₀, R, P, hR1, hRR, hRe, hPe, hRb, hPb, fun Q ↦ (ir Q).symm.trans (hRP Q)⟩
  · obtain ⟨ht, hs, hall, Q₀, hQ₀⟩ := h3 hm
    exact ⟨ht, hs, fun Q ↦ (ir Q).symm.trans (hall Q), Q₀, hQ₀⟩
end ConnectedBridgeTheorem81

end RealizableEnumerationAndCor82

end Papers.arxiv_1408_2812
end
