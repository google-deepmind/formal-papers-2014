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

public import Papers.arxiv_1408_2812.PolyCost
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Shortest $H$-Coloring Reachability (Theorem 8.3)

Combines the uniform componentwise cost evaluators from `PolyCost` across all connected components
of `G` and proves Theorem 8.3 of *Homomorphism reconfiguration via homotopy* (`arXiv:1408.2812` v2):
both the Footnote 1 loops-allowed language `shortestHomReconfLanguage` and the Section 2 loopless
language `looplessShortestHomReconfLanguage` belong to `Computability.InP` with both `H` and
`(G, α, β, ℓ)` on input.

## Main declarations

- `Papers.arxiv_1408_2812.compMinDoubleCost`,
  `Papers.arxiv_1408_2812.computableInPolyTime_compMinDoubleCost`,
  `Papers.arxiv_1408_2812.compMinDoubleCost_spec`
- `Papers.arxiv_1408_2812.totalMinDoubleCost`,
  `Papers.arxiv_1408_2812.computableInPolyTime_totalMinDoubleCost`,
  `Papers.arxiv_1408_2812.totalMinDoubleCost_spec`
- `Papers.arxiv_1408_2812.shortestHomReconfDecider`,
  `Papers.arxiv_1408_2812.computableInPolyTime_shortestHomReconfDecider`,
  `Papers.arxiv_1408_2812.shortestHomReconfDecider_eq_true_iff`,
  `Papers.arxiv_1408_2812.shortestHomReconfLanguage_inP`,
  `Papers.arxiv_1408_2812.looplessShortestHomReconfDecider`,
  `Papers.arxiv_1408_2812.looplessShortestHomReconfLanguage_inP`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 8, lines 861–892 (Theorem 8.3, uniform Shortest $H$-Coloring Reachability in P).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalPolyTimeCombinators
private abbrev UU := unaryUnit
private abbrev EB := encodeBool
private abbrev EP := @encodeProdList
private abbrev CP {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ
section
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pconst [Finite αΓ] (b : β) : CP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma pdiv {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x / g x) := (h₁.prodMk h₂).comp computableInPolyTime_div_unary
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
end
end LocalPolyTimeCombinators

section ShortestHomReconfInP

/-- Minimum doubled reconfiguration length on the connected component of `q` in `I`
(matching `2 * dist` when `I` is a valid reachable instance and `q` is a component root). -/
noncomputable def compMinDoubleCost (I : HomReconfInstance) (q : ℕ) : ℕ :=
  if hasCompEdgeBool I q then
    let m := compRealizableMode I q
    if decide (m = 1) then compDoubleCost I q (compRealizableWitnessBits I q)
    else if decide (m = 2) then mode2MinDoubleCost I q
    else if decide (m = 3) then mode3MinDoubleCost I q
    else 0
  else if sameColorBool I q then 0 else 2

theorem compMinDoubleCost_def (I : HomReconfInstance) (q : ℕ) :
    compMinDoubleCost I q =
      (if hasCompEdgeBool I q then
        let m := compRealizableMode I q
        if decide (m = 1) then compDoubleCost I q (compRealizableWitnessBits I q)
        else if decide (m = 2) then mode2MinDoubleCost I q
        else if decide (m = 3) then mode3MinDoubleCost I q
        else 0
      else if sameColorBool I q then 0 else 2) := by rfl

theorem computableInPolyTime_compMinDoubleCost :
    ComputableInPolyTime (encodeProdList encodeHomReconf unaryUnit) unaryUnit
      (fun p ↦ compMinDoubleCost p.1 p.2) := by
  let enc := EP encodeHomReconf UU
  have hedge := computableInPolyTime_hasCompEdgeBool
  have hm := computableInPolyTime_compRealizableMode
  have hc1 : CP enc UU (fun p ↦ compDoubleCost p.1 p.2 (compRealizableWitnessBits p.1 p.2)) :=
    ((computableInPolyTime_id enc).prodMk computableInPolyTime_compRealizableWitnessBits).comp
      computableInPolyTime_compDoubleCost
  have hc2 := computableInPolyTime_mode2MinDoubleCost
  have hc3 := computableInPolyTime_mode3MinDoubleCost
  have hsame := computableInPolyTime_sameColorBool
  exact (hedge.ite
    ((peq hm (pconst 1)).ite hc1
      ((peq hm (pconst 2)).ite hc2 ((peq hm (pconst 3)).ite hc3 (pconst 0))))
    (hsame.ite (pconst 0) (pconst 2))).of_eq fun _ ↦ rfl

theorem compMinDoubleCost_spec (I : HomReconfInstance)
    (hmnp : I.target.2.HasMonochromaticNeighborhood)
    (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
    (hβ : IsHomColoring I.graph.2 I.target.2 I.beta) (q : Fin I.graph.1)
    (hne0 : HasCompEdge I.graph.2 q → compRealizableMode I q.1 ≠ 0) :
    Even (compMinDoubleCost I q.1) ∧ ∀ k : ℕ,
      HasCompWalkLe I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q k ↔
        compMinDoubleCost I q.1 ≤ 2 * k := by
  classical
  by_cases hedge : HasCompEdge I.graph.2 q
  · have heb : hasCompEdgeBool I q.1 = true := (hasCompEdgeBool_eq_true_iff I q).mpr hedge
    obtain ⟨hle, _, h1, h2, h3⟩ := compRealizableMode_spec I hmnp hα hβ q hedge
    have hne := hne0 hedge
    rcases Nat.lt_or_eq_of_le hle with hlt3 | hm3
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt3) with hlt2 | hm2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | hm1
        · exact (hne (by omega)).elim
        · obtain ⟨P, hPe, hPb, hPu⟩ := h1 hm1
          have hcost : compMinDoubleCost I q.1 = compDoubleCost I q.1 (encodeHWalk P.walk) := by
            rw [compMinDoubleCost_def, heb, hm1, hPb]; rfl
          rw [hcost]
          refine ⟨even_compDoubleCost_encodeHWalk I hα hβ q P hPe, fun k ↦ ?_⟩
          rw [exists_compWalk_eq_length_iff_min_dist I.graph.2 hmnp hα.toLoopHom hβ.toLoopHom q
            hedge k]
          refine ⟨?_, fun hk ↦ ⟨P, (hPu P).mpr rfl, ?_⟩⟩
          · rintro ⟨Q, hQ_real, hQ_sum⟩
            let Q' : ReducedWalk I.target.2 (restrictHom hα.toLoopHom q ⟨q, .refl q⟩)
              (restrictHom hβ.toLoopHom q ⟨q, .refl q⟩) := Q
            have hQP : Q' = P := (hPu Q').mp hQ_real
            have hQ_enc : encodeHWalk Q'.walk = encodeHWalk P.walk :=
              congrArg (fun x : ReducedWalk I.target.2 _ _ ↦ encodeHWalk x.walk) hQP
            exact hQ_enc ▸ (sum_canonicalVertexTarget_eq_compDoubleCost I hα hβ q
              (isTopologicallyValid_of_isRealizable hQ_real)).symm.trans_le hQ_sum
          · exact (sum_canonicalVertexTarget_eq_compDoubleCost I hα hβ q
              (isTopologicallyValid_of_isRealizable ((hPu P).mpr rfl))).trans_le hk
      · have hcost : compMinDoubleCost I q.1 = mode2MinDoubleCost I q.1 := by
          rw [compMinDoubleCost_def, heb, hm2]; rfl
        rw [hcost]; exact mode2MinDoubleCost_spec I hmnp hα hβ q hedge hm2
    · have hcost : compMinDoubleCost I q.1 = mode3MinDoubleCost I q.1 := by
        rw [compMinDoubleCost_def, heb, hm3]; rfl
      rw [hcost]; exact mode3MinDoubleCost_spec I hmnp hα hβ q hedge hm3
  · have heb : hasCompEdgeBool I q.1 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hedge ((hasCompEdgeBool_eq_true_iff I q).mp h)
    by_cases hsame : I.alpha q = I.beta q
    · have hsb := (sameColorBool_eq_true_iff I q).mpr hsame
      have hcost : compMinDoubleCost I q.1 = 0 := by
        rw [compMinDoubleCost_def, heb, hsb]; rfl
      rw [hcost]
      refine ⟨⟨0, rfl⟩, fun k ↦ ?_⟩
      rw [hasCompWalkLe_of_not_hasCompEdge hedge]
      simp [hsame]
    · have hsb : sameColorBool I q.1 = false :=
        Bool.eq_false_iff.mpr fun h ↦ hsame ((sameColorBool_eq_true_iff I q).mp h)
      have hcost : compMinDoubleCost I q.1 = 2 := by
        rw [compMinDoubleCost_def, heb, hsb]; rfl
      rw [hcost]
      refine ⟨⟨1, rfl⟩, fun k ↦ ?_⟩
      rw [hasCompWalkLe_of_not_hasCompEdge hedge]
      simp only [IsHomColoring.toLoopHom_apply, hsame, ↓reduceIte]
      omega

/-- Sum of `compMinDoubleCost I q` over all canonical component roots `q < I.graph.1`. -/
noncomputable def totalMinDoubleCost (I : HomReconfInstance) : ℕ :=
  sumLT (fun J : HomReconfInstance ↦ J.graph.1)
    (fun p ↦ if isCompRootBool p.1 p.2 then compMinDoubleCost p.1 p.2 else 0) I

theorem totalMinDoubleCost_def (I : HomReconfInstance) :
    totalMinDoubleCost I =
      sumLT (fun J : HomReconfInstance ↦ J.graph.1)
        (fun p ↦ if isCompRootBool p.1 p.2 then compMinDoubleCost p.1 p.2 else 0) I := by rfl

theorem computableInPolyTime_totalMinDoubleCost :
    ComputableInPolyTime encodeHomReconf unaryUnit totalMinDoubleCost :=
  (computableInPolyTime_sumLT computableInPolyTime_vertexCount
    (computableInPolyTime_isCompRootBool.ite
      computableInPolyTime_compMinDoubleCost (pconst 0))).of_eq fun _ ↦ rfl

theorem totalMinDoubleCost_spec (I : HomReconfInstance) (hdec : homReconfDecider I = true) :
    Even (totalMinDoubleCost I) ∧
      ∀ ℓ : ℕ, totalMinDoubleCost I / 2 ≤ ℓ ↔
        I.target.2.HasMonochromaticNeighborhood ∧
        ∃ (hα : IsHomColoring I.graph.2 I.target.2 I.alpha)
          (hβ : IsHomColoring I.graph.2 I.target.2 I.beta)
          (S : (homRecoloringGraph I.graph.2 I.target.2).Walk hα.toLoopHom hβ.toLoopHom),
          S.length ≤ ℓ := by
  classical
  have hdec' := hdec
  rw [homReconfDecider_def] at hdec'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hdec'
  obtain ⟨⟨hmnp_b, hhom⟩, hall⟩ := hdec'
  have hmnp := (isMnpBool_eq_true_iff I).mp hmnp_b
  obtain ⟨hα, hβ⟩ := (isHomColoringBool_eq_true_iff I).mp hhom
  have hne0 : ∀ q : Fin I.graph.1, IsCompRoot I.graph.2 q →
      HasCompEdge I.graph.2 q → compRealizableMode I q.1 ≠ 0 := fun q hq he ↦
    (hall q.1 q.2).resolve_left (by
      simp [(isCompRootBool_eq_true_iff I q).mpr hq, (hasCompEdgeBool_eq_true_iff I q).mpr he])
  have hsum_eq : totalMinDoubleCost I =
      ∑ q : Fin I.graph.1, if IsCompRoot I.graph.2 q then compMinDoubleCost I q.1 else 0 := by
    rw [totalMinDoubleCost_def, sumLT_def, sum_range_map_eq]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : IsCompRoot I.graph.2 q
    · rw [ite_eq_left hq, ite_eq_left ((isCompRootBool_eq_true_iff I q).mpr hq)]
    · have hqf : isCompRootBool I q.1 = false :=
        Bool.eq_false_iff.mpr fun h ↦ hq ((isCompRootBool_eq_true_iff I q).mp h)
      rw [ite_eq_right hq, ite_eq_right (by simp [hqf])]
  have hcomp : ∀ q : Fin I.graph.1, IsCompRoot I.graph.2 q →
      Even (compMinDoubleCost I q.1) ∧ ∀ k : ℕ,
        HasCompWalkLe I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q k ↔
          compMinDoubleCost I q.1 ≤ 2 * k := fun q hq ↦
    compMinDoubleCost_spec I hmnp hα hβ q (hne0 q hq)
  have hev_tot : Even (totalMinDoubleCost I) := by
    rw [hsum_eq]
    refine Finset.sum_induction _ (fun m ↦ Even m) (fun _ _ ha hb ↦ ha.add hb) ⟨0, rfl⟩
      fun q _ ↦ ?_
    by_cases hq : IsCompRoot I.graph.2 q
    · rw [ite_eq_left hq]; exact (hcomp q hq).1
    · rw [ite_eq_right hq]; exact ⟨0, rfl⟩
  have hhalf_eq : totalMinDoubleCost I =
      2 * ∑ q : Fin I.graph.1,
        if IsCompRoot I.graph.2 q then compMinDoubleCost I q.1 / 2 else 0 := by
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : IsCompRoot I.graph.2 q
    · rw [ite_eq_left hq, ite_eq_left hq]
      obtain ⟨r, hr⟩ := (hcomp q hq).1
      omega
    · rw [ite_eq_right hq, ite_eq_right hq, mul_zero]
  have hdiv2 : totalMinDoubleCost I / 2 =
      ∑ q : Fin I.graph.1,
        if IsCompRoot I.graph.2 q then compMinDoubleCost I q.1 / 2 else 0 := by
    rw [hhalf_eq, Nat.mul_div_right _ (by decide)]
  refine ⟨hev_tot, fun ℓ ↦ ⟨fun hle ↦ ?_, ?_⟩⟩
  · let len : Fin I.graph.1 → ℕ := fun q ↦ compMinDoubleCost I q.1 / 2
    have hlen : ∀ q : Fin I.graph.1, IsCompRoot I.graph.2 q →
        HasCompWalkLe I.graph.2 I.target.2 hα.toLoopHom hβ.toLoopHom q (len q) := fun q hq ↦ by
      obtain ⟨r, hr⟩ := (hcomp q hq).1
      exact ((hcomp q hq).2 (len q)).mpr (by dsimp only [len]; omega)
    obtain ⟨S, hS⟩ := (exists_walk_length_le_iff_compRoots I.graph.2 I.target.2 hα.toLoopHom
      hβ.toLoopHom ℓ).mpr ⟨len, hlen, by dsimp only [len]; rw [← hdiv2]; exact hle⟩
    exact ⟨hmnp, hα, hβ, S, hS⟩
  · rintro ⟨_, hα', hβ', S, hS⟩
    have hα_eq : hα = hα' := Subsingleton.elim _ _
    have hβ_eq : hβ = hβ' := Subsingleton.elim _ _
    obtain ⟨len, hlen, hsum⟩ := (exists_walk_length_le_iff_compRoots I.graph.2 I.target.2
      hα'.toLoopHom hβ'.toLoopHom ℓ).mp ⟨S, hS⟩
    rw [← hα_eq, ← hβ_eq] at hlen
    have hle_sum : totalMinDoubleCost I / 2 ≤
        ∑ q : Fin I.graph.1, if IsCompRoot I.graph.2 q then len q else 0 := by
      rw [hdiv2]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hq : IsCompRoot I.graph.2 q
      · rw [ite_eq_left hq, ite_eq_left hq]
        have := ((hcomp q hq).2 (len q)).mp (hlen q hq)
        omega
      · rw [ite_eq_right hq, ite_eq_right hq]
    exact hle_sum.trans hsum

/-- Uniform polynomial-time decider for `Shortest $H$-Coloring Reachability`
(`shortestHomReconfLanguage`, Footnote 1 loops-allowed MNP domain), accepting binary-encoded
target step bounds `ℓ`. -/
noncomputable def shortestHomReconfDecider (p : ShortestHomReconfInstance) : Bool :=
  homReconfDecider p.1 && decide (totalMinDoubleCost p.1 / 2 ≤ p.2)

theorem shortestHomReconfDecider_def (p : ShortestHomReconfInstance) :
    shortestHomReconfDecider p =
      (homReconfDecider p.1 && decide (totalMinDoubleCost p.1 / 2 ≤ p.2)) := by rfl

theorem computableInPolyTime_shortestHomReconfDecider :
    ComputableInPolyTime encodeShortestHomReconf encodeBool shortestHomReconfDecider := by
  have h1 := computableInPolyTime_shortestFst.comp computableInPolyTime_homReconfDecider
  have hcost := pdiv
    (computableInPolyTime_shortestFst.comp computableInPolyTime_totalMinDoubleCost)
    (pconst 2)
  have h2 := (hcost.prodMk computableInPolyTime_shortestTargetBits).comp
    computableInPolyTime_le_binaryNat
  exact (h1.and h2).of_eq fun p ↦ by simp [shortestHomReconfDecider_def, natOfBits_encodeBinaryNat]

theorem shortestHomReconfDecider_eq_true_iff (p : ShortestHomReconfInstance) :
    shortestHomReconfDecider p = true ↔ p ∈ shortestHomReconfLanguage := by
  rw [shortestHomReconfDecider_def, Bool.and_eq_true, decide_eq_true_eq,
    mem_shortestHomReconfLanguage_iff]
  constructor
  · rintro ⟨hdec, hle⟩
    exact ((totalMinDoubleCost_spec p.1 hdec).2 p.2).mp hle
  · rintro ⟨hmnp, hα, hβ, S, hS⟩
    have hmem : p.1 ∈ homReconfLanguage := mem_homReconfLanguage_iff.mpr ⟨hmnp, hα, hβ, ⟨S⟩⟩
    have hdec := (homReconfDecider_eq_true_iff p.1).mpr hmem
    exact ⟨hdec, ((totalMinDoubleCost_spec p.1 hdec).2 p.2).mpr ⟨hmnp, hα, hβ, S, hS⟩⟩

/-- **Theorem 8.3 (loops-allowed MNP domain, Footnote 1)**: the uniform decision language
`shortestHomReconfLanguage` (with `H`, `G`, `α`, `β`, and binary-encoded `ℓ` on input) belongs to
`Computability.InP`. -/
theorem shortestHomReconfLanguage_inP :
    Computability.InP encodeShortestHomReconf shortestHomReconfLanguage :=
  inP_iff.mpr ⟨shortestHomReconfDecider, fun p ↦ (shortestHomReconfDecider_eq_true_iff p).symm,
    computableInPolyTime_shortestHomReconfDecider⟩

/-- Uniform polynomial-time decider for the Section 2 loopless `Shortest $H$-Coloring
Reachability` language (`looplessShortestHomReconfLanguage`). -/
noncomputable def looplessShortestHomReconfDecider (p : ShortestHomReconfInstance) : Bool :=
  isLooplessBool p.1 && shortestHomReconfDecider p

theorem computableInPolyTime_looplessShortestHomReconfDecider :
    ComputableInPolyTime encodeShortestHomReconf encodeBool looplessShortestHomReconfDecider :=
  ((computableInPolyTime_shortestFst.comp computableInPolyTime_isLooplessBool).and
    computableInPolyTime_shortestHomReconfDecider).of_eq fun _ ↦ rfl

theorem looplessShortestHomReconfDecider_eq_true_iff (p : ShortestHomReconfInstance) :
    looplessShortestHomReconfDecider p = true ↔ p ∈ looplessShortestHomReconfLanguage := by
  rw [looplessShortestHomReconfDecider, Bool.and_eq_true, isLooplessBool_eq_true_iff,
    shortestHomReconfDecider_eq_true_iff, mem_looplessShortestHomReconfLanguage_iff]

/-- **Theorem 8.3 (loopless $C_4$-free domain, Section 2)**: the uniform decision language
`looplessShortestHomReconfLanguage` (with `H`, `G`, `α`, `β`, and binary-encoded `ℓ` on input)
belongs to `Computability.InP`. -/
theorem looplessShortestHomReconfLanguage_inP :
    Computability.InP encodeShortestHomReconf looplessShortestHomReconfLanguage :=
  inP_iff.mpr ⟨looplessShortestHomReconfDecider,
    fun p ↦ (looplessShortestHomReconfDecider_eq_true_iff p).symm,
    computableInPolyTime_looplessShortestHomReconfDecider⟩

end ShortestHomReconfInP

end Papers.arxiv_1408_2812
end
