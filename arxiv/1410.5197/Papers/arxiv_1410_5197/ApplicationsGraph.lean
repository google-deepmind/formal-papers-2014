module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kartzow, "The field of the Reals
   and the Random Graph are not Finite-Word Ordinal-Automatic", arXiv:1410.5197,
   https://arxiv.org/abs/1410.5197. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_5197.GrowthRate
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty

import Papers.arxiv_1410_5197.ClosureBasic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Antichain

/-!
# Applications (Part 1): The Random Graph and Random Partial Order

Formalizes Section 5.1 (`main.tex:1088-1114`):

## Main definitions

- `liftStateAutomaton`: embeds an `OrdinalAutomaton` into a larger state space along `Q ↪ Q'`.
- `graphAdjRelSpec`: the single-relation family `{G.Adj}` on a simple graph `G`.
- `PosetRel`, `posetRelLanguage`, `posetRelStructure`, `IsAlphaAutomaticPoset`: relational
  signature `{≤}` for partially ordered sets and `(α)`-automatic posets.
- `HasPosetExtensionProperty`: the Fraïssé extension property characterizing the random poset.

## Main results

- `hasExtensionProperty_growthRate_eq_two_pow`, `radoGraph_growthRate_eq_two_pow`:
  `ν_{Set.univ}^{{Adj}}(n) = 2^n` for every graph with the extension property (in particular
  `TauCeti.radoGraph`).
- `hasExtensionProperty_not_alphaAutomatic`, `radoGraph_not_alphaAutomatic`: for every ordinal `α`,
  no graph with the extension property — in particular `TauCeti.radoGraph` — is `(α)`-automatic.
- `exists_randomPoset_on_nat`, `randomPoset_not_alphaAutomatic`: explicit countable witness of
  `HasPosetExtensionProperty` on `ℕ` and proof that no poset with `HasPosetExtensionProperty` is
  `(α)`-automatic (Remark, `main.tex:1110-1114`).
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v w m

public section

/-! ### Helper: Embedding an Automaton into a Larger State Space -/

/-- Lift an automaton from state space `Q` into a larger state space `Q'` along an embedding
`f : Q ↪ Q'`, preserving its recognized relation/language identically. -/
def liftStateAutomaton {Q : Type w} {Q' : Type*} {Γ : Type v}
    (f : Q ↪ Q') (A : OrdinalAutomaton Q Γ) : OrdinalAutomaton Q' Γ where
  init := f '' A.init
  accept := f '' A.accept
  step := fun s a s' => ∃ q q', s = f q ∧ s' = f q' ∧ A.step q a q'
  limStep := fun P s' =>
    (∀ x ∈ P, x ∈ Set.range f) ∧ ∃ q', s' = f q' ∧ A.limStep (f ⁻¹' P) q'

theorem liftStateAutomaton_language {α : Ordinal.{u}} {Q : Type w} {Q' : Type*} {Γ : Type v}
    [Inhabited Γ] (f : Q ↪ Q') (A : OrdinalAutomaton Q Γ) :
    (liftStateAutomaton f A).language α = A.language α := by
  ext w
  rw [(liftStateAutomaton f A).mem_language_iff, A.mem_language_iff]
  constructor
  · rintro ⟨s₀, ⟨q₀, hq₀, rfl⟩, sf, ⟨qf, hqf, rfl⟩, hrun⟩
    obtain ⟨r, hr, h0, hend⟩ := (liftStateAutomaton f A).hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := (liftStateAutomaton f A).isRun_iff.mp hr
    have hmem : ∀ t : Iic α, ∃ q : Q, r t = f q := by
      intro ⟨β, hβα⟩
      by_cases hβ0 : β = 0
      · refine ⟨q₀, ?_⟩
        have heq : (⟨β, hβα⟩ : Iic α) = ⟨0, mem_Iic.mpr zero_le⟩ := Subtype.ext hβ0
        rw [heq, h0]
      · by_cases hlim : Order.IsSuccLimit β
        · obtain ⟨_, q', hq', _⟩ := hl β hβα hlim
          exact ⟨q', hq'⟩
        · have hnot_pre : ¬ Order.IsSuccPrelimit β := fun hpre =>
            hlim ⟨fun hmin => hβ0 (le_antisymm (hmin zero_le) zero_le), hpre⟩
          rw [Order.not_isSuccPrelimit_iff] at hnot_pre
          rcases hnot_pre with ⟨γ, hγ⟩
          have hβeq : β = γ + 1 := by rw [← Order.succ_eq_add_one, hγ.succ_eq]
          have hγ_lt : γ < α :=
            (by rw [hβeq]; exact Order.lt_succ γ : γ < β).trans_le hβα
          obtain ⟨_, q', _, hq', _⟩ := hs γ hγ_lt
          refine ⟨q', ?_⟩
          have heq : (⟨β, hβα⟩ : Iic α) = ⟨γ + 1, mem_Iic.mpr (Order.succ_le_of_lt hγ_lt)⟩ :=
            Subtype.ext hβeq
          rw [heq, hq']
    let r₀ : Iic α → Q := fun t => Classical.choose (hmem t)
    have hr_eq : ∀ t : Iic α, r t = f (r₀ t) := fun t => Classical.choose_spec (hmem t)
    refine ⟨q₀, hq₀, qf, hqf, A.hasRun_iff.mpr ⟨r₀, A.isRun_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · intro β hβ
      obtain ⟨q₁, q₂, h1, h2, hst⟩ := hs β hβ
      have he1 : r₀ ⟨β, mem_Iic.mpr hβ.le⟩ = q₁ := f.injective ((hr_eq _).symm.trans h1)
      have he2 : r₀ ⟨β + 1, mem_Iic.mpr (Order.succ_le_of_lt hβ)⟩ = q₂ :=
        f.injective ((hr_eq _).symm.trans h2)
      rw [he1, he2]; exact hst
    · intro β hβ hlim
      obtain ⟨_, q', hq', hlt⟩ := hl β hβ hlim
      have heq' : r₀ ⟨β, hβ⟩ = q' := f.injective ((hr_eq _).symm.trans hq')
      have hpre : f ⁻¹' limSet r β = limSet r₀ β := by
        ext q; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
        constructor <;> intro h β' hβ' <;> obtain ⟨ξ, h1, h2, hle, hval⟩ := h β' hβ'
        · exact ⟨ξ, h1, h2, hle, f.injective ((hr_eq _).symm.trans hval)⟩
        · exact ⟨ξ, h1, h2, hle, (hr_eq _).trans (congrArg f hval)⟩
      rw [heq', ← hpre]; exact hlt
    · exact f.injective ((hr_eq _).symm.trans h0)
    · exact f.injective ((hr_eq _).symm.trans hend)
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨r, hr, h0, hend⟩ := A.hasRun_iff.mp hrun
    obtain ⟨hs, hl⟩ := A.isRun_iff.mp hr
    refine ⟨f q₀, ⟨q₀, hq₀, rfl⟩, f qf, ⟨qf, hqf, rfl⟩,
      (liftStateAutomaton f A).hasRun_iff.mpr
        ⟨fun t => f (r t), (liftStateAutomaton f A).isRun_iff.mpr ⟨?_, ?_⟩,
          congrArg f h0, congrArg f hend⟩⟩
    · intro β hβ
      exact ⟨r ⟨β, mem_Iic.mpr hβ.le⟩, r ⟨β + 1, mem_Iic.mpr (Order.succ_le_of_lt hβ)⟩,
        rfl, rfl, hs β hβ⟩
    · intro β hβ hlim
      refine ⟨?_, r ⟨β, hβ⟩, rfl, ?_⟩
      · intro x hx
        obtain ⟨ξ, _, _, _, rfl⟩ := mem_limSet_iff.mp hx 0 hlim.bot_lt
        exact ⟨r _, rfl⟩
      · have hpre : f ⁻¹' limSet (fun t => f (r t)) β = limSet r β := by
          ext q; rw [Set.mem_preimage, mem_limSet_iff, mem_limSet_iff]
          constructor <;> intro h β' hβ' <;> obtain ⟨ξ, h1, h2, hle, hval⟩ := h β' hβ'
          · exact ⟨ξ, h1, h2, hle, f.injective hval⟩
          · exact ⟨ξ, h1, h2, hle, congrArg f hval⟩
        rw [hpre]; exact hl β hβ hlim

theorem liftStateAutomaton_rel {α : Ordinal.{u}} {Q : Type w} {Q' : Type*} {Γ : Type v}
    [Inhabited Γ] {r : ℕ} (f : Q ↪ Q') (A : OrdinalAutomaton Q (Fin r → Γ)) :
    (liftStateAutomaton f A).rel α = A.rel α := by
  ext ws
  rw [(liftStateAutomaton f A).mem_rel_iff, A.mem_rel_iff, liftStateAutomaton_language]

/-! ### Elementary Inequalities `n^2 < 2^n` and `(n + 1) * n^2 < 2^n` -/

private theorem sq_lt_two_pow {n : ℕ} (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 < 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 < 2 * k ^ 2 := h1
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private theorem succ_mul_sq_lt_two_pow {n : ℕ} (hn : 11 ≤ n) : (n + 1) * n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have h1 : (k + 2) * (k + 1) ^ 2 < 2 * ((k + 1) * k ^ 2) := by nlinarith
    calc (k + 1 + 1) * (k + 1) ^ 2 = (k + 2) * (k + 1) ^ 2 := by ring
      _ < 2 * ((k + 1) * k ^ 2) := h1
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-! ### Section 5.1: The Random Graph (`main.tex:1088-1109`) -/

/-- The single-relation family `{G.Adj}` on a simple graph `G`. -/
def graphAdjRelSpec {V : Type m} (G : SimpleGraph V) : Unit → RelSpec V :=
  fun _ => { paramArity := 1, rel := fun v e => G.Adj v (e 0) }

private theorem exists_finset_card_of_hasExtensionProperty {V : Type m} {G : SimpleGraph V}
    (hG : G.HasExtensionProperty) (n : ℕ) : ∃ s : Finset V, s.card = n := by
  classical
  induction n with
  | zero => exact ⟨∅, Finset.card_empty⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨z, hzs, _, _⟩ :=
      SimpleGraph.hasExtensionProperty_def.mp hG ∅ s (Finset.disjoint_empty_left s)
    exact ⟨insert z s, by rw [Finset.card_insert_of_notMem hzs, hs]⟩

private theorem finite_and_toFinset_card_of_encard_eq {A : Type m} {E : Set A} {n : ℕ}
    (hEenc : E.encard = (n : ℕ∞)) :
    ∃ hEfin : E.Finite, hEfin.toFinset.card = n := by
  have hEfin : E.Finite := Set.encard_lt_top_iff.mp (hEenc ▸ WithTop.coe_lt_top n)
  refine ⟨hEfin, ?_⟩
  have h1 : (hEfin.toFinset.card : ℕ∞) = (n : ℕ∞) := by
    rw [← hEfin.encard_eq_coe_toFinset_card, hEenc]
  exact Nat.cast_injective h1

/-- For any simple graph `G` with the extension property (e.g. `TauCeti.radoGraph`),
`ν_{Set.univ}^{{Adj}}(n) = 2^n` for every `n : ℕ` (`main.tex:1103-1107`, Delhommé 2004). -/
theorem hasExtensionProperty_growthRate_eq_two_pow {V : Type m} {G : SimpleGraph V}
    (hG : G.HasExtensionProperty) (n : ℕ) :
    growthRate (graphAdjRelSpec G) Set.univ n = (2 ^ n : ℕ∞) := by
  classical
  have hbound : ∀ (E : Set V), E.encard = (n : ℕ∞) →
      ∀ (M : Set V), IsMaximalFree (graphAdjRelSpec G) E M →
        restrictCard Set.univ M = (2 ^ n : ℕ∞) := by
    intro E hEenc M hMmax
    obtain ⟨hEfin, hEcard⟩ := finite_and_toFinset_card_of_encard_eq hEenc
    have hrc_eq : restrictCard Set.univ M = M.encard := by
      rw [restrictCard_eq]
      refine le_antisymm ?_
        (le_iSup_of_le M (le_iSup_of_le trivial (le_iSup_of_le subset_rfl le_rfl)))
      simp only [iSup_le_iff]
      intro S _ hSM
      exact Set.encard_le_encard hSM
    rw [hrc_eq]
    obtain ⟨hMfree, hMcov⟩ := isMaximalFree_iff.mp hMmax
    let nbhd : M → {S : Finset V // S ∈ hEfin.toFinset.powerset} := fun x =>
      ⟨hEfin.toFinset.filter (fun u => G.Adj x.1 u),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    have hnbhd_inj : Function.Injective nbhd := by
      intro x y hxy
      apply Subtype.ext
      by_contra hne
      apply isFree_iff.mp hMfree x.1 x.2 y.1 y.2 hne
      rw [Indistinguishable_iff]
      intro i e he
      dsimp only [graphAdjRelSpec] at e he ⊢
      have hu : e 0 ∈ hEfin.toFinset := hEfin.mem_toFinset.mpr (he 0)
      have heq := congrArg Subtype.val hxy
      dsimp only [nbhd] at heq
      have hiff : e 0 ∈ hEfin.toFinset.filter (fun u => G.Adj x.1 u) ↔
          e 0 ∈ hEfin.toFinset.filter (fun u => G.Adj y.1 u) := by rw [heq]
      simpa [hu] using hiff
    have hnbhd_surj : Function.Surjective nbhd := by
      rintro ⟨S, hS⟩
      have hSE : S ⊆ hEfin.toFinset := Finset.mem_powerset.mp hS
      obtain ⟨z, _, hadjS, hnotadj⟩ := SimpleGraph.hasExtensionProperty_def.mp hG
        S (hEfin.toFinset \ S) Finset.disjoint_sdiff
      obtain ⟨g, hgM, hsim⟩ := hMcov z
      refine ⟨⟨g, hgM⟩, Subtype.ext ?_⟩
      ext u
      simp only [nbhd, Finset.mem_filter]
      constructor
      · rintro ⟨huE, hgu⟩
        have hzu : G.Adj z u :=
          (Indistinguishable_iff.mp hsim () (fun _ => u)
            (fun _ => hEfin.mem_toFinset.mp huE)).mpr hgu
        by_contra huS
        exact hnotadj u (Finset.mem_sdiff.mpr ⟨huE, huS⟩) hzu
      · intro huS
        refine ⟨hSE huS, ?_⟩
        exact (Indistinguishable_iff.mp hsim () (fun _ => u)
          (fun _ => hEfin.mem_toFinset.mp (hSE huS))).mp (hadjS u huS)
    have hbij : Function.Bijective nbhd := ⟨hnbhd_inj, hnbhd_surj⟩
    have hMfin : M.Finite := Set.finite_coe_iff.mp (Finite.of_injective nbhd hnbhd_inj)
    have hcard_eq : M.ncard = (hEfin.toFinset.powerset).card := by
      let _ : Fintype M := Fintype.ofFinset hMfin.toFinset fun _ => hMfin.mem_toFinset
      have heq1 : M.ncard = Fintype.card M := by
        rw [Set.ncard_eq_toFinset_card M hMfin]
        exact (Fintype.card_ofFinset hMfin.toFinset fun _ => hMfin.mem_toFinset).symm
      rw [heq1, Fintype.card_of_bijective hbij, Fintype.card_coe]
    rw [hMfin.cast_ncard_eq.symm, hcard_eq, Finset.card_powerset, hEcard]
    norm_cast
  rw [growthRate_eq]
  obtain ⟨E₀, hE₀card⟩ := exists_finset_card_of_hasExtensionProperty hG n
  have hE₀enc : (E₀ : Set V).encard = (n : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, hE₀card]
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le (E₀ : Set V) (iInf_le_of_le trivial (iInf_le_of_le hE₀enc ?_))
    let s : Setoid V :=
      ⟨Indistinguishable (graphAdjRelSpec G) (E₀ : Set V),
        ⟨indistinguishable_refl _ _, indistinguishable_symm, indistinguishable_trans⟩⟩
    let M₀ : Set V := Set.range (Quotient.out (s := s))
    have hM₀max : IsMaximalFree (graphAdjRelSpec G) (E₀ : Set V) M₀ := by
      rw [isMaximalFree_iff]
      refine ⟨?_, ?_⟩
      · rw [isFree_iff]
        rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hsim
        apply hne; congr 1
        have hq : Quotient.mk s (Quotient.out q₁) = Quotient.mk s (Quotient.out q₂) :=
          Quotient.sound hsim
        rwa [Quotient.out_eq, Quotient.out_eq] at hq
      · intro a
        refine ⟨Quotient.out (Quotient.mk s a), ⟨Quotient.mk s a, rfl⟩,
          Quotient.exact (Quotient.out_eq (Quotient.mk s a)).symm⟩
    rw [growthRateOn_eq]
    exact iInf_le_of_le M₀ (iInf_le_of_le hM₀max (hbound (E₀ : Set V) hE₀enc M₀ hM₀max).le)
  · simp only [le_iInf_iff]
    intro E _ hEenc
    rw [growthRateOn_eq]
    simp only [le_iInf_iff]
    intro M hMmax
    exact (hbound E hEenc M hMmax).ge

/-- `TauCeti.radoGraph` satisfies `ν_{Set.univ}^{{Adj}}(n) = 2^n` for every `n : ℕ`. -/
theorem radoGraph_growthRate_eq_two_pow (n : ℕ) :
    growthRate (graphAdjRelSpec TauCeti.radoGraph) Set.univ n = (2 ^ n : ℕ∞) :=
  hasExtensionProperty_growthRate_eq_two_pow TauCeti.hasExtensionProperty_radoGraph n

/-- **Section 5.1 Theorem (`main.tex:1096-1109`)** (general form): for **every** ordinal `α`,
no simple graph with the extension property is `(α)`-automatic. -/
theorem hasExtensionProperty_not_alphaAutomatic (α : Ordinal.{u}) {V : Type m}
    {G : SimpleGraph V} (hG : G.HasExtensionProperty) :
    ¬ IsAlphaAutomaticGraph α G := by
  classical
  rw [isAlphaAutomaticGraph_iff]
  rintro ⟨P⟩
  let _ := G.structure
  let domRelAut : OrdinalAutomaton P.QDom (Fin 1 → P.Alpha) :=
    mapAlphabetAutomaton (fun a => a 0) P.domAut
  have hdomRel : domRelAut.rel α = {ws : Fin 1 → FinOrdinalWord α P.Alpha |
      ws 0 ∈ P.domAut.language α} := by
    ext ws
    rw [domRelAut.mem_rel_iff, domRelAut.mem_language_iff, mem_ofPred_eq,
      P.domAut.mem_language_iff, mapAlphabetAutomaton_accepts_iff]
    have hfun : (fun β => (FinOrdinalWord.convolve ws).toFun β 0) = (ws 0).toFun := by
      funext β; exact FinOrdinalWord.convolve_apply ws β 0
    rw [hfun]
  let adjAut := P.relAut FirstOrder.Language.graphRel.adj
  let Q := P.QDom ⊕ P.QRel FirstOrder.Language.graphRel.adj
  have _ : Finite P.QDom := @Finite.of_fintype _ P.instFintypeQDom
  have _ : Finite (P.QRel FirstOrder.Language.graphRel.adj) :=
    @Finite.of_fintype _ (P.instFintypeQRel FirstOrder.Language.graphRel.adj)
  have _ : Finite Q := inferInstanceAs (Finite (P.QDom ⊕ P.QRel FirstOrder.Language.graphRel.adj))
  have _ : Finite P.Alpha := @Finite.of_fintype _ P.instFintypeAlpha
  let Φ : AutomatonRelFamily Q P.Alpha Bool :=
    { paramArity := fun b => if b then 1 else 0
      aut := fun b => match b with
        | false => liftStateAutomaton ⟨Sum.inl, Sum.inl_injective⟩ domRelAut
        | true => liftStateAutomaton ⟨Sum.inr, Sum.inr_injective⟩ adjAut }
  let Fam : Set (Set (FinOrdinalWord α P.Alpha)) :=
    {E | ∃ hE : E ⊆ P.domAut.language α,
      ∀ w₁ (h₁ : w₁ ∈ E) w₂ (h₂ : w₂ ∈ E),
        P.toFun ⟨w₁, hE h₁⟩ = P.toFun ⟨w₂, hE h₂⟩ → w₁ = w₂}
  have hFam_large : ∀ N : ℕ, ∃ E ∈ Fam, E.Finite ∧ N < E.ncard := by
    intro N
    obtain ⟨s, hs⟩ := exists_finset_card_of_hasExtensionProperty hG (N + 1)
    let lift : V → FinOrdinalWord α P.Alpha := fun v =>
      (Classical.choose (P.surjective v)).1
    have hlift_dom : ∀ v : V, lift v ∈ P.domAut.language α := fun v =>
      (Classical.choose (P.surjective v)).2
    have hlift_fun : ∀ v : V, P.toFun ⟨lift v, hlift_dom v⟩ = v := fun v =>
      Classical.choose_spec (P.surjective v)
    have hlift_inj : Function.Injective lift := by
      intro v₁ v₂ h
      have h1 : (⟨lift v₁, hlift_dom v₁⟩ : P.domAut.language α) = ⟨lift v₂, hlift_dom v₂⟩ :=
        Subtype.ext h
      rw [← hlift_fun v₁, ← hlift_fun v₂, h1]
    refine ⟨lift '' (s : Set V), ?_, s.finite_toSet.image lift, ?_⟩
    · refine ⟨by rintro _ ⟨v, _, rfl⟩; exact hlift_dom v, ?_⟩
      rintro _ ⟨v₁, _, rfl⟩ _ ⟨v₂, _, rfl⟩ hEq
      have hv : v₁ = v₂ := by rwa [hlift_fun v₁, hlift_fun v₂] at hEq
      rw [hv]
    · rw [Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset, hs]
      exact Nat.lt_succ_self N
  have hlb : ∀ n : ℕ, (2 ^ n : ℕ∞) ≤ growthRate (Φ.toRelSpecs α) Fam n := by
    intro n
    rw [growthRate_eq]
    simp only [le_iInf_iff]
    intro E hEFam hEenc
    obtain ⟨hEdom, hEinj⟩ := hEFam
    obtain ⟨hEfin, hEcard⟩ := finite_and_toFinset_card_of_encard_eq hEenc
    rw [growthRateOn_eq]
    simp only [le_iInf_iff]
    intro M hMmax
    obtain ⟨_, hMcov⟩ := isMaximalFree_iff.mp hMmax
    have hVne : Nonempty V := by
      obtain ⟨s1, hs1⟩ := exists_finset_card_of_hasExtensionProperty hG 1
      obtain ⟨v0, _⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
      exact ⟨v0⟩
    let eval : FinOrdinalWord α P.Alpha → V := fun w =>
      if h : w ∈ P.domAut.language α then P.toFun ⟨w, h⟩ else Classical.arbitrary V
    have heval_eq : ∀ w (hw : w ∈ P.domAut.language α), eval w = P.toFun ⟨w, hw⟩ := fun w hw => by
      simp [eval, hw]
    have hex_g : ∀ S : {S : Finset (FinOrdinalWord α P.Alpha) // S ∈ hEfin.toFinset.powerset},
        ∃ g ∈ M, ∃ hg : g ∈ P.domAut.language α,
          ∀ u (hu : u ∈ hEfin.toFinset),
            G.Adj (P.toFun ⟨g, hg⟩) (P.toFun ⟨u, hEdom (hEfin.mem_toFinset.mp hu)⟩) ↔ u ∈ S.1 := by
      rintro ⟨S, hS⟩
      have hSE : S ⊆ hEfin.toFinset := Finset.mem_powerset.mp hS
      have hdisj : Disjoint (S.image eval) ((hEfin.toFinset \ S).image eval) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp h2
        have hu₁E : u₁ ∈ E := hEfin.mem_toFinset.mp (hSE hu₁)
        have hu₂E : u₂ ∈ E := hEfin.mem_toFinset.mp (Finset.mem_sdiff.mp hu₂).1
        rw [heval_eq u₁ (hEdom hu₁E), heval_eq u₂ (hEdom hu₂E)] at heq
        have hu12 : u₂ = u₁ := hEinj u₂ hu₂E u₁ hu₁E heq
        exact (Finset.mem_sdiff.mp hu₂).2 (hu12 ▸ hu₁)
      obtain ⟨z, _, hadjS, hnotadj⟩ := SimpleGraph.hasExtensionProperty_def.mp hG
        (S.image eval) ((hEfin.toFinset \ S).image eval) hdisj
      obtain ⟨⟨wS, hwSdom⟩, hwSfun⟩ := P.surjective z
      obtain ⟨g, hgM, hsim⟩ := hMcov wS
      have hgdom : g ∈ P.domAut.language α := by
        have h := (Indistinguishable_toRelSpecs_iff Φ _ _ _).mp hsim false Fin.elim0
          (fun j => Fin.elim0 j)
        dsimp only [Φ] at h
        rw [liftStateAutomaton_rel, hdomRel] at h
        change wS ∈ P.domAut.language α ↔ g ∈ P.domAut.language α at h
        exact h.mp hwSdom
      refine ⟨g, hgM, hgdom, fun u hu => ?_⟩
      have huE : u ∈ E := hEfin.mem_toFinset.mp hu
      have h := (Indistinguishable_toRelSpecs_iff Φ _ _ _).mp hsim true (fun _ => u) (fun _ => huE)
      dsimp only [Φ] at h
      rw [liftStateAutomaton_rel] at h
      let v_w : Fin 2 → P.domAut.language α :=
        Fin.cons ⟨wS, hwSdom⟩ (fun _ : Fin 1 => ⟨u, hEdom huE⟩)
      let v_g : Fin 2 → P.domAut.language α :=
        Fin.cons ⟨g, hgdom⟩ (fun _ : Fin 1 => ⟨u, hEdom huE⟩)
      have hcons_w : Fin.cons wS (fun _ : Fin 1 => u) = fun i : Fin 2 => (v_w i).1 := by
        funext i; fin_cases i <;> rfl
      have hcons_g : Fin.cons g (fun _ : Fin 1 => u) = fun i : Fin 2 => (v_g i).1 := by
        funext i; fin_cases i <;> rfl
      have hrel_w : Fin.cons wS (fun _ : Fin 1 => u) ∈ adjAut.rel α ↔
          G.Adj z (P.toFun ⟨u, hEdom huE⟩) := by
        rw [hcons_w, ← P.rel_iff FirstOrder.Language.graphRel.adj v_w]
        change G.Adj (P.toFun ⟨wS, hwSdom⟩) (P.toFun ⟨u, hEdom huE⟩) ↔ _
        rw [hwSfun]
      have hrel_g : Fin.cons g (fun _ : Fin 1 => u) ∈ adjAut.rel α ↔
          G.Adj (P.toFun ⟨g, hgdom⟩) (P.toFun ⟨u, hEdom huE⟩) := by
        rw [hcons_g, ← P.rel_iff FirstOrder.Language.graphRel.adj v_g]
        rfl
      have hadj_iff : G.Adj (P.toFun ⟨g, hgdom⟩) (P.toFun ⟨u, hEdom huE⟩) ↔
          G.Adj z (P.toFun ⟨u, hEdom huE⟩) :=
        hrel_g.symm.trans (h.symm.trans hrel_w)
      rw [hadj_iff]
      constructor
      · intro hadj
        by_contra huS
        have hmem : P.toFun ⟨u, hEdom huE⟩ ∈ (hEfin.toFinset \ S).image eval :=
          Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huS⟩, heval_eq u (hEdom huE)⟩
        exact hnotadj _ hmem hadj
      · intro huS
        have hmem : P.toFun ⟨u, hEdom huE⟩ ∈ S.image eval :=
          Finset.mem_image.mpr ⟨u, huS, heval_eq u (hEdom huE)⟩
        exact hadjS _ hmem
    let gFun : {S : Finset (FinOrdinalWord α P.Alpha) // S ∈ hEfin.toFinset.powerset} →
        FinOrdinalWord α P.Alpha := fun S => Classical.choose (hex_g S)
    have hg_spec : ∀ S, gFun S ∈ M ∧ ∃ hg : gFun S ∈ P.domAut.language α,
        ∀ u (hu : u ∈ hEfin.toFinset),
          G.Adj (P.toFun ⟨gFun S, hg⟩) (P.toFun ⟨u, hEdom (hEfin.mem_toFinset.mp hu)⟩) ↔ u ∈ S.1 :=
      fun S => Classical.choose_spec (hex_g S)
    have hg_dom : ∀ S, gFun S ∈ P.domAut.language α := fun S => (hg_spec S).2.1
    have hg_fun_inj : ∀ S₁ S₂,
        P.toFun ⟨gFun S₁, hg_dom S₁⟩ = P.toFun ⟨gFun S₂, hg_dom S₂⟩ → S₁ = S₂ := by
      intro S₁ S₂ hEq
      apply Subtype.ext; ext u
      by_cases hu : u ∈ hEfin.toFinset
      · rw [← (hg_spec S₁).2.2 u hu, ← (hg_spec S₂).2.2 u hu, hEq]
      · have h1 : u ∉ S₁.1 := fun h => hu (Finset.mem_powerset.mp S₁.2 h)
        have h2 : u ∉ S₂.1 := fun h => hu (Finset.mem_powerset.mp S₂.2 h)
        exact iff_of_false h1 h2
    have hg_inj : Function.Injective gFun := fun S₁ S₂ h =>
      hg_fun_inj S₁ S₂ (by
        have h' : (⟨gFun S₁, hg_dom S₁⟩ : P.domAut.language α) = ⟨gFun S₂, hg_dom S₂⟩ :=
          Subtype.ext h
        rw [h'])
    let F : Set (FinOrdinalWord α P.Alpha) := Set.range gFun
    have hF_mem : F ∈ Fam := by
      refine ⟨by rintro _ ⟨S, rfl⟩; exact hg_dom S, ?_⟩
      rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ hEq
      rw [hg_fun_inj S₁ S₂ hEq]
    have hF_sub : F ⊆ M := by rintro _ ⟨S, rfl⟩; exact (hg_spec S).1
    have hF_enc : F.encard = (2 ^ n : ℕ∞) := by
      rw [show F = gFun '' Set.univ from (Set.image_univ).symm,
        hg_inj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_coe, Finset.card_powerset, hEcard]
      norm_cast
    rw [restrictCard_eq]
    exact hF_enc.symm.trans_le
      (le_iSup_of_le F (le_iSup_of_le hF_mem (le_iSup_of_le hF_sub le_rfl)))
  obtain ⟨n, hn5, k, hgr_eq, hk_le⟩ :=
    ordinalAutomatic_growthRate_bound Φ Fam hFam_large (c := 2) (by norm_num) 5
  have h2n_le_k : 2 ^ n ≤ k := Nat.cast_le.mp (by rw [← hgr_eq]; exact hlb n)
  have hk_le_sq : k ≤ n ^ 2 := by
    have h1 : (k : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      calc (k : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := hk_le
        _ = (n : ℝ) ^ (2 : ℕ) := Real.rpow_two (n : ℝ)
        _ = ((n ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast h1
  exact not_lt_of_ge (h2n_le_k.trans hk_le_sq) (sq_lt_two_pow hn5)

/-- **Section 5.1 Theorem (`main.tex:1096-1109`)**: for **every** ordinal `α`, the Rado / random
graph `TauCeti.radoGraph` is not `(α)`-automatic. -/
theorem radoGraph_not_alphaAutomatic (α : Ordinal.{u}) :
    ¬ IsAlphaAutomaticGraph α TauCeti.radoGraph :=
  hasExtensionProperty_not_alphaAutomatic α TauCeti.hasExtensionProperty_radoGraph

/-! ### Section 5.1 Remark: The Random Partial Order (`main.tex:1110-1114`) -/

/-- Single binary relation symbol `≤` for partially ordered sets. -/
inductive PosetRel : ℕ → Type
  | le : PosetRel 2

/-- The finite relational language `{≤}` for partially ordered sets. -/
@[expose] def posetRelLanguage : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, PosetRel⟩

instance : posetRelLanguage.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The canonical `posetRelLanguage`-structure on any partial order `(P, ≤)`. -/
@[instance_reducible]
def posetRelStructure (P : Type m) [PartialOrder P] : posetRelLanguage.Structure P where
  funMap f := Empty.elim f
  RelMap
    | .le, v => v 0 ≤ v 1

theorem posetRelStructure_relMap_le {P : Type m} [PartialOrder P] (v : Fin 2 → P) :
    (posetRelStructure P).RelMap PosetRel.le v ↔ v 0 ≤ v 1 := by rfl

/-- Predicate stating that a partial order `(P, ≤)` is `(α)`-automatic. -/
def IsAlphaAutomaticPoset (α : Ordinal.{u}) (P : Type m) [PartialOrder P] : Prop :=
  let _ := posetRelStructure P
  IsAlphaAutomatic α posetRelLanguage P

theorem isAlphaAutomaticPoset_iff {α : Ordinal.{u}} {P : Type m} [PartialOrder P] :
    IsAlphaAutomaticPoset α P ↔
      let _ := posetRelStructure P
      Nonempty (AlphaAutomaticPresentation α posetRelLanguage P) := by
  let _ := posetRelStructure P
  unfold IsAlphaAutomaticPoset
  exact isAlphaAutomatic_iff

/-- The Fraïssé extension property characterizing the countable random partial order: for every
triple of finite subsets `(L, U, I)` such that `L < U`, `I ≰ L`, and `U ≰ I`, there exists `x`
strictly above `L`, strictly below `U`, and incomparable with `I`. -/
def HasPosetExtensionProperty (P : Type m) [PartialOrder P] : Prop :=
  ∀ L U I : Finset P,
    (∀ a ∈ L, ∀ c ∈ U, a < c) →
    (∀ a ∈ L, ∀ b ∈ I, ¬ b ≤ a) →
    (∀ b ∈ I, ∀ c ∈ U, ¬ c ≤ b) →
    ∃ x : P, (∀ a ∈ L, a < x) ∧ (∀ c ∈ U, x < c) ∧ (∀ b ∈ I, ¬ x ≤ b ∧ ¬ b ≤ x)

/-- Target lower/upper finite sets decoded from stage `n` via binary bitmasks. -/
private def randPosetL (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun a => (Nat.unpair (Nat.unpair n).1).1.testBit a)

private def randPosetU (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun c => (Nat.unpair (Nat.unpair n).1).2.testBit c)

/-- Stage-by-stage finite partial order `randPosetRel n` on `Fin n` implementing a one-point
Fraïssé amalgamation step at each `n : ℕ`. -/
private def randPosetRel : (n : ℕ) → Fin n → Fin n → Prop
  | 0, x, _ => Fin.elim0 x
  | n + 1, x, y =>
    let ok : Prop :=
      ∀ a ∈ randPosetL n, ∀ c ∈ randPosetU n,
        ∃ (han : a < n) (hcn : c < n),
          randPosetRel n ⟨a, han⟩ ⟨c, hcn⟩ ∧ a ≠ c
    if hx : x.1 < n then
      if hy : y.1 < n then randPosetRel n ⟨x.1, hx⟩ ⟨y.1, hy⟩
      else ok ∧ ∃ a ∈ randPosetL n, ∃ ha : a < n, randPosetRel n ⟨x.1, hx⟩ ⟨a, ha⟩
    else
      if hy : y.1 < n then ok ∧ ∃ c ∈ randPosetU n, ∃ hc : c < n, randPosetRel n ⟨c, hc⟩ ⟨y.1, hy⟩
      else True

private theorem randPosetRel_po (n : ℕ) :
    (∀ x, randPosetRel n x x) ∧
    (∀ x y z, randPosetRel n x y → randPosetRel n y z → randPosetRel n x z) ∧
    (∀ x y, randPosetRel n x y → randPosetRel n y x → x = y) := by
  induction n with
  | zero => exact ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  | succ n ih =>
    obtain ⟨hrefl, htrans, hanti⟩ := ih
    refine ⟨fun x => ?_, fun x y z hxy hyz => ?_, fun x y hxy hyx => ?_⟩
    · unfold randPosetRel
      split_ifs with hx
      · exact hrefl ⟨x.1, hx⟩
      · trivial
    · unfold randPosetRel at hxy hyz ⊢
      by_cases hx : x.1 < n <;> by_cases hy : y.1 < n <;> by_cases hz : z.1 < n
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        exact htrans _ _ _ hxy hyz
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        obtain ⟨hok, a, ha, han, hya⟩ := hyz
        exact ⟨hok, a, ha, han, htrans _ _ _ hxy hya⟩
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        obtain ⟨hok, a, ha, han, hxa⟩ := hxy
        obtain ⟨_, c, hc, hcn, hcz⟩ := hyz
        obtain ⟨han', hcn', hac, _⟩ := hok a ha c hc
        exact htrans _ _ _ (htrans _ _ _ hxa hac) hcz
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        exact hxy
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        obtain ⟨hok, c, hc, hcn, hcy⟩ := hxy
        exact ⟨hok, c, hc, hcn, htrans _ _ _ hcy hyz⟩
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
        exact hyz
      · simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
    · unfold randPosetRel at hxy hyx
      by_cases hx : x.1 < n <;> by_cases hy : y.1 < n
      · simp only [hx, hy, ↓reduceDIte] at hxy hyx
        have hEq := hanti ⟨x.1, hx⟩ ⟨y.1, hy⟩ hxy hyx
        exact Fin.ext (congrArg (Fin.val (n := n)) hEq)
      · exfalso
        simp only [hx, hy, ↓reduceDIte] at hxy hyx
        obtain ⟨hok, a, ha, han, hxa⟩ := hxy
        obtain ⟨_, c, hc, hcn, hcx⟩ := hyx
        obtain ⟨han', hcn', hac, hne⟩ := hok a ha c hc
        exact hne (congrArg Fin.val (hanti _ _ hac (htrans _ _ _ hcx hxa)))
      · exfalso
        simp only [hx, hy, ↓reduceDIte] at hxy hyx
        obtain ⟨hok, c, hc, hcn, hcy⟩ := hxy
        obtain ⟨_, a, ha, han, hya⟩ := hyx
        obtain ⟨han', hcn', hac, hne⟩ := hok a ha c hc
        exact hne (congrArg Fin.val (hanti _ _ hac (htrans _ _ _ hcy hya)))
      · exact Fin.ext (by omega)

private theorem randPosetRel_compat {m n : ℕ} (hmn : m ≤ n) (x y : ℕ) (hx : x < m) (hy : y < m) :
    randPosetRel n ⟨x, hx.trans_le hmn⟩ ⟨y, hy.trans_le hmn⟩ ↔ randPosetRel m ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h1 : randPosetRel (k + 1) ⟨x, hx.trans_le (hk.trans (Nat.le_succ k))⟩
        ⟨y, hy.trans_le (hk.trans (Nat.le_succ k))⟩ ↔
        randPosetRel k ⟨x, hx.trans_le hk⟩ ⟨y, hy.trans_le hk⟩ := by
      conv_lhs => unfold randPosetRel
      simp only [hx.trans_le hk, hy.trans_le hk, ↓reduceDIte]
    exact h1.trans ih

/-- Non-vacuity witness: there exists a concrete partial order on `ℕ` satisfying
`HasPosetExtensionProperty` (constructed by a one-point Fraïssé step at each `n : ℕ`). -/
theorem exists_randomPoset_on_nat :
    ∃ inst : PartialOrder ℕ, @HasPosetExtensionProperty ℕ inst := by
  classical
  let leNat : ℕ → ℕ → Prop := fun x y =>
    randPosetRel (max x y + 1) ⟨x, Nat.lt_succ_of_le (le_max_left x y)⟩
      ⟨y, Nat.lt_succ_of_le (le_max_right x y)⟩
  have hle_at : ∀ {n x y : ℕ} (hx : x < n) (hy : y < n),
      leNat x y ↔ randPosetRel n ⟨x, hx⟩ ⟨y, hy⟩ := fun {n x y} hx hy =>
    (randPosetRel_compat (Nat.succ_le_of_lt (max_lt hx hy)) x y
      (Nat.lt_succ_of_le (le_max_left x y)) (Nat.lt_succ_of_le (le_max_right x y))).symm
  let inst : PartialOrder ℕ :=
    { le := leNat
      lt := fun x y => leNat x y ∧ ¬ leNat y x
      le_refl := fun x => (randPosetRel_po _).1 _
      le_trans := fun x y z hxy hyz => by
        let N := max (max x y) z + 1
        have hx : x < N := by omega
        have hy : y < N := by omega
        have hz : z < N := by omega
        exact (hle_at hx hz).mpr
          ((randPosetRel_po N).2.1 _ _ _ ((hle_at hx hy).mp hxy) ((hle_at hy hz).mp hyz))
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun x y hxy hyx => by
        let N := max x y + 1
        have hx : x < N := by omega
        have hy : y < N := by omega
        exact congrArg Fin.val
          ((randPosetRel_po N).2.2 _ _ ((hle_at hx hy).mp hxy) ((hle_at hy hx).mp hyx)) }
  refine ⟨inst, fun L U I hLU hLI hIU => ?_⟩
  let cL : ℕ := ∑ a ∈ L, 2 ^ a
  let cU : ℕ := ∑ c ∈ U, 2 ^ c
  let k := Nat.pair cL cU
  let B := (L ∪ U ∪ I).sup id + 1
  let n := Nat.pair k B
  have hBn : B ≤ n := Nat.right_le_pair k B
  have hL_lt : ∀ a ∈ L, a < n := fun a ha =>
    (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_left I (Finset.mem_union_left U ha)))).trans_le hBn
  have hU_lt : ∀ c ∈ U, c < n := fun c hc =>
    (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_left I (Finset.mem_union_right L hc)))).trans_le hBn
  have hI_lt : ∀ b ∈ I, b < n := fun b hb =>
    (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_right (L ∪ U) hb))).trans_le hBn
  have hbitL : ∀ j : ℕ, cL.testBit j = true ↔ j ∈ L := fun j => by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  have hbitU : ∀ j : ℕ, cU.testBit j = true ↔ j ∈ U := fun j => by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  have hL_eq : randPosetL n = L := by
    ext a
    simp only [randPosetL, Finset.mem_filter, Finset.mem_range, n, k, Nat.unpair_pair, hbitL]
    exact ⟨fun h => h.2, fun ha => ⟨hL_lt a ha, ha⟩⟩
  have hU_eq : randPosetU n = U := by
    ext c
    simp only [randPosetU, Finset.mem_filter, Finset.mem_range, n, k, Nat.unpair_pair, hbitU]
    exact ⟨fun h => h.2, fun hc => ⟨hU_lt c hc, hc⟩⟩
  have hok : ∀ a ∈ randPosetL n, ∀ c ∈ randPosetU n,
      ∃ (han : a < n) (hcn : c < n), randPosetRel n ⟨a, han⟩ ⟨c, hcn⟩ ∧ a ≠ c := by
    rw [hL_eq, hU_eq]
    intro a ha c hc
    have hlt : leNat a c ∧ ¬ leNat c a := hLU a ha c hc
    refine ⟨hL_lt a ha, hU_lt c hc, (hle_at (hL_lt a ha) (hU_lt c hc)).mp hlt.1, ?_⟩
    rintro rfl; exact hlt.2 hlt.1
  refine ⟨n, ?_, ?_, ?_⟩
  · intro a ha
    have han := hL_lt a ha
    have hle : leNat a n := by
      rw [hle_at (han.trans (Nat.lt_succ_self n)) (Nat.lt_succ_self n)]
      unfold randPosetRel
      simp only [han, lt_irrefl, ↓reduceDIte]
      exact ⟨hok, a, hL_eq.symm ▸ ha, han, (randPosetRel_po n).1 _⟩
    exact ⟨hle, fun hna => han.ne (inst.le_antisymm a n hle hna)⟩
  · intro c hc
    have hcn := hU_lt c hc
    have hle : leNat n c := by
      rw [hle_at (Nat.lt_succ_self n) (hcn.trans (Nat.lt_succ_self n))]
      unfold randPosetRel
      simp only [hcn, lt_irrefl, ↓reduceDIte]
      exact ⟨hok, c, hU_eq.symm ▸ hc, hcn, (randPosetRel_po n).1 _⟩
    exact ⟨hle, fun hcn_le => hcn.ne' (inst.le_antisymm n c hle hcn_le)⟩
  · intro b hb
    have hbn := hI_lt b hb
    constructor
    · intro hnb
      change leNat n b at hnb
      rw [hle_at (Nat.lt_succ_self n) (hbn.trans (Nat.lt_succ_self n))] at hnb
      unfold randPosetRel at hnb
      simp only [hbn, lt_irrefl, ↓reduceDIte] at hnb
      obtain ⟨_, c, hc, hcn, hcb⟩ := hnb
      rw [hU_eq] at hc
      exact hIU b hb c hc ((hle_at hcn hbn).mpr hcb)
    · intro hbn_le
      change leNat b n at hbn_le
      rw [hle_at (hbn.trans (Nat.lt_succ_self n)) (Nat.lt_succ_self n)] at hbn_le
      unfold randPosetRel at hbn_le
      simp only [hbn, lt_irrefl, ↓reduceDIte] at hbn_le
      obtain ⟨_, a, ha, han, hba⟩ := hbn_le
      rw [hL_eq] at ha
      exact hLI a ha b hb ((hle_at hbn han).mpr hba)

private theorem exists_antichain_card_of_hasPosetExtensionProperty {P : Type m} [PartialOrder P]
    (hP : HasPosetExtensionProperty P) (n : ℕ) :
    ∃ s : Finset P, s.card = n ∧ IsAntichain (· ≤ ·) (s : Set P) := by
  classical
  induction n with
  | zero => exact ⟨∅, Finset.card_empty, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, hanti⟩ := ih
    obtain ⟨x, _, _, hinc⟩ := hP ∅ ∅ s (by simp) (by simp) (by simp)
    have hxs : x ∉ s := fun hx => (hinc x hx).1 le_rfl
    refine ⟨insert x s, by rw [Finset.card_insert_of_notMem hxs, hs], ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | has <;>
      rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact absurd rfl hab
    · exact (hinc b hbs).1
    · exact (hinc a has).2
    · exact hanti has hbs hab

/-- **Section 5.1 Remark (`main.tex:1110-1114`)**: for **every** ordinal `α`, no partial order with
the extension property (in particular the countable random partial order) is `(α)`-automatic. -/
theorem randomPoset_not_alphaAutomatic (α : Ordinal.{u}) {P : Type m} [PartialOrder P]
    (hP : HasPosetExtensionProperty P) :
    ¬ IsAlphaAutomaticPoset α P := by
  classical
  rw [isAlphaAutomaticPoset_iff]
  rintro ⟨Pr⟩
  let _ := posetRelStructure P
  let domRelAut : OrdinalAutomaton Pr.QDom (Fin 1 → Pr.Alpha) :=
    mapAlphabetAutomaton (fun a => a 0) Pr.domAut
  have hdomRel : domRelAut.rel α = {ws : Fin 1 → FinOrdinalWord α Pr.Alpha |
      ws 0 ∈ Pr.domAut.language α} := by
    ext ws
    rw [domRelAut.mem_rel_iff, domRelAut.mem_language_iff, mem_ofPred_eq,
      Pr.domAut.mem_language_iff, mapAlphabetAutomaton_accepts_iff]
    have hfun : (fun β => (FinOrdinalWord.convolve ws).toFun β 0) = (ws 0).toFun := by
      funext β; exact FinOrdinalWord.convolve_apply ws β 0
    rw [hfun]
  let geAut : OrdinalAutomaton (Pr.QRel PosetRel.le) (Fin 2 → Pr.Alpha) :=
    reindexAutomaton ![1, 0] (Pr.relAut PosetRel.le)
  let Q := Pr.QDom ⊕ Pr.QRel PosetRel.le
  have _ : Finite Pr.QDom := @Finite.of_fintype _ Pr.instFintypeQDom
  have _ : Finite (Pr.QRel PosetRel.le) :=
    @Finite.of_fintype _ (Pr.instFintypeQRel PosetRel.le)
  have _ : Finite Q := inferInstanceAs (Finite (Pr.QDom ⊕ Pr.QRel PosetRel.le))
  have _ : Finite Pr.Alpha := @Finite.of_fintype _ Pr.instFintypeAlpha
  let Φ : AutomatonRelFamily Q Pr.Alpha Bool :=
    { paramArity := fun b => if b then 1 else 0
      aut := fun b => match b with
        | false => liftStateAutomaton ⟨Sum.inl, Sum.inl_injective⟩ domRelAut
        | true => liftStateAutomaton ⟨Sum.inr, Sum.inr_injective⟩ geAut }
  let Fam : Set (Set (FinOrdinalWord α Pr.Alpha)) :=
    {E | ∃ hE : E ⊆ Pr.domAut.language α,
      (∀ w₁ (h₁ : w₁ ∈ E) w₂ (h₂ : w₂ ∈ E),
        Pr.toFun ⟨w₁, hE h₁⟩ = Pr.toFun ⟨w₂, hE h₂⟩ → w₁ = w₂) ∧
      ∀ w₁ (h₁ : w₁ ∈ E) w₂ (h₂ : w₂ ∈ E), w₁ ≠ w₂ →
        ¬ Pr.toFun ⟨w₁, hE h₁⟩ ≤ Pr.toFun ⟨w₂, hE h₂⟩}
  have hFam_large : ∀ N : ℕ, ∃ E ∈ Fam, E.Finite ∧ N < E.ncard := by
    intro N
    obtain ⟨s, hs, hanti⟩ := exists_antichain_card_of_hasPosetExtensionProperty hP (N + 1)
    let lift : P → FinOrdinalWord α Pr.Alpha := fun v => (Classical.choose (Pr.surjective v)).1
    have hlift_dom : ∀ v : P, lift v ∈ Pr.domAut.language α := fun v =>
      (Classical.choose (Pr.surjective v)).2
    have hlift_fun : ∀ v : P, Pr.toFun ⟨lift v, hlift_dom v⟩ = v := fun v =>
      Classical.choose_spec (Pr.surjective v)
    have hlift_inj : Function.Injective lift := by
      intro v₁ v₂ h
      have h1 : (⟨lift v₁, hlift_dom v₁⟩ : Pr.domAut.language α) = ⟨lift v₂, hlift_dom v₂⟩ :=
        Subtype.ext h
      rw [← hlift_fun v₁, ← hlift_fun v₂, h1]
    refine ⟨lift '' (s : Set P), ?_, s.finite_toSet.image lift, ?_⟩
    · refine ⟨by rintro _ ⟨v, _, rfl⟩; exact hlift_dom v, ?_, ?_⟩
      · rintro _ ⟨v₁, _, rfl⟩ _ ⟨v₂, _, rfl⟩ hEq
        rw [hlift_fun v₁, hlift_fun v₂] at hEq; rw [hEq]
      · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hne
        rw [hlift_fun v₁, hlift_fun v₂]
        exact hanti hv₁ hv₂ (fun h => hne (congrArg lift h))
    · rw [Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset, hs]
      exact Nat.lt_succ_self N
  have hlb : ∀ n : ℕ, (n.choose (n / 2) : ℕ∞) ≤ growthRate (Φ.toRelSpecs α) Fam n := by
    intro n
    rw [growthRate_eq]
    simp only [le_iInf_iff]
    intro E hEFam hEenc
    obtain ⟨hEdom, hEinj, hEanti⟩ := hEFam
    obtain ⟨hEfin, hEcard⟩ := finite_and_toFinset_card_of_encard_eq hEenc
    rw [growthRateOn_eq]
    simp only [le_iInf_iff]
    intro M hMmax
    obtain ⟨_, hMcov⟩ := isMaximalFree_iff.mp hMmax
    have hPne : Nonempty P := by
      obtain ⟨s1, hs1, _⟩ := exists_antichain_card_of_hasPosetExtensionProperty hP 1
      obtain ⟨v0, _⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
      exact ⟨v0⟩
    let eval : FinOrdinalWord α Pr.Alpha → P := fun w =>
      if h : w ∈ Pr.domAut.language α then Pr.toFun ⟨w, h⟩ else Classical.arbitrary P
    have heval_eq : ∀ w (hw : w ∈ Pr.domAut.language α), eval w = Pr.toFun ⟨w, hw⟩ := fun w hw => by
      simp [eval, hw]
    let mid := hEfin.toFinset.powersetCard (n / 2)
    have hex_g : ∀ S : {S : Finset (FinOrdinalWord α Pr.Alpha) // S ∈ mid},
        ∃ g ∈ M, ∃ hg : g ∈ Pr.domAut.language α,
          ∀ u (hu : u ∈ hEfin.toFinset),
            Pr.toFun ⟨u, hEdom (hEfin.mem_toFinset.mp hu)⟩ ≤ Pr.toFun ⟨g, hg⟩ ↔ u ∈ S.1 := by
      rintro ⟨S, hS⟩
      have hSE : S ⊆ hEfin.toFinset := (Finset.mem_powersetCard.mp hS).1
      have hLI : ∀ a ∈ S.image eval, ∀ b ∈ (hEfin.toFinset \ S).image eval, ¬ b ≤ a := by
        intro a ha b hb
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hb
        have hu₁E : u₁ ∈ E := hEfin.mem_toFinset.mp (hSE hu₁)
        have hu₂E : u₂ ∈ E := hEfin.mem_toFinset.mp (Finset.mem_sdiff.mp hu₂).1
        rw [heval_eq u₁ (hEdom hu₁E), heval_eq u₂ (hEdom hu₂E)]
        have hne : u₂ ≠ u₁ := fun h => (Finset.mem_sdiff.mp hu₂).2 (h ▸ hu₁)
        exact hEanti u₂ hu₂E u₁ hu₁E hne
      obtain ⟨z, hgtS, _, hincRest⟩ :=
        hP (S.image eval) ∅ ((hEfin.toFinset \ S).image eval) (by simp) hLI (by simp)
      obtain ⟨⟨wS, hwSdom⟩, hwSfun⟩ := Pr.surjective z
      obtain ⟨g, hgM, hsim⟩ := hMcov wS
      have hgdom : g ∈ Pr.domAut.language α := by
        have h := (Indistinguishable_toRelSpecs_iff Φ _ _ _).mp hsim false Fin.elim0
          (fun j => Fin.elim0 j)
        dsimp only [Φ] at h
        rw [liftStateAutomaton_rel, hdomRel] at h
        change wS ∈ Pr.domAut.language α ↔ g ∈ Pr.domAut.language α at h
        exact h.mp hwSdom
      refine ⟨g, hgM, hgdom, fun u hu => ?_⟩
      have huE : u ∈ E := hEfin.mem_toFinset.mp hu
      have h := (Indistinguishable_toRelSpecs_iff Φ _ _ _).mp hsim true (fun _ => u) (fun _ => huE)
      dsimp only [Φ] at h
      rw [liftStateAutomaton_rel, reindexAutomaton_rel] at h
      simp only [mem_ofPred_eq] at h
      let v_w : Fin 2 → Pr.domAut.language α :=
        Fin.cons ⟨u, hEdom huE⟩ (fun _ : Fin 1 => ⟨wS, hwSdom⟩)
      let v_g : Fin 2 → Pr.domAut.language α :=
        Fin.cons ⟨u, hEdom huE⟩ (fun _ : Fin 1 => ⟨g, hgdom⟩)
      have hvec_w : Fin.cons wS (fun _ : Fin 1 => u) ∘ ![1, 0] = fun i : Fin 2 => (v_w i).1 := by
        funext i; fin_cases i <;> rfl
      have hvec_g : Fin.cons g (fun _ : Fin 1 => u) ∘ ![1, 0] = fun i : Fin 2 => (v_g i).1 := by
        funext i; fin_cases i <;> rfl
      have hrel_w : Fin.cons wS (fun _ : Fin 1 => u) ∘ ![1, 0] ∈ (Pr.relAut PosetRel.le).rel α ↔
          Pr.toFun ⟨u, hEdom huE⟩ ≤ z := by
        rw [hvec_w, ← Pr.rel_iff PosetRel.le v_w]
        change Pr.toFun ⟨u, hEdom huE⟩ ≤ Pr.toFun ⟨wS, hwSdom⟩ ↔ _
        rw [hwSfun]
      have hrel_g : Fin.cons g (fun _ : Fin 1 => u) ∘ ![1, 0] ∈ (Pr.relAut PosetRel.le).rel α ↔
          Pr.toFun ⟨u, hEdom huE⟩ ≤ Pr.toFun ⟨g, hgdom⟩ := by
        rw [hvec_g, ← Pr.rel_iff PosetRel.le v_g]
        rfl
      have hle_iff : Pr.toFun ⟨u, hEdom huE⟩ ≤ Pr.toFun ⟨g, hgdom⟩ ↔
          Pr.toFun ⟨u, hEdom huE⟩ ≤ z :=
        hrel_g.symm.trans (h.symm.trans hrel_w)
      rw [hle_iff]
      constructor
      · intro hle
        by_contra huS
        have hmem : Pr.toFun ⟨u, hEdom huE⟩ ∈ (hEfin.toFinset \ S).image eval :=
          Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huS⟩, heval_eq u (hEdom huE)⟩
        exact (hincRest _ hmem).2 hle
      · intro huS
        have hmem : Pr.toFun ⟨u, hEdom huE⟩ ∈ S.image eval :=
          Finset.mem_image.mpr ⟨u, huS, heval_eq u (hEdom huE)⟩
        exact (hgtS _ hmem).le
    let gFun : {S : Finset (FinOrdinalWord α Pr.Alpha) // S ∈ mid} →
        FinOrdinalWord α Pr.Alpha := fun S => Classical.choose (hex_g S)
    have hg_spec : ∀ S, gFun S ∈ M ∧ ∃ hg : gFun S ∈ Pr.domAut.language α,
        ∀ u (hu : u ∈ hEfin.toFinset),
          Pr.toFun ⟨u, hEdom (hEfin.mem_toFinset.mp hu)⟩ ≤ Pr.toFun ⟨gFun S, hg⟩ ↔ u ∈ S.1 :=
      fun S => Classical.choose_spec (hex_g S)
    have hg_dom : ∀ S, gFun S ∈ Pr.domAut.language α := fun S => (hg_spec S).2.1
    have hg_incomp : ∀ S₁ S₂, S₁ ≠ S₂ →
        ¬ Pr.toFun ⟨gFun S₁, hg_dom S₁⟩ ≤ Pr.toFun ⟨gFun S₂, hg_dom S₂⟩ := by
      intro S₁ S₂ hne hle
      have hcard1 : S₁.1.card = n / 2 := (Finset.mem_powersetCard.mp S₁.2).2
      have hcard2 : S₂.1.card = n / 2 := (Finset.mem_powersetCard.mp S₂.2).2
      have hnot_sub : ¬ S₁.1 ⊆ S₂.1 := fun hsub =>
        hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)))
      obtain ⟨u, hu1, hu2⟩ := Finset.not_subset.mp hnot_sub
      have huE : u ∈ hEfin.toFinset := (Finset.mem_powersetCard.mp S₁.2).1 hu1
      have h1 : Pr.toFun ⟨u, hEdom (hEfin.mem_toFinset.mp huE)⟩ ≤ Pr.toFun ⟨gFun S₁, hg_dom S₁⟩ :=
        ((hg_spec S₁).2.2 u huE).mpr hu1
      exact hu2 (((hg_spec S₂).2.2 u huE).mp (h1.trans hle))
    have hg_fun_inj : ∀ S₁ S₂,
        Pr.toFun ⟨gFun S₁, hg_dom S₁⟩ = Pr.toFun ⟨gFun S₂, hg_dom S₂⟩ → S₁ = S₂ := by
      intro S₁ S₂ hEq
      by_contra hne
      exact hg_incomp S₁ S₂ hne hEq.le
    have hg_inj : Function.Injective gFun := fun S₁ S₂ h =>
      hg_fun_inj S₁ S₂ (by
        have h' : (⟨gFun S₁, hg_dom S₁⟩ : Pr.domAut.language α) = ⟨gFun S₂, hg_dom S₂⟩ :=
          Subtype.ext h
        rw [h'])
    let F : Set (FinOrdinalWord α Pr.Alpha) := Set.range gFun
    have hF_mem : F ∈ Fam := by
      refine ⟨by rintro _ ⟨S, rfl⟩; exact hg_dom S, ?_, ?_⟩
      · rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ hEq; rw [hg_fun_inj S₁ S₂ hEq]
      · rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ hne
        exact hg_incomp S₁ S₂ (fun h => hne (congrArg gFun h))
    have hF_sub : F ⊆ M := by rintro _ ⟨S, rfl⟩; exact (hg_spec S).1
    have hF_enc : F.encard = (n.choose (n / 2) : ℕ∞) := by
      rw [show F = gFun '' Set.univ from (Set.image_univ).symm,
        hg_inj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_coe, Finset.card_powersetCard, hEcard]
    rw [restrictCard_eq]
    exact hF_enc.symm.trans_le
      (le_iSup_of_le F (le_iSup_of_le hF_mem (le_iSup_of_le hF_sub le_rfl)))
  obtain ⟨n, hn11, k, hgr_eq, hk_le⟩ :=
    ordinalAutomatic_growthRate_bound Φ Fam hFam_large (c := 2) (by norm_num) 11
  have hch_le_k : n.choose (n / 2) ≤ k := Nat.cast_le.mp (by rw [← hgr_eq]; exact hlb n)
  have hk_le_sq : k ≤ n ^ 2 := by
    have h1 : (k : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      calc (k : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := hk_le
        _ = (n : ℝ) ^ (2 : ℕ) := Real.rpow_two (n : ℝ)
        _ = ((n ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast h1
  have h2n_le : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
    rw [← Nat.sum_range_choose n]
    calc ∑ m ∈ Finset.range (n + 1), n.choose m
        ≤ ∑ _ ∈ Finset.range (n + 1), n.choose (n / 2) :=
          Finset.sum_le_sum fun m _ => Nat.choose_le_middle m n
      _ = (n + 1) * n.choose (n / 2) := by simp
  have hcontra : 2 ^ n ≤ (n + 1) * n ^ 2 :=
    h2n_le.trans (Nat.mul_le_mul_left (n + 1) (hch_le_k.trans hk_le_sq))
  exact not_lt_of_ge hcontra (succ_mul_sq_lt_two_pow hn11)

end

end Papers.arxiv_1410_5197
