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

public import Papers.arxiv_1410_5197.Closure
public import Papers.arxiv_1410_5197.GrowthRate
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card

/-!
# Applications (Part 2): Integral Domains, Infinite Fields, and the Reals

Formalizes Section 5.2 (`main.tex:1116-1253`), proving that for every ordinal `α < ω₁ + ω^ω`,
there is no `(α)`-automatic infinite integral domain, no `(α)`-automatic infinite field, and in
particular `(ℝ, +, ·, 0, 1)` is not `(α)`-automatic.

## Main results

- `integralDomain_affine_inj_finite_counterexample` and `exists_affine_injOn_of_infinite_domain`:
  Case-1 counterexample (`ZMod 2`) and sharp repaired Lemma (`main.tex:1138-1144`).
- `integralDomain_support_growth_finite_counterexample` and
  `infinite_alphaAutomatic_domain_support_growth`: Case-1 counterexample (`ZMod 2`) and sharp
  repaired Proposition (`main.tex:1147-1163`).
- `no_alphaAutomatic_infinite_integralDomain`, `no_alphaAutomatic_infinite_field`, and
  `reals_not_alphaAutomatic`: Corollary (`main.tex:1227-1253`).
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v w m

public section

private theorem ord_eq_zero_of_lt_one {ξ : Ordinal.{u}} (hξ : ξ < 1) : ξ = 0 := by
  have h : ξ ≤ 0 := Order.lt_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hξ)
  exact le_antisymm h zero_le

/-! ### Section 5.2 Lemma (`main.tex:1138-1144`) -/

/-- **Case-1 counterexample to literal Section 5.2 Lemma (`main.tex:1138-1144`)**:
without `[Infinite D]`, the integral domain `ZMod 2` with `E = Finset.univ` admits no `d` making
`(a, b) ↦ a * d + b` injective on `E × E`. -/
theorem integralDomain_affine_inj_finite_counterexample :
    ∀ d : ZMod 2, ∃ a₁ ∈ (Finset.univ : Finset (ZMod 2)),
      ∃ a₂ ∈ (Finset.univ : Finset (ZMod 2)),
      ∃ b₁ ∈ (Finset.univ : Finset (ZMod 2)),
      ∃ b₂ ∈ (Finset.univ : Finset (ZMod 2)),
        a₁ * d + b₁ = a₂ * d + b₂ ∧ ¬ (a₁ = a₂ ∧ b₁ = b₂) := by
  intro d
  fin_cases d
  · refine ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, 0, Finset.mem_univ _, 0, Finset.mem_univ _,
      by decide, by decide⟩
  · refine ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, 1, Finset.mem_univ _, 0, Finset.mem_univ _,
      by decide, by decide⟩

/-- **Repaired Section 5.2 Lemma (`main.tex:1138-1144`, cf. Khoussainov et al. 2007 Thm. 3.10)**:
for every **infinite** integral domain `D` and every finite subset `E ⊆ D`, there exists `d ∈ D`
such that `(a, b) ↦ a * d + b` is injective on `E × E`. -/
theorem exists_affine_injOn_of_infinite_domain {D : Type m} [CommRing D] [IsDomain D] [Infinite D]
    (E : Finset D) :
    ∃ d : D, ∀ a₁ ∈ E, ∀ a₂ ∈ E, ∀ b₁ ∈ E, ∀ b₂ ∈ E,
      a₁ * d + b₁ = a₂ * d + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  let quad : Finset (((D × D) × D) × D) :=
    (((E ×ˢ E) ×ˢ E) ×ˢ E).filter (fun t => t.1.1.1 ≠ t.1.1.2)
  have hsol_fin : ∀ t ∈ quad, {d : D | t.1.1.1 * d + t.1.2 = t.1.1.2 * d + t.2}.Finite := by
    intro t ht
    have hne : t.1.1.1 ≠ t.1.1.2 := (Finset.mem_filter.mp ht).2
    refine Set.Subsingleton.finite ?_
    intro d₁ hd₁ d₂ hd₂
    have hsub : (t.1.1.1 - t.1.1.2) * (d₁ - d₂) = 0 := by
      have h1 : t.1.1.1 * d₁ + t.1.2 = t.1.1.2 * d₁ + t.2 := hd₁
      have h2 : t.1.1.1 * d₂ + t.1.2 = t.1.1.2 * d₂ + t.2 := hd₂
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hsub with ha | hd
    · exact absurd (sub_eq_zero.mp ha) hne
    · exact sub_eq_zero.mp hd
  let bad : Set D :=
    ⋃ (t : ((D × D) × D) × D) (_ : t ∈ (quad : Set (((D × D) × D) × D))),
      {d : D | t.1.1.1 * d + t.1.2 = t.1.1.2 * d + t.2}
  have hbad_fin : bad.Finite := quad.finite_toSet.biUnion (fun t ht => hsol_fin t ht)
  obtain ⟨d, hd⟩ := hbad_fin.exists_notMem
  refine ⟨d, fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq => ?_⟩
  by_cases ha : a₁ = a₂
  · subst ha
    exact ⟨rfl, add_left_cancel heq⟩
  · exfalso
    apply hd
    refine Set.mem_biUnion (x := (((a₁, a₂), b₁), b₂)) ?_ heq
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mk_mem_product (Finset.mk_mem_product (Finset.mk_mem_product ha₁ ha₂) hb₁) hb₂, ha⟩)

/-! ### Section 5.2 Proposition (`main.tex:1147-1219`) -/

/-- **Case-1 counterexample to literal Section 5.2 Proposition (`main.tex:1147-1163`)** (also an
unconditional non-degenerate witness of an injective `(1)`-automatic ring presentation):
the finite integral domain `ZMod 2` admits an injective `(1)`-automatic presentation `P`, yet for
every `m : ℕ` and `X = {0}`, `|D_X|^2 = 4 > 2 ≥ |{d ∈ D | supp(d) ⊆ U_m(X, 1)}|`. -/
theorem integralDomain_support_growth_finite_counterexample :
    let _ := ringRelStructure (ZMod 2)
    ∃ P : AlphaAutomaticPresentation (1 : Ordinal.{0}) ringRelLanguage (ZMod 2),
      P.IsInjective ∧
      ∀ m : ℕ,
        let X : Finset Ordinal.{0} := {0}
        {d ∈ P.domAut.language (1 : Ordinal.{0}) |
          (d.supp : Set Ordinal.{0}) ⊆ ordNbhdSet m (X : Set Ordinal.{0}) (1 : Ordinal.{0})}.ncard
          <
        ({d ∈ P.domAut.language (1 : Ordinal.{0}) |
          (d.supp : Set Ordinal.{0}) ⊆ (X : Set Ordinal.{0})}.ncard) ^ 2 := by
  classical
  let _ := ringRelStructure (ZMod 2)
  let mkLen1 {k : ℕ} (pred : (Fin k → ZMod 2) → Prop) :
      OrdinalAutomaton Bool (Fin k → ZMod 2) :=
    { init := {false}
      accept := {true}
      step := fun q a q' => q = false ∧ q' = true ∧ pred a
      limStep := fun _ _ => False }
  have hmkLen1_rel : ∀ {k : ℕ} (pred : (Fin k → ZMod 2) → Prop)
      (ws : Fin k → FinOrdinalWord (1 : Ordinal.{0}) (ZMod 2)),
      ws ∈ (mkLen1 pred).rel (1 : Ordinal.{0}) ↔
        pred (fun i => (ws i).toFun ⟨0, mem_Iio.mpr zero_lt_one⟩) := by
    intro k pred ws
    rw [(mkLen1 pred).mem_rel_iff, (mkLen1 pred).mem_language_iff]
    constructor
    · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
      obtain ⟨r, hr, _, _⟩ := (mkLen1 pred).hasRun_iff.mp hrun
      obtain ⟨hs, _⟩ := (mkLen1 pred).isRun_iff.mp hr
      have hst := (hs 0 zero_lt_one).2.2
      have hconv : (FinOrdinalWord.convolve ws).toFun ⟨0, mem_Iio.mpr zero_lt_one⟩ =
          fun i => (ws i).toFun ⟨0, mem_Iio.mpr zero_lt_one⟩ := by
        funext i; exact FinOrdinalWord.convolve_apply ws _ i
      rwa [hconv] at hst
    · intro hpred
      let run : Iic (1 : Ordinal.{0}) → Bool := fun t => if t.1 = 0 then false else true
      refine ⟨false, rfl, true, rfl, (mkLen1 pred).hasRun_iff.mpr
        ⟨run, (mkLen1 pred).isRun_iff.mpr ⟨?_, ?_⟩, by simp [run], by simp [run]⟩⟩
      · intro β hβ
        have hβ0 : β = 0 := ord_eq_zero_of_lt_one hβ
        subst hβ0
        refine ⟨by simp [run], by simp [run], ?_⟩
        have hconv : (FinOrdinalWord.convolve ws).toFun ⟨0, mem_Iio.mpr zero_lt_one⟩ =
            fun i => (ws i).toFun ⟨0, mem_Iio.mpr zero_lt_one⟩ := by
          funext i; exact FinOrdinalWord.convolve_apply ws _ i
        rwa [hconv]
      · intro β hβ hlim
        have hβle : β ≤ 1 := hβ
        rcases eq_or_lt_of_le hβle with rfl | hlt
        · have h1 : (1 : Ordinal.{0}) = Order.succ (0 : Ordinal.{0}) := by
            rw [Order.succ_eq_add_one, zero_add]
          rw [h1] at hlim
          exact absurd hlim (Order.not_isSuccLimit_succ 0)
        · exact absurd (ord_eq_zero_of_lt_one hlt ▸ hlim) Order.not_isSuccLimit_bot
  let P : AlphaAutomaticPresentation (1 : Ordinal.{0}) ringRelLanguage (ZMod 2) :=
    { Alpha := ZMod 2
      QDom := Unit
      domAut := univAutomaton (ZMod 2)
      QEq := Unit
      eqAut := eqAutomaton (ZMod 2)
      QRel := fun _ => Bool
      relAut := fun R => match R with
        | .add => mkLen1 (fun v => v 0 + v 1 = v 2)
        | .mul => mkLen1 (fun v => v 0 * v 1 = v 2)
        | .zero => mkLen1 (fun v => v 0 = 0)
        | .one => mkLen1 (fun v => v 0 = 1)
      eq_equiv := by
        rw [eqAutomaton_rel]; exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      rel_congr := fun R u v huv => by
        rw [eqAutomaton_rel] at huv
        have heq : (fun i => (u i).1) = (fun i => (v i).1) := funext fun i => huv i
        rw [heq]
      toFun := fun w => w.1.toFun ⟨0, mem_Iio.mpr zero_lt_one⟩
      surjective := fun z => by
        let w : FinOrdinalWord (1 : Ordinal.{0}) (ZMod 2) :=
          { toFun := fun _ => z
            finite_support := (Set.finite_singleton (⟨0, mem_Iio.mpr zero_lt_one⟩ :
              Iio (1 : Ordinal.{0}))).subset (fun ⟨ξ, hξ⟩ _ =>
                Subtype.ext (ord_eq_zero_of_lt_one hξ)) }
        exact ⟨⟨w, by rw [univAutomaton_language]; trivial⟩, rfl⟩
      ker_iff := fun u v => by
        rw [eqAutomaton_rel]
        simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        constructor
        · intro hEq; ext ⟨ξ, hξ⟩
          have h0 : ξ = 0 := ord_eq_zero_of_lt_one hξ
          subst h0; exact hEq
        · intro hEq; rw [hEq]
      rel_iff := fun R u => by
        cases R
        · rw [ringRelStructure_relMap_add]
          exact (hmkLen1_rel (fun v => v 0 + v 1 = v 2) (fun i => (u i).1)).symm
        · rw [ringRelStructure_relMap_mul]
          exact (hmkLen1_rel (fun v => v 0 * v 1 = v 2) (fun i => (u i).1)).symm
        · rw [ringRelStructure_relMap_zero]
          exact (hmkLen1_rel (fun v => v 0 = 0) (fun i => (u i).1)).symm
        · rw [ringRelStructure_relMap_one]
          exact (hmkLen1_rel (fun v => v 0 = 1) (fun i => (u i).1)).symm }
  refine ⟨P, ?_, ?_⟩
  · rw [AlphaAutomaticPresentation.isInjective_iff]
    intro u v; rw [eqAutomaton_rel]
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  · intro m
    dsimp only
    let ev : FinOrdinalWord (1 : Ordinal.{0}) (ZMod 2) → ZMod 2 :=
      fun w => w.toFun ⟨0, mem_Iio.mpr zero_lt_one⟩
    have hev_inj : Function.Injective ev := fun w₁ w₂ h => by
      ext ⟨ξ, hξ⟩; have h0 : ξ = 0 := ord_eq_zero_of_lt_one hξ; subst h0; exact h
    have hdom_univ : P.domAut.language (1 : Ordinal.{0}) = Set.univ := univAutomaton_language _ _
    have hDX_eq : {d ∈ P.domAut.language (1 : Ordinal.{0}) |
        (d.supp : Set Ordinal.{0}) ⊆ (({0} : Finset Ordinal.{0}) : Set Ordinal.{0})} =
          Set.univ := by
      ext w
      simp only [hdom_univ, mem_ofPred_eq, Set.mem_univ, true_and, iff_true]
      intro ξ hξ
      have h0 : ξ = 0 := ord_eq_zero_of_lt_one (w.lt_of_mem_supp hξ)
      simp [h0]
    have hfin_words : Finite (FinOrdinalWord (1 : Ordinal.{0}) (ZMod 2)) :=
      Finite.of_injective ev hev_inj
    have hcard_univ : (Set.univ : Set (FinOrdinalWord (1 : Ordinal.{0}) (ZMod 2))).ncard = 2 := by
      have hsurj : Function.Surjective ev := fun z =>
        ⟨{ toFun := fun _ => z
           finite_support := (Set.finite_singleton (⟨0, mem_Iio.mpr zero_lt_one⟩ :
             Iio (1 : Ordinal.{0}))).subset (fun ⟨ξ, hξ⟩ _ =>
               Subtype.ext (ord_eq_zero_of_lt_one hξ)) }, rfl⟩
      let _ : Fintype (FinOrdinalWord (1 : Ordinal.{0}) (ZMod 2)) := Fintype.ofFinite _
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_of_bijective ⟨hev_inj, hsurj⟩,
        ZMod.card]
    have hle : {d ∈ P.domAut.language (1 : Ordinal.{0}) |
        (d.supp : Set Ordinal.{0}) ⊆
          ordNbhdSet m (({0} : Finset Ordinal.{0}) : Set Ordinal.{0})
            (1 : Ordinal.{0})}.ncard ≤ 2 := by
      calc {d ∈ P.domAut.language (1 : Ordinal.{0}) |
            (d.supp : Set Ordinal.{0}) ⊆
              ordNbhdSet m (({0} : Finset Ordinal.{0}) : Set Ordinal.{0})
                (1 : Ordinal.{0})}.ncard
          ≤ (Set.univ : Set (FinOrdinalWord (1 : Ordinal.{0}) (ZMod 2))).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        _ = 2 := hcard_univ
    rw [hDX_eq, hcard_univ]
    omega

/-- **Repaired Section 5.2 Proposition (`main.tex:1147-1219`)**:
for any ordinal `α < ω₁ + ω^ω`, any infinite integral domain `D`, and any injective
`(α)`-automatic presentation `P` of `(D, +, ·, 0, 1)`, there is a constant `m : ℕ` such that for
every finite `X ⊆ Iio α`,
`|{d ∈ L(A_D) | supp(d) ⊆ U_m(X, α)}| ≥ |{d ∈ L(A_D) | supp(d) ⊆ X}|^2`. -/
theorem infinite_alphaAutomatic_domain_support_growth {α : Ordinal.{u}} (hα : α < omegaPlus.{u})
    {D : Type m} [CommRing D] [IsDomain D] [Infinite D] :
    let _ := ringRelStructure D
    ∀ (P : AlphaAutomaticPresentation α ringRelLanguage D),
      P.IsInjective →
      ∃ m : ℕ, ∀ X : Finset Ordinal.{u}, (X : Set Ordinal.{u}) ⊆ Iio α →
        ({d ∈ P.domAut.language α |
            (d.supp : Set Ordinal.{u}) ⊆ (X : Set Ordinal.{u})}.ncard) ^ 2 ≤
          {d ∈ P.domAut.language α |
            (d.supp : Set Ordinal.{u}) ⊆ ordNbhdSet m (X : Set Ordinal.{u}) α}.ncard := by
  classical
  dsimp only
  let _ := ringRelStructure D
  intro P hPinj
  let _ : Fintype P.Alpha := P.instFintypeAlpha
  have _ : Finite P.Alpha := @Finite.of_fintype _ P.instFintypeAlpha
  have _ : Finite P.QDom := @Finite.of_fintype _ P.instFintypeQDom
  have _ : Finite (P.QRel RingRel.mul) := @Finite.of_fintype _ (P.instFintypeQRel RingRel.mul)
  have _ : Finite (P.QRel RingRel.add) := @Finite.of_fintype _ (P.instFintypeQRel RingRel.add)
  -- Step 1: Since `D` is infinite, `P.Alpha` contains a non-blank symbol `a₀ ≠ default`.
  have hex_nonblank : ∃ a₀ : P.Alpha, a₀ ≠ default := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton (FinOrdinalWord α P.Alpha) :=
      ⟨fun w₁ w₂ => by ext β; rw [hall (w₁.toFun β), hall (w₂.toFun β)]⟩
    have hsubD : Subsingleton D :=
      ⟨fun d₁ d₂ => by
        obtain ⟨u₁, rfl⟩ := P.surjective d₁
        obtain ⟨u₂, rfl⟩ := P.surjective d₂
        congr 1; exact Subtype.ext (Subsingleton.elim u₁.1 u₂.1)⟩
    exact not_finite D
  obtain ⟨a₀, ha₀_ne⟩ := hex_nonblank
  -- Step 2: Lift `P.domAut` to any coordinate `j : Fin r`.
  let liftDom : ∀ (r : ℕ), Fin r → OrdinalAutomaton P.QDom (Fin r → P.Alpha) :=
    fun r j => mapAlphabetAutomaton (fun a => a j) P.domAut
  have hliftDom : ∀ (r : ℕ) (j : Fin r),
      (liftDom r j).rel α =
        {ws : Fin r → FinOrdinalWord α P.Alpha | ws j ∈ P.domAut.language α} := by
    intro r j; ext ws
    rw [(liftDom r j).mem_rel_iff, (liftDom r j).mem_language_iff, mem_ofPred_eq,
      P.domAut.mem_language_iff, mapAlphabetAutomaton_accepts_iff]
    have hfun : (fun β => (FinOrdinalWord.convolve ws).toFun β j) = (ws j).toFun := by
      funext β; exact FinOrdinalWord.convolve_apply ws β j
    rw [hfun]
  -- Step 3: Build `A_aff` on `![a, x, b, c]` recognizing `a, x, b, c ∈ D ∧ a * x + b = c`.
  let A_mul := P.relAut RingRel.mul
  let A_add := P.relAut RingRel.add
  let A_aff5 :=
    interAutomaton (liftDom 5 0)
      (interAutomaton (reindexAutomaton ![1, 2, 0] A_mul) (reindexAutomaton ![0, 3, 4] A_add))
  let A_aff :=
    interAutomaton (projAutomaton A_aff5)
      (interAutomaton (liftDom 4 0)
        (interAutomaton (liftDom 4 1) (interAutomaton (liftDom 4 2) (liftDom 4 3))))
  have hA_aff : ∀ ws : Fin 4 → FinOrdinalWord α P.Alpha,
      ws ∈ A_aff.rel α ↔
        ∃ (ha : ws 0 ∈ P.domAut.language α) (hx : ws 1 ∈ P.domAut.language α)
          (hb : ws 2 ∈ P.domAut.language α) (hc : ws 3 ∈ P.domAut.language α),
          P.toFun ⟨ws 0, ha⟩ * P.toFun ⟨ws 1, hx⟩ + P.toFun ⟨ws 2, hb⟩ = P.toFun ⟨ws 3, hc⟩ := by
    intro ws
    simp only [A_aff, A_aff5, interAutomaton_rel, projAutomaton_rel, reindexAutomaton_rel,
      hliftDom, Set.mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t, htD, hmul, hadd⟩, ha, hx, hb, hc⟩
      refine ⟨ha, hx, hb, hc, ?_⟩
      have h1 : P.toFun ⟨ws 0, ha⟩ * P.toFun ⟨ws 1, hx⟩ = P.toFun ⟨t, htD⟩ := by
        have hv : Fin.cons t ws ∘ ![1, 2, 0] =
            fun i : Fin 3 => (![⟨ws 0, ha⟩, ⟨ws 1, hx⟩, ⟨t, htD⟩] i : P.domAut.language α).1 := by
          funext i; fin_cases i <;> rfl
        rw [hv] at hmul
        exact (ringRelStructure_relMap_mul _).mp
          ((P.rel_iff RingRel.mul ![⟨ws 0, ha⟩, ⟨ws 1, hx⟩, ⟨t, htD⟩]).mpr hmul)
      have h2 : P.toFun ⟨t, htD⟩ + P.toFun ⟨ws 2, hb⟩ = P.toFun ⟨ws 3, hc⟩ := by
        have hv : Fin.cons t ws ∘ ![0, 3, 4] =
            fun i : Fin 3 => (![⟨t, htD⟩, ⟨ws 2, hb⟩, ⟨ws 3, hc⟩] i : P.domAut.language α).1 := by
          funext i; fin_cases i <;> rfl
        rw [hv] at hadd
        exact (ringRelStructure_relMap_add _).mp
          ((P.rel_iff RingRel.add ![⟨t, htD⟩, ⟨ws 2, hb⟩, ⟨ws 3, hc⟩]).mpr hadd)
      rw [h1, h2]
    · rintro ⟨ha, hx, hb, hc, heq⟩
      obtain ⟨⟨t, htD⟩, ht_fun⟩ := P.surjective (P.toFun ⟨ws 0, ha⟩ * P.toFun ⟨ws 1, hx⟩)
      refine ⟨⟨t, htD, ?_, ?_⟩, ha, hx, hb, hc⟩
      · have hv : Fin.cons t ws ∘ ![1, 2, 0] =
            fun i : Fin 3 => (![⟨ws 0, ha⟩, ⟨ws 1, hx⟩, ⟨t, htD⟩] i : P.domAut.language α).1 := by
          funext i; fin_cases i <;> rfl
        rw [hv]
        exact (P.rel_iff RingRel.mul ![⟨ws 0, ha⟩, ⟨ws 1, hx⟩, ⟨t, htD⟩]).mp
          ((ringRelStructure_relMap_mul _).mpr ht_fun.symm)
      · have hv : Fin.cons t ws ∘ ![0, 3, 4] =
            fun i : Fin 3 => (![⟨t, htD⟩, ⟨ws 2, hb⟩, ⟨ws 3, hc⟩] i : P.domAut.language α).1 := by
          funext i; fin_cases i <;> rfl
        rw [hv]
        exact (P.rel_iff RingRel.add ![⟨t, htD⟩, ⟨ws 2, hb⟩, ⟨ws 3, hc⟩]).mp
          ((ringRelStructure_relMap_add _).mpr (by
            change P.toFun ⟨t, htD⟩ + P.toFun ⟨ws 2, hb⟩ = P.toFun ⟨ws 3, hc⟩
            rw [ht_fun, heq]))
  -- Step 4: Build `A_ψ`, `A_ψmin`, and `A_φ` using `WellOrder.lean` and `Closure.lean`.
  obtain ⟨A_sub, hA_sub⟩ := exists_suppSubset_automaton α P.Alpha
  obtain ⟨le, A_wo, hwo, hle_refl, hle_antisymm, _, hle_tot, hA_wo⟩ :=
    exists_wellOrder_automaton α P.Alpha
  obtain ⟨Q_neq, _, A_neq, hA_neq⟩ := exists_compl_rel_automaton hα (eqAutomaton P.Alpha)
  have hA_neq' : ∀ ws : Fin 2 → FinOrdinalWord α P.Alpha, ws ∈ A_neq.rel α ↔ ws 0 ≠ ws 1 := by
    intro ws; rw [hA_neq, Set.mem_compl_iff, eqAutomaton_rel, mem_ofPred_eq]
  have hA_sub' : ∀ ws : Fin 2 → FinOrdinalWord α P.Alpha,
      ws ∈ A_sub.rel α ↔ (ws 0).supp ⊆ (ws 1).supp := by
    intro ws; rw [hA_sub, mem_suppSubsetRel_iff]
  let A_bad7 :=
    interAutomaton
      (interAutomaton
        (interAutomaton (reindexAutomaton (![0, 6] : Fin 2 → Fin 7) A_sub)
          (reindexAutomaton (![1, 6] : Fin 2 → Fin 7) A_sub))
        (interAutomaton (reindexAutomaton (![2, 6] : Fin 2 → Fin 7) A_sub)
          (reindexAutomaton (![3, 6] : Fin 2 → Fin 7) A_sub)))
      (interAutomaton
        (interAutomaton (reindexAutomaton (![0, 5, 2, 4] : Fin 4 → Fin 7) A_aff)
          (reindexAutomaton (![1, 5, 3, 4] : Fin 4 → Fin 7) A_aff))
        (unionAutomaton (reindexAutomaton (![0, 1] : Fin 2 → Fin 7) A_neq)
          (reindexAutomaton (![2, 3] : Fin 2 → Fin 7) A_neq)))
  let A_bad2 :=
    projAutomaton (projAutomaton (projAutomaton (projAutomaton (projAutomaton A_bad7))))
  obtain ⟨Q_notBad, _, A_notBad, hA_notBad⟩ := exists_compl_rel_automaton hα A_bad2
  let A_ψ := interAutomaton (liftDom 2 0) A_notBad
  have hA_ψ : ∀ x p : FinOrdinalWord α P.Alpha,
      ![x, p] ∈ A_ψ.rel α ↔
        ∃ hx : x ∈ P.domAut.language α,
          ∀ a₁ (ha₁ : a₁ ∈ P.domAut.language α), a₁.supp ⊆ p.supp →
          ∀ a₂ (ha₂ : a₂ ∈ P.domAut.language α), a₂.supp ⊆ p.supp →
          ∀ b₁ (hb₁ : b₁ ∈ P.domAut.language α), b₁.supp ⊆ p.supp →
          ∀ b₂ (hb₂ : b₂ ∈ P.domAut.language α), b₂.supp ⊆ p.supp →
            P.toFun ⟨a₁, ha₁⟩ * P.toFun ⟨x, hx⟩ + P.toFun ⟨b₁, hb₁⟩ =
              P.toFun ⟨a₂, ha₂⟩ * P.toFun ⟨x, hx⟩ + P.toFun ⟨b₂, hb₂⟩ →
            a₁ = a₂ ∧ b₁ = b₂ := by
    intro x p
    have hbad2_iff : ![x, p] ∈ A_bad2.rel α ↔
        ∃ a₁ a₂ b₁ b₂ c : FinOrdinalWord α P.Alpha,
          a₁.supp ⊆ p.supp ∧ a₂.supp ⊆ p.supp ∧ b₁.supp ⊆ p.supp ∧ b₂.supp ⊆ p.supp ∧
          ![a₁, x, b₁, c] ∈ A_aff.rel α ∧ ![a₂, x, b₂, c] ∈ A_aff.rel α ∧
          (a₁ ≠ a₂ ∨ b₁ ≠ b₂) := by
      simp only [A_bad2, projAutomaton_rel, mem_ofPred_eq]
      constructor
      · rintro ⟨c, b₂, b₁, a₂, a₁, hmem⟩
        have hvec : Fin.cons a₁ (Fin.cons a₂ (Fin.cons b₁ (Fin.cons b₂ (Fin.cons c ![x, p])))) =
            ![a₁, a₂, b₁, b₂, c, x, p] := by
          funext i; fin_cases i <;> rfl
        rw [hvec] at hmem
        simp only [A_bad7, interAutomaton_rel, unionAutomaton_rel, reindexAutomaton_rel,
          Set.mem_inter_iff, Set.mem_union, mem_ofPred_eq, hA_sub', hA_neq'] at hmem
        rcases hmem with ⟨⟨⟨hs1, hs2⟩, ⟨hs3, hs4⟩⟩, ⟨⟨hf1, hf2⟩, hne⟩⟩
        have hv1 : (![a₁, a₂, b₁, b₂, c, x, p] ∘ ![0, 5, 2, 4]) = ![a₁, x, b₁, c] := by
          funext i; fin_cases i <;> rfl
        have hv2 : (![a₁, a₂, b₁, b₂, c, x, p] ∘ ![1, 5, 3, 4]) = ![a₂, x, b₂, c] := by
          funext i; fin_cases i <;> rfl
        rw [hv1] at hf1; rw [hv2] at hf2
        exact ⟨a₁, a₂, b₁, b₂, c, hs1, hs2, hs3, hs4, hf1, hf2, hne⟩
      · rintro ⟨a₁, a₂, b₁, b₂, c, hs1, hs2, hs3, hs4, hf1, hf2, hne⟩
        refine ⟨c, b₂, b₁, a₂, a₁, ?_⟩
        have hvec : Fin.cons a₁ (Fin.cons a₂ (Fin.cons b₁ (Fin.cons b₂ (Fin.cons c ![x, p])))) =
            ![a₁, a₂, b₁, b₂, c, x, p] := by
          funext i; fin_cases i <;> rfl
        rw [hvec]
        simp only [A_bad7, interAutomaton_rel, unionAutomaton_rel, reindexAutomaton_rel,
          Set.mem_inter_iff, Set.mem_union, mem_ofPred_eq, hA_sub', hA_neq']
        have hv1 : (![a₁, a₂, b₁, b₂, c, x, p] ∘ ![0, 5, 2, 4]) = ![a₁, x, b₁, c] := by
          funext i; fin_cases i <;> rfl
        have hv2 : (![a₁, a₂, b₁, b₂, c, x, p] ∘ ![1, 5, 3, 4]) = ![a₂, x, b₂, c] := by
          funext i; fin_cases i <;> rfl
        rw [hv1, hv2]
        exact ⟨⟨⟨hs1, hs2⟩, ⟨hs3, hs4⟩⟩, ⟨⟨hf1, hf2⟩, hne⟩⟩
    rw [interAutomaton_rel, Set.mem_inter_iff, hliftDom, mem_ofPred_eq, hA_notBad,
      Set.mem_compl_iff, hbad2_iff]
    constructor
    · rintro ⟨hx, hnot⟩
      refine ⟨hx, fun a₁ ha₁ hs1 a₂ ha₂ hs2 b₁ hb₁ hs3 b₂ hb₂ hs4 heq => ?_⟩
      by_contra hne
      have hne' : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by tauto
      obtain ⟨⟨c, hc⟩, hcfun⟩ :=
        P.surjective (P.toFun ⟨a₁, ha₁⟩ * P.toFun ⟨x, hx⟩ + P.toFun ⟨b₁, hb₁⟩)
      apply hnot
      refine ⟨a₁, a₂, b₁, b₂, c, hs1, hs2, hs3, hs4, ?_, ?_, hne'⟩
      · exact (hA_aff ![a₁, x, b₁, c]).mpr ⟨ha₁, hx, hb₁, hc, hcfun.symm⟩
      · exact (hA_aff ![a₂, x, b₂, c]).mpr ⟨ha₂, hx, hb₂, hc, heq.symm.trans hcfun.symm⟩
    · rintro ⟨hx, hall⟩
      refine ⟨hx, ?_⟩
      rintro ⟨a₁, a₂, b₁, b₂, c, hs1, hs2, hs3, hs4, hf1, hf2, hne⟩
      obtain ⟨ha₁, _, hb₁, hc, h1⟩ := (hA_aff ![a₁, x, b₁, c]).mp hf1
      obtain ⟨ha₂, _, hb₂, _, h2⟩ := (hA_aff ![a₂, x, b₂, c]).mp hf2
      have hEq := hall a₁ ha₁ hs1 a₂ ha₂ hs2 b₁ hb₁ hs3 b₂ hb₂ hs4 (h1.trans h2.symm)
      rcases hne with h | h
      · exact h hEq.1
      · exact h hEq.2
  -- Build `A_ψmin` on `![x, p]`: `ψ(x, p) ∧ ¬ ∃ y, ψ(y, p) ∧ y ⊑ x ∧ y ≠ x`.
  let A_smaller3 :=
    interAutomaton (reindexAutomaton (![0, 2] : Fin 2 → Fin 3) A_ψ)
      (interAutomaton (reindexAutomaton (![0, 1] : Fin 2 → Fin 3) A_wo)
        (reindexAutomaton (![0, 1] : Fin 2 → Fin 3) A_neq))
  obtain ⟨Q_noSm, _, A_noSm, hA_noSm⟩ := exists_compl_rel_automaton hα (projAutomaton A_smaller3)
  let A_ψmin := interAutomaton A_ψ A_noSm
  have hA_ψmin : ∀ x p : FinOrdinalWord α P.Alpha,
      ![x, p] ∈ A_ψmin.rel α ↔
        ![x, p] ∈ A_ψ.rel α ∧ ∀ y : FinOrdinalWord α P.Alpha, ![y, p] ∈ A_ψ.rel α → le x y := by
    intro x p
    rw [interAutomaton_rel, Set.mem_inter_iff, hA_noSm, Set.mem_compl_iff, projAutomaton_rel]
    simp only [mem_ofPred_eq]
    have hsm : (∃ y, Fin.cons y ![x, p] ∈ A_smaller3.rel α) ↔
        ∃ y, ![y, p] ∈ A_ψ.rel α ∧ le y x ∧ y ≠ x := by
      constructor <;> rintro ⟨y, hy⟩ <;> refine ⟨y, ?_⟩
      · have hv : Fin.cons y ![x, p] = ![y, x, p] := by funext i; fin_cases i <;> rfl
        rw [hv] at hy
        simp only [A_smaller3, interAutomaton_rel, reindexAutomaton_rel, hA_wo, hA_neq',
          Set.mem_inter_iff, mem_ofPred_eq] at hy
        have hv1 : (![y, x, p] ∘ (![0, 2] : Fin 2 → Fin 3)) = ![y, p] := by
          funext i; fin_cases i <;> rfl
        rw [hv1] at hy; exact ⟨hy.1, hy.2.1, hy.2.2⟩
      · have hv : Fin.cons y ![x, p] = ![y, x, p] := by funext i; fin_cases i <;> rfl
        rw [hv]
        simp only [A_smaller3, interAutomaton_rel, reindexAutomaton_rel, hA_wo, hA_neq',
          Set.mem_inter_iff, mem_ofPred_eq]
        have hv1 : (![y, x, p] ∘ (![0, 2] : Fin 2 → Fin 3)) = ![y, p] := by
          funext i; fin_cases i <;> rfl
        rw [hv1]; exact ⟨hy.1, hy.2.1, hy.2.2⟩
    rw [hsm, not_exists]
    constructor
    · rintro ⟨hxp, hno⟩
      refine ⟨hxp, fun y hyp => ?_⟩
      by_cases hxy : y = x
      · rw [hxy]; exact hle_refl x
      · by_contra hnot
        exact hno y ⟨hyp, (hle_tot y x).resolve_right hnot, hxy⟩
    · rintro ⟨hxp, hmin⟩
      refine ⟨hxp, fun y ⟨hyp, hleyx, hne⟩ => ?_⟩
      exact hne (hle_antisymm y x hleyx (hmin y hyp))
  -- Build `A_φ` on `![c, p, a, b]` (target `c` in slot 0, parameters `(p, a, b)` in slots 1, 2, 3).
  let A_φ5 :=
    interAutomaton (reindexAutomaton (![0, 2] : Fin 2 → Fin 5) A_ψmin)
      (reindexAutomaton (![3, 0, 4, 1] : Fin 4 → Fin 5) A_aff)
  let A_φ :=
    interAutomaton (projAutomaton A_φ5)
      (interAutomaton (reindexAutomaton (![2, 1] : Fin 2 → Fin 4) A_sub)
        (reindexAutomaton (![3, 1] : Fin 2 → Fin 4) A_sub))
  have hA_φ : ∀ c p a b : FinOrdinalWord α P.Alpha,
      ![c, p, a, b] ∈ A_φ.rel α ↔
        a.supp ⊆ p.supp ∧ b.supp ⊆ p.supp ∧
        ∃ x : FinOrdinalWord α P.Alpha, ![x, p] ∈ A_ψmin.rel α ∧ ![a, x, b, c] ∈ A_aff.rel α := by
    intro c p a b
    simp only [A_φ, A_φ5, interAutomaton_rel, projAutomaton_rel, reindexAutomaton_rel,
      Set.mem_inter_iff, mem_ofPred_eq, hA_sub']
    have hcons : ∀ x : FinOrdinalWord α P.Alpha, Fin.cons x ![c, p, a, b] = ![x, c, p, a, b] := by
      intro x; funext i; fin_cases i <;> rfl
    have hv1 : ∀ x : FinOrdinalWord α P.Alpha, (![x, c, p, a, b] ∘ ![0, 2]) = ![x, p] := by
      intro x; funext i; fin_cases i <;> rfl
    have hv2 : ∀ x : FinOrdinalWord α P.Alpha,
        (![x, c, p, a, b] ∘ ![3, 0, 4, 1]) = ![a, x, b, c] := by
      intro x; funext i; fin_cases i <;> rfl
    constructor
    · rintro ⟨⟨x, h1, h2⟩, hsub1, hsub2⟩
      rw [hcons x, hv1 x] at h1; rw [hcons x, hv2 x] at h2
      exact ⟨hsub1, hsub2, x, h1, h2⟩
    · rintro ⟨hsub1, hsub2, x, h1, h2⟩
      refine ⟨⟨x, ?_, ?_⟩, hsub1, hsub2⟩
      · rw [hcons x, hv1 x]; exact h1
      · rw [hcons x, hv2 x]; exact h2
  -- Step 5: Apply `exists_indistinguishable_supp_subset_U` to the 1-automaton family `[A_φ]`!
  let _ : Fintype P.QDom := P.instFintypeQDom
  let _ : Fintype (P.QRel RingRel.mul) := P.instFintypeQRel RingRel.mul
  let _ : Fintype (P.QRel RingRel.add) := P.instFintypeQRel RingRel.add
  suffices hmain : ∀ {Qφ : Type} [Fintype Qφ] (Aφ : OrdinalAutomaton Qφ (Fin 4 → P.Alpha)),
      (∀ c p a b : FinOrdinalWord α P.Alpha,
        ![c, p, a, b] ∈ Aφ.rel α ↔
          a.supp ⊆ p.supp ∧ b.supp ⊆ p.supp ∧
          ∃ x : FinOrdinalWord α P.Alpha, ![x, p] ∈ A_ψmin.rel α ∧ ![a, x, b, c] ∈ A_aff.rel α) →
      ∃ m : ℕ, ∀ X : Finset Ordinal.{u}, (X : Set Ordinal.{u}) ⊆ Iio α →
        ({d ∈ P.domAut.language α |
            (d.supp : Set Ordinal.{u}) ⊆ (X : Set Ordinal.{u})}.ncard) ^ 2 ≤
          {d ∈ P.domAut.language α |
            (d.supp : Set Ordinal.{u}) ⊆ ordNbhdSet m (X : Set Ordinal.{u}) α}.ncard from
    hmain A_φ hA_φ
  intro Qφ _ Aφ hAφ
  let Φ : AutomatonRelFamily Qφ P.Alpha Unit :=
    { paramArity := fun _ => 3, aut := fun _ => Aφ }
  refine ⟨growthK Qφ Unit, fun X hXα => ?_⟩
  let p_X : FinOrdinalWord α P.Alpha :=
    { toFun := fun ξ => if ξ.1 ∈ X then a₀ else default
      finite_support := by
        refine (X.preimage Subtype.val Subtype.val_injective.injOn).finite_toSet.subset ?_
        intro ξ hξ
        simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_preimage] at hξ ⊢
        by_contra hnot; exact hξ (by simp [hnot]) }
  have hpX_supp : p_X.supp = X := by
    ext ξ; rw [FinOrdinalWord.mem_supp_iff]
    constructor
    · rintro ⟨_, hne⟩
      by_contra hnot; exact hne (by simp [p_X, hnot])
    · intro hξX
      refine ⟨hXα hξX, ?_⟩
      simpa [p_X, hξX] using ha₀_ne
  let DX : Set (FinOrdinalWord α P.Alpha) :=
    {d ∈ P.domAut.language α | (d.supp : Set Ordinal.{u}) ⊆ (X : Set Ordinal.{u})}
  have hDX_fin : DX.Finite :=
    (finite_words_supp_subset X.finite_toSet).subset (fun _ hd => hd.2)
  let evalD : FinOrdinalWord α P.Alpha → D := fun w =>
    if h : w ∈ P.domAut.language α then P.toFun ⟨w, h⟩ else 0
  let ED : Finset D := hDX_fin.toFinset.image evalD
  obtain ⟨d₀, hd₀⟩ := exists_affine_injOn_of_infinite_domain ED
  obtain ⟨⟨x₀, hx₀dom⟩, hx₀fun⟩ := P.surjective d₀
  have hx₀_ψ : ![x₀, p_X] ∈ A_ψ.rel α := by
    rw [hA_ψ]
    refine ⟨hx₀dom, fun a₁ ha₁ hs1 a₂ ha₂ hs2 b₁ hb₁ hs3 b₂ hb₂ hs4 heq => ?_⟩
    rw [hpX_supp] at hs1 hs2 hs3 hs4
    have hmem : ∀ w (hw : w ∈ P.domAut.language α), w.supp ⊆ X → P.toFun ⟨w, hw⟩ ∈ ED := by
      intro w hw hsub
      refine Finset.mem_image.mpr ⟨w, hDX_fin.mem_toFinset.mpr ⟨hw, hsub⟩, ?_⟩
      simp [evalD, hw]
    rw [hx₀fun] at heq
    have ⟨hEq1, hEq2⟩ := hd₀ _ (hmem a₁ ha₁ hs1) _ (hmem a₂ ha₂ hs2)
      _ (hmem b₁ hb₁ hs3) _ (hmem b₂ hb₂ hs4) heq
    have hinj : ∀ u v : P.domAut.language α, P.toFun u = P.toFun v → u.1 = v.1 := fun u v h => by
      have hker := (P.ker_iff u v).mp h
      exact congrArg Subtype.val ((AlphaAutomaticPresentation.isInjective_iff.mp hPinj u v).mp hker)
    exact ⟨hinj ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hEq1, hinj ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hEq2⟩
  let Sψ : Set (FinOrdinalWord α P.Alpha) := {x | ![x, p_X] ∈ A_ψ.rel α}
  have hSψ_ne : Sψ.Nonempty := ⟨x₀, hx₀_ψ⟩
  let xmin := hwo.wf.min Sψ hSψ_ne
  have hxmin_ψ : ![xmin, p_X] ∈ A_ψ.rel α := hwo.wf.min_mem Sψ hSψ_ne
  have hxmin_min : ![xmin, p_X] ∈ A_ψmin.rel α := by
    rw [hA_ψmin]
    refine ⟨hxmin_ψ, fun y hy => ?_⟩
    by_cases hyx : y = xmin
    · rw [hyx]; exact hle_refl xmin
    · by_contra hnot
      exact hwo.wf.not_lt_min Sψ hy ⟨(hle_tot y xmin).resolve_right hnot, hyx⟩
  have hxmin_uniq : ∀ x, ![x, p_X] ∈ A_ψmin.rel α → x = xmin := by
    intro x hx
    rw [hA_ψmin] at hx
    exact hle_antisymm x xmin (hx.2 xmin hxmin_ψ) ((hA_ψmin xmin p_X).mp hxmin_min |>.2 x hx.1)
  obtain ⟨hxmin_dom, hxmin_inj⟩ := (hA_ψ xmin p_X).mp hxmin_ψ
  let DU : Set (FinOrdinalWord α P.Alpha) :=
    {d ∈ P.domAut.language α |
      (d.supp : Set Ordinal.{u}) ⊆ ordNbhdSet (growthK Qφ Unit) (X : Set Ordinal.{u}) α}
  have hex_w : ∀ ab : DX × DX,
      ∃ w ∈ DU, ∃ hw : w ∈ P.domAut.language α,
        P.toFun ⟨w, hw⟩ =
          P.toFun ⟨ab.1.1, ab.1.2.1⟩ * P.toFun ⟨xmin, hxmin_dom⟩ + P.toFun ⟨ab.2.1, ab.2.2.1⟩ := by
    rintro ⟨⟨a, haD, haX⟩, ⟨b, hbD, hbX⟩⟩
    obtain ⟨⟨c, hcD⟩, hcfun⟩ :=
      P.surjective (P.toFun ⟨a, haD⟩ * P.toFun ⟨xmin, hxmin_dom⟩ + P.toFun ⟨b, hbD⟩)
    let Eparam : Finset (FinOrdinalWord α P.Alpha) := {p_X, a, b}
    obtain ⟨w, hwU, hsim⟩ := exists_indistinguishable_supp_subset_U Φ Eparam c
    have hEsupp : (wordSetSupp Eparam : Set Ordinal.{u}) ⊆ (X : Set Ordinal.{u}) := by
      intro ξ hξ
      obtain ⟨u, hu, hξu⟩ := mem_wordSetSupp_iff.mp hξ
      simp only [Eparam, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [hpX_supp] at hξu; exact hξu
      · exact haX hξu
      · exact hbX hξu
    have hwU' : (w.supp : Set Ordinal.{u}) ⊆ ordNbhdSet (growthK Qφ Unit) (X : Set Ordinal.{u}) α :=
      hwU.trans (ordNbhdSet_mono hEsupp α)
    have hc_φ : ![c, p_X, a, b] ∈ Aφ.rel α := by
      rw [hAφ]
      refine ⟨hpX_supp.symm ▸ haX, hpX_supp.symm ▸ hbX, xmin, hxmin_min, ?_⟩
      exact (hA_aff ![a, xmin, b, c]).mpr ⟨haD, hxmin_dom, hbD, hcD, hcfun.symm⟩
    have hw_φ : ![w, p_X, a, b] ∈ Aφ.rel α := by
      have h := (Indistinguishable_toRelSpecs_iff Φ _ _ _).mp hsim () ![p_X, a, b] (fun j => by
        fin_cases j
        · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      dsimp only [Φ] at h
      have hv1 : Fin.cons c ![p_X, a, b] = ![c, p_X, a, b] := by funext i; fin_cases i <;> rfl
      have hv2 : Fin.cons w ![p_X, a, b] = ![w, p_X, a, b] := by funext i; fin_cases i <;> rfl
      rw [hv1, hv2] at h
      exact h.mp hc_φ
    obtain ⟨_, _, x', hx'min, haff⟩ := (hAφ w p_X a b).mp hw_φ
    have hx'eq : x' = xmin := hxmin_uniq x' hx'min
    subst hx'eq
    obtain ⟨_, _, _, hwD, hwfun⟩ := (hA_aff ![a, xmin, b, w]).mp haff
    exact ⟨w, ⟨hwD, hwU'⟩, hwD, hwfun.symm⟩
  let f : DX × DX → FinOrdinalWord α P.Alpha := fun ab => Classical.choose (hex_w ab)
  have hf_spec : ∀ ab : DX × DX, f ab ∈ DU ∧ ∃ hw : f ab ∈ P.domAut.language α,
      P.toFun ⟨f ab, hw⟩ =
        P.toFun ⟨ab.1.1, ab.1.2.1⟩ * P.toFun ⟨xmin, hxmin_dom⟩ + P.toFun ⟨ab.2.1, ab.2.2.1⟩ :=
    fun ab => Classical.choose_spec (hex_w ab)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨a₁, ha₁D, ha₁X⟩, ⟨b₁, hb₁D, hb₁X⟩⟩ ⟨⟨a₂, ha₂D, ha₂X⟩, ⟨b₂, hb₂D, hb₂X⟩⟩ hEq
    obtain ⟨_, hw1, hfun1⟩ := hf_spec ⟨⟨a₁, ha₁D, ha₁X⟩, ⟨b₁, hb₁D, hb₁X⟩⟩
    obtain ⟨_, hw2, hfun2⟩ := hf_spec ⟨⟨a₂, ha₂D, ha₂X⟩, ⟨b₂, hb₂D, hb₂X⟩⟩
    have hfunEq : P.toFun ⟨f ⟨⟨a₁, ha₁D, ha₁X⟩, ⟨b₁, hb₁D, hb₁X⟩⟩, hw1⟩ =
        P.toFun ⟨f ⟨⟨a₂, ha₂D, ha₂X⟩, ⟨b₂, hb₂D, hb₂X⟩⟩, hw2⟩ := by
      congr 1; exact Subtype.ext hEq
    have haffEq :
        P.toFun ⟨a₁, ha₁D⟩ * P.toFun ⟨xmin, hxmin_dom⟩ + P.toFun ⟨b₁, hb₁D⟩ =
          P.toFun ⟨a₂, ha₂D⟩ * P.toFun ⟨xmin, hxmin_dom⟩ + P.toFun ⟨b₂, hb₂D⟩ :=
      hfun1.symm.trans (hfunEq.trans hfun2)
    have ⟨h1, h2⟩ := hxmin_inj a₁ ha₁D (hpX_supp.symm ▸ ha₁X) a₂ ha₂D (hpX_supp.symm ▸ ha₂X)
      b₁ hb₁D (hpX_supp.symm ▸ hb₁X) b₂ hb₂D (hpX_supp.symm ▸ hb₂X) haffEq
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hU_fin : (ordNbhdSet (growthK Qφ Unit) (X : Set Ordinal.{u}) α).Finite := by
    have h1 := ordNbhdIter_finite (growthK Qφ Unit) 1 X α
    rwa [ordNbhdIter_succ, ordNbhdIter_zero] at h1
  have hDU_fin : DU.Finite :=
    (finite_words_supp_subset hU_fin).subset (fun _ hd => hd.2)
  let _ : Fintype DX := Fintype.ofFinset hDX_fin.toFinset fun _ => hDX_fin.mem_toFinset
  let _ : Fintype DU := Fintype.ofFinset hDU_fin.toFinset fun _ => hDU_fin.mem_toFinset
  let f' : DX × DX → DU := fun ab => ⟨f ab, (hf_spec ab).1⟩
  have hf'_inj : Function.Injective f' := fun _ _ h => hf_inj (congrArg Subtype.val h)
  have hcard_le : Fintype.card (DX × DX) ≤ Fintype.card DU :=
    Fintype.card_le_of_injective f' hf'_inj
  have hDX_ncard : DX.ncard = Fintype.card DX := by
    rw [Set.ncard_eq_toFinset_card DX hDX_fin]
    exact (Fintype.card_ofFinset hDX_fin.toFinset fun _ => hDX_fin.mem_toFinset).symm
  have hDU_ncard : DU.ncard = Fintype.card DU := by
    rw [Set.ncard_eq_toFinset_card DU hDU_fin]
    exact (Fintype.card_ofFinset hDU_fin.toFinset fun _ => hDU_fin.mem_toFinset).symm
  rw [hDX_ncard, hDU_ncard, sq, ← Fintype.card_prod]
  exact hcard_le

/-! ### Section 5.2 Corollary (`main.tex:1227-1253`) -/

/-- **Section 5.2 Corollary (`main.tex:1227-1253`)**: for every ordinal `α < ω₁ + ω^ω`, there is
no `(α)`-automatic infinite integral domain. -/
theorem no_alphaAutomatic_infinite_integralDomain {α : Ordinal.{u}} (hα : α < omegaPlus.{u})
    (D : Type m) [CommRing D] [IsDomain D] [Infinite D] :
    ¬ IsAlphaAutomaticRing α D := by
  classical
  rw [isAlphaAutomaticRing_iff]
  rintro ⟨P₀⟩
  let _ := ringRelStructure D
  obtain ⟨P, hPinj⟩ := exists_injective_presentation hα P₀
  let _ : Fintype P.Alpha := Fintype.ofFinite P.Alpha
  obtain ⟨K, hgrowth⟩ := infinite_alphaAutomatic_domain_support_growth hα P hPinj
  obtain ⟨⟨w₀, hw₀D⟩, hw₀fun⟩ := P.surjective (0 : D)
  obtain ⟨⟨w₁, hw₁D⟩, hw₁fun⟩ := P.surjective (1 : D)
  have hw01 : w₀ ≠ w₁ := fun h => by
    have h' : (⟨w₀, hw₀D⟩ : P.domAut.language α) = ⟨w₁, hw₁D⟩ := Subtype.ext h
    have : (0 : D) = 1 := by rw [← hw₀fun, ← hw₁fun, h']
    exact zero_ne_one this
  let X₀ : Finset Ordinal.{u} := w₀.supp ∪ w₁.supp
  let Fset : ℕ → Set (FinOrdinalWord α P.Alpha) := fun i =>
    {d ∈ P.domAut.language α |
      (d.supp : Set Ordinal.{u}) ⊆ ordNbhdIter K i (X₀ : Set Ordinal.{u}) α}
  have hlb : ∀ i : ℕ, 2 ^ (2 ^ i) ≤ (Fset i).ncard := by
    intro i
    induction i with
    | zero =>
      have hw0_mem : w₀ ∈ Fset 0 := by
        refine ⟨hw₀D, fun ξ hξ => ?_⟩
        rw [ordNbhdIter_zero, Finset.mem_coe]
        exact Finset.mem_union_left _ hξ
      have hw1_mem : w₁ ∈ Fset 0 := by
        refine ⟨hw₁D, fun ξ hξ => ?_⟩
        rw [ordNbhdIter_zero, Finset.mem_coe]
        exact Finset.mem_union_right _ hξ
      have hfin0 : (Fset 0).Finite :=
        (finite_words_supp_subset (ordNbhdIter_finite K 0 X₀ α)).subset (fun _ hd => hd.2)
      have h2 : ({w₀, w₁} : Set (FinOrdinalWord α P.Alpha)).ncard = 2 :=
        Set.ncard_pair hw01
      calc 2 ^ (2 ^ 0) = 2 := by norm_num
        _ = ({w₀, w₁} : Set (FinOrdinalWord α P.Alpha)).ncard := h2.symm
        _ ≤ (Fset 0).ncard := Set.ncard_le_ncard (by
            rintro x (rfl | rfl)
            · exact hw0_mem
            · exact hw1_mem) hfin0
    | succ i ih =>
      have hUi_fin : (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).Finite :=
        ordNbhdIter_finite K i X₀ α
      have hUi_sub : (hUi_fin.toFinset : Set Ordinal.{u}) ⊆ Iio α := by
        intro ξ hξ
        have hmem : ξ ∈ ordNbhdIter K i (X₀ : Set Ordinal.{u}) α := hUi_fin.mem_toFinset.mp hξ
        cases i with
        | zero =>
          rw [ordNbhdIter_zero, Finset.mem_coe] at hmem
          rcases Finset.mem_union.mp hmem with h | h
          · exact w₀.lt_of_mem_supp h
          · exact w₁.lt_of_mem_supp h
        | succ j =>
          rw [ordNbhdIter_succ] at hmem
          exact (mem_ordNbhdSet_iff.mp hmem).2
      have hstep := hgrowth hUi_fin.toFinset hUi_sub
      rw [hUi_fin.coe_toFinset] at hstep
      have hsucc_eq :
          {d ∈ P.domAut.language α |
            (d.supp : Set Ordinal.{u}) ⊆
              ordNbhdSet K (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α) α} = Fset (i + 1) := by
        ext d; simp only [Fset, ordNbhdIter_succ]
      rw [hsucc_eq] at hstep
      calc 2 ^ (2 ^ (i + 1)) = (2 ^ (2 ^ i)) ^ 2 := by
            rw [← pow_mul, pow_succ, Nat.mul_comm]
        _ ≤ (Fset i).ncard ^ 2 := Nat.pow_le_pow_left ih 2
        _ ≤ (Fset (i + 1)).ncard := hstep
  set c₀ := ordMaxCoeffFinset K (insert α X₀)
  set d₀ := ordTruncCard K (insert α X₀)
  set a : ℕ := Fintype.card P.Alpha
  have ha_le : Fintype.card P.Alpha ≤ 2 ^ a := Nat.lt_two_pow_self.le
  set M : ℝ := (a : ℝ) * ((c₀ + K + 1 : ℕ) : ℝ) ^ (K + 1) * ((K + 1 : ℕ) : ℝ) * (d₀ : ℝ)
  obtain ⟨i, hi_dom⟩ := exists_poly_lt_pow (c := 2) (by norm_num) M (K + 2)
  have hU_ub : (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard ≤
      (c₀ + K + 1) ^ (K + 1) * (K + 1) * d₀ * (i + 1) ^ (K + 2) := by
    have h1 := card_ordNbhdIter_le K i X₀ α
    have hbase1 : c₀ + i * K + 1 ≤ (c₀ + K + 1) * (i + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have : i * K = K * i := Nat.mul_comm i K
      omega
    have hbase2 : i * K + 1 ≤ (K + 1) * (i + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      have : i * K = K * i := Nat.mul_comm i K
      omega
    calc (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard
        ≤ (c₀ + i * K + 1) ^ (K + 1) * (i * K + 1) * d₀ := h1
      _ ≤ ((c₀ + K + 1) * (i + 1)) ^ (K + 1) * ((K + 1) * (i + 1)) * d₀ :=
          Nat.mul_le_mul_right d₀ (Nat.mul_le_mul (Nat.pow_le_pow_left hbase1 _) hbase2)
      _ = (c₀ + K + 1) ^ (K + 1) * (K + 1) * d₀ * (i + 1) ^ (K + 2) := by
          rw [mul_pow, pow_succ]; ring
  set E_exp : ℕ := a * ((c₀ + K + 1) ^ (K + 1) * (K + 1) * d₀ * (i + 1) ^ (K + 2))
  have hF_ub : (Fset i).ncard ≤ 2 ^ E_exp := by
    calc (Fset i).ncard
        ≤ {w : FinOrdinalWord α P.Alpha |
            (w.supp : Set Ordinal.{u}) ⊆ ordNbhdIter K i (X₀ : Set Ordinal.{u}) α}.ncard :=
          Set.ncard_le_ncard (fun _ hd => hd.2)
            (finite_words_supp_subset (ordNbhdIter_finite K i X₀ α))
      _ ≤ (Fintype.card P.Alpha) ^ (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard :=
          ncard_words_supp_subset_le (ordNbhdIter_finite K i X₀ α)
      _ ≤ (2 ^ a) ^ (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard :=
          Nat.pow_le_pow_left ha_le _
      _ = 2 ^ (a * (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard) := (pow_mul 2 a _).symm
      _ ≤ 2 ^ E_exp := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left a hU_ub)
  have h2pow_le : 2 ^ i ≤ E_exp :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp ((hlb i).trans hF_ub)
  have hE_lt : (E_exp : ℝ) < (2 : ℝ) ^ i := by
    have hE_eq : (E_exp : ℝ) = M * ((i + 1 : ℕ) : ℝ) ^ (K + 2) := by
      dsimp only [E_exp, M]; push_cast; ring
    rw [hE_eq]; exact hi_dom
  have hE_lt_nat : E_exp < 2 ^ i := by
    have h1 : (E_exp : ℝ) < ((2 ^ i : ℕ) : ℝ) := by simpa using hE_lt
    exact_mod_cast h1
  omega

/-- **Section 5.2 Corollary (`main.tex:1227-1231`)**: for every ordinal `α < ω₁ + ω^ω`, there is
no `(α)`-automatic infinite field. -/
theorem no_alphaAutomatic_infinite_field {α : Ordinal.{u}} (hα : α < omegaPlus.{u})
    (K : Type m) [Field K] [Infinite K] :
    ¬ IsAlphaAutomaticRing α K :=
  no_alphaAutomatic_infinite_integralDomain hα K

/-- **Title Theorem (`main.tex:1227-1253`)**: for every ordinal `α < ω₁ + ω^ω`, the field of real
numbers `(ℝ, +, ·, 0, 1)` is not `(α)`-automatic. -/
theorem reals_not_alphaAutomatic {α : Ordinal.{u}} (hα : α < omegaPlus.{u}) :
    ¬ IsAlphaAutomaticRing α ℝ :=
  no_alphaAutomatic_infinite_field hα ℝ

end

end Papers.arxiv_1410_5197
