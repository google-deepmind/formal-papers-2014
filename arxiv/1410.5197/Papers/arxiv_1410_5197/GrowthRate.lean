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

public import Papers.arxiv_1410_5197.GrowthRateStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Growth Rate Bound for Finite-Word Ordinal-Automatic Relations

Formalizes Section 4.1 Theorem `thm:GrowthRageOrdinalAutomatic` (`main.tex:1044-1081`): for any
ordinal `α`, any finite family `Φ` of `(α)`-automatic relations over a finite alphabet `Γ`, any
family `Fam` containing finite sets of arbitrarily large cardinality, and any real `c > 1`, there
are infinitely many `n ∈ ℕ` such that `ν_Fam^Φ(n) ≤ n^c`.

Also includes the compiling Case-1 counterexample (`growthRate_literal_counterexample`) showing that
the literal statement in `main.tex:1044-1049` (assuming only `Fam` infinite with `∅ ∈ Fam`) fails
when `Fam` has bounded finite cardinalities.

## Main results

- `exists_poly_lt_pow`: elementary binomial domination `A · (i + 1)^d < c^i` for `c > 1`.
- `growthRate_literal_counterexample`: Case-1 counterexample for `F = {∅} ∪ {{w} | w ∈ Bool^{(ω)}}`.
- `ordinalAutomatic_growthRate_bound`: Theorem `thm:GrowthRageOrdinalAutomatic` (repaired).
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v w

public section

/-! ### Elementary Exponential vs. Polynomial Domination -/

/-- For every `c > 1`, `A : ℝ`, and `d : ℕ`, there exists `i : ℕ` with `A * (i + 1)^d < c^i`. -/
theorem exists_poly_lt_pow {c : ℝ} (hc : 1 < c) (A : ℝ) (d : ℕ) :
    ∃ i : ℕ, A * ((i + 1 : ℕ) : ℝ) ^ d < c ^ i := by
  set k := d + 1
  set δ : ℝ := c - 1
  have hδ : 0 < δ := sub_pos.mpr hc
  have hδk : 0 < δ ^ k := pow_pos hδ k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  set B : ℝ := max A 0 * ((2 * k + 1 : ℕ) : ℝ) ^ d * (Nat.factorial k : ℝ) / δ ^ k
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt B
  set m := m₀ + 1
  have hm1 : 1 ≤ m := Nat.succ_pos m₀
  have hm_gt : B < (m : ℝ) := hm₀.trans (by exact_mod_cast Nat.lt_succ_self m₀)
  set i := 2 * k * m
  have hki : k ≤ i := by
    have : 1 ≤ 2 * m := by omega
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * (2 * m) := Nat.mul_le_mul_left k this
      _ = 2 * k * m := by rw [Nat.mul_comm 2 k, Nat.mul_assoc]
  -- Step 1: `m^k ≤ i.descFactorial k = k! * i.choose k`.
  have hdesc : m ^ k ≤ i.descFactorial k := by
    suffices h : ∀ t ≤ k, m ^ t ≤ i.descFactorial t from h k le_rfl
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Nat.descFactorial_succ]
      refine Nat.mul_le_mul ?_ (ih (Nat.le_of_succ_le ht))
      have h1 : t < k := ht
      have h2 : k * m ≤ 2 * k * m - t := by
        have hkm : k ≤ k * m := Nat.le_mul_of_pos_right k hm1
        have : 2 * k * m = k * m + k * m := by
          rw [Nat.two_mul, Nat.add_mul]
        omega
      exact (Nat.le_mul_of_pos_left m (Nat.succ_pos d)).trans h2
  have hchoose_real : (m : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * (i.choose k : ℝ) := by
    have hnat : m ^ k ≤ Nat.factorial k * i.choose k := by
      rwa [← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast hnat
  -- Step 2: `δ^k * i.choose k ≤ c^i` by the binomial theorem.
  have hbinom : δ ^ k * (i.choose k : ℝ) ≤ c ^ i := by
    have hceq : c = δ + 1 := by simp [δ]
    rw [hceq, add_pow]
    have hmem : k ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hki)
    have hterm := Finset.single_le_sum
      (f := fun j => δ ^ j * (1 : ℝ) ^ (i - j) * (i.choose j : ℝ))
      (fun j _ => by positivity) hmem
    simpa [one_pow, mul_one] using hterm
  -- Step 3: combine with `i + 1 ≤ (2 * k + 1) * m`.
  have hi_le : ((i + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * (m : ℝ) := by
    have hnat : i + 1 ≤ (2 * k + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact_mod_cast hnat
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos (by exact_mod_cast hm1) d
  have hmul : max A 0 * ((2 * k + 1 : ℕ) : ℝ) ^ d * (Nat.factorial k : ℝ) <
      δ ^ k * (m : ℝ) := (div_lt_iff₀ hδk).mp hm_gt |>.trans_eq (mul_comm _ _)
  have h1 : A * ((i + 1 : ℕ) : ℝ) ^ d * (Nat.factorial k : ℝ) <
      (Nat.factorial k : ℝ) * c ^ i := by
    calc A * ((i + 1 : ℕ) : ℝ) ^ d * (Nat.factorial k : ℝ)
        ≤ max A 0 * ((i + 1 : ℕ) : ℝ) ^ d * (Nat.factorial k : ℝ) := by
          gcongr; exact le_max_left A 0
      _ ≤ max A 0 * (((2 * k + 1 : ℕ) : ℝ) * (m : ℝ)) ^ d * (Nat.factorial k : ℝ) := by
          gcongr
      _ = (max A 0 * ((2 * k + 1 : ℕ) : ℝ) ^ d * (Nat.factorial k : ℝ)) * (m : ℝ) ^ d := by
          rw [mul_pow]; ring
      _ < (δ ^ k * (m : ℝ)) * (m : ℝ) ^ d := by gcongr
      _ = δ ^ k * (m : ℝ) ^ k := by dsimp only [k]; ring
      _ ≤ δ ^ k * ((Nat.factorial k : ℝ) * (i.choose k : ℝ)) := by gcongr
      _ = (Nat.factorial k : ℝ) * (δ ^ k * (i.choose k : ℝ)) := by ring
      _ ≤ (Nat.factorial k : ℝ) * c ^ i := by gcongr
  refine ⟨i, ?_⟩
  have h2 : A * ((i + 1 : ℕ) : ℝ) ^ d * (Nat.factorial k : ℝ) <
      c ^ i * (Nat.factorial k : ℝ) := by rw [mul_comm (c ^ i)]; exact h1
  exact lt_of_mul_lt_mul_right h2 hfac_pos.le

/-! ### Case-1 Counterexample to Literal `thm:GrowthRageOrdinalAutomatic` (`main.tex:1044-1049`) -/

/-- **Case-1 counterexample to literal `thm:GrowthRageOrdinalAutomatic` (`main.tex:1044-1049`)**:
the family `F = {∅} ∪ {{w} | w ∈ Bool^{(ω)}}` is infinite and contains `∅`, yet has no member of
cardinality `n ≥ 2`, so `ν_F^Φ(n) = ∞` for every `n ≥ 2` (violating `ν_F^Φ(n) ≤ n^c` for
infinitely many `n`). -/
theorem growthRate_literal_counterexample :
    let Φ : AutomatonRelFamily Unit Bool Empty :=
      { paramArity := Empty.elim, aut := fun i => Empty.elim i }
    let Fam : Set (Set (FinOrdinalWord Ordinal.omega0.{u} Bool)) :=
      insert ∅ (Set.range fun w : FinOrdinalWord Ordinal.omega0.{u} Bool => ({w} : Set _))
    Fam.Infinite ∧
    ∅ ∈ Fam ∧
    ∀ n : ℕ, 2 ≤ n →
      growthRate (Φ.toRelSpecs Ordinal.omega0.{u}) Fam n = ⊤ := by
  dsimp only
  refine ⟨?_, Set.mem_insert _ _, ?_⟩
  · -- Show `FinOrdinalWord ω Bool` is infinite via singleton-support indicator words `n ↦ χ_n`.
    let ind : ℕ → FinOrdinalWord Ordinal.omega0.{u} Bool := fun n =>
      { toFun := fun ξ => decide (ξ.1 = (n : Ordinal.{u}))
        finite_support := by
          refine (Set.finite_singleton (⟨(n : Ordinal.{u}),
            mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩ : Iio Ordinal.omega0.{u})).subset ?_
          intro ξ hξ
          simp only [mem_ofPred_eq, Set.mem_singleton_iff] at hξ ⊢
          ext; by_contra hne; exact hξ (by simp [hne]) }
    have hind_inj : Function.Injective ind := by
      intro n₁ n₂ h
      have h1 := congrFun (congrArg FinOrdinalWord.toFun h)
        ⟨(n₁ : Ordinal.{u}), mem_Iio.mpr (Ordinal.natCast_lt_omega0 n₁)⟩
      simp only [ind, decide_true] at h1
      have heq : (n₁ : Ordinal.{u}) = (n₂ : Ordinal.{u}) :=
        of_decide_eq_true h1.symm
      exact Nat.cast_injective heq
    have hinf_range : (Set.range fun w : FinOrdinalWord Ordinal.omega0.{u} Bool =>
        ({w} : Set _)).Infinite := by
      apply (Set.infinite_range_of_injective (Set.singleton_injective.comp hind_inj)).mono
      rintro _ ⟨n, rfl⟩
      exact ⟨ind n, rfl⟩
    exact hinf_range.mono (Set.subset_insert _ _)
  · intro n hn
    rw [growthRate_eq]
    refine le_antisymm le_top ?_
    simp only [le_iInf_iff]
    intro E hE hcard
    rcases Set.mem_insert_iff.mp hE with rfl | ⟨w, rfl⟩
    · simp only [Set.encard_empty] at hcard
      have h0 : (0 : ℕ) = n := Nat.cast_injective hcard
      omega
    · simp only [Set.encard_singleton] at hcard
      have h1 : (1 : ℕ) = n := Nat.cast_injective hcard
      omega

/-! ### Repaired Theorem `thm:GrowthRageOrdinalAutomatic` (`main.tex:1044-1081`) -/

/-- **Repaired Theorem `thm:GrowthRageOrdinalAutomatic` (`main.tex:1044-1081`)**:
for every ordinal `α`, finite automaton relation family `Φ` over a finite alphabet `Γ`, family
`Fam` of sets of `(α)`-words containing finite sets of arbitrarily large cardinality, and every
real `c > 1`, there exist infinitely many `n ∈ ℕ` such that `ν_Fam^Φ(n) ≤ n^c` (meaning
`growthRate (Φ.toRelSpecs α) Fam n = k` for some `k : ℕ` with `(k : ℝ) ≤ (n : ℝ)^c`). -/
theorem ordinalAutomatic_growthRate_bound {α : Ordinal.{u}} {Q : Type w} {Γ : Type v}
    {ι : Type*} [Finite Q] [Finite Γ] [Inhabited Γ] [Finite ι]
    (Φ : AutomatonRelFamily Q Γ ι) (Fam : Set (Set (FinOrdinalWord α Γ)))
    (hFam_large : ∀ N : ℕ, ∃ E ∈ Fam, E.Finite ∧ N < E.ncard)
    {c : ℝ} (hc : 1 < c) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k : ℕ,
      growthRate (Φ.toRelSpecs α) Fam n = (k : ℕ∞) ∧ (k : ℝ) ≤ (n : ℝ) ^ c := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype ι := Fintype.ofFinite ι
  intro N
  by_contra hcontra
  push Not at hcontra
  have hgt_bound : ∀ n ≥ N, ∀ k : ℕ,
      growthRate (Φ.toRelSpecs α) Fam n = (k : ℕ∞) → (n : ℝ) ^ c < (k : ℝ) :=
    fun n hn k hk => hcontra n hn k hk
  set K := growthK Q ι
  obtain ⟨F₀, hF₀_mem, hF₀_fin, hF₀_card⟩ := hFam_large (max N 2)
  have hF₀_N : N ≤ F₀.ncard := (le_max_left N 2).trans hF₀_card.le
  have hF₀_2 : 2 ≤ F₀.ncard := (le_max_right N 2).trans hF₀_card.le
  let X₀ : Finset Ordinal.{u} := wordSetSupp hF₀_fin.toFinset
  have hF₀_supp :
      ∀ w ∈ F₀, (w.supp : Set Ordinal.{u}) ⊆ ordNbhdIter K 0 (X₀ : Set Ordinal.{u}) α := by
    intro w hw ξ hξ
    rw [ordNbhdIter_zero, Finset.mem_coe]
    exact mem_wordSetSupp_iff.mpr ⟨w, hF₀_fin.mem_toFinset.mpr hw, hξ⟩
  have hstep : ∀ (i : ℕ) (F : Set (FinOrdinalWord α Γ)),
      F ∈ Fam → F.Finite → N ≤ F.ncard → 2 ≤ F.ncard →
      (∀ w ∈ F, (w.supp : Set Ordinal.{u}) ⊆ ordNbhdIter K i (X₀ : Set Ordinal.{u}) α) →
      ∃ F' : Set (FinOrdinalWord α Γ),
        F' ∈ Fam ∧ F'.Finite ∧ N ≤ F'.ncard ∧ 2 ≤ F'.ncard ∧
        (F.ncard : ℝ) ^ c < (F'.ncard : ℝ) ∧
        (∀ w ∈ F', (w.supp : Set Ordinal.{u}) ⊆
          ordNbhdIter K (i + 1) (X₀ : Set Ordinal.{u}) α) := by
    intro i F hFmem hFfin hFN hF2 hFsupp
    obtain ⟨G, hGmax, hGsupp⟩ := exists_maximalFree_supp_subset_U Φ hFfin.toFinset
    have hFeq : (hFfin.toFinset : Set (FinOrdinalWord α Γ)) = F := hFfin.coe_toFinset
    rw [hFeq] at hGmax
    have hGsupp_iter : ∀ w ∈ G,
        (w.supp : Set Ordinal.{u}) ⊆ ordNbhdIter K (i + 1) (X₀ : Set Ordinal.{u}) α := by
      intro w hw
      rw [ordNbhdIter_succ]
      have hsub_supp : (wordSetSupp hFfin.toFinset : Set Ordinal.{u}) ⊆
          ordNbhdIter K i (X₀ : Set Ordinal.{u}) α := by
        intro ξ hξ
        obtain ⟨u, hu, hξu⟩ := mem_wordSetSupp_iff.mp hξ
        exact hFsupp u (hFfin.mem_toFinset.mp hu) hξu
      exact (hGsupp w hw).trans (ordNbhdSet_mono hsub_supp α)
    have hGfin : G.Finite :=
      (finite_words_supp_subset (ordNbhdIter_finite K (i + 1) X₀ α)).subset hGsupp_iter
    have hFenc : F.encard = (F.ncard : ℕ∞) := hFfin.cast_ncard_eq.symm
    have hgr_le : growthRate (Φ.toRelSpecs α) Fam F.ncard ≤ restrictCard Fam G := by
      rw [growthRate_eq]
      calc (⨅ (E : Set _) (_ : E ∈ Fam) (_ : E.encard = (F.ncard : ℕ∞)),
              growthRateOn (Φ.toRelSpecs α) Fam E)
          ≤ growthRateOn (Φ.toRelSpecs α) Fam F :=
            iInf_le_of_le F (iInf_le_of_le hFmem (iInf_le_of_le hFenc le_rfl))
        _ ≤ restrictCard Fam G := by
            rw [growthRateOn_eq]
            exact iInf_le_of_le G (iInf_le_of_le hGmax le_rfl)
    have hrc_lt_top : restrictCard Fam G < ⊤ := by
      rw [restrictCard_eq]
      have hle : (⨆ (S : Set _) (_ : S ∈ Fam) (_ : S ⊆ G), S.encard) ≤ G.encard := by
        simp only [iSup_le_iff]
        intro S _ hSG
        exact Set.encard_le_encard hSG
      exact hle.trans_lt (Set.encard_lt_top_iff.mpr hGfin)
    have hgr_lt_top : growthRate (Φ.toRelSpecs α) Fam F.ncard < ⊤ := hgr_le.trans_lt hrc_lt_top
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hgr_lt_top.ne
    have hnc_lt_k : (F.ncard : ℝ) ^ c < (k : ℝ) := hgt_bound F.ncard hFN k hk.symm
    have hk_le_rc : (k : ℕ∞) ≤ restrictCard Fam G := by rwa [← hk] at hgr_le
    have hexF' : ∃ F' ∈ Fam, F' ⊆ G ∧ (k : ℕ∞) ≤ F'.encard := by
      by_contra hnone
      push Not at hnone
      have hk0 : k ≠ 0 := by
        intro h0
        have hpos : (0 : ℝ) < (F.ncard : ℝ) ^ c :=
          Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < F.ncard)) c
        rw [h0, Nat.cast_zero] at hnc_lt_k
        exact not_lt_of_ge hpos.le hnc_lt_k
      have hle_pred : restrictCard Fam G ≤ ((k - 1 : ℕ) : ℕ∞) := by
        rw [restrictCard_eq]
        simp only [iSup_le_iff]
        intro S hSm hSG
        have hSlt : S.encard < (k : ℕ∞) := hnone S hSm hSG
        have hSfin : S.Finite := hGfin.subset hSG
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (Set.encard_lt_top_iff.mpr hSfin).ne
        rw [← hm] at hSlt ⊢
        have hmlt : m < k := Nat.cast_lt.mp hSlt
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hmlt)
      have hle' := hk_le_rc.trans hle_pred
      have : k ≤ k - 1 := Nat.cast_le.mp hle'
      omega
    obtain ⟨F', hF'mem, hF'G, hF'k⟩ := hexF'
    have hF'fin : F'.Finite := hGfin.subset hF'G
    have hF'enc : F'.encard = (F'.ncard : ℕ∞) := hF'fin.cast_ncard_eq.symm
    rw [hF'enc] at hF'k
    have hk_le_F' : k ≤ F'.ncard := Nat.cast_le.mp hF'k
    have hnc_lt_F' : (F.ncard : ℝ) ^ c < (F'.ncard : ℝ) :=
      hnc_lt_k.trans_le (by exact_mod_cast hk_le_F')
    have hF_lt_F' : F.ncard < F'.ncard := by
      have h1 : (F.ncard : ℝ) < (F.ncard : ℝ) ^ c := by
        conv_lhs => rw [← Real.rpow_one (F.ncard : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < F.ncard)) hc
      exact_mod_cast h1.trans hnc_lt_F'
    refine ⟨F', hF'mem, hF'fin, hFN.trans hF_lt_F'.le, hF2.trans hF_lt_F'.le, hnc_lt_F',
      fun w hw => hGsupp_iter w (hF'G hw)⟩
  let Inv (i : ℕ) (F : Set (FinOrdinalWord α Γ)) : Prop :=
    F ∈ Fam ∧ F.Finite ∧ N ≤ F.ncard ∧ 2 ≤ F.ncard ∧
    (2 : ℝ) ^ (c ^ i) ≤ (F.ncard : ℝ) ∧
    (∀ w ∈ F, (w.supp : Set Ordinal.{u}) ⊆ ordNbhdIter K i (X₀ : Set Ordinal.{u}) α)
  have hseq : ∀ i : ℕ, ∃ F, Inv i F := by
    intro i
    induction i with
    | zero =>
      refine ⟨F₀, hF₀_mem, hF₀_fin, hF₀_N, hF₀_2, ?_, hF₀_supp⟩
      simp only [pow_zero, Real.rpow_one]
      exact_mod_cast hF₀_2
    | succ i ih =>
      obtain ⟨F, hFmem, hFfin, hFN, hF2, hFpow, hFsupp⟩ := ih
      obtain ⟨F', hF'mem, hF'fin, hF'N, hF'2, hlt, hF'supp⟩ :=
        hstep i F hFmem hFfin hFN hF2 hFsupp
      refine ⟨F', hF'mem, hF'fin, hF'N, hF'2, ?_, hF'supp⟩
      have hpow' : (2 : ℝ) ^ (c ^ (i + 1)) ≤ (F.ncard : ℝ) ^ c := by
        rw [pow_succ, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.rpow_le_rpow (by positivity) hFpow (by linarith)
      exact hpow'.trans hlt.le
  set c₀ := ordMaxCoeffFinset K (insert α X₀)
  set d₀ := ordTruncCard K (insert α X₀)
  set a : ℕ := Fintype.card Γ
  have hΓ_le_pow : Fintype.card Γ ≤ 2 ^ a := Nat.lt_two_pow_self.le
  set M : ℝ := (a : ℝ) * ((c₀ + K + 1 : ℕ) : ℝ) ^ (K + 1) * ((K + 1 : ℕ) : ℝ) * (d₀ : ℝ)
  obtain ⟨i, hi_dom⟩ := exists_poly_lt_pow hc M (K + 2)
  obtain ⟨F, _, hFfin, _, _, hF_lb, hF_supp⟩ := hseq i
  have hF_ub_nat :
      F.ncard ≤ (Fintype.card Γ) ^ (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard := by
    calc F.ncard
        ≤ {w : FinOrdinalWord α Γ |
            (w.supp : Set Ordinal.{u}) ⊆ ordNbhdIter K i (X₀ : Set Ordinal.{u}) α}.ncard :=
          Set.ncard_le_ncard hF_supp (finite_words_supp_subset (ordNbhdIter_finite K i X₀ α))
      _ ≤ (Fintype.card Γ) ^ (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard :=
          ncard_words_supp_subset_le (ordNbhdIter_finite K i X₀ α)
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
  have hF_ub_2 : F.ncard ≤ 2 ^ E_exp := by
    calc F.ncard
        ≤ (Fintype.card Γ) ^ (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard := hF_ub_nat
      _ ≤ (2 ^ a) ^ (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard :=
          Nat.pow_le_pow_left hΓ_le_pow _
      _ = 2 ^ (a * (ordNbhdIter K i (X₀ : Set Ordinal.{u}) α).ncard) := (pow_mul 2 a _).symm
      _ ≤ 2 ^ E_exp := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left a hU_ub)
  have hE_lt : (E_exp : ℝ) < c ^ i := by
    have hE_eq : (E_exp : ℝ) = M * ((i + 1 : ℕ) : ℝ) ^ (K + 2) := by
      dsimp only [E_exp, M]; push_cast; ring
    rw [hE_eq]; exact hi_dom
  have h2_lt : (2 : ℝ) ^ (E_exp : ℝ) < (2 : ℝ) ^ (c ^ i) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hE_lt
  have hF_ub_real : (F.ncard : ℝ) ≤ (2 : ℝ) ^ (E_exp : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hF_ub_2
  exact not_lt_of_ge (hF_lb.trans hF_ub_real) h2_lt

end

end Papers.arxiv_1410_5197
