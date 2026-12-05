module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Joffaniel M. Gonzales, Roberto B.
   Corcino, Richell O. Celeste, "Rook theoretic proofs of some identities related to Spivey's
   Bell number formula", arXiv:1410.0742, https://arxiv.org/abs/1410.0742. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_0742.LemmaAlpha
import Mathlib.Tactic.Ring

/-!
# Rook-Theoretic Convolution Identities

Formalizes the two-block board splitting master identity on $J^{c,d}_{n+m}$, the additive
convolution identities Theorem 5, Eq. (4) and Theorem 6, Eq. (7), and the empty-column pivot
decomposition together with both convolution formulas Theorem 7, Eqs. (10) and (11) for
generalized Stirling numbers $S_{s,q}[n,k]$.

## Main declarations

- `rookWeightSum_jCD_split`: two-block board splitting master identity for $S^{c,d}_{s,q}[n+m,k]$.
- `genStirling_add_oh`: convolution identity Eq. (4) (Theorem 5, `main.tex:228-231`).
- `genStirling_add_ne`: convolution identity Eq. (7) (Theorem 6, `main.tex:250-253`).
- `rookWeightSum_jBoard_succ_pivot`: empty-column pivot decomposition on $J_{n+1}$.
- `genStirling_succ_add_oh`, `genStirling_succ_add_oh1`: convolution identities Eqs. (10) and (11)
  (Theorem 7, `main.tex:268-277`).

## Source correspondence

- `arXiv:1410.0742v1`, `main.tex` Section 3 (Theorems 5-7, Eqs. (4), (7), (10)-(11), `L228-277`),
  under standard Lean axioms.
-/

namespace Papers.arxiv_1410_0742

open Finset Real

public section

/-! ### Helper lemmas for two-block board splitting -/

private theorem sum_fin_ite_last {h m : ℕ} (hh : h = m + 1) (f : Fin h → ℝ) (a c : ℝ)
    (hf : ∀ r : Fin h, f r = if r.1 = m then a else c) :
    (∑ r : Fin h, f r) = a + c * (m : ℝ) := by
  rw [Fintype.sum_equiv (finCongr hh) f (fun r : Fin (m + 1) ↦ if r.1 = m then a else c)
      (fun r ↦ by rw [hf, finCongr_apply, Fin.val_cast]), Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
  have hcast : ∀ r : Fin m, (if (r : ℕ) = m then a else c) = c :=
    fun r ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.is_lt r).ne
  simp [hcast, mul_comm, add_comm]

private def splitSet (m n : ℕ) (S_R : Finset (Fin m)) (S_L : Finset (Fin n)) :
    Finset (Fin (m + n)) :=
  S_R.map (Fin.castAddEmb n) ∪ S_L.map (Fin.natAddEmb m)

private theorem splitSet_disjoint (m n : ℕ) (S_R : Finset (Fin m)) (S_L : Finset (Fin n)) :
    Disjoint (S_R.map (Fin.castAddEmb n)) (S_L.map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro x hxR hxL
  rcases Finset.mem_map.mp hxR with ⟨t, _, rfl⟩
  rcases Finset.mem_map.mp hxL with ⟨u, _, hu⟩
  have hval := congrArg Fin.val hu
  simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

private theorem mem_splitSet_castAdd {m n : ℕ} (S_R : Finset (Fin m)) (S_L : Finset (Fin n))
    (t : Fin m) : Fin.castAdd n t ∈ splitSet m n S_R S_L ↔ t ∈ S_R := by
  simp only [splitSet, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  constructor
  · rintro (⟨t', ht', he⟩ | ⟨u, _, he⟩)
    · exact (Fin.castAdd_inj.mp he) ▸ ht'
    · have hval := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
  · intro ht; exact Or.inl ⟨t, ht, rfl⟩

private theorem mem_splitSet_natAdd {m n : ℕ} (S_R : Finset (Fin m)) (S_L : Finset (Fin n))
    (u : Fin n) : Fin.natAdd m u ∈ splitSet m n S_R S_L ↔ u ∈ S_L := by
  simp only [splitSet, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  constructor
  · rintro (⟨t, _, he⟩ | ⟨u', hu', he⟩)
    · have hval := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · have hval := congrArg Fin.val he
      simp only [Fin.val_natAdd] at hval
      exact (Fin.ext (by omega) : u' = u) ▸ hu'
  · intro hu; exact Or.inr ⟨u, hu, rfl⟩

private theorem splitSet_filter_castAdd {m n : ℕ} (S_R : Finset (Fin m)) (S_L : Finset (Fin n))
    (t : Fin m) :
    (splitSet m n S_R S_L).filter (· < Fin.castAdd n t) =
      (S_R.filter (· < t)).map (Fin.castAddEmb n) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_map, Fin.castAddEmb_apply]
  by_cases hx : x.1 < m
  · let t' : Fin m := ⟨x.1, hx⟩
    have hx' : Fin.castAdd n t' = x := Fin.ext rfl
    rw [← hx', mem_splitSet_castAdd]
    constructor
    · rintro ⟨ht', hlt⟩
      exact ⟨t', ⟨ht', by simpa only [Fin.lt_def, Fin.val_castAdd] using hlt⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, he⟩
      have ha' : a = t' := Fin.castAdd_inj.mp he
      exact ⟨ha' ▸ ha, by simpa only [Fin.lt_def, Fin.val_castAdd, ha'] using hlt⟩
  · constructor
    · rintro ⟨_, hlt⟩
      have hval : x.1 < (Fin.castAdd n t).1 := hlt
      simp only [Fin.val_castAdd] at hval
      omega
    · rintro ⟨a, _, he⟩
      have hval := congrArg Fin.val he
      simp only [Fin.val_castAdd] at hval
      omega

private theorem splitSet_filter_natAdd {m n : ℕ} (S_R : Finset (Fin m)) (S_L : Finset (Fin n))
    (u : Fin n) :
    (splitSet m n S_R S_L).filter (· < Fin.natAdd m u) =
      S_R.map (Fin.castAddEmb n) ∪ (S_L.filter (· < u)).map (Fin.natAddEmb m) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  by_cases hx : x.1 < m
  · let t : Fin m := ⟨x.1, hx⟩
    have hx' : Fin.castAdd n t = x := Fin.ext rfl
    rw [← hx', mem_splitSet_castAdd]
    constructor
    · rintro ⟨ht, _⟩; exact Or.inl ⟨t, ht, rfl⟩
    · rintro (⟨t', ht', he⟩ | ⟨u', _, he⟩)
      · have h1 := Fin.castAdd_inj.mp he
        refine ⟨h1 ▸ ht', ?_⟩
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
      · have hval := congrArg Fin.val he
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
  · let u' : Fin n := ⟨x.1 - m, by omega⟩
    have hx' : Fin.natAdd m u' = x := Fin.ext (by dsimp [u']; omega)
    rw [← hx', mem_splitSet_natAdd]
    constructor
    · rintro ⟨hu', hlt⟩
      refine Or.inr ⟨u', ⟨hu', ?_⟩, rfl⟩
      simp only [Fin.lt_def, Fin.val_natAdd] at hlt
      exact Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left hlt)
    · rintro (⟨t, _, he⟩ | ⟨u'', hu'', he⟩)
      · have hval := congrArg Fin.val he
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      · have hval := congrArg Fin.val he
        simp only [Fin.val_natAdd] at hval
        have h1 : u'' = u' := Fin.ext (by omega)
        refine ⟨h1 ▸ hu''.1, ?_⟩
        simp only [Fin.lt_def, Fin.val_natAdd]
        have hlt : u''.1 < u.1 := hu''.2
        rw [← h1]
        exact Nat.add_lt_add_left hlt m

private theorem colSetWeight_jCD_castAdd (m n : ℕ) (c d s q : ℝ)
    (S_R : Finset (Fin m)) (S_L : Finset (Fin n)) (t : Fin m) :
    colSetWeight (jCD (m + n) c d) s q (splitSet m n S_R S_L) (Fin.castAdd n t) =
      colSetWeight (jCD m c d) s q S_R t := by
  have hmem : Fin.castAdd n t ∈ splitSet m n S_R S_L ↔ t ∈ S_R :=
    mem_splitSet_castAdd S_R S_L t
  have hsum : (∑ r : Fin ((jCD (m + n) c d).height (Fin.castAdd n t)),
        (jCD (m + n) c d).defaultPW (Fin.castAdd n t) r) =
      ∑ r : Fin ((jCD m c d).height t), (jCD m c d).defaultPW t r := by
    refine Fintype.sum_equiv (finCongr (by simp [jCD_height])) _ _ fun r ↦ ?_
    rw [jCD_defaultPW, jCD_defaultPW]
    rfl
  have hcts : colTotalSum (jCD (m + n) c d) s (splitSet m n S_R S_L) (Fin.castAdd n t) =
      colTotalSum (jCD m c d) s S_R t := by
    rw [colTotalSum_def, colTotalSum_def, hsum, splitSet_filter_castAdd, Finset.card_map]
  rw [colSetWeight_def, colSetWeight_def, hcts]
  simp only [jCD_height, Fin.val_castAdd]
  by_cases ht : t ∈ S_R
  · have ht' : Fin.castAdd n t ∈ splitSet m n S_R S_L := hmem.mpr ht
    simp [ht, ht']
  · have ht' : Fin.castAdd n t ∉ splitSet m n S_R S_L := fun h ↦ ht (hmem.mp h)
    simp [ht, ht']

private theorem colSetWeight_jCD_natAdd (m n j : ℕ) (hjm : j ≤ m) (c d s q : ℝ)
    (hm : 1 ≤ m ∨ d = 0) (S_R : Finset (Fin m)) (hSR : #S_R = m - j)
    (S_L : Finset (Fin n)) (u : Fin n) :
    colSetWeight (jCD (m + n) c d) s q (splitSet m n S_R S_L) (Fin.natAdd m u) =
      colSetWeight
        (jGeneralPrimeBoard n (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c) s q S_L u := by
  have hmem : Fin.natAdd m u ∈ splitSet m n S_R S_L ↔ u ∈ S_L := mem_splitSet_natAdd S_R S_L u
  have hfilt : #( (splitSet m n S_R S_L).filter (· < Fin.natAdd m u) ) =
      (m - j) + #(S_L.filter (· < u)) := by
    rw [splitSet_filter_natAdd, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
      hSR]
    refine Finset.disjoint_left.mpr fun x hxR hxL ↦ ?_
    rcases Finset.mem_map.mp hxR with ⟨t, _, rfl⟩
    rcases Finset.mem_map.mp hxL with ⟨u', _, hu'⟩
    have hval := congrArg Fin.val hu'
    simp only [Fin.natAddEmb_apply, Fin.castAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  by_cases hmu : m + u.1 = 0
  · obtain ⟨rfl, hu0⟩ : m = 0 ∧ u.1 = 0 := by omega
    obtain rfl : d = 0 := hm.elim (by omega) id
    obtain rfl : j = 0 := Nat.le_zero.mp hjm
    have hfilt0 : S_L.filter (· < u) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ hlt ↦ Nat.not_lt_zero x.1 (hu0 ▸ hlt)
    have hsumL : (∑ r : Fin ((jGeneralPrimeBoard n
          (0 + (0 : ℕ) * c + ((0 : ℕ) - (0 : ℕ)) * (s - 1)) c).height u),
        (jGeneralPrimeBoard n
          (0 + (0 : ℕ) * c + ((0 : ℕ) - (0 : ℕ)) * (s - 1)) c).defaultPW u r) = 0 := by
      rw [sum_fin_ite_last (jGeneralPrimeBoard_height n _ c u) _ _ c
        (fun r ↦ jGeneralPrimeBoard_defaultPW n _ c u r)]
      simp [hu0]
    have h0 : (jCD (0 + n) c 0).height (Fin.natAdd 0 u) = 0 := by simp [jCD_height, hu0]
    have h1 : (jGeneralPrimeBoard n
        (0 + (0 : ℕ) * c + ((0 : ℕ) - (0 : ℕ)) * (s - 1)) c).height u ≠ 0 := by
      simp [jGeneralPrimeBoard_height]
    rw [colSetWeight_def, colSetWeight_def,
      ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      colTotalSum_def, hsumL, hfilt0]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, hmem]
    by_cases huS : u ∈ S_L <;> simp [huS]
  · have hpos : 1 ≤ m + u.1 := Nat.pos_of_ne_zero hmu
    have h1 : (jCD (m + n) c d).height (Fin.natAdd m u) ≠ 0 := by simpa [jCD_height] using hmu
    have h2 : (jGeneralPrimeBoard n
        (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c).height u ≠ 0 := by
      simp [jGeneralPrimeBoard_height]
    have hsum1 : (∑ r : Fin ((jCD (m + n) c d).height (Fin.natAdd m u)),
          (jCD (m + n) c d).defaultPW (Fin.natAdd m u) r) =
        d + (m : ℝ) * c + c * (u.1 : ℝ) := by
      rw [sum_fin_ite_last (show (jCD (m + n) c d).height (Fin.natAdd m u) = (m + u.1 - 1) + 1 by
          simp [jCD_height]; omega) _ (c + d) c (fun r ↦ by
        simp only [jCD_defaultPW, Fin.val_natAdd]
        split_ifs with hA hB <;> first | rfl | omega)]
      rw [Nat.cast_sub hpos]
      push_cast
      ring
    have hsum2 : (∑ r : Fin ((jGeneralPrimeBoard n
          (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c).height u),
        (jGeneralPrimeBoard n
          (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c).defaultPW u r) =
        d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1) + c * (u.1 : ℝ) := by
      rw [sum_fin_ite_last (jGeneralPrimeBoard_height n _ c u) _ _ c
        (fun r ↦ jGeneralPrimeBoard_defaultPW n _ c u r)]
    have hcts : colTotalSum (jCD (m + n) c d) s (splitSet m n S_R S_L) (Fin.natAdd m u) =
        colTotalSum (jGeneralPrimeBoard n (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c)
          s S_L u := by
      rw [colTotalSum_def, colTotalSum_def, hsum1, hsum2, hfilt, Nat.cast_add, Nat.cast_sub hjm]
      ring
    rw [colSetWeight_def, colSetWeight_def, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
    simp only [hmem, hcts]

private theorem rookWeightSum_jCD_split_comm (m n k : ℕ) (c d s : ℝ) {q : ℝ} (hq : 0 < q)
    (hm : 1 ≤ m ∨ d = 0) :
    genStirlingCD c d s q (m + n) k =
      ∑ j ∈ Finset.range (m + 1),
        if j ≤ k ∧ k - j ≤ n then
          genStirlingCD c d s q m j *
            rookWeightSum
              (jGeneralPrimeBoard n (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c)
              (defaultRule (jGeneralPrimeBoard_height_mono n _ c))
              s q (n - (k - j))
        else 0 := by
  by_cases hknm : k ≤ m + n
  · rw [genStirlingCD_of_le c d s q hknm, rookWeightSum_eq_sum_powersetCard _ _ s hq]
    let I : Finset ℕ := (Finset.range (m + 1)).filter (fun j ↦ j ≤ k ∧ k - j ≤ n)
    let P : ℕ → Finset (Finset (Fin m) × Finset (Fin n)) := fun j ↦
      (Finset.univ : Finset (Fin m)).powersetCard (m - j) ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard (n - (k - j))
    have hterm : ∀ j ∈ I,
        genStirlingCD c d s q m j *
          rookWeightSum
            (jGeneralPrimeBoard n (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c)
            (defaultRule (jGeneralPrimeBoard_height_mono n _ c)) s q (n - (k - j)) =
          ∑ p ∈ P j,
            (∏ t : Fin m, colSetWeight (jCD m c d) s q p.1 t) *
              (∏ u : Fin n, colSetWeight
                (jGeneralPrimeBoard n (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c)
                s q p.2 u) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      rw [genStirlingCD_of_le c d s q hjm, rookWeightSum_eq_sum_powersetCard _ _ s hq,
        rookWeightSum_eq_sum_powersetCard _ _ s hq, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_filter, Finset.sum_congr rfl hterm, Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ ↦ splitSet m n p.2.1 p.2.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, I, P] at hp
      rcases hp with ⟨⟨hjm, hjk, hkjn⟩, hSR, hSL⟩
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, splitSet]
      rw [Finset.card_union_of_disjoint (splitSet_disjoint m n p.2.1 p.2.2), Finset.card_map,
        Finset.card_map, hSR, hSL]
      omega
    · rintro ⟨j₁, R₁, L₁⟩ hp₁ ⟨j₂, R₂, L₂⟩ hp₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, I, P] at hp₁ hp₂
      have hR : R₁ = R₂ := by
        ext t
        have hmem := Finset.ext_iff.mp hEq (Fin.castAdd n t)
        simpa [mem_splitSet_castAdd] using hmem
      have hL : L₁ = L₂ := by
        ext u
        have hmem := Finset.ext_iff.mp hEq (Fin.natAdd m u)
        simpa [mem_splitSet_natAdd] using hmem
      have hj : j₁ = j₂ := by
        have hc1 := hp₁.2.1
        have hc2 := hp₂.2.1
        rw [hR] at hc1
        omega
      subst hj
      rw [hR, hL]
    · intro S hS
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      let S_R : Finset (Fin m) := Finset.univ.filter (fun t : Fin m ↦ Fin.castAdd n t ∈ S)
      let S_L : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ Fin.natAdd m u ∈ S)
      have hsplit : splitSet m n S_R S_L = S := by
        ext x
        simp only [splitSet, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
          Fin.natAddEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and, S_R, S_L]
        by_cases hx : x.1 < m
        · let t : Fin m := ⟨x.1, hx⟩
          have hx' : Fin.castAdd n t = x := Fin.ext rfl
          constructor
          · rintro (⟨t', ht', rfl⟩ | ⟨u, _, he⟩)
            · exact ht'
            · have hval := congrArg Fin.val he; simp at hval; omega
          · intro hxS; exact Or.inl ⟨t, hx' ▸ hxS, hx'⟩
        · let u : Fin n := ⟨x.1 - m, by omega⟩
          have hx' : Fin.natAdd m u = x := Fin.ext (by dsimp [u]; omega)
          constructor
          · rintro (⟨t, _, he⟩ | ⟨u', hu', rfl⟩)
            · have hval := congrArg Fin.val he; simp at hval; omega
            · exact hu'
          · intro hxS; exact Or.inr ⟨u, hx' ▸ hxS, hx'⟩
      have hSR_le : #S_R ≤ m := by
        simpa using Finset.card_le_univ S_R
      have hSL_le : #S_L ≤ n := by
        simpa using Finset.card_le_univ S_L
      have hcard_sum : #S_R + #S_L = m + n - k := by
        rw [← Finset.card_map (f := Fin.castAddEmb n) (s := S_R),
          ← Finset.card_map (f := Fin.natAddEmb m) (s := S_L),
          ← Finset.card_union_of_disjoint (splitSet_disjoint m n S_R S_L), ← splitSet, hsplit, hS]
      let j : ℕ := m - #S_R
      refine ⟨⟨j, S_R, S_L⟩, ?_, hsplit⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, I, P]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, I, P] at hp
      rcases hp with ⟨⟨hjm, _, _⟩, hSR, _⟩
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_
        exact (colSetWeight_jCD_castAdd m n c d s q p.2.1 p.2.2 t).symm
      · refine Finset.prod_congr rfl fun u _ ↦ ?_
        exact (colSetWeight_jCD_natAdd m n p.1 (Nat.lt_succ_iff.mp hjm) c d s q hm
          p.2.1 hSR p.2.2 u).symm
  · have hlt : m + n < k := Nat.lt_of_not_ge hknm
    rw [genStirlingCD_of_lt c d s q hlt]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h (by omega)

/-! ### Two-block board splitting master identity and Theorems 5 and 6 -/

/-- Two-block board splitting master identity for `genStirlingCD` (`1 ≤ m ∨ d = 0`): splits
placements on $J^{c,d}_{n+m}$ across the rightmost $m$ columns (`jCD m c d`) and leftmost $n$
columns (`jGeneralPrimeBoard n α c` with $\alpha = d + mc + (m-j)(s-1)$). -/
theorem rookWeightSum_jCD_split (n m k : ℕ) (c d s : ℝ) {q : ℝ} (hq : 0 < q)
    (hm : 1 ≤ m ∨ d = 0) :
    genStirlingCD c d s q (n + m) k =
      ∑ j ∈ Finset.range (m + 1),
        if j ≤ k ∧ k - j ≤ n then
          genStirlingCD c d s q m j *
            rookWeightSum
              (jGeneralPrimeBoard n (d + (m : ℝ) * c + ((m : ℝ) - (j : ℝ)) * (s - 1)) c)
              (defaultRule (jGeneralPrimeBoard_height_mono n _ c))
              s q (n - (k - j))
        else 0 := by
  rw [Nat.add_comm n m]
  exact rookWeightSum_jCD_split_comm m n k c d s hq hm

/-- Convolution identity Eq. (4) (Theorem 5, `main.tex:228-231`):
$S_{s,q}[n+m, k] = \sum_{r=0}^n \sum_{j=0}^m S_{s,q}[m, j]\, q^{r(j(1-s)+sm)}
\binom{n}{r}_{q^s} S_{s,q}[r, k-j] \prod_{i=0}^{n-r-1} [j(1-s)+sm+si]_q$. -/
theorem genStirling_add_oh (s : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    genStirling s q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          genStirling s q m j * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
            QAnalogue.qBinom (q ^ s) n r * genStirling s q r (k - j) *
            ∏ i ∈ Finset.range (n - r),
              Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ))
        else 0 := by
  have hsplit := rookWeightSum_jCD_split n m k 1 0 s hq (Or.inr rfl)
  rw [genStirlingCD_one_zero_eq] at hsplit
  rw [hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j ≤ k
  · simp only [hjk, true_and, ↓reduceIte, genStirlingCD_one_zero_eq]
    have hα : 0 + (m : ℝ) * 1 + ((m : ℝ) - (j : ℝ)) * (s - 1) =
        (j : ℝ) * (1 - s) + s * (m : ℝ) := by ring
    rw [hα]
    by_cases hkjn : k - j ≤ n
    · simp only [hkjn, ↓reduceIte]
      have hαoh := lemmaAlpha_oh n (k - j) hkjn ((j : ℝ) * (1 - s) + s * (m : ℝ))
        (defaultRule (jPrimeBoard_height_mono n _)) s hq
      have hboard :
          rookWeightSum (jGeneralPrimeBoard n ((j : ℝ) * (1 - s) + s * (m : ℝ)) 1)
            (defaultRule (jGeneralPrimeBoard_height_mono n _ 1)) s q (n - (k - j)) =
            rookWeightSum (jPrimeBoard n ((j : ℝ) * (1 - s) + s * (m : ℝ)))
              (defaultRule (jPrimeBoard_height_mono n _)) s q (n - (k - j)) := by
        rw [rookWeightSum_eq_sum_powersetCard _ _ s hq,
          rookWeightSum_eq_sum_powersetCard _ _ s hq]
        simp only [jGeneralPrimeBoard_one_eq]
      rw [hboard, hαoh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm (((j : ℝ) * (1 - s) + s * (m : ℝ))) (r : ℝ)]
      ring
    · have hlt : n < k - j := Nat.lt_of_not_ge hkjn
      simp only [hkjn, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrn : r < k - j :=
        lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hlt
      rw [genStirling_of_lt s q hrn]
      ring
  · simp [hjk]

/-- Convolution identity Eq. (7) (Theorem 6, `main.tex:250-253`):
$S_{s,q}[n+m, k] = \sum_{r=0}^n \sum_{j=0}^m S_{s,q}[m, j]\, q^{(j(1-s)+sm)(k-j)}
\binom{r}{k-j}_{q^{s-1}} S_{s,q}[n, r] \prod_{i=0}^{r-k+j-1} [j(1-s)+sm+i(s-1)]_q$. -/
theorem genStirling_add_ne (s : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    genStirling s q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          genStirling s q m j *
            q ^ (((j : ℝ) * (1 - s) + s * (m : ℝ)) * ((k : ℝ) - (j : ℝ))) *
            QAnalogue.qBinom (q ^ (s - 1)) r (k - j) * genStirling s q n r *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + (i : ℝ) * (s - 1))
        else 0 := by
  have hsplit := rookWeightSum_jCD_split n m k 1 0 s hq (Or.inr rfl)
  rw [genStirlingCD_one_zero_eq] at hsplit
  rw [hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j ≤ k
  · simp only [hjk, true_and, ↓reduceIte, genStirlingCD_one_zero_eq]
    have hα : 0 + (m : ℝ) * 1 + ((m : ℝ) - (j : ℝ)) * (s - 1) =
        (j : ℝ) * (1 - s) + s * (m : ℝ) := by ring
    rw [hα]
    by_cases hkjn : k - j ≤ n
    · simp only [hkjn, ↓reduceIte]
      have hαoh1 := lemmaAlpha_oh1 n (k - j) hkjn ((j : ℝ) * (1 - s) + s * (m : ℝ))
        (defaultRule (jPrimeBoard_height_mono n _)) s hq
      have hboard :
          rookWeightSum (jGeneralPrimeBoard n ((j : ℝ) * (1 - s) + s * (m : ℝ)) 1)
            (defaultRule (jGeneralPrimeBoard_height_mono n _ 1)) s q (n - (k - j)) =
            rookWeightSum (jPrimeBoard n ((j : ℝ) * (1 - s) + s * (m : ℝ)))
              (defaultRule (jPrimeBoard_height_mono n _)) s q (n - (k - j)) := by
        rw [rookWeightSum_eq_sum_powersetCard _ _ s hq,
          rookWeightSum_eq_sum_powersetCard _ _ s hq]
        simp only [jGeneralPrimeBoard_one_eq]
      rw [hboard, hαoh1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Nat.cast_sub hjk]
      ring
    · have hlt : n < k - j := Nat.lt_of_not_ge hkjn
      simp only [hkjn, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrn : r < k - j :=
        lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hlt
      rw [QAnalogue.qBinom_eq_zero_of_lt _ hrn]
      ring
  · simp [hjk]

/-! ### Empty-column pivot decomposition and Theorem 7 (Eqs. (10) and (11)) -/

private def emptyBefore {n : ℕ} (S : Finset (Fin (n + 1))) (t : ℕ) : ℕ :=
  #{x : Fin (n + 1) | x.1 < t ∧ x ∉ S}

private theorem emptyBefore_zero {n : ℕ} (S : Finset (Fin (n + 1))) : emptyBefore S 0 = 0 := by
  simp [emptyBefore]

private theorem emptyBefore_mono {n : ℕ} (S : Finset (Fin (n + 1))) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    emptyBefore S t₁ ≤ emptyBefore S t₂ := by
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩

private theorem emptyBefore_succ {n : ℕ} (S : Finset (Fin (n + 1))) {t : ℕ} (ht : t < n + 1) :
    emptyBefore S (t + 1) = emptyBefore S t + if ⟨t, ht⟩ ∈ S then 0 else 1 := by
  let x₀ : Fin (n + 1) := ⟨t, ht⟩
  by_cases hx₀ : x₀ ∈ S
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx₀ h), add_zero, emptyBefore, emptyBefore]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_left fun hnot ↦ ?_
    have hne : x.1 ≠ t := fun heq ↦ hnot ((Fin.ext heq : x = x₀) ▸ hx₀)
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx₀)]
    have hins : (Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < t + 1 ∧ x ∉ S) =
        insert x₀ (Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < t ∧ x ∉ S) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, x₀]
      by_cases hxt : x.1 = t
      · have hx : x = x₀ := Fin.ext hxt
        subst hx
        simp [hx₀, x₀]
      · simp [hxt]; omega
    have hnot_mem : x₀ ∉ Finset.univ.filter (fun x : Fin (n + 1) ↦ x.1 < t ∧ x ∉ S) := by
      simp [x₀]
    rw [emptyBefore, emptyBefore, hins, Finset.card_insert_of_notMem hnot_mem]

private theorem emptyBefore_add_card_filter {n : ℕ} (S : Finset (Fin (n + 1))) {t : ℕ}
    (ht : t ≤ n + 1) : emptyBefore S t + #(S.filter (fun x ↦ x.1 < t)) = t := by
  have hpart : #(Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < t) = t := by
    have hmap : (Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < t) =
        (Finset.range t).attach.map
          ⟨fun a ↦ ⟨a.1, lt_of_lt_of_le (Finset.mem_range.mp a.2) ht⟩,
            fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hlt ↦ ⟨x.1, hlt, Fin.ext rfl⟩, fun ⟨a, ha, he⟩ ↦ he ▸ ha⟩
    rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hsplit := Finset.card_filter_add_card_filter_not (fun x ↦ x ∈ S)
    (s := Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < t)
  have h1 : (Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < t).filter (fun x ↦ x ∈ S) =
      S.filter (fun x ↦ x.1 < t) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  have h2 : (Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < t).filter (fun x ↦ x ∉ S) =
      Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < t ∧ x ∉ S := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h1, h2, hpart, add_comm] at hsplit
  exact hsplit

private theorem emptyBefore_top {n : ℕ} (S : Finset (Fin (n + 1))) :
    emptyBefore S (n + 1) + #S = n + 1 := by
  have h := emptyBefore_add_card_filter S (le_refl (n + 1))
  have hf : S.filter (fun x : Fin (n + 1) ↦ x.1 < n + 1) = S :=
    Finset.filter_true_of_mem fun x _ ↦ x.2
  rwa [hf] at h

private theorem emptyBefore_unique_pivot {n m : ℕ} (S : Finset (Fin (n + 1)))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (h1 : emptyBefore S k₁ = m ∧ ⟨k₁, Nat.lt_succ_of_le hk₁⟩ ∉ S)
    (h2 : emptyBefore S k₂ = m ∧ ⟨k₂, Nat.lt_succ_of_le hk₂⟩ ∉ S) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hs : emptyBefore S (k₁ + 1) = m + 1 := by
      rw [emptyBefore_succ S (Nat.lt_succ_of_le hk₁), ite_eq_right_iff.mpr (fun h ↦ absurd h h1.2),
        h1.1]
    have hle := emptyBefore_mono S (Nat.lt_iff_add_one_le.mp hlt)
    omega
  · rfl
  · have hs : emptyBefore S (k₂ + 1) = m + 1 := by
      rw [emptyBefore_succ S (Nat.lt_succ_of_le hk₂), ite_eq_right_iff.mpr (fun h ↦ absurd h h2.2),
        h2.1]
    have hle := emptyBefore_mono S (Nat.lt_iff_add_one_le.mp hgt)
    omega

private def pivotLeftEmb (n k : ℕ) (hk : k ≤ n) : Fin k ↪ Fin (n + 1) where
  toFun t := ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.le_succ_of_le hk)⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

private def pivotRightEmb (n k : ℕ) (hk : k ≤ n) : Fin (n - k) ↪ Fin (n + 1) where
  toFun u := ⟨k + 1 + u.1, by omega⟩
  inj' _ _ h := Fin.ext (by have := Fin.mk.inj h; omega)

@[simp]
private theorem pivotLeftEmb_val (n k : ℕ) (hk : k ≤ n) (t : Fin k) :
    (pivotLeftEmb n k hk t).1 = t.1 := rfl

@[simp]
private theorem pivotRightEmb_val (n k : ℕ) (hk : k ≤ n) (u : Fin (n - k)) :
    (pivotRightEmb n k hk u).1 = k + 1 + u.1 := rfl

private def pivotSet (n k : ℕ) (hk : k ≤ n) (S_R : Finset (Fin k))
    (S_L : Finset (Fin (n - k))) : Finset (Fin (n + 1)) :=
  S_R.map (pivotLeftEmb n k hk) ∪ S_L.map (pivotRightEmb n k hk)

private theorem pivotSet_disjoint (n k : ℕ) (hk : k ≤ n) (S_R : Finset (Fin k))
    (S_L : Finset (Fin (n - k))) :
    Disjoint (S_R.map (pivotLeftEmb n k hk)) (S_L.map (pivotRightEmb n k hk)) := by
  rw [Finset.disjoint_left]
  intro x hxR hxL
  rcases Finset.mem_map.mp hxR with ⟨t, _, rfl⟩
  rcases Finset.mem_map.mp hxL with ⟨u, _, hu⟩
  have hval := congrArg Fin.val hu
  simp only [pivotRightEmb_val, pivotLeftEmb_val] at hval
  omega

private theorem pivot_not_mem_pivotSet (n k : ℕ) (hk : k ≤ n) (S_R : Finset (Fin k))
    (S_L : Finset (Fin (n - k))) :
    (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ∉ pivotSet n k hk S_R S_L := by
  simp only [pivotSet, Finset.mem_union, Finset.mem_map, Fin.ext_iff, pivotLeftEmb_val,
    pivotRightEmb_val]
  rintro (⟨t, _, ht⟩ | ⟨u, _, hu⟩) <;> omega

private theorem mem_pivotSet_left {n k : ℕ} (hk : k ≤ n) (S_R : Finset (Fin k))
    (S_L : Finset (Fin (n - k))) (t : Fin k) :
    pivotLeftEmb n k hk t ∈ pivotSet n k hk S_R S_L ↔ t ∈ S_R := by
  simp only [pivotSet, Finset.mem_union, Finset.mem_map, Fin.ext_iff, pivotLeftEmb_val,
    pivotRightEmb_val]
  constructor
  · rintro (⟨t', ht', he⟩ | ⟨u, _, he⟩)
    · exact (Fin.ext he) ▸ ht'
    · omega
  · intro ht; exact Or.inl ⟨t, ht, rfl⟩

private theorem mem_pivotSet_right {n k : ℕ} (hk : k ≤ n) (S_R : Finset (Fin k))
    (S_L : Finset (Fin (n - k))) (u : Fin (n - k)) :
    pivotRightEmb n k hk u ∈ pivotSet n k hk S_R S_L ↔ u ∈ S_L := by
  simp only [pivotSet, Finset.mem_union, Finset.mem_map, Fin.ext_iff, pivotLeftEmb_val,
    pivotRightEmb_val]
  constructor
  · rintro (⟨t, _, he⟩ | ⟨u', hu', he⟩)
    · omega
    · exact (Fin.ext (by omega) : u' = u) ▸ hu'
  · intro hu; exact Or.inr ⟨u, hu, rfl⟩

private theorem pivotSet_filter_lt {n k : ℕ} (hk : k ≤ n) (S_R : Finset (Fin k))
    (S_L : Finset (Fin (n - k))) (m : ℕ) (hm_eq : m ≤ k) (hm : #S_R = k - m) :
    emptyBefore (pivotSet n k hk S_R S_L) k = m := by
  have hfilt :
      (pivotSet n k hk S_R S_L).filter (fun x ↦ x.1 < k) = S_R.map (pivotLeftEmb n k hk) := by
    ext x
    simp only [Finset.mem_filter, pivotSet, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩ | ⟨u, _, rfl⟩, hlt⟩
      · exact ⟨t, ht, rfl⟩
      · rw [pivotRightEmb_val] at hlt
        omega
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Or.inl ⟨t, ht, rfl⟩, t.2⟩
  have h := emptyBefore_add_card_filter (pivotSet n k hk S_R S_L) (Nat.le_succ_of_le hk)
  rw [hfilt, Finset.card_map, hm] at h
  omega

private theorem pivotSet_filter_left {n k : ℕ} (hk : k ≤ n) (S_R : Finset (Fin k))
    (S_L : Finset (Fin (n - k))) (t : Fin k) :
    (pivotSet n k hk S_R S_L).filter (· < pivotLeftEmb n k hk t) =
      (S_R.filter (· < t)).map (pivotLeftEmb n k hk) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_map]
  by_cases hx : x.1 < k
  · let t' : Fin k := ⟨x.1, hx⟩
    have hx' : pivotLeftEmb n k hk t' = x := Fin.ext rfl
    rw [← hx', mem_pivotSet_left]
    constructor
    · rintro ⟨ht', hlt⟩
      have hlt' : (pivotLeftEmb n k hk t').1 < (pivotLeftEmb n k hk t).1 := hlt
      rw [pivotLeftEmb_val, pivotLeftEmb_val] at hlt'
      exact ⟨t', ⟨ht', hlt'⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, he⟩
      have ha' : a = t' := Fin.ext (by
        have hv := congrArg Fin.val he; simpa [pivotLeftEmb_val] using hv)
      refine ⟨ha' ▸ ha, ?_⟩
      change (pivotLeftEmb n k hk t').1 < (pivotLeftEmb n k hk t).1
      rw [pivotLeftEmb_val, pivotLeftEmb_val]
      have : a.1 < t.1 := hlt
      rw [ha'] at this
      exact this
  · constructor
    · rintro ⟨_, hlt⟩
      have hval : x.1 < (pivotLeftEmb n k hk t).1 := hlt
      rw [pivotLeftEmb_val] at hval
      omega
    · rintro ⟨a, _, he⟩
      have hval := congrArg Fin.val he
      rw [pivotLeftEmb_val] at hval
      omega

private theorem pivotSet_filter_right {n k : ℕ} (hk : k ≤ n) (S_R : Finset (Fin k))
    (S_L : Finset (Fin (n - k))) (u : Fin (n - k)) :
    (pivotSet n k hk S_R S_L).filter (· < pivotRightEmb n k hk u) =
      S_R.map (pivotLeftEmb n k hk) ∪ (S_L.filter (· < u)).map (pivotRightEmb n k hk) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
  by_cases hx : x.1 < k
  · let t : Fin k := ⟨x.1, hx⟩
    have hx' : pivotLeftEmb n k hk t = x := Fin.ext rfl
    rw [← hx', mem_pivotSet_left]
    constructor
    · rintro ⟨ht, _⟩; exact Or.inl ⟨t, ht, rfl⟩
    · rintro (⟨t', ht', he⟩ | ⟨u', _, he⟩)
      · have h1 : t' = t := Fin.ext (by
          have hv := congrArg Fin.val he; simpa [pivotLeftEmb_val] using hv)
        refine ⟨h1 ▸ ht', ?_⟩
        change (pivotLeftEmb n k hk t).1 < (pivotRightEmb n k hk u).1
        rw [pivotLeftEmb_val, pivotRightEmb_val]
        omega
      · have hval := congrArg Fin.val he
        simp only [pivotLeftEmb_val, pivotRightEmb_val] at hval
        omega
  · by_cases hxk : x.1 = k
    · have hkx : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = x := Fin.ext hxk.symm
      have hnot : x ∉ pivotSet n k hk S_R S_L := hkx ▸ pivot_not_mem_pivotSet n k hk S_R S_L
      constructor
      · rintro ⟨hxS, _⟩; exact absurd hxS hnot
      · rintro (⟨t, _, he⟩ | ⟨u', _, he⟩)
        · have hval := congrArg Fin.val he
          rw [pivotLeftEmb_val] at hval
          omega
        · have hval := congrArg Fin.val he
          rw [pivotRightEmb_val] at hval
          omega
    · let u' : Fin (n - k) := ⟨x.1 - (k + 1), by omega⟩
      have hx' : pivotRightEmb n k hk u' = x :=
        Fin.ext (by rw [pivotRightEmb_val]; dsimp [u']; omega)
      rw [← hx', mem_pivotSet_right]
      constructor
      · rintro ⟨hu', hlt⟩
        have hlt' : (pivotRightEmb n k hk u').1 < (pivotRightEmb n k hk u).1 := hlt
        simp only [pivotRightEmb_val] at hlt'
        exact Or.inr ⟨u', ⟨hu', Fin.lt_def.mpr (by omega)⟩, rfl⟩
      · rintro (⟨t, _, he⟩ | ⟨u'', hu'', he⟩)
        · have hval := congrArg Fin.val he
          simp only [pivotLeftEmb_val, pivotRightEmb_val] at hval
          omega
        · have h1 : u'' = u' := Fin.ext (by
            have hv := congrArg Fin.val he
            simp only [pivotRightEmb_val] at hv
            omega)
          refine ⟨h1 ▸ hu''.1, ?_⟩
          change (pivotRightEmb n k hk u').1 < (pivotRightEmb n k hk u).1
          rw [pivotRightEmb_val, pivotRightEmb_val]
          have hlt : u''.1 < u.1 := hu''.2
          rw [h1] at hlt
          omega

private theorem prod_univ_pivot_split {n k : ℕ} (hk : k ≤ n) (f : Fin (n + 1) → ℝ) :
    (∏ x : Fin (n + 1), f x) =
      (∏ t : Fin k, f (pivotLeftEmb n k hk t)) * f ⟨k, Nat.lt_succ_of_le hk⟩ *
        (∏ u : Fin (n - k), f (pivotRightEmb n k hk u)) := by
  have hsum : (k + 1) + (n - k) = n + 1 := by omega
  rw [← Fintype.prod_equiv (finCongr hsum) (fun i ↦ f (finCongr hsum i)) f (fun _ ↦ rfl),
    Fin.prod_univ_add, Fin.prod_univ_castSucc]
  rfl

private theorem sum_jBoard_col (n : ℕ) (j : Fin n) :
    (∑ r : Fin ((jBoard n).height j), (jBoard n).defaultPW j r) = (j.1 : ℝ) := by
  simp_rw [jBoard_defaultPW]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, jBoard_height]

private theorem colSetWeight_jBoard_pivot_left {n k : ℕ} (hk : k ≤ n) (s q : ℝ)
    (S_R : Finset (Fin k)) (S_L : Finset (Fin (n - k))) (t : Fin k) :
    colSetWeight (jBoard (n + 1)) s q (pivotSet n k hk S_R S_L) (pivotLeftEmb n k hk t) =
      colSetWeight (jBoard k) s q S_R t := by
  have hmem := mem_pivotSet_left hk S_R S_L t
  have hcts : colTotalSum (jBoard (n + 1)) s (pivotSet n k hk S_R S_L) (pivotLeftEmb n k hk t) =
      colTotalSum (jBoard k) s S_R t := by
    rw [colTotalSum_def, colTotalSum_def, sum_jBoard_col, sum_jBoard_col, pivotLeftEmb_val,
      pivotSet_filter_left, Finset.card_map]
  rw [colSetWeight_def, colSetWeight_def, jBoard_height, jBoard_height, pivotLeftEmb_val, hcts]
  by_cases ht : t ∈ S_R
  · have ht' := hmem.mpr ht
    simp [ht, ht']
  · have ht' : pivotLeftEmb n k hk t ∉ pivotSet n k hk S_R S_L := fun h ↦ ht (hmem.mp h)
    simp [ht, ht']

private theorem colSetWeight_jBoard_pivot_mid {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ k) (s q : ℝ)
    (S_R : Finset (Fin k)) (hSR : #S_R = k - m) (S_L : Finset (Fin (n - k))) :
    colSetWeight (jBoard (n + 1)) s q (pivotSet n k hk S_R S_L) ⟨k, Nat.lt_succ_of_le hk⟩ =
      q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) := by
  have hnot := pivot_not_mem_pivotSet n k hk S_R S_L
  by_cases hk0 : k = 0
  · subst hk0
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    have h0 : (jBoard (n + 1)).height ⟨0, Nat.lt_succ_of_le hk⟩ = 0 := rfl
    rw [colSetWeight_def, ite_eq_left h0, ite_eq_right hnot]
    simp
  · have hfilt : ((pivotSet n k hk S_R S_L).filter
        (· < (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)))).card = k - m := by
      have heq : (pivotSet n k hk S_R S_L).filter
            (· < (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))) =
          S_R.map (pivotLeftEmb n k hk) := by
        ext x
        simp only [Finset.mem_filter, pivotSet, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩ | ⟨u, _, rfl⟩, hlt⟩
          · exact ⟨t, ht, rfl⟩
          · have hlt' : (pivotRightEmb n k hk u).1 < k := hlt
            rw [pivotRightEmb_val] at hlt'
            omega
        · rintro ⟨t, ht, rfl⟩
          exact ⟨Or.inl ⟨t, ht, rfl⟩, t.2⟩
      rw [heq, Finset.card_map, hSR]
    have hh : (jBoard (n + 1)).height ⟨k, Nat.lt_succ_of_le hk⟩ ≠ 0 := by
      simpa [jBoard_height] using hk0
    rw [colSetWeight_def, ite_eq_right_iff.mpr (fun h ↦ (hh h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), colTotalSum_def, sum_jBoard_col, hfilt,
      Nat.cast_sub hm]
    congr 1
    ring

private theorem colSetWeight_jBoard_pivot_right {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ k) (s q : ℝ)
    (S_R : Finset (Fin k)) (hSR : #S_R = k - m) (S_L : Finset (Fin (n - k)))
    (u : Fin (n - k)) :
    colSetWeight (jBoard (n + 1)) s q (pivotSet n k hk S_R S_L) (pivotRightEmb n k hk u) =
      colSetWeight (jPrimeBoard (n - k) ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1))) s q
        S_L u := by
  have h1 : (jBoard (n + 1)).height (pivotRightEmb n k hk u) ≠ 0 := by
    simp [jBoard_height, pivotRightEmb_val]
  have h2 : (jPrimeBoard (n - k) ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1))).height u ≠ 0 := by
    simp [jPrimeBoard_height]
  have hmem : pivotRightEmb n k hk u ∈ pivotSet n k hk S_R S_L ↔ u ∈ S_L :=
    mem_pivotSet_right hk S_R S_L u
  have hfilt : ((pivotSet n k hk S_R S_L).filter (· < pivotRightEmb n k hk u)).card =
      (k - m) + #(S_L.filter (· < u)) := by
    rw [pivotSet_filter_right, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, hSR]
    refine Finset.disjoint_left.mpr fun x hxR hxL ↦ ?_
    rcases Finset.mem_map.mp hxR with ⟨t, _, rfl⟩
    rcases Finset.mem_map.mp hxL with ⟨u', _, hu'⟩
    have hval := congrArg Fin.val hu'
    simp only [pivotRightEmb_val, pivotLeftEmb_val] at hval
    omega
  have hsumP : (∑ r : Fin ((jPrimeBoard (n - k)
        ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1))).height u),
      (jPrimeBoard (n - k) ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1))).defaultPW u r) =
      (k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1) + (u.1 : ℝ) := by
    rw [sum_fin_ite_last (jPrimeBoard_height (n - k) _ u) _ _ 1
      (fun r ↦ jPrimeBoard_defaultPW (n - k) _ u r)]
    ring
  have hcts : colTotalSum (jBoard (n + 1)) s (pivotSet n k hk S_R S_L) (pivotRightEmb n k hk u) =
      colTotalSum (jPrimeBoard (n - k) ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1))) s S_L u := by
    rw [colTotalSum_def, colTotalSum_def, sum_jBoard_col, hsumP, pivotRightEmb_val, hfilt,
      Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_add (k - m), Nat.cast_sub hm]
    ring
  rw [colSetWeight_def, colSetWeight_def, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), hcts]
  by_cases hu : u ∈ S_L
  · have hu' := hmem.mpr hu
    simp [hu, hu']
  · have hu' : pivotRightEmb n k hk u ∉ pivotSet n k hk S_R S_L := fun h ↦ hu (hmem.mp h)
    simp [hu, hu']

/-- Empty-column pivot decomposition on $J_{n+1}$ (Theorem 7, `main.tex:273-276`): splits
every $(n-m-j)$-rook placement at the unique empty column $k \in [m, n]$ whose strictly
smaller columns contain exactly $m$ empty columns. -/
theorem rookWeightSum_jBoard_succ_pivot (n m j : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirling s q (n + 1) (m + j + 1) =
      ∑ k ∈ Finset.Icc m n, if j ≤ n - k then
        genStirling s q k m * q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
          rookWeightSum (jPrimeBoard (n - k) ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1)))
            (defaultRule (jPrimeBoard_height_mono (n - k) _)) s q (n - k - j)
      else 0 := by
  by_cases hmn : m + j ≤ n
  · rw [genStirling_of_le s q (Nat.succ_le_succ hmn),
      show n + 1 - (m + j + 1) = n - (m + j) by omega,
      rookWeightSum_eq_sum_powersetCard _ _ s hq]
    let I : Finset ℕ := (Finset.Icc m n).filter (fun k ↦ j ≤ n - k)
    let P : (k : ℕ) → Finset (Finset (Fin k) × Finset (Fin (n - k))) := fun k ↦
      (Finset.univ : Finset (Fin k)).powersetCard (k - m) ×ˢ
        (Finset.univ : Finset (Fin (n - k))).powersetCard (n - k - j)
    have hterm : ∀ k ∈ I,
        genStirling s q k m * q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
          rookWeightSum (jPrimeBoard (n - k) ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1)))
            (defaultRule (jPrimeBoard_height_mono (n - k) _)) s q (n - k - j) =
          ∑ p ∈ P k,
            (∏ t : Fin k, colSetWeight (jBoard k) s q p.1 t) *
              q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
              (∏ u : Fin (n - k), colSetWeight
                (jPrimeBoard (n - k) ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1))) s q p.2 u) := by
      intro k hk
      have hmk : m ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      rw [genStirling_of_le s q hmk, rookWeightSum_eq_sum_powersetCard _ _ s hq,
        rookWeightSum_eq_sum_powersetCard _ _ s hq, mul_assoc, Finset.mul_sum,
        Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [← Finset.sum_filter, Finset.sum_congr rfl hterm, Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p hp ↦ pivotSet n p.1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1).2
        p.2.1 p.2.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, I, P] at hp
      rcases hp with ⟨⟨⟨hmk, hkn⟩, hjnk⟩, hSR, hSL⟩
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, pivotSet]
      rw [Finset.card_union_of_disjoint (pivotSet_disjoint n p.1 hkn p.2.1 p.2.2),
        Finset.card_map, Finset.card_map, hSR, hSL]
      omega
    · rintro ⟨k₁, R₁, L₁⟩ hp₁ ⟨k₂, R₂, L₂⟩ hp₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, I, P] at hp₁ hp₂
      rcases hp₁ with ⟨⟨⟨hm₁, hn₁⟩, _⟩, hR₁, _⟩
      rcases hp₂ with ⟨⟨⟨hm₂, hn₂⟩, _⟩, hR₂, _⟩
      have hk : k₁ = k₂ := emptyBefore_unique_pivot (pivotSet n k₁ hn₁ R₁ L₁) hn₁ hn₂
        ⟨pivotSet_filter_lt hn₁ R₁ L₁ m hm₁ hR₁, pivot_not_mem_pivotSet n k₁ hn₁ R₁ L₁⟩
        ⟨hEq ▸ pivotSet_filter_lt hn₂ R₂ L₂ m hm₂ hR₂,
          hEq ▸ pivot_not_mem_pivotSet n k₂ hn₂ R₂ L₂⟩
      subst hk
      have hR : R₁ = R₂ := by
        ext t
        have hmem := Finset.ext_iff.mp hEq (pivotLeftEmb n k₁ hn₁ t)
        simpa [mem_pivotSet_left] using hmem
      have hL : L₁ = L₂ := by
        ext u
        have hmem := Finset.ext_iff.mp hEq (pivotRightEmb n k₁ hn₁ u)
        simpa [mem_pivotSet_right] using hmem
      rw [hR, hL]
    · intro S hS
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      have htop : emptyBefore S (n + 1) = m + j + 1 := by
        have h := emptyBefore_top S; rw [hS] at h; omega
      let T : Finset ℕ := (Finset.range (n + 1)).filter (fun t ↦ m + 1 ≤ emptyBefore S (t + 1))
      have hTne : T.Nonempty :=
        ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), by omega⟩⟩
      let k : ℕ := T.min' hTne
      have hkT := Finset.min'_mem T hTne
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkT).1)
      have hk_ge : m + 1 ≤ emptyBefore S (k + 1) := (Finset.mem_filter.mp hkT).2
      have hk_le : emptyBefore S k ≤ m := by
        rcases eq_or_ne k 0 with hk0 | hkpos
        · rw [hk0, emptyBefore_zero]; exact Nat.zero_le m
        · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
          have hk'lt : k' < k := by omega
          have hk'not : k' ∉ T := fun mem ↦ absurd (Finset.min'_le T k' mem) (not_le_of_gt hk'lt)
          simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le, T] at hk'not
          have h := hk'not (by omega)
          rw [show k' + 1 = k by omega] at h
          omega
      have hk_succ := emptyBefore_succ S (Nat.lt_succ_of_le hkn)
      have hk_not : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) ∉ S := by
        intro hmem; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hk_succ; omega
      have hbk : emptyBefore S k = m := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_not)] at hk_succ; omega
      have hmk : m ≤ k := by
        have h := emptyBefore_add_card_filter S (Nat.le_succ_of_le hkn)
        rw [hbk] at h
        omega
      let S_R : Finset (Fin k) :=
        Finset.univ.filter (fun t : Fin k ↦ pivotLeftEmb n k hkn t ∈ S)
      let S_L : Finset (Fin (n - k)) :=
        Finset.univ.filter (fun u : Fin (n - k) ↦ pivotRightEmb n k hkn u ∈ S)
      have hsplit : pivotSet n k hkn S_R S_L = S := by
        ext x
        simp only [pivotSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, S_R, S_L]
        constructor
        · rintro (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩) <;> assumption
        · intro hxS
          rcases lt_trichotomy x.1 k with hlt | heq | hgt
          · exact Or.inl ⟨⟨x.1, hlt⟩, hxS, Fin.ext rfl⟩
          · have hxk : x = ⟨k, Nat.lt_succ_of_le hkn⟩ := Fin.ext heq
            exact absurd (hxk ▸ hxS) hk_not
          · let u : Fin (n - k) := ⟨x.1 - (k + 1), by omega⟩
            have hu : pivotRightEmb n k hkn u = x :=
              Fin.ext (by rw [pivotRightEmb_val]; dsimp [u]; omega)
            exact Or.inr ⟨u, hu.symm ▸ hxS, hu⟩
      have hSR_card : #S_R = k - m := by
        have hmap : S_R.map (pivotLeftEmb n k hkn) = S.filter (fun x ↦ x.1 < k) := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S_R]
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨ht, t.2⟩
          · rintro ⟨hxS, hlt⟩
            have hx' : pivotLeftEmb n k hkn ⟨x.1, hlt⟩ = x := Fin.ext rfl
            exact ⟨⟨x.1, hlt⟩, hx'.symm ▸ hxS, hx'⟩
        have h := emptyBefore_add_card_filter S (Nat.le_succ_of_le hkn)
        rw [← hmap, Finset.card_map, hbk] at h
        omega
      have hcard_sum : #S_R + #S_L = n - (m + j) := by
        rw [← Finset.card_map (f := pivotLeftEmb n k hkn) (s := S_R),
          ← Finset.card_map (f := pivotRightEmb n k hkn) (s := S_L),
          ← Finset.card_union_of_disjoint (pivotSet_disjoint n k hkn S_R S_L), ← pivotSet,
          hsplit, hS]
      refine ⟨⟨k, S_R, S_L⟩, ?_, hsplit⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, I, P]
      refine ⟨⟨⟨hmk, hkn⟩, by omega⟩, hSR_card, by omega⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, I, P] at hp
      rcases hp with ⟨⟨⟨hmk, hkn⟩, _⟩, hSR, _⟩
      rw [prod_univ_pivot_split hkn]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          exact (colSetWeight_jBoard_pivot_left hkn s q p.2.1 p.2.2 t).symm
        · exact (colSetWeight_jBoard_pivot_mid hkn hmk s q p.2.1 hSR p.2.2).symm
      · refine Finset.prod_congr rfl fun u _ ↦ ?_
        exact (colSetWeight_jBoard_pivot_right hkn hmk s q p.2.1 hSR p.2.2 u).symm
  · have hlt : n + 1 < m + j + 1 := by omega
    rw [genStirling_of_lt s q hlt]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    exact ite_eq_right_iff.mpr fun hjnk ↦ absurd hjnk (by omega)

/-- Convolution identity Eq. (10) (Theorem 7, `main.tex:270`):
$S_{s,q}[n+1, m+j+1] = \sum_{k=m}^n \sum_{r=0}^{n-k} S_{s,q}[k, m]\,
q^{r((k-m)(s-1)+k+1)+k+(k-m)(s-1)} \binom{n-k}{r}_{q^s} S_{s,q}[r, j]
\prod_{i=0}^{n-k-r-1} [(k-m)(s-1)+k+1+si]_q$. -/
theorem genStirling_succ_add_oh (n m j : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirling s q (n + 1) (m + j + 1) =
      ∑ k ∈ Finset.Icc m n, ∑ r ∈ Finset.range (n - k + 1),
        genStirling s q k m *
          q ^ ((r : ℝ) * (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1) + (k : ℝ) +
            ((k : ℝ) - (m : ℝ)) * (s - 1)) *
          QAnalogue.qBinom (q ^ s) (n - k) r * genStirling s q r j *
          ∏ i ∈ Finset.range (n - k - r),
            Real.qBracket q (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 + s * (i : ℝ)) := by
  rw [rookWeightSum_jBoard_succ_pivot n m j s hq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j ≤ n - k
  · simp only [hjk, ↓reduceIte]
    rw [lemmaAlpha_oh (n - k) j hjk ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1))
      (defaultRule (jPrimeBoard_height_mono (n - k) _)) s hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp :
        q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
          q ^ (((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1)) * (r : ℝ)) =
          q ^ ((r : ℝ) * (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1) + (k : ℝ) +
            ((k : ℝ) - (m : ℝ)) * (s - 1)) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have hbr : (k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1) =
        ((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 := by ring
    simp_rw [hbr]
    calc genStirling s q k m * q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
            (q ^ ((((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1) * (r : ℝ)) *
              QAnalogue.qBinom (q ^ s) (n - k) r * genStirling s q r j *
              ∏ i ∈ Finset.range (n - k - r),
                Real.qBracket q (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 + s * (i : ℝ)))
        = genStirling s q k m *
            (q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
              q ^ (((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1)) * (r : ℝ))) *
            QAnalogue.qBinom (q ^ s) (n - k) r * genStirling s q r j *
            ∏ i ∈ Finset.range (n - k - r),
              Real.qBracket q
                (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 + s * (i : ℝ)) := by
          simp_rw [hbr]; ring
      _ = genStirling s q k m *
            q ^ ((r : ℝ) * (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1) + (k : ℝ) +
              ((k : ℝ) - (m : ℝ)) * (s - 1)) *
            QAnalogue.qBinom (q ^ s) (n - k) r * genStirling s q r j *
            ∏ i ∈ Finset.range (n - k - r),
              Real.qBracket q
                (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 + s * (i : ℝ)) := by
          rw [hexp]
  · simp only [hjk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : r < j := lt_of_lt_of_le (Finset.mem_range.mp hr) (by omega)
    rw [genStirling_of_lt s q hrj]
    ring

/-- Convolution identity Eq. (11) (Theorem 7, `main.tex:271`):
$S_{s,q}[n+1, m+j+1] = \sum_{k=m}^n \sum_{r=0}^{n-k} S_{s,q}[k, m]\,
q^{(j+1)(k+(k-m)(s-1))+j} \binom{r}{j}_{q^{s-1}} S_{s,q}[n-k, r]
\prod_{i=0}^{r-j-1} [(k-m)(s-1)+k+1+i(s-1)]_q$. -/
theorem genStirling_succ_add_oh1 (n m j : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirling s q (n + 1) (m + j + 1) =
      ∑ k ∈ Finset.Icc m n, ∑ r ∈ Finset.range (n - k + 1),
        genStirling s q k m *
          q ^ (((j : ℝ) + 1) * ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) + (j : ℝ)) *
          QAnalogue.qBinom (q ^ (s - 1)) r j * genStirling s q (n - k) r *
          ∏ i ∈ Finset.range (r - j),
            Real.qBracket q
              (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 + (i : ℝ) * (s - 1)) := by
  rw [rookWeightSum_jBoard_succ_pivot n m j s hq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j ≤ n - k
  · simp only [hjk, ↓reduceIte]
    rw [lemmaAlpha_oh1 (n - k) j hjk ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1))
      (defaultRule (jPrimeBoard_height_mono (n - k) _)) s hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp :
        q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
          q ^ (((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1)) * (j : ℝ)) =
          q ^ (((j : ℝ) + 1) * ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) + (j : ℝ)) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    have hbr : (k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1) =
        ((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 := by ring
    calc genStirling s q k m * q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
            (q ^ (((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1)) * (j : ℝ)) *
              genStirling s q (n - k) r * QAnalogue.qBinom (q ^ (s - 1)) r j *
              ∏ i ∈ Finset.range (r - j),
                Real.qBracket q
                  ((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1) + (i : ℝ) * (s - 1)))
        = genStirling s q k m *
            (q ^ ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) *
              q ^ (((k : ℝ) + 1 + ((k : ℝ) - (m : ℝ)) * (s - 1)) * (j : ℝ))) *
            QAnalogue.qBinom (q ^ (s - 1)) r j * genStirling s q (n - k) r *
            ∏ i ∈ Finset.range (r - j),
              Real.qBracket q
                (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 + (i : ℝ) * (s - 1)) := by
          simp_rw [hbr]; ring
      _ = genStirling s q k m *
            q ^ (((j : ℝ) + 1) * ((k : ℝ) + ((k : ℝ) - (m : ℝ)) * (s - 1)) + (j : ℝ)) *
            QAnalogue.qBinom (q ^ (s - 1)) r j * genStirling s q (n - k) r *
            ∏ i ∈ Finset.range (r - j),
              Real.qBracket q
                (((k : ℝ) - (m : ℝ)) * (s - 1) + (k : ℝ) + 1 + (i : ℝ) * (s - 1)) := by
          rw [hexp]
  · simp only [hjk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrj : r < j := lt_of_lt_of_le (Finset.mem_range.mp hr) (by omega)
    rw [QAnalogue.qBinom_eq_zero_of_lt _ hrj]
    ring

end

end Papers.arxiv_1410_0742
