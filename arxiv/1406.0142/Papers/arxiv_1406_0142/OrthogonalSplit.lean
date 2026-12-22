module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Orthogonal basis for
   functions over a slice of the Boolean hypercube", arXiv:1406.0142 (v2),
   https://arxiv.org/abs/1406.0142, DOI: https://doi.org/10.37236/4567. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_0142.OrthogonalGraph
public import Papers.arxiv_1406_0142.OrthogonalPath

/-!
# Interval-Splitting Lemmas for Orthogonal Graph Involution

Helper lemmas about `splitInterval` (congruence under `inDeg`, subset property, replacement of
an even alternating sub-interval `vs` by `vs.reverse`, and full reversal `splitInterval_rev`)
used in `Orthogonal.lean` to prove Theorem 3.1 (`IsExchangeable.chiB_orthogonal`).
-/

namespace Papers.arxiv_1406_0142

open Finset

section SplitIntervalHelpers

variable {n : ℕ}

private theorem ite_pos' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs; rfl

private theorem ite_neg' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by
  split_ifs; rfl

public theorem splitInterval_congr_inDeg {G G' : QuadGraph n}
    (hin : ∀ v, G'.inDeg v = G.inDeg v) :
    ∀ L (W : List (Fin n)) (c₀ : Bool), W.length = L →
      splitInterval G' W c₀ = splitInterval G W c₀ := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro W c₀ hlen
    conv_lhs => rw [splitInterval.eq_1]
    conv_rhs => rw [splitInterval.eq_1]
    by_cases hcond : W.length ≤ 1 ∨ Even W.length
    · simp only [hcond, ↓reduceDIte]
    · simp only [hcond, ↓reduceDIte]
      have hL3 : 3 ≤ L := by
        have : ¬ Even L := fun he ↦ hcond (Or.inr (hlen ▸ he))
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp this
        have : ¬ L ≤ 1 := fun h1 ↦ hcond (Or.inl (hlen ▸ h1))
        omega
      have hne : W.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]; exact List.ne_nil_of_length_pos (by omega)
      let k := W.idxOf (W.toFinset.max' hne)
      by_cases hk0 : k = 0
      · have hk0' : W.idxOf (W.toFinset.max' hne) = 0 := hk0
        simp only [hk0', ↓reduceDIte]
      · have hk0' : W.idxOf (W.toFinset.max' hne) ≠ 0 := hk0
        simp only [hk0', ↓reduceDIte]
        by_cases hklast : k = W.length - 1
        · have hklast' : W.idxOf (W.toFinset.max' hne) = W.length - 1 := hklast
          simp only [hklast', ↓reduceDIte]
        · have hklast' : W.idxOf (W.toFinset.max' hne) ≠ W.length - 1 := hklast
          simp only [hklast', ↓reduceDIte]
          have hM_mem : W.toFinset.max' hne ∈ W := List.mem_toFinset.mp (Finset.max'_mem _ _)
          have hk_lt : k < W.length := List.idxOf_lt_length_iff.mpr hM_mem
          simp only [hin]
          by_cases hkeven : Even k
          · have hkeven' : Even (W.idxOf (W.toFinset.max' hne)) := hkeven
            simp only [hkeven', ↓reduceIte]
          · have hkeven' : ¬Even (W.idxOf (W.toFinset.max' hne)) := hkeven
            simp only [hkeven', ↓reduceIte]
            refine ite_congr rfl (fun _ ↦ ?_) (fun _ ↦ ?_)
            · exact ih k (by omega) (W.take k) c₀ (by simp [hk_lt.le])
            · exact ih (L - (k + 1)) (by omega) (W.drop (k + 1))
                (if (k + 1) % 2 = 0 then c₀ else !c₀) (by simp [hlen])

public theorem splitInterval_subset (G : QuadGraph n) :
    ∀ L (W : List (Fin n)) (c₀ : Bool), W.length = L →
      ∀ x ∈ (splitInterval G W c₀).1, x ∈ W := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro W c₀ hlen x hx
    rw [splitInterval.eq_1] at hx
    by_cases hcond : W.length ≤ 1 ∨ Even W.length
    · simp only [hcond, ↓reduceDIte] at hx; exact hx
    · have hL3 : 3 ≤ L := by
        have h1 : ¬ L ≤ 1 := fun h ↦ hcond (Or.inl (hlen ▸ h))
        have h2 : ¬ Even L := fun h ↦ hcond (Or.inr (hlen ▸ h))
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h2
        omega
      have hne : W.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]; exact List.ne_nil_of_length_pos (by omega)
      have hk_lt : W.idxOf (W.toFinset.max' hne) < W.length :=
        List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (Finset.max'_mem _ _))
      simp only [hcond, ↓reduceDIte] at hx
      by_cases hk0 : W.idxOf (W.toFinset.max' hne) = 0
      · simp only [hk0, ↓reduceDIte] at hx; exact List.mem_of_mem_drop hx
      · simp only [hk0, ↓reduceDIte] at hx
        by_cases hklast : W.idxOf (W.toFinset.max' hne) = W.length - 1
        · simp only [hklast, ↓reduceDIte] at hx; exact List.mem_of_mem_take hx
        · simp only [hklast, ↓reduceDIte] at hx
          by_cases hkeven : Even (W.idxOf (W.toFinset.max' hne))
          · simp only [hkeven, ↓reduceIte] at hx
            have hne₁ : (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.Nonempty := by
              rw [List.toFinset_nonempty_iff]
              exact List.ne_nil_of_length_pos (by simp [List.length_take]; omega)
            have hne₂ : (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.Nonempty := by
              rw [List.toFinset_nonempty_iff]
              exact List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
            by_cases hc : (if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' hne₂ <
                  (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' hne₁
              else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1)
            · simp only [hc, ↓reduceIte] at hx; exact List.mem_of_mem_take hx
            · simp only [hc, ↓reduceIte] at hx; exact List.mem_of_mem_drop hx
          · simp only [hkeven, ↓reduceIte] at hx
            have hne₁ : (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.Nonempty := by
              rw [List.toFinset_nonempty_iff]
              exact List.ne_nil_of_length_pos (by simp [List.length_take]; omega)
            have hne₂ : (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.Nonempty := by
              rw [List.toFinset_nonempty_iff]
              exact List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
            by_cases hc : (if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' hne₂ <
                  (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' hne₁
              else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1)
            · simp only [hc, ↓reduceIte] at hx
              have hk_lt2 : W.idxOf (W.toFinset.max' hne) < L := hlen ▸ hk_lt
              exact List.mem_of_mem_take
                (ih _ (by rw [List.length_take]; omega) _ _ rfl x hx)
            · simp only [hc, ↓reduceIte] at hx
              exact List.mem_of_mem_drop
                (ih _ (by simp only [List.length_drop, hlen]; omega) _ _ rfl x hx)

public theorem splitInterval_length_pos (G : QuadGraph n) :
    ∀ L (W : List (Fin n)) (c₀ : Bool), W.length = L → 1 ≤ W.length →
      1 ≤ (splitInterval G W c₀).1.length := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro W c₀ hlen hpos
    rw [splitInterval.eq_1]
    by_cases hcond : W.length ≤ 1 ∨ Even W.length
    · simp only [hcond, ↓reduceDIte]; exact hpos
    · have hL3 : 3 ≤ L := by
        have h1 : ¬ L ≤ 1 := fun h ↦ hcond (Or.inl (hlen ▸ h))
        have h2 : ¬ Even L := fun h ↦ hcond (Or.inr (hlen ▸ h))
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h2
        omega
      have hne : W.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]; exact List.ne_nil_of_length_pos (by omega)
      have hk_lt : W.idxOf (W.toFinset.max' hne) < W.length :=
        List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (Finset.max'_mem _ _))
      simp only [hcond, ↓reduceDIte]
      by_cases hk0 : W.idxOf (W.toFinset.max' hne) = 0
      · simp only [hk0, ↓reduceDIte, List.length_drop]; omega
      · simp only [hk0, ↓reduceDIte]
        by_cases hklast : W.idxOf (W.toFinset.max' hne) = W.length - 1
        · simp only [hklast, ↓reduceDIte, List.length_take]; omega
        · simp only [hklast, ↓reduceDIte]
          by_cases hkeven : Even (W.idxOf (W.toFinset.max' hne))
          · simp only [hkeven, ↓reduceIte]
            have hne₁ : (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.Nonempty := by
              rw [List.toFinset_nonempty_iff]
              exact List.ne_nil_of_length_pos (by simp [List.length_take]; omega)
            have hne₂ : (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.Nonempty := by
              rw [List.toFinset_nonempty_iff]
              exact List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
            by_cases hc : (if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' hne₂ <
                  (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' hne₁
              else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1)
            · simp only [hc, ↓reduceIte, List.length_take, min_eq_left hk_lt.le]; omega
            · simp only [hc, ↓reduceIte, List.length_drop]; omega
          · simp only [hkeven, ↓reduceIte]
            have hne₁ : (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.Nonempty := by
              rw [List.toFinset_nonempty_iff]
              exact List.ne_nil_of_length_pos (by simp [List.length_take]; omega)
            have hne₂ : (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.Nonempty := by
              rw [List.toFinset_nonempty_iff]
              exact List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
            by_cases hc : (if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' hne₂ <
                  (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' hne₁
              else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1)
            · simp only [hc, ↓reduceIte]
              have hk_lt2 : W.idxOf (W.toFinset.max' hne) < L := hlen ▸ hk_lt
              exact ih _ (by rw [List.length_take]; omega)
                _ _ rfl (by simp only [List.length_take, min_eq_left hk_lt.le]; omega)
            · simp only [hc, ↓reduceIte]
              exact ih _ (by simp only [List.length_drop, hlen]; omega) _ _ rfl
                (by simp only [List.length_drop]; omega)

public theorem splitInterval_replace_vs (G : QuadGraph n) :
    ∀ L (W pfx vs sfx : List (Fin n)) (c₀ c_vs : Bool),
      W.length = L → W = pfx ++ vs ++ sfx → W.Nodup →
      2 ≤ vs.length → Even vs.length →
      splitInterval G W c₀ = (vs, c_vs) →
      splitInterval G (pfx ++ vs.reverse ++ sfx) c₀ = (vs.reverse, c_vs) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro W pfx vs sfx c₀ c_vs hlen hW hnd hvs2 heven_vs hsplit
    let W' := pfx ++ vs.reverse ++ sfx
    have hW'_len : W'.length = W.length := by
      simp only [W', hW, List.length_append, List.length_reverse]
    have hW'_toFinset : W'.toFinset = W.toFinset := by
      ext x; simp only [W', hW, List.mem_toFinset, List.mem_append, List.mem_reverse]
    by_cases hcond : W.length ≤ 1 ∨ Even W.length
    · have hcond' : W'.length ≤ 1 ∨ Even W'.length := hW'_len ▸ hcond
      dsimp only [W'] at hcond'
      rw [splitInterval.eq_1] at hsplit ⊢
      simp only [hcond, ↓reduceDIte] at hsplit
      simp only [hcond', ↓reduceDIte]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsplit
      have hpfx_nil : pfx = [] := by
        have := congrArg List.length hW
        simp only [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hsfx_nil : sfx = [] := by
        have := congrArg List.length hW
        simp only [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hpfx_nil; subst hsfx_nil
      simp only [List.nil_append, List.append_nil]
    · have hcond' : ¬(W'.length ≤ 1 ∨ Even W'.length) := hW'_len ▸ hcond
      dsimp only [W'] at hcond'
      have hL3 : 3 ≤ L := by
        have h1 : ¬ L ≤ 1 := fun h ↦ hcond (Or.inl (hlen ▸ h))
        have h2 : ¬ Even L := fun h ↦ hcond (Or.inr (hlen ▸ h))
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h2
        omega
      have hne : W.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]; exact List.ne_nil_of_length_pos (by omega)
      have hne' : W'.toFinset.Nonempty := hW'_toFinset ▸ hne
      let M := W.toFinset.max' hne
      have hM_eq : W'.toFinset.max' hne' = M := by congr 1
      have hM_mem : M ∈ W := List.mem_toFinset.mp (Finset.max'_mem _ _)
      have hM_not_vs : M ∉ vs := by
        intro hM_vs
        have hk_lt0 : W.idxOf M < W.length := List.idxOf_lt_length_iff.mpr hM_mem
        dsimp only [M] at hk_lt0
        rw [splitInterval.eq_1] at hsplit
        simp only [hcond, ↓reduceDIte] at hsplit
        by_cases hk0 : W.idxOf (W.toFinset.max' hne) = 0
        · simp only [hk0, ↓reduceDIte] at hsplit
          obtain ⟨rfl, _⟩ := Prod.mk.inj hsplit
          have h0 : W[0]'(by omega) = M := by
            have := List.getElem_idxOf hk_lt0
            have h0' : W.idxOf (W.toFinset.max' hne) = 0 := hk0
            simpa [h0'] using this
          rw [← h0] at hM_vs
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hM_vs
          simp only [List.length_drop, List.getElem_drop] at hj hjeq
          have heq := hnd.getElem_inj_iff.mp hjeq
          omega
        · simp only [hk0, ↓reduceDIte] at hsplit
          by_cases hklast : W.idxOf (W.toFinset.max' hne) = W.length - 1
          · simp only [hklast, ↓reduceDIte] at hsplit
            obtain ⟨rfl, _⟩ := Prod.mk.inj hsplit
            have hidx := List.getElem_idxOf hk_lt0
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hM_vs
            simp only [List.length_take, List.getElem_take] at hj hjeq
            have hj2 : j < W.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
            have heq := hnd.getElem_inj_iff.mp (hjeq.trans hidx.symm)
            omega
          · simp only [hklast, ↓reduceDIte] at hsplit
            by_cases hkeven : Even (W.idxOf (W.toFinset.max' hne))
            · simp only [hkeven, ↓reduceIte] at hsplit
              have hne₁ : (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.Nonempty := by
                rw [List.toFinset_nonempty_iff]
                intro h
                have h0 : (W.take (W.idxOf (W.toFinset.max' hne))).length = 0 := by simp [h]
                rw [List.length_take] at h0; omega
              have hne₂ : (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.Nonempty := by
                rw [List.toFinset_nonempty_iff]
                intro h; have h0 : (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).length = 0 := by
                  simp [h]
                rw [List.length_drop] at h0; omega
              by_cases hc : (if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                  (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                  (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' hne₂ <
                    (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' hne₁
                else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1)
              · simp only [hc, ↓reduceIte] at hsplit
                obtain ⟨rfl, _⟩ := Prod.mk.inj hsplit
                have hidx := List.getElem_idxOf hk_lt0
                obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hM_vs
                simp only [List.length_take, List.getElem_take] at hj hjeq
                have heq := hnd.getElem_inj_iff.mp (hjeq.trans hidx.symm)
                have hM_def : M = W.toFinset.max' hne := rfl
                rw [← hM_def] at hj heq
                omega
              · simp only [hc, ↓reduceIte] at hsplit
                obtain ⟨rfl, _⟩ := Prod.mk.inj hsplit
                have hidx := List.getElem_idxOf hk_lt0
                obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hM_vs
                simp only [List.length_drop, List.getElem_drop] at hj hjeq
                have heq := hnd.getElem_inj_iff.mp (hjeq.trans hidx.symm)
                have hM_def : M = W.toFinset.max' hne := rfl
                rw [← hM_def] at heq
                omega
            · simp only [hkeven, ↓reduceIte] at hsplit
              have hne₁ : (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.Nonempty := by
                rw [List.toFinset_nonempty_iff]
                intro h
                have h0 : (W.take (W.idxOf (W.toFinset.max' hne))).length = 0 := by simp [h]
                rw [List.length_take] at h0; omega
              have hne₂ : (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.Nonempty := by
                rw [List.toFinset_nonempty_iff]
                intro h; have h0 : (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).length = 0 := by
                  simp [h]
                rw [List.length_drop] at h0; omega
              by_cases hc : (if (∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1) ∧
                  (∃ v ∈ W.drop (W.idxOf (W.toFinset.max' hne) + 1), G.inDeg v = 1) then
                  (W.drop (W.idxOf (W.toFinset.max' hne) + 1)).toFinset.max' hne₂ <
                    (W.take (W.idxOf (W.toFinset.max' hne))).toFinset.max' hne₁
                else ∃ v ∈ W.take (W.idxOf (W.toFinset.max' hne)), G.inDeg v = 1)
              · simp only [hc, ↓reduceIte] at hsplit
                have hvs_eq : vs = (splitInterval G (W.take (W.idxOf M)) c₀).1 :=
                  (congrArg Prod.fst hsplit).symm
                have hsub := splitInterval_subset G _ _ _ rfl M (hvs_eq ▸ hM_vs)
                have hidx := List.getElem_idxOf hk_lt0
                obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hsub
                simp only [List.length_take, List.getElem_take] at hj hjeq
                have heq := hnd.getElem_inj_iff.mp (hjeq.trans hidx.symm)
                have hM_def : M = W.toFinset.max' hne := rfl
                rw [← hM_def] at heq
                omega
              · simp only [hc, ↓reduceIte] at hsplit
                have hvs_eq : vs = (splitInterval G (W.drop (W.idxOf M + 1))
                    (if (W.idxOf M + 1) % 2 = 0 then c₀ else !c₀)).1 :=
                  (congrArg Prod.fst hsplit).symm
                have hsub := splitInterval_subset G _ _ _ rfl M (hvs_eq ▸ hM_vs)
                have hidx := List.getElem_idxOf hk_lt0
                obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hsub
                simp only [List.length_drop, List.getElem_drop] at hj hjeq
                have heq := hnd.getElem_inj_iff.mp (hjeq.trans hidx.symm)
                have hM_def : M = W.toFinset.max' hne := rfl
                rw [← hM_def] at heq
                omega
      have hM_ps : M ∈ pfx ∨ M ∈ sfx := by
        have := hM_mem
        rw [hW] at this
        simp only [List.mem_append] at this
        rcases this with (hm | hm) | hm
        · exact Or.inl hm
        · exact absurd hm hM_not_vs
        · exact Or.inr hm
      have hk_eq : W'.idxOf M = W.idxOf M := by
        rcases hM_ps with hMp | hMs
        · have hMp' : M ∈ pfx ++ vs.reverse := List.mem_append_left _ hMp
          have hMp'' : M ∈ pfx ++ vs := List.mem_append_left _ hMp
          simp only [W', hW]
          rw [List.idxOf_append_of_mem hMp', List.idxOf_append_of_mem hMp'',
            List.idxOf_append_of_mem hMp, List.idxOf_append_of_mem hMp]
        · have hM_not_pv : M ∉ pfx ++ vs := by
            intro h
            rcases List.mem_append.mp h with h1 | h1
            · rw [hW] at hnd
              exact (List.disjoint_of_nodup_append hnd) (List.mem_append_left _ h1) hMs
            · exact hM_not_vs h1
          have hM_not_pvr : M ∉ pfx ++ vs.reverse := by
            intro h
            rcases List.mem_append.mp h with h1 | h1
            · exact hM_not_pv (List.mem_append_left _ h1)
            · exact hM_not_vs (List.mem_reverse.mp h1)
          simp only [W', hW]
          rw [List.idxOf_append_of_notMem hM_not_pvr, List.idxOf_append_of_notMem hM_not_pv,
            List.length_append, List.length_append, List.length_reverse]
      let k := W.idxOf M
      have hk_lt : k < W.length := List.idxOf_lt_length_iff.mpr hM_mem
      rw [splitInterval.eq_1] at hsplit ⊢
      simp only [hcond, ↓reduceDIte] at hsplit
      simp only [hcond', ↓reduceDIte]
      have hk_eq' : W'.idxOf (W'.toFinset.max' hne') = k := by rw [hM_eq]; exact hk_eq
      by_cases hk0 : k = 0
      · have hk0' : (pfx ++ vs.reverse ++ sfx).idxOf
            ((pfx ++ vs.reverse ++ sfx).toFinset.max' hne') = 0 := hk_eq' ▸ hk0
        have hk0'' : W.idxOf (W.toFinset.max' hne) = 0 := hk0
        simp only [hk0'', ↓reduceDIte] at hsplit
        simp only [hk0', ↓reduceDIte]
        obtain ⟨hdrop, rfl⟩ := Prod.mk.inj hsplit
        have hpfx_ne : pfx ≠ [] := by
          intro hnil; subst hnil
          rcases hM_ps with hMp | hMs
          · cases hMp
          · have h0 : W[0]'(by omega) = M := by
              have := List.getElem_idxOf hk_lt; simpa [k, hk0] using this
            have hW0 : W[0]'(by omega) = vs[0]'(by omega) := by
              simp [hW, List.getElem_append_left (by omega : 0 < vs.length)]
            rw [hW0] at h0
            exact hM_not_vs (h0 ▸ List.getElem_mem (by omega))
        have htake_pfx : (W.drop 1).length = vs.length := by rw [hdrop]
        have hlen_W : W.length = pfx.length + vs.length + sfx.length := by
          rw [hW, List.length_append, List.length_append]
        have hpfx_len : pfx.length = 1 := by
          have := List.length_pos_of_ne_nil hpfx_ne
          rw [List.length_drop] at htake_pfx
          omega
        have hsfx_nil : sfx = [] := by
          rw [List.length_drop] at htake_pfx
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hsfx_nil
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hpfx_len
        subst ha
        simp only [List.cons_append, List.nil_append, List.append_nil, List.drop_succ_cons,
          List.drop_zero]
      · have hk0' : (pfx ++ vs.reverse ++ sfx).idxOf
            ((pfx ++ vs.reverse ++ sfx).toFinset.max' hne') ≠ 0 := hk_eq' ▸ hk0
        have hk0'' : W.idxOf (W.toFinset.max' hne) ≠ 0 := hk0
        simp only [hk0'', ↓reduceDIte] at hsplit
        simp only [hk0', ↓reduceDIte]
        by_cases hklast : k = W.length - 1
        · have hklast' : (pfx ++ vs.reverse ++ sfx).idxOf
              ((pfx ++ vs.reverse ++ sfx).toFinset.max' hne') =
              (pfx ++ vs.reverse ++ sfx).length - 1 := by
            change W'.idxOf (W'.toFinset.max' hne') = W'.length - 1
            rw [hk_eq', hW'_len]; exact hklast
          have hklast'' : W.idxOf (W.toFinset.max' hne) = W.length - 1 := hklast
          simp only [hklast'', ↓reduceDIte] at hsplit
          simp only [hklast', ↓reduceDIte]
          obtain ⟨htake, rfl⟩ := Prod.mk.inj hsplit
          have hlen_W : W.length = pfx.length + vs.length + sfx.length := by
            rw [hW, List.length_append, List.length_append]
          have htake_len : (W.take (W.length - 1)).length = vs.length := by rw [htake]
          rw [List.length_take, min_eq_left (by omega)] at htake_len
          have hpfx_nil : pfx = [] := by
            rcases hM_ps with hMp | hMs
            · have : k < pfx.length := by
                rw [show k = W.idxOf M from rfl, hW,
                  List.idxOf_append_of_mem (List.mem_append_left _ hMp),
                  List.idxOf_append_of_mem hMp]
                exact List.idxOf_lt_length_iff.mpr hMp
              omega
            · have hsfx_pos : 0 < sfx.length :=
                List.length_pos_of_ne_nil (List.ne_nil_of_mem hMs)
              exact List.eq_nil_of_length_eq_zero (by omega)
          subst hpfx_nil
          simp only [List.length_nil, Nat.zero_add] at hlen_W
          have hsfx_len : sfx.length = 1 := by omega
          obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hsfx_len
          subst hb
          simp only [List.nil_append, List.length_append, List.length_cons, List.length_nil,
            Nat.add_one_sub_one, List.take_left']
        · have hklast' : (pfx ++ vs.reverse ++ sfx).idxOf
              ((pfx ++ vs.reverse ++ sfx).toFinset.max' hne') ≠
              (pfx ++ vs.reverse ++ sfx).length - 1 := by
            change W'.idxOf (W'.toFinset.max' hne') ≠ W'.length - 1
            rw [hk_eq', hW'_len]; exact hklast
          have hklast'' : W.idxOf (W.toFinset.max' hne) ≠ W.length - 1 := hklast
          simp only [hklast'', ↓reduceDIte] at hsplit
          simp only [hklast', ↓reduceDIte]
          have htake_eq : ∀ (x : Fin n), x ∈ W'.take k ↔ x ∈ W.take k := by
            intro x
            rcases hM_ps with hMp | hMs
            · have hk_le : k ≤ pfx.length := by
                have := List.idxOf_lt_length_iff.mpr hMp
                have hk_val : k = pfx.idxOf M := by
                  simp only [k, hW]
                  rw [List.idxOf_append_of_mem (List.mem_append_left _ hMp),
                    List.idxOf_append_of_mem hMp]
                omega
              have h1 : W.take k = pfx.take k := by
                simp only [hW, List.append_assoc, List.take_append_of_le_length hk_le]
              have h2 : W'.take k = pfx.take k := by
                simp only [W', List.append_assoc, List.take_append_of_le_length hk_le]
              rw [h1, h2]
            · have hk_ge : pfx.length + vs.length ≤ k := by
                have hM_not_pv : M ∉ pfx ++ vs := by
                  intro h
                  rcases List.mem_append.mp h with h1 | h1
                  · rw [hW] at hnd
                    exact (List.disjoint_of_nodup_append hnd) (List.mem_append_left _ h1) hMs
                  · exact hM_not_vs h1
                have hk_val : k = (pfx ++ vs).length + sfx.idxOf M := by
                  simp only [k, hW]; rw [List.idxOf_append_of_notMem hM_not_pv]
                simp only [List.length_append] at hk_val; omega
              have h1 : W.take k = pfx ++ vs ++ sfx.take (k - (pfx.length + vs.length)) := by
                have hle : (pfx ++ vs).length ≤ k := by rw [List.length_append]; omega
                rw [hW, List.take_append, List.take_of_length_le hle, List.length_append]
              have h2 : W'.take k =
                  pfx ++ vs.reverse ++ sfx.take (k - (pfx.length + vs.length)) := by
                have hle : (pfx ++ vs.reverse).length ≤ k := by
                  rw [List.length_append, List.length_reverse]; omega
                rw [show W' = pfx ++ vs.reverse ++ sfx from rfl, List.take_append,
                  List.take_of_length_le hle, List.length_append, List.length_reverse]
              rw [h1, h2]
              simp only [List.mem_append, List.mem_reverse]
          have hdrop_eq : ∀ (x : Fin n), x ∈ W'.drop (k + 1) ↔ x ∈ W.drop (k + 1) := by
            intro x
            rcases hM_ps with hMp | hMs
            · have hk_le : k + 1 ≤ pfx.length := by
                have := List.idxOf_lt_length_iff.mpr hMp
                have hk_val : k = pfx.idxOf M := by
                  simp only [k, hW]
                  rw [List.idxOf_append_of_mem (List.mem_append_left _ hMp),
                    List.idxOf_append_of_mem hMp]
                omega
              have h1 : W.drop (k + 1) = pfx.drop (k + 1) ++ vs ++ sfx := by
                simp only [hW, List.append_assoc, List.drop_append_of_le_length hk_le]
              have h2 : W'.drop (k + 1) = pfx.drop (k + 1) ++ vs.reverse ++ sfx := by
                simp only [W', List.append_assoc, List.drop_append_of_le_length hk_le]
              rw [h1, h2]
              simp only [List.mem_append, List.mem_reverse]
            · have hk_ge : pfx.length + vs.length ≤ k + 1 := by
                have hM_not_pv : M ∉ pfx ++ vs := by
                  intro h
                  rcases List.mem_append.mp h with h1 | h1
                  · rw [hW] at hnd
                    exact (List.disjoint_of_nodup_append hnd) (List.mem_append_left _ h1) hMs
                  · exact hM_not_vs h1
                have hk_val : k = (pfx ++ vs).length + sfx.idxOf M := by
                  simp only [k, hW]; rw [List.idxOf_append_of_notMem hM_not_pv]
                simp only [List.length_append] at hk_val; omega
              have h1 : W.drop (k + 1) = sfx.drop (k + 1 - (pfx.length + vs.length)) := by
                have hle : (pfx ++ vs).length ≤ k + 1 := by rw [List.length_append]; omega
                rw [hW, List.drop_append, List.drop_of_length_le hle, List.nil_append,
                  List.length_append]
              have h2 : W'.drop (k + 1) = sfx.drop (k + 1 - (pfx.length + vs.length)) := by
                have hle : (pfx ++ vs.reverse).length ≤ k + 1 := by
                  rw [List.length_append, List.length_reverse]; omega
                rw [show W' = pfx ++ vs.reverse ++ sfx from rfl, List.drop_append,
                  List.drop_of_length_le hle, List.nil_append, List.length_append,
                  List.length_reverse]
              rw [h1, h2]
          have htake_fin : (W'.take k).toFinset = (W.take k).toFinset := by
            ext x; simp only [List.mem_toFinset]; exact htake_eq x
          have hdrop_fin : (W'.drop (k + 1)).toFinset = (W.drop (k + 1)).toFinset := by
            ext x; simp only [List.mem_toFinset]; exact hdrop_eq x
          have htake_ex : (∃ v ∈ W'.take k, G.inDeg v = 1) ↔
              (∃ v ∈ W.take k, G.inDeg v = 1) := by simp only [htake_eq]
          have hdrop_ex : (∃ v ∈ W'.drop (k + 1), G.inDeg v = 1) ↔
              (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) := by simp only [hdrop_eq]
          have hne₁ : (W.take k).toFinset.Nonempty := by
            rw [List.toFinset_nonempty_iff]
            intro h; have h0 : (W.take k).length = 0 := by simp [h]
            rw [List.length_take, Nat.min_eq_left hk_lt.le] at h0
            exact absurd h0 hk0
          have hne₂ : (W.drop (k + 1)).toFinset.Nonempty := by
            rw [List.toFinset_nonempty_iff]
            intro h; have h0 : (W.drop (k + 1)).length = 0 := by simp [h]
            rw [List.length_drop] at h0
            have hk_lt2 : k + 1 < W.length := Nat.lt_of_le_of_ne hk_lt (fun h1 ↦ hklast (by omega))
            have hpos2 : 0 < W.length - (k + 1) := Nat.sub_pos_of_lt hk_lt2
            omega
          have hne₁' : (W'.take (W'.idxOf (W'.toFinset.max' hne'))).toFinset.Nonempty := by
            rw [hk_eq', htake_fin]; exact hne₁
          have hne₂' : (W'.drop (W'.idxOf (W'.toFinset.max' hne') + 1)).toFinset.Nonempty := by
            rw [hk_eq', hdrop_fin]; exact hne₂
          have hmax₁ : (W'.take (W'.idxOf (W'.toFinset.max' hne'))).toFinset.max' hne₁' =
              (W.take k).toFinset.max' hne₁ := by
            refine le_antisymm (Finset.max'_le _ hne₁' _ fun x hx ↦ ?_)
              (Finset.max'_le _ hne₁ _ fun x hx ↦ ?_)
            · exact Finset.le_max' _ _ (by rwa [← htake_fin, ← hk_eq'])
            · exact Finset.le_max' _ _ (by rwa [hk_eq', htake_fin])
          have hmax₂ : (W'.drop (W'.idxOf (W'.toFinset.max' hne') + 1)).toFinset.max' hne₂' =
              (W.drop (k + 1)).toFinset.max' hne₂ := by
            refine le_antisymm (Finset.max'_le _ hne₂' _ fun x hx ↦ ?_)
              (Finset.max'_le _ hne₂ _ fun x hx ↦ ?_)
            · exact Finset.le_max' _ _ (by rwa [← hdrop_fin, ← hk_eq'])
            · exact Finset.le_max' _ _ (by rwa [hk_eq', hdrop_fin])
          have hc_eq : (if (∃ v ∈ W'.take (W'.idxOf (W'.toFinset.max' hne')), G.inDeg v = 1) ∧
                (∃ v ∈ W'.drop (W'.idxOf (W'.toFinset.max' hne') + 1), G.inDeg v = 1) then
                (W'.drop (W'.idxOf (W'.toFinset.max' hne') + 1)).toFinset.max' hne₂' <
                  (W'.take (W'.idxOf (W'.toFinset.max' hne'))).toFinset.max' hne₁'
              else ∃ v ∈ W'.take (W'.idxOf (W'.toFinset.max' hne')), G.inDeg v = 1) ↔
              (if (∃ v ∈ W.take k, G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) then
                (W.drop (k + 1)).toFinset.max' hne₂ < (W.take k).toFinset.max' hne₁
              else ∃ v ∈ W.take k, G.inDeg v = 1) := by
            rw [hmax₁, hmax₂]; simp only [hk_eq', htake_ex, hdrop_ex]
          by_cases hkeven : Even k
          · have hkeven' : Even (W'.idxOf (W'.toFinset.max' hne')) := hk_eq' ▸ hkeven
            dsimp only [W'] at hkeven'
            have hkeven'' : Even (W.idxOf (W.toFinset.max' hne)) := hkeven
            simp only [hkeven'', ↓reduceIte] at hsplit
            simp only [hkeven', ↓reduceIte]
            by_cases hc : (if (∃ v ∈ W.take k, G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) then
                (W.drop (k + 1)).toFinset.max' hne₂ < (W.take k).toFinset.max' hne₁
              else ∃ v ∈ W.take k, G.inDeg v = 1)
            · have hc' := hc_eq.mpr hc
              rw [ite_pos' (by convert hc)] at hsplit
              rw [ite_pos']
              · obtain ⟨htake, rfl⟩ := Prod.mk.inj hsplit
                rcases hM_ps with hMp | hMs
                · have hk_le : k ≤ pfx.length := by
                    have := List.idxOf_lt_length_iff.mpr hMp
                    have hk_val : k = pfx.idxOf M := by
                      simp only [k, hW]
                      rw [List.idxOf_append_of_mem (List.mem_append_left _ hMp),
                        List.idxOf_append_of_mem hMp]
                    omega
                  have hsub : W.take k = pfx.take k := by
                    simp only [hW, List.append_assoc, List.take_append_of_le_length hk_le]
                  have hv0 : vs[0]'(by omega) ∈ pfx := by
                    have hv0_vs : vs[0]'(by omega) ∈ vs := List.getElem_mem (by omega)
                    have : vs[0]'(by omega) ∈ W.take k := htake ▸ hv0_vs
                    rw [hsub] at this; exact List.mem_of_mem_take this
                  rw [hW] at hnd
                  exfalso
                  exact (List.disjoint_of_nodup_append (List.nodup_append.mp hnd).1) hv0
                    (List.getElem_mem (by omega))
                · have hk_ge : pfx.length + vs.length ≤ k := by
                    have hM_not_pv : M ∉ pfx ++ vs := by
                      intro h
                      rcases List.mem_append.mp h with h1 | h1
                      · rw [hW] at hnd
                        exact (List.disjoint_of_nodup_append hnd) (List.mem_append_left _ h1) hMs
                      · exact hM_not_vs h1
                    have hk_val : k = (pfx ++ vs).length + sfx.idxOf M := by
                      simp only [k, hW]; rw [List.idxOf_append_of_notMem hM_not_pv]
                    simp only [List.length_append] at hk_val; omega
                  have h1 : W.take k = pfx ++ vs ++ sfx.take (k - (pfx.length + vs.length)) := by
                    have hle : (pfx ++ vs).length ≤ k := by rw [List.length_append]; omega
                    rw [hW, List.take_append, List.take_of_length_le hle, List.length_append]
                  have hlen_t : (W.take k).length = vs.length := by rw [htake]
                  rw [h1, List.length_append, List.length_append] at hlen_t
                  have hp0 : pfx = [] := List.eq_nil_of_length_eq_zero (by omega)
                  have hs0 : sfx.take (k - (pfx.length + vs.length)) = [] :=
                    List.eq_nil_of_length_eq_zero (by omega)
                  subst hp0
                  have h2 : W'.take (W'.idxOf (W'.toFinset.max' hne')) =
                      [] ++ vs.reverse ++ sfx.take (k - (0 + vs.length)) := by
                    have hle : ([] ++ vs.reverse).length ≤ k := by
                      rw [List.nil_append, List.length_reverse]; omega
                    rw [hk_eq']
                    rw [show W' = [] ++ vs.reverse ++ sfx from rfl, List.take_append,
                      List.take_of_length_le hle, List.length_append, List.length_nil,
                      Nat.zero_add, List.length_reverse, Nat.zero_add]
                  congr 1
                  change W'.take (W'.idxOf (W'.toFinset.max' hne')) = vs.reverse
                  simp only [List.length_nil, Nat.zero_add] at hs0
                  rw [h2, Nat.zero_add, hs0, List.nil_append, List.append_nil]
              · exact by convert hc'
            · have hc' : ¬ _ := fun h ↦ hc (hc_eq.mp h)
              rw [ite_neg' (by convert hc)] at hsplit
              rw [ite_neg']
              · obtain ⟨hdrop, rfl⟩ := Prod.mk.inj hsplit
                rcases hM_ps with hMp | hMs
                · have hk_le : k + 1 ≤ pfx.length := by
                    have := List.idxOf_lt_length_iff.mpr hMp
                    have hk_val : k = pfx.idxOf M := by
                      simp only [k, hW]
                      rw [List.idxOf_append_of_mem (List.mem_append_left _ hMp),
                        List.idxOf_append_of_mem hMp]
                    omega
                  have h1 : W.drop (k + 1) = pfx.drop (k + 1) ++ vs ++ sfx := by
                    simp only [hW, List.append_assoc, List.drop_append_of_le_length hk_le]
                  have hlen_d : (W.drop (k + 1)).length = vs.length := by rw [hdrop]
                  rw [h1, List.length_append, List.length_append] at hlen_d
                  have hp0 : pfx.drop (k + 1) = [] := List.eq_nil_of_length_eq_zero (by omega)
                  have hs0 : sfx = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst hs0
                  have h2 : W'.drop (W'.idxOf (W'.toFinset.max' hne') + 1) =
                      pfx.drop (k + 1) ++ vs.reverse ++ [] := by
                    rw [hk_eq']
                    simp only [W', List.append_assoc, List.drop_append_of_le_length hk_le]
                  congr 1
                  · change W'.drop (W'.idxOf (W'.toFinset.max' hne') + 1) = vs.reverse
                    rw [h2, hp0, List.nil_append, List.append_nil]
                  · change (if (W'.idxOf (W'.toFinset.max' hne') + 1) % 2 = 0 then c₀ else !c₀) =
                      if (W.idxOf (W.toFinset.max' hne) + 1) % 2 = 0 then c₀ else !c₀
                    rw [hk_eq']
                · have hk_ge : pfx.length + vs.length ≤ k + 1 := by
                    have hM_not_pv : M ∉ pfx ++ vs := by
                      intro h
                      rcases List.mem_append.mp h with h1 | h1
                      · rw [hW] at hnd
                        exact (List.disjoint_of_nodup_append hnd) (List.mem_append_left _ h1) hMs
                      · exact hM_not_vs h1
                    have hk_val : k = (pfx ++ vs).length + sfx.idxOf M := by
                      simp only [k, hW]; rw [List.idxOf_append_of_notMem hM_not_pv]
                    simp only [List.length_append] at hk_val; omega
                  have hlen_d : (W.drop (k + 1)).length = vs.length := by rw [hdrop]
                  rw [List.length_drop] at hlen_d
                  have h1 : W.drop (k + 1) = sfx.drop (k + 1 - (pfx.length + vs.length)) := by
                    have hle : (pfx ++ vs).length ≤ k + 1 := by rw [List.length_append]; omega
                    rw [hW, List.drop_append, List.drop_of_length_le hle, List.nil_append,
                      List.length_append]
                  have hvs_in_drop : vs = W.drop (k + 1) := hdrop.symm
                  have hdisj : Disjoint (pfx ++ vs).toFinset sfx.toFinset := by
                    rw [hW] at hnd
                    exact Finset.disjoint_iff_ne.mpr fun a ha b hb hab ↦ by
                      subst hab
                      rw [List.mem_toFinset] at ha hb
                      exact List.disjoint_of_nodup_append hnd ha hb
                  have hv0 : vs[0]'(by omega) ∈ sfx := by
                    have : vs[0]'(by omega) ∈ W.drop (k + 1) := by
                      rw [← hvs_in_drop]; exact List.getElem_mem (by omega)
                    rw [h1] at this; exact List.mem_of_mem_drop this
                  exfalso
                  exact (Finset.disjoint_left.mp hdisj)
                    (List.mem_toFinset.mpr (List.mem_append_right _ (List.getElem_mem (by omega))))
                    (List.mem_toFinset.mpr hv0)
              · exact by convert hc'
          · have hkeven' : ¬Even (W'.idxOf (W'.toFinset.max' hne')) := hk_eq' ▸ hkeven
            dsimp only [W'] at hkeven'
            have hkeven'' : ¬Even (W.idxOf (W.toFinset.max' hne)) := hkeven
            simp only [hkeven'', ↓reduceIte] at hsplit
            simp only [hkeven', ↓reduceIte]
            by_cases hc : (if (∃ v ∈ W.take k, G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) then
                (W.drop (k + 1)).toFinset.max' hne₂ < (W.take k).toFinset.max' hne₁
              else ∃ v ∈ W.take k, G.inDeg v = 1)
            · have hc' := hc_eq.mpr hc
              rw [ite_pos' (by convert hc)] at hsplit
              rw [ite_pos']
              · rcases hM_ps with hMp | hMs
                · have hk_le : k ≤ pfx.length := by
                    have := List.idxOf_lt_length_iff.mpr hMp
                    have hk_val : k = pfx.idxOf M := by
                      simp only [k, hW]
                      rw [List.idxOf_append_of_mem (List.mem_append_left _ hMp),
                        List.idxOf_append_of_mem hMp]
                    omega
                  have h1 : W.take k = pfx.take k := by
                    simp only [hW, List.append_assoc, List.take_append_of_le_length hk_le]
                  have hv0_vs : vs[0]'(by omega) ∈ vs := List.getElem_mem (by omega)
                  have hvs_mem : vs[0]'(by omega) ∈ (splitInterval G (W.take k) c₀).1 := by
                    have hfst : (splitInterval G (W.take k) c₀).1 = vs := congrArg Prod.fst hsplit
                    rw [hfst]; exact hv0_vs
                  have hsub := splitInterval_subset G _ _ _ rfl (vs[0]'(by omega)) hvs_mem
                  rw [h1] at hsub
                  rw [hW] at hnd
                  exfalso
                  exact (List.disjoint_of_nodup_append (List.nodup_append.mp hnd).1)
                    (List.mem_of_mem_take hsub)
                    (List.getElem_mem (by omega))
                · have hk_ge : pfx.length + vs.length ≤ k := by
                    have hM_not_pv : M ∉ pfx ++ vs := by
                      intro h
                      rcases List.mem_append.mp h with h1 | h1
                      · rw [hW] at hnd
                        exact (List.disjoint_of_nodup_append hnd) (List.mem_append_left _ h1) hMs
                      · exact hM_not_vs h1
                    have hk_val : k = (pfx ++ vs).length + sfx.idxOf M := by
                      simp only [k, hW]; rw [List.idxOf_append_of_notMem hM_not_pv]
                    simp only [List.length_append] at hk_val; omega
                  have h1 : W.take k = pfx ++ vs ++ sfx.take (k - (pfx.length + vs.length)) := by
                    have hle : (pfx ++ vs).length ≤ k := by rw [List.length_append]; omega
                    rw [hW, List.take_append, List.take_of_length_le hle, List.length_append]
                  have h2 : W'.take (W'.idxOf (W'.toFinset.max' hne')) =
                      pfx ++ vs.reverse ++ sfx.take (k - (pfx.length + vs.length)) := by
                    have hle : (pfx ++ vs.reverse).length ≤ k := by
                      rw [List.length_append, List.length_reverse]; omega
                    rw [hk_eq']
                    rw [show W' = pfx ++ vs.reverse ++ sfx from rfl, List.take_append,
                      List.take_of_length_le hle, List.length_append, List.length_reverse]
                  rw [show (pfx ++ vs.reverse ++ sfx).take _ =
                    W'.take (W'.idxOf (W'.toFinset.max' hne')) from rfl, h2]
                  exact ih (W.take k).length (by rw [List.length_take, hlen]; omega)
                    (W.take k) pfx vs (sfx.take (k - (pfx.length + vs.length))) c₀ c_vs
                    rfl h1 (hnd.sublist (List.take_sublist k W)) hvs2 heven_vs hsplit
              · exact by convert hc'
            · have hc' : ¬ _ := fun h ↦ hc (hc_eq.mp h)
              rw [ite_neg' (by convert hc)] at hsplit
              rw [ite_neg']
              · rcases hM_ps with hMp | hMs
                · have hk_le : k + 1 ≤ pfx.length := by
                    have := List.idxOf_lt_length_iff.mpr hMp
                    have hk_val : k = pfx.idxOf M := by
                      simp only [k, hW]
                      rw [List.idxOf_append_of_mem (List.mem_append_left _ hMp),
                        List.idxOf_append_of_mem hMp]
                    omega
                  have h1 : W.drop (k + 1) = pfx.drop (k + 1) ++ vs ++ sfx := by
                    simp only [hW, List.append_assoc, List.drop_append_of_le_length hk_le]
                  have h2 : W'.drop (W'.idxOf (W'.toFinset.max' hne') + 1) =
                      pfx.drop (k + 1) ++ vs.reverse ++ sfx := by
                    rw [hk_eq']
                    simp only [W', List.append_assoc, List.drop_append_of_le_length hk_le]
                  rw [show (pfx ++ vs.reverse ++ sfx).drop _ =
                    W'.drop (W'.idxOf (W'.toFinset.max' hne') + 1) from rfl, h2]
                  change splitInterval G (pfx.drop (k + 1) ++ vs.reverse ++ sfx)
                    (if (W'.idxOf (W'.toFinset.max' hne') + 1) % 2 = 0 then c₀ else !c₀) =
                    (vs.reverse, c_vs)
                  rw [hk_eq']
                  exact ih (W.drop (k + 1)).length (by rw [List.length_drop, hlen]; omega)
                    (W.drop (k + 1)) (pfx.drop (k + 1)) vs sfx
                    (if (k + 1) % 2 = 0 then c₀ else !c₀) c_vs
                    rfl h1 (hnd.sublist (List.drop_sublist (k + 1) W)) hvs2 heven_vs hsplit
                · have hk_ge : pfx.length + vs.length ≤ k + 1 := by
                    have hM_not_pv : M ∉ pfx ++ vs := by
                      intro h
                      rcases List.mem_append.mp h with h1 | h1
                      · rw [hW] at hnd
                        exact (List.disjoint_of_nodup_append hnd) (List.mem_append_left _ h1) hMs
                      · exact hM_not_vs h1
                    have hk_val : k = (pfx ++ vs).length + sfx.idxOf M := by
                      simp only [k, hW]; rw [List.idxOf_append_of_notMem hM_not_pv]
                    simp only [List.length_append] at hk_val; omega
                  have h1 : W.drop (k + 1) = sfx.drop (k + 1 - (pfx.length + vs.length)) := by
                    have hle : (pfx ++ vs).length ≤ k + 1 := by rw [List.length_append]; omega
                    rw [hW, List.drop_append, List.drop_of_length_le hle, List.nil_append,
                      List.length_append]
                  have hv0_vs : vs[0]'(by omega) ∈ vs := List.getElem_mem (by omega)
                  have hvs_mem : vs[0]'(by omega) ∈ (splitInterval G (W.drop (k + 1))
                      (if (k + 1) % 2 = 0 then c₀ else !c₀)).1 := by
                    have hfst : (splitInterval G (W.drop (k + 1))
                        (if (k + 1) % 2 = 0 then c₀ else !c₀)).1 = vs := congrArg Prod.fst hsplit
                    rw [hfst]; exact hv0_vs
                  have hsub := splitInterval_subset G _ _ _ rfl (vs[0]'(by omega)) hvs_mem
                  rw [h1] at hsub
                  rw [hW] at hnd
                  exfalso
                  exact (List.disjoint_of_nodup_append hnd)
                    (List.mem_append_right _ (List.getElem_mem (by omega)))
                    (List.mem_of_mem_drop hsub)
              · exact by convert hc'

public theorem inDeg_eq_two_of_mid_max {G : QuadGraph n} {W : List (Fin n)} {c₀ : Bool}
    (hnd : W.Nodup) (hpath : IsAltPath G W c₀) (hne : W.toFinset.Nonempty)
    {k : ℕ} (hk0 : 0 < k) (hklast : k + 1 < W.length)
    (hM : W[k] = W.toFinset.max' hne) :
    G.inDeg W[k] = 2 := by
  have h1 : W[k - 1] < W[k] := lt_of_le_of_ne
    (hM ▸ Finset.le_max' _ _ (List.mem_toFinset.mpr (List.getElem_mem (by omega))))
    (fun heq ↦ by
      have := hnd.getElem_inj_iff.mp heq
      omega)
  have h2 : W[k + 1] < W[k] := lt_of_le_of_ne
    (hM ▸ Finset.le_max' _ _ (List.mem_toFinset.mpr (List.getElem_mem (by omega))))
    (fun heq ↦ by
      have := hnd.getElem_inj_iff.mp heq
      omega)
  have he_prev := G.sym _ (hpath.2.2 (k - 1) (by omega))
  have hidx : W[k - 1 + 1] = W[k] := by congr 1; omega
  rw [hidx] at he_prev
  have he_next := hpath.2.2 k (by omega)
  dsimp only [QuadGraph.inDeg]
  rcases Bool.dichotomy (if (k - 1) % 2 = 0 then c₀ else !c₀) with hc_prev | hc_prev <;>
  · have hc_next : (if k % 2 = 0 then c₀ else !c₀) =
        !(if (k - 1) % 2 = 0 then c₀ else !c₀) := by
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm
      · have hm2 : (k - 1) % 2 = 1 := by omega
        simp [hm, hm2]
      · have hm2 : (k - 1) % 2 = 0 := by omega
        simp [hm, hm2]
    rw [hc_prev] at he_prev
    rw [hc_next, hc_prev] at he_next
    simp only [QuadGraph.edgeColor, Bool.not_true, Bool.not_false, ↓reduceIte] at he_prev he_next
    simp at he_prev he_next
    simp [he_prev, he_next, h1, h2]

public theorem splitInterval_rev (G : QuadGraph n) :
    ∀ L (W : List (Fin n)) (c₀ : Bool), W.length = L → W.Nodup → 1 ≤ W.length →
      IsAltPath G W c₀ → (∃ u ∈ W, G.inDeg u = 1) →
      let (vs, c_vs) := splitInterval G W c₀
      Even vs.length →
      splitInterval G W.reverse (if W.length % 2 = 0 then c₀ else !c₀) = (vs.reverse, c_vs) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro W c₀ hlen hnd hpos hpath hex hsplit_even
    let c_rev := if W.length % 2 = 0 then c₀ else !c₀
    have hrev_len : W.reverse.length = W.length := List.length_reverse
    by_cases hcond : W.length ≤ 1 ∨ Even W.length
    · have hcond' : W.reverse.length ≤ 1 ∨ Even W.reverse.length := hrev_len ▸ hcond
      rw [splitInterval.eq_1]
      simp only [hcond', ↓reduceDIte]
      rw [splitInterval.eq_1] at hsplit_even
      simp only [hcond, ↓reduceDIte] at hsplit_even
      have hcond2 : W.length ≤ 1 ∨ Even W.length := hcond
      rcases hcond with hle1 | heven
      · have : W.length = 1 := by omega
        rw [this] at hsplit_even
        exfalso; exact Nat.not_even_one hsplit_even
      · have hm : W.length % 2 = 0 := Nat.even_iff.mp heven
        simp only [hm, ↓reduceIte]
        rw [splitInterval.eq_1]
        simp only [hcond2, ↓reduceDIte]
    · have hcond' : ¬(W.reverse.length ≤ 1 ∨ Even W.reverse.length) := hrev_len ▸ hcond
      have hL3 : 3 ≤ L := by
        have h1 : ¬ L ≤ 1 := fun h ↦ hcond (Or.inl (hlen ▸ h))
        have h2 : ¬ Even L := fun h ↦ hcond (Or.inr (hlen ▸ h))
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h2
        omega
      have hodd : W.length % 2 = 1 := by
        have h2 : ¬ Even L := fun h ↦ hcond (Or.inr (hlen ▸ h))
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h2
        omega
      have hcrev_eq : c_rev = !c₀ := by simp [c_rev, hodd]
      have hne : W.toFinset.Nonempty := by
        rw [List.toFinset_nonempty_iff]; exact List.ne_nil_of_length_pos (by omega)
      have hne' : W.reverse.toFinset.Nonempty := by simpa using hne
      let M := W.toFinset.max' hne
      have hM_eq : W.reverse.toFinset.max' hne' = M := by congr 1; ext x; simp
      have hM_mem : M ∈ W := List.mem_toFinset.mp (Finset.max'_mem _ _)
      let k := W.idxOf M
      have hk_lt : k < W.length := List.idxOf_lt_length_iff.mpr hM_mem
      have hk_rev : W.reverse.idxOf M = W.length - 1 - k := by
        have hidx := List.getElem_idxOf hk_lt
        have hget2 : W.reverse[W.length - 1 - k]'(by simp; omega) = M := by
          rw [List.getElem_reverse]
          have hsub : W.length - 1 - (W.length - 1 - k) = k := by omega
          simp [hsub, k]
        have hlt_rev : W.reverse.idxOf M < W.reverse.length :=
          List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hM_mem)
        have h1 : W.reverse[W.reverse.idxOf M]'hlt_rev = M := List.getElem_idxOf hlt_rev
        exact (List.nodup_reverse.mpr hnd).getElem_inj_iff.mp (h1.trans hget2.symm)
      have hk_rev' : W.reverse.idxOf (W.reverse.toFinset.max' hne') = W.length - 1 - k := by
        rw [hM_eq]; exact hk_rev
      rw [splitInterval.eq_1]
      simp only [hcond', ↓reduceDIte]
      by_cases hk0 : k = 0
      · have hklast' : W.reverse.idxOf (W.reverse.toFinset.max' hne') =
            W.reverse.length - 1 := by rw [hk_rev', hrev_len, hk0, Nat.sub_zero]
        have hk0' : W.reverse.idxOf (W.reverse.toFinset.max' hne') ≠ 0 := by
          rw [hk_rev', hk0]; omega
        simp only [eq_false hk0', eq_true hklast', ↓reduceDIte]
        rw [splitInterval.eq_1]
        have hk0'' : W.idxOf (W.toFinset.max' hne) = 0 := hk0
        simp only [eq_false hcond, eq_true hk0'', ↓reduceDIte]
        rw [hrev_len, List.take_reverse]
        have h1 : W.length - (W.length - 1) = 1 := by omega
        have hc_eq : (if W.length % 2 = 0 then c₀ else !c₀) = !c₀ := hcrev_eq
        rw [h1, hc_eq]
      · by_cases hklast : k = W.length - 1
        · have hk0' : W.reverse.idxOf (W.reverse.toFinset.max' hne') = 0 := by
            rw [hk_rev', hklast]; omega
          simp only [eq_true hk0', ↓reduceDIte]
          rw [splitInterval.eq_1]
          have hk0'' : W.idxOf (W.toFinset.max' hne) ≠ 0 := hk0
          have hklast'' : W.idxOf (W.toFinset.max' hne) = W.length - 1 := hklast
          simp only [eq_false hcond, eq_false hk0'', eq_true hklast'', ↓reduceDIte]
          have hdrop_rev : W.reverse.drop 1 = (W.take (W.length - 1)).reverse := by
            have h := List.take_reverse (xs := W.reverse) (i := W.length - 1)
            simp only [List.reverse_reverse, List.length_reverse] at h
            rw [Nat.sub_sub_self hpos] at h
            exact ((congrArg List.reverse h).trans (List.reverse_reverse _)).symm
          rw [hdrop_rev]
          have hc_eq : (if W.length % 2 = 0 then c₀ else !c₀) = !c₀ := hcrev_eq
          rw [hc_eq]
          simp only [Bool.not_not]
        · have hk0' : W.reverse.idxOf (W.reverse.toFinset.max' hne') ≠ 0 := by
            rw [hk_rev']; omega
          have hklast' : W.reverse.idxOf (W.reverse.toFinset.max' hne') ≠
              W.reverse.length - 1 := by rw [hk_rev', hrev_len]; omega
          simp only [eq_false hk0', eq_false hklast', ↓reduceDIte]
          let k' := W.reverse.idxOf (W.reverse.toFinset.max' hne')
          have hk'_val : k' = W.length - 1 - k := hk_rev'
          have htake_rev : W.reverse.take k' = (W.drop (k + 1)).reverse := by
            rw [List.take_reverse, hk'_val]; congr 2; omega
          have hdrop_rev : W.reverse.drop (k' + 1) = (W.take k).reverse := by
            have h := List.take_reverse (xs := W.reverse) (i := k)
            simp only [List.reverse_reverse, List.length_reverse] at h
            rw [show W.length - k = k' + 1 by omega] at h
            exact ((congrArg List.reverse h).trans (List.reverse_reverse _)).symm
          have hM_inDeg2 : G.inDeg M = 2 := by
            have hget : W[k] = M := List.getElem_idxOf hk_lt
            rw [← hget]
            exact inDeg_eq_two_of_mid_max hnd hpath hne (by omega) (by omega) hget
          have hex_split : (∃ v ∈ W.take k, G.inDeg v = 1) ∨
              (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) := by
            obtain ⟨u, huW, hu1⟩ := hex
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huW
            rcases Nat.lt_trichotomy i k with hlt | heq | hgt
            · left; refine ⟨W[i], ?_, hu1⟩
              exact List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; omega,
                by simp [List.getElem_take]⟩
            · exfalso; subst heq
              have hget : W[k] = M := List.getElem_idxOf hk_lt
              rw [hget, hM_inDeg2] at hu1; omega
            · right; refine ⟨W[i], ?_, hu1⟩
              exact List.mem_iff_getElem.mpr ⟨i - (k + 1), by simp [List.length_drop]; omega,
                by simp [List.getElem_drop]; congr 1; omega⟩
          have hne₁ : (W.take k).toFinset.Nonempty := by
            rw [List.toFinset_nonempty_iff]
            intro h; have h0 : (W.take k).length = 0 := by simp [h]
            rw [List.length_take] at h0; omega
          have hne₂ : (W.drop (k + 1)).toFinset.Nonempty := by
            rw [List.toFinset_nonempty_iff]
            intro h; have h0 : (W.drop (k + 1)).length = 0 := by simp [h]
            rw [List.length_drop] at h0; omega
          have hne₁' : (W.reverse.take k').toFinset.Nonempty := by
            rw [htake_rev]; simpa using hne₂
          have hne₂' : (W.reverse.drop (k' + 1)).toFinset.Nonempty := by
            rw [hdrop_rev]; simpa using hne₁
          have hmax₁' : (W.reverse.take k').toFinset.max' hne₁' =
              (W.drop (k + 1)).toFinset.max' hne₂ := by
            congr 1; rw [htake_rev]; ext x; simp
          have hmax₂' : (W.reverse.drop (k' + 1)).toFinset.max' hne₂' =
              (W.take k).toFinset.max' hne₁ := by
            congr 1; rw [hdrop_rev]; ext x; simp
          have hmax_ne : (W.take k).toFinset.max' hne₁ ≠
              (W.drop (k + 1)).toFinset.max' hne₂ := by
            intro heq
            have hm1 := List.mem_toFinset.mp (Finset.max'_mem _ hne₁)
            have hm2 := List.mem_toFinset.mp (Finset.max'_mem _ hne₂)
            rw [heq] at hm1
            obtain ⟨i₁, hi₁, h1⟩ := List.mem_iff_getElem.mp hm1
            obtain ⟨i₂, hi₂, h2⟩ := List.mem_iff_getElem.mp hm2
            simp only [List.length_take, List.getElem_take] at hi₁ h1
            simp only [List.length_drop, List.getElem_drop] at hi₂ h2
            have := hnd.getElem_inj_iff.mp (h1.trans h2.symm)
            omega
          have hchoose_opp :
              (if (∃ v ∈ W.reverse.take k', G.inDeg v = 1) ∧
                  (∃ v ∈ W.reverse.drop (k' + 1), G.inDeg v = 1) then
                  (W.reverse.drop (k' + 1)).toFinset.max' hne₂' <
                    (W.reverse.take k').toFinset.max' hne₁'
                else ∃ v ∈ W.reverse.take k', G.inDeg v = 1) ↔
              ¬ (if (∃ v ∈ W.take k, G.inDeg v = 1) ∧
                  (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) then
                  (W.drop (k + 1)).toFinset.max' hne₂ < (W.take k).toFinset.max' hne₁
                else ∃ v ∈ W.take k, G.inDeg v = 1) := by
            have h1 : (∃ v ∈ W.reverse.take k', G.inDeg v = 1) ↔
                (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) := by
              rw [htake_rev]; simp only [List.mem_reverse]
            have h2 : (∃ v ∈ W.reverse.drop (k' + 1), G.inDeg v = 1) ↔
                (∃ v ∈ W.take k, G.inDeg v = 1) := by
              rw [hdrop_rev]; simp only [List.mem_reverse]
            simp only [hmax₁', hmax₂', h1, h2]
            rcases hex_split with hp₁ | hp₂
            · by_cases hp₂ : ∃ v ∈ W.drop (k + 1), G.inDeg v = 1
              · simp only [hp₁, hp₂, and_self, ↓reduceIte]
                constructor
                · intro hlt1 hlt2; exact lt_irrefl _ (hlt1.trans hlt2)
                · intro hnot
                  exact lt_of_le_of_ne (le_of_not_gt hnot) hmax_ne
              · simp [hp₁, hp₂]
            · by_cases hp₁ : ∃ v ∈ W.take k, G.inDeg v = 1
              · simp only [hp₁, hp₂, and_self, ↓reduceIte]
                constructor
                · intro hlt1 hlt2; exact lt_irrefl _ (hlt1.trans hlt2)
                · intro hnot
                  exact lt_of_le_of_ne (le_of_not_gt hnot) hmax_ne
              · simp [hp₁, hp₂]
          have hkeven_iff : Even k' ↔ Even k := by
            rw [hk'_val]
            have h1 : Even (W.length - 1) := by
              rw [Nat.even_iff]; have h := hodd; omega
            rw [Nat.even_sub (Nat.le_sub_one_of_lt hk_lt)]
            simp [h1]
          have hk0'' : W.idxOf (W.toFinset.max' hne) ≠ 0 := hk0
          have hklast'' : W.idxOf (W.toFinset.max' hne) ≠ W.length - 1 := hklast
          by_cases hkeven : Even k
          · have hkeven' : Even k' := hkeven_iff.mpr hkeven
            dsimp only [k'] at hkeven'
            have hkeven'' : Even (W.idxOf (W.toFinset.max' hne)) := hkeven
            simp only [hkeven', ↓reduceIte]
            by_cases hc : (if (∃ v ∈ W.take k, G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) then
                (W.drop (k + 1)).toFinset.max' hne₂ < (W.take k).toFinset.max' hne₁
              else ∃ v ∈ W.take k, G.inDeg v = 1)
            · have hc' : ¬ _ := fun h ↦ absurd (hchoose_opp.mp h) (not_not.mpr hc)
              rw [ite_neg']
              · have hmod : (k' + 1) % 2 = 1 := by
                  rw [hk'_val]
                  have h1 : Even k := hkeven
                  have h2 : Odd W.length := Nat.not_even_iff_odd.mp fun h ↦ hcond (Or.inr h)
                  have h3 : Odd (W.length - k) := by
                    rw [Nat.odd_sub hk_lt.le]; simp [h1, h2]
                  rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hk_lt)]
                  exact Nat.odd_iff.mp h3
                have hc_eq : (if W.length % 2 = 0 then c₀ else !c₀) = !c₀ := hcrev_eq
                rw [hc_eq, hdrop_rev]
                have h_rhs : splitInterval G W c₀ = (W.take k, c₀) := by
                  rw [splitInterval.eq_1]
                  simp only [eq_false hcond, eq_false hk0'', eq_false hklast'', ↓reduceDIte]
                  rw [ite_pos' hkeven'', ite_pos']
                  convert hc
                rw [h_rhs]
                have hmod2 : (k' + 1) % 2 = 1 := hmod
                rw [hmod2]
                simp only [one_ne_zero, ↓reduceIte, Bool.not_not]
              · convert hc'
            · have hc' : _ := hchoose_opp.mpr hc
              rw [ite_pos']
              · have hc_eq : (if W.length % 2 = 0 then c₀ else !c₀) = !c₀ := hcrev_eq
                rw [htake_rev, hc_eq]
                have hmod : (k + 1) % 2 = 1 := by obtain ⟨m, hm⟩ := hkeven; omega
                have h_rhs : splitInterval G W c₀ =
                    (W.drop (k + 1), if (k + 1) % 2 = 0 then c₀ else !c₀) := by
                  rw [splitInterval.eq_1]
                  simp only [eq_false hcond, eq_false hk0'', eq_false hklast'', ↓reduceDIte]
                  rw [ite_pos' hkeven'', ite_neg']
                  convert hc
                rw [h_rhs]
                simp only [hmod, one_ne_zero, ↓reduceIte]
              · convert hc'
          · have hkeven' : ¬Even k' := fun h ↦ hkeven (hkeven_iff.mp h)
            dsimp only [k'] at hkeven'
            have hkeven'' : ¬Even (W.idxOf (W.toFinset.max' hne)) := hkeven
            simp only [hkeven', ↓reduceIte]
            by_cases hc : (if (∃ v ∈ W.take k, G.inDeg v = 1) ∧
                (∃ v ∈ W.drop (k + 1), G.inDeg v = 1) then
                (W.drop (k + 1)).toFinset.max' hne₂ < (W.take k).toFinset.max' hne₁
              else ∃ v ∈ W.take k, G.inDeg v = 1)
            · have hc' : ¬ _ := fun h ↦ absurd (hchoose_opp.mp h) (not_not.mpr hc)
              rw [ite_neg']
              · have h1_ex : ∃ v ∈ W.take k, G.inDeg v = 1 := by
                  by_cases h12 : (∃ v ∈ W.take k, G.inDeg v = 1) ∧
                      (∃ v ∈ W.drop (k + 1), G.inDeg v = 1)
                  · exact h12.1
                  · simpa [h12] using hc
                have hk_odd : (W.take k).length % 2 = 1 := by
                  rw [List.length_take, min_eq_left hk_lt.le]
                  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hkeven; omega
                have hmod' : (k' + 1) % 2 = 0 := by
                  rw [hk'_val]
                  have h1 : ¬Even k := hkeven
                  have h2 : ¬Even W.length := fun h ↦ hcond (Or.inr h)
                  have h3 : Even (W.length - k) := by
                    rw [Nat.even_sub hk_lt.le]; simp [h1, h2]
                  rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt hk_lt)]
                  exact Nat.even_iff.mp h3
                have hc_eq : (if W.length % 2 = 0 then c₀ else !c₀) = !c₀ := hcrev_eq
                rw [hc_eq, hdrop_rev]
                have h_rhs : splitInterval G W c₀ = splitInterval G (W.take k) c₀ := by
                  rw [splitInterval.eq_1]
                  simp only [eq_false hcond, eq_false hk0'', eq_false hklast'', ↓reduceDIte]
                  rw [ite_neg' hkeven'', ite_pos']
                  exact by convert hc
                have hsplit_sub : Even (splitInterval G (W.take k) c₀).1.length := by
                  rw [← h_rhs]; exact hsplit_even
                have htake_ge2 : 2 ≤ (W.take k).length := by
                  by_contra hlt2
                  have hlen1 : (W.take k).length = 1 := by
                    rw [List.length_take, min_eq_left hk_lt.le] at hlt2 ⊢
                    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt2))
                      (Nat.pos_of_ne_zero hk0)
                  rw [splitInterval.eq_1] at hsplit_sub
                  simp only [hlen1, le_refl, true_or, ↓reduceDIte] at hsplit_sub
                  exact Nat.not_even_one hsplit_sub
                have hpath_take : IsAltPath G (W.take k) c₀ := by
                  refine ⟨hnd.sublist (List.take_sublist k W), htake_ge2, fun i hi ↦ ?_⟩
                  simp only [List.length_take] at hi
                  simpa [List.getElem_take] using hpath.2.2 i (by omega)
                have hih := ih (W.take k).length (by rw [List.length_take, hlen]; omega)
                  (W.take k) c₀ rfl (hnd.sublist (List.take_sublist k W))
                  (by omega) hpath_take h1_ex hsplit_sub
                simp only [hk_odd, one_ne_zero, ↓reduceIte] at hih
                rw [hmod']
                simp only [↓reduceIte]
                rw [h_rhs]
                exact hih
              · exact by convert hc'
            · have hc' : _ := hchoose_opp.mpr hc
              rw [ite_pos']
              · have h2_ex : ∃ v ∈ W.drop (k + 1), G.inDeg v = 1 := by
                  by_cases h2 : ∃ v ∈ W.drop (k + 1), G.inDeg v = 1
                  · exact h2
                  · exfalso; apply hc
                    rcases hex_split with h1 | h2'
                    · simp [h1, h2]
                    · exact absurd h2' h2
                have hdrop_odd : (W.drop (k + 1)).length % 2 = 1 := by
                  rw [List.length_drop]
                  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hkeven; omega
                have hmod : (k + 1) % 2 = 0 := by
                  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hkeven; omega
                have hc_eq : (if W.length % 2 = 0 then c₀ else !c₀) = !c₀ := hcrev_eq
                rw [htake_rev, hc_eq]
                have h_rhs : splitInterval G W c₀ = splitInterval G (W.drop (k + 1))
                    (if (k + 1) % 2 = 0 then c₀ else !c₀) := by
                  rw [splitInterval.eq_1]
                  simp only [eq_false hcond, eq_false hk0'', eq_false hklast'', ↓reduceDIte]
                  rw [ite_neg' hkeven'', ite_neg']
                  exact by convert hc
                have hsplit_sub : Even (splitInterval G (W.drop (k + 1))
                    (if (k + 1) % 2 = 0 then c₀ else !c₀)).1.length := by
                  rw [← h_rhs]; exact hsplit_even
                have hdrop_ge2 : 2 ≤ (W.drop (k + 1)).length := by
                  by_contra hlt2
                  have hlen1 : (W.drop (k + 1)).length = 1 := by
                    rw [List.length_drop] at hlt2 ⊢; omega
                  rw [splitInterval.eq_1] at hsplit_sub
                  simp only [hlen1, le_refl, true_or, ↓reduceDIte] at hsplit_sub
                  exact Nat.not_even_one hsplit_sub
                have hpath_drop : IsAltPath G (W.drop (k + 1))
                    (if (k + 1) % 2 = 0 then c₀ else !c₀) := by
                  refine ⟨hnd.sublist (List.drop_sublist (k + 1) W), hdrop_ge2, fun i hi ↦ ?_⟩
                  simp only [List.length_drop] at hi
                  have hmod_eq : (if i % 2 = 0 then (if (k + 1) % 2 = 0 then c₀ else !c₀)
                      else !(if (k + 1) % 2 = 0 then c₀ else !c₀)) =
                      (if (k + 1 + i) % 2 = 0 then c₀ else !c₀) := by
                    rcases Nat.mod_two_eq_zero_or_one i with hmi | hmi <;>
                    rcases Nat.mod_two_eq_zero_or_one (k + 1) with hmk | hmk
                    · have hms : (k + 1 + i) % 2 = 0 := by omega
                      simp [hmi, hmk, hms]
                    · have hms : (k + 1 + i) % 2 = 1 := by omega
                      simp [hmi, hmk, hms]
                    · have hms : (k + 1 + i) % 2 = 1 := by omega
                      simp [hmi, hmk, hms]
                    · have hms : (k + 1 + i) % 2 = 0 := by omega
                      simp [hmi, hmk, hms]
                  have he := hpath.2.2 (k + 1 + i) (by omega)
                  simpa [List.getElem_drop, hmod_eq, show k + 1 + i + 1 = k + 1 + (i + 1) by omega]
                    using he
                have hih := ih (W.drop (k + 1)).length (by rw [List.length_drop, hlen]; omega)
                  (W.drop (k + 1)) (if (k + 1) % 2 = 0 then c₀ else !c₀)
                  rfl (hnd.sublist (List.drop_sublist (k + 1) W))
                  (by omega) hpath_drop h2_ex hsplit_sub
                simp only [hdrop_odd, one_ne_zero, ↓reduceIte, hmod, ↓reduceIte] at hih
                simp only [hmod, ↓reduceIte] at h_rhs
                rw [h_rhs]
                exact hih
              · exact by convert hc'

end SplitIntervalHelpers

end Papers.arxiv_1406_0142
