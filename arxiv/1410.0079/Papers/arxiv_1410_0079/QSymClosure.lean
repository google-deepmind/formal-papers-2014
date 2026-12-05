module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Dual immaculate creation
   operators and a dendriform algebra structure on the quasisymmetric functions",
   arXiv:1410.0079v10, https://arxiv.org/abs/1410.0079, DOI:
   https://doi.org/10.4153/CJM-2016-018-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1410_0079.RestrictedOperations

/-!
# Closure of `QSym` under the Six Restricted-Product Operations

Formalizes the splitting lemmas for `NSym.parikhComp` and `NSym.compPartialSums`, the explicit
monomial-basis formulas `qsymMonomial_belgthor_qsymMonomial` and
`qsymMonomial_tvimadur_qsymMonomial`, closure of `NSym.qsymSeriesSubalgebra R` under all six
restricted-product operations (Proposition 3.5, `prop.QSym.closed` and `verlong` Proposition), and
the restricted operations `qsymPrec`, `qsymSucceq`, `qsymPreceq`, `qsymSucc`, `qsymBelgthor`,
`qsymTvimadur`, `qsymDendriformLt`, and `qsymDendriformLe` on `NSym.QSymSeries R` from Darij
Grinberg, *"Dual immaculate creation operators and a dendriform algebra structure on the
quasisymmetric functions"* (`arXiv:1410.0079v10`) under standard Lean axioms.

## Main declarations

- `qsymMonomial_belgthor_qsymMonomial`, `qsymMonomial_tvimadur_qsymMonomial`.
- `prec_mem_qsymSeriesSubalgebra`, `succeq_mem_qsymSeriesSubalgebra`,
  `preceq_mem_qsymSeriesSubalgebra`, `succ_mem_qsymSeriesSubalgebra`,
  `belgthor_mem_qsymSeriesSubalgebra`, `tvimadur_mem_qsymSeriesSubalgebra`.
- `qsymPrec`, `qsymSucceq`, `qsymPreceq`, `qsymSucc`, `qsymBelgthor`, `qsymTvimadur`,
  `qsymDendriformLt`, `qsymDendriformLe`, `qsymBelgthor_assoc`, `qsymTvimadur_assoc`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset

section QSymClosure

private lemma toMultiset_card_eq_monomialDeg (m : ℕ+ →₀ ℕ) :
    m.toMultiset.card = NSym.monomialDeg m := by
  rw [Finsupp.card_toMultiset, NSym.monomialDeg_def, Finsupp.sum]; rfl

private lemma exists_unique_split_deg_le (q : ℕ+ →₀ ℕ) (p : ℕ) (hp : p ≤ NSym.monomialDeg q) :
    ∃! r : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ),
      r.1 + r.2 = q ∧ NSym.monomialDeg r.1 = p ∧ maxSupp r.1 ≤ minSupp r.2 := by
  let l := q.toMultiset.sort (· ≤ ·)
  have hlen : l.length = NSym.monomialDeg q := by
    rw [Multiset.length_sort, toMultiset_card_eq_monomialDeg]
  let l₁ := l.take p; let l₂ := l.drop p
  let m₁ : ℕ+ →₀ ℕ := Multiset.toFinsupp (↑l₁ : Multiset ℕ+)
  let m₂ : ℕ+ →₀ ℕ := Multiset.toFinsupp (↑l₂ : Multiset ℕ+)
  have hl₁_len : l₁.length = p := by simp [l₁, hlen, hp]
  have hm₁_mult : m₁.toMultiset = ↑l₁ := Multiset.toFinsupp.symm_apply_apply (↑l₁ : Multiset ℕ+)
  have hm₂_mult : m₂.toMultiset = ↑l₂ := Multiset.toFinsupp.symm_apply_apply (↑l₂ : Multiset ℕ+)
  have hsum : m₁ + m₂ = q := by
    apply Multiset.toFinsupp.symm.injective; rw [map_add]
    change m₁.toMultiset + m₂.toMultiset = q.toMultiset
    rw [hm₁_mult, hm₂_mult, show (↑l₁ : Multiset ℕ+) + ↑l₂ = ↑(l₁ ++ l₂) from
      (Multiset.coe_add l₁ l₂).symm, List.take_append_drop, Multiset.sort_eq]
  have hdeg : NSym.monomialDeg m₁ = p := by
    rw [← toMultiset_card_eq_monomialDeg, hm₁_mult, Multiset.coe_card, hl₁_len]
  have hle : maxSupp m₁ ≤ minSupp m₂ := by
    rw [maxSupp_le_minSupp_iff]; intro i hi j hj
    obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem (by simpa [m₁] using hi : i ∈ l₁)
    obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem (by simpa [m₂] using hj : j ∈ l₂)
    have hk₁p : k₁ < p := by rwa [hl₁_len] at hk₁
    have hk₂_sum : p + k₂ < l.length := by
      have hk₂' : k₂ < l.length - p := by simpa [l₂] using hk₂
      omega
    have hk₁_l : k₁ < l.length := by omega
    have h1 : l₁[k₁] = l[k₁] := List.getElem_take
    have h2 : l₂[k₂] = l[p + k₂] := List.getElem_drop
    rw [h1, h2]
    exact (Multiset.pairwise_sort q.toMultiset (· ≤ ·)).rel_get_of_le
      (a := ⟨k₁, hk₁_l⟩) (b := ⟨p + k₂, hk₂_sum⟩) (Fin.le_def.mpr (by dsimp; omega))
  refine ⟨(m₁, m₂), ⟨hsum, hdeg, hle⟩, fun ⟨u, v⟩ ⟨huv, hu, hv⟩ ↦ ?_⟩
  have hlsort : (u.toMultiset.sort (· ≤ ·) ++ v.toMultiset.sort (· ≤ ·)) = l := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) ?_
      (Multiset.pairwise_sort q.toMultiset (· ≤ ·)) ?_
    · rw [List.pairwise_append]
      exact ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, fun i hi j hj ↦
        (maxSupp_le_minSupp_iff u v).mp hv i (by simpa using hi) j (by simpa using hj)⟩
    · rw [← Multiset.coe_eq_coe,
        show (↑(u.toMultiset.sort (· ≤ ·) ++ v.toMultiset.sort (· ≤ ·)) : Multiset ℕ+) =
          ↑(u.toMultiset.sort (· ≤ ·)) + ↑(v.toMultiset.sort (· ≤ ·)) from
          Multiset.coe_add _ _, Multiset.sort_eq, Multiset.sort_eq, ← map_add, huv,
        Multiset.sort_eq]
  have hul : (u.toMultiset.sort (· ≤ ·)).length = p := by
    rw [Multiset.length_sort, toMultiset_card_eq_monomialDeg]; exact hu
  have hu_eq : u.toMultiset.sort (· ≤ ·) = l₁ := by
    have := congrArg (List.take p) hlsort
    rwa [List.take_append_of_le_length hul.symm.le, List.take_of_length_le hul.le] at this
  have hv_eq : v.toMultiset.sort (· ≤ ·) = l₂ := by
    have := congrArg (List.drop p) hlsort
    rwa [List.drop_append_of_le_length hul.symm.le, List.drop_of_length_le hul.le,
      List.nil_append] at this
  refine Prod.ext (Multiset.toFinsupp.symm.injective ?_) (Multiset.toFinsupp.symm.injective ?_)
  · change u.toMultiset = m₁.toMultiset; rw [hm₁_mult, ← hu_eq, Multiset.sort_eq]
  · change v.toMultiset = m₂.toMultiset; rw [hm₂_mult, ← hv_eq, Multiset.sort_eq]

private lemma mem_support_sum_single_orderEmb {α : List ℕ+} (k : Fin α.length ↪o ℕ+)
    (i : Fin α.length) :
    k i ∈ (∑ t : Fin α.length, Finsupp.single (k t) α[t.val].val).support := by
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ Finsupp.single_eq_of_ne (k.injective.ne hj.symm))
    (fun h ↦ absurd (mem_univ i) h), Finsupp.single_eq_same]
  exact α[i.val].pos.ne'

private lemma maxSupp_sum_single_orderEmb {n : ℕ} (k : Fin (n + 1) ↪o ℕ+)
    (g : Fin (n + 1) → ℕ) (hg : ∀ i, 0 < g i) :
    maxSupp (∑ i : Fin (n + 1), Finsupp.single (k i) (g i)) = ((k (Fin.last n)).val : ℕ∞) := by
  have hsupp : (∑ i : Fin (n + 1), Finsupp.single (k i) (g i)).support = univ.image k := by
    ext x
    simp only [Finsupp.mem_support_iff, mem_image, mem_univ, true_and, Finsupp.finsetSum_apply]
    refine ⟨fun hx ↦ by_contra fun hnot ↦ hx (Finset.sum_eq_zero fun i _ ↦
      Finsupp.single_eq_of_ne fun h ↦ hnot ⟨i, h.symm⟩), fun ⟨i, hi⟩ ↦ ?_⟩
    rw [← hi, Finset.sum_eq_single i (fun j _ hj ↦ Finsupp.single_eq_of_ne (k.injective.ne hj.symm))
      (fun h ↦ absurd (mem_univ i) h), Finsupp.single_eq_same]
    exact (hg i).ne'
  rw [maxSupp_def, hsupp, Finset.sup_image]; congr 1
  refine le_antisymm (Finset.sup_le fun i _ ↦ (PNat.coe_le_coe _ _).mpr
    (k.monotone (Fin.le_last i))) (Finset.le_sup (f := fun i ↦ (k i).val) (mem_univ _))

private lemma minSupp_sum_single_orderEmb_succ {n : ℕ} (k : Fin (n + 1) ↪o ℕ+)
    (g : Fin (n + 1) → ℕ) (hg : ∀ i, 0 < g i) :
    minSupp (∑ i : Fin (n + 1), Finsupp.single (k i) (g i)) = ((k 0).val : ℕ∞) := by
  have hsupp : (∑ i : Fin (n + 1), Finsupp.single (k i) (g i)).support = univ.image k := by
    ext x
    simp only [Finsupp.mem_support_iff, mem_image, mem_univ, true_and, Finsupp.finsetSum_apply]
    refine ⟨fun hx ↦ by_contra fun hnot ↦ hx (Finset.sum_eq_zero fun i _ ↦
      Finsupp.single_eq_of_ne fun h ↦ hnot ⟨i, h.symm⟩), fun ⟨i, hi⟩ ↦ ?_⟩
    rw [← hi, Finset.sum_eq_single i (fun j _ hj ↦ Finsupp.single_eq_of_ne (k.injective.ne hj.symm))
      (fun h ↦ absurd (mem_univ i) h), Finsupp.single_eq_same]
    exact (hg i).ne'
  rw [minSupp_def, hsupp, Finset.inf_image]
  refine le_antisymm (Finset.inf_le (mem_univ 0)) (Finset.le_inf fun i _ ↦ ?_)
  exact ENat.natCast_le_natCast.mpr ((PNat.coe_le_coe _ _).mpr (k.monotone (Fin.zero_le i)))

private lemma fin_addCases_strictMono {a b : ℕ} (f : Fin a → ℕ+) (g : Fin b → ℕ+)
    (hf : StrictMono f) (hg : StrictMono g) (hfg : ∀ i j, f i < g j) :
    StrictMono (Fin.addCases f g) := by
  intro i j hij
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ h ↦ ?_) (fun j₂ _ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ h ↦ ?_) (fun j₂ h ↦ ?_) j) i hij
  · simp only [Fin.addCases_left]; exact hf (Fin.lt_def.mp h)
  · simp only [Fin.addCases_left, Fin.addCases_right]; exact hfg i₁ j₂
  · exfalso; rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h; omega
  · simp only [Fin.addCases_right]
    exact hg (Fin.lt_def.mpr (by rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at h; omega))

private lemma parikhComp_add_append_aux (α β : List ℕ+) (k₁ : Fin α.length ↪o ℕ+)
    (k₂ : Fin β.length ↪o ℕ+) (hlt : ∀ i j, k₁ i < k₂ j) :
    NSym.parikhComp ((∑ i : Fin α.length, Finsupp.single (k₁ i) α[i.val].val) +
      ∑ j : Fin β.length, Finsupp.single (k₂ j) β[j.val].val) = α ++ β := by
  let e : Fin (α.length + β.length) ≃o Fin (α ++ β).length :=
    Fin.castOrderIso (List.length_append (as := α) (bs := β)).symm
  let k : Fin (α ++ β).length ↪o ℕ+ :=
    e.symm.toOrderEmbedding.trans (OrderEmbedding.ofStrictMono (Fin.addCases k₁ k₂)
      (fin_addCases_strictMono k₁ k₂ k₁.strictMono k₂.strictMono hlt))
  have hsum : (∑ t : Fin (α ++ β).length, Finsupp.single (k t) (α ++ β)[t.val].val) =
      (∑ i : Fin α.length, Finsupp.single (k₁ i) α[i.val].val) +
        ∑ j : Fin β.length, Finsupp.single (k₂ j) β[j.val].val := by
    rw [← Equiv.sum_comp e.toEquiv, Fin.sum_univ_add]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Finsupp.single (k (e (Fin.castAdd β.length i)))
        (α ++ β)[(e (Fin.castAdd β.length i)).val].val = _
      have hki : k (e (Fin.castAdd β.length i)) = k₁ i := by
        simp [k, RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.addCases_left]
      have hgi : (α ++ β)[(e (Fin.castAdd β.length i)).val] = α[i.val] :=
        List.getElem_append_left i.isLt
      rw [hki, hgi]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Finsupp.single (k (e (Fin.natAdd α.length j)))
        (α ++ β)[(e (Fin.natAdd α.length j)).val].val = _
      have hkj : k (e (Fin.natAdd α.length j)) = k₂ j := by
        simp [k, RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.addCases_right]
      have hgj : (α ++ β)[(e (Fin.natAdd α.length j)).val] = β[j.val] := by
        simp [e, List.getElem_append_right (Nat.le_add_right α.length j.val)]
      rw [hkj, hgj]
  rw [← hsum, NSym.parikhComp_sum_single]

private lemma mem_support_of_eq {m s : ℕ+ →₀ ℕ} {x : ℕ+} (h : m = s) (hx : x ∈ s.support) :
    x ∈ m.support := h ▸ hx

private lemma parikhComp_split_maxSupp_lt {m₁ m₂ : ℕ+ →₀ ℕ} (h : maxSupp m₁ < minSupp m₂) :
    NSym.parikhComp (m₁ + m₂) = NSym.parikhComp m₁ ++ NSym.parikhComp m₂ := by
  obtain ⟨k₁, hm₁, _⟩ := NSym.existsUnique_orderEmb_of_parikhComp_eq (m := m₁) rfl
  obtain ⟨k₂, hm₂, _⟩ := NSym.existsUnique_orderEmb_of_parikhComp_eq (m := m₂) rfl
  have hlt (i : Fin (NSym.parikhComp m₁).length) (j : Fin (NSym.parikhComp m₂).length) :
      k₁ i < k₂ j :=
    (maxSupp_lt_minSupp_iff m₁ m₂).mp h (k₁ i)
      (mem_support_of_eq hm₁ (mem_support_sum_single_orderEmb k₁ i))
      (k₂ j) (mem_support_of_eq hm₂ (mem_support_sum_single_orderEmb k₂ j))
  conv_lhs => rw [hm₁, hm₂]
  exact parikhComp_add_append_aux (NSym.parikhComp m₁) (NSym.parikhComp m₂) k₁ k₂ hlt

private lemma nearConcat_append_singleton_cons (u : List ℕ+) (a b : ℕ+) (v : List ℕ+) :
    NSym.nearConcat (u ++ [a]) (b :: v) = u ++ (a + b) :: v := by
  induction u with
  | nil => exact NSym.nearConcat_singleton_cons a b v
  | cons c t ih =>
      simp only [List.cons_append]
      cases t with
      | nil =>
          change c :: NSym.nearConcat [a] (b :: v) = _
          rw [NSym.nearConcat_singleton_cons]; rfl
      | cons d t' =>
          change c :: NSym.nearConcat ((d :: t') ++ [a]) (b :: v) = _
          rw [ih]

private lemma parikhComp_add_nearConcat_aux (u : List ℕ+) (a b : ℕ+) (v : List ℕ+)
    (k₁ : Fin (u ++ [a]).length ↪o ℕ+) (k₂ : Fin (b :: v).length ↪o ℕ+)
    (hjoin : k₁ ⟨u.length, by simp⟩ = k₂ 0) :
    NSym.parikhComp ((∑ i : Fin (u ++ [a]).length, Finsupp.single (k₁ i) (u ++ [a])[i.val].val) +
      ∑ j : Fin (b :: v).length, Finsupp.single (k₂ j) (b :: v)[j.val].val) =
      u ++ (a + b) :: v := by
  let eL : Fin (u.length + 1) ≃o Fin (u ++ [a]).length := Fin.castOrderIso (by simp)
  let eR : Fin (v.length + 1) ≃o Fin (b :: v).length := Fin.castOrderIso (by simp)
  let k₁' : Fin (u.length + 1) ↪o ℕ+ := eL.toOrderEmbedding.trans k₁
  let k₂' : Fin (v.length + 1) ↪o ℕ+ := eR.toOrderEmbedding.trans k₂
  have hj : k₁' (Fin.last u.length) = k₂' 0 := by simpa [k₁', k₂', eL, eR, Fin.last] using hjoin
  let kL : Fin u.length ↪o ℕ+ :=
    OrderEmbedding.ofStrictMono (fun i ↦ k₁' i.castSucc) (fun _ _ h ↦ k₁'.strictMono h)
  let kR : Fin (v.length + 1) ↪o ℕ+ := k₂'
  have hlt (i : Fin u.length) (j : Fin (v.length + 1)) : kL i < kR j :=
    lt_of_lt_of_le (k₁'.strictMono (Fin.castSucc_lt_last i))
      (hj ▸ k₂'.monotone (Fin.zero_le j))
  have hm₁ : (∑ i : Fin (u ++ [a]).length, Finsupp.single (k₁ i) (u ++ [a])[i.val].val) =
      (∑ i : Fin u.length, Finsupp.single (kL i) u[i.val].val) +
        Finsupp.single (k₂' 0) a.val := by
    rw [← Equiv.sum_comp eL.toEquiv, Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Finsupp.single (k₁ (eL i.castSucc)) (u ++ [a])[(eL i.castSucc).val].val = _
      have hu : (u ++ [a])[(eL i.castSucc).val] = u[i.val] :=
        List.getElem_append_left i.isLt
      rw [hu]; rfl
    · change Finsupp.single (k₁ (eL (Fin.last u.length)))
        (u ++ [a])[(eL (Fin.last u.length)).val].val = _
      have ha : (u ++ [a])[(eL (Fin.last u.length)).val] = a := by
        simp [eL, Fin.last, List.getElem_append_right]
      rw [ha, show k₁ (eL (Fin.last u.length)) = k₁' (Fin.last u.length) from rfl]
      exact congrArg (Finsupp.single · a.val) hj
  have hm₂ : (∑ j : Fin (b :: v).length, Finsupp.single (k₂ j) (b :: v)[j.val].val) =
      Finsupp.single (k₂' 0) b.val +
        ∑ j : Fin v.length, Finsupp.single (k₂' j.succ) v[j.val].val := by
    rw [← Equiv.sum_comp eR.toEquiv, Fin.sum_univ_succ]; congr 1
  let eW : Fin (u.length + (v.length + 1)) ≃o Fin (u ++ (a + b) :: v).length :=
    Fin.castOrderIso (by simp)
  let k : Fin (u ++ (a + b) :: v).length ↪o ℕ+ :=
    eW.symm.toOrderEmbedding.trans (OrderEmbedding.ofStrictMono (Fin.addCases kL kR)
      (fin_addCases_strictMono kL kR kL.strictMono kR.strictMono hlt))
  have hsum : (∑ t : Fin (u ++ (a + b) :: v).length,
        Finsupp.single (k t) (u ++ (a + b) :: v)[t.val].val) =
      (∑ i : Fin u.length, Finsupp.single (kL i) u[i.val].val) +
        (Finsupp.single (k₂' 0) (a + b).val +
          ∑ j : Fin v.length, Finsupp.single (k₂' j.succ) v[j.val].val) := by
    rw [← Equiv.sum_comp eW.toEquiv, Fin.sum_univ_add]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Finsupp.single (k (eW (Fin.castAdd (v.length + 1) i)))
        (u ++ (a + b) :: v)[(eW (Fin.castAdd (v.length + 1) i)).val].val = _
      have hki : k (eW (Fin.castAdd (v.length + 1) i)) = kL i := by
        simp [k, RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono, Fin.addCases_left]
      have hgi : (u ++ (a + b) :: v)[(eW (Fin.castAdd (v.length + 1) i)).val] = u[i.val] :=
        List.getElem_append_left i.isLt
      rw [hki, hgi]
    · rw [Fin.sum_univ_succ]; congr 1
      · change Finsupp.single (k (eW (Fin.natAdd u.length 0)))
          (u ++ (a + b) :: v)[(eW (Fin.natAdd u.length 0)).val].val = _
        have hk0 : k (eW (Fin.natAdd u.length 0)) = k₂' 0 := by
          simp [k, RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono,
            Fin.addCases_right, kR]
        have hg0 : (u ++ (a + b) :: v)[(eW (Fin.natAdd u.length 0)).val] = a + b := by
          simp [eW, List.getElem_append_right]
        rw [hk0, hg0]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change Finsupp.single (k (eW (Fin.natAdd u.length j.succ)))
          (u ++ (a + b) :: v)[(eW (Fin.natAdd u.length j.succ)).val].val = _
        have hkj : k (eW (Fin.natAdd u.length j.succ)) = k₂' j.succ := by
          simp [k, RelEmbedding.trans_apply, OrderEmbedding.coe_ofStrictMono,
            Fin.addCases_right, kR]
        have hgj : (u ++ (a + b) :: v)[(eW (Fin.natAdd u.length j.succ)).val] = v[j.val] := by
          have h1 : u.length ≤ (eW (Fin.natAdd u.length j.succ)).val := by simp [eW]
          rw [List.getElem_append_right h1]
          simp [eW]
        rw [hkj, hgj]
  have hadd : (∑ i : Fin (u ++ [a]).length, Finsupp.single (k₁ i) (u ++ [a])[i.val].val) +
      ∑ j : Fin (b :: v).length, Finsupp.single (k₂ j) (b :: v)[j.val].val =
      ∑ t : Fin (u ++ (a + b) :: v).length,
        Finsupp.single (k t) (u ++ (a + b) :: v)[t.val].val := by
    rw [hm₁, hm₂, hsum, PNat.add_coe, Finsupp.single_add]; abel
  rw [hadd, NSym.parikhComp_sum_single]

private lemma parikhComp_split_maxSupp_eq {m₁ m₂ : ℕ+ →₀ ℕ} (hm1 : m₁ ≠ 0) (hm2 : m₂ ≠ 0)
    (h : maxSupp m₁ = minSupp m₂) :
    NSym.parikhComp (m₁ + m₂) = NSym.nearConcat (NSym.parikhComp m₁) (NSym.parikhComp m₂) := by
  obtain ⟨u, a, hu⟩ := (List.eq_nil_or_concat (NSym.parikhComp m₁)).resolve_left (by simp [hm1])
  rcases List.exists_cons_of_ne_nil (show NSym.parikhComp m₂ ≠ [] by simp [hm2]) with ⟨b, v, hv⟩
  rw [List.concat_eq_append] at hu
  obtain ⟨k₁, hm₁, _⟩ := NSym.existsUnique_orderEmb_of_parikhComp_eq hu
  obtain ⟨k₂, hm₂, _⟩ := NSym.existsUnique_orderEmb_of_parikhComp_eq hv
  let eL : Fin (u.length + 1) ≃o Fin (u ++ [a]).length := Fin.castOrderIso (by simp)
  let k₁' : Fin (u.length + 1) ↪o ℕ+ := eL.toOrderEmbedding.trans k₁
  have hmax1 : maxSupp m₁ = ((k₁ ⟨u.length, by simp⟩).val : ℕ∞) := by
    have hm1' : m₁ = ∑ i : Fin (u.length + 1),
        Finsupp.single (k₁' i) (u ++ [a])[(eL i).val].val := by
      rw [hm₁, ← Equiv.sum_comp eL.toEquiv]; rfl
    rw [hm1', maxSupp_sum_single_orderEmb k₁' _ fun i ↦ (u ++ [a])[(eL i).val].pos]; rfl
  let eR : Fin (v.length + 1) ≃o Fin (b :: v).length := Fin.castOrderIso (by simp)
  let k₂' : Fin (v.length + 1) ↪o ℕ+ := eR.toOrderEmbedding.trans k₂
  have hmin2 : minSupp m₂ = ((k₂ 0).val : ℕ∞) := by
    have hm2' : m₂ = ∑ j : Fin (v.length + 1),
        Finsupp.single (k₂' j) (b :: v)[(eR j).val].val := by
      rw [hm₂, ← Equiv.sum_comp eR.toEquiv]; rfl
    rw [hm2', minSupp_sum_single_orderEmb_succ k₂' _ fun j ↦ (b :: v)[(eR j).val].pos]; rfl
  have hjoin : k₁ ⟨u.length, by simp⟩ = k₂ 0 :=
    PNat.eq (ENat.natCast_inj.mp (hmax1.symm.trans (h.trans hmin2)))
  rw [hu, hv, nearConcat_append_singleton_cons, hm₁, hm₂]
  exact parikhComp_add_nearConcat_aux u a b v k₁ k₂ hjoin

private lemma compPartialSums_split_sub {p : ℕ} {A₁ B₁ A₂ B₂ : Finset ℕ}
    (hA₁ : A₁ ⊆ Ico 1 p) (hA₂ : A₂ ⊆ Ico 1 p) (hB₁ : ∀ y ∈ B₁, 0 < y)
    (hU : A₁ ∪ B₁.image (p + ·) ⊆ A₂ ∪ B₂.image (p + ·)) : A₁ ⊆ A₂ ∧ B₁ ⊆ B₂ := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hxlt := (mem_Ico.mp (hA₁ hx)).2
    rcases mem_union.mp (hU (mem_union_left _ hx)) with h | h
    · exact h
    · rcases mem_image.mp h with ⟨_, _, _⟩; omega
  · have hy0 := hB₁ y hy
    rcases mem_union.mp (hU (mem_union_right _ (mem_image_of_mem _ hy))) with h | h
    · have := (mem_Ico.mp (hA₂ h)).2; omega
    · rcases mem_image.mp h with ⟨z, hz, hz_eq⟩; exact (Nat.add_left_cancel hz_eq) ▸ hz

private lemma compPartialSums_split_cancel {p : ℕ} {A₁ B₁ A₂ B₂ : Finset ℕ}
    (hA₁ : A₁ ⊆ Ico 1 p) (hA₂ : A₂ ⊆ Ico 1 p)
    (hB₁ : ∀ y ∈ B₁, 0 < y) (hB₂ : ∀ y ∈ B₂, 0 < y)
    (hU : A₁ ∪ B₁.image (p + ·) = A₂ ∪ B₂.image (p + ·)) : A₁ = A₂ ∧ B₁ = B₂ :=
  let h1 := compPartialSums_split_sub hA₁ hA₂ hB₁ hU.subset
  let h2 := compPartialSums_split_sub hA₂ hA₁ hB₂ hU.symm.subset
  ⟨Subset.antisymm h1.1 h2.1, Subset.antisymm h1.2 h2.2⟩

private lemma exists_unique_split_append_of_parikhComp {α β : List ℕ+} {q : ℕ+ →₀ ℕ}
    (hq : NSym.parikhComp q = α ++ β) :
    ∃! p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ),
      p.1 + p.2 = q ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β ∧
        maxSupp p.1 < minSupp p.2 := by
  by_cases hα : α = []
  · subst hα; refine ⟨(0, q), ⟨zero_add q, NSym.parikhComp_zero, hq, by
        simpa [maxSupp_zero] using pos_minSupp q⟩,
      fun ⟨u, v⟩ ⟨huv, hu, _, _⟩ ↦ ?_⟩
    obtain rfl : u = 0 := NSym.parikhComp_eq_nil_iff.mp hu
    exact Prod.ext rfl (by simpa using huv)
  by_cases hβ : β = []
  · subst hβ; refine ⟨(q, 0), ⟨add_zero q, by simpa using hq, NSym.parikhComp_zero, by
        simpa [minSupp_zero] using maxSupp_lt_top q⟩, fun ⟨u, v⟩ ⟨huv, _, hv, _⟩ ↦ ?_⟩
    obtain rfl : v = 0 := NSym.parikhComp_eq_nil_iff.mp hv
    exact Prod.ext (by simpa using huv) rfl
  have hdeg : NSym.compWeight α ≤ NSym.monomialDeg q := by
    rw [← NSym.compWeight_parikhComp, hq, NSym.compWeight_append]; omega
  obtain ⟨r₀, ⟨hr0_sum, hr0_deg, hr0_le⟩, hr0_uniq⟩ :=
    exists_unique_split_deg_le q (NSym.compWeight α) hdeg
  have hr0_deg2 : NSym.monomialDeg r₀.2 = NSym.compWeight β := by
    have := NSym.monomialDeg_add r₀.1 r₀.2 ▸ congrArg NSym.monomialDeg hr0_sum
    rw [← NSym.compWeight_parikhComp q, hq, NSym.compWeight_append] at this; omega
  have hr0_1ne : r₀.1 ≠ 0 := fun h0 ↦ hα (NSym.compWeight_eq_zero_iff.mp (by
    rw [← hr0_deg, h0, NSym.monomialDeg_zero]))
  have hr0_2ne : r₀.2 ≠ 0 := fun h0 ↦ hβ (NSym.compWeight_eq_zero_iff.mp (by
    rw [← hr0_deg2, h0, NSym.monomialDeg_zero]))
  have hr0_lt : maxSupp r₀.1 < minSupp r₀.2 := by
    by_contra hnot
    have hd := congrArg (fun m ↦ NSym.compPartialSums (NSym.parikhComp m)) hr0_sum
    rw [parikhComp_split_maxSupp_eq hr0_1ne hr0_2ne (le_antisymm hr0_le (not_lt.mp hnot)), hq,
      NSym.compPartialSums_append hα hβ, NSym.compPartialSums_nearConcat,
      NSym.compWeight_parikhComp, hr0_deg] at hd
    have hmem : NSym.compWeight α ∈ NSym.compPartialSums (NSym.parikhComp r₀.1) ∪
        (NSym.compPartialSums (NSym.parikhComp r₀.2)).image (NSym.compWeight α + ·) := by
      rw [hd]; simp
    rcases mem_union.mp hmem with h1 | h2
    · have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ h1)).2
      rw [NSym.compWeight_parikhComp, hr0_deg] at this; omega
    · rcases mem_image.mp h2 with ⟨z, hz, _⟩
      have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ hz)).1; omega
  have hd_eq := congrArg (fun m ↦ NSym.compPartialSums (NSym.parikhComp m)) hr0_sum
  rw [parikhComp_split_maxSupp_lt hr0_lt, hq, NSym.compPartialSums_append hα hβ,
    NSym.compPartialSums_append (by simp [hr0_1ne]) (by simp [hr0_2ne]),
    NSym.compWeight_parikhComp, hr0_deg] at hd_eq
  have hnot_mem {γ δ : List ℕ+} (hγ : NSym.compWeight γ = NSym.compWeight α) :
      NSym.compWeight α ∉ NSym.compPartialSums γ ∪
        (NSym.compPartialSums δ).image (NSym.compWeight α + ·) := by
    intro hm; rcases mem_union.mp hm with h | h
    · have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ h)).2; omega
    · rcases mem_image.mp h with ⟨z, hz, _⟩
      have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ hz)).1; omega
  have hswap (A B : Finset ℕ) :
      A ∪ insert (NSym.compWeight α) B = insert (NSym.compWeight α) (A ∪ B) := by
    ext z; simp only [mem_union, mem_insert]; tauto
  have hd_union := congrArg (·.erase (NSym.compWeight α)) hd_eq
  rw [hswap, hswap, erase_insert (hnot_mem (by rw [NSym.compWeight_parikhComp, hr0_deg])),
    erase_insert (hnot_mem rfl)] at hd_union
  obtain ⟨hd1, hd2⟩ := compPartialSums_split_cancel
    ((NSym.compPartialSums_subset_Ico _).trans (by rw [NSym.compWeight_parikhComp, hr0_deg]))
    (NSym.compPartialSums_subset_Ico α)
    (fun y hy ↦ (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ hy)).1)
    (fun y hy ↦ (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ hy)).1) hd_union
  have hr1 : NSym.parikhComp r₀.1 = α :=
    NSym.eq_of_compWeight_eq_of_compPartialSums_eq
      (by rw [NSym.compWeight_parikhComp, hr0_deg]) hd1
  have hr2 : NSym.parikhComp r₀.2 = β :=
    NSym.eq_of_compWeight_eq_of_compPartialSums_eq
      (by rw [NSym.compWeight_parikhComp, hr0_deg2]) hd2
  exact ⟨r₀, ⟨hr0_sum, hr1, hr2, hr0_lt⟩, fun ⟨u, v⟩ ⟨huv, hu, _, hlt_uv⟩ ↦
    hr0_uniq (u, v) ⟨huv, by rw [← NSym.compWeight_parikhComp, hu], hlt_uv.le⟩⟩

private lemma exists_unique_split_nearConcat_of_parikhComp {α β : List ℕ+} (hα : α ≠ [])
    (hβ : β ≠ []) {q : ℕ+ →₀ ℕ} (hq : NSym.parikhComp q = NSym.nearConcat α β) :
    ∃! p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ),
      p.1 + p.2 = q ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β ∧
        maxSupp p.1 = minSupp p.2 := by
  have hdeg : NSym.compWeight α ≤ NSym.monomialDeg q := by
    rw [← NSym.compWeight_parikhComp, hq, NSym.compWeight_nearConcat]; omega
  obtain ⟨r₀, ⟨hr0_sum, hr0_deg, hr0_le⟩, hr0_uniq⟩ :=
    exists_unique_split_deg_le q (NSym.compWeight α) hdeg
  have hr0_deg2 : NSym.monomialDeg r₀.2 = NSym.compWeight β := by
    have := NSym.monomialDeg_add r₀.1 r₀.2 ▸ congrArg NSym.monomialDeg hr0_sum
    rw [← NSym.compWeight_parikhComp q, hq, NSym.compWeight_nearConcat] at this; omega
  have hr0_1ne : r₀.1 ≠ 0 := fun h0 ↦ hα (NSym.compWeight_eq_zero_iff.mp (by
    rw [← hr0_deg, h0, NSym.monomialDeg_zero]))
  have hr0_2ne : r₀.2 ≠ 0 := fun h0 ↦ hβ (NSym.compWeight_eq_zero_iff.mp (by
    rw [← hr0_deg2, h0, NSym.monomialDeg_zero]))
  have hr0_eq : maxSupp r₀.1 = minSupp r₀.2 := by
    rcases lt_or_eq_of_le hr0_le with hlt | heq
    · exfalso; have hd := congrArg (fun m ↦ NSym.compPartialSums (NSym.parikhComp m)) hr0_sum
      rw [parikhComp_split_maxSupp_lt hlt, hq, NSym.compPartialSums_nearConcat,
        NSym.compPartialSums_append (by simp [hr0_1ne]) (by simp [hr0_2ne]),
        NSym.compWeight_parikhComp, hr0_deg] at hd
      have hmem : NSym.compWeight α ∈ NSym.compPartialSums α ∪
          (NSym.compPartialSums β).image (NSym.compWeight α + ·) := by rw [← hd]; simp
      rcases mem_union.mp hmem with h1 | h2
      · exact absurd (mem_Ico.mp (NSym.compPartialSums_subset_Ico α h1)).2 (lt_irrefl _)
      · rcases mem_image.mp h2 with ⟨z, hz, _⟩
        have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico β hz)).1; omega
    · exact heq
  have hd_eq := congrArg (fun m ↦ NSym.compPartialSums (NSym.parikhComp m)) hr0_sum
  rw [parikhComp_split_maxSupp_eq hr0_1ne hr0_2ne hr0_eq, hq, NSym.compPartialSums_nearConcat,
    NSym.compPartialSums_nearConcat, NSym.compWeight_parikhComp, hr0_deg] at hd_eq
  obtain ⟨hd1, hd2⟩ := compPartialSums_split_cancel
    ((NSym.compPartialSums_subset_Ico _).trans (by rw [NSym.compWeight_parikhComp, hr0_deg]))
    (NSym.compPartialSums_subset_Ico α)
    (fun y hy ↦ (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ hy)).1)
    (fun y hy ↦ (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ hy)).1) hd_eq
  have hr1 : NSym.parikhComp r₀.1 = α :=
    NSym.eq_of_compWeight_eq_of_compPartialSums_eq
      (by rw [NSym.compWeight_parikhComp, hr0_deg]) hd1
  have hr2 : NSym.parikhComp r₀.2 = β :=
    NSym.eq_of_compWeight_eq_of_compPartialSums_eq
      (by rw [NSym.compWeight_parikhComp, hr0_deg2]) hd2
  exact ⟨r₀, ⟨hr0_sum, hr1, hr2, hr0_eq⟩, fun ⟨u, v⟩ ⟨huv, hu, _, heq_uv⟩ ↦
    hr0_uniq (u, v) ⟨huv, by rw [← NSym.compWeight_parikhComp, hu], heq_uv.le⟩⟩

/-- Explicit formula for `M_α ⧴ M_β` (Section 3, after Proposition 3.5, `prop.QSym.closed`):
`M_α ⧴ M_β = M_{α ++ β} + M_{α ⊙ β}` when `α ≠ []` and `β ≠ []`, and `M_{α ++ β}` otherwise. -/
theorem qsymMonomial_belgthor_qsymMonomial {R : Type*} [CommSemiring R] (α β : List ℕ+) :
    belgthor R (NSym.qsymMonomial R α : MvPowerSeries ℕ+ R) (NSym.qsymMonomial R β : _) =
      if α ≠ [] ∧ β ≠ [] then
        (NSym.qsymMonomial R (α ++ β) : MvPowerSeries ℕ+ R) +
          (NSym.qsymMonomial R (NSym.nearConcat α β) : MvPowerSeries ℕ+ R)
      else (NSym.qsymMonomial R (α ++ β) : MvPowerSeries ℕ+ R) := by
  classical
  by_cases hne : α ≠ [] ∧ β ≠ []
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    have hdisj : α ++ β ≠ NSym.nearConcat α β := fun h ↦ by
      have := congrArg List.length h
      rw [List.length_append, NSym.length_nearConcat hne.1 hne.2] at this
      have h1 := List.length_pos_iff_ne_nil.mpr hne.1
      have h2 := List.length_pos_iff_ne_nil.mpr hne.2; omega
    ext q; rw [coeff_belgthor, map_add, NSym.coeff_qsymMonomial, NSym.coeff_qsymMonomial]
    have hmem (p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) :
        (if maxSupp p.1 ≤ minSupp p.2 then
          MvPowerSeries.coeff (R := R) p.1 (NSym.qsymMonomial R α : MvPowerSeries ℕ+ R) *
            MvPowerSeries.coeff (R := R) p.2 (NSym.qsymMonomial R β : MvPowerSeries ℕ+ R)
        else 0) ≠ 0 →
        (maxSupp p.1 < minSupp p.2 ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β) ∨
        (maxSupp p.1 = minSupp p.2 ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β) := by
      intro hp; by_cases hle : maxSupp p.1 ≤ minSupp p.2
      · simp only [hle, ↓reduceIte, NSym.coeff_qsymMonomial] at hp
        by_cases h1 : NSym.parikhComp p.1 = α <;> by_cases h2 : NSym.parikhComp p.2 = β
        · rcases lt_or_eq_of_le hle with h | h <;>
            [exact Or.inl ⟨h, h1, h2⟩; exact Or.inr ⟨h, h1, h2⟩]
        · simp [h2] at hp
        · simp [h1] at hp
        · simp [h1, h2] at hp
      · simp [hle] at hp
    by_cases hq1 : NSym.parikhComp q = α ++ β
    · have hq2 : NSym.parikhComp q ≠ NSym.nearConcat α β := fun h ↦ hdisj (hq1.symm.trans h)
      obtain ⟨p₀, hp₀, huniq⟩ := exists_unique_split_append_of_parikhComp hq1
      rw [Finset.sum_eq_single p₀]
      · simp [hq1, hp₀.2.1, hp₀.2.2.1, hp₀.2.2.2.le, hdisj]
      · intro p hp hpne; by_contra hnz
        rcases hmem p hnz with ⟨hlt, h1, h2⟩ | ⟨heq, h1, h2⟩
        · exact hpne (huniq p ⟨mem_antidiagonal.mp hp, h1, h2, hlt⟩)
        · have hp1 : p.1 ≠ 0 := fun h0 ↦ hne.1 (h1 ▸ (NSym.parikhComp_eq_nil_iff.mpr h0))
          have hp2 : p.2 ≠ 0 := fun h0 ↦ hne.2 (h2 ▸ (NSym.parikhComp_eq_nil_iff.mpr h0))
          have := parikhComp_split_maxSupp_eq hp1 hp2 heq
          rw [mem_antidiagonal.mp hp, h1, h2] at this; exact hq2 this
      · intro hnot; exact absurd (mem_antidiagonal.mpr hp₀.1) hnot
    · by_cases hq2 : NSym.parikhComp q = NSym.nearConcat α β
      · obtain ⟨p₀, hp₀, huniq⟩ := exists_unique_split_nearConcat_of_parikhComp hne.1 hne.2 hq2
        rw [Finset.sum_eq_single p₀]
        · simp [hq2, hp₀.2.1, hp₀.2.2.1, hp₀.2.2.2.le, hdisj.symm]
        · intro p hp hpne; by_contra hnz
          rcases hmem p hnz with ⟨hlt, h1, h2⟩ | ⟨heq, h1, h2⟩
          · have := parikhComp_split_maxSupp_lt hlt
            rw [mem_antidiagonal.mp hp, h1, h2] at this; exact hq1 this
          · exact hpne (huniq p ⟨mem_antidiagonal.mp hp, h1, h2, heq⟩)
        · intro hnot; exact absurd (mem_antidiagonal.mpr hp₀.1) hnot
      · simp only [hq1, ↓reduceIte, hq2, add_zero]
        refine Finset.sum_eq_zero fun p hp ↦ ?_; by_contra hnz
        rcases hmem p hnz with ⟨hlt, h1, h2⟩ | ⟨heq, h1, h2⟩
        · have := parikhComp_split_maxSupp_lt hlt
          rw [mem_antidiagonal.mp hp, h1, h2] at this; exact hq1 this
        · have hp1 : p.1 ≠ 0 := fun h0 ↦ hne.1 (h1 ▸ (NSym.parikhComp_eq_nil_iff.mpr h0))
          have hp2 : p.2 ≠ 0 := fun h0 ↦ hne.2 (h2 ▸ (NSym.parikhComp_eq_nil_iff.mpr h0))
          have := parikhComp_split_maxSupp_eq hp1 hp2 heq
          rw [mem_antidiagonal.mp hp, h1, h2] at this; exact hq2 this
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; rw [not_and_or, not_not, not_not] at hne
    rcases hne with rfl | rfl <;> simp

/-- Explicit formula for `M_α ⧵ M_β` (`tvimadur`): `M_α ⧵ M_β = M_{α ++ β}`. -/
theorem qsymMonomial_tvimadur_qsymMonomial {R : Type*} [CommSemiring R] (α β : List ℕ+) :
    tvimadur R (NSym.qsymMonomial R α : MvPowerSeries ℕ+ R) (NSym.qsymMonomial R β : _) =
      (NSym.qsymMonomial R (α ++ β) : MvPowerSeries ℕ+ R) := by
  classical ext q; rw [coeff_tvimadur, NSym.coeff_qsymMonomial]
  by_cases hq : NSym.parikhComp q = α ++ β
  · obtain ⟨p₀, hp₀, huniq⟩ := exists_unique_split_append_of_parikhComp hq
    rw [Finset.sum_eq_single p₀]
    · simp [hq, hp₀.2.1, hp₀.2.2.1, hp₀.2.2.2]
    · intro p hp hne; rw [mem_antidiagonal] at hp
      by_cases hlt : maxSupp p.1 < minSupp p.2
      · by_cases h1 : NSym.parikhComp p.1 = α
        · by_cases h2 : NSym.parikhComp p.2 = β
          · exact absurd (huniq p ⟨hp, h1, h2, hlt⟩) hne
          · simp [hlt, h2]
        · simp [hlt, h1]
      · simp [hlt]
    · intro hnot; exact absurd (mem_antidiagonal.mpr hp₀.1) hnot
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [mem_antidiagonal] at hp
    by_cases hlt : maxSupp p.1 < minSupp p.2
    · by_cases h1 : NSym.parikhComp p.1 = α
      · by_cases h2 : NSym.parikhComp p.2 = β
        · have hpar := parikhComp_split_maxSupp_lt hlt
          rw [hp, h1, h2] at hpar; exact absurd hpar hq
        · simp [hlt, h2]
      · simp [hlt, h1]
    · simp [hlt]

private lemma exists_perm_of_parikhComp_eq' {m₁ m₂ : ℕ+ →₀ ℕ}
    (hm : NSym.parikhComp m₁ = NSym.parikhComp m₂) :
    ∃ σ : Equiv.Perm ℕ+, Finsupp.domCongr σ m₁ = m₂ ∧
      (∀ u : ℕ+ →₀ ℕ, u.support ⊆ m₁.support →
        NSym.parikhComp (Finsupp.domCongr σ u) = NSym.parikhComp u) ∧
      (∀ i ∈ m₁.support, ∀ j ∈ m₁.support, i < j → σ i < σ j) := by
  obtain ⟨e, he⟩ := (NSym.parikhComp_eq_iff_exists_orderIso m₁ m₂).mp hm
  let σ : Equiv.Perm ℕ+ := e.toEquiv.extendSubtype
  have hσ : ∀ {x : ℕ+} (hx : x ∈ m₁.support), σ x = (e ⟨x, hx⟩).1 :=
    fun hx ↦ e.toEquiv.extendSubtype_apply_of_mem _ hx
  refine ⟨σ, ?_, fun u hu ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · ext y; obtain ⟨x, rfl⟩ := σ.surjective y
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, σ.symm_apply_apply]
    by_cases hx : x ∈ m₁.support
    · simpa [hσ hx] using (he ⟨x, hx⟩).symm
    · rw [Finsupp.notMem_support_iff.mp hx, eq_comm]
      by_contra hy; obtain ⟨z, hz⟩ := e.surjective ⟨σ x, Finsupp.mem_support_iff.mpr hy⟩
      exact hx (σ.injective ((hσ z.2).trans (congrArg Subtype.val hz)) ▸ z.2)
  · have hmem : ∀ x : ℕ+, x ∈ u.support ↔ σ x ∈ (Finsupp.domCongr σ u).support := fun x ↦ by
      simp [Finsupp.mem_support_iff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    let eu : ↥u.support ≃o ↥(Finsupp.domCongr σ u).support :=
      StrictMono.orderIsoOfSurjective (fun x ↦ ⟨σ x.1, (hmem x.1).mp x.2⟩)
        (fun a b hab ↦ by
          change σ a.1 < σ b.1; rw [hσ (hu a.2), hσ (hu b.2)]
          exact e.strictMono (show (⟨a.1, hu a.2⟩ : ↥m₁.support) < ⟨b.1, hu b.2⟩ from hab))
        fun y ↦ ⟨⟨σ.symm y.1, (hmem _).mpr (by simpa using y.2)⟩,
          Subtype.ext (σ.apply_symm_apply y.1)⟩
    exact (NSym.parikhComp_eq_of_orderIso eu fun x ↦ by
      change (Finsupp.domCongr σ u) (σ x.1) = u x.1
      simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]).symm
  · rw [hσ hi, hσ hj]; exact e.strictMono (show (⟨i, hi⟩ : ↥m₁.support) < ⟨j, hj⟩ from hij)

private lemma support_subset_of_add_eq {u v m : ℕ+ →₀ ℕ} (h : u + v = m) :
    u.support ⊆ m.support := fun x hx ↦ by
  rw [← h]; exact Finsupp.mem_support_iff.mpr
    (by have := Finsupp.mem_support_iff.mp hx; simp; omega)

private lemma minSupp_domCongr {σ : Equiv.Perm ℕ+} {q u : ℕ+ →₀ ℕ}
    (hmono : ∀ i ∈ q.support, ∀ j ∈ q.support, i < j → σ i < σ j) (hu : u.support ⊆ q.support) :
    ∀ {v : ℕ+ →₀ ℕ}, v.support ⊆ q.support →
      (minSupp u < minSupp v ↔
        minSupp (Finsupp.domCongr σ u) < minSupp (Finsupp.domCongr σ v)) ∧
      (minSupp u ≤ minSupp v ↔
        minSupp (Finsupp.domCongr σ u) ≤ minSupp (Finsupp.domCongr σ v)) ∧
      (maxSupp u ≤ minSupp v ↔
        maxSupp (Finsupp.domCongr σ u) ≤ minSupp (Finsupp.domCongr σ v)) ∧
      (maxSupp u < minSupp v ↔
        maxSupp (Finsupp.domCongr σ u) < minSupp (Finsupp.domCongr σ v)) := by
  intro v hv
  have hmem (w : ℕ+ →₀ ℕ) (x : ℕ+) :
      x ∈ (Finsupp.domCongr σ w).support ↔ σ.symm x ∈ w.support := by
    simp [Finsupp.mem_support_iff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  have hinj : ∀ i ∈ q.support, ∀ j ∈ q.support, (σ i < σ j ↔ i < j) := fun i hi j hj ↦
    ⟨fun hij ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact h
      · exact absurd hij (lt_irrefl _)
      · exact absurd (lt_trans hij (hmono j hj i hi h)) (lt_irrefl _), hmono i hi j hj⟩
  have hle : ∀ i ∈ q.support, ∀ j ∈ q.support, (σ i ≤ σ j ↔ i ≤ j) := fun i hi j hj ↦ by
    rw [← not_lt, ← not_lt, hinj j hj i hi]
  have hiff_lt {R₁ : ℕ+ → ℕ+ → Prop} {u₁ v₁ : ℕ+ →₀ ℕ} (hu₁ : u₁.support ⊆ q.support)
      (hv₁ : v₁.support ⊆ q.support)
      (hR : ∀ i ∈ q.support, ∀ j ∈ q.support, R₁ (σ i) (σ j) ↔ R₁ i j) :
      (∃ i ∈ u₁.support, ∀ j ∈ v₁.support, R₁ i j) ↔
        (∃ x ∈ (Finsupp.domCongr σ u₁).support, ∀ y ∈ (Finsupp.domCongr σ v₁).support, R₁ x y) :=
    ⟨fun ⟨i, hi, hij⟩ ↦ ⟨σ i, (hmem u₁ _).mpr (by simpa using hi), fun y hy ↦ by
      have hy' := (hmem v₁ y).mp hy
      simpa [σ.apply_symm_apply] using (hR i (hu₁ hi) (σ.symm y) (hv₁ hy')).mpr (hij _ hy')⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨σ.symm x, (hmem u₁ _).mp hx, fun j hj ↦ by
      have hxj := hxy (σ j) ((hmem v₁ _).mpr (by simpa using hj))
      rw [← σ.apply_symm_apply x] at hxj
      exact (hR (σ.symm x) (hu₁ ((hmem u₁ _).mp hx)) j (hv₁ hj)).mp hxj⟩⟩
  have hiff_all {R₁ : ℕ+ → ℕ+ → Prop}
      (hR : ∀ i ∈ q.support, ∀ j ∈ q.support, R₁ (σ i) (σ j) ↔ R₁ i j) :
      (∀ i ∈ u.support, ∀ j ∈ v.support, R₁ i j) ↔
        (∀ x ∈ (Finsupp.domCongr σ u).support, ∀ y ∈ (Finsupp.domCongr σ v).support, R₁ x y) :=
    ⟨fun h x hx y hy ↦ by
      have hx' := (hmem u x).mp hx; have hy' := (hmem v y).mp hy
      simpa [σ.apply_symm_apply] using (hR _ (hu hx') _ (hv hy')).mpr (h _ hx' _ hy'),
    fun h i hi j hj ↦ (hR i (hu hi) j (hv hj)).mp
      (h (σ i) ((hmem u _).mpr (by simpa using hi)) (σ j) ((hmem v _).mpr (by simpa using hj)))⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [minSupp_lt_minSupp_iff, minSupp_lt_minSupp_iff]; exact hiff_lt hu hv hinj
  · rw [← not_lt, ← not_lt, minSupp_lt_minSupp_iff, minSupp_lt_minSupp_iff]
    exact not_congr (hiff_lt hv hu hinj)
  · rw [maxSupp_le_minSupp_iff, maxSupp_le_minSupp_iff]; exact hiff_all hle
  · rw [maxSupp_lt_minSupp_iff, maxSupp_lt_minSupp_iff]; exact hiff_all hinj

private lemma restrictMul_mem_of_equiv {R : Type*} [CommSemiring R]
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (P : (ℕ+ →₀ ℕ) → (ℕ+ →₀ ℕ) → Prop) [DecidableRel P]
    (hop : ∀ f g q, MvPowerSeries.coeff q (op f g) = ∑ p ∈ Finset.antidiagonal q,
      if P p.1 p.2 then MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g else 0)
    (hP : ∀ (σ : Equiv.Perm ℕ+) (q u v : ℕ+ →₀ ℕ),
      (∀ i ∈ q.support, ∀ j ∈ q.support, i < j → σ i < σ j) → u + v = q →
      (P (Finsupp.domCongr σ u) (Finsupp.domCongr σ v) ↔ P u v))
    {f g : MvPowerSeries ℕ+ R}
    (hf : f ∈ NSym.qsymSeriesSubalgebra R) (hg : g ∈ NSym.qsymSeriesSubalgebra R) :
    op f g ∈ NSym.qsymSeriesSubalgebra R := by
  rw [NSym.mem_qsymSeriesSubalgebra_iff, NSym.mem_bddPowerSeriesSubalgebra_iff,
    NSym.isQuasisymmetricSeries_iff] at hf hg ⊢
  obtain ⟨⟨N₁, hN₁⟩, hqf⟩ := hf; obtain ⟨⟨N₂, hN₂⟩, hqg⟩ := hg
  refine ⟨⟨N₁ + N₂, fun m hm ↦ ?_⟩, fun m₁ m₂ hm ↦ ?_⟩
  · rw [hop]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hdeg := NSym.monomialDeg_add p.1 p.2 ▸ congrArg NSym.monomialDeg (mem_antidiagonal.mp hp)
    rcases (by omega : N₁ < NSym.monomialDeg p.1 ∨ N₂ < NSym.monomialDeg p.2) with h | h
    · rw [hN₁ p.1 h, zero_mul, ite_self]
    · rw [hN₂ p.2 h, mul_zero, ite_self]
  · obtain ⟨σ, hm₁₂, hpar, hmono⟩ := exists_perm_of_parikhComp_eq' hm
    let E := (Finsupp.domCongr σ : (ℕ+ →₀ ℕ) ≃+ (ℕ+ →₀ ℕ)).toEquiv
    rw [hop, hop]
    refine Finset.sum_equiv (E.prodCongr E) (fun p ↦ ?_) fun p hp ↦ ?_
    · rw [mem_antidiagonal, mem_antidiagonal, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
      change p.1 + p.2 = m₁ ↔ Finsupp.domCongr σ p.1 + Finsupp.domCongr σ p.2 = m₂
      rw [← hm₁₂, ← map_add (Finsupp.domCongr σ), (Finsupp.domCongr σ).injective.eq_iff]
    · have hp' := mem_antidiagonal.mp hp
      change _ = if P (Finsupp.domCongr σ p.1) (Finsupp.domCongr σ p.2) then
        MvPowerSeries.coeff (Finsupp.domCongr σ p.1) f *
          MvPowerSeries.coeff (Finsupp.domCongr σ p.2) g else 0
      rw [hqf p.1 _ (hpar p.1 (support_subset_of_add_eq hp')).symm,
        hqg p.2 _ (hpar p.2 (support_subset_of_add_eq (add_comm p.2 p.1 ▸ hp'))).symm]
      by_cases hP1 : P p.1 p.2
      · have hP2 := (hP σ m₁ p.1 p.2 hmono hp').mpr hP1
        change P (Finsupp.equivMapDomain σ p.1) (Finsupp.equivMapDomain σ p.2) at hP2
        simp [hP1, hP2]
      · have hP2 : ¬ P (Finsupp.domCongr σ p.1) (Finsupp.domCongr σ p.2) :=
          mt (hP σ m₁ p.1 p.2 hmono hp').mp hP1
        change ¬ P (Finsupp.equivMapDomain σ p.1) (Finsupp.equivMapDomain σ p.2) at hP2
        simp [hP1, hP2]

theorem prec_mem_qsymSeriesSubalgebra {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : f ∈ NSym.qsymSeriesSubalgebra R) (hg : g ∈ NSym.qsymSeriesSubalgebra R) :
    prec R f g ∈ NSym.qsymSeriesSubalgebra R := by
  classical
  exact restrictMul_mem_of_equiv (prec R) (fun u v ↦ minSupp u < minSupp v)
    (fun a b q ↦ coeff_prec a b q)
    (fun σ q u v hmono huv ↦ (minSupp_domCongr hmono (support_subset_of_add_eq huv)
      (support_subset_of_add_eq (add_comm v u ▸ huv))).1.symm) hf hg

theorem succeq_mem_qsymSeriesSubalgebra {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : f ∈ NSym.qsymSeriesSubalgebra R) (hg : g ∈ NSym.qsymSeriesSubalgebra R) :
    succeq R f g ∈ NSym.qsymSeriesSubalgebra R := by
  classical
  exact restrictMul_mem_of_equiv (succeq R) (fun u v ↦ minSupp v ≤ minSupp u)
    (fun a b q ↦ coeff_succeq a b q)
    (fun σ q u v hmono huv ↦ (minSupp_domCongr hmono
      (support_subset_of_add_eq (add_comm v u ▸ huv)) (support_subset_of_add_eq huv)).2.1.symm)
    hf hg

theorem preceq_mem_qsymSeriesSubalgebra {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : f ∈ NSym.qsymSeriesSubalgebra R) (hg : g ∈ NSym.qsymSeriesSubalgebra R) :
    preceq R f g ∈ NSym.qsymSeriesSubalgebra R := by
  classical
  exact restrictMul_mem_of_equiv (preceq R) (fun u v ↦ minSupp u ≤ minSupp v)
    (fun a b q ↦ coeff_preceq a b q)
    (fun σ q u v hmono huv ↦ (minSupp_domCongr hmono (support_subset_of_add_eq huv)
      (support_subset_of_add_eq (add_comm v u ▸ huv))).2.1.symm) hf hg

theorem succ_mem_qsymSeriesSubalgebra {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : f ∈ NSym.qsymSeriesSubalgebra R) (hg : g ∈ NSym.qsymSeriesSubalgebra R) :
    succ R f g ∈ NSym.qsymSeriesSubalgebra R := by
  classical
  exact restrictMul_mem_of_equiv (succ R) (fun u v ↦ minSupp v < minSupp u)
    (fun a b q ↦ coeff_succ a b q)
    (fun σ q u v hmono huv ↦ (minSupp_domCongr hmono
      (support_subset_of_add_eq (add_comm v u ▸ huv)) (support_subset_of_add_eq huv)).1.symm)
    hf hg

theorem belgthor_mem_qsymSeriesSubalgebra {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : f ∈ NSym.qsymSeriesSubalgebra R) (hg : g ∈ NSym.qsymSeriesSubalgebra R) :
    belgthor R f g ∈ NSym.qsymSeriesSubalgebra R := by
  classical
  exact restrictMul_mem_of_equiv (belgthor R) (fun u v ↦ maxSupp u ≤ minSupp v)
    (fun a b q ↦ coeff_belgthor a b q)
    (fun σ q u v hmono huv ↦ (minSupp_domCongr hmono (support_subset_of_add_eq huv)
      (support_subset_of_add_eq (add_comm v u ▸ huv))).2.2.1.symm) hf hg

theorem tvimadur_mem_qsymSeriesSubalgebra {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : f ∈ NSym.qsymSeriesSubalgebra R) (hg : g ∈ NSym.qsymSeriesSubalgebra R) :
    tvimadur R f g ∈ NSym.qsymSeriesSubalgebra R := by
  classical
  exact restrictMul_mem_of_equiv (tvimadur R) (fun u v ↦ maxSupp u < minSupp v)
    (fun a b q ↦ coeff_tvimadur a b q)
    (fun σ q u v hmono huv ↦ (minSupp_domCongr hmono (support_subset_of_add_eq huv)
      (support_subset_of_add_eq (add_comm v u ▸ huv))).2.2.2.symm) hf hg

section QSymOperations

variable (R : Type*) [CommSemiring R]

private noncomputable def qsymRestrictMul
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hop : ∀ {f g : MvPowerSeries ℕ+ R}, f ∈ NSym.qsymSeriesSubalgebra R →
      g ∈ NSym.qsymSeriesSubalgebra R → op f g ∈ NSym.qsymSeriesSubalgebra R) :
    NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
  LinearMap.mk₂ R (fun f g ↦ ⟨op f.1 g.1, hop f.2 g.2⟩)
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_add₂ op _ _ _))
    (fun _ _ _ ↦ Subtype.ext (LinearMap.map_smul₂ op _ _ _))
    (fun _ _ _ ↦ Subtype.ext (map_add (op _) _ _))
    (fun _ _ _ ↦ Subtype.ext (map_smul (op _) _ _))

private lemma coe_qsymRestrictMul
    (op : MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R →ₗ[R] MvPowerSeries ℕ+ R)
    (hop : ∀ {f g : MvPowerSeries ℕ+ R}, f ∈ NSym.qsymSeriesSubalgebra R →
      g ∈ NSym.qsymSeriesSubalgebra R → op f g ∈ NSym.qsymSeriesSubalgebra R)
    (f g : NSym.QSymSeries R) :
    (qsymRestrictMul R op hop f g : MvPowerSeries ℕ+ R) = op f.1 g.1 := rfl

/-- Left restricted product `≺` restricted to `NSym.QSymSeries R`. -/
noncomputable def qsymPrec :
    NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
  qsymRestrictMul R (prec R) prec_mem_qsymSeriesSubalgebra

/-- Right dendriform restricted product `succeq` restricted to `NSym.QSymSeries R`. -/
noncomputable def qsymSucceq :
    NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
  qsymRestrictMul R (succeq R) succeq_mem_qsymSeriesSubalgebra

/-- Weak-inequality left restricted product `≼` restricted to `NSym.QSymSeries R`. -/
noncomputable def qsymPreceq :
    NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
  qsymRestrictMul R (preceq R) preceq_mem_qsymSeriesSubalgebra

/-- Strict-opposite restricted product `≻` restricted to `NSym.QSymSeries R`. -/
noncomputable def qsymSucc :
    NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
  qsymRestrictMul R (succ R) succ_mem_qsymSeriesSubalgebra

/-- Non-overlapping weak restricted product `belgthor` restricted to `NSym.QSymSeries R`. -/
noncomputable def qsymBelgthor :
    NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
  qsymRestrictMul R (belgthor R) belgthor_mem_qsymSeriesSubalgebra

/-- Non-overlapping strict restricted product `tvimadur` restricted to `NSym.QSymSeries R`. -/
noncomputable def qsymTvimadur :
    NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R →ₗ[R] NSym.QSymSeries R :=
  qsymRestrictMul R (tvimadur R) tvimadur_mem_qsymSeriesSubalgebra

variable {R}

@[simp, grind =] theorem coe_qsymPrec (f g : NSym.QSymSeries R) :
    (qsymPrec R f g : MvPowerSeries ℕ+ R) = prec R f.1 g.1 := by rw [qsymPrec, coe_qsymRestrictMul]
@[simp, grind =] theorem coe_qsymSucceq (f g : NSym.QSymSeries R) :
    (qsymSucceq R f g : MvPowerSeries ℕ+ R) = succeq R f.1 g.1 := by
  rw [qsymSucceq, coe_qsymRestrictMul]
@[simp, grind =] theorem coe_qsymPreceq (f g : NSym.QSymSeries R) :
    (qsymPreceq R f g : MvPowerSeries ℕ+ R) = preceq R f.1 g.1 := by
  rw [qsymPreceq, coe_qsymRestrictMul]
@[simp, grind =] theorem coe_qsymSucc (f g : NSym.QSymSeries R) :
    (qsymSucc R f g : MvPowerSeries ℕ+ R) = succ R f.1 g.1 := by rw [qsymSucc, coe_qsymRestrictMul]
@[simp, grind =] theorem coe_qsymBelgthor (f g : NSym.QSymSeries R) :
    (qsymBelgthor R f g : MvPowerSeries ℕ+ R) = belgthor R f.1 g.1 := by
  rw [qsymBelgthor, coe_qsymRestrictMul]
@[simp, grind =] theorem coe_qsymTvimadur (f g : NSym.QSymSeries R) :
    (qsymTvimadur R f g : MvPowerSeries ℕ+ R) = tvimadur R f.1 g.1 := by
  rw [qsymTvimadur, coe_qsymRestrictMul]

theorem qsymPrec_add_qsymSucceq (a b : NSym.QSymSeries R) :
    qsymPrec R a b + qsymSucceq R a b = a * b := Subtype.ext (by simp [prec_add_succeq])

theorem qsymPreceq_add_qsymSucc (a b : NSym.QSymSeries R) :
    qsymPreceq R a b + qsymSucc R a b = a * b := Subtype.ext (by simp [preceq_add_succ])

variable (R) in
/-- Dendriform algebra structure `(≺, ⪰)` on `NSym.QSymSeries R`. -/
noncomputable def qsymDendriformLt : DendriformAlgebra R (NSym.QSymSeries R) where
  prec := qsymPrec R
  succ := qsymSucceq R
  prec_prec' x y z :=
    Subtype.ext (by simpa using (mvPowerSeriesDendriformLt R).prec_prec x.1 y.1 z.1)
  prec_succ' x y z :=
    Subtype.ext (by simpa using (mvPowerSeriesDendriformLt R).prec_succ x.1 y.1 z.1)
  succ_succ' x y z :=
    Subtype.ext (by simpa using (mvPowerSeriesDendriformLt R).succ_succ x.1 y.1 z.1)

@[simp] theorem qsymDendriformLt_prec (x y : NSym.QSymSeries R) :
    (qsymDendriformLt R).prec x y = qsymPrec R x y := by rw [qsymDendriformLt]
@[simp] theorem qsymDendriformLt_succ (x y : NSym.QSymSeries R) :
    (qsymDendriformLt R).succ x y = qsymSucceq R x y := by rw [qsymDendriformLt]
theorem qsymDendriformLt_totalMul (x y : NSym.QSymSeries R) :
    (qsymDendriformLt R).totalMul x y = x * y := by
  rw [DendriformAlgebra.totalMul_apply, qsymDendriformLt_prec, qsymDendriformLt_succ,
    qsymPrec_add_qsymSucceq]

variable (R) in
/-- Dendriform algebra structure `(≼, ≻)` on `NSym.QSymSeries R`. -/
noncomputable def qsymDendriformLe : DendriformAlgebra R (NSym.QSymSeries R) where
  prec := qsymPreceq R
  succ := qsymSucc R
  prec_prec' x y z :=
    Subtype.ext (by simpa using (mvPowerSeriesDendriformLe R).prec_prec x.1 y.1 z.1)
  prec_succ' x y z :=
    Subtype.ext (by simpa using (mvPowerSeriesDendriformLe R).prec_succ x.1 y.1 z.1)
  succ_succ' x y z :=
    Subtype.ext (by simpa using (mvPowerSeriesDendriformLe R).succ_succ x.1 y.1 z.1)

@[simp] theorem qsymDendriformLe_prec (x y : NSym.QSymSeries R) :
    (qsymDendriformLe R).prec x y = qsymPreceq R x y := by rw [qsymDendriformLe]
@[simp] theorem qsymDendriformLe_succ (x y : NSym.QSymSeries R) :
    (qsymDendriformLe R).succ x y = qsymSucc R x y := by rw [qsymDendriformLe]
theorem qsymDendriformLe_totalMul (x y : NSym.QSymSeries R) :
    (qsymDendriformLe R).totalMul x y = x * y := by
  rw [DendriformAlgebra.totalMul_apply, qsymDendriformLe_prec, qsymDendriformLe_succ,
    qsymPreceq_add_qsymSucc]

theorem qsymBelgthor_assoc (a b c : NSym.QSymSeries R) :
    qsymBelgthor R (qsymBelgthor R a b) c = qsymBelgthor R a (qsymBelgthor R b c) :=
  Subtype.ext (by simpa using belgthor_assoc a.1 b.1 c.1)

@[simp] theorem one_qsymBelgthor (a : NSym.QSymSeries R) : qsymBelgthor R 1 a = a :=
  Subtype.ext (by simp)

@[simp] theorem qsymBelgthor_one (a : NSym.QSymSeries R) : qsymBelgthor R a 1 = a :=
  Subtype.ext (by simp)

theorem qsymTvimadur_assoc (a b c : NSym.QSymSeries R) :
    qsymTvimadur R (qsymTvimadur R a b) c = qsymTvimadur R a (qsymTvimadur R b c) :=
  Subtype.ext (by simpa using tvimadur_assoc a.1 b.1 c.1)

@[simp] theorem one_qsymTvimadur (a : NSym.QSymSeries R) : qsymTvimadur R 1 a = a :=
  Subtype.ext (by simp)

@[simp] theorem qsymTvimadur_one (a : NSym.QSymSeries R) : qsymTvimadur R a 1 = a :=
  Subtype.ext (by simp)

end QSymOperations

end QSymClosure

end Papers.arxiv_1410_0079
