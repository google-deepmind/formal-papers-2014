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

public import Papers.arxiv_1410_0079.QSymClosure

/-!
# Fundamental Basis Products and Epilogue Factorizations in `QSym`

Formalizes Lemma `lem.D(a(.)b)`, Proposition 3.8 (`prop.bel.F`), Corollary 3.9 (`cor.bel.F.hm`),
and the Section 7 (`sect.epilogue`) fundamental-basis factorizations
`fundamentalQSymSeries_eq_foldr_tvimadur` and `fundamentalQSymSeries_compOmega_eq_foldr_belgthor`
from Darij Grinberg, *"Dual immaculate creation operators and a dendriform algebra structure on
the quasisymmetric functions"* (`arXiv:1410.0079v10`) under standard Lean axioms.

## Main declarations

- `compPartialSums_nearConcat_int`, `compPartialSums_append_int`.
- `fundamentalQSymSeries_belgthor`, `fundamentalQSymSeries_belgthor_completeHomog`.
- `completeHomogQSym_tvimadur_fundamentalQSymSeries`, `fundamentalQSymSeries_eq_foldr_tvimadur`.
- `elemSymmQSym_belgthor_fundamentalQSymSeries`,
  `fundamentalQSymSeries_compOmega_eq_foldr_belgthor`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset

section FundamentalBasis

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

private lemma compPartialSums_parikhComp_split {m₁ m₂ : ℕ+ →₀ ℕ} (hle : maxSupp m₁ ≤ minSupp m₂) :
    NSym.compPartialSums (NSym.parikhComp (m₁ + m₂)) =
      (if maxSupp m₁ < minSupp m₂ ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 then
        insert (NSym.monomialDeg m₁)
          (NSym.compPartialSums (NSym.parikhComp m₁) ∪
            (NSym.compPartialSums (NSym.parikhComp m₂)).image (NSym.monomialDeg m₁ + ·))
      else
        NSym.compPartialSums (NSym.parikhComp m₁) ∪
          (NSym.compPartialSums (NSym.parikhComp m₂)).image (NSym.monomialDeg m₁ + ·)) := by
  by_cases hm1 : m₁ = 0; · subst hm1; simp
  by_cases hm2 : m₂ = 0; · subst hm2; simp
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlt, hm1, hm2⟩ h), parikhComp_split_maxSupp_lt hlt,
      NSym.compPartialSums_append (by simp [hm1]) (by simp [hm2]), NSym.compWeight_parikhComp]
    ext x; simp only [mem_insert, mem_union]; tauto
  · have hnot : ¬ (maxSupp m₁ < minSupp m₂ ∧ m₁ ≠ 0 ∧ m₂ ≠ 0) :=
      fun h ↦ absurd (heq ▸ h.1) (lt_irrefl _)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), parikhComp_split_maxSupp_eq hm1 hm2 heq,
      NSym.compPartialSums_nearConcat, NSym.compWeight_parikhComp]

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

/-- Lemma `lem.D(a(.)b)` (a): integer partial-sum set of `α ⊙ β`. -/
theorem compPartialSums_nearConcat_int (α β : List ℕ+) :
    (NSym.compPartialSums (NSym.nearConcat α β)).image (Nat.cast : ℕ → ℤ) =
      (NSym.compPartialSums α).image (Nat.cast : ℕ → ℤ) ∪
        ((NSym.compPartialSums β).image (Nat.cast : ℕ → ℤ)).image
          (· + (NSym.compWeight α : ℤ)) := by
  rw [NSym.compPartialSums_nearConcat, Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1; ext z; simp [add_comm]

/-- Lemma `lem.D(a(.)b)` (b): integer partial-sum set of `α ++ β` for nonempty `α, β`. -/
theorem compPartialSums_append_int {α β : List ℕ+} (hα : α ≠ []) (hβ : β ≠ []) :
    (NSym.compPartialSums (α ++ β)).image (Nat.cast : ℕ → ℤ) =
      (NSym.compPartialSums α).image (Nat.cast : ℕ → ℤ) ∪
        insert (NSym.compWeight α : ℤ)
          (((NSym.compPartialSums β).image (Nat.cast : ℕ → ℤ)).image
            (· + (NSym.compWeight α : ℤ))) := by
  rw [NSym.compPartialSums_append hα hβ, Finset.image_union, Finset.image_insert,
    Finset.image_image, Finset.image_image]
  congr 1; ext z; simp [add_comm]

/-- Proposition 3.8 (`prop.bel.F`): `F_α ⧴ F_β = F_{α ⊙ β}` in `NSym.QSymSeries R`. -/
theorem fundamentalQSymSeries_belgthor {R : Type*} [CommSemiring R] (α β : List ℕ+) :
    qsymBelgthor R (NSym.fundamentalQSymSeries R α) (NSym.fundamentalQSymSeries R β) =
      NSym.fundamentalQSymSeries R (NSym.nearConcat α β) := by
  classical
  by_cases hα : α = []; · subst hα; simp
  by_cases hβ : β = []; · subst hβ; simp
  set p := NSym.compWeight α; ext q
  rw [coe_qsymBelgthor, coeff_belgthor, NSym.coeff_fundamentalQSymSeries,
    NSym.compWeight_nearConcat, NSym.compPartialSums_nearConcat]
  have hterm (r : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) :
      (if maxSupp r.1 ≤ minSupp r.2 then
        MvPowerSeries.coeff (R := R) r.1 (NSym.fundamentalQSymSeries R α : MvPowerSeries ℕ+ R) *
          MvPowerSeries.coeff (R := R) r.2 (NSym.fundamentalQSymSeries R β : MvPowerSeries ℕ+ R)
      else 0) =
      if (maxSupp r.1 ≤ minSupp r.2 ∧ NSym.monomialDeg r.1 = p ∧
          NSym.compPartialSums α ⊆ NSym.compPartialSums (NSym.parikhComp r.1) ∧
          NSym.monomialDeg r.2 = NSym.compWeight β ∧
          NSym.compPartialSums β ⊆ NSym.compPartialSums (NSym.parikhComp r.2)) then 1 else 0 := by
    rw [NSym.coeff_fundamentalQSymSeries, NSym.coeff_fundamentalQSymSeries]
    split_ifs <;> simp_all [p]
  simp_rw [hterm]
  by_cases hq : NSym.monomialDeg q = p + NSym.compWeight β ∧
      NSym.compPartialSums α ∪ (NSym.compPartialSums β).image (p + ·) ⊆
        NSym.compPartialSums (NSym.parikhComp q)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
    obtain ⟨r₀, ⟨hr0_sum, hr0_deg, hr0_le⟩, hr0_uniq⟩ :=
      exists_unique_split_deg_le q p (by omega)
    have hr0_deg2 : NSym.monomialDeg r₀.2 = NSym.compWeight β := by
      have := NSym.monomialDeg_add r₀.1 r₀.2 ▸ congrArg NSym.monomialDeg hr0_sum; omega
    have hsplit := compPartialSums_parikhComp_split hr0_le
    rw [hr0_sum, hr0_deg] at hsplit
    have hDq : NSym.compPartialSums α ∪ (NSym.compPartialSums β).image (p + ·) ⊆
        NSym.compPartialSums (NSym.parikhComp r₀.1) ∪
          (NSym.compPartialSums (NSym.parikhComp r₀.2)).image (p + ·) := by
      split_ifs at hsplit with hlt
      · intro x hx; have hmem := hq.2 hx; rw [hsplit] at hmem
        rcases mem_insert.mp hmem with rfl | hrest
        · rcases mem_union.mp hx with hxα | hxβ
          · have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico α hxα)).2; omega
          · rcases mem_image.mp hxβ with ⟨y, hyβ, hy⟩
            have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico β hyβ)).1; omega
        · exact hrest
      · exact hsplit ▸ hq.2
    obtain ⟨hs1, hs2⟩ := compPartialSums_split_sub (NSym.compPartialSums_subset_Ico α)
      ((NSym.compPartialSums_subset_Ico _).trans (by rw [NSym.compWeight_parikhComp, hr0_deg]))
      (fun y hy ↦ (mem_Ico.mp (NSym.compPartialSums_subset_Ico β hy)).1) hDq
    rw [Finset.sum_eq_single r₀]
    · simp [hr0_le, hr0_deg, hr0_deg2, hs1, hs2]
    · exact fun r hr hrne ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (hr0_uniq r ⟨mem_antidiagonal.mp hr, h.2.1, h.1⟩) hrne
    · exact fun hnot ↦ absurd (mem_antidiagonal.mpr hr0_sum) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun hcond ↦ absurd ?_ hq
    have hrsum := mem_antidiagonal.mp hr
    have hsplit := compPartialSums_parikhComp_split hcond.1
    rw [hrsum, hcond.2.1] at hsplit
    refine ⟨by rw [← hrsum, NSym.monomialDeg_add, hcond.2.1, hcond.2.2.2.1], fun x hx ↦ ?_⟩
    have hmem : x ∈ NSym.compPartialSums (NSym.parikhComp r.1) ∪
        (NSym.compPartialSums (NSym.parikhComp r.2)).image (p + ·) := by
      rcases mem_union.mp hx with hxα | hxβ
      · exact mem_union_left _ (hcond.2.2.1 hxα)
      · rcases mem_image.mp hxβ with ⟨y, hyβ, rfl⟩
        exact mem_union_right _ (mem_image_of_mem _ (hcond.2.2.2.2 hyβ))
    rw [hsplit]; split_ifs <;> [exact mem_insert_of_mem hmem; exact hmem]

/-- Corollary 3.9 (`cor.bel.F.hm`): `F_{α ⊙ [m]} = F_α ⧴ h_m`. -/
theorem fundamentalQSymSeries_belgthor_completeHomog {R : Type*} [CommSemiring R]
    (α : List ℕ+) (m : ℕ+) :
    NSym.fundamentalQSymSeries R (NSym.nearConcat α [m]) =
      qsymBelgthor R (NSym.fundamentalQSymSeries R α) (NSym.completeHomogQSym R m.val) := by
  rw [← NSym.fundamentalQSymSeries_singleton, fundamentalQSymSeries_belgthor]

/-- Step for Section 7 (`sect.epilogue`) factorization of `F_α`: `h_a ⧵ F_β = F_{a :: β}`. -/
theorem completeHomogQSym_tvimadur_fundamentalQSymSeries {R : Type*} [CommSemiring R]
    (a : ℕ+) (β : List ℕ+) :
    qsymTvimadur R (NSym.completeHomogQSym R a.val) (NSym.fundamentalQSymSeries R β) =
      NSym.fundamentalQSymSeries R (a :: β) := by
  classical
  by_cases hβ : β = []; · subst hβ; simp [NSym.fundamentalQSymSeries_singleton]
  set p := a.val; ext q
  rw [coe_qsymTvimadur, coeff_tvimadur, NSym.coeff_fundamentalQSymSeries, NSym.compWeight_cons]
  have hDcons : NSym.compPartialSums (a :: β) =
      insert p ((NSym.compPartialSums β).image (p + ·)) := by
    simpa [p] using NSym.compPartialSums_append (α := [a]) (β := β) (List.cons_ne_nil _ _) hβ
  rw [hDcons]
  have hterm (r : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) :
      (if maxSupp r.1 < minSupp r.2 then
        MvPowerSeries.coeff (R := R) r.1 (NSym.completeHomogQSym R p : MvPowerSeries ℕ+ R) *
          MvPowerSeries.coeff (R := R) r.2 (NSym.fundamentalQSymSeries R β : MvPowerSeries ℕ+ R)
      else 0) =
      if (maxSupp r.1 < minSupp r.2 ∧ NSym.monomialDeg r.1 = p ∧
          NSym.monomialDeg r.2 = NSym.compWeight β ∧
          NSym.compPartialSums β ⊆ NSym.compPartialSums (NSym.parikhComp r.2)) then 1 else 0 := by
    rw [NSym.coeff_completeHomogQSym, NSym.coeff_fundamentalQSymSeries]; split_ifs <;> simp_all
  simp_rw [hterm]
  have hne2 : ∀ {u : ℕ+ →₀ ℕ}, NSym.monomialDeg u = NSym.compWeight β → u ≠ 0 := fun hu h0 ↦ by
    rw [h0, NSym.monomialDeg_zero] at hu
    rcases List.exists_cons_of_ne_nil hβ with ⟨b, _, rfl⟩
    rw [NSym.compWeight_cons] at hu; have := b.pos; omega
  by_cases hq : NSym.monomialDeg q = p + NSym.compWeight β ∧
      insert p ((NSym.compPartialSums β).image (p + ·)) ⊆
        NSym.compPartialSums (NSym.parikhComp q)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h]
    obtain ⟨r₀, ⟨hr0_sum, hr0_deg, hr0_le⟩, hr0_uniq⟩ :=
      exists_unique_split_deg_le q p (by omega)
    have hr0_deg2 : NSym.monomialDeg r₀.2 = NSym.compWeight β := by
      have := NSym.monomialDeg_add r₀.1 r₀.2 ▸ congrArg NSym.monomialDeg hr0_sum; omega
    have hr0_1ne : r₀.1 ≠ 0 := fun h0 ↦ by simp [h0] at hr0_deg; exact a.pos.ne' hr0_deg.symm
    have hr0_lt : maxSupp r₀.1 < minSupp r₀.2 := by
      by_contra hnot
      have hnc := parikhComp_split_maxSupp_eq hr0_1ne (hne2 hr0_deg2)
        (le_antisymm hr0_le (not_lt.mp hnot))
      rw [hr0_sum] at hnc
      have hp_in := hq.2 (mem_insert_self p _)
      rw [hnc, NSym.compPartialSums_nearConcat, NSym.compWeight_parikhComp, hr0_deg] at hp_in
      rcases mem_union.mp hp_in with hp1 | hp2
      · have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ hp1)).2
        rw [NSym.compWeight_parikhComp, hr0_deg] at this; omega
      · rcases mem_image.mp hp2 with ⟨z, hz, _⟩
        have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ hz)).1; omega
    have hsplit := parikhComp_split_maxSupp_lt hr0_lt
    rw [hr0_sum] at hsplit
    have hDq : NSym.compPartialSums (NSym.parikhComp q) =
        NSym.compPartialSums (NSym.parikhComp r₀.1) ∪
          insert p ((NSym.compPartialSums (NSym.parikhComp r₀.2)).image (p + ·)) := by
      rw [hsplit, NSym.compPartialSums_append (by simp [hr0_1ne]) (by simp [hne2 hr0_deg2]),
        NSym.compWeight_parikhComp, hr0_deg]
    have hsub2 : NSym.compPartialSums β ⊆ NSym.compPartialSums (NSym.parikhComp r₀.2) := by
      intro y hy; have hy0 := (mem_Ico.mp (NSym.compPartialSums_subset_Ico β hy)).1
      have hmem := hq.2 (mem_insert_of_mem (mem_image_of_mem _ hy))
      rw [hDq] at hmem
      rcases mem_union.mp hmem with h1 | h2
      · have := (mem_Ico.mp (NSym.compPartialSums_subset_Ico _ h1)).2
        rw [NSym.compWeight_parikhComp, hr0_deg] at this; omega
      · rcases mem_insert.mp h2 with _ | h22
        · omega
        · rcases mem_image.mp h22 with ⟨z, hz, hz_eq⟩; exact (Nat.add_left_cancel hz_eq) ▸ hz
    rw [Finset.sum_eq_single r₀]
    · simp [hr0_lt, hr0_deg, hr0_deg2, hsub2]
    · exact fun r hr hrne ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (hr0_uniq r ⟨mem_antidiagonal.mp hr, h.2.1, h.1.le⟩) hrne
    · exact fun hnot ↦ absurd (mem_antidiagonal.mpr hr0_sum) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
    refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun hcond ↦ absurd ?_ hq
    have hrsum := mem_antidiagonal.mp hr
    have hr1ne : r.1 ≠ 0 := fun h0 ↦ by
      have h0' := hcond.2.1; rw [h0, NSym.monomialDeg_zero] at h0'; exact a.pos.ne' h0'.symm
    have hsplit := parikhComp_split_maxSupp_lt hcond.1; rw [hrsum] at hsplit
    refine ⟨by rw [← hrsum, NSym.monomialDeg_add, hcond.2.1, hcond.2.2.1], fun x hx ↦ ?_⟩
    rw [hsplit, NSym.compPartialSums_append (by simp [hr1ne]) (by simp [hne2 hcond.2.2.1]),
      NSym.compWeight_parikhComp, hcond.2.1]
    rcases mem_insert.mp hx with rfl | hx'
    · exact mem_union_right _ (mem_insert_self _ _)
    · rcases mem_image.mp hx' with ⟨y, hy, rfl⟩
      exact mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ (hcond.2.2.2 hy)))

/-- Epilogue factorization of `F_α`: `F_α = h_{α_1} ⧵ h_{α_2} ⧵ ... ⧵ h_{α_ℓ} ⧵ 1`. -/
theorem fundamentalQSymSeries_eq_foldr_tvimadur {R : Type*} [CommSemiring R] (α : List ℕ+) :
    NSym.fundamentalQSymSeries R α =
      (α.map fun a ↦ NSym.completeHomogQSym R a.val).foldr
        (fun x y ↦ qsymTvimadur R x y) 1 := by
  induction α with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, ← ih,
        completeHomogQSym_tvimadur_fundamentalQSymSeries]

/-- Step for Section 7 (`sect.epilogue`) factorization of `F_{ω(α)}`:
`e_a ⧴ F_{ω(β)} = F_{ω(β ++ [a])}`. -/
theorem elemSymmQSym_belgthor_fundamentalQSymSeries {R : Type*} [CommSemiring R]
    (a : ℕ+) (β : List ℕ+) :
    qsymBelgthor R (NSym.elemSymmQSym R a.val) (NSym.fundamentalQSymSeries R (NSym.compOmega β)) =
      NSym.fundamentalQSymSeries R (NSym.compOmega (β ++ [a])) := by
  rw [← NSym.fundamentalQSymSeries_replicate_one, fundamentalQSymSeries_belgthor,
    NSym.compOmega_append, NSym.compOmega_singleton]

/-- Epilogue factorization of `F_{ω(α)}`:
`F_{ω(α)} = e_{α_ℓ} ⧴ ... ⧴ e_{α_1} ⧴ 1`. -/
theorem fundamentalQSymSeries_compOmega_eq_foldr_belgthor {R : Type*} [CommSemiring R]
    (α : List ℕ+) :
    NSym.fundamentalQSymSeries R (NSym.compOmega α) =
      (α.reverse.map fun a ↦ NSym.elemSymmQSym R a.val).foldr
        (fun x y ↦ qsymBelgthor R x y) 1 := by
  induction α using List.reverseRecOn with
  | nil => simp
  | append_singleton β a ih =>
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.foldr_cons, ← ih, elemSymmQSym_belgthor_fundamentalQSymSeries]

end FundamentalBasis

end Papers.arxiv_1410_0079
