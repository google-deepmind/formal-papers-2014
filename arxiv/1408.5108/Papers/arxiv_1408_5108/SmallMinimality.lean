module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Houston, "Tackling the Minimal
   Superpermutation Problem", arXiv:1408.5108, https://arxiv.org/abs/1408.5108v1. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_5108.RecursiveLift

/-!
# Small-Alphabet Minimality, Uniqueness, and Johnston's Non-Uniqueness

Verification of minimal superpermutation length and uniqueness up to symbol relabelling for
`n ≤ 4`, together with Johnston's non-palindromic superpermutations of length
`ashlockTillotsonBound n` demonstrating non-uniqueness for all `n ≥ 5`, for Robin Houston,
*Tackling the Minimal Superpermutation Problem* (`arXiv:1408.5108v1`, `866.tex`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isOverlapTight_of_length_collapseOverlap_eq`, `collapseOverlap_orderedPerms_eq_of_length_eq`:
  a superpermutation `w` whose collapsed first-occurrence permutation sequence has length
  `w.length` is overlap-tight and equals `collapseOverlap (orderedPerms n w)`.
- `ashlockTillotsonConjecture_of_le_four`: for `n ≤ 4`, every superpermutation on `Fin n` has
  length at least `ashlockTillotsonBound n`.
- `eq_map_palindromicSuperperm_of_le_four`: for `n ≤ 4`, every superpermutation on `Fin n` of
  length `ashlockTillotsonBound n` is a symbol relabelling of `palindromicSuperperm n`.
- `johnstonFiveWord`, `johnstonSuperperm`: Johnston's length-`153` non-palindromic
  superpermutation on `Fin 5` and its iterated `recursiveLift` family of length
  `ashlockTillotsonBound n`.
- `johnstonSuperperm_ne_map_palindromicSuperperm`,
  `exists_two_inequivalent_superperms_of_five_le`: for all `n ≥ 5`, there exist at least two
  superpermutations of length `ashlockTillotsonBound n` inequivalent under symbol relabelling.

## Source correspondence

- `866.tex` Section 1 (`section:msp`), L37: `ashlockTillotsonConjecture_of_le_four`,
  `eq_map_palindromicSuperperm_of_le_four`.
- `866.tex` Section 1 (`section:msp`), L37–38 (citing Johnston, *Discrete Mathematics* 2013):
  `johnstonFiveWord`, `johnstonSuperperm`, `johnstonSuperperm_ne_map_palindromicSuperperm`,
  `exists_two_inequivalent_superperms_of_five_le`.
-/

public section

namespace Papers.arxiv_1408_5108

open scoped List Nat

/-! ### 1. Tight Collapse Characterization and Head-Permutation Normalization -/

private theorem length_collapseOverlap_pos_and_chain {n : ℕ} {w : List (Fin n)}
    (P : List (List (Fin n))) (hP : P ≠ []) (hinf : ∀ s ∈ P, s.length = n ∧ s <:+: w)
    (hpw : P.Pairwise (fun a b ↦ firstPos w a < firstPos w b)) :
    (collapseOverlap P).length + firstPos w (P.head hP) ≤ firstPos w (P.getLast hP) + n ∧
      ((collapseOverlap P).length + firstPos w (P.head hP) = firstPos w (P.getLast hP) + n →
        P.IsChain (fun a b ↦ firstPos w b - firstPos w a = n - maxOverlap a b)) := by
  induction P with
  | nil => exact absurd rfl hP
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [collapseOverlap_singleton, List.head_cons, List.getLast_singleton,
        (hinf x (by simp)).1]
      exact ⟨by omega, fun _ ↦ List.IsChain.singleton x⟩
    | cons y ys =>
      have hx := hinf x (by simp); have hy := hinf y (by simp)
      obtain ⟨ih_le, ih_eq⟩ :=
        ih (by simp) (fun z hz ↦ hinf z (by simp [hz])) (List.pairwise_cons.mp hpw).2
      have hlt := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hsub := firstPos_lt_sub_maxOverlap hx.2 hy.2 hx.1 hy.1 hlt
      have hmo := maxOverlap_le_left x y; rw [hx.1] at hmo
      rw [length_collapseOverlap_cons_cons x y ys hy.1 (fun z hz ↦ (hinf z (by simp [hz])).1)]
      simp only [List.head_cons, List.getLast_cons (by simp : y :: ys ≠ []), hx.1] at ih_le ih_eq ⊢
      refine ⟨by omega, fun heq ↦ List.isChain_cons_cons.mpr ⟨by omega, ih_eq (by omega)⟩⟩

/-- A superpermutation `w` on `Fin n` whose collapsed first-occurrence permutation sequence has
length `w.length` is overlap-tight. -/
theorem isOverlapTight_of_length_collapseOverlap_eq {n : ℕ} {w : List (Fin n)}
    (hw : IsSuperpermutation w) (hlen : (collapseOverlap (orderedPerms n w)).length = w.length) :
    IsOverlapTight w := by
  refine (isOverlapTight_iff w).mpr ⟨hw, fun hP ↦ ?_⟩
  have hinf : ∀ s ∈ orderedPerms n w, s.length = n ∧ s <:+: w := fun s hs ↦
    ⟨(mem_orderedPerms_iff.mp hs).1.length_fin, (mem_orderedPerms_iff.mp hs).2⟩
  obtain ⟨hle, hch⟩ :=
    length_collapseOverlap_pos_and_chain (orderedPerms n w) hP hinf
      (orderedPerms_pairwise_firstPos n w)
  have hlast := firstPos_add_length_le (hinf _ (List.getLast_mem hP)).2
  rw [(hinf _ (List.getLast_mem hP)).1] at hlast
  exact ⟨by omega, by omega, hch (by omega)⟩

/-- If `w` is a superpermutation on `Fin n` and `collapseOverlap (orderedPerms n w)` has length
`w.length`, then collapsing `orderedPerms n w` reconstructs `w` identically. -/
theorem collapseOverlap_orderedPerms_eq_of_length_eq {n : ℕ} {w : List (Fin n)}
    (hw : IsSuperpermutation w) (hlen : (collapseOverlap (orderedPerms n w)).length = w.length) :
    collapseOverlap (orderedPerms n w) = w :=
  collapseOverlap_orderedPerms_eq_of_isOverlapTight
    (isOverlapTight_of_length_collapseOverlap_eq hw hlen)

private theorem exists_normalized_superperm {n : ℕ} {w : List (Fin n)}
    (hw : IsSuperpermutation w) :
    ∃ (σ : Equiv.Perm (Fin n)) (w' : List (Fin n)),
      IsSuperpermutation w' ∧ w'.length = w.length ∧ w = w'.map σ ∧
        (orderedPerms n w').head? = some (List.finRange n) := by
  have hP := orderedPerms_ne_nil hw
  let p₀ := (orderedPerms n w).head hP
  have hp₀ : IsPermList p₀ := (mem_orderedPerms_iff.mp (List.head_mem hP)).1
  let σ : Equiv.Perm (Fin n) := (permEquivPermList n).symm ⟨p₀, hp₀⟩
  have hp₀_eq : (List.finRange n).map σ = p₀ := by
    have hval := congrArg Subtype.val ((permEquivPermList n).apply_symm_apply ⟨p₀, hp₀⟩)
    rwa [permEquivPermList_apply, List.ofFn_eq_map] at hval
  refine ⟨σ, w.map σ.symm, hw.map_equiv σ.symm, List.length_map _, by simp [List.map_map], ?_⟩
  rw [orderedPerms_map_equiv, List.head?_map, List.head?_eq_some_head hP, Option.map_some]
  change some (p₀.map σ.symm) = some (List.finRange n)
  rw [← hp₀_eq, List.map_map]; simp

/-! ### 2. Certified Pruned Path Search and Minimality/Uniqueness for `n ≤ 4` -/

private theorem exists_perm_of_perm_map {α β : Type*} {f : α → β} {L : List α} {P : List β}
    (h : P ~ L.map f) : ∃ idx : List α, idx ~ L ∧ P = idx.map f := by
  induction P generalizing L with
  | nil =>
    have hnil : L = [] := List.map_eq_nil_iff.mp h.nil_eq.symm
    exact ⟨[], hnil ▸ List.Perm.nil, rfl⟩
  | cons b bs ih =>
    obtain ⟨a, haL, rfl⟩ := List.mem_map.mp (h.subset List.mem_cons_self)
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem haL
    have hmid : (L₁ ++ a :: L₂).map f ~ f a :: (L₁ ++ L₂).map f := by
      simp [List.perm_middle]
    have hbs : bs ~ (L₁ ++ L₂).map f := (List.perm_cons (f a)).mp (h.trans hmid)
    obtain ⟨idx', hidx', rfl⟩ := ih hbs
    exact ⟨a :: idx', (hidx'.cons a).trans List.perm_middle.symm, rfl⟩

private def pathCost {α : Type*} (cost : α → α → ℕ) : α → List α → ℕ
  | _, [] => 0
  | i, j :: js => cost i j + pathCost cost j js

private theorem zipWith_cost_map_eq_pathCost {α β : Type*} (f : α → β) (wgt : β → β → ℕ) :
    ∀ (i : α) (q : List α),
      (((i :: q).map f).zipWith wgt ((i :: q).map f).tail).sum =
        pathCost (fun a b ↦ wgt (f a) (f b)) i q
  | _, [] => rfl
  | i, j :: js => by
    have ih := zipWith_cost_map_eq_pathCost f wgt j js
    simp only [List.map_cons, List.tail_cons, List.zipWith_cons_cons, List.sum_cons, pathCost]
      at ih ⊢
    rw [ih]

private def extraClasses {m c : ℕ} (cls : Fin m → Fin c) (c₀ : Fin c) (rem : List (Fin m)) : ℕ :=
  (List.finRange c).countP fun u ↦ decide (u ≠ c₀) && rem.any fun v ↦ decide (cls v = u)

private theorem countP_le_one_add_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) (a : α)
    {p q : α → Bool} (himp : ∀ x ∈ l, p x = true → x = a ∨ q x = true) :
    l.countP p ≤ 1 + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    have ih' := ih hxs fun y hy ↦ himp y (List.mem_cons_of_mem x hy)
    by_cases hpx : p x = true
    · rcases himp x List.mem_cons_self hpx with rfl | hqx
      · have hle : xs.countP p ≤ xs.countP q :=
          List.countP_mono_left fun y hy hpy ↦
            (himp y (List.mem_cons_of_mem x hy) hpy).elim (fun e ↦ absurd (e ▸ hy) hx) id
        have h1 : (x :: xs).countP p = xs.countP p + 1 := List.countP_cons_of_pos hpx
        have h2 : xs.countP q ≤ (x :: xs).countP q := by simp [List.countP_cons]
        omega
      · rw [List.countP_cons_of_pos hpx, List.countP_cons_of_pos hqx]; omega
    · rw [List.countP_cons_of_neg hpx]
      have h2 : xs.countP q ≤ (x :: xs).countP q := by simp [List.countP_cons]
      omega

private theorem length_add_extraClasses_le_pathCost {m c : ℕ} {cost : Fin m → Fin m → ℕ}
    {cls : Fin m → Fin c} (hpos : ∀ i j, i ≠ j → 1 ≤ cost i j)
    (hcls : ∀ i j, cls i ≠ cls j → 2 ≤ cost i j) :
    ∀ (i₀ : Fin m) (q : List (Fin m)), (i₀ :: q).Nodup →
      q.length + extraClasses cls (cls i₀) q ≤ pathCost cost i₀ q
  | _, [], _ => by simp [extraClasses, pathCost]
  | i₀, j :: js, hnd => by
    obtain ⟨hi₀_mem, hnd_j⟩ := List.nodup_cons.mp hnd
    have hij : i₀ ≠ j := fun e ↦ hi₀_mem (e ▸ List.mem_cons_self)
    have ih := length_add_extraClasses_le_pathCost hpos hcls j js hnd_j
    by_cases hcj : cls i₀ = cls j
    · have hex : extraClasses cls (cls i₀) (j :: js) = extraClasses cls (cls j) js := by
        simp only [extraClasses, hcj]
        refine congrArg (List.countP · (List.finRange c)) (funext fun u ↦ ?_)
        by_cases hu : u = cls j <;> simp [hu, eq_comm]
      have h1 := hpos i₀ j hij
      simp only [List.length_cons, pathCost, hex]; omega
    · have hex : extraClasses cls (cls i₀) (j :: js) ≤ 1 + extraClasses cls (cls j) js := by
        refine countP_le_one_add_of_nodup (List.nodup_finRange c) (cls j) fun u _ hu ↦ ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_cons, Bool.or_eq_true,
          List.any_eq_true] at hu ⊢
        rcases hu.2 with rfl | ⟨v, hv, hvu⟩
        · exact Or.inl rfl
        · exact Classical.byCases Or.inl fun hne ↦ Or.inr ⟨hne, v, hv, hvu⟩
      have h2 := hcls i₀ j hcj
      simp only [List.length_cons, pathCost]; omega

private def dfsStep {α : Type*} (cost : α → α → ℕ)
    (go : α → ℕ → List α → List α → Bool) (last : α) (used : ℕ) (pathRev : List α) :
    List α → List α → Bool
  | _, [] => true
  | acc, x :: xs =>
    go x (used + cost last x) (x :: pathRev) (acc ++ xs) &&
      dfsStep cost go last used pathRev (x :: acc) xs

private def dfsFuel {m c : ℕ} (cost : Fin m → Fin m → ℕ) (cls : Fin m → Fin c) (bound : ℕ) :
    ℕ → Fin m → ℕ → List (Fin m) → List (Fin m) → Bool
  | 0, _, used, pathRev, _ => decide (bound < used) || decide (pathRev.reverse = List.finRange m)
  | k + 1, last, used, pathRev, rem =>
    if bound < used + (k + 1) + extraClasses cls (cls last) rem then true
    else dfsStep cost (dfsFuel cost cls bound k) last used pathRev [] rem

private theorem extraClasses_perm {m c : ℕ} (cls : Fin m → Fin c) (c₀ : Fin c)
    {q rem : List (Fin m)} (hq : q ~ rem) :
    extraClasses cls c₀ q = extraClasses cls c₀ rem := by
  refine congrArg (List.countP · (List.finRange c)) (funext fun u ↦ ?_)
  have hany : q.any (fun v ↦ decide (cls v = u)) = rem.any (fun v ↦ decide (cls v = u)) :=
    Bool.eq_iff_iff.mpr (by simp [hq.mem_iff])
  rw [hany]

private theorem dfsFuel_sound {m c : ℕ} {cost : Fin m → Fin m → ℕ} {cls : Fin m → Fin c}
    {bound : ℕ} (hpos : ∀ i j, i ≠ j → 1 ≤ cost i j)
    (hcls : ∀ i j, cls i ≠ cls j → 2 ≤ cost i j) :
    ∀ {k : ℕ} {last : Fin m} {used : ℕ} {pathRev rem q : List (Fin m)},
      rem.length = k → q ~ rem → (last :: q).Nodup →
      used + pathCost cost last q ≤ bound →
      dfsFuel cost cls bound k last used pathRev rem = true →
      pathRev.reverse ++ q = List.finRange m
  | 0, _, used, pathRev, rem, q, hlen, hq, _, hbudget, h => by
    have hrem := List.eq_nil_of_length_eq_zero hlen; subst hrem
    have hq_nil := hq.eq_nil; subst hq_nil
    simp only [pathCost, Nat.add_zero] at hbudget
    simp only [dfsFuel, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | heq
    · omega
    · simpa using heq
  | k + 1, last, used, pathRev, rem, q, hlen, hq, hnd, hbudget, h => by
    simp only [dfsFuel] at h
    split_ifs at h with hprune
    · have hlb := length_add_extraClasses_le_pathCost hpos hcls last q hnd
      rw [hq.length_eq, hlen, extraClasses_perm cls (cls last) hq] at hlb
      omega
    · cases q with
      | nil => have := hq.length_eq; simp [hlen] at this
      | cons a r =>
        have step : ∀ (acc ys : List (Fin m)), acc.length + ys.length = k + 1 →
            dfsStep cost (dfsFuel cost cls bound k) last used pathRev acc ys = true →
            a ∈ ys → a :: r ~ acc ++ ys →
            (a :: pathRev).reverse ++ r = List.finRange m := by
          intro acc ys; induction ys generalizing acc with
          | nil => intro _ _ ha; simp at ha
          | cons z zs ihys =>
            intro hlen' hs ha hr
            simp only [dfsStep, Bool.and_eq_true] at hs
            rcases List.mem_cons.mp ha with rfl | haz
            · exact dfsFuel_sound hpos hcls (by simp at hlen' ⊢; omega)
                ((List.perm_cons a).mp (hr.trans List.perm_middle))
                (List.nodup_cons.mp hnd).2
                (by simpa [pathCost, Nat.add_assoc] using hbudget) hs.1
            · exact ihys (z :: acc) (by simp at hlen' ⊢; omega) hs.2 haz
                (hr.trans List.perm_middle)
        have heq := step [] rem (by simpa using hlen) h (hq.subset List.mem_cons_self)
          (by simpa using hq)
        simpa [List.reverse_cons, List.append_assoc] using heq

private theorem unique_orderedPerms_of_check {n k c : ℕ}
    (L : List (List (Fin n))) (hL_eq : orderedPerms n (palindromicSuperperm n) = L)
    (hm : L.length = k + 1) (hi₀ : L[0]'(by omega) = List.finRange n)
    (fastCost : Fin (k + 1) → Fin (k + 1) → ℕ) (cls : Fin (k + 1) → Fin c) (bound : ℕ)
    (hcost_eq : (List.finRange (k + 1)).all (fun i ↦ (List.finRange (k + 1)).all (fun j ↦
      decide (fastCost i j = n - maxOverlap (L[i.val]'(by omega))
        (L[j.val]'(by omega))))) = true)
    (hcost_pos : (List.finRange (k + 1)).all (fun i ↦ (List.finRange (k + 1)).all (fun j ↦
      decide (i = j ∨ 1 ≤ fastCost i j))) = true)
    (hcost_cls : (List.finRange (k + 1)).all (fun i ↦ (List.finRange (k + 1)).all (fun j ↦
      decide (cls i = cls j ∨ 2 ≤ fastCost i j))) = true)
    (hcheck : dfsFuel fastCost cls bound k 0 0 [0] (List.finRange (k + 1)).tail = true)
    {P : List (List (Fin n))} (hP : P ~ (List.finRange n).permutations)
    (hhd : P.head? = some (List.finRange n)) (hlen : (collapseOverlap P).length ≤ n + bound) :
    P = orderedPerms n (palindromicSuperperm n) := by
  let f : Fin (k + 1) → List (Fin n) := fun i ↦ L[i.val]'(by omega)
  have hmap_L : (List.finRange (k + 1)).map f = L :=
    List.ext_getElem (by simp [hm]) fun i hi₁ hi₂ ↦ by simp [f]
  have hL_nd : L.Nodup := hL_eq ▸ orderedPerms_nodup n (palindromicSuperperm n)
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (hL_nd.getElem_inj_iff.mp hij)
  have hP_L : P ~ (List.finRange (k + 1)).map f := by
    rw [hmap_L, ← hL_eq]
    exact hP.trans
      (orderedPerms_perm_of_isSuperpermutation (isSuperpermutation_palindromicSuperperm n)).symm
  obtain ⟨idx, hidx, hP_eq⟩ := exists_perm_of_perm_map hP_L
  rw [hP_eq] at hhd hlen ⊢
  cases idx with
  | nil => simp at hhd
  | cons a q =>
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hhd
    have ha0 : a = (0 : Fin (k + 1)) := hf_inj (hhd.trans hi₀.symm)
    subst ha0
    have hfr_cons : List.finRange (k + 1) = 0 :: (List.finRange (k + 1)).tail := by
      rw [List.finRange_succ]; rfl
    have hq_perm : q ~ (List.finRange (k + 1)).tail :=
      (List.perm_cons (0 : Fin (k + 1))).mp (hfr_cons ▸ hidx)
    have hnd : ((0 : Fin (k + 1)) :: q).Nodup :=
      hidx.nodup_iff.mpr (List.nodup_finRange (k + 1))
    have hunif : ∀ x ∈ ((0 : Fin (k + 1)) :: q).map f, x.length = n := by
      intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      have hmem : f i ∈ orderedPerms n (palindromicSuperperm n) := by
        rw [hL_eq]; exact List.getElem_mem _
      exact (mem_orderedPerms_iff.mp hmem).1.length_fin
    rw [length_collapseOverlap_uniform (by simp) hunif, zipWith_cost_map_eq_pathCost] at hlen
    have hce : ∀ i j, fastCost i j = n - maxOverlap (f i) (f j) := fun i j ↦
      of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp hcost_eq i (List.mem_finRange i)) j (List.mem_finRange j))
    have hpc_eq : ∀ i r,
        pathCost (fun a b ↦ n - maxOverlap (f a) (f b)) i r = pathCost fastCost i r := by
      intro i r; induction r generalizing i with
      | nil => rfl
      | cons b bs ih => rw [pathCost, pathCost, hce, ih]
    rw [hpc_eq] at hlen
    have hpos : ∀ i j, i ≠ j → 1 ≤ fastCost i j := fun i j hij ↦
      (of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp hcost_pos i (List.mem_finRange i)) j
        (List.mem_finRange j))).resolve_left hij
    have hcls : ∀ i j, cls i ≠ cls j → 2 ≤ fastCost i j := fun i j hij ↦
      (of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp hcost_cls i (List.mem_finRange i)) j
        (List.mem_finRange j))).resolve_left hij
    have hidx_eq : (0 : Fin (k + 1)) :: q = List.finRange (k + 1) := by
      simpa using dfsFuel_sound hpos hcls (by simp) hq_perm hnd (by omega) hcheck
    rw [hidx_eq, hmap_L, hL_eq]

private def palPerms2List : List (List (Fin 2)) := [[0, 1], [1, 0]]

private def palPerms3List : List (List (Fin 3)) :=
  [[0, 1, 2], [1, 2, 0], [2, 0, 1], [1, 0, 2], [0, 2, 1], [2, 1, 0]]

private def palPerms4List : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2],
   [1, 2, 0, 3], [2, 0, 3, 1], [0, 3, 1, 2], [3, 1, 2, 0],
   [2, 0, 1, 3], [0, 1, 3, 2], [1, 3, 2, 0], [3, 2, 0, 1],
   [1, 0, 2, 3], [0, 2, 3, 1], [2, 3, 1, 0], [3, 1, 0, 2],
   [0, 2, 1, 3], [2, 1, 3, 0], [1, 3, 0, 2], [3, 0, 2, 1],
   [2, 1, 0, 3], [1, 0, 3, 2], [0, 3, 2, 1], [3, 2, 1, 0]]

private def costRow3 (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => 0x690 | 1 => 0x981 | 2 => 0xa44
  | 3 => 0x41a | 4 => 0x066 | _ => 0x129

private def fastCost3 (i j : Fin 6) : ℕ :=
  if i == j then 0 else ((costRow3 i >>> (2 * j.val)) &&& 3) + 1

private def costRow4 (i : Fin 24) : ℕ :=
  match i.val with
  | 0 => 0xbfbf9fbfbf90 | 1 => 0xef7efbfbef42 | 2 => 0xfbeffee7fe09
  | 3 => 0xfefbeffef924 | 4 => 0x9fbfbfbf90bf | 5 => 0xfbef7eef42fb
  | 6 => 0xfefbeffe09e7 | 7 => 0xeffefbf924fe | 8 => 0xbf9fbf90bfbf
  | 9 => 0x7efbef42fbef | 10 => 0xeffefb09e7fe | 11 => 0xfbeffe24fef9
  | 12 => 0xbfbf90bfbf9f | 13 => 0xfbef42ef7efb | 14 => 0xe7fe09fbeffe
  | 15 => 0xfef924fefbef | 16 => 0xbf90bf9fbfbf | 17 => 0xef42fbfbef7e
  | 18 => 0xfe09e7fefbef | 19 => 0xf924feeffefb | 20 => 0x90bfbfbf9fbf
  | 21 => 0x42fbef7efbef | 22 => 0x09e7feeffefb | _ => 0x24fef9fbeffe

private def fastCost4 (i j : Fin 24) : ℕ :=
  if i == j then 0 else ((costRow4 i >>> (2 * j.val)) &&& 3) + 1

private def class4 (i : Fin 24) : Fin 6 := ⟨i.val / 4, by omega⟩

private theorem eq_orderedPerms_palindromic_of_le_four {n : ℕ} (hn : n ≤ 4)
    {P : List (List (Fin n))} (hP : P ~ (List.finRange n).permutations)
    (hhd : P.head? = some (List.finRange n))
    (hlen : (collapseOverlap P).length ≤ ashlockTillotsonBound n) :
    P = orderedPerms n (palindromicSuperperm n) := by
  match n, hn with
  | 0, _ =>
    exact unique_orderedPerms_of_check [[]] rfl rfl rfl (fun _ _ ↦ 0) (fun _ ↦ (0 : Fin 1)) 0
      rfl rfl rfl rfl hP hhd hlen
  | 1, _ =>
    exact unique_orderedPerms_of_check [[0]] rfl rfl rfl (fun _ _ ↦ 0) (fun _ ↦ (0 : Fin 1)) 0
      rfl rfl rfl rfl hP hhd hlen
  | 2, _ =>
    exact unique_orderedPerms_of_check palPerms2List rfl rfl rfl
      (fun i j ↦ 2 - maxOverlap (palPerms2List[i.val]'(by exact i.isLt))
        (palPerms2List[j.val]'(by exact j.isLt)))
      (fun _ ↦ (0 : Fin 1)) 1 rfl rfl rfl rfl hP hhd hlen
  | 3, _ =>
    exact unique_orderedPerms_of_check (k := 5) palPerms3List rfl rfl rfl
      fastCost3 (fun _ ↦ (0 : Fin 1)) 6 rfl rfl rfl rfl hP hhd hlen
  | 4, _ =>
    exact unique_orderedPerms_of_check palPerms4List rfl rfl rfl fastCost4 class4 29
      rfl rfl rfl rfl hP hhd hlen

/-- For every alphabet size `n ≤ 4`, the Ashlock–Tillotson conjecture holds: every
superpermutation on `Fin n` has length at least `ashlockTillotsonBound n`. -/
theorem ashlockTillotsonConjecture_of_le_four {n : ℕ} (hn : n ≤ 4) :
    AshlockTillotsonConjecture n := by
  rw [ashlockTillotsonConjecture_iff]
  intro w hw
  obtain ⟨_, w', hw', hlen_w', _, hhd⟩ := exists_normalized_superperm hw
  have hcol_le := length_collapseOverlap_orderedPerms_le hw'
  rw [hlen_w'] at hcol_le
  by_contra hlt
  have heq := eq_orderedPerms_palindromic_of_le_four hn
    (orderedPerms_perm_of_isSuperpermutation hw') hhd (by omega)
  have hpal := congrArg (fun L ↦ (collapseOverlap L).length) heq
  rw [collapseOverlap_orderedPerms_eq_of_isOverlapTight (isOverlapTight_palindromicSuperperm n),
    length_palindromicSuperperm] at hpal
  omega

/-- For `n ≤ 4`, every superpermutation on `Fin n` of minimal length `ashlockTillotsonBound n` is
obtained from `palindromicSuperperm n` by relabelling symbols via a permutation of `Fin n`. -/
theorem eq_map_palindromicSuperperm_of_le_four {n : ℕ} (hn : n ≤ 4) {w : List (Fin n)}
    (hw : IsSuperpermutation w) (hlen : w.length = ashlockTillotsonBound n) :
    ∃ σ : Equiv.Perm (Fin n), w = (palindromicSuperperm n).map σ := by
  obtain ⟨σ, w', hw', hlen_w', rfl, hhd⟩ := exists_normalized_superperm hw
  have hlen' : w'.length = ashlockTillotsonBound n := hlen_w'.trans hlen
  have hcol_le : (collapseOverlap (orderedPerms n w')).length ≤ ashlockTillotsonBound n :=
    hlen' ▸ length_collapseOverlap_orderedPerms_le hw'
  have hord := eq_orderedPerms_palindromic_of_le_four hn
    (orderedPerms_perm_of_isSuperpermutation hw') hhd hcol_le
  have hcol_eq : (collapseOverlap (orderedPerms n w')).length = w'.length := by
    rw [hord, collapseOverlap_orderedPerms_eq_of_isOverlapTight
      (isOverlapTight_palindromicSuperperm n), length_palindromicSuperperm, hlen']
  refine ⟨σ, congrArg (List.map σ) ?_⟩
  rw [← collapseOverlap_orderedPerms_eq_of_length_eq hw' hcol_eq, hord,
    collapseOverlap_orderedPerms_eq_of_isOverlapTight (isOverlapTight_palindromicSuperperm n)]

/-! ### 3. Johnston's Non-Palindromic Superpermutations and Non-Uniqueness for `n ≥ 5` -/

/-- The `16` contiguous digit blocks (`15` blocks of `10` symbols followed by `[2, 1, 0]`) of
`johnstonFiveWord` on `Fin 5`. -/
@[expose] def johnstonFiveBlocks : List (List (Fin 5)) :=
  [[0, 1, 2, 3, 4, 0, 1, 2, 3, 0], [4, 1, 2, 3, 0, 1, 4, 2, 3, 0],
   [1, 2, 4, 3, 0, 1, 2, 0, 3, 4], [1, 2, 0, 3, 1, 4, 2, 0, 3, 1],
   [2, 4, 0, 3, 1, 2, 0, 4, 3, 1], [2, 0, 1, 3, 4, 2, 0, 1, 3, 2],
   [4, 0, 1, 3, 2, 0, 4, 1, 3, 2], [0, 1, 4, 3, 2, 0, 1, 0, 2, 4],
   [3, 1, 0, 2, 4, 1, 3, 0, 2, 4], [1, 0, 3, 2, 4, 1, 0, 2, 3, 4],
   [1, 0, 2, 1, 4, 3, 0, 2, 1, 4], [0, 3, 2, 1, 4, 0, 2, 3, 1, 4],
   [0, 2, 1, 3, 4, 0, 2, 1, 0, 4], [3, 2, 1, 0, 4, 2, 3, 1, 0, 4],
   [2, 1, 3, 0, 4, 2, 1, 0, 3, 4], [2, 1, 0]]

/-- Johnston's explicit non-palindromic superpermutation of length `153` on `Fin 5`. -/
@[expose] def johnstonFiveWord : List (Fin 5) := johnstonFiveBlocks.flatten

theorem johnstonFiveWord_def : johnstonFiveWord = johnstonFiveBlocks.flatten := rfl

theorem johnstonFiveWord_eq :
    johnstonFiveWord =
      [0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 4, 1, 2, 3, 0, 1, 4, 2, 3, 0, 1, 2, 4, 3, 0, 1, 2, 0, 3,
       4, 1, 2, 0, 3, 1, 4, 2, 0, 3, 1, 2, 4, 0, 3, 1, 2, 0, 4, 3, 1, 2, 0, 1, 3, 4, 2, 0, 1,
       3, 2, 4, 0, 1, 3, 2, 0, 4, 1, 3, 2, 0, 1, 4, 3, 2, 0, 1, 0, 2, 4, 3, 1, 0, 2, 4, 1, 3,
       0, 2, 4, 1, 0, 3, 2, 4, 1, 0, 2, 3, 4, 1, 0, 2, 1, 4, 3, 0, 2, 1, 4, 0, 3, 2, 1, 4, 0,
       2, 3, 1, 4, 0, 2, 1, 3, 4, 0, 2, 1, 0, 4, 3, 2, 1, 0, 4, 2, 3, 1, 0, 4, 2, 1, 3, 0, 4,
       2, 1, 0, 3, 4, 2, 1, 0] := by
  rw [johnstonFiveWord_def]; rfl

private theorem allPermsBitTrie_johnstonFiveBlocks :
    allPermsBitTrieFuel 5 12 (buildBitTrieBlocks 5 12 4 johnstonFiveBlocks []) 5 []
      (List.finRange 5) = true := rfl

/-- `johnstonFiveWord` is a superpermutation on `Fin 5`. -/
theorem isSuperpermutation_johnstonFiveWord : IsSuperpermutation johnstonFiveWord :=
  isSuperpermutation_of_allPermsBitTrie (by decide) allPermsBitTrie_johnstonFiveBlocks

/-- `johnstonFiveWord` has length `ashlockTillotsonBound 5` (`153`). -/
theorem length_johnstonFiveWord : johnstonFiveWord.length = ashlockTillotsonBound 5 := by
  rw [johnstonFiveWord_def, List.length_flatten, ashlockTillotsonBound_five]; rfl

/-- `johnstonFiveWord` is not equal to its own reversal. -/
theorem johnstonFiveWord_reverse_ne : johnstonFiveWord.reverse ≠ johnstonFiveWord := fun h ↦ by
  have h3 := congrArg (·[3]?) h; cases h3

private theorem treeScanBlocks_johnstonFiveBlocks :
    treeScanBlocks 5 4 0 johnstonFiveBlocks [] =
      some (true, 120, (0, List.finRange 5), (148, [3, 4, 2, 1, 0])) := rfl

private theorem treeScanBlocks_johnstonFiveBlocks_norm :
    treeScanBlocks 5 4 0 johnstonFiveBlocks [] =
      some (true, 5 !, (0, List.finRange 5),
        (johnstonFiveBlocks.flatten.length - 5, [3, 4, 2, 1, 0])) := by
  have hlen : johnstonFiveBlocks.flatten.length = 153 := by
    rw [← johnstonFiveWord_def, length_johnstonFiveWord, ashlockTillotsonBound_five]
  simpa [hlen, show (5 : ℕ)! = 120 from rfl] using treeScanBlocks_johnstonFiveBlocks

/-- Every permutation of `Fin 5` occurs with multiplicity `1` in `johnstonFiveWord`. -/
theorem count_perm_johnstonFiveWord_eq_one :
    ∀ p : List (Fin 5), IsPermList p → countSubword johnstonFiveWord p = 1 :=
  (treeScanBlocks_sound (by omega) isSuperpermutation_johnstonFiveWord
    treeScanBlocks_johnstonFiveBlocks_norm).1

/-- `johnstonFiveWord` is an overlap-tight superpermutation on `Fin 5`. -/
theorem isOverlapTight_johnstonFiveWord : IsOverlapTight johnstonFiveWord :=
  (treeScanBlocks_sound (by omega) isSuperpermutation_johnstonFiveWord
    treeScanBlocks_johnstonFiveBlocks_norm).2.1

/-- Johnston's superpermutation family on `Fin n`, coinciding with `palindromicSuperperm n` for
`n ≤ 4` and obtained by iterating `recursiveLift` from `johnstonFiveWord` for `n ≥ 5`. -/
def johnstonSuperperm : (n : ℕ) → List (Fin n)
  | 0 => palindromicSuperperm 0
  | 1 => palindromicSuperperm 1
  | 2 => palindromicSuperperm 2
  | 3 => palindromicSuperperm 3
  | 4 => palindromicSuperperm 4
  | 5 => johnstonFiveWord
  | n + 6 => recursiveLift (johnstonSuperperm (n + 5))

@[simp] theorem johnstonSuperperm_zero : johnstonSuperperm 0 = palindromicSuperperm 0 := by rfl
@[simp] theorem johnstonSuperperm_one : johnstonSuperperm 1 = palindromicSuperperm 1 := by rfl
@[simp] theorem johnstonSuperperm_two : johnstonSuperperm 2 = palindromicSuperperm 2 := by rfl
@[simp] theorem johnstonSuperperm_three : johnstonSuperperm 3 = palindromicSuperperm 3 := by rfl
@[simp] theorem johnstonSuperperm_four : johnstonSuperperm 4 = palindromicSuperperm 4 := by rfl
@[simp] theorem johnstonSuperperm_five : johnstonSuperperm 5 = johnstonFiveWord := by rfl
@[simp] theorem johnstonSuperperm_add_six (n : ℕ) :
    johnstonSuperperm (n + 6) = recursiveLift (johnstonSuperperm (n + 5)) := by rfl

/-- For `n ≥ 5`, `johnstonSuperperm (n + 1)` lifts `johnstonSuperperm n` via `recursiveLift`. -/
theorem johnstonSuperperm_succ_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    johnstonSuperperm (n + 1) = recursiveLift (johnstonSuperperm n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Every permutation of `Fin n` occurs exactly once in `johnstonSuperperm n`. -/
theorem count_perm_johnstonSuperperm_eq_one :
    (n : ℕ) → ∀ p : List (Fin n), IsPermList p → countSubword (johnstonSuperperm n) p = 1
  | 0 => count_perm_palindromicSuperperm_eq_one 0
  | 1 => count_perm_palindromicSuperperm_eq_one 1
  | 2 => count_perm_palindromicSuperperm_eq_one 2
  | 3 => count_perm_palindromicSuperperm_eq_one 3
  | 4 => count_perm_palindromicSuperperm_eq_one 4
  | 5 => count_perm_johnstonFiveWord_eq_one
  | n + 6 => count_perm_recursiveLift_eq_one
      ((isSuperpermutation_iff _).mpr fun q hq ↦
        ((countSubword_eq_one_iff _ _).mp
          (count_perm_johnstonSuperperm_eq_one (n + 5) q hq)).1)

/-- `johnstonSuperperm n` is a superpermutation on `Fin n` for every `n`. -/
theorem isSuperpermutation_johnstonSuperperm (n : ℕ) :
    IsSuperpermutation (johnstonSuperperm n) :=
  (isSuperpermutation_iff _).mpr fun p hp ↦
    ((countSubword_eq_one_iff _ _).mp (count_perm_johnstonSuperperm_eq_one n p hp)).1

/-- `johnstonSuperperm n` is overlap-tight for every `n`. -/
theorem isOverlapTight_johnstonSuperperm : (n : ℕ) → IsOverlapTight (johnstonSuperperm n)
  | 0 => isOverlapTight_palindromicSuperperm 0
  | 1 => isOverlapTight_palindromicSuperperm 1
  | 2 => isOverlapTight_palindromicSuperperm 2
  | 3 => isOverlapTight_palindromicSuperperm 3
  | 4 => isOverlapTight_palindromicSuperperm 4
  | 5 => isOverlapTight_johnstonFiveWord
  | n + 6 => isOverlapTight_recursiveLift (isSuperpermutation_johnstonSuperperm (n + 5))

/-- `johnstonSuperperm n` has exact length `ashlockTillotsonBound n` for every `n`. -/
theorem length_johnstonSuperperm :
    (n : ℕ) → (johnstonSuperperm n).length = ashlockTillotsonBound n
  | 0 => length_palindromicSuperperm 0
  | 1 => length_palindromicSuperperm 1
  | 2 => length_palindromicSuperperm 2
  | 3 => length_palindromicSuperperm 3
  | 4 => length_palindromicSuperperm 4
  | 5 => length_johnstonFiveWord
  | n + 6 => by
    rw [johnstonSuperperm_add_six,
      length_recursiveLift_eq_of_isOverlapTight (isOverlapTight_johnstonSuperperm (n + 5)),
      length_johnstonSuperperm (n + 5), ashlockTillotsonBound_succ (n + 5)]

/-- For every `n ≥ 5`, `johnstonSuperperm n` is non-palindromic. -/
theorem johnstonSuperperm_reverse_ne {n : ℕ} (hn : 5 ≤ n) :
    (johnstonSuperperm n).reverse ≠ johnstonSuperperm n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact johnstonFiveWord_reverse_ne
  | succ k ih =>
    exact recursiveLift_reverse_ne_of_reverse_ne
      (isOverlapTight_johnstonSuperperm (k + 5))
      (count_perm_johnstonSuperperm_eq_one (k + 5)) ih

/-- For every `n ≥ 5`, `johnstonSuperperm n` is not obtained from `palindromicSuperperm n` by any
symbol relabelling `σ : Equiv.Perm (Fin n)`. -/
theorem johnstonSuperperm_ne_map_palindromicSuperperm {n : ℕ} (hn : 5 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    johnstonSuperperm n ≠ (palindromicSuperperm n).map σ := fun h ↦
  johnstonSuperperm_reverse_ne hn <| by
    rw [h, ← List.map_reverse, palindromicSuperperm_reverse]

/-- For every `n ≥ 5`, there exist two superpermutations on `Fin n` of length
`ashlockTillotsonBound n` that are inequivalent under symbol relabelling. -/
theorem exists_two_inequivalent_superperms_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ∃ w₁ w₂ : List (Fin n),
      IsSuperpermutation w₁ ∧ IsSuperpermutation w₂ ∧
        w₁.length = ashlockTillotsonBound n ∧ w₂.length = ashlockTillotsonBound n ∧
        ∀ σ : Equiv.Perm (Fin n), w₂ ≠ w₁.map σ :=
  ⟨palindromicSuperperm n, johnstonSuperperm n,
    isSuperpermutation_palindromicSuperperm n, isSuperpermutation_johnstonSuperperm n,
    length_palindromicSuperperm n, length_johnstonSuperperm n,
    johnstonSuperperm_ne_map_palindromicSuperperm hn⟩

end Papers.arxiv_1408_5108
