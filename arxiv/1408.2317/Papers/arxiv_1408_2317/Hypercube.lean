module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan and Nerses A. Khachatryan,
   "Interval Total Colorings of Complete Multipartite Graphs and Hypercubes", arXiv:1408.2317 (v1),
   https://arxiv.org/abs/1408.2317. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_2317.HypercubeLifts

/-!
# Interval Total Colorings of Hypercubes

This module formalizes the preliminary and main hypercube theorems in `arXiv:1408.2317v1` over
`SimpleGraph.hypercubeGraph`: Petrosyan's hypercube total-chromatic and interval-total-coloring
theorem (Theorem 7), the exact maximum-span theorem
$W_\tau(Q_n) = (n + 1)(n + 2) / 2$ (Theorem 12), the full spectrum characterization
$w_\tau(Q_n) \le t \le W_\tau(Q_n)$ (`main.tex` lines 1184–1186 and 69–70), and concrete evaluation
on $Q_4$.

## Main declarations

- `Papers.«arxiv-1408.2317».chromaticNumber_totalGraph_hypercubeGraph`:
  $\chi''(Q_n) = n + 2$ if $n \le 2$ and $n + 1$ if $n \ge 3$ (Theorem 7).
- `Papers.«arxiv-1408.2317».isIntervalTotalColorable_hypercubeGraph`:
  $Q_n \in \mathcal{T}$ for every $n \ge 1$ (Theorem 7).
- `Papers.«arxiv-1408.2317».minIntervalTotalSpan_hypercubeGraph`:
  $w_\tau(Q_n) = n + 2$ if $n \le 2$ and $n + 1$ if $n \ge 3$ (Theorem 7).
- `Papers.«arxiv-1408.2317».le_maxIntervalTotalSpan_hypercubeGraph`,
  `Papers.«arxiv-1408.2317».hasIntervalTotalColoring_hypercubeGraph_of_le`:
  $W_\tau(Q_n) \ge (n + 1)(n + 2) / 2$ and existence of interval total $t$-colorings across the
  range (Theorem 7).
- `Papers.«arxiv-1408.2317».maxIntervalTotalSpan_hypercubeGraph`:
  $W_\tau(Q_n) = (n + 1)(n + 2) / 2$ for every $n \ge 1$ (Theorem 12).
- `Papers.«arxiv-1408.2317».hasIntervalTotalColoring_hypercubeGraph_iff`,
  `Papers.«arxiv-1408.2317».hasIntervalTotalColoring_hypercubeGraph_iff_of_three_le`,
  `Papers.«arxiv-1408.2317».hypercubeGraph_four_spans_and_ten`: full interval-spectrum
  characterizations and intended-domain evaluation on $Q_4$.

## Source correspondence

- Theorem 7 (`main.tex` lines 249–266):
  `isIntervalTotalColorable_hypercubeGraph`, `chromaticNumber_totalGraph_hypercubeGraph`,
  `minIntervalTotalSpan_hypercubeGraph`, `le_maxIntervalTotalSpan_hypercubeGraph`,
  `hasIntervalTotalColoring_hypercubeGraph_of_le`.
- Theorem 12 (`main.tex` lines 1139–1182): `maxIntervalTotalSpan_hypercubeGraph`.
- Hypercube spectrum characterizations (`main.tex` lines 69–70, 1184–1186):
  `hasIntervalTotalColoring_hypercubeGraph_iff`,
  `hasIntervalTotalColoring_hypercubeGraph_iff_of_three_le`.
-/

@[expose] public section

namespace Papers.arxiv_1408_2317

open Finset SimpleGraph

section HypercubeMainResults

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Base interval total $3$-coloring of $Q_1$ (`vc false = 0`, `vc true = 2`, `ec = 1`). -/
private theorem hasIntervalTotalColoring_hypercubeGraph_one_three :
    HasIntervalTotalColoring (hypercubeGraph 1) 3 := by
  let vc (x : Fin 1 → Bool) : ℕ := if x 0 = false then 0 else 2
  let ec (_ _ : Fin 1 → Bool) : ℕ := 1
  have hec_symm : ∀ ⦃x y⦄, (hypercubeGraph 1).Adj x y → ec x y = ec y x := fun _ _ _ ↦ rfl
  have hvc_lt : ∀ x, vc x < 3 := fun x ↦ by dsimp [vc]; split_ifs <;> omega
  have hec_lt : ∀ ⦃x y⦄, (hypercubeGraph 1).Adj x y → ec x y < 3 := fun _ _ _ ↦ by decide
  have hvv : ∀ ⦃x y⦄, (hypercubeGraph 1).Adj x y → vc x ≠ vc y := by
    intro x y ⟨i, hne, _⟩ hcol
    fin_cases i
    dsimp [vc] at hcol
    cases hx : x 0 <;> cases hy : y 0 <;> simp_all
  have hve : ∀ ⦃x y⦄, (hypercubeGraph 1).Adj x y → vc x ≠ ec x y := by
    intro x _ _ hcol
    by_cases hx : x 0 = false <;> simp [vc, ec, hx] at hcol
  have hee : ∀ ⦃x y₁ y₂⦄, (hypercubeGraph 1).Adj x y₁ →
      (hypercubeGraph 1).Adj x y₂ → y₁ ≠ y₂ → ec x y₁ ≠ ec x y₂ := by
    intro x y₁ y₂ ⟨i₁, hne₁, _⟩ ⟨i₂, hne₂, _⟩ hne _
    fin_cases i₁; fin_cases i₂
    apply hne; ext j; fin_cases j
    cases hx : x 0 <;> cases hy1 : y₁ 0 <;> cases hy2 : y₂ 0 <;> simp_all
  let C := mkTotalColoringSymm vc ec hec_symm hvc_lt hec_lt hvv hve hee
  have hspec : ∀ x : Fin 1 → Bool,
      closedStarSpectrum (hypercubeGraph 1) C x =
        if x 0 = false then Icc 0 1 else Icc 1 2 := by
    intro x
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain rfl | ⟨y, hadj, rfl⟩ := mem_closedStarSpectrum.mp hk
      · rw [mkTotalColoringSymm_inl]; dsimp [vc]; split_ifs <;> rw [mem_Icc] <;> omega
      · rw [mkTotalColoringSymm_inr]; dsimp [ec]; split_ifs <;> rw [mem_Icc] <;> omega
    · rw [card_closedStarSpectrum, degree_hypercubeGraph]
      by_cases hx : x 0 = false <;> simp [hx]
  refine ⟨C, by decide, ?_, fun x ↦ by rw [hspec x]; split_ifs <;> exact isNatInterval_Icc _ _⟩
  intro c
  fin_cases c
  · refine ⟨Sum.inl (fun _ ↦ false), Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; simp [vc]
  · have hadj : (hypercubeGraph 1).Adj (fun _ ↦ false) (fun _ ↦ true) :=
      ⟨0, by decide, fun j hj ↦ False.elim (hj (Subsingleton.elim j 0))⟩
    refine ⟨Sum.inr ⟨s(fun _ ↦ false, fun _ ↦ true), (hypercubeGraph 1).mem_edgeSet.mpr hadj⟩,
      Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inr]
  · refine ⟨Sum.inl (fun _ ↦ true), Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; simp [vc]

/-- Lower bound $\chi''(Q_1) \ge 3$: $Q_1 \cong K_2$ has two adjacent vertices and a shared edge
forming a triangle in the total graph of $Q_1$. -/
private theorem three_le_chromaticNumber_totalGraph_hypercubeGraph_one :
    (3 : ℕ∞) ≤ (hypercubeGraph 1).totalGraph.chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hcol : (hypercubeGraph 1).totalGraph.Colorable 2 := by
    apply (chromaticNumber_le_iff_colorable (G := _)).mp
    cases h : (hypercubeGraph 1).totalGraph.chromaticNumber with
    | top => simp [h] at hlt
    | coe k =>
      rw [h] at hlt
      have hk : k < 3 := by exact_mod_cast hlt
      exact_mod_cast (by omega : k ≤ 2)
  obtain ⟨C⟩ := hcol
  let u : Fin 1 → Bool := fun _ ↦ false
  let v : Fin 1 → Bool := fun _ ↦ true
  have hadj : (hypercubeGraph 1).Adj u v :=
    ⟨0, by simp [u, v], fun j hj ↦ False.elim (hj (Subsingleton.elim j 0))⟩
  let e : (hypercubeGraph 1).edgeSet := ⟨s(u, v), (hypercubeGraph 1).mem_edgeSet.mpr hadj⟩
  have huv : C (Sum.inl u) ≠ C (Sum.inl v) := C.valid (totalGraph_adj_inl_inl.mpr hadj)
  have hue : C (Sum.inl u) ≠ C (Sum.inr e) :=
    C.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left u v))
  have hve : C (Sum.inl v) ≠ C (Sum.inr e) :=
    C.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right u v))
  have h1 := (C (Sum.inl u)).isLt
  have h2 := (C (Sum.inl v)).isLt
  have h3 := (C (Sum.inr e)).isLt
  omega

/-- Base interval total $4$-coloring of $Q_2$. -/
private theorem hasIntervalTotalColoring_hypercubeGraph_two_four :
    HasIntervalTotalColoring (hypercubeGraph 2) 4 := by
  let vc (x : Fin 2 → Bool) : ℕ := if xor (x 0) (x 1) = false then 0 else 3
  let ec (x y : Fin 2 → Bool) : ℕ := if x 0 ≠ y 0 then 1 else 2
  have hec_symm : ∀ ⦃x y⦄, (hypercubeGraph 2).Adj x y → ec x y = ec y x := by
    intro x y _; dsimp [ec]; by_cases h : x 0 = y 0
    · simp [h]
    · have hyx : y 0 ≠ x 0 := Ne.symm h; simp [h, hyx]
  have hvc_lt : ∀ x, vc x < 4 := fun x ↦ by dsimp [vc]; split_ifs <;> omega
  have hec_lt : ∀ ⦃x y⦄, (hypercubeGraph 2).Adj x y → ec x y < 4 :=
    fun _ _ _ ↦ by dsimp [ec]; split_ifs <;> omega
  have hvv : ∀ ⦃x y⦄, (hypercubeGraph 2).Adj x y → vc x ≠ vc y := by
    intro x y ⟨i, hne, heq⟩ hcol
    fin_cases i
    · have h1 : x 1 = y 1 := heq 1 (by decide)
      dsimp [vc] at hcol; rw [h1] at hcol
      cases hx : x 0 <;> cases hy : y 0 <;> cases hy1 : y 1 <;> simp_all
    · have h0 : x 0 = y 0 := heq 0 (by decide)
      dsimp [vc] at hcol; rw [h0] at hcol
      cases hy0 : y 0 <;> cases hx : x 1 <;> cases hy : y 1 <;> simp_all
  have hve : ∀ ⦃x y⦄, (hypercubeGraph 2).Adj x y → vc x ≠ ec x y := by
    intro x y _ hcol; dsimp [vc, ec] at hcol; split_ifs at hcol <;> omega
  have hee : ∀ ⦃x y₁ y₂⦄, (hypercubeGraph 2).Adj x y₁ →
      (hypercubeGraph 2).Adj x y₂ → y₁ ≠ y₂ → ec x y₁ ≠ ec x y₂ := by
    intro x y₁ y₂ ⟨i₁, hne₁, heq₁⟩ ⟨i₂, hne₂, heq₂⟩ hne hcol
    dsimp [ec] at hcol
    fin_cases i₁ <;> fin_cases i₂
    · exfalso; apply hne; ext j; fin_cases j
      · cases hx : x 0 <;> cases hy1 : y₁ 0 <;> cases hy2 : y₂ 0 <;> simp_all
      · exact (heq₁ 1 (by decide)).symm.trans (heq₂ 1 (by decide))
    · dsimp at hne₁ hne₂
      have h20 : x 0 = y₂ 0 := heq₂ 0 (by decide)
      rw [ite_eq_left hne₁, ite_eq_right (not_not.mpr h20)] at hcol
      omega
    · dsimp at hne₁ hne₂
      have h10 : x 0 = y₁ 0 := heq₁ 0 (by decide)
      rw [ite_eq_right (not_not.mpr h10), ite_eq_left hne₂] at hcol
      omega
    · exfalso; apply hne; ext j; fin_cases j
      · exact (heq₁ 0 (by decide)).symm.trans (heq₂ 0 (by decide))
      · cases hx : x 1 <;> cases hy1 : y₁ 1 <;> cases hy2 : y₂ 1 <;> simp_all
  let C := mkTotalColoringSymm vc ec hec_symm hvc_lt hec_lt hvv hve hee
  have hspec : ∀ x : Fin 2 → Bool,
      closedStarSpectrum (hypercubeGraph 2) C x =
        if xor (x 0) (x 1) = false then Icc 0 2 else Icc 1 3 := by
    intro x
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain rfl | ⟨y, hadj, rfl⟩ := mem_closedStarSpectrum.mp hk
      · rw [mkTotalColoringSymm_inl]; dsimp [vc]; split_ifs <;> rw [mem_Icc] <;> omega
      · rw [mkTotalColoringSymm_inr]; dsimp [ec]; split_ifs <;> rw [mem_Icc] <;> omega
    · rw [card_closedStarSpectrum, degree_hypercubeGraph]
      split_ifs <;> rw [Nat.card_Icc]
  refine ⟨C, by decide, ?_, fun x ↦ by rw [hspec x]; split_ifs <;> exact isNatInterval_Icc _ _⟩
  intro c
  let v00 : Fin 2 → Bool := fun _ ↦ false
  let v10 : Fin 2 → Bool := ![true, false]
  let v01 : Fin 2 → Bool := ![false, true]
  fin_cases c
  · refine ⟨Sum.inl v00, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; simp [vc, v00]
  · have hadj : (hypercubeGraph 2).Adj v00 v10 :=
      ⟨0, by simp [v00, v10], fun j hj ↦ by fin_cases j <;> simp_all [v00, v10]⟩
    refine ⟨Sum.inr ⟨s(v00, v10), (hypercubeGraph 2).mem_edgeSet.mpr hadj⟩, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inr]; simp [ec, v00, v10]
  · have hadj : (hypercubeGraph 2).Adj v00 v01 :=
      ⟨1, by simp [v00, v01], fun j hj ↦ by fin_cases j <;> simp_all [v00, v01]⟩
    refine ⟨Sum.inr ⟨s(v00, v01), (hypercubeGraph 2).mem_edgeSet.mpr hadj⟩, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inr]; simp [ec, v00, v01]
  · refine ⟨Sum.inl v10, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; simp [vc, v10]

/-- Lower bound $\chi''(Q_2) \ge 4$: if $Q_2 \cong C_4$ admitted a $3$-total-coloring, every color
$c \in \mathrm{Fin}\,3$ would appear in all $4$ closed stars of size $3$; any two vertices sharing
color $c$ must be antipodal, leaving both remaining vertices incident to an edge of color $c$,
which is impossible since every edge of $Q_2$ joins two adjacent (non-antipodal) vertices. -/
private theorem four_le_chromaticNumber_totalGraph_hypercubeGraph_two :
    (4 : ℕ∞) ≤ (hypercubeGraph 2).totalGraph.chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hcol : (hypercubeGraph 2).totalGraph.Colorable 3 := by
    apply (chromaticNumber_le_iff_colorable (G := _)).mp
    cases h : (hypercubeGraph 2).totalGraph.chromaticNumber with
    | top => simp [h] at hlt
    | coe k =>
      rw [h] at hlt
      have hk : k < 4 := by exact_mod_cast hlt
      exact_mod_cast (by omega : k ≤ 3)
  obtain ⟨C⟩ := hcol
  let v00 : Fin 2 → Bool := ![false, false]
  let v10 : Fin 2 → Bool := ![true, false]
  let v01 : Fin 2 → Bool := ![false, true]
  let v11 : Fin 2 → Bool := ![true, true]
  let c₀ := C (Sum.inl v00)
  have hspec : ∀ x : Fin 2 → Bool, closedStarSpectrum (hypercubeGraph 2) C x = Icc 0 2 := by
    intro x
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain rfl | ⟨y, _, rfl⟩ := mem_closedStarSpectrum.mp hk
      · exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (C _).isLt⟩
      · exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (C _).isLt⟩
    · rw [card_closedStarSpectrum, degree_hypercubeGraph, Nat.card_Icc]
  have hadj_00_10 : (hypercubeGraph 2).Adj v00 v10 :=
    ⟨0, by simp [v00, v10], fun j hj ↦ by fin_cases j <;> simp_all [v00, v10]⟩
  have hadj_00_01 : (hypercubeGraph 2).Adj v00 v01 :=
    ⟨1, by simp [v00, v01], fun j hj ↦ by fin_cases j <;> simp_all [v00, v01]⟩
  have hadj_10_11 : (hypercubeGraph 2).Adj v10 v11 :=
    ⟨1, by simp [v10, v11], fun j hj ↦ by fin_cases j <;> simp_all [v10, v11]⟩
  have hadj_01_11 : (hypercubeGraph 2).Adj v01 v11 :=
    ⟨0, by simp [v01, v11], fun j hj ↦ by fin_cases j <;> simp_all [v01, v11]⟩
  have he_10_11 :
      C (Sum.inr ⟨s(v10, v11), (hypercubeGraph 2).mem_edgeSet.mpr hadj_10_11⟩) = c₀ := by
    have hmem : c₀.val ∈ closedStarSpectrum (hypercubeGraph 2) C v10 := by
      rw [hspec v10, mem_Icc]; exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp c₀.isLt⟩
    obtain hvc | ⟨w, hadj_w, hw⟩ := mem_closedStarSpectrum.mp hmem
    · exact False.elim (C.valid (totalGraph_adj_inl_inl.mpr hadj_00_10.symm) (Fin.ext hvc))
    · obtain ⟨i, hne, heq⟩ := hadj_w
      fin_cases i
      · dsimp at hne
        have hw0 := bool_eq_not_of_ne hne
        have hw_eq : w = v00 := by
          ext j; fin_cases j
          · simpa [v10, v00] using hw0
          · simpa [v10, v00] using (heq 1 (by decide)).symm
        subst hw_eq
        exfalso
        exact C.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right v10 v00)) (Fin.ext hw).symm
      · dsimp at hne
        have hw1 := bool_eq_not_of_ne hne
        have hw_eq : w = v11 := by
          ext j; fin_cases j
          · simpa [v10, v11] using (heq 0 (by decide)).symm
          · simpa [v10, v11] using hw1
        subst hw_eq
        exact Fin.ext hw
  have he_01_11 :
      C (Sum.inr ⟨s(v01, v11), (hypercubeGraph 2).mem_edgeSet.mpr hadj_01_11⟩) = c₀ := by
    have hmem : c₀.val ∈ closedStarSpectrum (hypercubeGraph 2) C v01 := by
      rw [hspec v01, mem_Icc]; exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp c₀.isLt⟩
    obtain hvc | ⟨w, hadj_w, hw⟩ := mem_closedStarSpectrum.mp hmem
    · exact False.elim (C.valid (totalGraph_adj_inl_inl.mpr hadj_00_01.symm) (Fin.ext hvc))
    · obtain ⟨i, hne, heq⟩ := hadj_w
      fin_cases i
      · dsimp at hne
        have hw0 := bool_eq_not_of_ne hne
        have hw_eq : w = v11 := by
          ext j; fin_cases j
          · simpa [v01, v11] using hw0
          · simpa [v01, v11] using (heq 1 (by decide)).symm
        subst hw_eq
        exact Fin.ext hw
      · dsimp at hne
        have hw1 := bool_eq_not_of_ne hne
        have hw_eq : w = v00 := by
          ext j; fin_cases j
          · simpa [v01, v00] using (heq 0 (by decide)).symm
          · simpa [v01, v00] using hw1
        subst hw_eq
        exfalso
        exact C.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right v01 v00)) (Fin.ext hw).symm
  have hedge_ne : (⟨s(v10, v11), (hypercubeGraph 2).mem_edgeSet.mpr hadj_10_11⟩ :
      (hypercubeGraph 2).edgeSet) ≠
      ⟨s(v01, v11), (hypercubeGraph 2).mem_edgeSet.mpr hadj_01_11⟩ := by
    intro he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h0 := congrFun h1 0; simp [v10, v01] at h0
    · have h1' := congrFun h1 1; simp [v10, v11] at h1'
  exact C.valid (totalGraph_adj_inr_inr.mpr
    ⟨hedge_ne, v11, Sym2.mem_mk_right v10 v11, Sym2.mem_mk_right v01 v11⟩)
    (he_10_11.trans he_01_11.symm)

/-- Explicit $\mathbb{F}_4$-linear base vertex coloring of $Q_3$
(`vc0 x = 2 * (x 0 ^^ x 1) + (x 0 ^^ x 2)`). -/
private def q3Vc0 (x : Fin 3 → Bool) : ℕ :=
  2 * (if xor (x 0) (x 1) = true then 1 else 0) + (if xor (x 0) (x 2) = true then 1 else 0)

/-- Explicit $\mathbb{F}_4$-linear edge coloring of $Q_3$ (`mul2[vc0(u)] ^ mul3[vc0(v)]` where `u`
is the even-parity endpoint and `v` is the odd-parity endpoint). -/
private def q3Ec (x y : Fin 3 → Bool) : ℕ :=
  let mul2 : ℕ → ℕ := fun | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  let mul3 : ℕ → ℕ := fun | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
  let bxor4 (a b : ℕ) : ℕ := (if a / 2 ≠ b / 2 then 2 else 0) + (if a % 2 ≠ b % 2 then 1 else 0)
  if xor (xor (x 0) (x 1)) (x 2) = false then
    bxor4 (mul2 (q3Vc0 x)) (mul3 (q3Vc0 y))
  else
    bxor4 (mul2 (q3Vc0 y)) (mul3 (q3Vc0 x))

/-- Base interval total $4$-coloring of $Q_3$ (and hence $4$-total-colorability of $Q_3$). -/
private theorem hasIntervalTotalColoring_hypercubeGraph_three_four :
    HasIntervalTotalColoring (hypercubeGraph 3) 4 := by
  let equiv3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1, x 2)
      invFun := fun (b0, b1, b2) ↦ ![b0, b1, b2]
      left_inv := fun x ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hcheck : ∀ (x y : Fin 3 → Bool),
      (hypercubeGraph 3).Adj x y →
      q3Ec x y = q3Ec y x ∧ q3Vc0 x < 4 ∧ q3Ec x y < 4 ∧
        q3Vc0 x ≠ q3Vc0 y ∧ q3Vc0 x ≠ q3Ec x y := by
    intro x y ⟨i, hne, heq⟩
    have hx_eq : x = equiv3.symm (equiv3 x) := (equiv3.symm_apply_apply x).symm
    have hy_eq : y = equiv3.symm (equiv3 y) := (equiv3.symm_apply_apply y).symm
    rcases hx_b : equiv3 x with ⟨x0, x1, x2⟩
    rcases hy_b : equiv3 y with ⟨y0, y1, y2⟩
    rw [hx_b] at hx_eq; rw [hy_b] at hy_eq
    fin_cases i
    · have h1 : x 1 = y 1 := heq 1 (by decide)
      have h2 : x 2 = y 2 := heq 2 (by decide)
      rw [hx_eq, hy_eq] at hne h1 h2 ⊢
      cases x0 <;> cases x1 <;> cases x2 <;> cases y0 <;> cases y1 <;> cases y2 <;>
        simp_all [equiv3, q3Vc0, q3Ec]
    · have h0 : x 0 = y 0 := heq 0 (by decide)
      have h2 : x 2 = y 2 := heq 2 (by decide)
      rw [hx_eq, hy_eq] at hne h0 h2 ⊢
      cases x0 <;> cases x1 <;> cases x2 <;> cases y0 <;> cases y1 <;> cases y2 <;>
        simp_all [equiv3, q3Vc0, q3Ec]
    · have h0 : x 0 = y 0 := heq 0 (by decide)
      have h1 : x 1 = y 1 := heq 1 (by decide)
      rw [hx_eq, hy_eq] at hne h0 h1 ⊢
      cases x0 <;> cases x1 <;> cases x2 <;> cases y0 <;> cases y1 <;> cases y2 <;>
        simp_all [equiv3, q3Vc0, q3Ec]
  have hvc_lt : ∀ x, q3Vc0 x < 4 := by
    intro x; dsimp [q3Vc0]; split_ifs <;> omega
  have hee : ∀ ⦃x y₁ y₂⦄, (hypercubeGraph 3).Adj x y₁ →
      (hypercubeGraph 3).Adj x y₂ → y₁ ≠ y₂ → q3Ec x y₁ ≠ q3Ec x y₂ := by
    intro x y₁ y₂ ⟨i₁, hne₁, heq₁⟩ ⟨i₂, hne₂, heq₂⟩ hne
    have hx_eq : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
    by_cases hi : i₁ = i₂
    · subst hi
      exfalso; apply hne; ext j
      by_cases hj : j = i₁
      · subst hj; exact (bool_eq_not_of_ne hne₁).trans (bool_eq_not_of_ne hne₂).symm
      · exact (heq₁ j hj).symm.trans (heq₂ j hj)
    · have hy1_eq : y₁ = Function.update x i₁ (!x i₁) := by
        ext j; by_cases hj : j = i₁
        · subst hj; simpa using bool_eq_not_of_ne hne₁
        · simp [hj, (heq₁ j hj).symm]
      have hy2_eq : y₂ = Function.update x i₂ (!x i₂) := by
        ext j; by_cases hj : j = i₂
        · subst hj; simpa using bool_eq_not_of_ne hne₂
        · simp [hj, (heq₂ j hj).symm]
      rw [hy1_eq, hy2_eq, hx_eq]
      fin_cases i₁ <;> fin_cases i₂ <;> (try contradiction) <;>
        (cases (x 0) <;> cases (x 1) <;> cases (x 2) <;> decide)
  have hcol : (hypercubeGraph 3).totalGraph.Colorable 4 :=
    ⟨mkTotalColoringSymm q3Vc0 q3Ec (fun _ _ h ↦ (hcheck _ _ h).1) hvc_lt
      (fun _ _ h ↦ (hcheck _ _ h).2.2.1) (fun _ _ h ↦ (hcheck _ _ h).2.2.2.1)
      (fun _ _ h ↦ (hcheck _ _ h).2.2.2.2) hee⟩
  exact hasIntervalTotalColoring_of_isRegularOfDegree_of_colorable
    (isRegularOfDegree_hypercubeGraph 3) hcol

/-- Base interval total $5$-coloring of $Q_3$, obtained from `(q3Vc0, q3Ec)` by recoloring the
single vertex `![false, false, false]` from `0` to `4` (changing its closed star spectrum from
`[0, 3]` to `[1, 4]` while leaving all other vertices' spectra equal to `[0, 3]`). -/
private theorem hasIntervalTotalColoring_hypercubeGraph_three_five :
    HasIntervalTotalColoring (hypercubeGraph 3) 5 := by
  let vc5 (x : Fin 3 → Bool) : ℕ :=
    if x 0 = false ∧ x 1 = false ∧ x 2 = false then 4 else q3Vc0 x
  have hvc_lt : ∀ x, vc5 x < 5 := fun x ↦ by
    dsimp [vc5, q3Vc0]; split_ifs <;> omega
  have hcheck : ∀ (x y : Fin 3 → Bool),
      (hypercubeGraph 3).Adj x y →
      q3Ec x y = q3Ec y x ∧ q3Ec x y < 5 ∧ vc5 x ≠ vc5 y ∧ vc5 x ≠ q3Ec x y := by
    intro x y ⟨i, hne, heq⟩
    have hy_eq : y = Function.update x i (!x i) := by
      ext j; by_cases hj : j = i
      · subst hj; simpa using bool_eq_not_of_ne hne
      · simp [hj, (heq j hj).symm]
    have hx_eq : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
    rw [hy_eq, hx_eq]
    fin_cases i <;> (cases (x 0) <;> cases (x 1) <;> cases (x 2) <;> decide)
  have hee : ∀ ⦃x y₁ y₂⦄, (hypercubeGraph 3).Adj x y₁ →
      (hypercubeGraph 3).Adj x y₂ → y₁ ≠ y₂ → q3Ec x y₁ ≠ q3Ec x y₂ := by
    intro x y₁ y₂ ⟨i₁, hne₁, heq₁⟩ ⟨i₂, hne₂, heq₂⟩ hne
    have hx_eq : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
    by_cases hi : i₁ = i₂
    · subst hi; exfalso; apply hne; ext j
      by_cases hj : j = i₁
      · subst hj; exact (bool_eq_not_of_ne hne₁).trans (bool_eq_not_of_ne hne₂).symm
      · exact (heq₁ j hj).symm.trans (heq₂ j hj)
    · have hy1_eq : y₁ = Function.update x i₁ (!x i₁) := by
        ext j; by_cases hj : j = i₁
        · subst hj; simpa using bool_eq_not_of_ne hne₁
        · simp [hj, (heq₁ j hj).symm]
      have hy2_eq : y₂ = Function.update x i₂ (!x i₂) := by
        ext j; by_cases hj : j = i₂
        · subst hj; simpa using bool_eq_not_of_ne hne₂
        · simp [hj, (heq₂ j hj).symm]
      rw [hy1_eq, hy2_eq, hx_eq]
      fin_cases i₁ <;> fin_cases i₂ <;> (try contradiction) <;>
        (cases (x 0) <;> cases (x 1) <;> cases (x 2) <;> decide)
  let C := mkTotalColoringSymm vc5 q3Ec (fun _ _ h ↦ (hcheck _ _ h).1) hvc_lt
    (fun _ _ h ↦ (hcheck _ _ h).2.1) (fun _ _ h ↦ (hcheck _ _ h).2.2.1)
    (fun _ _ h ↦ (hcheck _ _ h).2.2.2) hee
  have hspec : ∀ x : Fin 3 → Bool,
      closedStarSpectrum (hypercubeGraph 3) C x =
        if x 0 = false ∧ x 1 = false ∧ x 2 = false then Icc 1 4 else Icc 0 3 := by
    intro x
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain rfl | ⟨y, ⟨i, hne, heq⟩, rfl⟩ := mem_closedStarSpectrum.mp hk
      · rw [mkTotalColoringSymm_inl]
        have hx_eq : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
        rw [hx_eq]
        cases (x 0) <;> cases (x 1) <;> cases (x 2) <;> decide
      · rw [mkTotalColoringSymm_inr]
        have hy_eq : y = Function.update x i (!x i) := by
          ext j; by_cases hj : j = i
          · subst hj; simpa using bool_eq_not_of_ne hne
          · simp [hj, (heq j hj).symm]
        have hx_eq : x = ![x 0, x 1, x 2] := by ext j; fin_cases j <;> rfl
        rw [hy_eq, hx_eq]
        fin_cases i <;> (cases (x 0) <;> cases (x 1) <;> cases (x 2) <;> decide)
    · rw [card_closedStarSpectrum, degree_hypercubeGraph]
      split_ifs <;> rw [Nat.card_Icc]
  refine ⟨C, by decide, ?_, fun x ↦ by rw [hspec x]; split_ifs <;> exact isNatInterval_Icc _ _⟩
  intro c
  fin_cases c
  · let v111 : Fin 3 → Bool := ![true, true, true]
    refine ⟨Sum.inl v111, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; decide
  · let v001 : Fin 3 → Bool := ![false, false, true]
    refine ⟨Sum.inl v001, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; decide
  · let v010 : Fin 3 → Bool := ![false, true, false]
    refine ⟨Sum.inl v010, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; decide
  · let v100 : Fin 3 → Bool := ![true, false, false]
    refine ⟨Sum.inl v100, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; decide
  · let v000 : Fin 3 → Bool := ![false, false, false]
    refine ⟨Sum.inl v000, Fin.ext ?_⟩
    rw [mkTotalColoringSymm_inl]; decide

/-- For every $n \ge 3$, $Q_n$ is $(n + 1)$-total-colorable (inductively from $Q_3$ via
`colorable_totalGraph_hypercubeGraph_succ`). -/
private theorem colorable_totalGraph_hypercubeGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (hypercubeGraph n).totalGraph.Colorable (n + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => exact hasIntervalTotalColoring_hypercubeGraph_three_four.colorable_totalGraph
  | succ d ih =>
    exact colorable_totalGraph_hypercubeGraph_succ (by omega) (ih (by omega))

/-- For every $n \ge 1$, the total chromatic number of the $n$-dimensional hypercube $Q_n$ equals
$n + 2$ if $n \le 2$ and $n + 1$ if $n \ge 3$. -/
theorem chromaticNumber_totalGraph_hypercubeGraph {n : ℕ} (hn : 0 < n) :
    (hypercubeGraph n).totalGraph.chromaticNumber =
      if n ≤ 2 then (n + 2 : ℕ∞) else (n + 1 : ℕ∞) := by
  by_cases hn2 : n ≤ 2
  · rw [ite_eq_left hn2]
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · exact le_antisymm
        hasIntervalTotalColoring_hypercubeGraph_one_three.colorable_totalGraph.chromaticNumber_le
        three_le_chromaticNumber_totalGraph_hypercubeGraph_one
    · exact le_antisymm
        hasIntervalTotalColoring_hypercubeGraph_two_four.colorable_totalGraph.chromaticNumber_le
        four_le_chromaticNumber_totalGraph_hypercubeGraph_two
  · rw [ite_eq_right hn2]
    have hn3 : 3 ≤ n := by omega
    apply le_antisymm (colorable_totalGraph_hypercubeGraph_of_three_le hn3).chromaticNumber_le
    have hlo := (hypercubeGraph n).maxDegree_add_one_le_chromaticNumber_totalGraph
    rw [maxDegree_hypercubeGraph] at hlo
    exact_mod_cast hlo

/-- Auxiliary spectrum construction: for every $n \ge 1$ and every $t$ between the minimum span and
$(n + 1)(n + 2) / 2$, the hypercube $Q_n$ admits an interval total $t$-coloring. -/
private theorem hasIntervalTotalColoring_hypercubeGraph_aux :
    ∀ {n t : ℕ}, 0 < n →
      (if n ≤ 2 then n + 2 else n + 1) ≤ t →
      t ≤ (n + 1) * (n + 2) / 2 →
      HasIntervalTotalColoring (hypercubeGraph n) t := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ m ih =>
    intro t _ hlo hhi
    by_cases hm0 : m = 0
    · subst hm0
      have ht : t = 3 := by simp at hlo hhi; omega
      subst ht
      exact hasIntervalTotalColoring_hypercubeGraph_one_three
    · by_cases hm1 : m = 1
      · subst hm1
        have ht_cases : t = 4 ∨ t = 5 ∨ t = 6 := by simp at hlo hhi; omega
        rcases ht_cases with rfl | rfl | rfl
        · exact hasIntervalTotalColoring_hypercubeGraph_two_four
        · exact hasIntervalTotalColoring_hypercubeGraph_succ_add_two
            hasIntervalTotalColoring_hypercubeGraph_one_three
        · exact hasIntervalTotalColoring_hypercubeGraph_succ_add_deg_add_two
            hasIntervalTotalColoring_hypercubeGraph_one_three
      · by_cases hm2 : m = 2
        · subst hm2
          have ht_cases : t = 4 ∨ t = 5 ∨ (6 ≤ t ∧ t ≤ 8) ∨ (8 ≤ t ∧ t ≤ 10) := by
            simp at hlo hhi; omega
          rcases ht_cases with rfl | rfl | ⟨h6, h8⟩ | ⟨h8, h10⟩
          · exact hasIntervalTotalColoring_hypercubeGraph_three_four
          · exact hasIntervalTotalColoring_hypercubeGraph_three_five
          · have hprev := ih (t := t - 2) (by omega) (by simp; omega) (by simp; omega)
            have heq : t - 2 + 2 = t := by omega
            exact heq ▸ hasIntervalTotalColoring_hypercubeGraph_succ_add_two hprev
          · have hprev := ih (t := t - 4) (by omega) (by simp; omega) (by simp; omega)
            have heq : t - 4 + 2 + 2 = t := by omega
            exact heq ▸ hasIntervalTotalColoring_hypercubeGraph_succ_add_deg_add_two hprev
        · have hm3 : 3 ≤ m := by omega
          have hm_n2 : ¬(m ≤ 2) := by omega
          have hsucc_n2 : ¬(m + 1 ≤ 2) := by omega
          rw [ite_eq_right hsucc_n2] at hlo
          by_cases ht_min : t = m + 2
          · subst ht_min
            exact hasIntervalTotalColoring_of_isRegularOfDegree_of_colorable
              (isRegularOfDegree_hypercubeGraph (m + 1))
              (colorable_totalGraph_hypercubeGraph_of_three_le (by omega))
          · have hquad : 2 * m + 2 ≤ (m + 1) * (m + 2) / 2 + 2 := by
              have hmul : 2 * (2 * m) ≤ (m + 1) * (m + 2) := by nlinarith
              omega
            by_cases ht_low : t ≤ (m + 1) * (m + 2) / 2 + 2
            · have hprev := ih (t := t - 2) (by omega)
                (by rw [ite_eq_right hm_n2]; omega) (by omega)
              have heq : t - 2 + 2 = t := by omega
              exact heq ▸ hasIntervalTotalColoring_hypercubeGraph_succ_add_two hprev
            · have hhi_sub : t - (m + 2) ≤ (m + 1) * (m + 2) / 2 := by
                have hprod : (m + 1 + 1) * (m + 1 + 2) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
                omega
              have hprev := ih (t := t - (m + 2)) (by omega)
                (by rw [ite_eq_right hm_n2]; omega) hhi_sub
              have heq : t - (m + 2) + m + 2 = t := by omega
              exact heq ▸ hasIntervalTotalColoring_hypercubeGraph_succ_add_deg_add_two hprev

/-- For every $n \ge 1$, the hypercube $Q_n$ is interval total colorable ($Q_n \in \mathcal{T}$). -/
theorem isIntervalTotalColorable_hypercubeGraph {n : ℕ} (hn : 0 < n) :
    IsIntervalTotalColorable (hypercubeGraph n) := by
  have hle : (if n ≤ 2 then n + 2 else n + 1) ≤ (n + 1) * (n + 2) / 2 := by
    by_cases hn2 : n ≤ 2
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [ite_eq_right hn2]
      have hmul : 2 * (n + 1) ≤ (n + 1) * (n + 2) := by nlinarith
      omega
  exact (hasIntervalTotalColoring_hypercubeGraph_aux hn le_rfl hle).isIntervalTotalColorable

/-- For every $n \ge 1$, the minimum interval total span of $Q_n$ equals $n + 2$ if $n \le 2$ and
$n + 1$ if $n \ge 3$. -/
theorem minIntervalTotalSpan_hypercubeGraph {n : ℕ} (hn : 0 < n) :
    minIntervalTotalSpan (hypercubeGraph n) = if n ≤ 2 then n + 2 else n + 1 := by
  have hle_top : (if n ≤ 2 then n + 2 else n + 1) ≤ (n + 1) * (n + 2) / 2 := by
    by_cases hn2 : n ≤ 2
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [ite_eq_right hn2]
      have hmul : 2 * (n + 1) ≤ (n + 1) * (n + 2) := by nlinarith
      omega
  apply le_antisymm
  · exact minIntervalTotalSpan_le (hasIntervalTotalColoring_hypercubeGraph_aux hn le_rfl hle_top)
  · have hchi_le := chromaticNumber_totalGraph_le_minIntervalTotalSpan
      (isIntervalTotalColorable_hypercubeGraph hn)
    rw [chromaticNumber_totalGraph_hypercubeGraph hn] at hchi_le
    by_cases hn2 : n ≤ 2
    · rw [ite_eq_left hn2] at hchi_le ⊢
      exact_mod_cast hchi_le
    · rw [ite_eq_right hn2] at hchi_le ⊢
      exact_mod_cast hchi_le

/-- For every $n \ge 1$, $W_\tau(Q_n) \ge \frac{(n + 1)(n + 2)}{2}$. -/
theorem le_maxIntervalTotalSpan_hypercubeGraph {n : ℕ} (hn : 0 < n) :
    (n + 1) * (n + 2) / 2 ≤ maxIntervalTotalSpan (hypercubeGraph n) := by
  have hle_top : (if n ≤ 2 then n + 2 else n + 1) ≤ (n + 1) * (n + 2) / 2 := by
    by_cases hn2 : n ≤ 2
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [ite_eq_right hn2]
      have hmul : 2 * (n + 1) ≤ (n + 1) * (n + 2) := by nlinarith
      omega
  exact le_maxIntervalTotalSpan (hasIntervalTotalColoring_hypercubeGraph_aux hn hle_top le_rfl)

/-- For every $n \ge 1$ and $t$ with $w_\tau(Q_n) \le t \le \frac{(n + 1)(n + 2)}{2}$, the
hypercube $Q_n$ admits an interval total $t$-coloring. -/
theorem hasIntervalTotalColoring_hypercubeGraph_of_le {n t : ℕ} (hn : 0 < n)
    (hlo : minIntervalTotalSpan (hypercubeGraph n) ≤ t)
    (hhi : t ≤ (n + 1) * (n + 2) / 2) :
    HasIntervalTotalColoring (hypercubeGraph n) t := by
  rw [minIntervalTotalSpan_hypercubeGraph hn] at hlo
  exact hasIntervalTotalColoring_hypercubeGraph_aux hn hlo hhi

/-- For every $n \ge 1$, the maximum interval total span of $Q_n$ is
$W_\tau(Q_n) = \frac{(n + 1)(n + 2)}{2}$. -/
theorem maxIntervalTotalSpan_hypercubeGraph {n : ℕ} (hn : 0 < n) :
    maxIntervalTotalSpan (hypercubeGraph n) = (n + 1) * (n + 2) / 2 := by
  apply le_antisymm
  · have hmax := hasIntervalTotalColoring_maxIntervalTotalSpan
      (isIntervalTotalColorable_hypercubeGraph hn)
    have hedge := hasIntervalEdgeColoring_hypercubeGraph_succ_of_total hmax
    exact le_div_two_of_hasIntervalEdgeColoring_hypercubeGraph hedge
  · exact le_maxIntervalTotalSpan_hypercubeGraph hn

/-- For every $n \ge 1$ and $t \in \mathbb{N}$, the hypercube $Q_n$ has an interval total
$t$-coloring if and only if $w_\tau(Q_n) \le t \le W_\tau(Q_n)$. -/
theorem hasIntervalTotalColoring_hypercubeGraph_iff {n t : ℕ} (hn : 0 < n) :
    HasIntervalTotalColoring (hypercubeGraph n) t ↔
      minIntervalTotalSpan (hypercubeGraph n) ≤ t ∧
        t ≤ maxIntervalTotalSpan (hypercubeGraph n) := by
  constructor
  · intro ht
    exact ⟨minIntervalTotalSpan_le ht, le_maxIntervalTotalSpan ht⟩
  · rintro ⟨hlo, hhi⟩
    rw [maxIntervalTotalSpan_hypercubeGraph hn] at hhi
    exact hasIntervalTotalColoring_hypercubeGraph_of_le hn hlo hhi

/-- For every $n \ge 3$ and $t \in \mathbb{N}$, the hypercube $Q_n$ has an interval total
$t$-coloring if and only if $n + 1 \le t \le \frac{(n + 1)(n + 2)}{2}$. -/
theorem hasIntervalTotalColoring_hypercubeGraph_iff_of_three_le {n t : ℕ} (hn : 3 ≤ n) :
    HasIntervalTotalColoring (hypercubeGraph n) t ↔
      n + 1 ≤ t ∧ t ≤ (n + 1) * (n + 2) / 2 := by
  have hn_pos : 0 < n := by omega
  have hn2 : ¬(n ≤ 2) := by omega
  rw [hasIntervalTotalColoring_hypercubeGraph_iff hn_pos,
    minIntervalTotalSpan_hypercubeGraph hn_pos, ite_eq_right hn2,
    maxIntervalTotalSpan_hypercubeGraph hn_pos]

/-- Concrete intended-domain evaluation on $Q_4$: $w_\tau(Q_4) = 5$, $W_\tau(Q_4) = 15$, and $Q_4$
admits an interval total $10$-coloring. -/
theorem hypercubeGraph_four_spans_and_ten :
    minIntervalTotalSpan (hypercubeGraph 4) = 5 ∧
      maxIntervalTotalSpan (hypercubeGraph 4) = 15 ∧
      HasIntervalTotalColoring (hypercubeGraph 4) 10 :=
  ⟨by rw [minIntervalTotalSpan_hypercubeGraph (by decide)]; decide,
   by rw [maxIntervalTotalSpan_hypercubeGraph (by decide)],
   (hasIntervalTotalColoring_hypercubeGraph_iff_of_three_le (by decide)).mpr (by decide)⟩

end HypercubeMainResults

end Papers.arxiv_1408_2317
