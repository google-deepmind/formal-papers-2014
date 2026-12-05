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

public import Papers.arxiv_1410_0742.StirlingSpecialization
public import Papers.arxiv_1410_0742.HsuShiue
import Mathlib.Tactic.Ring

/-!
# Lemma 3 and Generalized Lemma 4

Formalizes the right-to-left greedy column decomposition (Lemma 3, repaired for boards satisfying
$j + 1 \le h(j)$), the recurrence and comparison API for two-parameter generalized Stirling numbers
$S^{c,0}_{s,q}[n,k]$, and both forms of Lemma 4 (Eqs. (2) and (3)) on the generalized $(VU)^n V$
board $J'_{n,\alpha,c}$ and $J'_{n,\alpha}$.

## Main declarations

- `jPrimeBoard_height_mono`, `jGeneralPrimeBoard_height_mono`: height monotonicity of `jPrimeBoard`
  and `jGeneralPrimeBoard`.
- `lemma1Set`, `lemma1Condition`, `lemma1_exists_unique`, `lemma1_jGeneralPrimeBoard`: existence
  and uniqueness of the greedy column subset $\mathcal{C}$ (Lemma 3, `main.tex:196`).
- `genStirlingCD_zero_zero`, `genStirlingCD_zero_succ`, `genStirlingCD_succ_zero_of_zero`,
  `genStirlingCD_succ_succ_zero_d`, `genStirlingCD_one_zero_eq`,
  `genStirlingCD_zero_eq_genStirlingCDPrime_zero`: recurrence and equivalence API for
  $S^{c,0}_{s,q}[n,k]$.
- `lemmaAlpha_general_oh`, `lemmaAlpha_general_oh1`, `lemmaAlpha_oh`, `lemmaAlpha_oh1`:
  Lemma 4, Eqs. (2) and (3) (`main.tex:202-222`) on `jGeneralPrimeBoard` and `jPrimeBoard`.

## Source correspondence

- `arXiv:1410.0742v1`, `main.tex` Section 3 (Lemma 3, Lemma 4, Eqs. (2)-(3), `L196-222`), under
  standard Lean axioms.
-/

namespace Papers.arxiv_1410_0742

open Finset Real

public section

/-! ### Height monotonicity for `jPrimeBoard` and `jGeneralPrimeBoard` -/

/-- Monotonicity of column heights for `jPrimeBoard n α`. -/
theorem jPrimeBoard_height_mono (n : ℕ) (α : ℝ) : Monotone (jPrimeBoard n α).height :=
  fun _ _ h ↦ Nat.add_le_add_right h 1

/-- Monotonicity of column heights for `jGeneralPrimeBoard n α c`. -/
theorem jGeneralPrimeBoard_height_mono (n : ℕ) (α c : ℝ) :
    Monotone (jGeneralPrimeBoard n α c).height :=
  fun _ _ h ↦ Nat.add_le_add_right h 1

/-! ### Lemma 3: unique greedy column subset -/

private def lemma1Prefix {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h) : ℕ → Finset (Fin n)
  | 0 => ∅
  | m + 1 =>
      let prev := lemma1Prefix h ϕ m
      if hm : m < n then
        let j : Fin n := ⟨m, hm⟩
        if ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧ h j - (1 + #prev) ≤ r₀.1 then
          insert j prev
        else prev
      else prev

private theorem lemma1Prefix_lt {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h) (m : ℕ) :
    ∀ x ∈ lemma1Prefix h ϕ m, x.1 < m := by
  induction m with
  | zero => intro x hx; simp [lemma1Prefix] at hx
  | succ m ih =>
      intro x hx; dsimp only [lemma1Prefix] at hx; split_ifs at hx
      · exact (Finset.mem_insert.mp hx).elim (fun e ↦ e ▸ Nat.lt_succ_self m)
          fun hx' ↦ Nat.lt_succ_of_lt (ih x hx')
      · exact Nat.lt_succ_of_lt (ih x hx)
      · exact Nat.lt_succ_of_lt (ih x hx)

private theorem mem_lemma1Prefix_iff_of_le {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h)
    {m k : ℕ} (hmk : m ≤ k) {x : Fin n} (hxm : x.1 < m) :
    x ∈ lemma1Prefix h ϕ k ↔ x ∈ lemma1Prefix h ϕ m := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rfl
      · have hne : x.1 ≠ k := by omega
        exact (by dsimp only [lemma1Prefix]; split_ifs <;> simp [Fin.ext_iff, hne] :
          x ∈ lemma1Prefix h ϕ (k + 1) ↔ x ∈ lemma1Prefix h ϕ k).trans
          (ih (Nat.lt_succ_iff.mp hlt))

/-- Right-to-left greedy subset $\mathcal{C}$ of columns of a rook placement `ϕ`, defined
inductively on column index `j` (`main.tex:196`). -/
def lemma1Set {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h) : Finset (Fin n) :=
  lemma1Prefix h ϕ n

private theorem lemma1Set_filter_eq_prefix {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h)
    (j : Fin n) : (lemma1Set h ϕ).filter (· < j) = lemma1Prefix h ϕ j.1 := by
  ext x; simp only [lemma1Set, Finset.mem_filter]
  exact ⟨fun ⟨hx, hlt⟩ ↦ (mem_lemma1Prefix_iff_of_le h ϕ j.2.le hlt).mp hx,
    fun hx ↦ let hlt := lemma1Prefix_lt h ϕ j.1 x hx
      ⟨(mem_lemma1Prefix_iff_of_le h ϕ j.2.le hlt).mpr hx, hlt⟩⟩

/-- Characterization of membership in `lemma1Set h ϕ` via the greedy bottom-row threshold. -/
theorem mem_lemma1Set {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h) (j : Fin n) :
    j ∈ lemma1Set h ϕ ↔
      ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧
        h j - (1 + #{j' ∈ lemma1Set h ϕ | j' < j}) ≤ r₀.1 := by
  have hmem := mem_lemma1Prefix_iff_of_le h ϕ (j.2 : j.1 + 1 ≤ n) (Nat.lt_succ_self j.1)
  have hnot : j ∉ lemma1Prefix h ϕ j.1 := fun hj ↦ Nat.lt_irrefl j.1 (lemma1Prefix_lt h ϕ j.1 j hj)
  have hstep : j ∈ lemma1Prefix h ϕ (j.1 + 1) ↔
      ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧ h j - (1 + #(lemma1Prefix h ϕ j.1)) ≤ r₀.1 := by
    dsimp only [lemma1Prefix]; split_ifs with hm hcond
    · exact ⟨fun _ ↦ hcond, fun _ ↦ Finset.mem_insert_self j _⟩
    · exact ⟨fun hmem' ↦ absurd hmem' hnot, fun hc ↦ absurd hc hcond⟩
    · exact absurd j.2 hm
  rw [lemma1Set, hmem, hstep, ← lemma1Set, lemma1Set_filter_eq_prefix]

/-- Condition characterizing the greedy column subset $\mathcal{C}$ in Lemma 3
(`main.tex:196`): columns in `C` have their rook in the bottom `1 + t` cells, while columns not
in `C` have at least `1 + t` uncanceled rook-free cells, where `t = #{j' ∈ C | j' < j}`. -/
def lemma1Condition {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h)
    (C : Finset (Fin n)) : Prop :=
  (∀ j ∈ C, ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧
    h j - (1 + #{j' ∈ C | j' < j}) ≤ r₀.1) ∧
  (∀ j ∉ C, 1 + #{j' ∈ C | j' < j} ≤
    #{r : Fin (h j) | ¬ ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧ r ≤ r₀})

/-- Unfolding characterization of `lemma1Condition`. -/
theorem lemma1Condition_def {n : ℕ} (h : Fin n → ℕ) (ϕ : RookPlacement h)
    (C : Finset (Fin n)) :
    lemma1Condition h ϕ C ↔
      (∀ j ∈ C, ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧
        h j - (1 + #{j' ∈ C | j' < j}) ≤ r₀.1) ∧
      (∀ j ∉ C, 1 + #{j' ∈ C | j' < j} ≤
        #{r : Fin (h j) | ¬ ∃ r₀ : Fin (h j), ϕ.pos j = some r₀ ∧ r ≤ r₀}) := by
  rw [lemma1Condition]

private theorem card_filter_lt_le_val {n : ℕ} (C : Finset (Fin n)) (j : Fin n) :
    #{j' ∈ C | j' < j} ≤ j.1 := by
  simpa using Finset.card_le_card (s := (C.filter (· < j)).map ⟨Fin.val, Fin.val_injective⟩)
    (t := Finset.range j.1) fun _ hx ↦ let ⟨_, hj, he⟩ := Finset.mem_map.mp hx
      Finset.mem_range.mpr (he ▸ (Finset.mem_filter.mp hj).2)

private theorem card_uncanceled_of_some {m : ℕ} {p : Option (Fin m)} {r₀ : Fin m}
    (hp : p = some r₀) :
    #{r : Fin m | ¬ ∃ r₁ : Fin m, p = some r₁ ∧ r ≤ r₁} + (r₀.1 + 1) = m := by
  have heq : (Finset.univ.filter fun r : Fin m ↦ ¬ ∃ r₁ : Fin m, p = some r₁ ∧ r ≤ r₁) =
      Finset.univ.filter fun r : Fin m ↦ ¬ (r ≤ r₀) := by ext r; simp [hp]
  have hle : #{r : Fin m | r ≤ r₀} = r₀.1 + 1 := by
    have hmap : Finset.univ.filter (fun r : Fin m ↦ r ≤ r₀) =
        Finset.univ.map ⟨Fin.castLE r₀.2, Fin.castLE_injective _⟩ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hr ↦ ⟨⟨r.1, Nat.lt_succ_of_le hr⟩, Fin.ext rfl⟩,
        fun ⟨x, hx⟩ ↦ hx ▸ Nat.lt_succ_iff.mp x.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [heq, ← hle, add_comm]
  simpa using Finset.card_filter_add_card_filter_not (fun r : Fin m ↦ r ≤ r₀) (s := Finset.univ)

/-- Lemma 3 (`main.tex:196`, repaired for `∀ j : Fin n, j.1 + 1 ≤ h j`): there exists a
unique subset `C` of columns satisfying `lemma1Condition h ϕ C`. -/
theorem lemma1_exists_unique {n : ℕ} {h : Fin n → ℕ} (hh : ∀ j : Fin n, j.1 + 1 ≤ h j)
    (ϕ : RookPlacement h) : ∃! C : Finset (Fin n), lemma1Condition h ϕ C := by
  refine ⟨lemma1Set h ϕ, ?_, ?_⟩
  · dsimp only; rw [lemma1Condition_def]
    refine ⟨fun j hj ↦ (mem_lemma1Set h ϕ j).mp hj, fun j hj ↦ ?_⟩
    have hbound : 1 + #{j' ∈ lemma1Set h ϕ | j' < j} ≤ h j := by
      have := card_filter_lt_le_val (lemma1Set h ϕ) j; have := hh j; omega
    cases hp : ϕ.pos j with
    | none => simpa [hp] using hbound
    | some r₀ =>
        have hlt : r₀.1 < h j - (1 + #{j' ∈ lemma1Set h ϕ | j' < j}) :=
          not_le.mp fun hge ↦ hj ((mem_lemma1Set h ϕ j).mpr ⟨r₀, hp, hge⟩)
        have hcard := card_uncanceled_of_some hp; rw [hp] at hcard; omega
  · intro C hC; rw [lemma1Condition_def] at hC
    have hmem : ∀ m (j : Fin n), j.1 = m → (j ∈ C ↔ j ∈ lemma1Set h ϕ) := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
          intro j hj; subst hj
          have hfilt : C.filter (· < j) = (lemma1Set h ϕ).filter (· < j) := by
            ext j'; simp only [Finset.mem_filter]; exact and_congr_left fun hlt ↦ ih j'.1 hlt j' rfl
          have hbound : 1 + #{j' ∈ C | j' < j} ≤ h j := by
            have := card_filter_lt_le_val C j; have := hh j; omega
          constructor
          · intro hjC; rw [mem_lemma1Set, ← hfilt]; exact hC.1 j hjC
          · intro hjS; by_contra hjC
            obtain ⟨r₀, hr₀, hge⟩ := (mem_lemma1Set h ϕ j).mp hjS
            rw [← hfilt] at hge
            have hunc := hC.2 j hjC; have hcard := card_uncanceled_of_some hr₀; omega
    ext j; exact hmem j.1 j rfl

/-- Specialization of `lemma1_exists_unique` to `jGeneralPrimeBoard n α c`. -/
theorem lemma1_jGeneralPrimeBoard (n : ℕ) (α c : ℝ)
    (ϕ : RookPlacement (jGeneralPrimeBoard n α c).height) :
    ∃! C : Finset (Fin n), lemma1Condition (jGeneralPrimeBoard n α c).height ϕ C :=
  lemma1_exists_unique (fun _ ↦ le_rfl) ϕ

/-! ### Helper API for `genStirlingCD` -/

private theorem rookWeightSum_congr_board {n : ℕ} {B₁ B₂ : WeightedBoard n} (hB : B₁ = B₂)
    (R₁ : RookRule B₁.height) (R₂ : RookRule B₂.height) (hR : HEq R₁ R₂) (s q : ℝ) (k : ℕ) :
    rookWeightSum B₁ R₁ s q k = rookWeightSum B₂ R₂ s q k := by
  subst hB; cases eq_of_heq hR; rfl

private theorem jCD_init_height_mono (n : ℕ) (c d : ℝ) : Monotone (jCD (n + 1) c d).init.height :=
  fun _ _ h ↦ h

private theorem rookWeightSum_jCD_init (n : ℕ) (c d s : ℝ) {q : ℝ} (hq : 0 < q) (m : ℕ)
    (R : RookRule (jCD (n + 1) c d).init.height) :
    rookWeightSum (jCD (n + 1) c d).init R s q m =
      rookWeightSum (jCD n c d) (defaultRule (jBoard_height_mono n)) s q m :=
  rookWeightSum_eq_of_colSum _ _ R _ s hq m fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

private theorem rookWeightSum_zero_zero (B : WeightedBoard 0) (R : RookRule B.height) (s q : ℝ) :
    rookWeightSum B R s q 0 = 1 := by
  rw [rookWeightSum_def]
  have hcard : placementsOfCard B.height 0 = {⟨fun j ↦ Fin.elim0 j⟩} := by
    ext ϕ; simp only [mem_placementsOfCard, Finset.mem_singleton]
    exact ⟨fun _ ↦ RookPlacement.ext (funext fun j ↦ Fin.elim0 j),
      fun h ↦ h ▸ by simp [RookPlacement.rookCount_def]⟩
  rw [hcard, Finset.sum_singleton, placementWeight_def, Fin.prod_univ_zero]

private theorem sum_fin_ite_last {h m : ℕ} (hh : h = m + 1) (f : Fin h → ℝ) (a c : ℝ)
    (hf : ∀ r : Fin h, f r = if r.1 = m then a else c) :
    (∑ r : Fin h, f r) = a + c * (m : ℝ) := by
  rw [Fintype.sum_equiv (finCongr hh) f (fun r : Fin (m + 1) ↦ if r.1 = m then a else c)
      (fun r ↦ by rw [hf, finCongr_apply, Fin.val_cast]), Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte]
  have hcast : ∀ r : Fin m, (if (r : ℕ) = m then a else c) = c :=
    fun r ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.is_lt r).ne
  simp [hcast, mul_comm, add_comm]

/-- Initial condition $S^{c,d}_{s,q}[0,0] = 1$. -/
theorem genStirlingCD_zero_zero (c d s q : ℝ) : genStirlingCD c d s q 0 0 = 1 := by
  rw [genStirlingCD_of_le c d s q (le_refl 0), Nat.sub_self]
  exact rookWeightSum_zero_zero (jCD 0 c d) _ s q

/-- Initial condition $S^{c,d}_{s,q}[0,k+1] = 0$. -/
theorem genStirlingCD_zero_succ (c d s q : ℝ) (k : ℕ) : genStirlingCD c d s q 0 (k + 1) = 0 :=
  genStirlingCD_of_lt c d s q (Nat.zero_lt_succ k)

/-- Initial condition $S^{c,0}_{s,q}[n+1,0] = 0$. -/
theorem genStirlingCD_succ_zero_of_zero (c s q : ℝ) (n : ℕ) :
    genStirlingCD c 0 s q (n + 1) 0 = 0 := by
  rw [genStirlingCD_of_le c 0 s q (Nat.zero_le _), Nat.sub_zero, rookWeightSum_def]
  suffices h : placementsOfCard (jCD (n + 1) c 0).height (n + 1) = ∅ by rw [h, Finset.sum_empty]
  ext ϕ; simp only [mem_placementsOfCard, Finset.notMem_empty, iff_false]
  have hnone : ϕ.pos 0 = none := by
    cases h : ϕ.pos 0 with | none => rfl | some r => exact absurd r.2 (by simp [jCD_height])
  have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦ (ϕ.pos j).isSome) ⊆ Finset.univ.erase 0 :=
    fun j hj ↦ Finset.mem_erase.mpr
      ⟨by rintro rfl; have h0 := (Finset.mem_filter.mp hj).2; simp [hnone] at h0,
       Finset.mem_univ j⟩
  have hle : ϕ.rookCount ≤ n := by
    rw [RookPlacement.rookCount_def]; exact (Finset.card_le_card hsub).trans_eq (by simp)
  omega

private theorem sum_jCD_last_zero (n : ℕ) (c : ℝ) :
    (∑ r : Fin ((jCD (n + 1) c 0).height (Fin.last n)),
      (jCD (n + 1) c 0).defaultPW (Fin.last n) r) = c * (n : ℝ) := by
  simp_rw [jCD_defaultPW, add_zero, ite_self]
  rw [Finset.sum_const, Finset.card_fin, jCD_height, Fin.val_last, nsmul_eq_mul, mul_comm]

/-- Recurrence for $S^{c,0}_{s,q}[n+1,k+1]$ valid for all $n, k \in \mathbb{N}$. -/
theorem genStirlingCD_succ_succ_zero_d (c s : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genStirlingCD c 0 s q (n + 1) (k + 1) =
      (if n = 0 then 1 else q ^ (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ)))) *
        genStirlingCD c 0 s q n k +
      (if n = 0 then 0
        else Real.qBracket q (c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((k : ℝ) + 1)))) *
        genStirlingCD c 0 s q n (k + 1) := by
  by_cases hn0 : n = 0
  · subst hn0; cases k with
    | zero =>
        simp only [↓reduceIte, one_mul, zero_mul, add_zero]
        rw [genStirlingCD_zero_zero, genStirlingCD_of_le c 0 s q (le_refl 1), Nat.sub_self,
          rookWeightSum_succ_zero_eq (jCD 1 c 0) _ (defaultRule (jCD_init_height_mono 0 c 0)) s hq,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [jCD_height] :
            (jCD 1 c 0).height (Fin.last 0) = 0) h),
          one_mul, rookWeightSum_jCD_init 0 c 0 s hq 0, ← Nat.sub_self 0,
          ← genStirlingCD_of_le c 0 s q (le_refl 0), genStirlingCD_zero_zero]
    | succ k' => simp
  · by_cases hkn : k ≤ n
    · rw [genStirlingCD_of_le c 0 s q (Nat.succ_le_succ hkn), Nat.succ_sub_succ]
      have hh : (jCD (n + 1) c 0).height (Fin.last n) ≠ 0 := by simpa [jCD_height] using hn0
      rcases eq_or_lt_of_le hkn with hkn_eq | hlt
      · rw [hkn_eq, Nat.sub_self, rookWeightSum_succ_zero_eq (jCD (n + 1) c 0) _
            (defaultRule (jCD_init_height_mono n c 0)) s hq,
          rookWeightSum_jCD_init n c 0 s hq 0,
          genStirlingCD_of_lt c 0 s q (Nat.lt_succ_self n), mul_zero, add_zero,
          genStirlingCD_of_le c 0 s q (le_refl n), Nat.sub_self,
          ite_eq_right_iff.mpr (fun h ↦ (hh h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim), sum_jCD_last_zero]; simp
      · have hnk : n - k = (n - (k + 1)) + 1 := by omega
        rw [hnk, rookWeightSum_succ_succ_eq (jCD (n + 1) c 0) _
            (defaultRule (jCD_init_height_mono n c 0)) s hq (n - (k + 1)),
          rookWeightSum_jCD_init n c 0 s hq _, rookWeightSum_jCD_init n c 0 s hq _, ← hnk,
          genStirlingCD_of_le c 0 s q hkn, genStirlingCD_of_le c 0 s q hlt,
          ite_eq_right_iff.mpr (fun h ↦ (hh h).elim), ite_eq_right_iff.mpr (fun h ↦ (hh h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim),
          sum_jCD_last_zero n c, Nat.cast_sub hkn,
          show ((n - (k + 1) : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) by
            rw [Nat.cast_sub hlt]; push_cast; ring]
    · have hlt := Nat.lt_of_not_ge hkn
      rw [genStirlingCD_of_lt c 0 s q (Nat.succ_lt_succ hlt), genStirlingCD_of_lt c 0 s q hlt,
        genStirlingCD_of_lt c 0 s q (Nat.lt_succ_of_lt hlt), mul_zero, mul_zero, add_zero]

/-- Specialization $S^{1,0}_{s,q}[n,k] = S_{s,q}[n,k]$. -/
theorem genStirlingCD_one_zero_eq (s q : ℝ) (n k : ℕ) :
    genStirlingCD 1 0 s q n k = genStirling s q n k := by
  by_cases hkn : k ≤ n
  · rw [genStirlingCD_of_le 1 0 s q hkn, genStirling_of_le s q hkn]
    exact rookWeightSum_congr_board (jCD_one_zero_eq n) _ _ HEq.rfl s q (n - k)
  · have hlt := Nat.lt_of_not_ge hkn
    rw [genStirlingCD_of_lt 1 0 s q hlt, genStirling_of_lt s q hlt]

/-- Equivalence $S^{c,0}_{s,q}[n,k] = S'^{c,0}_{s,q}[n,k]$ between `jCD n c 0` and
`jCDPrime n c 0`. -/
theorem genStirlingCD_zero_eq_genStirlingCDPrime_zero (c s : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genStirlingCD c 0 s q n k = genStirlingCDPrime c 0 s q n k := by
  by_cases hkn : k ≤ n
  · rw [genStirlingCD_of_le c 0 s q hkn, genStirlingCDPrime_of_le c 0 s q hkn,
      rookWeightSum_eq_sum_powersetCard (jCD n c 0) _ s hq (n - k),
      rookWeightSum_eq_sum_powersetCard (jCDPrime n c 0) _ s hq (n - k)]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hsumP : (∑ r : Fin ((jCDPrime n c 0).height j), (jCDPrime n c 0).defaultPW j r) =
        c * (j.1 : ℝ) := by
      rw [sum_fin_ite_last (jCDPrime_height n c 0 j) _ 0 c (fun _ ↦ jCDPrime_defaultPW _ _ _ _ _),
        zero_add]
    by_cases hj : j.1 = 0
    · have h0 : (jCD n c 0).height j = 0 := by simp [jCD_height, hj]
      have h1 : (jCDPrime n c 0).height j ≠ 0 := by simp [jCDPrime_height]
      have hfilt : S.filter (· < j) = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ hlt ↦
        Nat.not_lt_zero x.1 (hj ▸ hlt)
      rw [colSetWeight_def, colSetWeight_def, ite_eq_left_iff.mpr (fun h ↦ (h h0).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        show colTotalSum (jCDPrime n c 0) s S j = 0 by rw [colTotalSum_def, hsumP, hfilt, hj]; simp]
      by_cases hjS : j ∈ S <;> simp [hjS]
    · have h1 : (jCD n c 0).height j ≠ 0 := by simp [jCD_height, hj]
      have h2 : (jCDPrime n c 0).height j ≠ 0 := by simp [jCDPrime_height]
      have hsum1 : (∑ r : Fin ((jCD n c 0).height j), (jCD n c 0).defaultPW j r) =
          c * (j.1 : ℝ) := by
        simp_rw [jCD_defaultPW, add_zero, ite_self]
        rw [Finset.sum_const, Finset.card_fin, jCD_height, nsmul_eq_mul, mul_comm]
      rw [colSetWeight_def, colSetWeight_def, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), colTotalSum_def, colTotalSum_def, hsum1, hsumP]
  · have hlt := Nat.lt_of_not_ge hkn
    rw [genStirlingCD_of_lt c 0 s q hlt, genStirlingCDPrime_of_lt c 0 s q hlt]

/-! ### Generalized Lemma 4 (Eqs. (2) and (3)) -/

private theorem eq_zero_or_succ_add (k : ℕ) : k = 0 ∨ ∃ k', k = k' + 1 :=
  k.eq_zero_or_pos.imp id fun h ↦ ⟨k - 1, (Nat.sub_add_cancel h).symm⟩

private theorem rpow_mul_natCast {q : ℝ} (hq : 0 < q) (p : ℝ) (m : ℕ) :
    (q ^ p) ^ m = q ^ (p * (m : ℝ)) := by
  rw [← Real.rpow_natCast (q ^ p) m, ← Real.rpow_mul hq.le]

private theorem rpow_three_eq_two {q : ℝ} (hq : 0 < q) {a b c d e : ℝ}
    (h : a + b + c = d + e) : q ^ a * q ^ b * q ^ c = q ^ d * q ^ e := by
  rw [← Real.rpow_add hq, ← Real.rpow_add hq, h, Real.rpow_add hq]

private theorem real_qBracket_add_eq {q : ℝ} (hq : 0 < q) {a b c : ℝ} (h : a + b = c) :
    Real.qBracket q a + q ^ a * Real.qBracket q b = Real.qBracket q c := by
  rw [← Real.qBracket_add hq, h]

private theorem sum_range_succ_shift_add {f : ℕ → ℝ} {n : ℕ} (htop : f (n + 1) = 0) :
    (∑ r ∈ Finset.range (n + 1), f (r + 1)) + f 0 = ∑ r ∈ Finset.range (n + 1), f r := by
  rw [← Finset.sum_range_succ' f (n + 1), Finset.sum_range_succ f (n + 1), htop, add_zero]

private theorem add_assoc_swap (a b₁ b₂ : ℝ) : a + (b₁ + b₂) = b₁ + (b₂ + a) := by ring
private theorem add_assoc_swap2 (a b c : ℝ) : (a + b) + c = b + (a + c) := by ring

private theorem rookWeightSum_jGeneralPrimeBoard_init (n : ℕ) (α c s : ℝ) {q : ℝ} (hq : 0 < q)
    (m : ℕ) :
    rookWeightSum (jGeneralPrimeBoard (n + 1) α c).init
        (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s q m =
      rookWeightSum (jGeneralPrimeBoard n α c)
        (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s q m :=
  rookWeightSum_eq_of_colSum _ _ _ _ s hq m fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

private theorem rookWeightSum_gt_width_eq_zero {n : ℕ} (B : WeightedBoard n)
    (R : RookRule B.height) (s q : ℝ) {m : ℕ} (hm : n < m) : rookWeightSum B R s q m = 0 := by
  rw [rookWeightSum_def]
  suffices h : placementsOfCard B.height m = ∅ by rw [h, Finset.sum_empty]
  ext ϕ; simp only [mem_placementsOfCard, Finset.notMem_empty, iff_false]
  have hle : ϕ.rookCount ≤ n := by
    rw [RookPlacement.rookCount_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  omega

private theorem sum_jGeneralPrimeBoard_last (n : ℕ) (α c : ℝ) :
    (∑ r : Fin ((jGeneralPrimeBoard (n + 1) α c).height (Fin.last n)),
      (jGeneralPrimeBoard (n + 1) α c).defaultPW (Fin.last n) r) = α + c * (n : ℝ) :=
  sum_fin_ite_last (jGeneralPrimeBoard_height (n + 1) α c (Fin.last n)) _ α c
    fun _ ↦ by rw [jGeneralPrimeBoard_defaultPW, Fin.val_last]

private theorem jGeneralPrimeBoard_rec_self (n : ℕ) (α c s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum (jGeneralPrimeBoard (n + 1) α c)
        (defaultRule (jGeneralPrimeBoard_height_mono (n + 1) α c)) s q 0 =
      q ^ (α + c * (n : ℝ)) *
        rookWeightSum (jGeneralPrimeBoard n α c)
          (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s q 0 := by
  rw [rookWeightSum_succ_zero_eq (jGeneralPrimeBoard (n + 1) α c) _
      (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s hq,
    rookWeightSum_jGeneralPrimeBoard_init n α c s hq 0, sum_jGeneralPrimeBoard_last n α c,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [jGeneralPrimeBoard_height])]

private theorem jGeneralPrimeBoard_rec_le {n k : ℕ} (hkn : k ≤ n) (α c s : ℝ)
    {q : ℝ} (hq : 0 < q) :
    rookWeightSum (jGeneralPrimeBoard (n + 1) α c)
        (defaultRule (jGeneralPrimeBoard_height_mono (n + 1) α c)) s q (n + 1 - k) =
      (if k = 0 then 0
        else q ^ (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ) + 1)) *
          rookWeightSum (jGeneralPrimeBoard n α c)
            (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s q (n - (k - 1))) +
        Real.qBracket q (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ))) *
          rookWeightSum (jGeneralPrimeBoard n α c)
            (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s q (n - k) := by
  have hh : (jGeneralPrimeBoard (n + 1) α c).height (Fin.last n) ≠ 0 := by
    simp [jGeneralPrimeBoard_height]
  rw [show n + 1 - k = (n - k) + 1 by omega,
    rookWeightSum_succ_succ_eq (jGeneralPrimeBoard (n + 1) α c) _
      (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s hq (n - k),
    rookWeightSum_jGeneralPrimeBoard_init n α c s hq _,
    rookWeightSum_jGeneralPrimeBoard_init n α c s hq _,
    ite_eq_right_iff.mpr fun h ↦ (hh h).elim, ite_eq_right_iff.mpr fun h ↦ (hh h).elim,
    sum_jGeneralPrimeBoard_last n α c, Nat.cast_sub hkn]
  congr 1
  rcases eq_zero_or_succ_add k with rfl | ⟨k', rfl⟩
  · simp [rookWeightSum_gt_width_eq_zero _ _ s q (Nat.lt_succ_self n)]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [show n - (k' + 1) + 1 = n - k' by omega,
      show ((n - k' : ℕ) : ℝ) = (n : ℝ) - ((k' + 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub (Nat.le_of_succ_le hkn)]; push_cast; ring]

private noncomputable def alphaOhRhs (α c s q : ℝ) (n k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1),
    q ^ (α * (r : ℝ)) * QAnalogue.qBinom (q ^ (c + s - 1)) n r * genStirlingCD c 0 s q r k *
      ∏ i ∈ Finset.range (n - r), Real.qBracket q (α + (c + s - 1) * (i : ℝ))

private theorem alphaDiag_succ_self (α c s : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    q ^ (α * ((n + 1 : ℕ) : ℝ)) * genStirlingCD c 0 s q (n + 1) (n + 1) =
      q ^ (α + c * (n : ℝ)) * (q ^ (α * (n : ℝ)) * genStirlingCD c 0 s q n n) := by
  rw [genStirlingCD_succ_succ_zero_d c s hq n n,
    genStirlingCD_of_lt c 0 s q (Nat.lt_succ_self n), mul_zero, add_zero]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim), sub_self, mul_zero, add_zero]
    push_cast; rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hq, ← Real.rpow_add hq]
    congr 2; ring

private theorem alphaOhRhs_diag (α c s q : ℝ) (m : ℕ) :
    alphaOhRhs α c s q m m = q ^ (α * (m : ℝ)) * genStirlingCD c 0 s q m m := by
  rw [alphaOhRhs, Finset.sum_range_succ]
  have hz : ∀ r ∈ Finset.range m, q ^ (α * (r : ℝ)) * QAnalogue.qBinom (q ^ (c + s - 1)) m r *
      genStirlingCD c 0 s q r m *
      ∏ i ∈ Finset.range (m - r), Real.qBracket q (α + (c + s - 1) * (i : ℝ)) = 0 :=
    fun r hr ↦ by rw [genStirlingCD_of_lt c 0 s q (Finset.mem_range.mp hr)]; ring
  simp [Finset.sum_eq_zero hz]

private theorem alphaOhRhs_succ_self (α c s : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    alphaOhRhs α c s q (n + 1) (n + 1) = q ^ (α + c * (n : ℝ)) * alphaOhRhs α c s q n n := by
  rw [alphaOhRhs_diag, alphaOhRhs_diag, alphaDiag_succ_self α c s hq n]

private theorem alphaOhRhs_succ_le (α c s : ℝ) {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) :
    alphaOhRhs α c s q (n + 1) k =
      (if k = 0 then 0 else q ^ (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ) + 1)) *
        alphaOhRhs α c s q n (k - 1)) +
        Real.qBracket q (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ))) *
          alphaOhRhs α c s q n k := by
  let p : ℝ := c + s - 1; let B := QAnalogue.qBinom (q ^ p); let S := genStirlingCD c 0 s q
  let P : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.range m, Real.qBracket q (α + p * (i : ℝ))
  have hsplit : alphaOhRhs α c s q (n + 1) k =
      (∑ r ∈ Finset.range (n + 1), q ^ (α * (r : ℝ)) * B n r * S r k * P (n - r) *
        Real.qBracket q (α + p * ((n - r : ℕ) : ℝ))) +
      ∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) * (q ^ p) ^ (n - r) *
        B n r * S (r + 1) k * P (n - r) := by
    rw [alphaOhRhs, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, QAnalogue.qBinom_zero_right,
      Nat.sub_zero, mul_one]
    have hstep : (∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) * B (n + 1) (r + 1) *
        S (r + 1) k * P (n + 1 - (r + 1))) =
        (∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) * B n (r + 1) * S (r + 1) k *
          P (n - r)) +
        ∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) * (q ^ p) ^ (n - r) *
          B n r * S (r + 1) k * P (n - r) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [B]; rw [Nat.succ_sub_succ, QAnalogue.qBinom_succ_succ']; ring
    rw [hstep, add_right_comm]; congr 1
    let f : ℕ → ℝ := fun r ↦ q ^ (α * (r : ℝ)) * B n r * S r k * P (n + 1 - r)
    have htop : f (n + 1) = 0 := by
      dsimp only [f, B]; rw [QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self n)]; ring
    have hfr : (∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) * B n (r + 1) *
        S (r + 1) k * P (n - r)) = ∑ r ∈ Finset.range (n + 1), f (r + 1) :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [f]; rw [Nat.succ_sub_succ]
    rw [hfr, show S 0 k * P (n + 1) = f 0 by dsimp only [f, B]; simp,
      sum_range_succ_shift_add htop]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    dsimp only [f, P]; rw [show n + 1 - r = (n - r) + 1 by omega, Finset.prod_range_succ]; ring
  rw [hsplit]
  rcases eq_zero_or_succ_add k with rfl | ⟨k', rfl⟩
  · simp only [↓reduceIte, zero_add, Nat.cast_zero, sub_zero]
    have hB0 : (∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) * (q ^ p) ^ (n - r) *
        B n r * S (r + 1) 0 * P (n - r)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by dsimp only [S]; rw [genStirlingCD_succ_zero_of_zero]; ring
    rw [hB0, add_zero, alphaOhRhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [show α + c * (n : ℝ) + (s - 1) * (n : ℝ) = α + p * ((n - 0 : ℕ) : ℝ) by
        simp only [Nat.sub_zero, p]; ring]; dsimp only [B, S, P]; ring
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      dsimp only [S]; rw [genStirlingCD_succ_zero_of_zero]; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hrec : (∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) *
        (q ^ p) ^ (n - r) * B n r * S (r + 1) (k' + 1) * P (n - r)) =
        (∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) * (q ^ p) ^ (n - r) * B n r *
          (if r = 0 then 1 else q ^ (c * (r : ℝ) + (s - 1) * ((r : ℝ) - (k' : ℝ)))) *
          S r k' * P (n - r)) +
        ∑ r ∈ Finset.range (n + 1), q ^ (α * ((r + 1 : ℕ) : ℝ)) * (q ^ p) ^ (n - r) * B n r *
          (if r = 0 then 0
            else Real.qBracket q (c * (r : ℝ) + (s - 1) * ((r : ℝ) - ((k' : ℝ) + 1)))) *
          S r (k' + 1) * P (n - r) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [S]; rw [genStirlingCD_succ_succ_zero_d c s hq r k']; ring
    rw [hrec, add_assoc_swap]; congr 1
    · rw [alphaOhRhs, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hkr : k' ≤ r
      · rcases eq_or_ne r 0 with rfl | hr0
        · obtain rfl : k' = 0 := Nat.le_zero.mp hkr
          simp only [Nat.cast_zero, zero_add, mul_one, Nat.sub_zero, ↓reduceIte]
          rw [rpow_mul_natCast hq, ← Real.rpow_add hq, show α * ((0 + 1 : ℕ) : ℝ) + p * (n : ℝ) =
            α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((0 + 1 : ℕ) : ℝ) + 1) by
            simp only [p]; push_cast; ring]
          dsimp only [B, S, P, p]; simp only [mul_zero, Real.rpow_zero]; ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), rpow_mul_natCast hq, Nat.cast_sub hrn]
          have hrp := rpow_three_eq_two hq (show α * ((r + 1 : ℕ) : ℝ) + p * ((n : ℝ) - (r : ℝ)) +
              (c * (r : ℝ) + (s - 1) * ((r : ℝ) - (k' : ℝ))) =
              (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((k' + 1 : ℕ) : ℝ) + 1)) + α * (r : ℝ) by
            simp only [p]; push_cast; ring)
          rw [mul_right_comm _ (B n r), hrp]; dsimp only [B, S, P, p]; ring
      · dsimp only [S]; rw [genStirlingCD_of_lt c 0 s q (Nat.lt_of_not_ge hkr)]; ring
    · rw [← Finset.sum_add_distrib, alphaOhRhs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rcases eq_or_ne r 0 with rfl | hr0
      · dsimp only [S]; rw [genStirlingCD_zero_succ]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), rpow_mul_natCast hq, Nat.cast_sub hrn]
        have hrp : q ^ (α * ((r + 1 : ℕ) : ℝ)) * q ^ (p * ((n : ℝ) - (r : ℝ))) =
            q ^ (α * (r : ℝ)) * q ^ (α + p * ((n : ℝ) - (r : ℝ))) := by
          rw [← Real.rpow_add hq, show α * ((r + 1 : ℕ) : ℝ) + p * ((n : ℝ) - (r : ℝ)) =
            (α + p * ((n : ℝ) - (r : ℝ))) + α * (r : ℝ) by push_cast; ring, Real.rpow_add hq]; ring
        have hbr := real_qBracket_add_eq hq (show (α + p * ((n : ℝ) - (r : ℝ))) +
            (c * (r : ℝ) + (s - 1) * ((r : ℝ) - ((k' : ℝ) + 1))) =
            α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((k' + 1 : ℕ) : ℝ)) by
          simp only [p]; push_cast; ring)
        rw [hrp, ← hbr]; dsimp only [B, S, P, p]; ring

private noncomputable def alphaOh1Rhs (α c s q : ℝ) (n k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1),
    q ^ (α * (k : ℝ)) * genStirlingCD c 0 s q n r * QAnalogue.qBinom (q ^ (s - 1)) r k *
      ∏ i ∈ Finset.range (r - k), Real.qBracket q (α + (i : ℝ) * (s - 1))

private theorem alphaOh1Rhs_diag (α c s q : ℝ) (m : ℕ) :
    alphaOh1Rhs α c s q m m = q ^ (α * (m : ℝ)) * genStirlingCD c 0 s q m m := by
  rw [alphaOh1Rhs, Finset.sum_range_succ]
  have hz : ∀ r ∈ Finset.range m, q ^ (α * (m : ℝ)) * genStirlingCD c 0 s q m r *
      QAnalogue.qBinom (q ^ (s - 1)) r m *
      ∏ i ∈ Finset.range (r - m), Real.qBracket q (α + (i : ℝ) * (s - 1)) = 0 := fun r hr ↦ by
    rw [QAnalogue.qBinom_eq_zero_of_lt _ (Finset.mem_range.mp hr)]; ring
  simp [Finset.sum_eq_zero hz]

private theorem alphaOh1Rhs_succ_self (α c s : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    alphaOh1Rhs α c s q (n + 1) (n + 1) = q ^ (α + c * (n : ℝ)) * alphaOh1Rhs α c s q n n := by
  rw [alphaOh1Rhs_diag, alphaOh1Rhs_diag, alphaDiag_succ_self α c s hq n]

private theorem alphaOh1Rhs_succ_le (α c s : ℝ) {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) :
    alphaOh1Rhs α c s q (n + 1) k =
      (if k = 0 then 0 else q ^ (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ) + 1)) *
        alphaOh1Rhs α c s q n (k - 1)) +
        Real.qBracket q (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ))) *
          alphaOh1Rhs α c s q n k := by
  let B := QAnalogue.qBinom (q ^ (s - 1)); let S := genStirlingCD c 0 s q
  let Q : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.range m, Real.qBracket q (α + (i : ℝ) * (s - 1))
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp [alphaOh1Rhs, Finset.sum_range_succ, genStirlingCD_succ_zero_of_zero,
      genStirlingCD_succ_succ_zero_d c s hq 0 0, genStirlingCD_zero_zero]
  · rw [alphaOh1Rhs, Finset.sum_range_succ' _ (n + 1), genStirlingCD_succ_zero_of_zero, mul_zero,
      zero_mul, zero_mul, add_zero]
    have hrec : (∑ r ∈ Finset.range (n + 1), q ^ (α * (k : ℝ)) * S (n + 1) (r + 1) *
          B (r + 1) k * Q (r + 1 - k)) =
        (∑ r ∈ Finset.range (n + 1), q ^ (α * (k : ℝ)) *
          q ^ (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (r : ℝ))) * S n r * B (r + 1) k * Q (r + 1 - k)) +
        ∑ r ∈ Finset.range (n + 1), q ^ (α * (k : ℝ)) *
          Real.qBracket q (c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((r : ℝ) + 1))) *
          S n (r + 1) * B (r + 1) k * Q (r + 1 - k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [S]; rw [genStirlingCD_succ_succ_zero_d c s hq n r,
        ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hn0 h).elim)]; ring
    let f : ℕ → ℝ := fun r ↦ q ^ (α * (k : ℝ)) *
      Real.qBracket q (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (r : ℝ))) * S n r * B r k * Q (r - k)
    have hshift2 : (∑ r ∈ Finset.range (n + 1), q ^ (α * (k : ℝ)) *
          Real.qBracket q (c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((r : ℝ) + 1))) *
          S n (r + 1) * B (r + 1) k * Q (r + 1 - k)) = ∑ r ∈ Finset.range (n + 1), f r := by
      have hf0 : f 0 = 0 := by
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        dsimp only [f, S]; rw [genStirlingCD_succ_zero_of_zero]; ring
      have htop : f (n + 1) = 0 := by
        dsimp only [f, S]; rw [genStirlingCD_of_lt c 0 s q (Nat.lt_succ_self n)]; ring
      rw [show (∑ r ∈ Finset.range (n + 1), q ^ (α * (k : ℝ)) *
            Real.qBracket q (c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((r : ℝ) + 1))) *
            S n (r + 1) * B (r + 1) k * Q (r + 1 - k)) = ∑ r ∈ Finset.range (n + 1), f (r + 1) from
          Finset.sum_congr rfl fun r _ ↦ by dsimp only [f]; push_cast; rfl]
      simpa [hf0] using sum_range_succ_shift_add htop
    rw [hrec, hshift2]
    rcases eq_zero_or_succ_add k with rfl | ⟨k', rfl⟩
    · simp only [↓reduceIte, zero_add, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul,
        QAnalogue.qBinom_zero_right, mul_one, Nat.sub_zero, sub_zero, f, B]
      rw [alphaOh1Rhs]; simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul,
        QAnalogue.qBinom_zero_right, mul_one, Nat.sub_zero]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 := real_qBracket_add_eq hq (show (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (r : ℝ))) +
        (α + (r : ℝ) * (s - 1)) = α + c * (n : ℝ) + (s - 1) * (n : ℝ) by ring)
      dsimp only [Q]; rw [Finset.prod_range_succ, ← h1]; dsimp only [S]; ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hbinom : (∑ r ∈ Finset.range (n + 1), q ^ (α * ((k' + 1 : ℕ) : ℝ)) *
            q ^ (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (r : ℝ))) * S n r *
            B (r + 1) (k' + 1) * Q (r + 1 - (k' + 1))) =
          (∑ r ∈ Finset.range (n + 1), q ^ (α * ((k' + 1 : ℕ) : ℝ)) *
            q ^ (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (r : ℝ))) * S n r *
            B r (k' + 1) * Q (r - k')) +
          ∑ r ∈ Finset.range (n + 1), q ^ (α * ((k' + 1 : ℕ) : ℝ)) *
            q ^ (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (r : ℝ))) * S n r *
            ((q ^ (s - 1)) ^ (r - k') * B r k') * Q (r - k') := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [B]; rw [Nat.succ_sub_succ, QAnalogue.qBinom_succ_succ']; ring
      rw [hbinom, add_assoc_swap2]; congr 1
      · rw [alphaOh1Rhs, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hkr : k' ≤ r
        · rw [rpow_mul_natCast hq, Nat.cast_sub hkr]
          have hrp := rpow_three_eq_two hq (show α * ((k' + 1 : ℕ) : ℝ) +
              (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (r : ℝ))) + (s - 1) * ((r : ℝ) - (k' : ℝ)) =
              (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((k' + 1 : ℕ) : ℝ) + 1)) + α * (k' : ℝ) by
            push_cast; ring)
          rw [mul_assoc (q ^ (α * _) * q ^ _), mul_left_comm (S n r),
            ← mul_assoc (q ^ (α * _) * q ^ _), hrp]
          dsimp only [B, S, Q]; ring
        · dsimp only [B]; rw [QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_of_not_ge hkr)]; ring
      · rw [← Finset.sum_add_distrib, alphaOh1Rhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hk1r : k' + 1 ≤ r
        · have hsub : r - k' = (r - (k' + 1)) + 1 := by omega
          have h1 := real_qBracket_add_eq hq (show (c * (n : ℝ) + (s - 1) * ((n : ℝ) - (r : ℝ))) +
              (α + ((r : ℝ) - ((k' + 1 : ℕ) : ℝ)) * (s - 1)) =
              α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - ((k' + 1 : ℕ) : ℝ)) by push_cast; ring)
          dsimp only [Q, f]; rw [hsub, Finset.prod_range_succ, Nat.cast_sub hk1r, ← h1]
          push_cast; dsimp only [B, S, Q]; ring
        · dsimp only [f, B]; rw [QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_of_not_ge hk1r)]; ring

private theorem lemmaAlpha_general_ind (rhs : ℕ → ℕ → ℝ) (α c s : ℝ) {q : ℝ} (hq : 0 < q)
    (h00 : rhs 0 0 = 1)
    (hdiag : ∀ n, rhs (n + 1) (n + 1) = q ^ (α + c * (n : ℝ)) * rhs n n)
    (hle : ∀ n k, k ≤ n → rhs (n + 1) k =
      (if k = 0 then 0 else q ^ (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ) + 1)) *
        rhs n (k - 1)) +
      Real.qBracket q (α + c * (n : ℝ) + (s - 1) * ((n : ℝ) - (k : ℝ))) * rhs n k)
    (n k : ℕ) (hkn : k ≤ n) :
    rookWeightSum (jGeneralPrimeBoard n α c)
        (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s q (n - k) = rhs n k := by
  induction n generalizing k with
  | zero =>
      obtain rfl : k = 0 := Nat.le_zero.mp hkn
      rw [Nat.sub_self, rookWeightSum_zero_zero, h00]
  | succ n ih =>
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · rw [Nat.sub_self, jGeneralPrimeBoard_rec_self n α c s hq, ← Nat.sub_self n,
          ih n (le_refl n), hdiag n]
      · have hk_le : k ≤ n := Nat.lt_succ_iff.mp hlt
        rw [jGeneralPrimeBoard_rec_le hk_le α c s hq, ih k hk_le, hle n k hk_le]
        rcases eq_zero_or_succ_add k with rfl | ⟨k', rfl⟩
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            ih k' (Nat.le_of_succ_le hk_le)]

/-- Generalized Lemma 4, Eq. (2) (`main.tex:204`) on `jGeneralPrimeBoard n α c`:
for all $k \le n$ and $q > 0$,
$\sum_{\phi \in C^R_{n-k}(J'_{n;\alpha,c}; s)} \mathrm{wt}(\phi) =
\sum_{r=0}^n q^{\alpha r} \binom{n}{r}_{q^{c+s-1}} S^{c,0}_{s,q}[r, k]
\prod_{i=0}^{n-r-1} [\alpha + (c+s-1)i]_q$. -/
theorem lemmaAlpha_general_oh (n k : ℕ) (hkn : k ≤ n) (α c : ℝ)
    (R : RookRule (jGeneralPrimeBoard n α c).height) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum (jGeneralPrimeBoard n α c) R s q (n - k) =
      ∑ r ∈ Finset.range (n + 1),
        q ^ (α * (r : ℝ)) * QAnalogue.qBinom (q ^ (c + s - 1)) n r *
          genStirlingCD c 0 s q r k *
          ∏ i ∈ Finset.range (n - r), Real.qBracket q (α + (c + s - 1) * (i : ℝ)) := by
  rw [rookWeightSum_rule_eq _ R (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s hq]
  exact lemmaAlpha_general_ind (alphaOhRhs α c s q) α c s hq
    (by simp [alphaOhRhs, genStirlingCD_zero_zero])
    (alphaOhRhs_succ_self α c s hq) (fun _ _ hk ↦ alphaOhRhs_succ_le α c s hq hk) n k hkn

/-- Generalized Lemma 4, Eq. (3) (`main.tex:205`) on `jGeneralPrimeBoard n α c`:
for all $k \le n$ and $q > 0$,
$\sum_{\phi \in C^R_{n-k}(J'_{n;\alpha,c}; s)} \mathrm{wt}(\phi) =
\sum_{r=0}^n q^{\alpha k} S^{c,0}_{s,q}[n, r] \binom{r}{k}_{q^{s-1}}
\prod_{i=0}^{r-k-1} [\alpha + i(s-1)]_q$. -/
theorem lemmaAlpha_general_oh1 (n k : ℕ) (hkn : k ≤ n) (α c : ℝ)
    (R : RookRule (jGeneralPrimeBoard n α c).height) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum (jGeneralPrimeBoard n α c) R s q (n - k) =
      ∑ r ∈ Finset.range (n + 1),
        q ^ (α * (k : ℝ)) * genStirlingCD c 0 s q n r *
          QAnalogue.qBinom (q ^ (s - 1)) r k *
          ∏ i ∈ Finset.range (r - k), Real.qBracket q (α + (i : ℝ) * (s - 1)) := by
  rw [rookWeightSum_rule_eq _ R (defaultRule (jGeneralPrimeBoard_height_mono n α c)) s hq]
  exact lemmaAlpha_general_ind (alphaOh1Rhs α c s q) α c s hq
    (by simp [alphaOh1Rhs, genStirlingCD_zero_zero])
    (alphaOh1Rhs_succ_self α c s hq) (fun _ _ hk ↦ alphaOh1Rhs_succ_le α c s hq hk) n k hkn

/-- Lemma 4, Eq. (2) (`main.tex:204`) on `jPrimeBoard n α`. -/
theorem lemmaAlpha_oh (n k : ℕ) (hkn : k ≤ n) (α : ℝ)
    (R : RookRule (jPrimeBoard n α).height) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum (jPrimeBoard n α) R s q (n - k) =
      ∑ r ∈ Finset.range (n + 1),
        q ^ (α * (r : ℝ)) * QAnalogue.qBinom (q ^ s) n r * genStirling s q r k *
          ∏ i ∈ Finset.range (n - r), Real.qBracket q (α + s * (i : ℝ)) := by
  have h := lemmaAlpha_general_oh n k hkn α 1 R s hq
  simpa [jGeneralPrimeBoard_one_eq, genStirlingCD_one_zero_eq] using h

/-- Lemma 4, Eq. (3) (`main.tex:205`) on `jPrimeBoard n α`. -/
theorem lemmaAlpha_oh1 (n k : ℕ) (hkn : k ≤ n) (α : ℝ)
    (R : RookRule (jPrimeBoard n α).height) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    rookWeightSum (jPrimeBoard n α) R s q (n - k) =
      ∑ r ∈ Finset.range (n + 1),
        q ^ (α * (k : ℝ)) * genStirling s q n r * QAnalogue.qBinom (q ^ (s - 1)) r k *
          ∏ i ∈ Finset.range (r - k), Real.qBracket q (α + (i : ℝ) * (s - 1)) := by
  have h := lemmaAlpha_general_oh1 n k hkn α 1 R s hq
  simpa [jGeneralPrimeBoard_one_eq, genStirlingCD_one_zero_eq] using h

end

end Papers.arxiv_1410_0742
