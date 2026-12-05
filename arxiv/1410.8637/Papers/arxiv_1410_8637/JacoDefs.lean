module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, "Introduction to the
   McPherson number, $\Upsilon(G)$ of a simple connected graph", arXiv:1410.8637 (v1),
   https://arxiv.org/abs/1410.8637. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_8637.Defs

/-!
# Infinite and Finite Order-1 Jaco Graphs ($J_\infty(1)$ and $J_n(1)$)

Definitions, degree sequences, monotonicity, threshold equivalences, connectivity, and degree
formulas for the infinite and finite order-1 Jaco graphs $J_\infty(1)$ and $J_n(1)$ from
Section 2.1 of Johan Kok and Susanth C, *Introduction to the McPherson number, $\Upsilon(G)$ of a
simple connected graph* (`arXiv:1410.8637`).

## Source correspondence

References to `main.tex` (`arXiv:1410.8637v1`, 2014-10-31):
- Section 2.1 (lines 70–71): `McPherson.jacoInDeg`, `McPherson.jacoBound`, `McPherson.jacoOutDeg`,
  `McPherson.jacoInf`, `McPherson.jacoGraph`, `McPherson.jacoInf_inDegree`,
  `McPherson.jacoInf_outDegree`, `McPherson.jacoInf_degree`, `McPherson.jacoGraph_connected`.
- Section 2.1 (line 86): `McPherson.jacoGraph_inDegree`, `McPherson.jacoGraph_outDegree`,
  `McPherson.jacoGraph_degree_large`, `McPherson.jacoGraph_degree_small`,
  `McPherson.jacoGraph_degree_small_eq_sub_outDeg`, `McPherson.jacoGraph_degree_le`.
-/

@[expose] public section

namespace Papers.arxiv_1410_8637

open Finset

namespace McPherson

section JacoDegrees

/-- Auxiliary course-of-values step returning `[d^-(v_0), ..., d^-(v_{n-1})]` so that
`jacoInDeg n` reduces cleanly by kernel computation on small concrete `n`. -/
def jacoInDegPrefix : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let ps := jacoInDegPrefix n
    let val := match n with
      | 0 => 0
      | k + 1 => (List.range' 1 k).countP fun i ↦ k + 1 ≤ 2 * i - ps.getD i 0
    ps ++ [val]

/-- Definitional unfolding of `McPherson.jacoInDegPrefix`. -/
lemma jacoInDegPrefix_def (n : ℕ) :
    jacoInDegPrefix n = match n with
      | 0 => []
      | k + 1 =>
        let ps := jacoInDegPrefix k
        let val := match k with
          | 0 => 0
          | m + 1 => (List.range' 1 m).countP fun i ↦ m + 1 ≤ 2 * i - ps.getD i 0
        ps ++ [val] := by
  cases n <;> rfl

private theorem jacoInDegPrefix_length (n : ℕ) : (jacoInDegPrefix n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [jacoInDegPrefix, ih]

private theorem jacoInDegPrefix_getD_lt {m n : ℕ} (hmn : m < n) :
    (jacoInDegPrefix n).getD m 0 = (jacoInDegPrefix (m + 1)).getD m 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [jacoInDegPrefix.eq_def]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmn) with hlt | rfl
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [jacoInDegPrefix_length]; exact hlt)]
      exact ih hlt
    · rfl

/-- Recursively defined in-degree `d^-(v_k)` of vertex `v_k` (`k ≥ 1`) in `J_∞(1)` (with
`jacoInDeg 0 = 0`). An arc `(v_i, v_k)` exists for `1 ≤ i < k` iff `k ≤ 2 * i - d^-(v_i)`. -/
def jacoInDeg (n : ℕ) : ℕ :=
  (jacoInDegPrefix (n + 1)).getD n 0

/-- Definitional unfolding of `McPherson.jacoInDeg`. -/
lemma jacoInDeg_def (n : ℕ) : jacoInDeg n = (jacoInDegPrefix (n + 1)).getD n 0 := rfl

@[simp]
theorem jacoInDeg_zero : jacoInDeg 0 = 0 := rfl

/-- Unfolding of `jacoInDeg (k + 1)` into a `Finset.filter` cardinality. -/
theorem jacoInDeg_succ (k : ℕ) :
    jacoInDeg (k + 1) = #{i ∈ Finset.Ico 1 (k + 1) | k + 1 ≤ 2 * i - jacoInDeg i} := by
  have hval : jacoInDeg (k + 1) =
      (List.range' 1 k).countP fun i ↦ k + 1 ≤ 2 * i - (jacoInDegPrefix (k + 1)).getD i 0 := by
    rw [jacoInDeg, jacoInDegPrefix.eq_def]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [jacoInDegPrefix_length]),
      jacoInDegPrefix_length, Nat.sub_self]
    rfl
  rw [hval]
  have hcount :
      (List.range' 1 k).countP (fun i ↦ k + 1 ≤ 2 * i - (jacoInDegPrefix (k + 1)).getD i 0) =
      (List.range' 1 k).countP (fun i ↦ k + 1 ≤ 2 * i - jacoInDeg i) := by
    refine List.countP_congr fun i hi ↦ ?_
    rw [List.mem_range'] at hi
    rw [jacoInDegPrefix_getD_lt (by omega : i < k + 1)]; rfl
  rw [hcount, List.countP_eq_length_filter]
  have hset : (((List.range' 1 k).filter fun i ↦ decide (k + 1 ≤ 2 * i - jacoInDeg i)).toFinset :
      Finset ℕ) = Finset.filter (fun i ↦ k + 1 ≤ 2 * i - jacoInDeg i) (Finset.Ico 1 (k + 1)) := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range', decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨⟨a, ha, h⟩, hbd⟩ ↦ ⟨⟨by omega, by omega⟩, hbd⟩,
      fun ⟨⟨hi1, hi2⟩, hbd⟩ ↦ ⟨⟨i - 1, by omega, by omega⟩, hbd⟩⟩
  rw [← hset, List.toFinset_card_of_nodup ((List.nodup_range').filter _)]

@[simp]
theorem jacoInDeg_one : jacoInDeg 1 = 0 := by rw [jacoInDeg_succ]; simp

/-- Concrete prefix of the first `16` values `[d^-(v_0), ..., d^-(v_{15})]` in `J_∞(1)`. -/
theorem jacoInDegPrefix_sixteen :
    jacoInDegPrefix 16 = [0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6] := by decide

/-- Evaluation of `jacoInDeg k` for `k ≤ 15` via the verified `16`-element prefix list. -/
theorem jacoInDeg_eval {k v : ℕ} (hk : k ≤ 15)
    (hv : ([0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6] : List ℕ).getD k 0 = v) :
    jacoInDeg k = v := by
  rw [jacoInDeg, ← jacoInDegPrefix_getD_lt (m := k) (n := 16) (by omega),
    jacoInDegPrefix_sixteen]
  exact hv

/-- The reach upper bound `2 * k - d^-(v_k)` of outgoing arcs from vertex `v_k` (`k ≥ 1`) in
`J_∞(1)`. -/
def jacoBound (k : ℕ) : ℕ := 2 * k - jacoInDeg k

/-- Definitional unfolding of `McPherson.jacoBound`. -/
lemma jacoBound_def (k : ℕ) : jacoBound k = 2 * k - jacoInDeg k := rfl

/-- The out-degree `d^+(v_k) = k - d^-(v_k)` of vertex `v_k` (`k ≥ 1`) in `J_∞(1)`. -/
def jacoOutDeg (k : ℕ) : ℕ := k - jacoInDeg k

/-- Definitional unfolding of `McPherson.jacoOutDeg`. -/
lemma jacoOutDeg_def (k : ℕ) : jacoOutDeg k = k - jacoInDeg k := rfl

@[simp] theorem jacoBound_zero : jacoBound 0 = 0 := by simp [jacoBound_def]
@[simp] theorem jacoBound_one : jacoBound 1 = 2 := by simp [jacoBound_def]
@[simp] theorem jacoOutDeg_zero : jacoOutDeg 0 = 0 := by simp [jacoOutDeg_def]
@[simp] theorem jacoOutDeg_one : jacoOutDeg 1 = 1 := by simp [jacoOutDeg_def]

/-- For every `k ≥ 1`, `jacoInDeg k ≤ k - 1`. -/
theorem jacoInDeg_le_pred : ∀ {k : ℕ}, 1 ≤ k → jacoInDeg k ≤ k - 1
  | 0, h => by omega
  | k + 1, _ => by
    rw [jacoInDeg_succ]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- For every `k ≥ 1`, `jacoInDeg k < k`. -/
theorem jacoInDeg_lt {k : ℕ} (hk : 1 ≤ k) : jacoInDeg k < k := by
  have h := jacoInDeg_le_pred hk; omega

/-- For every `k ≥ 1`, `1 ≤ jacoOutDeg k`. -/
theorem jacoOutDeg_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ jacoOutDeg k := by
  rw [jacoOutDeg_def]; have h := jacoInDeg_lt hk; omega

/-- Relation between `jacoBound k` and `jacoOutDeg k`: `jacoBound k = k + jacoOutDeg k`. -/
theorem jacoBound_eq_add_jacoOutDeg (k : ℕ) : jacoBound k = k + jacoOutDeg k := by
  rw [jacoBound_def, jacoOutDeg_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hlt := jacoInDeg_lt hk; omega

/-- For `k ≥ 1`, `k + 1 ≤ jacoBound k`. -/
theorem succ_le_jacoBound {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ jacoBound k := by
  rw [jacoBound_eq_add_jacoOutDeg]; have hp := jacoOutDeg_pos hk; omega

/-- The step-1 bound on `jacoInDeg`: `jacoInDeg (k + 1) ≤ jacoInDeg k + 1`. -/
theorem jacoInDeg_succ_le (k : ℕ) : jacoInDeg (k + 1) ≤ jacoInDeg k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [jacoInDeg_succ]
    have hsplit : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hcard_le :
        #{i ∈ Finset.Ico 1 k | k + 1 ≤ 2 * i - jacoInDeg i} ≤
          #{i ∈ Finset.Ico 1 k | k ≤ 2 * i - jacoInDeg i} := by
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢; exact ⟨hi.1, by omega⟩
    have hcard_k : #{i ∈ Finset.Ico 1 k | k ≤ 2 * i - jacoInDeg i} = jacoInDeg k := by
      have hk1 : k - 1 + 1 = k := by omega
      have hsucc := jacoInDeg_succ (k - 1); rw [hk1] at hsucc; exact hsucc.symm
    rw [hsplit, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

/-- For `k : ℕ`, `jacoBound` increases strictly: `jacoBound k + 1 ≤ jacoBound (k + 1)`. -/
theorem jacoBound_step (k : ℕ) : jacoBound k + 1 ≤ jacoBound (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hstep := jacoInDeg_succ_le k
    have hlt1 := jacoInDeg_lt hk
    have hlt2 := jacoInDeg_lt (by omega : 1 ≤ k + 1)
    rw [jacoBound_def, jacoBound_def]; omega

/-- `jacoBound` is strictly monotone on `ℕ`. -/
theorem jacoBound_strictMono : StrictMono jacoBound :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (jacoBound_step k)

/-- `jacoBound` is monotone on `ℕ`. -/
theorem jacoBound_mono : Monotone jacoBound := jacoBound_strictMono.monotone

/-- Membership in the tail-interval contributing to `jacoInDeg k`: if `i ≤ j` and `k ≤ jacoBound i`
then `k ≤ jacoBound j`. -/
theorem jacoInDeg_mem_of_le {i j k : ℕ} (hij : i ≤ j) (hb : k ≤ jacoBound i) : k ≤ jacoBound j :=
  hb.trans (jacoBound_mono hij)

/-- `jacoInDeg` is monotone on `ℕ`. -/
theorem jacoInDeg_mono : Monotone jacoInDeg := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    rw [jacoInDeg_succ, jacoInDeg_succ]
    let A := Finset.filter (fun i ↦ m + 1 ≤ jacoBound i) (Finset.Ico 1 (m + 1))
    let B := Finset.filter (fun i ↦ m + 2 ≤ jacoBound i) (Finset.Ico 1 (m + 2))
    change #A ≤ #B
    let B' := insert (m + 1) (A.filter (fun i ↦ m + 2 ≤ jacoBound i))
    have hB'_sub : B' ⊆ B := by
      intro i hi
      simp only [B', Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico, A, B] at hi ⊢
      rcases hi with rfl | ⟨⟨hi_bnd, _⟩, hi2⟩
      · exact ⟨⟨by omega, by omega⟩, succ_le_jacoBound (by omega : 1 ≤ m + 1)⟩
      · exact ⟨⟨hi_bnd.1, by omega⟩, hi2⟩
    have hA_split : #A =
        #(A.filter (fun i ↦ m + 2 ≤ jacoBound i)) + #(A.filter (fun i ↦ jacoBound i = m + 1)) := by
      have hneg : A.filter (fun i ↦ ¬ (m + 2 ≤ jacoBound i)) =
          A.filter (fun i ↦ jacoBound i = m + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Ico, A]; omega
      rw [← hneg]; exact (Finset.card_filter_add_card_filter_not _).symm
    have hsingleton : #(A.filter (fun i ↦ jacoBound i = m + 1)) ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      simp only [Finset.mem_filter, A] at ha hb
      exact jacoBound_strictMono.injective (ha.2.trans hb.2.symm)
    calc
      #A ≤ #(A.filter (fun i ↦ m + 2 ≤ jacoBound i)) + 1 := by omega
      _ = #B' := by rw [Finset.card_insert_of_notMem (by simp [A])]
      _ ≤ #B := Finset.card_le_card hB'_sub

/-- `jacoOutDeg` is monotone on `ℕ`: `jacoOutDeg k ≤ jacoOutDeg (k + 1)`. -/
theorem jacoOutDeg_mono : Monotone jacoOutDeg := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hstep := jacoInDeg_succ_le k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h1 := jacoInDeg_lt hk; have h2 := jacoInDeg_lt (by omega : 1 ≤ k + 1)
    rw [jacoOutDeg_def, jacoOutDeg_def]; omega

/-- `jacoOutDeg` grows by at most `1` at each step: `jacoOutDeg (k + 1) ≤ jacoOutDeg k + 1`. -/
theorem jacoOutDeg_succ_le (k : ℕ) : jacoOutDeg (k + 1) ≤ jacoOutDeg k + 1 := by
  have hm : jacoInDeg k ≤ jacoInDeg (k + 1) := jacoInDeg_mono (Nat.le_succ k)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hlt : jacoInDeg k < k := jacoInDeg_lt hk
    have hlt2 : jacoInDeg (k + 1) < k + 1 := jacoInDeg_lt (by omega : 1 ≤ k + 1)
    rw [jacoOutDeg_def, jacoOutDeg_def]; omega

/-- Auxiliary threshold formula for `k ≥ 1`: every incoming arc to `k` comes from
`[jacoOutDeg k, k)`. Hence `k ≤ jacoBound i ↔ jacoOutDeg k ≤ i` for `i < k`. -/
theorem le_jacoBound_iff_jacoOutDeg_le {i k : ℕ} (hk : 1 ≤ k) (hi : i < k) :
    k ≤ jacoBound i ↔ jacoOutDeg k ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have := jacoOutDeg_pos hk; simp only [jacoBound_zero]; omega
  · have hfilt_eq :
        Finset.filter (fun j ↦ k ≤ jacoBound j) (Finset.Ico 1 k) =
          Finset.Ico (k - jacoInDeg k) k := by
      let F := Finset.filter (fun j ↦ k ≤ jacoBound j) (Finset.Ico 1 k)
      change F = Finset.Ico (k - jacoInDeg k) k
      have hk_in : ∃ t : ℕ, t ≤ k ∧ F = Finset.Ico t k := by
        by_cases hne : F.Nonempty
        · have hm := Finset.min'_mem F hne
          rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1 with ⟨hm1_lo, hm1_hi⟩
          have hmb : k ≤ jacoBound (F.min' hne) := (Finset.mem_filter.mp hm).2
          refine ⟨F.min' hne, hm1_hi.le, ?_⟩
          ext j; simp only [F, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨fun ⟨hj1, hjb⟩ ↦ ⟨Finset.min'_le _ j (by simp [hj1, hjb]), hj1.2⟩,
            fun ⟨hmj, hjk⟩ ↦ ⟨⟨hm1_lo.trans hmj, hjk⟩, hmb.trans (jacoBound_mono hmj)⟩⟩
        · exact ⟨k, le_rfl, by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp⟩
      rcases hk_in with ⟨t, htk, ht_eq⟩
      have hcard_t : jacoInDeg k = k - t := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [jacoInDeg_succ]; change #F = m + 1 - t; rw [ht_eq, Nat.card_Ico]
      have hle_k : jacoInDeg k ≤ k - 1 := jacoInDeg_le_pred hk
      rwa [show t = k - jacoInDeg k by omega] at ht_eq
    have hmem_iff := congrArg (i ∈ ·) hfilt_eq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hmem_iff
    rw [jacoOutDeg_def]
    exact ⟨fun h ↦ (hmem_iff.mp ⟨⟨hi_pos, hi⟩, h⟩).1, fun h ↦ (hmem_iff.mpr ⟨h, hi⟩).2⟩

/-- Exact threshold characterization for `i, k ≥ 1`: `k ≤ jacoBound i` holds iff
`jacoOutDeg k ≤ i` (removing the upper restriction `i < k`). -/
theorem le_jacoBound_iff {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    k ≤ jacoBound i ↔ jacoOutDeg k ≤ i := by
  by_cases hik : i < k
  · exact le_jacoBound_iff_jacoOutDeg_le hk hik
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    have hout : jacoOutDeg k ≤ k := by rw [jacoOutDeg_def]; omega
    have hs := succ_le_jacoBound hi
    exact ⟨fun _ ↦ hout.trans hki, fun _ ↦ by omega⟩

end JacoDegrees

section JacoGraphs

private theorem ncard_pnat_Ico {a b : ℕ} (ha : 1 ≤ a) :
    ({x : ℕ+ | a ≤ x.1 ∧ x.1 < b} : Set ℕ+).ncard = b - a := by
  let f : {x : ℕ // x ∈ Finset.Ico a b} → ℕ+ :=
    fun x ↦ ⟨x.1, by have hx := Finset.mem_Ico.mp x.2; omega⟩
  have hfinj : Function.Injective f := fun x y h ↦ Subtype.ext (congrArg PNat.val h)
  let S : Finset ℕ+ := (Finset.Ico a b).attach.image f
  have hbij : (S : Set ℕ+) = {x : ℕ+ | a ≤ x.1 ∧ x.1 < b} := by
    ext x
    simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨y, hy⟩, h⟩ ↦ h ▸ Finset.mem_Ico.mp hy,
      fun ⟨h1, h2⟩ ↦ ⟨⟨x.1, Finset.mem_Ico.mpr ⟨h1, h2⟩⟩, Subtype.ext rfl⟩⟩
  rw [← hbij, Set.ncard_coe_finset, Finset.card_image_of_injective _ hfinj,
    Finset.card_attach, Nat.card_Ico]

private theorem card_fin_Ico {n a b : ℕ} (hb : b ≤ n) :
    #(Finset.univ.filter fun w : Fin n ↦ a ≤ w.1 ∧ w.1 < b) = b - a := by
  let f : {x : ℕ // x ∈ Finset.Ico a b} → Fin n :=
    fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2.trans_le hb⟩
  have hfinj : Function.Injective f := fun x y h ↦ Subtype.ext (congrArg Fin.val h)
  let S : Finset (Fin n) := (Finset.Ico a b).attach.image f
  have hbij : S = Finset.univ.filter fun w : Fin n ↦ a ≤ w.1 ∧ w.1 < b := by
    ext w
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_filter, Finset.mem_univ]
    exact ⟨by rintro ⟨⟨y, hy⟩, rfl⟩; exact Finset.mem_Ico.mp hy,
      fun ⟨hw1, hw2⟩ ↦ ⟨⟨w.1, Finset.mem_Ico.mpr ⟨hw1, hw2⟩⟩, Fin.ext rfl⟩⟩
  rw [← hbij, Finset.card_image_of_injective _ hfinj, Finset.card_attach, Nat.card_Ico]

/-- The infinite directed Jaco graph `J_∞(1)` on `ℕ+`: there is a directed arc `(v_i, v_j)` iff
`i < j` and `j ≤ 2 * i - d^-(v_i)`. -/
def jacoInf : _root_.Digraph ℕ+ where
  Adj i j := i.1 < j.1 ∧ j.1 ≤ jacoBound i.1

/-- Definitional unfolding of `McPherson.jacoInf`. -/
lemma jacoInf_def : jacoInf = ⟨fun i j ↦ i.1 < j.1 ∧ j.1 ≤ jacoBound i.1⟩ := rfl

/-- Adjacency characterization for `McPherson.jacoInf`. -/
@[simp]
theorem jacoInf_adj (i j : ℕ+) :
    jacoInf.Adj i j ↔ i.1 < j.1 ∧ j.1 ≤ jacoBound i.1 := .rfl

/-- `jacoInf` is an oriented (loopless, asymmetric) digraph. -/
theorem jacoInf_isOriented : jacoInf.IsOriented := by
  intro i j hij hji; rw [jacoInf_adj] at hij hji; omega

/-- Every incoming arc to `v_k` in `jacoInf` comes from some `v_i` with `jacoOutDeg k ≤ i < k`. -/
theorem jacoInf_inNeighborSet (k : ℕ+) :
    jacoInf.inNeighborSet k = {i : ℕ+ | jacoOutDeg k.1 ≤ i.1 ∧ i.1 < k.1} := by
  ext i
  simp only [_root_.Digraph.mem_inNeighborSet_iff, jacoInf_adj, Set.mem_ofPred_eq]
  have hik := le_jacoBound_iff i.2 k.2
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hik.mp h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, hik.mpr h1⟩⟩

/-- For every `j > 1`, `k₀ = ⟨jacoOutDeg j.1, jacoOutDeg_pos j.2⟩` is the smallest tail vertex of
an incoming arc to `v_j` in `J_∞(1)` (`main.tex` line 70). -/
theorem jacoInf_least_tail {j : ℕ+} (hj : 1 < j) :
    let k₀ : ℕ+ := ⟨jacoOutDeg j.1, jacoOutDeg_pos j.2⟩
    jacoInf.Adj k₀ j ∧ ∀ m : ℕ+, jacoInf.Adj m j → k₀ ≤ m := by
  intro k₀
  have hd2 : jacoInDeg 2 = 1 := jacoInDeg_eval (by omega) rfl
  have hj2 : 2 ≤ j.1 := hj
  have hd_pos : 1 ≤ jacoInDeg j.1 := hd2 ▸ jacoInDeg_mono hj2
  have hk_lt : k₀.1 < j.1 := by
    change jacoOutDeg j.1 < j.1
    rw [jacoOutDeg_def]
    omega
  refine ⟨(jacoInf_adj k₀ j).mpr ⟨hk_lt, (le_jacoBound_iff k₀.2 j.2).mpr le_rfl⟩, fun m hm ↦ ?_⟩
  have hmem : m ∈ jacoInf.inNeighborSet j := hm
  rw [jacoInf_inNeighborSet] at hmem
  exact hmem.1

/-- Tail-interval property of `J_∞(1)`: if `(v_k, v_j)` is an arc in `jacoInf` and `k ≤ l < j`,
then `(v_l, v_j)` is also an arc in `jacoInf`. -/
theorem jacoInf_tail_interval {k l j : ℕ+} (hkj : jacoInf.Adj k j) (hkl : k ≤ l) (hlj : l < j) :
    jacoInf.Adj l j :=
  ⟨hlj, jacoInDeg_mem_of_le hkl hkj.2⟩

/-- Every outgoing arc from `v_k` in `jacoInf` goes to `v_j` with `k < j ≤ jacoBound k`. -/
theorem jacoInf_outNeighborSet (k : ℕ+) :
    jacoInf.outNeighborSet k = {j : ℕ+ | k.1 < j.1 ∧ j.1 ≤ jacoBound k.1} := rfl

/-- The in-degree `(jacoInf.inNeighborSet k).ncard` of `v_k` in `J_∞(1)` equals `jacoInDeg k`. -/
theorem jacoInf_inDegree (k : ℕ+) :
    (jacoInf.inNeighborSet k).ncard = jacoInDeg k.1 := by
  rw [jacoInf_inNeighborSet, ncard_pnat_Ico (jacoOutDeg_pos k.2), jacoOutDeg_def]
  have hlt := jacoInDeg_lt k.2; omega

/-- The out-degree `(jacoInf.outNeighborSet k).ncard` of `v_k` in `J_∞(1)` equals
`jacoOutDeg k`. -/
theorem jacoInf_outDegree (k : ℕ+) :
    (jacoInf.outNeighborSet k).ncard = jacoOutDeg k.1 := by
  have heq : jacoInf.outNeighborSet k = {j : ℕ+ | k.1 + 1 ≤ j.1 ∧ j.1 < jacoBound k.1 + 1} := by
    ext j; simp only [jacoInf_outNeighborSet, Set.mem_ofPred_eq]; omega
  rw [heq, ncard_pnat_Ico (by omega : 1 ≤ k.1 + 1), jacoBound_eq_add_jacoOutDeg]
  omega

/-- Fundamental degree identity in `J_∞(1)`: the total degree of vertex `v_k` in the underlying
simple graph `jacoInf.toSimpleGraphInclusive` equals `k` (equivalently `d^-(v_k) + d^+(v_k) = k`).
-/
theorem jacoInf_degree (k : ℕ+) :
    (jacoInf.toSimpleGraphInclusive.neighborSet k).ncard = k.1 := by
  have hp := jacoOutDeg_pos k.2
  have hlt := jacoInDeg_lt k.2
  have hout_le : jacoOutDeg k.1 ≤ k.1 := by rw [jacoOutDeg_def]; omega
  have hsb := succ_le_jacoBound k.2
  let U : Set ℕ+ := {j : ℕ+ | jacoOutDeg k.1 ≤ j.1 ∧ j.1 < jacoBound k.1 + 1}
  have heq : jacoInf.toSimpleGraphInclusive.neighborSet k = U \ {k} := by
    ext j
    simp only [U, _root_.SimpleGraph.mem_neighborSet, _root_.Digraph.toSimpleGraphInclusive,
      _root_.SimpleGraph.fromRel_adj, jacoInf_adj, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hne, ⟨hkj1, hkj2⟩ | ⟨hjk1, hjk2⟩⟩
      · exact ⟨⟨by omega, by omega⟩, hne.symm⟩
      · exact ⟨⟨(le_jacoBound_iff j.2 k.2).mp hjk2, by omega⟩, hne.symm⟩
    · rintro ⟨⟨hj1, hj2⟩, hjk⟩
      refine ⟨fun h ↦ hjk h.symm, ?_⟩
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hjk (Subtype.ext h)) with hlt_j | hgt_j
      · exact .inr ⟨hlt_j, (le_jacoBound_iff j.2 k.2).mpr hj1⟩
      · exact .inl ⟨hgt_j, by omega⟩
  have hk_mem : k ∈ U := ⟨hout_le, by omega⟩
  rw [heq, Set.ncard_sdiff_singleton_of_mem hk_mem, ncard_pnat_Ico hp, jacoBound_eq_add_jacoOutDeg]
  omega

/-- The finite order-1 Jaco graph `J_n(1)` on `Fin n` (where vertex `u : Fin n` corresponds to
`v_{u.1 + 1}`). There is an arc `(u, v)` iff `u < v` and `v.1 + 1 ≤ jacoBound (u.1 + 1)`. -/
def jacoGraph (n : ℕ) : _root_.Digraph (Fin n) where
  Adj u v := u.1 < v.1 ∧ v.1 + 1 ≤ jacoBound (u.1 + 1)

/-- Definitional unfolding of `McPherson.jacoGraph`. -/
lemma jacoGraph_def (n : ℕ) :
    jacoGraph n = ⟨fun u v ↦ u.1 < v.1 ∧ v.1 + 1 ≤ jacoBound (u.1 + 1)⟩ := rfl

/-- Adjacency characterization for `McPherson.jacoGraph`. -/
@[simp]
theorem jacoGraph_adj {n : ℕ} (u v : Fin n) :
    (jacoGraph n).Adj u v ↔ u.1 < v.1 ∧ v.1 + 1 ≤ jacoBound (u.1 + 1) := .rfl

/-- Decidability of adjacency in `McPherson.jacoGraph`. -/
instance instDecidableRelJacoGraphAdj (n : ℕ) : DecidableRel (jacoGraph n).Adj :=
  fun u v ↦ decidable_of_iff (u.1 < v.1 ∧ v.1 + 1 ≤ jacoBound (u.1 + 1)) (jacoGraph_adj u v).symm

/-- `jacoGraph n` is an oriented (loopless, asymmetric) digraph. -/
theorem jacoGraph_isOriented (n : ℕ) : (jacoGraph n).IsOriented := by
  intro u v huv hvu; rw [jacoGraph_adj] at huv hvu; omega

/-- Underlying simple graph adjacency in `J_n(1)`: two distinct vertices `u, v : Fin n` are
adjacent in `(jacoGraph n).toSimpleGraphInclusive` iff `max u v + 1 ≤ jacoBound (min u v + 1)`. -/
theorem jacoGraph_underlying_adj {n : ℕ} {u v : Fin n} :
    (jacoGraph n).toSimpleGraphInclusive.Adj u v ↔
      u ≠ v ∧ max u.1 v.1 + 1 ≤ jacoBound (min u.1 v.1 + 1) := by
  rw [_root_.Digraph.toSimpleGraphInclusive, _root_.SimpleGraph.fromRel_adj, jacoGraph_adj,
    jacoGraph_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, huv | hvu⟩
    · rw [Nat.min_eq_left huv.1.le, Nat.max_eq_right huv.1.le]; exact ⟨hne, huv.2⟩
    · rw [Nat.min_eq_right hvu.1.le, Nat.max_eq_left hvu.1.le]; exact ⟨hne, hvu.2⟩
  · rintro ⟨hne, hmax⟩
    refine ⟨hne, ?_⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rw [Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le] at hmax; exact .inl ⟨hlt, hmax⟩
    · rw [Nat.min_eq_right hgt.le, Nat.max_eq_left hgt.le] at hmax; exact .inr ⟨hgt, hmax⟩

/-- Decidability of adjacency in the underlying simple graph of `jacoGraph n`. -/
instance instDecidableRelJacoGraphUnderlyingAdj (n : ℕ) :
    DecidableRel (jacoGraph n).toSimpleGraphInclusive.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ max u.1 v.1 + 1 ≤ jacoBound (min u.1 v.1 + 1))
    jacoGraph_underlying_adj.symm

/-- For `n ≥ 1`, every finite Jaco graph `J_n(1)` has a connected underlying simple graph (every
consecutive edge `k` to `k + 1` is present). -/
theorem jacoGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (jacoGraph n).toSimpleGraphInclusive.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨0, hn⟩⟩ }
  have reach_from_zero (x : Fin n) :
      (jacoGraph n).toSimpleGraphInclusive.Reachable ⟨0, hn⟩ x := by
    rcases x with ⟨m, hm⟩
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      refine (ih (Nat.lt_of_succ_lt hm)).trans (_root_.SimpleGraph.Adj.reachable ?_)
      rw [jacoGraph_underlying_adj, Nat.min_eq_left (Nat.le_succ m),
        Nat.max_eq_right (Nat.le_succ m)]
      exact ⟨by simp [Fin.ext_iff], succ_le_jacoBound (by omega : 1 ≤ m + 1)⟩
  exact (reach_from_zero u).symm.trans (reach_from_zero v)

/-- The in-degree of `u : Fin n` in `J_n(1)` equals `jacoInDeg (u.1 + 1)`. -/
theorem jacoGraph_inDegree {n : ℕ} (u : Fin n) :
    (jacoGraph n).inDegree u = jacoInDeg (u.1 + 1) := by
  classical
  rw [_root_.Digraph.inDegree_eq_card_filter]
  have hp := jacoOutDeg_pos (by omega : 1 ≤ u.1 + 1)
  have hlt := jacoInDeg_lt (by omega : 1 ≤ u.1 + 1)
  have heq : (Finset.univ.filter fun w : Fin n ↦ (jacoGraph n).Adj w u) =
      Finset.univ.filter fun w : Fin n ↦ jacoOutDeg (u.1 + 1) - 1 ≤ w.1 ∧ w.1 < u.1 := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoGraph_adj]
    have hiff := le_jacoBound_iff (by omega : 1 ≤ w.1 + 1) (by omega : 1 ≤ u.1 + 1)
    omega
  rw [heq, card_fin_Ico u.2.le, jacoOutDeg_def]
  omega

/-- The out-degree of `u : Fin n` in `J_n(1)` equals `min n (jacoBound (u.1 + 1)) - (u.1 + 1)`. -/
theorem jacoGraph_outDegree {n : ℕ} (u : Fin n) :
    (jacoGraph n).outDegree u = min n (jacoBound (u.1 + 1)) - (u.1 + 1) := by
  classical
  rw [_root_.Digraph.outDegree_eq_card_filter]
  have heq : (Finset.univ.filter fun v : Fin n ↦ (jacoGraph n).Adj u v) =
      Finset.univ.filter fun v : Fin n ↦ u.1 + 1 ≤ v.1 ∧ v.1 < min n (jacoBound (u.1 + 1)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoGraph_adj]; omega
  rw [heq, card_fin_Ico (min_le_left _ _)]

/-- If `n ≥ jacoBound (u.1 + 1)`, the out-degree of `u` in `J_n(1)` attains
`jacoOutDeg (u.1 + 1)` and its underlying degree equals `u.1 + 1`. -/
theorem jacoGraph_degree_large {n : ℕ} (u : Fin n) (h : jacoBound (u.1 + 1) ≤ n) :
    (jacoGraph n).outDegree u = jacoOutDeg (u.1 + 1) ∧
      (jacoGraph n).toSimpleGraphInclusive.degree u = u.1 + 1 := by
  have hout : (jacoGraph n).outDegree u = jacoOutDeg (u.1 + 1) := by
    rw [jacoGraph_outDegree, min_eq_right h, jacoBound_eq_add_jacoOutDeg]; omega
  have hadd := _root_.Digraph.IsOrientationOf.outDegree_add_inDegree
    ⟨jacoGraph_isOriented n, rfl⟩ u
  rw [hout, jacoGraph_inDegree, jacoOutDeg_def] at hadd
  have hlt := jacoInDeg_lt (by omega : 1 ≤ u.1 + 1)
  exact ⟨hout, by omega⟩

/-- For `n ≤ jacoBound (u.1 + 1)`, the underlying simple-graph degree of `u` in `J_n(1)` is
`d^-(v_{u+1}) + (n - (u + 1))`. -/
theorem jacoGraph_degree_small {n : ℕ} (u : Fin n) (h : n ≤ jacoBound (u.1 + 1)) :
    (jacoGraph n).toSimpleGraphInclusive.degree u =
      jacoInDeg (u.1 + 1) + (n - (u.1 + 1)) := by
  have hout : (jacoGraph n).outDegree u = n - (u.1 + 1) := by
    rw [jacoGraph_outDegree, min_eq_left h]
  have hadd := _root_.Digraph.IsOrientationOf.outDegree_add_inDegree
    ⟨jacoGraph_isOriented n, rfl⟩ u
  rw [hout, jacoGraph_inDegree] at hadd
  omega

/-- Equivalent tail-vertex degree identity in `J_n(1)`: for `n ≤ jacoBound (u.1 + 1)`, the
underlying simple-graph degree of `u` equals `n - jacoOutDeg (u.1 + 1)`. -/
theorem jacoGraph_degree_small_eq_sub_outDeg {n : ℕ} (u : Fin n) (h : n ≤ jacoBound (u.1 + 1)) :
    (jacoGraph n).toSimpleGraphInclusive.degree u = n - jacoOutDeg (u.1 + 1) := by
  rw [jacoGraph_degree_small u h, jacoOutDeg_def]
  have hlt := jacoInDeg_lt (by omega : 1 ≤ u.1 + 1)
  have hu := u.2; omega

/-- In every finite Jaco graph `J_n(1)`, the underlying degree of vertex `u` (`1`-indexed `v_{u+1}`)
satisfies `d(v_{u+1}) ≤ u + 1`. -/
theorem jacoGraph_degree_le {n : ℕ} (u : Fin n) :
    (jacoGraph n).toSimpleGraphInclusive.degree u ≤ u.1 + 1 := by
  rcases le_or_gt n (jacoBound (u.1 + 1)) with hsmall | hlarge
  · rw [jacoGraph_degree_small u hsmall]
    have hbd := jacoBound_def (u.1 + 1)
    have hlt := jacoInDeg_lt (by omega : 1 ≤ u.1 + 1); omega
  · rw [(jacoGraph_degree_large u hlarge.le).2]

end JacoGraphs

end McPherson

end Papers.arxiv_1410_8637
