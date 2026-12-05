module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxue Zhu, Lihua You, and Jieshan Yang,
   "The Minimal Total Irregularity of Graphs", arXiv:1404.0931v1 (2014-04-03),
   https://arxiv.org/abs/1404.0931. Original paper copyright (c) 2014 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_0931.Bicyclic
public import Papers.arxiv_1404_0931.Trees
public import Papers.arxiv_1404_0931.Unicyclic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open Problem on Minimal Total Irregularity of Non-Regular Connected Graphs (`Section 6`)

Formalization of Section 6 (lines 726--732) of Yingxue Zhu, Lihua You, and Jieshan Yang,
*The Minimal Total Irregularity of Graphs* (`main.tex`,
`arXiv:1404.0931v1`, dated 2014-04-03):

* **Section 6 opening characterization** (lines 727--728): the minimal total irregularity of simple
  connected graphs on $n \ge 1$ vertices is `0`, and equality $\mathrm{irr}_t(G) = 0$ holds if and
  only if `G` is regular (`totalIrregularity_eq_zero_of_connected_iff`,
  `exists_connected_totalIrregularity_eq_zero`).
* **Conjecture 16** (`\label{cor16}`, lines 730--732): formal statement `Conjecture16 n` asserting
  that every non-regular simple connected graph `G` on $n$ vertices satisfies
  $2 n - 4 \le \mathrm{irr}_t(G)$.
* **Positive regimes**:
  - `conjecture16_of_le_four`: `Conjecture16 n` holds for all $n \le 4$;
  - `conjecture16_bound_of_isTree`, `conjecture16_bound_of_isUnicyclic`,
    `conjecture16_bound_of_isBicyclic`: the bound $2 n - 4 \le \mathrm{irr}_t(G)$ holds for all
    non-regular trees ($n \ge 2$), non-regular unicyclic graphs ($n \ge 4$), and bicyclic graphs
    ($n \ge 7$) established in Sections 3--5.
* **Disproof of Conjecture 16 for every odd $n \ge 5$**:
  - `oddConjecture16Counterexample k` ($n = 2 k + 1$, $k \ge 2$), obtained from $K_{2k+1}$ by
    deleting the matching $\{\{1, 2\}, \{3, 4\}, \dots, \{2k-1, 2k\}\}$ of size $k$ while keeping
    hub vertex `0` adjacent to all other vertices (at $k = 2$, $n = 5$, this is the 4-wheel $W_4$).
    It is simple, connected, and non-regular with degree sequence
    `(n - 1, n - 2, ..., n - 2)` and $\mathrm{irr}_t = n - 1 < 2 n - 4$, yielding
    `not_conjecture16_five` and `not_conjecture16_of_odd`.

## Main declarations

* `Papers.«arxiv-1404.0931».totalIrregularity_eq_zero_of_connected_iff`
* `Papers.«arxiv-1404.0931».exists_connected_totalIrregularity_eq_zero`
* `Papers.«arxiv-1404.0931».Conjecture16`, `Papers.«arxiv-1404.0931».conjecture16_iff`
* `Papers.«arxiv-1404.0931».conjecture16_of_le_four`
* `Papers.«arxiv-1404.0931».conjecture16_bound_of_isTree`,
  `Papers.«arxiv-1404.0931».conjecture16_bound_of_isUnicyclic`,
  `Papers.«arxiv-1404.0931».conjecture16_bound_of_isBicyclic`
* `Papers.«arxiv-1404.0931».oddConjecture16Counterexample`,
  `Papers.«arxiv-1404.0931».not_conjecture16_five`,
  `Papers.«arxiv-1404.0931».not_conjecture16_of_odd`

## Source correspondence

* Section 6, lines 727--728: `totalIrregularity_eq_zero_of_connected_iff`,
  `exists_connected_totalIrregularity_eq_zero`.
* Section 6, Conjecture 16 (`\label{cor16}`, lines 730--732): `Conjecture16`, `conjecture16_iff`,
  `conjecture16_of_le_four`, `conjecture16_bound_of_isTree`, `conjecture16_bound_of_isUnicyclic`,
  `conjecture16_bound_of_isBicyclic`, `oddConjecture16Counterexample`, `not_conjecture16_five`,
  `not_conjecture16_of_odd`.

## Formalization notes

* Conjecture 16 (`\label{cor16}`, lines 730--732 of `arXiv:1404.0931v1`) does not hold in general:
  for every odd $n \ge 5$, `oddConjecture16Counterexample` is a simple connected non-regular graph
  on $n$ vertices with $\mathrm{irr}_t(G) = n - 1 < 2 n - 4$ (`not_conjecture16_five`,
  `not_conjecture16_of_odd`). See `Papers/arxiv-1404.0931/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open Finset SimpleGraph

/-! ### 1. Minimal Total Irregularity of Simple Connected Graphs -/

section ConnectedMinimum

/-- Among simple connected finite graphs `G`, total irregularity equals `0` if and only if `G` is
regular. -/
theorem totalIrregularity_eq_zero_of_connected_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) :
    totalIrregularity G = 0 ↔ ∃ d : ℕ, G.IsRegularOfDegree d := by
  have : Nonempty V := hConn.nonempty
  exact totalIrregularity_eq_zero_iff G

/-- For every $n \ge 1$, the complete graph $\top$ on `Fin n` is a simple connected
$(n - 1)$-regular graph realizing the global minimum $\mathrm{irr}_t(\top) = 0$. -/
theorem exists_connected_totalIrregularity_eq_zero {n : ℕ} (hn1 : 1 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ (∃ d : ℕ, G.IsRegularOfDegree d) ∧ totalIrregularity G = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hs : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [eq_comm]
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  refine ⟨⊤, inferInstance, connected_top, ⟨n - 1, hreg⟩, ?_⟩
  rw [totalIrregularity_eq_zero_iff]
  exact ⟨n - 1, hreg⟩

end ConnectedMinimum

/-! ### 2. `Conjecture16` and Verified Special Cases -/

section Conjecture16Statement

/-- `Conjecture16 n` asserts that every simple connected non-regular graph `G` on `n` vertices
satisfies $2 n - 4 \le \mathrm{irr}_t(G)$. -/
def Conjecture16 (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → G.Connected → (¬∃ d : ℕ, G.IsRegularOfDegree d) →
      2 * n - 4 ≤ totalIrregularity G

theorem conjecture16_def (n : ℕ) :
    Conjecture16 n ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → G.Connected → (¬∃ d : ℕ, G.IsRegularOfDegree d) →
          2 * n - 4 ≤ totalIrregularity G :=
  Iff.rfl

@[simp, grind =]
theorem conjecture16_iff {n : ℕ} :
    Conjecture16 n ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → G.Connected → (¬∃ d : ℕ, G.IsRegularOfDegree d) →
          2 * n - 4 ≤ totalIrregularity G :=
  Iff.rfl

/-- Every non-regular simple connected graph `G` has at least two vertices of distinct degrees,
and if `3 ≤ Fintype.card V` its total irregularity is at least `2`. -/
private lemma two_le_totalIrregularity_of_not_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hNotReg : ¬∃ d : ℕ, G.IsRegularOfDegree d)
    (hn3 : 3 ≤ Fintype.card V) :
    2 ≤ totalIrregularity G := by
  classical
  have : Nonempty V := hConn.nonempty
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hex_ne : ∃ v : V, G.degree v ≠ G.degree u₀ := by
    by_contra! hall
    exact hNotReg ⟨G.degree u₀, hall⟩
  obtain ⟨v₀, hv₀⟩ := hex_ne
  have huv_ne : u₀ ≠ v₀ := fun h ↦ hv₀ (by rw [h])
  have hcard_other : 0 < ((Finset.univ.erase u₀).erase v₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
    omega
  obtain ⟨w₀, hw₀_mem⟩ := Finset.card_pos.mp hcard_other
  have hwu : w₀ ≠ u₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw₀_mem)
  have hwv : w₀ ≠ v₀ := (Finset.mem_erase.mp hw₀_mem).1
  rw [totalIrregularity_eq_sum_sym2]
  have hne12 : (s(u₀, v₀) : Sym2 V) ≠ s(u₀, w₀) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hwv h2.symm
    · exact hwu h1.symm
  have hne13 : (s(u₀, v₀) : Sym2 V) ≠ s(v₀, w₀) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv_ne h1
    · exact hwu h1.symm
  have hne23 : (s(u₀, w₀) : Sym2 V) ≠ s(v₀, w₀) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huv_ne h1
    · exact hwv h2
  have hnot1 : (s(u₀, v₀) : Sym2 V) ∉ ({s(u₀, w₀), s(v₀, w₀)} : Finset (Sym2 V)) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩
  have hnot2 : (s(u₀, w₀) : Sym2 V) ∉ ({s(v₀, w₀)} : Finset (Sym2 V)) := by
    rw [Finset.mem_singleton]; exact hne23
  have hsumS :
      2 ≤ ∑ e ∈ ({s(u₀, v₀), s(u₀, w₀), s(v₀, w₀)} : Finset (Sym2 V)), edgeImbalance G e := by
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      edgeImbalance_mk_degree, edgeImbalance_mk_degree, edgeImbalance_mk_degree]
    omega
  exact hsumS.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

private lemma four_le_totalIrregularity_of_not_regular_card_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : Fintype.card V = 4)
    (hConn : G.Connected) (hNotReg : ¬∃ d : ℕ, G.IsRegularOfDegree d) :
    4 ≤ totalIrregularity G := by
  classical
  have : Nonempty V := hConn.nonempty
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hex_ne : ∃ v : V, G.degree v ≠ G.degree u₀ := by
    by_contra! hall
    exact hNotReg ⟨G.degree u₀, hall⟩
  obtain ⟨v₀, hv₀⟩ := hex_ne
  have huv_ne : u₀ ≠ v₀ := fun h ↦ hv₀ (by rw [h])
  have hcard_rest : ((Finset.univ.erase u₀).erase v₀).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, hcard]
  obtain ⟨w₁, w₂, hw_ne, hrest_eq⟩ := Finset.card_eq_two.mp hcard_rest
  have hw₁_mem : w₁ ∈ (Finset.univ.erase u₀).erase v₀ := hrest_eq ▸ Finset.mem_insert_self _ _
  have hw₂_mem : w₂ ∈ (Finset.univ.erase u₀).erase v₀ :=
    hrest_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hw₁v : w₁ ≠ v₀ := (Finset.mem_erase.mp hw₁_mem).1
  have hw₁u : w₁ ≠ u₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw₁_mem)
  have hw₂v : w₂ ≠ v₀ := (Finset.mem_erase.mp hw₂_mem).1
  have hw₂u : w₂ ≠ u₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw₂_mem)
  have huniv : (Finset.univ : Finset V) = {u₀, v₀, w₁, w₂} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hxu : x = u₀; · exact Or.inl hxu
    by_cases hxv : x = v₀; · exact Or.inr (Or.inl hxv)
    have hx_mem : x ∈ (Finset.univ.erase u₀).erase v₀ :=
      Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩
    rw [hrest_eq, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    exact Or.inr (Or.inr hx_mem)
  have hnot_u : u₀ ∉ ({v₀, w₁, w₂} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨huv_ne, hw₁u.symm, hw₂u.symm⟩
  have hnot_v : v₀ ∉ ({w₁, w₂} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hw₁v.symm, hw₂v.symm⟩
  have hnot_w : w₁ ∉ ({w₂} : Finset V) := by
    rw [Finset.mem_singleton]; exact hw_ne
  have h2 := two_mul_totalIrregularity_degree G
  have hexp : ∀ f : V → ℕ, ∑ x : V, f x = f u₀ + f v₀ + f w₁ + f w₂ := fun f ↦ by
    rw [huniv, Finset.sum_insert hnot_u, Finset.sum_insert hnot_v,
      Finset.sum_insert hnot_w, Finset.sum_singleton]
    omega
  rw [hexp] at h2
  simp only [hexp] at h2
  have hsum_even : Even (G.degree u₀ + G.degree v₀ + G.degree w₁ + G.degree w₂) := by
    have hs := G.sum_degrees_eq_twice_card_edges
    rw [hexp] at hs
    exact ⟨G.edgeFinset.card, by omega⟩
  rcases hsum_even with ⟨m, hm⟩
  omega

/-- `Conjecture16 n` holds for all $n \le 4$. -/
theorem conjecture16_of_le_four {n : ℕ} (hn : n ≤ 4) : Conjecture16 n := by
  intro V _ G _ hcard hConn hNotReg
  rcases (by omega : n ≤ 2 ∨ n = 3 ∨ n = 4) with hn2 | rfl | rfl
  · omega
  · have h2 := two_le_totalIrregularity_of_not_regular hConn hNotReg (by omega)
    omega
  · exact four_le_totalIrregularity_of_not_regular_card_four hcard hConn hNotReg

/-- The `Conjecture16` lower bound holds for every finite tree `G` on $n \ge 2$ vertices:
$2 n - 4 \le \mathrm{irr}_t(G)$. -/
theorem conjecture16_bound_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hn2 : 2 ≤ Fintype.card V) :
    2 * Fintype.card V - 4 ≤ totalIrregularity G :=
  totalIrregularity_ge_of_isTree hT hn2

/-- The `Conjecture16` lower bound holds for every non-regular finite unicyclic graph `G` on
$n \ge 4$ vertices: $2 n - 4 \le \mathrm{irr}_t(G)$ (indeed $2 n - 2 \le \mathrm{irr}_t(G)$). -/
theorem conjecture16_bound_of_isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hU : G.IsUnicyclic) (hn4 : 4 ≤ Fintype.card V)
    (hNotReg : ¬∃ d : ℕ, G.IsRegularOfDegree d) :
    2 * Fintype.card V - 4 ≤ totalIrregularity G := by
  have hnotC : ¬Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
    intro hC
    have h0 := (totalIrregularity_eq_zero_of_isUnicyclic_iff hU).mpr hC
    exact hNotReg ((totalIrregularity_eq_zero_of_connected_iff hU.1).mp h0)
  have hge := totalIrregularity_ge_of_isUnicyclic_of_not_iso_cycleGraph hU hn4 hnotC
  omega

/-- The `Conjecture16` lower bound holds for every finite bicyclic graph `G` on $n \ge 7$
vertices: $2 n - 4 \le \mathrm{irr}_t(G)$. -/
theorem conjecture16_bound_of_isBicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : G.IsBicyclic) (hn7 : 7 ≤ Fintype.card V) :
    2 * Fintype.card V - 4 ≤ totalIrregularity G :=
  totalIrregularity_ge_of_isBicyclic hB hn7

end Conjecture16Statement

/-! ### 3. Counterexample Family to `Conjecture16` for Odd `n ≥ 5` -/

section Conjecture16Disproof

/-- Partner involution on `1, ..., 2k` pairing `2r + 1 ↔ 2r + 2`: deleting these $k$ independent
edges from $K_{2k+1}$ leaves vertex `0` of degree `2k` and all other `2k` vertices of degree
`2k - 1`. At $k = 2$ ($n = 5$), this is the 4-wheel graph $W_4$. -/
def oddConjecture16Counterexample (k : ℕ) : SimpleGraph (Fin (2 * k + 1)) where
  Adj u v := u ≠ v ∧ ¬(u.1 ≠ 0 ∧ v.1 ≠ 0 ∧ (u.1 - 1) / 2 = (v.1 - 1) / 2)
  symm := ⟨fun _ _ ⟨hne, hnm⟩ ↦ ⟨hne.symm, fun ⟨hv0, hu0, heq⟩ ↦ hnm ⟨hu0, hv0, heq.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem adj_oddConjecture16Counterexample_iff {k : ℕ} {u v : Fin (2 * k + 1)} :
    (oddConjecture16Counterexample k).Adj u v ↔
      u ≠ v ∧ ¬(u.1 ≠ 0 ∧ v.1 ≠ 0 ∧ (u.1 - 1) / 2 = (v.1 - 1) / 2) :=
  Iff.rfl

/-- Decidable adjacency relation on `oddConjecture16Counterexample k`. -/
instance instDecidableRelOddConjecture16Counterexample (k : ℕ) :
    DecidableRel (oddConjecture16Counterexample k).Adj :=
  fun u v ↦ by rw [adj_oddConjecture16Counterexample_iff]; infer_instance

/-- Hub vertex `0` is adjacent to every other vertex in `oddConjecture16Counterexample k`. -/
theorem adj_zero_oddConjecture16Counterexample {k : ℕ} (v : Fin (2 * k + 1)) (hv : v ≠ 0) :
    (oddConjecture16Counterexample k).Adj 0 v :=
  ⟨hv.symm, fun ⟨h0, _, _⟩ ↦ h0 rfl⟩

/-- `oddConjecture16Counterexample k` is connected for every `k : ℕ` (via hub vertex `0`). -/
theorem connected_oddConjecture16Counterexample (k : ℕ) :
    (oddConjecture16Counterexample k).Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0u : (oddConjecture16Counterexample k).Reachable 0 u := by
    by_cases hu : u = 0
    · subst hu; exact Reachable.rfl
    · exact (adj_zero_oddConjecture16Counterexample u hu).reachable
  have h0v : (oddConjecture16Counterexample k).Reachable 0 v := by
    by_cases hv : v = 0
    · subst hv; exact Reachable.rfl
    · exact (adj_zero_oddConjecture16Counterexample v hv).reachable
  exact h0u.symm.trans h0v

/-- Degree of hub vertex `0` in `oddConjecture16Counterexample k` is `2 * k`. -/
theorem degree_zero_oddConjecture16Counterexample (k : ℕ) :
    (oddConjecture16Counterexample k).degree 0 = 2 * k := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (oddConjecture16Counterexample k).neighborFinset 0 = Finset.univ.erase 0 := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.ne', fun hv ↦ adj_zero_oddConjecture16Counterexample v hv⟩
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  omega

/-- Every non-hub vertex `v ≠ 0` in `oddConjecture16Counterexample k` has degree `2 * k - 1`. -/
theorem degree_ne_zero_oddConjecture16Counterexample {k : ℕ} (v : Fin (2 * k + 1)) (hv : v ≠ 0) :
    (oddConjecture16Counterexample k).degree v = 2 * k - 1 := by
  have hv1 : 1 ≤ v.1 := by
    have := Fin.ext_iff.not.mp hv
    simp only [Fin.val_zero] at this
    omega
  have hk1 : 1 ≤ k := by have := v.2; omega
  let mateVal : ℕ := if (v.1 - 1) % 2 = 0 then v.1 + 1 else v.1 - 1
  have hmate_lt : mateVal < 2 * k + 1 := by
    dsimp [mateVal]
    split_ifs with hmod <;> have := v.2 <;> omega
  let mate : Fin (2 * k + 1) := ⟨mateVal, hmate_lt⟩
  have hmate_ne_v : mate ≠ v := by
    intro h
    have hv_eq : mateVal = v.1 := congrArg Fin.val h
    dsimp [mateVal] at hv_eq
    split_ifs at hv_eq <;> omega
  have hmate_pos : 1 ≤ mateVal := by
    by_cases hmod : (v.1 - 1) % 2 = 0
    · have hm : mateVal = v.1 + 1 := ite_eq_left hmod
      omega
    · have hm : mateVal = v.1 - 1 := ite_eq_right hmod
      omega
  rw [← card_neighborFinset_eq_degree]
  have hset : (oddConjecture16Counterexample k).neighborFinset v =
      (Finset.univ.erase v).erase mate := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
      adj_oddConjecture16Counterexample_iff]
    constructor
    · rintro ⟨hvu, hnm⟩
      refine ⟨?_, hvu.symm⟩
      intro hum
      subst hum
      apply hnm
      refine ⟨by omega, show mateVal ≠ 0 by omega, ?_⟩
      change (v.1 - 1) / 2 = (mateVal - 1) / 2
      dsimp [mateVal]
      split_ifs with hmod <;> omega
    · rintro ⟨hum, huv⟩
      refine ⟨huv.symm, ?_⟩
      rintro ⟨hv0, hu0, hdiv⟩
      apply hum
      ext
      dsimp [mate, mateVal]
      have hne_val : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
      split_ifs with hmod <;> omega
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmate_ne_v, Finset.mem_univ mate⟩),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  omega

/-- For $k \ge 1$, `oddConjecture16Counterexample k` is not regular. -/
theorem not_regular_oddConjecture16Counterexample {k : ℕ} (hk1 : 1 ≤ k) :
    ¬∃ d : ℕ, (oddConjecture16Counterexample k).IsRegularOfDegree d := by
  rintro ⟨d, hd⟩
  have h0 := hd 0
  have h1 := hd ⟨1, by omega⟩
  rw [degree_zero_oddConjecture16Counterexample] at h0
  rw [degree_ne_zero_oddConjecture16Counterexample ⟨1, by omega⟩ (by intro h; cases h)] at h1
  omega

/-- For $k \ge 1$, the total irregularity of `oddConjecture16Counterexample k` is `2 * k`
($= n - 1$). -/
theorem totalIrregularity_oddConjecture16Counterexample {k : ℕ} (hk1 : 1 ≤ k) :
    totalIrregularity (oddConjecture16Counterexample k) = 2 * k := by
  have h2 := two_mul_totalIrregularity_degree (oddConjecture16Counterexample k)
  have hdeg : ∀ u : Fin (2 * k + 1),
      (oddConjecture16Counterexample k).degree u = if u = 0 then 2 * k else 2 * k - 1 := fun u ↦ by
    split_ifs with hu
    · subst hu; exact degree_zero_oddConjecture16Counterexample k
    · exact degree_ne_zero_oddConjecture16Counterexample u hu
  have hinner0 : (∑ v : Fin (2 * k + 1),
      Int.natAbs (((oddConjecture16Counterexample k).degree 0 : ℤ) -
        ((oddConjecture16Counterexample k).degree v : ℤ))) = 2 * k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * k + 1)))]
    simp only [sub_self, Int.natAbs_zero, zero_add]
    have hconst : ∀ v ∈ (Finset.univ : Finset (Fin (2 * k + 1))).erase 0,
        Int.natAbs (((oddConjecture16Counterexample k).degree 0 : ℤ) -
          ((oddConjecture16Counterexample k).degree v : ℤ)) = 1 := fun v hv ↦ by
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      rw [hdeg 0, hdeg v]
      simp only [↓reduceIte, hv0]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    simp
  have hinner_ne : ∀ u ∈ (Finset.univ : Finset (Fin (2 * k + 1))).erase 0,
      (∑ v : Fin (2 * k + 1),
        Int.natAbs (((oddConjecture16Counterexample k).degree u : ℤ) -
          ((oddConjecture16Counterexample k).degree v : ℤ))) = 1 := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * k + 1)))]
    have hfirst :
        Int.natAbs (((oddConjecture16Counterexample k).degree u : ℤ) -
          ((oddConjecture16Counterexample k).degree 0 : ℤ)) = 1 := by
      rw [hdeg u, hdeg 0]
      simp only [hu0, ↓reduceIte]
      omega
    have hrest : (∑ v ∈ (Finset.univ : Finset (Fin (2 * k + 1))).erase 0,
        Int.natAbs (((oddConjecture16Counterexample k).degree u : ℤ) -
          ((oddConjecture16Counterexample k).degree v : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      rw [hdeg u, hdeg v]
      simp [hu0, hv0]
    rw [hfirst, hrest, add_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 * k + 1))), hinner0,
    Finset.sum_congr rfl hinner_ne, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at h2
  simp only [Nat.add_sub_cancel, smul_eq_mul, mul_one] at h2
  omega

/-- Disproof of `Conjecture16 5`: the 4-wheel `oddConjecture16Counterexample 2` on `Fin 5` is
simple, connected, and non-regular with degree sequence `[4, 3, 3, 3, 3]` and
`totalIrregularity = 4 < 6 = 2 * 5 - 4`. -/
theorem not_conjecture16_five : ¬Conjecture16 5 := by
  intro h5
  have hle := h5 (Fin 5) (oddConjecture16Counterexample 2) (Fintype.card_fin 5)
    (connected_oddConjecture16Counterexample 2)
    (not_regular_oddConjecture16Counterexample (k := 2) (by decide))
  have hirr := totalIrregularity_oddConjecture16Counterexample (k := 2) (by decide)
  omega

/-- Disproof of `Conjecture16 n` for every odd `n ≥ 5`: `oddConjecture16Counterexample` on `Fin n`
is simple, connected, and non-regular with $\mathrm{irr}_t = n - 1 < 2 n - 4$. -/
theorem not_conjecture16_of_odd {n : ℕ} (hn5 : 5 ≤ n) (hodd : Odd n) : ¬Conjecture16 n := by
  rcases hodd with ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by omega
  intro hn
  have hle := hn (Fin (2 * k + 1)) (oddConjecture16Counterexample k)
    (Fintype.card_fin (2 * k + 1))
    (connected_oddConjecture16Counterexample k)
    (not_regular_oddConjecture16Counterexample (by omega))
  have hirr := totalIrregularity_oddConjecture16Counterexample (k := k) (by omega)
  omega

end Conjecture16Disproof

end Papers.arxiv_1404_0931
