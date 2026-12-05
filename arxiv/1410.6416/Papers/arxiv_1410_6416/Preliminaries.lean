module

public import PaperLib.Analysis.Vilenkin.FejerBoundsExt
public import PaperLib.Analysis.Vilenkin.WeiszCriterion

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Preliminaries, Slice Decompositions, and Auxiliary Kernels (`arXiv:1410.6416v1`)

This module develops the coordinate-slice decompositions of Vilenkin cylinders, exports the
foundational Dirichlet/Fej\'er kernel and martingale Hardy-space criteria in the paper's notation,
and records formal counterexamples and sharp repairs for two auxiliary kernel inequalities in
George Tephnadze, *On The maximal operators of Vilenkin-Fej\'er means*, `arXiv:1410.6416v1`,
*Turk. J. Math.* **37** (2013), 308--318.

## Main declarations

* `Papers.«arxiv-1410.6416».slicePiece`, `Papers.«arxiv-1410.6416».sliceBlock`,
  `Papers.«arxiv-1410.6416».offZeroBlock`: slice pieces $I_N^{k, \alpha, l, \beta}(x)$,
  tail-pinned slice blocks $I_N^{k, l}(x)$, and off-zero complement blocks $I_N^{k, l}$, together
  with `_def`, `@[simp, grind =]` membership characterizations, and Borel measurability.
* `Papers.«arxiv-1410.6416».eq_1`: partition of $I_N^{k, l}(x)$ ($l < N$) into
  $I_N^{k, \alpha, l, \beta}(x)$ over $1 \le \alpha < m_k$ and $1 \le \beta < m_l$.
* `Papers.«arxiv-1410.6416».eq_2`, `Papers.«arxiv-1410.6416».disjoint_offZeroBlock`,
  `Papers.«arxiv-1410.6416».haarMeasure_offZeroBlock_lt_le`,
  `Papers.«arxiv-1410.6416».haarMeasure_offZeroBlock_eq_le`,
  `Papers.«arxiv-1410.6416».sub_mem_offZeroBlock_of_lt`: pairwise disjoint partition of
  $(I_N)^c$ into off-zero blocks $I_N^{k, l}$, Haar measure upper bounds, and translation
  invariance under subtraction by elements of $I_N$.
* `Papers.«arxiv-1410.6416».eq_3`, `Papers.«arxiv-1410.6416».eq_3_ite`,
  `Papers.«arxiv-1410.6416».eq_4`, `Papers.«arxiv-1410.6416».lemma_1_of_bounded`,
  `Papers.«arxiv-1410.6416».lemma_1`, `Papers.«arxiv-1410.6416».lemma_3`,
  `Papers.«arxiv-1410.6416».lemma_3_of_notMem_sub`,
  `Papers.«arxiv-1410.6416».lemma_3_of_mem_sub`: exact Dirichlet kernel formula on $I_n$, uniform
  $L^1(G_m)$ boundedness of Fej\'er kernels, Weisz's atomic $H_p(G_m) \to L_p(G_m)$ criteria, and
  G\'at's formula for $K_{M_A}$ off $I_A$.
* `Papers.«arxiv-1410.6416».not_eq_5_at_radix_three`,
  `Papers.«arxiv-1410.6416».not_eq_5_of_radix_three`, `Papers.«arxiv-1410.6416».eq_5_repaired`,
  `Papers.«arxiv-1410.6416».eq_5_add_one`: counterexample to Eq. (6) at $m \equiv 3$, $n = 2$,
  $x = 0$, together with the exact valid range $n = 1 \lor M_1 \le n$ and the global $+ 1$ majorant
  for all $n \ge 1$.
* `Papers.«arxiv-1410.6416».not_eq_6_at_walsh`, `Papers.«arxiv-1410.6416».not_eq_6_at_radix_four`,
  `Papers.«arxiv-1410.6416».not_eq_6`, `Papers.«arxiv-1410.6416».eq_6_repaired`: counterexamples
  to Eq. (7) on the Walsh--Paley group ($m \equiv 2$, $\alpha = 1$) and the radix-$4$ group
  ($m \equiv 4$, $\alpha = 3$), together with the sharp Jordan repair replacing $2\pi \alpha$ by
  $4 \min(\alpha, m_k - \alpha)$.

## Source correspondence

* George Tephnadze, *On The maximal operators of Vilenkin-Fej\'er means*, `arXiv:1410.6416v1`,
  *Turk. J. Math.* **37** (2013), 308--318:
  * Section 2, slice definitions $I_N^{k, \alpha, l, \beta}$ and $I_N^{k, l}$:
    `Papers.«arxiv-1410.6416».slicePiece`, `Papers.«arxiv-1410.6416».sliceBlock`,
    `Papers.«arxiv-1410.6416».offZeroBlock`.
  * Section 2, Eq. (2): `Papers.«arxiv-1410.6416».eq_1`.
  * Section 2, Eq. (3): `Papers.«arxiv-1410.6416».eq_2`,
    `Papers.«arxiv-1410.6416».disjoint_offZeroBlock`,
    `Papers.«arxiv-1410.6416».haarMeasure_offZeroBlock_lt_le`,
    `Papers.«arxiv-1410.6416».haarMeasure_offZeroBlock_eq_le`,
    `Papers.«arxiv-1410.6416».sub_mem_offZeroBlock_of_lt`.
  * Section 2, Eq. (4): `Papers.«arxiv-1410.6416».eq_3`, `Papers.«arxiv-1410.6416».eq_3_ite`.
  * Section 2, Eq. (5): `Papers.«arxiv-1410.6416».eq_4`.
  * Section 2, Eq. (6): `Papers.«arxiv-1410.6416».not_eq_5_at_radix_three`,
    `Papers.«arxiv-1410.6416».not_eq_5_of_radix_three`,
    `Papers.«arxiv-1410.6416».eq_5_repaired`, `Papers.«arxiv-1410.6416».eq_5_add_one`.
  * Section 4, Lemma 1 (Weisz): `Papers.«arxiv-1410.6416».lemma_1_of_bounded`,
    `Papers.«arxiv-1410.6416».lemma_1`.
  * Section 4, Lemma 3 (G\'at): `Papers.«arxiv-1410.6416».lemma_3`,
    `Papers.«arxiv-1410.6416».lemma_3_of_notMem_sub`,
    `Papers.«arxiv-1410.6416».lemma_3_of_mem_sub`.
  * Section 4, Proof of Lemma 4, Eq. (7): `Papers.«arxiv-1410.6416».not_eq_6_at_walsh`,
    `Papers.«arxiv-1410.6416».not_eq_6_at_radix_four`, `Papers.«arxiv-1410.6416».not_eq_6`,
    `Papers.«arxiv-1410.6416».eq_6_repaired`.

## Formalization Notes

Two auxiliary kernel inequalities in `arXiv:1410.6416v1` require minor domain or constant
adjustments that leave all downstream main results unaffected:

* **Eq. (6)** (Section 2, `main.tex` lines 260--263) states
  $n |K_n(x)| \le c \sum_{A=0}^{|n|} M_A |K_{M_A}(x)|$ for all $n \ge 1$. In the Walsh--Paley case
  $m_0 = 2$, every $n \ge 1$ satisfies either $n = 1$ or $n \ge M_1$; however, when $m_0 \ge 3$ and
  $2 \le n < m_0 = M_1$, the Vilenkin length is $|n| = 0$, so the right-hand sum reduces to
  $M_0 |K_{M_0}(x)| = |K_1(x)| = 0$ while $n |K_n(0)| = n (n - 1) / 2 > 0$
  (`Papers.«arxiv-1410.6416».not_eq_5_at_radix_three`,
  `Papers.«arxiv-1410.6416».not_eq_5_of_radix_three`). Restricting to $n = 1 \lor M_1 \le n$
  restores the inequality verbatim (`Papers.«arxiv-1410.6416».eq_5_repaired`, covering every use in
  Lemma 4 where $n \ge M_N$ with $N \ge 1$), and adding $1$ inside the right-hand factor covers all
  $n \ge 1$ (`Papers.«arxiv-1410.6416».eq_5_add_one`).
* **Eq. (7)** (Section 4, Proof of Lemma 4, `main.tex` lines 434--438) writes
  $|K_{M_A}(x)| = M_k / |1 - r_k(x)| \le m_k M_k / (2\pi \alpha)$ for
  $x \in I_N^{k, \alpha, l, \beta}$ and $k < A \le l$. Because
  $|1 - r_k(x)| = 2 |\sin(\pi \alpha / m_k)|$, concavity of $\sin$ on $[0, \pi / 2]$ gives Jordan's
  lower bound $4 \min(\alpha, m_k - \alpha) / m_k \le |1 - r_k(x)| \le 2\pi \alpha / m_k$, and
  symmetry of $\sin(\pi \theta)$ across $\theta = 1 / 2$ requires the reflected index $m_k - \alpha$
  when $2 \alpha > m_k$. Consequently the $2\pi \alpha$ denominator underestimates $|K_{M_A}(x)|$
  even at $m \equiv 2$, $\alpha = 1$ (`Papers.«arxiv-1410.6416».not_eq_6_at_walsh`), and any
  unreflected linear denominator in $\alpha$ underestimates $|K_{M_A}(x)|$ at $m \equiv 4$,
  $\alpha = 3$ (`Papers.«arxiv-1410.6416».not_eq_6_at_radix_four`). Replacing $2\pi \alpha$ by
  $4 \min(\alpha, m_k - \alpha)$ yields the sharp chain
  $|K_{M_A}(x)| = M_k / |1 - r_k(x)| \le m_k M_k / (4 \min(\alpha, m_k - \alpha)) \le m_k M_k / 4$
  (`Papers.«arxiv-1410.6416».eq_6_repaired`), providing the same $O(M_k)$ bound used in Eq. (8).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set Vilenkin PaperLib.Vilenkin
open scoped BigOperators ENNReal Real

namespace Papers.arxiv_1410_6416

private lemma hm_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

private lemma hm_neZero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : NeZero (m k) :=
  ⟨(hm_pos hm k).ne'⟩

/-! ### 1. Cylinder Slices, Partition Identities, and Measure Bounds -/

/-- The coordinate-slice piece `I_N^{k, α, l, β}(x)` consisting of points `y ∈ G_m` that vanish
below `k`, take digit `α` at `k`, vanish strictly between `k` and `l`, take digit `β` at `l`,
and agree with `x` strictly between `l` and `N`. -/
def slicePiece (m : ℕ → ℕ) (N k α l β : ℕ) (x : Vilenkin.Group m) :
    Set (Vilenkin.Group m) :=
  {y | (∀ j < k, y j = 0) ∧ y k = (α : ZMod (m k)) ∧ (∀ j, k < j → j < l → y j = 0) ∧
    y l = (β : ZMod (m l)) ∧ (∀ j, l < j → j < N → y j = x j)}

/-- Unfolding lemma for `slicePiece`. -/
theorem slicePiece_def (m : ℕ → ℕ) (N k α l β : ℕ) (x : Vilenkin.Group m) :
    slicePiece m N k α l β x =
      {y | (∀ j < k, y j = 0) ∧ y k = (α : ZMod (m k)) ∧ (∀ j, k < j → j < l → y j = 0) ∧
        y l = (β : ZMod (m l)) ∧ (∀ j, l < j → j < N → y j = x j)} := rfl

/-- Membership characterization for `slicePiece`. -/
@[simp, grind =]
theorem mem_slicePiece_iff {m : ℕ → ℕ} {N k α l β : ℕ} {x y : Vilenkin.Group m} :
    y ∈ slicePiece m N k α l β x ↔
      (∀ j < k, y j = 0) ∧ y k = (α : ZMod (m k)) ∧ (∀ j, k < j → j < l → y j = 0) ∧
        y l = (β : ZMod (m l)) ∧ (∀ j, l < j → j < N → y j = x j) := Iff.rfl

/-- The tail-pinned cylinder slice block `I_N^{k, l}(x)`: when `l < N`, coordinates `k` and `l`
are nonzero, coordinates `< k` and in `(k, l)` vanish, and coordinates in `(l, N)` match `x`;
otherwise coordinate `k` is nonzero and all other coordinates `< k` and in `(k, N)` vanish. -/
def sliceBlock (m : ℕ → ℕ) (N k l : ℕ) (x : Vilenkin.Group m) : Set (Vilenkin.Group m) :=
  if l < N then
    {y | (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < l → y j = 0) ∧
      y l ≠ 0 ∧ (∀ j, l < j → j < N → y j = x j)}
  else
    {y | (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < N → y j = 0)}

/-- Unfolding lemma for `sliceBlock`. -/
theorem sliceBlock_def (m : ℕ → ℕ) (N k l : ℕ) (x : Vilenkin.Group m) :
    sliceBlock m N k l x =
      if l < N then
        {y | (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < l → y j = 0) ∧
          y l ≠ 0 ∧ (∀ j, l < j → j < N → y j = x j)}
      else
        {y | (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < N → y j = 0)} := rfl

/-- Membership characterization for `sliceBlock`. -/
@[simp, grind =]
theorem mem_sliceBlock_iff {m : ℕ → ℕ} {N k l : ℕ} {x y : Vilenkin.Group m} :
    y ∈ sliceBlock m N k l x ↔
      if l < N then
        (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < l → y j = 0) ∧
          y l ≠ 0 ∧ (∀ j, l < j → j < N → y j = x j)
      else
        (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < N → y j = 0) := by
  rw [sliceBlock_def]
  split_ifs <;> rfl

/-- Membership in `sliceBlock m N k l x` in the interior regime `l < N`. -/
theorem mem_sliceBlock_iff_of_lt {m : ℕ → ℕ} {N k l : ℕ} (hlN : l < N)
    {x y : Vilenkin.Group m} :
    y ∈ sliceBlock m N k l x ↔
      (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < l → y j = 0) ∧
        y l ≠ 0 ∧ (∀ j, l < j → j < N → y j = x j) := by
  simp [hlN]

/-- Membership in `sliceBlock m N k l x` in the boundary regime `N ≤ l`. -/
theorem mem_sliceBlock_iff_of_le {m : ℕ → ℕ} {N k l : ℕ} (hNl : N ≤ l)
    {x y : Vilenkin.Group m} :
    y ∈ sliceBlock m N k l x ↔
      (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < N → y j = 0) := by
  simp [not_lt_of_ge hNl]

/-- The off-zero block `I_N^{k, l}` classifying points outside `I_N` by their first two nonzero
coordinates below `N` (when `l < N`) or their unique nonzero coordinate below `N` (when `l = N`). -/
def offZeroBlock (m : ℕ → ℕ) (N k l : ℕ) : Set (Vilenkin.Group m) :=
  {y | (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < l → y j = 0) ∧
    (l < N → y l ≠ 0)}

/-- Unfolding lemma for `offZeroBlock`. -/
theorem offZeroBlock_def (m : ℕ → ℕ) (N k l : ℕ) :
    offZeroBlock m N k l =
      {y | (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < l → y j = 0) ∧
        (l < N → y l ≠ 0)} := rfl

/-- Membership characterization for `offZeroBlock`. -/
@[simp, grind =]
theorem mem_offZeroBlock_iff {m : ℕ → ℕ} {N k l : ℕ} {y : Vilenkin.Group m} :
    y ∈ offZeroBlock m N k l ↔
      (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧ (∀ j, k < j → j < l → y j = 0) ∧
        (l < N → y l ≠ 0) := Iff.rfl

private lemma zmod_measurableSingletonClass (n : ℕ) : MeasurableSingletonClass (ZMod n) := by
  cases n with
  | zero => exact (inferInstance : MeasurableSingletonClass ℤ)
  | succ k => exact (inferInstance : MeasurableSingletonClass (Fin (k + 1)))

private lemma measurableSet_coord_eq (m : ℕ → ℕ) (j : ℕ) (c : ZMod (m j)) :
    MeasurableSet {y : Vilenkin.Group m | y j = c} := by
  have : MeasurableSingletonClass (ZMod (m j)) := zmod_measurableSingletonClass (m j)
  exact (MeasurableSet.singleton c).preimage (measurable_pi_apply j)

private lemma measurableSet_coord_ne (m : ℕ → ℕ) (j : ℕ) (c : ZMod (m j)) :
    MeasurableSet {y : Vilenkin.Group m | y j ≠ c} :=
  (measurableSet_coord_eq m j c).compl

private lemma measurableSet_forall_lt_eq (m : ℕ → ℕ) (k : ℕ) :
    MeasurableSet {y : Vilenkin.Group m | ∀ j < k, y j = 0} := by
  rw [show {y : Vilenkin.Group m | ∀ j < k, y j = 0} =
      ⋂ j ∈ Finset.range k, {y : Vilenkin.Group m | y j = 0} by ext y; simp]
  exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_coord_eq m j 0

private lemma measurableSet_forall_Ioo_eq (m : ℕ → ℕ) (a b : ℕ) (f : ∀ j, ZMod (m j)) :
    MeasurableSet {y : Vilenkin.Group m | ∀ j, a < j → j < b → y j = f j} := by
  rw [show {y : Vilenkin.Group m | ∀ j, a < j → j < b → y j = f j} =
      ⋂ j ∈ Finset.Ioo a b, {y : Vilenkin.Group m | y j = f j} by
    ext y; simp [Finset.mem_Ioo]]
  exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_coord_eq m j (f j)

/-- Every coordinate-slice piece `slicePiece m N k α l β x` is measurable. -/
@[measurability]
theorem measurableSet_slicePiece (m : ℕ → ℕ) (N k α l β : ℕ) (x : Vilenkin.Group m) :
    MeasurableSet (slicePiece m N k α l β x) := by
  rw [show slicePiece m N k α l β x =
      {y | ∀ j < k, y j = 0} ∩ ({y | y k = (α : ZMod (m k))} ∩
        ({y | ∀ j, k < j → j < l → y j = (0 : Vilenkin.Group m) j} ∩
          ({y | y l = (β : ZMod (m l))} ∩ {y | ∀ j, l < j → j < N → y j = x j}))) by
    ext y; simp [mem_slicePiece_iff]]
  exact (measurableSet_forall_lt_eq m k).inter ((measurableSet_coord_eq m k _).inter
    ((measurableSet_forall_Ioo_eq m k l 0).inter
      ((measurableSet_coord_eq m l _).inter (measurableSet_forall_Ioo_eq m l N x))))

/-- Every cylinder slice block `sliceBlock m N k l x` is measurable. -/
@[measurability]
theorem measurableSet_sliceBlock (m : ℕ → ℕ) (N k l : ℕ) (x : Vilenkin.Group m) :
    MeasurableSet (sliceBlock m N k l x) := by
  rw [sliceBlock_def]
  split_ifs with hlN
  · rw [show {y : Vilenkin.Group m | (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧
          (∀ j, k < j → j < l → y j = 0) ∧ y l ≠ 0 ∧ (∀ j, l < j → j < N → y j = x j)} =
        {y | ∀ j < k, y j = 0} ∩ ({y | y k ≠ 0} ∩
          ({y | ∀ j, k < j → j < l → y j = (0 : Vilenkin.Group m) j} ∩
            ({y | y l ≠ 0} ∩ {y | ∀ j, l < j → j < N → y j = x j}))) by
      ext y; simp]
    exact (measurableSet_forall_lt_eq m k).inter ((measurableSet_coord_ne m k 0).inter
      ((measurableSet_forall_Ioo_eq m k l 0).inter
        ((measurableSet_coord_ne m l 0).inter (measurableSet_forall_Ioo_eq m l N x))))
  · rw [show {y : Vilenkin.Group m | (∀ j < k, y j = 0) ∧ y k ≠ 0 ∧
          (∀ j, k < j → j < N → y j = 0)} =
        {y | ∀ j < k, y j = 0} ∩ ({y | y k ≠ 0} ∩
          {y | ∀ j, k < j → j < N → y j = (0 : Vilenkin.Group m) j}) by
      ext y; simp]
    exact (measurableSet_forall_lt_eq m k).inter
      ((measurableSet_coord_ne m k 0).inter (measurableSet_forall_Ioo_eq m k N 0))

/-- Every off-zero block `offZeroBlock m N k l` is measurable. -/
@[measurability]
theorem measurableSet_offZeroBlock (m : ℕ → ℕ) (N k l : ℕ) :
    MeasurableSet (offZeroBlock m N k l) := by
  have h3 : MeasurableSet {y : Vilenkin.Group m | l < N → y l ≠ 0} := by
    by_cases hlN : l < N
    · simpa [hlN] using measurableSet_coord_ne m l 0
    · simp [hlN]
  rw [show offZeroBlock m N k l =
      {y | ∀ j < k, y j = 0} ∩ ({y | y k ≠ 0} ∩
        ({y | ∀ j, k < j → j < l → y j = (0 : Vilenkin.Group m) j} ∩ {y | l < N → y l ≠ 0})) by
    ext y; simp [mem_offZeroBlock_iff]]
  exact (measurableSet_forall_lt_eq m k).inter
    ((measurableSet_coord_ne m k 0).inter ((measurableSet_forall_Ioo_eq m k l 0).inter h3))

/-- At `l = N`, `sliceBlock m N k N x` coincides with `offZeroBlock m N k N`. -/
theorem sliceBlock_self_eq_offZeroBlock (m : ℕ → ℕ) (N k : ℕ) (x : Vilenkin.Group m) :
    sliceBlock m N k N x = offZeroBlock m N k N := by
  ext y; simp

/-- For `l ≤ N`, every tail-pinned slice `sliceBlock m N k l x` is contained in
`offZeroBlock m N k l`. -/
theorem sliceBlock_subset_offZeroBlock (m : ℕ → ℕ) {N k l : ℕ} (hlN : l ≤ N)
    (x : Vilenkin.Group m) :
    sliceBlock m N k l x ⊆ offZeroBlock m N k l := by
  rcases eq_or_lt_of_le hlN with rfl | hlt
  · rw [sliceBlock_self_eq_offZeroBlock]
  · intro y hy
    rw [mem_sliceBlock_iff_of_lt hlt] at hy
    exact ⟨hy.1, hy.2.1, hy.2.2.1, fun _ ↦ hy.2.2.2.1⟩

/-- For `l ≤ N`, any `x ∈ offZeroBlock m N k l` belongs to its own tail-pinned slice
`sliceBlock m N k l x`. -/
theorem self_mem_sliceBlock_of_mem_offZeroBlock {m : ℕ → ℕ} {N k l : ℕ} (hlN : l ≤ N)
    {x : Vilenkin.Group m} (hx : x ∈ offZeroBlock m N k l) :
    x ∈ sliceBlock m N k l x := by
  rcases eq_or_lt_of_le hlN with rfl | hlt
  · rwa [sliceBlock_self_eq_offZeroBlock]
  · rw [mem_sliceBlock_iff_of_lt hlt]
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2 hlt, fun _ _ _ ↦ rfl⟩

private lemma zmod_ne_zero_iff_exists_mem_Ico {n : ℕ} [NeZero n] (z : ZMod n) :
    z ≠ 0 ↔ ∃ α ∈ Finset.Ico 1 n, z = (α : ZMod n) := by
  constructor
  · intro hz
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero z).mp hz)
    exact ⟨z.val, Finset.mem_Ico.mpr ⟨hpos, z.val_lt⟩, (ZMod.natCast_zmod_val z).symm⟩
  · rintro ⟨α, hα, rfl⟩ h0
    obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hα
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega

/-- Partition of the tail-pinned slice block `sliceBlock m N k l x` (`l < N`) into
the slice pieces `slicePiece m N k α l β x` over `1 ≤ α < m k` and `1 ≤ β < m l`. -/
theorem eq_1 {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N k l : ℕ} (hlN : l < N)
    (x : Vilenkin.Group m) :
    sliceBlock m N k l x =
      ⋃ α ∈ Finset.Ico 1 (m k), ⋃ β ∈ Finset.Ico 1 (m l), slicePiece m N k α l β x := by
  have : NeZero (m k) := hm_neZero hm k
  have : NeZero (m l) := hm_neZero hm l
  ext y
  rw [mem_sliceBlock_iff_of_lt hlN]
  simp only [Set.mem_iUnion, mem_slicePiece_iff, exists_prop]
  constructor
  · rintro ⟨hy1, hyk, hy2, hyl, hy3⟩
    obtain ⟨α, hα, hyα⟩ := (zmod_ne_zero_iff_exists_mem_Ico (y k)).mp hyk
    obtain ⟨β, hβ, hyβ⟩ := (zmod_ne_zero_iff_exists_mem_Ico (y l)).mp hyl
    exact ⟨α, hα, β, hβ, hy1, hyα, hy2, hyβ, hy3⟩
  · rintro ⟨α, hα, β, hβ, hy1, hyα, hy2, hyβ, hy3⟩
    exact ⟨hy1, (zmod_ne_zero_iff_exists_mem_Ico (y k)).mpr ⟨α, hα, hyα⟩, hy2,
      (zmod_ne_zero_iff_exists_mem_Ico (y l)).mpr ⟨β, hβ, hyβ⟩, hy3⟩

/-- Identification of `slicePiece m N k α l β x` (`k < l < N`) as a single rank-`N` Vilenkin
cylinder. -/
theorem slicePiece_eq_cylinder {m : ℕ → ℕ} {N k α l β : ℕ} (hkl : k < l) (hlN : l < N)
    (x : Vilenkin.Group m) :
    slicePiece m N k α l β x =
      cylinder m N
        (Function.update
          (Function.update (fun j ↦ if l < j then x j else 0) k (α : ZMod (m k)))
          l (β : ZMod (m l))) := by
  ext y
  rw [mem_slicePiece_iff, mem_cylinder_iff]
  constructor
  · rintro ⟨hy1, hyk, hy2, hyl, hy3⟩ j hjN
    rcases lt_trichotomy j l with hjl | rfl | hlj
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · simp [Function.update_of_ne hjl.ne, Function.update_of_ne hjk.ne,
          not_lt_of_ge hjl.le, hy1 j hjk]
      · simp [Function.update_of_ne hjl.ne, hyk]
      · simp [Function.update_of_ne hjl.ne, Function.update_of_ne hkj.ne',
          not_lt_of_ge hjl.le, hy2 j hkj hjl]
    · simp [hyl]
    · simp [Function.update_of_ne hlj.ne', Function.update_of_ne (hkl.trans hlj).ne', hlj,
        hy3 j hlj hjN]
  · intro hy
    refine ⟨fun j hjk ↦ ?_, ?_, fun j hkj hjl ↦ ?_, ?_, fun j hlj hjN ↦ ?_⟩
    · have hjl : j < l := hjk.trans hkl
      simpa [Function.update_of_ne hjl.ne, Function.update_of_ne hjk.ne,
        not_lt_of_ge hjl.le] using hy j (hjl.trans hlN)
    · simpa [Function.update_of_ne hkl.ne] using hy k (hkl.trans hlN)
    · simpa [Function.update_of_ne hjl.ne, Function.update_of_ne hkj.ne',
        not_lt_of_ge hjl.le] using hy j (hjl.trans hlN)
    · simpa using hy l hlN
    · simpa [Function.update_of_ne hlj.ne', Function.update_of_ne (hkl.trans hlj).ne',
        hlj] using hy j hjN

/-- Exact Haar measure of a slice piece `slicePiece m N k α l β x` for `k < l < N`. -/
theorem haarMeasure_slicePiece {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N k α l β : ℕ} (hkl : k < l)
    (hlN : l < N) (x : Vilenkin.Group m) :
    haarMeasure m hm (slicePiece m N k α l β x) = (radix m N : ℝ≥0∞)⁻¹ := by
  rw [slicePiece_eq_cylinder hkl hlN x, haarMeasure_cylinder hm]

/-- Decomposition of the cylinder complement `(I_N)ᶜ` into off-zero coordinate blocks
`offZeroBlock m N k l` (`0 ≤ k < l < N` and `l = N`, `0 ≤ k < N`). -/
theorem eq_2 (m : ℕ → ℕ) (N : ℕ) :
    (zeroCylinder m N)ᶜ =
      (⋃ k ∈ Finset.range (N - 1), ⋃ l ∈ Finset.Ico (k + 1) N, offZeroBlock m N k l) ∪
        (⋃ k ∈ Finset.range N, offZeroBlock m N k N) := by
  classical
  ext y
  simp only [Set.mem_compl_iff, mem_zeroCylinder_iff, Set.mem_union, Set.mem_iUnion,
    Finset.mem_range, Finset.mem_Ico, mem_offZeroBlock_iff, exists_prop]
  constructor
  · intro hnot
    push Not at hnot
    let S₁ := (Finset.range N).filter fun j ↦ y j ≠ 0
    have hS₁ : S₁.Nonempty := by
      obtain ⟨j, hjN, hyj⟩ := hnot
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hyj⟩⟩
    set k := S₁.min' hS₁
    have hk_mem := Finset.min'_mem S₁ hS₁
    have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hyk : y k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hk_zero : ∀ j < k, y j = 0 := fun j hjk ↦ by
      by_contra hyj
      exact (Finset.min'_le S₁ j
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hjk.trans hkN), hyj⟩)).not_gt hjk
    by_cases hsec : ∃ j, k < j ∧ j < N ∧ y j ≠ 0
    · left
      let S₂ := (Finset.Ico (k + 1) N).filter fun j ↦ y j ≠ 0
      have hS₂ : S₂.Nonempty := by
        obtain ⟨j, hkj, hjN, hyj⟩ := hsec
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hkj, hjN⟩, hyj⟩⟩
      set l := S₂.min' hS₂
      have hl_mem := Finset.min'_mem S₂ hS₂
      obtain ⟨hkl1, hlN⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hl_mem).1
      have hyl : y l ≠ 0 := (Finset.mem_filter.mp hl_mem).2
      have hl_zero : ∀ j, k < j → j < l → y j = 0 := fun j hkj hjl ↦ by
        by_contra hyj
        exact (Finset.min'_le S₂ j
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hkj, hjl.trans hlN⟩, hyj⟩)).not_gt hjl
      exact ⟨k, by omega, l, ⟨hkl1, hlN⟩, hk_zero, hyk, hl_zero, fun _ ↦ hyl⟩
    · right
      push Not at hsec
      exact ⟨k, hkN, hk_zero, hyk, hsec, fun hNN ↦ absurd hNN (lt_irrefl N)⟩
  · rintro (⟨k, _, l, ⟨_, hlN⟩, _, hyk, _, _⟩ | ⟨k, hkN, _, hyk, _, _⟩) hall
    · exact hyk (hall k (lt_trans (by omega) hlN))
    · exact hyk (hall k hkN)

/-- Pairwise disjointness of the off-zero blocks `offZeroBlock m N k l` across distinct pairs
`(k, l)` with `k < l ≤ N`. -/
theorem disjoint_offZeroBlock {m : ℕ → ℕ} {N k₁ l₁ k₂ l₂ : ℕ} (hk₁ : k₁ < l₁) (hl₁ : l₁ ≤ N)
    (hk₂ : k₂ < l₂) (hl₂ : l₂ ≤ N) (hne : (k₁, l₁) ≠ (k₂, l₂)) :
    Disjoint (offZeroBlock m N k₁ l₁) (offZeroBlock m N k₂ l₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_offZeroBlock_iff] at hy₁ hy₂
  rcases lt_trichotomy k₁ k₂ with hklt | rfl | hkgt
  · exact hy₁.2.1 (hy₂.1 k₁ hklt)
  · rcases lt_trichotomy l₁ l₂ with hllt | rfl | hlgt
    · exact hy₁.2.2.2 (hllt.trans_le hl₂) (hy₂.2.2.1 l₁ hk₁ hllt)
    · exact hne rfl
    · exact hy₂.2.2.2 (hlgt.trans_le hl₁) (hy₁.2.2.1 l₂ hk₂ hlgt)
  · exact hy₂.2.1 (hy₁.1 k₂ hkgt)

/-- Exact cylinder-union decomposition of `offZeroBlock m N k l` for `k < l < N`. -/
theorem offZeroBlock_lt_eq_biUnion {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N k l : ℕ} (hkl : k < l)
    (hlN : l < N) :
    offZeroBlock m N k l =
      ⋃ p ∈ Finset.Ico 1 (m k) ×ˢ Finset.Ico 1 (m l),
        cylinder m (l + 1)
          (Function.update (Pi.single k (p.1 : ZMod (m k))) l (p.2 : ZMod (m l))) := by
  have : NeZero (m k) := hm_neZero hm k
  have : NeZero (m l) := hm_neZero hm l
  ext y
  rw [mem_offZeroBlock_iff]
  simp only [Set.mem_iUnion, Finset.mem_product, mem_cylinder_iff, exists_prop, Prod.exists]
  constructor
  · intro hy
    obtain ⟨α, hα, hyα⟩ := (zmod_ne_zero_iff_exists_mem_Ico (y k)).mp hy.2.1
    obtain ⟨β, hβ, hyβ⟩ := (zmod_ne_zero_iff_exists_mem_Ico (y l)).mp (hy.2.2.2 hlN)
    refine ⟨α, β, ⟨hα, hβ⟩, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjl | rfl
    · rw [Function.update_of_ne hjl.ne]
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [Pi.single_eq_of_ne hjk.ne, hy.1 j hjk]
      · rw [Pi.single_eq_same, hyα]
      · rw [Pi.single_eq_of_ne hkj.ne', hy.2.2.1 j hkj hjl]
    · rw [Function.update_self, hyβ]
  · rintro ⟨α, β, ⟨hα, hβ⟩, hy⟩
    refine ⟨fun j hjk ↦ ?_, ?_, fun j hkj hjl ↦ ?_, fun _ ↦ ?_⟩
    · have hjl : j < l := hjk.trans hkl
      have h := hy j (Nat.lt_succ_of_lt hjl)
      rwa [Function.update_of_ne hjl.ne, Pi.single_eq_of_ne hjk.ne] at h
    · have hk := hy k (Nat.lt_succ_of_lt hkl)
      rw [Function.update_of_ne hkl.ne, Pi.single_eq_same] at hk
      exact (zmod_ne_zero_iff_exists_mem_Ico (y k)).mpr ⟨α, hα, hk⟩
    · have h := hy j (Nat.lt_succ_of_lt hjl)
      rwa [Function.update_of_ne hjl.ne, Pi.single_eq_of_ne hkj.ne'] at h
    · have hl := hy l (Nat.lt_succ_self l)
      rw [Function.update_self] at hl
      exact (zmod_ne_zero_iff_exists_mem_Ico (y l)).mpr ⟨β, hβ, hl⟩

/-- Upper bound on the Haar measure of `offZeroBlock m N k l` for `k < l < N`:
`μ(I_N^{k, l}) ≤ m_k * M_l⁻¹`. -/
theorem haarMeasure_offZeroBlock_lt_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N k l : ℕ}
    (hkl : k < l) (hlN : l < N) :
    haarMeasure m hm (offZeroBlock m N k l) ≤ (m k : ℝ≥0∞) * (radix m l : ℝ≥0∞)⁻¹ := by
  let cyl (p : ℕ × ℕ) : Set (Vilenkin.Group m) :=
    cylinder m (l + 1)
      (Function.update (Pi.single k (p.1 : ZMod (m k))) l (p.2 : ZMod (m l)))
  let S : Finset (ℕ × ℕ) := Finset.Ico 1 (m k) ×ˢ Finset.Ico 1 (m l)
  have hcard : (S.card : ℝ≥0∞) ≤ (m k : ℝ≥0∞) * (m l : ℝ≥0∞) := by
    rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico, Nat.cast_mul]
    gcongr <;> exact Nat.sub_le _ _
  have hml_ne : (m l : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos hm l).ne'
  have hml_top : (m l : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (m l)
  rw [offZeroBlock_lt_eq_biUnion hm hkl hlN]
  calc haarMeasure m hm (⋃ p ∈ S, cyl p)
      ≤ ∑ p ∈ S, haarMeasure m hm (cyl p) := measure_biUnion_finset_le S cyl
    _ = (S.card : ℝ≥0∞) * (radix m (l + 1) : ℝ≥0∞)⁻¹ := by
        simp [cyl, haarMeasure_cylinder hm]
    _ ≤ ((m k : ℝ≥0∞) * (m l : ℝ≥0∞)) * (radix m (l + 1) : ℝ≥0∞)⁻¹ := by gcongr
    _ = (m k : ℝ≥0∞) * (radix m l : ℝ≥0∞)⁻¹ := by
        rw [radix_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl hml_ne) (Or.inl hml_top),
          mul_assoc, ← mul_assoc (m l : ℝ≥0∞), ENNReal.mul_inv_cancel hml_ne hml_top, one_mul]

/-- Exact cylinder-union decomposition of `offZeroBlock m N k N` for `k < N`. -/
theorem offZeroBlock_eq_eq_biUnion {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N k : ℕ} (hkN : k < N) :
    offZeroBlock m N k N =
      ⋃ α ∈ Finset.Ico 1 (m k), cylinder m N (Pi.single k (α : ZMod (m k))) := by
  have : NeZero (m k) := hm_neZero hm k
  ext y
  rw [mem_offZeroBlock_iff]
  simp only [Set.mem_iUnion, mem_cylinder_iff, exists_prop]
  constructor
  · intro hy
    obtain ⟨α, hα, hyα⟩ := (zmod_ne_zero_iff_exists_mem_Ico (y k)).mp hy.2.1
    refine ⟨α, hα, fun j hjN ↦ ?_⟩
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [Pi.single_eq_of_ne hjk.ne, hy.1 j hjk]
    · rw [Pi.single_eq_same, hyα]
    · rw [Pi.single_eq_of_ne hkj.ne', hy.2.2.1 j hkj hjN]
  · rintro ⟨α, hα, hy⟩
    refine ⟨fun j hjk ↦ ?_, ?_, fun j hkj hjN ↦ ?_, fun hNN ↦ absurd hNN (lt_irrefl N)⟩
    · have h := hy j (hjk.trans hkN)
      rwa [Pi.single_eq_of_ne hjk.ne] at h
    · have hk := hy k hkN
      rw [Pi.single_eq_same] at hk
      exact (zmod_ne_zero_iff_exists_mem_Ico (y k)).mpr ⟨α, hα, hk⟩
    · have h := hy j hjN
      rwa [Pi.single_eq_of_ne hkj.ne'] at h

/-- Upper bound on the Haar measure of the boundary off-zero block `offZeroBlock m N k N` for
`k < N`: `μ(I_N^{k, N}) ≤ m_k * M_N⁻¹`. -/
theorem haarMeasure_offZeroBlock_eq_le {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N k : ℕ} (hkN : k < N) :
    haarMeasure m hm (offZeroBlock m N k N) ≤ (m k : ℝ≥0∞) * (radix m N : ℝ≥0∞)⁻¹ := by
  let cyl (α : ℕ) : Set (Vilenkin.Group m) := cylinder m N (Pi.single k (α : ZMod (m k)))
  let S : Finset ℕ := Finset.Ico 1 (m k)
  have hcard : (S.card : ℝ≥0∞) ≤ (m k : ℝ≥0∞) := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le (m k) 1)
  rw [offZeroBlock_eq_eq_biUnion hm hkN]
  calc haarMeasure m hm (⋃ α ∈ S, cyl α)
      ≤ ∑ α ∈ S, haarMeasure m hm (cyl α) := measure_biUnion_finset_le S cyl
    _ = (S.card : ℝ≥0∞) * (radix m N : ℝ≥0∞)⁻¹ := by
        simp [cyl, haarMeasure_cylinder hm]
    _ ≤ (m k : ℝ≥0∞) * (radix m N : ℝ≥0∞)⁻¹ := by gcongr

/-- Translation invariance of `offZeroBlock m N k l` (`k < l < N`) under subtraction by elements
of the zero cylinder `zeroCylinder m N`. -/
theorem sub_mem_offZeroBlock_of_lt {m : ℕ → ℕ} {N k l : ℕ} (hkl : k < l) (hlN : l < N)
    {x t : Vilenkin.Group m} (hx : x ∈ offZeroBlock m N k l) (ht : t ∈ zeroCylinder m N) :
    x - t ∈ offZeroBlock m N k l := by
  rw [mem_offZeroBlock_iff] at hx ⊢
  rw [mem_zeroCylinder_iff] at ht
  refine ⟨fun j hjk ↦ ?_, ?_, fun j hkj hjl ↦ ?_, fun _ ↦ ?_⟩
  · simp [hx.1 j hjk, ht j ((hjk.trans hkl).trans hlN)]
  · simpa [ht k (hkl.trans hlN)] using hx.2.1
  · simp [hx.2.2.1 j hkj hjl, ht j (hjl.trans hlN)]
  · simpa [ht l hlN] using hx.2.2.2 hlN

/-- Translation invariance of the boundary block `offZeroBlock m N k N` (`k < N`) under subtraction
by elements of `zeroCylinder m N`. -/
theorem sub_mem_offZeroBlock_eq {m : ℕ → ℕ} {N k : ℕ} (hkN : k < N)
    {x t : Vilenkin.Group m} (hx : x ∈ offZeroBlock m N k N) (ht : t ∈ zeroCylinder m N) :
    x - t ∈ offZeroBlock m N k N := by
  rw [mem_offZeroBlock_iff] at hx ⊢
  rw [mem_zeroCylinder_iff] at ht
  refine ⟨fun j hjk ↦ ?_, ?_, fun j hkj hjN ↦ ?_, fun hNN ↦ absurd hNN (lt_irrefl N)⟩
  · simp [hx.1 j hjk, ht j (hjk.trans hkN)]
  · simpa [ht k hkN] using hx.2.1
  · simp [hx.2.2.1 j hkj hjN, ht j hjN]

/-- Unified translation invariance of `offZeroBlock m N k l` (`k < l ≤ N`) under subtraction by
elements of `zeroCylinder m N`. -/
theorem sub_mem_offZeroBlock {m : ℕ → ℕ} {N k l : ℕ} (hkl : k < l) (hlN : l ≤ N)
    {x t : Vilenkin.Group m} (hx : x ∈ offZeroBlock m N k l) (ht : t ∈ zeroCylinder m N) :
    x - t ∈ offZeroBlock m N k l := by
  rcases eq_or_lt_of_le hlN with rfl | hlt
  · exact sub_mem_offZeroBlock_eq hkl hx ht
  · exact sub_mem_offZeroBlock_of_lt hkl hlt hx ht

/-! ### 2. Foundational Kernel Identities and Weisz's Hardy-Space Criteria -/

/-- Indicator formula for the radix-product Vilenkin Dirichlet kernel `D_{M_n}`:
`D_{M_n}(x) = M_n` on `I_n` and `0` outside `I_n`. -/
theorem eq_3 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Vilenkin.Group m) :
    dirichletKernel m (radix m n) x =
      (zeroCylinder m n).indicator (fun _ ↦ (radix m n : ℂ)) x :=
  dirichletKernel_radix hm n x

/-- Conditional (`if ... then ... else`) formula for `D_{M_n}(x)`. -/
theorem eq_3_ite {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) (x : Vilenkin.Group m) :
    dirichletKernel m (radix m n) x =
      if ∀ k < n, x k = 0 then (radix m n : ℂ) else 0 := by
  classical
  simpa [mem_zeroCylinder_iff] using dirichletKernel_radix_eq_ite hm n x

/-- Uniform `L¹(G_m, μ)` boundedness of the Vilenkin--Fej\'er kernels `K_n` for any bounded
Vilenkin radix `m`. -/
theorem eq_4 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ C > 0, ∀ n : ℕ, ∫ x, ‖fejerMeanKernel m n x‖ ∂(haarMeasure m hm) ≤ C :=
  exists_integral_norm_fejerMeanKernel_le hm hbdd

/-- Weisz's levelwise `H_p(G_m) → L_p(G_m)` boundedness criterion (`0 < p ≤ 1`) for measurable,
sublinear, `L^∞`-bounded operators with a uniform `p`-atom tail bound on cylinder-constant
functions of arbitrary finite rank. -/
theorem lemma_1_of_bounded {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (T : (Vilenkin.Group m → ℂ) → Vilenkin.Group m → ℝ≥0∞)
    (hT_meas : ∀ h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) → Measurable (T h))
    (hT_add : ∀ h₁ h₂, Measurable h₁ → Measurable h₂ → (∃ B₁, ∀ t, ‖h₁ t‖ ≤ B₁) →
      (∃ B₂, ∀ t, ‖h₂ t‖ ≤ B₂) → ∀ x, T (h₁ + h₂) x ≤ T h₁ x + T h₂ x)
    (hT_smul : ∀ (c : ℂ) h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) →
      ∀ x, T (fun t ↦ c * h t) x ≤ (‖c‖₊ : ℝ≥0∞) * T h x) {C_inf c_tail : ℝ}
    (hT_bdd : ∀ h B, Measurable h → (∀ t, ‖h t‖ ≤ B) → ∀ x, T h x ≤ ENNReal.ofReal (C_inf * B))
    (hT_tail : ∀ N x₀ a, IsMartingaleAtomOn m hm p N x₀ a →
      ∫⁻ x in (cylinder m N x₀)ᶜ, (T a x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal c_tail) :
    ∃ C_p > 0, ∀ (K : ℕ) (g : Vilenkin.Group m → ℂ),
      DependsOn g (Finset.range K) →
      ∫⁻ x, (T g x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal C_p *
        martingaleHardyLinteg m hm p (fun n ↦ partialSum m hm (radix m n) g) :=
  weisz_levelwise_Lp_bound hm hbdd hp0 hp1 T hT_meas hT_add hT_smul hT_bdd hT_tail

/-- Weisz's martingale `H_p(G_m) → L_p(G_m)` boundedness criterion (`0 < p ≤ 1`) for operators
`Tmg` dominated almost everywhere by `liminf_{K → ∞} T (f K)` for all `f ∈ H_p(G_m)`. -/
theorem lemma_1 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (T : (Vilenkin.Group m → ℂ) → Vilenkin.Group m → ℝ≥0∞)
    (hT_meas : ∀ h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) → Measurable (T h))
    (hT_add : ∀ h₁ h₂, Measurable h₁ → Measurable h₂ → (∃ B₁, ∀ t, ‖h₁ t‖ ≤ B₁) →
      (∃ B₂, ∀ t, ‖h₂ t‖ ≤ B₂) → ∀ x, T (h₁ + h₂) x ≤ T h₁ x + T h₂ x)
    (hT_smul : ∀ (c : ℂ) h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) →
      ∀ x, T (fun t ↦ c * h t) x ≤ (‖c‖₊ : ℝ≥0∞) * T h x) {C_inf c_tail : ℝ}
    (hT_bdd : ∀ h B, Measurable h → (∀ t, ‖h t‖ ≤ B) → ∀ x, T h x ≤ ENNReal.ofReal (C_inf * B))
    (hT_tail : ∀ N x₀ a, IsMartingaleAtomOn m hm p N x₀ a →
      ∫⁻ x in (cylinder m N x₀)ᶜ, (T a x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal c_tail)
    (Tmg : (ℕ → Vilenkin.Group m → ℂ) → Vilenkin.Group m → ℝ≥0∞)
    (hTmg_lim : ∀ f, IsMartingaleHardy m hm p f →
      ∀ᵐ x ∂(haarMeasure m hm), Tmg f x ≤ liminf (fun K ↦ T (f K) x) atTop) :
    ∃ C_p > 0, ∀ f, IsMartingaleHardy m hm p f →
      ∫⁻ x, (Tmg f x) ^ p ∂(haarMeasure m hm) ≤
        ENNReal.ofReal C_p * martingaleHardyLinteg m hm p f :=
  weisz_martingale_Lp_bound hm hbdd hp0 hp1 T hT_meas hT_add hT_smul hT_bdd hT_tail Tmg hTmg_lim

/-- Membership in the cylinder shell `I_t \ I_{t+1}` is equivalent to `z ∈ I_t ∧ z t ≠ 0`. -/
theorem mem_zeroCylinder_diff_succ_iff {m : ℕ → ℕ} {t : ℕ} {z : Vilenkin.Group m} :
    z ∈ zeroCylinder m t \ zeroCylinder m (t + 1) ↔
      z ∈ zeroCylinder m t ∧ z t ≠ 0 := by
  simp only [Set.mem_sdiff, mem_zeroCylinder_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hzt ↦ h2 fun k hk ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun hall ↦ ?_⟩⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkt | rfl
    · exact h1 k hkt
    · exact hzt
  · exact h2 (hall t (Nat.lt_succ_self t))

/-- G\'at's explicit formula for the radix-product Fej\'er kernel `K_{M_A}(z)` when `t < A` and
`z ∈ I_t \ I_{t+1}` (`z ∈ I_t` and `z t ≠ 0`). -/
theorem lemma_3 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ} (htA : t < A)
    {z : Vilenkin.Group m} (hmem : z ∈ zeroCylinder m t) (hnt : z t ≠ 0) :
    fejerMeanKernel m (radix m A) z =
      (zeroCylinder m A).indicator
        (fun _ ↦ (radix m t : ℂ) / (1 - rademacher m t z))
        (z - (z t).val • basisElem m t) :=
  fejerMeanKernel_radix_gat hm htA hmem hnt

/-- Off-support branch of G\'at's formula: `K_{M_A}(z) = 0` when `t < A`, `z ∈ I_t`, `z t ≠ 0`,
and `z - (z t).val • e_t ∉ I_A`. -/
theorem lemma_3_of_notMem_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ} (htA : t < A)
    {z : Vilenkin.Group m} (hmem : z ∈ zeroCylinder m t) (hnt : z t ≠ 0)
    (hnot : z - (z t).val • basisElem m t ∉ zeroCylinder m A) :
    fejerMeanKernel m (radix m A) z = 0 :=
  fejerMeanKernel_radix_of_notMem_sub hm htA hmem hnt hnot

/-- On-support branch of G\'at's formula: `K_{M_A}(z) = M_t / (1 - r_t(z))` when `t < A`,
`z ∈ I_t`, `z t ≠ 0`, and `z - (z t).val • e_t ∈ I_A`. -/
theorem lemma_3_of_mem_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ} (htA : t < A)
    {z : Vilenkin.Group m} (hmem : z ∈ zeroCylinder m t) (hnt : z t ≠ 0)
    (hsub : z - (z t).val • basisElem m t ∈ zeroCylinder m A) :
    fejerMeanKernel m (radix m A) z = (radix m t : ℂ) / (1 - rademacher m t z) :=
  fejerMeanKernel_radix_of_mem_sub hm htA hmem hnt hsub

/-- Vanishing of `K_{M_A}(x)` for `A > l` when `x ∈ offZeroBlock m N k l` (`k < l < N`),
since `x` has at least two nonzero coordinates `k < l < A` below `A`. -/
theorem fejerMeanKernel_radix_eq_zero_of_mem_offZeroBlock {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {N k l A : ℕ} (hkl : k < l) (hlN : l < N) (hlA : l < A) {x : Vilenkin.Group m}
    (hx : x ∈ offZeroBlock m N k l) :
    fejerMeanKernel m (radix m A) x = 0 := by
  rw [mem_offZeroBlock_iff] at hx
  refine fejerMeanKernel_radix_of_notMem_sub hm (hkl.trans hlA) hx.1 hx.2.1 ?_
  rw [mem_zeroCylinder_iff]
  intro hall
  have hxl := hall l hlA
  rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_of_ne m hkl.ne', smul_zero, sub_zero] at hxl
  exact hx.2.2.2 hlN hxl

/-- Vanishing of `K_{M_A}(x)` for `A > l` when `x ∈ slicePiece m N k α l β x₀` with
`k < l < A`, `1 ≤ α < m k`, and `1 ≤ β < m l`. -/
theorem fejerMeanKernel_radix_eq_zero_of_mem_slicePiece {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {N k α l β A : ℕ} (hkl : k < l) (hlA : l < A) (hα1 : 1 ≤ α) (hα : α < m k)
    (hβ1 : 1 ≤ β) (hβ : β < m l) {x₀ x : Vilenkin.Group m} (hx : x ∈ slicePiece m N k α l β x₀) :
    fejerMeanKernel m (radix m A) x = 0 := by
  have : NeZero (m k) := hm_neZero hm k
  have : NeZero (m l) := hm_neZero hm l
  rw [mem_slicePiece_iff] at hx
  have hxk : x k ≠ 0 := by
    rw [hx.2.1]
    exact (zmod_ne_zero_iff_exists_mem_Ico _).mpr ⟨α, Finset.mem_Ico.mpr ⟨hα1, hα⟩, rfl⟩
  have hxl : x l ≠ 0 := by
    rw [hx.2.2.2.1]
    exact (zmod_ne_zero_iff_exists_mem_Ico _).mpr ⟨β, Finset.mem_Ico.mpr ⟨hβ1, hβ⟩, rfl⟩
  refine fejerMeanKernel_radix_of_notMem_sub hm (hkl.trans hlA) hx.1 hxk ?_
  rw [mem_zeroCylinder_iff]
  intro hall
  have hl0 := hall l hlA
  rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_of_ne m hkl.ne', smul_zero, sub_zero] at hl0
  exact hxl hl0

/-! ### 3. Auxiliary Kernel Counterexamples and Sharp Repaired Bounds -/

/-- On the bounded ternary Vilenkin group `m ≡ 3`, there is no constant `c : ℝ` such that
`n * ‖K_n(x)‖ ≤ c * ∑_{A ≤ |n|} M_A * ‖K_{M_A}(x)‖` holds for all `n ≥ 1` and `x ∈ G_m`:
at `n = 2` and `x = 0`, the left-hand side equals `1` whereas `|2| = 0` and `K_{M_0}(0) = 0`. -/
theorem not_eq_5_at_radix_three :
    (∀ k, 2 ≤ (fun _ : ℕ ↦ 3) k) ∧ IsBounded (fun _ : ℕ ↦ 3) ∧
      ¬ ∃ c : ℝ, ∀ n : ℕ, n ≥ 1 → ∀ x : Vilenkin.Group (fun _ : ℕ ↦ 3),
        (n : ℝ) * ‖fejerMeanKernel (fun _ : ℕ ↦ 3) n x‖ ≤
          c * ∑ A ∈ Finset.range (length (fun _ : ℕ ↦ 3) n + 1),
            (radix (fun _ : ℕ ↦ 3) A : ℝ) *
              ‖fejerMeanKernel (fun _ : ℕ ↦ 3) (radix (fun _ : ℕ ↦ 3) A) x‖ := by
  have hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 3) k := fun _ ↦ (by decide : 2 ≤ 3)
  refine ⟨hm, isBounded_const 3, ?_⟩
  rintro ⟨c, hc⟩
  have hspec := hc 2 (by decide) 0
  have hlen : length (fun _ : ℕ ↦ 3) 2 = 0 :=
    Nat.eq_zero_of_le_zero (length_le_of_lt_radix hm (K := 0) (by simp))
  have hK2 : fejerMeanKernel (fun _ : ℕ ↦ 3) 2 0 = (2 : ℂ)⁻¹ := by
    rw [fejerMeanKernel_def, Finset.sum_range_succ, Finset.sum_range_one,
      dirichletKernel_zero, dirichletKernel_one]
    norm_num
  rw [hlen, zero_add, Finset.sum_range_one, radix_zero, fejerMeanKernel_one,
    norm_zero, mul_zero, mul_zero, hK2, norm_inv, Complex.norm_ofNat] at hspec
  norm_num at hspec

/-- Disproof of the unrestricted `n ≥ 1` dyadic-radix Fej\'er kernel majorization across bounded
Vilenkin groups, witnessed on `m ≡ 3` at `n = 2` and `x = 0`. -/
theorem not_eq_5_of_radix_three :
    ¬ ∃ c : ℝ, ∀ m : ℕ → ℕ, (∀ k, 2 ≤ m k) → IsBounded m →
      ∀ n : ℕ, n ≥ 1 → ∀ x : Vilenkin.Group m,
        (n : ℝ) * ‖fejerMeanKernel m n x‖ ≤
          c * ∑ A ∈ Finset.range (length m n + 1),
            (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ := by
  rintro ⟨c, hc⟩
  obtain ⟨hm, hbdd, hnot⟩ := not_eq_5_at_radix_three
  exact hnot ⟨c, hc (fun _ : ℕ ↦ 3) hm hbdd⟩

/-- Repaired dyadic-radix Fej\'er kernel majorization on the exact valid range `n = 1 ∨ M_1 ≤ n`
for any bounded Vilenkin radix `m`. -/
theorem eq_5_repaired {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ n : ℕ, (n = 1 ∨ radix m 1 ≤ n) → ∀ x : Vilenkin.Group m,
      (n : ℝ) * ‖fejerMeanKernel m n x‖ ≤
        c * ∑ A ∈ Finset.range (length m n + 1),
          (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖ := by
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  have hM0 : 0 < M := lt_of_lt_of_le (hm_pos hm 0) (hM 0)
  exact ⟨fejerMajorantConst M, fejerMajorantConst_pos hM0,
    fun _ hn x ↦ mul_norm_fejerMeanKernel_le hm hM hn x⟩

/-- Repaired dyadic-radix Fej\'er kernel majorization valid for all `n ≥ 1` upon adding `1` inside
the right-hand sum. -/
theorem eq_5_add_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ c > 0, ∀ n : ℕ, n ≥ 1 → ∀ x : Vilenkin.Group m,
      (n : ℝ) * ‖fejerMeanKernel m n x‖ ≤
        c * (1 + ∑ A ∈ Finset.range (length m n + 1),
          (radix m A : ℝ) * ‖fejerMeanKernel m (radix m A) x‖) := by
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  have hM0 : 0 < M := lt_of_lt_of_le (hm_pos hm 0) (hM 0)
  exact ⟨fejerMajorantConst M, fejerMajorantConst_pos hM0,
    fun n _ x ↦ mul_norm_fejerMeanKernel_le_add_one hm hM n x⟩

/-- Counterexample on the Walsh--Paley group `m ≡ 2` (`N = 3, k = 0, α = 1, l = 1, β = 1, A = 1`,
`x = e_0 + e_1`) showing that `‖K_{M_A}(x)‖ = 1 / 2 > 1 / π = (m_k * M_k) / (2 * π * α)`. -/
theorem not_eq_6_at_walsh :
    (∀ k, 2 ≤ (fun _ : ℕ ↦ 2) k) ∧ IsBounded (fun _ : ℕ ↦ 2) ∧
      ∃ (N k α l β A : ℕ) (x : Vilenkin.Group (fun _ : ℕ ↦ 2)),
        k < l ∧ l < N ∧ 1 ≤ β ∧ β < (fun _ : ℕ ↦ 2) l ∧
        x ∈ slicePiece (fun _ : ℕ ↦ 2) N k α l β 0 ∧
        k < A ∧ A ≤ l ∧ 1 ≤ α ∧ α < (fun _ : ℕ ↦ 2) k ∧
        ¬ (‖fejerMeanKernel (fun _ : ℕ ↦ 2) (radix (fun _ : ℕ ↦ 2) A) x‖ ≤
            ((((fun _ : ℕ ↦ (2 : ℕ)) k : ℕ) : ℝ) * (radix (fun _ : ℕ ↦ 2) k : ℝ)) /
              (2 * Real.pi * (α : ℝ))) := by
  refine ⟨fun _ ↦ le_rfl, isBounded_const_two, 3, 0, 1, 1, 1, 1,
    basisElem (fun _ : ℕ ↦ 2) 0 + basisElem (fun _ : ℕ ↦ 2) 1,
    by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide, by decide, ?_⟩
  · rw [mem_slicePiece_iff]
    refine ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
      by simp [basisElem_apply_of_ne _ (by decide : (0 : ℕ) ≠ 1)], fun _ h0 h1 ↦ by omega,
      by simp [basisElem_apply_of_ne _ (by decide : (1 : ℕ) ≠ 0)], fun j h1 h3 ↦ ?_⟩
    obtain rfl : j = 2 := by omega
    simp [basisElem_apply_of_ne _ (by decide : (2 : ℕ) ≠ 0),
      basisElem_apply_of_ne _ (by decide : (2 : ℕ) ≠ 1)]
  · intro hle
    have hM1 : radix (fun _ : ℕ ↦ 2) 1 = 2 := by simp
    have hK2 : fejerMeanKernel (fun _ : ℕ ↦ 2) 2
        (basisElem (fun _ : ℕ ↦ 2) 0 + basisElem (fun _ : ℕ ↦ 2) 1) = (2 : ℂ)⁻¹ := by
      rw [fejerMeanKernel_def, Finset.sum_range_succ, Finset.sum_range_one,
        dirichletKernel_zero, dirichletKernel_one]
      norm_num
    rw [hM1, hK2, norm_inv, Complex.norm_ofNat, radix_zero] at hle
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hden : 0 < 2 * Real.pi * ((1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hden] at hle
    norm_num at hle
    linarith

/-- Counterexample on the radix-`4` Vilenkin group `m ≡ 4` (`N = 3, k = 0, α = 3, l = 1, β = 1,
A = 1`, `x = 3 • e_0 + e_1`) in the reflected half `m_k < 2 * α`, refuting both the
`(m_k * M_k) / (2 * π * α)` bound and the unreflected `(m_k * M_k) / (4 * α)` bound. -/
theorem not_eq_6_at_radix_four :
    (∀ k, 2 ≤ (fun _ : ℕ ↦ 4) k) ∧ IsBounded (fun _ : ℕ ↦ 4) ∧
      ∃ (N k α l β A : ℕ) (x : Vilenkin.Group (fun _ : ℕ ↦ 4)),
        k < l ∧ l < N ∧ 1 ≤ β ∧ β < (fun _ : ℕ ↦ 4) l ∧
        x ∈ slicePiece (fun _ : ℕ ↦ 4) N k α l β 0 ∧
        k < A ∧ A ≤ l ∧ 1 ≤ α ∧ α < (fun _ : ℕ ↦ 4) k ∧ (fun _ : ℕ ↦ 4) k < 2 * α ∧
        ¬ (‖fejerMeanKernel (fun _ : ℕ ↦ 4) (radix (fun _ : ℕ ↦ 4) A) x‖ ≤
            ((((fun _ : ℕ ↦ (4 : ℕ)) k : ℕ) : ℝ) * (radix (fun _ : ℕ ↦ 4) k : ℝ)) /
              (2 * Real.pi * (α : ℝ))) ∧
        ¬ (‖fejerMeanKernel (fun _ : ℕ ↦ 4) (radix (fun _ : ℕ ↦ 4) A) x‖ ≤
            ((((fun _ : ℕ ↦ (4 : ℕ)) k : ℕ) : ℝ) * (radix (fun _ : ℕ ↦ 4) k : ℝ)) /
              (4 * (α : ℝ))) := by
  have hm : ∀ k, 2 ≤ (fun _ : ℕ ↦ 4) k := fun _ ↦ (by decide : 2 ≤ 4)
  let x : Vilenkin.Group (fun _ : ℕ ↦ 4) :=
    (3 : ℕ) • basisElem (fun _ : ℕ ↦ 4) 0 + basisElem (fun _ : ℕ ↦ 4) 1
  have hx0 : x 0 = (3 : ZMod 4) := by
    simp [x, basisElem_apply_of_ne _ (by decide : (0 : ℕ) ≠ 1)]
  have hx1 : x 1 = (1 : ZMod 4) := by
    simp [x, basisElem_apply_of_ne _ (by decide : (1 : ℕ) ≠ 0)]
  have hx_mem : x ∈ slicePiece (fun _ : ℕ ↦ 4) 3 0 3 1 1 0 := by
    rw [mem_slicePiece_iff]
    refine ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hx0, fun _ h0 h1 ↦ by omega, hx1,
      fun j h1 h3 ↦ ?_⟩
    obtain rfl : j = 2 := by omega
    simp [x, basisElem_apply_of_ne _ (by decide : (2 : ℕ) ≠ 0),
      basisElem_apply_of_ne _ (by decide : (2 : ℕ) ≠ 1)]
  have hx0_val : (x 0).val = 3 := by rw [hx0]; decide
  have hx0_ne : x 0 ≠ 0 := by rw [hx0]; decide
  have hsub : x - (x 0).val • basisElem (fun _ : ℕ ↦ 4) 0 ∈ zeroCylinder (fun _ : ℕ ↦ 4) 1 := by
    rw [mem_zeroCylinder_iff]
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [hx0_val]; simp [x, basisElem_apply_of_ne _ (by decide : (0 : ℕ) ≠ 1)]
  have hrad : rademacher (fun _ : ℕ ↦ 4) 0 x = -Complex.I := by
    rw [rademacher_def, hx0_val]
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
        (3 : ℕ) * ((Real.pi / 2 : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]; simp [pow_three]
  have hker : fejerMeanKernel (fun _ : ℕ ↦ 4) (radix (fun _ : ℕ ↦ 4) 1) x =
      (1 : ℂ) / (1 + Complex.I) := by
    rw [fejerMeanKernel_radix_of_mem_sub hm Nat.zero_lt_one (by simp) hx0_ne hsub,
      radix_zero, Nat.cast_one, hrad, sub_neg_eq_add]
  have hnorm_sq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hnorm_lt : ‖(1 + Complex.I : ℂ)‖ < 3 / 2 := by nlinarith [norm_nonneg (1 + Complex.I : ℂ)]
  have hnorm_pos : 0 < ‖(1 + Complex.I : ℂ)‖ := by nlinarith [norm_nonneg (1 + Complex.I : ℂ)]
  have hker_gt : (2 : ℝ) / 3 <
      ‖fejerMeanKernel (fun _ : ℕ ↦ 4) (radix (fun _ : ℕ ↦ 4) 1) x‖ := by
    rw [hker, norm_div, norm_one, div_lt_div_iff₀ (by norm_num) hnorm_pos]; linarith
  refine ⟨hm, isBounded_const 4, 3, 0, 3, 1, 1, 1, x, by decide, by decide, by decide, by decide,
    hx_mem, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro hle
    rw [radix_zero] at hle
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hden : 0 < 2 * Real.pi * ((3 : ℕ) : ℝ) := by positivity
    have h13 : (((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / (2 * Real.pi * ((3 : ℕ) : ℝ)) < 2 / 3 := by
      rw [div_lt_div_iff₀ hden (by norm_num)]; norm_num; linarith
    linarith
  · intro hle
    rw [radix_zero] at hle
    have h13 : (((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / (4 * ((3 : ℕ) : ℝ)) = 1 / 3 := by norm_num
    linarith

/-- Disproof of the universally quantified `2 * π * α` upper bound across bounded Vilenkin
groups. -/
theorem not_eq_6 :
    ¬ ∀ m : ℕ → ℕ, (∀ k, 2 ≤ m k) → IsBounded m →
      ∀ (N k α l β A : ℕ) (x₀ x : Vilenkin.Group m),
        k < l → l < N → 1 ≤ α → α < m k → 1 ≤ β → β < m l → k < A → A ≤ l →
        x ∈ slicePiece m N k α l β x₀ →
        ‖fejerMeanKernel m (radix m A) x‖ ≤
          ((m k : ℝ) * (radix m k : ℝ)) / (2 * Real.pi * (α : ℝ)) := by
  intro hall
  obtain ⟨hm, hbdd, N, k, α, l, β, A, x, hkl, hlN, hβ1, hβ, hx, hkA, hAl, hα1, hα, hnot⟩ :=
    not_eq_6_at_walsh
  exact hnot (hall _ hm hbdd N k α l β A 0 x hkl hlN hα1 hα hβ1 hβ hkA hAl hx)

/-- Sharp repaired Jordan bound on `‖K_{M_A}(x)‖` for `x ∈ slicePiece m N k α l β x₀`
with `k < A ≤ l` and `1 ≤ α < m k`:
`‖K_{M_A}(x)‖ = M_k / ‖1 - r_k(x)‖ ≤ (m_k * M_k) / (4 * min α (m_k - α)) ≤ (m_k * M_k) / 4`. -/
theorem eq_6_repaired {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {N k α l β A : ℕ}
    {x₀ x : Vilenkin.Group m} (hx : x ∈ slicePiece m N k α l β x₀) (hkA : k < A) (hAl : A ≤ l)
    (hα1 : 1 ≤ α) (hα : α < m k) :
    ‖fejerMeanKernel m (radix m A) x‖ = (radix m k : ℝ) / ‖1 - rademacher m k x‖ ∧
      (radix m k : ℝ) / ‖1 - rademacher m k x‖ ≤
        ((m k : ℝ) * (radix m k : ℝ)) / (4 * (min α (m k - α) : ℝ)) ∧
      ((m k : ℝ) * (radix m k : ℝ)) / (4 * (min α (m k - α) : ℝ)) ≤
        ((m k : ℝ) * (radix m k : ℝ)) / 4 := by
  have : NeZero (m k) := hm_neZero hm k
  rw [mem_slicePiece_iff] at hx
  have hval : (x k).val = α := by rw [hx.2.1, ZMod.val_natCast_of_lt hα]
  have hnt : x k ≠ 0 := by intro h0; rw [h0, ZMod.val_zero] at hval; omega
  have hsub : x - (x k).val • basisElem m k ∈ zeroCylinder m A := by
    rw [mem_zeroCylinder_iff]
    intro j hjA
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_of_ne m hjk.ne, smul_zero,
        sub_zero, hx.1 j hjk]
    · rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_self, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val, sub_self]
    · rw [Pi.sub_apply, Pi.smul_apply, basisElem_apply_of_ne m hkj.ne', smul_zero,
        sub_zero, hx.2.2.1 j hkj (hjA.trans_le hAl)]
  have heq : ‖fejerMeanKernel m (radix m A) x‖ =
      (radix m k : ℝ) / ‖1 - rademacher m k x‖ := by
    rw [fejerMeanKernel_radix_of_mem_sub hm hkA hx.1 hnt hsub, norm_div, Complex.norm_natCast]
  have hα_lt : (α : ℝ) + 1 ≤ (m k : ℝ) := by exact_mod_cast hα
  have hmin_ge1 : (1 : ℝ) ≤ (min α (m k - α) : ℝ) :=
    le_min (by exact_mod_cast hα1) (by linarith)
  have hm_posR : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm_pos hm k)
  have hden_pos : 0 < 4 * (min α (m k - α) : ℝ) / (m k : ℝ) := by positivity
  have hjordan : 4 * (min α (m k - α) : ℝ) / (m k : ℝ) ≤ ‖1 - rademacher m k x‖ := by
    simpa [hval] using norm_one_sub_rademacher_ge hm k x
  have hle1 : (radix m k : ℝ) / ‖1 - rademacher m k x‖ ≤
      ((m k : ℝ) * (radix m k : ℝ)) / (4 * (min α (m k - α) : ℝ)) := by
    calc (radix m k : ℝ) / ‖1 - rademacher m k x‖
        ≤ (radix m k : ℝ) / (4 * (min α (m k - α) : ℝ) / (m k : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hjordan
      _ = ((m k : ℝ) * (radix m k : ℝ)) / (4 * (min α (m k - α) : ℝ)) := by
          field_simp
  have hle2 : ((m k : ℝ) * (radix m k : ℝ)) / (4 * (min α (m k - α) : ℝ)) ≤
      ((m k : ℝ) * (radix m k : ℝ)) / 4 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  exact And.intro heq (And.intro hle1 hle2)

/-- Pointwise upper bound `‖K_{M_A}(x)‖ ≤ (m_k * M_k) / (4 * min α (m_k - α))` for
`x ∈ slicePiece m N k α l β x₀`, `k < A`, and `1 ≤ α < m k`. -/
theorem norm_fejerMeanKernel_radix_le_of_mem_slicePiece {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {N k α l β A : ℕ} {x₀ x : Vilenkin.Group m} (hx : x ∈ slicePiece m N k α l β x₀)
    (hkA : k < A) (hα1 : 1 ≤ α) (hα : α < m k) :
    ‖fejerMeanKernel m (radix m A) x‖ ≤
      ((m k : ℝ) * (radix m k : ℝ)) / (4 * (min α (m k - α) : ℝ)) := by
  have : NeZero (m k) := hm_neZero hm k
  rw [mem_slicePiece_iff] at hx
  have hval : (x k).val = α := by rw [hx.2.1, ZMod.val_natCast_of_lt hα]
  have hnt : x k ≠ 0 := by intro h0; rw [h0, ZMod.val_zero] at hval; omega
  simpa [hval] using norm_fejerMeanKernel_radix_le_of_notMem hm hkA hx.1 hnt

/-- Uniform upper bound `‖K_{M_A}(x)‖ ≤ (m_k * M_k) / 4` for
`x ∈ slicePiece m N k α l β x₀`, `k < A`, and `1 ≤ α < m k`. -/
theorem norm_fejerMeanKernel_radix_le_div_four_of_mem_slicePiece {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    {N k α l β A : ℕ} {x₀ x : Vilenkin.Group m} (hx : x ∈ slicePiece m N k α l β x₀)
    (hkA : k < A) (hα1 : 1 ≤ α) (hα : α < m k) :
    ‖fejerMeanKernel m (radix m A) x‖ ≤ ((m k : ℝ) * (radix m k : ℝ)) / 4 := by
  have hα_lt : (α : ℝ) + 1 ≤ (m k : ℝ) := by exact_mod_cast hα
  have hmin_ge1 : (1 : ℝ) ≤ (min α (m k - α) : ℝ) :=
    le_min (by exact_mod_cast hα1) (by linarith)
  exact (norm_fejerMeanKernel_radix_le_of_mem_slicePiece hm hx hkA hα1 hα).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))

end Papers.arxiv_1410_6416
