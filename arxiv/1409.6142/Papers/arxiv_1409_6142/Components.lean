module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ines Klimann, Matthieu Picantin, Dmytro
   Savchuk, "A connected 3-state reversible Mealy automaton cannot generate an infinite Burnside
   group", arXiv:1409.6142 (v1), https://arxiv.org/abs/1409.6142. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1409_6142.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.TFAE
public import TauCeti.SetTheory.Cardinal.Finite

/-!
# Powers of a Mealy Automaton, Connected Components, Connection Degree, and Finiteness Criteria

This module formalizes Section 3 of Klimann–Picantin–Savchuk (`arXiv:1409.6142v1`):

1. **Underlying graph and connected components**:
   `Mealy.underlyingGraph`, `Mealy.Component`, `Mealy.componentOf`, `Mealy.IsConnected`,
   transition invariance of component supports, strong connectivity of reversible finite Mealy
   automata, and identification of the connected components of `A^n` with the orbits of the dual
   automaton group `⟨𝔡(A)⟩` on `Q^n`.
2. **Prefix projections and connection degree `⋏(A)`**:
   Vector snoc/init/last operations `vecSnoc`, `vecInit`, `vecLast`, projection of reachability
   and connectedness from `A^(n+1)` to `A^n`, antitonicity of `(A.pow n).IsConnected`, the
   connection degree `Mealy.connectionDegree : ℕ∞`, and the equivalence of infinite connection
   degree with level-transitivity of `⟨𝔡(A)⟩`.
3. **Klimann fiber regularity and component splitting**:
   `Mealy.componentParent`, fiber bijections across prefixes in a reversible Mealy automaton,
   divisibility `Nat.card C.supp ∣ Nat.card D.supp`, the single-extension characterization of
   `Nat.card C.supp = Nat.card D.supp`, and component splitting `Mealy.SplitsUp`.
4. **Bounded component criteria for group and element finiteness**:
   `Mealy.finite_generatedGroup_iff_bounded_components` and `Mealy.isOfFinOrder_wordToTreeAut_tfae`
   (together with `wordPow`, `Mealy.wordComponent`, and `Mealy.wordComponentSize`).

## Source correspondence

* `arXiv:1409.6142v1`, Section 3: connection degree (Definition 5), Klimann fiber regularity
  (`#C ∣ #D`, splitting up), Proposition 6, and Proposition 7.

## Formalization notes

None. All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1409_6142

namespace Mealy

variable {Q X : Type*}

/-! ### 1. Underlying Graph, Connected Components, and Dual Group Orbits -/

/-- The undirected underlying graph of a Mealy automaton `A`, with an edge between distinct states
`x ≠ y` whenever some input letter `i : X` maps `x` to `y` or `y` to `x`. -/
def underlyingGraph (A : Mealy Q X) : SimpleGraph Q where
  Adj x y := x ≠ y ∧ ∃ i : X, A.δ i x = y ∨ A.δ i y = x
  symm := ⟨fun _ _ ⟨hne, i, h⟩ ↦ ⟨hne.symm, i, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem underlyingGraph_def (A : Mealy Q X) :
    A.underlyingGraph =
      { Adj := fun x y ↦ x ≠ y ∧ ∃ i : X, A.δ i x = y ∨ A.δ i y = x
        symm := ⟨fun _ _ ⟨hne, i, h⟩ ↦ ⟨hne.symm, i, h.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =] theorem underlyingGraph_adj (A : Mealy Q X) (x y : Q) :
    A.underlyingGraph.Adj x y ↔ x ≠ y ∧ ∃ i : X, A.δ i x = y ∨ A.δ i y = x := by rfl

theorem reachable_δ (A : Mealy Q X) (i : X) (x : Q) :
    A.underlyingGraph.Reachable x (A.δ i x) := by
  by_cases h : x = A.δ i x
  · rw [← h]
  · exact SimpleGraph.Adj.reachable ⟨h, i, Or.inl rfl⟩

theorem reachable_transitionWord (A : Mealy Q X) (x : Q) (s : List X) :
    A.underlyingGraph.Reachable x (A.transitionWord x s) := by
  induction s generalizing x with
  | nil => simp
  | cons i s ih => rw [transitionWord_cons]; exact (A.reachable_δ i x).trans (ih (A.δ i x))

/-- Connected components of the underlying graph of a Mealy automaton `A`. -/
abbrev Component (A : Mealy Q X) : Type _ := A.underlyingGraph.ConnectedComponent

/-- The connected component of `A` containing state `x : Q`. -/
def componentOf (A : Mealy Q X) (x : Q) : A.Component :=
  A.underlyingGraph.connectedComponentMk x

theorem componentOf_def (A : Mealy Q X) :
    A.componentOf = A.underlyingGraph.connectedComponentMk := by rfl

@[grind =] theorem componentOf_apply (A : Mealy Q X) (x : Q) :
    A.componentOf x = A.underlyingGraph.connectedComponentMk x := by rfl

@[simp, grind =] theorem componentOf_eq_iff (A : Mealy Q X) {x y : Q} :
    A.componentOf x = A.componentOf y ↔ A.underlyingGraph.Reachable x y := by
  rw [componentOf_apply, componentOf_apply, SimpleGraph.ConnectedComponent.eq]

@[grind =] theorem mem_supp_componentOf_iff (A : Mealy Q X) {x y : Q} :
    y ∈ (A.componentOf x).supp ↔ A.underlyingGraph.Reachable x y := by
  rw [componentOf_apply, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]

theorem self_mem_supp_componentOf (A : Mealy Q X) (x : Q) : x ∈ (A.componentOf x).supp :=
  A.mem_supp_componentOf_iff.mpr SimpleGraph.Reachable.rfl

theorem componentOf_eq_of_mem_supp (A : Mealy Q X) {C : A.Component} {x : Q} (hx : x ∈ C.supp) :
    A.componentOf x = C := by
  rwa [componentOf_apply, ← SimpleGraph.ConnectedComponent.mem_supp_iff]

theorem component_supp_nonempty (A : Mealy Q X) (C : A.Component) : C.supp.Nonempty :=
  C.nonempty_supp

theorem δ_mem_supp_of_mem_supp (A : Mealy Q X) {C : A.Component} {x : Q}
    (hx : x ∈ C.supp) (i : X) : A.δ i x ∈ C.supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
  exact hx ▸ SimpleGraph.ConnectedComponent.sound (A.reachable_δ i x).symm

theorem transitionWord_mem_supp_of_mem_supp (A : Mealy Q X) {C : A.Component} {x : Q}
    (hx : x ∈ C.supp) (s : List X) : A.transitionWord x s ∈ C.supp := by
  induction s generalizing x with
  | nil => simpa using hx
  | cons i s ih => rw [transitionWord_cons]; exact ih (A.δ_mem_supp_of_mem_supp hx i)

theorem mem_supp_iff_δ_mem_supp (A : Mealy Q X) {C : A.Component} (i : X) (x : Q) :
    x ∈ C.supp ↔ A.δ i x ∈ C.supp := by
  refine ⟨fun hx ↦ A.δ_mem_supp_of_mem_supp hx i, fun hδ ↦ ?_⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hδ ⊢
  exact hδ ▸ SimpleGraph.ConnectedComponent.sound (A.reachable_δ i x)

/-- A Mealy automaton is connected if its underlying graph is connected (nonempty and
preconnected). -/
def IsConnected (A : Mealy Q X) : Prop := A.underlyingGraph.Connected

theorem isConnected_def (A : Mealy Q X) : A.IsConnected = A.underlyingGraph.Connected := by rfl

@[grind =] theorem isConnected_iff (A : Mealy Q X) :
    A.IsConnected ↔ A.underlyingGraph.Connected := by rfl

theorem IsConnected.nonempty {A : Mealy Q X} (h : A.IsConnected) : Nonempty Q :=
  (A.isConnected_iff.mp h).nonempty

theorem IsConnected.reachable {A : Mealy Q X} (h : A.IsConnected) (x y : Q) :
    A.underlyingGraph.Reachable x y := (A.isConnected_iff.mp h) x y

@[simp] theorem isConnected_pow_zero (A : Mealy Q X) : (A.pow 0).IsConnected := by
  rw [isConnected_iff]
  have _ : Nonempty (List.Vector Q 0) := ⟨List.Vector.nil⟩
  have _ : Subsingleton (List.Vector Q 0) := ⟨List.Vector.eq_of_length_zero rfl⟩
  exact SimpleGraph.Connected.of_subsingleton

private def powOneGraphIso (A : Mealy Q X) :
    A.underlyingGraph ≃g (A.pow 1).underlyingGraph where
  toEquiv := List.Vector.singletonEquiv
  map_rel_iff' {x y} := by
    simp only [underlyingGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    have hδ : ∀ z : Q, (A.pow 1).δ i (List.Vector.singletonEquiv z) =
        List.Vector.singletonEquiv (A.δ i z) := fun z ↦ List.Vector.eq _ _ (by
      rw [toList_pow_δ, List.Vector.toList_singletonEquiv, List.Vector.toList_singletonEquiv]
      simp)
    rw [hδ x, hδ y, List.Vector.singletonEquiv.injective.eq_iff,
      List.Vector.singletonEquiv.injective.eq_iff]

@[simp, grind =] theorem isConnected_pow_one_iff (A : Mealy Q X) :
    (A.pow 1).IsConnected ↔ A.IsConnected := by
  rw [isConnected_iff, isConnected_iff]; exact (powOneGraphIso A).connected_iff.symm

/-- For a reversible Mealy automaton `A`, two words `u, v : Q^n` lie in the same connected
component of `A^n` if and only if `v` lies in the `⟨𝔡(A)⟩`-orbit of `u` at level `n`. -/
theorem IsReversible.pow_reachable_iff_mem_orbit_dual {A : Mealy Q X} (hRev : A.IsReversible)
    (n : ℕ) (u v : List.Vector Q n) :
    (A.pow n).underlyingGraph.Reachable u v ↔
      ∃ g ∈ A.dual.generatedGroup hRev.dual_isInvertible, TreeAut.levelHom n g u = v := by
  let G := A.dual.generatedGroup hRev.dual_isInvertible
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨1, G.one_mem, by simp⟩
    | @tail w z _ hadj ih =>
      obtain ⟨g, hg, rfl⟩ := ih
      obtain ⟨_, i, hstep | hstep⟩ := hadj
      · refine ⟨A.dual.stateToTreeAut hRev.dual_isInvertible i * g,
          G.mul_mem (A.dual.stateToTreeAut_mem_generatedGroup _ i) hg, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, ← A.pow_δ_eq_levelHom_dual hRev n i, hstep]
      · refine ⟨(A.dual.stateToTreeAut hRev.dual_isInvertible i)⁻¹ * g,
          G.mul_mem (G.inv_mem (A.dual.stateToTreeAut_mem_generatedGroup _ i)) hg, ?_⟩
        rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq,
          ← A.pow_δ_eq_levelHom_dual hRev n i, hstep]
  · rintro ⟨g, hg, rfl⟩
    let H : Subgroup (TreeAut Q) :=
      { carrier := {h | ∀ w : List.Vector Q n,
          (A.pow n).underlyingGraph.Reachable w (TreeAut.levelHom n h w)}
        one_mem' := fun w ↦ by simp
        mul_mem' := fun hh₁ hh₂ w ↦ by
          rw [map_mul, Equiv.Perm.mul_apply]; exact (hh₂ w).trans (hh₁ _)
        inv_mem' := fun {h₁} hh₁ w ↦ by
          have h := hh₁ ((TreeAut.levelHom n h₁)⁻¹ w)
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
          simpa [map_inv] using h.symm }
    have hle : G ≤ H := by
      dsimp only [G]
      rw [A.dual.generatedGroup_eq_closure hRev.dual_isInvertible, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩ w
      exact (A.pow_δ_eq_levelHom_dual hRev n i w) ▸ (A.pow n).reachable_δ i w
    exact hle hg u

theorem IsReversible.reachable_iff_mem_orbit_dual {A : Mealy Q X} (hRev : A.IsReversible)
    (x y : Q) :
    A.underlyingGraph.Reachable x y ↔
      ∃ g ∈ A.dual.generatedGroup hRev.dual_isInvertible, g.firstLevelPerm x = y := by
  rw [← (powOneGraphIso A).reachable_iff, hRev.pow_reachable_iff_mem_orbit_dual 1]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ ⟨fun hg ↦ ?_, fun hg ↦ List.Vector.eq _ _ ?_⟩
  · have hl := congrArg List.Vector.toList hg
    dsimp only [powOneGraphIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk] at hl
    rwa [TreeAut.levelHom_toList, List.Vector.toList_singletonEquiv,
      List.Vector.toList_singletonEquiv, TreeAut.apply_singleton, List.singleton_inj] at hl
  · dsimp only [powOneGraphIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [TreeAut.levelHom_toList, List.Vector.toList_singletonEquiv,
      List.Vector.toList_singletonEquiv, TreeAut.apply_singleton, hg]

/-- Strong connectivity of components: in a reversible Mealy automaton over a finite stateset `Q`,
undirected reachability coincides with directed multi-letter reachability via `transitionWord`. -/
theorem IsReversible.reachable_iff_exists_transitionWord [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (x y : Q) :
    A.underlyingGraph.Reachable x y ↔ ∃ s : List X, A.transitionWord x s = y := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ A.reachable_transitionWord x s⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @tail w z _ hadj ih =>
    obtain ⟨s, rfl⟩ := ih
    obtain ⟨_, i, hstep | hstep⟩ := hadj
    · exact ⟨s ++ [i], by simp [hstep]⟩
    · let σ : Equiv.Perm Q := Equiv.ofBijective (A.δ i) (A.isReversible_iff.mp hRev i)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
        (Nat.succ_le_of_lt (isOfFinOrder_of_finite σ).orderOf_pos)
      have hpow : (σ ^ m) (σ z) = z := by
        have h1 : (σ ^ (1 + m)) z = z := by rw [← hm, pow_orderOf_eq_one, Equiv.Perm.one_apply]
        rwa [add_comm 1 m, pow_succ, Equiv.Perm.mul_apply] at h1
      have hiter : ∀ (k : ℕ) (q : Q), A.transitionWord q (List.replicate k i) = (σ ^ k) q :=
        fun k ↦ by
          induction k with
          | zero => intro q; simp
          | succ k ihk =>
            intro q
            rw [List.replicate_succ, transitionWord_cons, ihk,
              ← Equiv.ofBijective_apply (A.δ i) (A.isReversible_iff.mp hRev i) q,
              ← Equiv.Perm.mul_apply, ← pow_succ]
      have hσz : σ z = A.transitionWord x s :=
        (Equiv.ofBijective_apply (A.δ i) (A.isReversible_iff.mp hRev i) z).trans hstep
      refine ⟨s ++ List.replicate m i, ?_⟩
      rw [transitionWord_append, hiter, ← hσz, hpow]

theorem IsReversible.pow_reachable_iff_exists_dual_prodWord [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) (n : ℕ) (u v : List.Vector Q n) :
    (A.pow n).underlyingGraph.Reachable u v ↔
      ∃ s : List X, A.dual.prodWord s u.toList = v.toList := by
  rw [(hRev.pow n).reachable_iff_exists_transitionWord u v]
  exact exists_congr fun s ↦ ⟨fun hs ↦ (A.toList_pow_transitionWord n u s).symm.trans
      (congrArg List.Vector.toList hs),
    fun hs ↦ List.Vector.eq _ _ ((A.toList_pow_transitionWord n u s).trans hs)⟩

/-! ### 2. Prefix Projection, Antitonicity of Connectedness, and Connection Degree `⋏(A)` -/

/-- Append a single state `x : Q` to the end of `u : List.Vector Q n`. -/
def vecSnoc {Q : Type*} {n : ℕ} (u : List.Vector Q n) (x : Q) : List.Vector Q (n + 1) :=
  ⟨u.toList ++ [x], by simp [u.toList_length]⟩

theorem vecSnoc_def {Q : Type*} {n : ℕ} (u : List.Vector Q n) (x : Q) :
    vecSnoc u x = ⟨u.toList ++ [x], by simp [u.toList_length]⟩ := by rfl

@[simp, grind =] theorem toList_vecSnoc {Q : Type*} {n : ℕ} (u : List.Vector Q n) (x : Q) :
    (vecSnoc u x).toList = u.toList ++ [x] := by rfl

/-- Drop the last entry of `w : List.Vector Q (n + 1)` to obtain its length-`n` prefix. -/
def vecInit {Q : Type*} {n : ℕ} (w : List.Vector Q (n + 1)) : List.Vector Q n :=
  ⟨w.toList.take n, by simp [w.toList_length]⟩

theorem vecInit_def {Q : Type*} {n : ℕ} (w : List.Vector Q (n + 1)) :
    vecInit w = ⟨w.toList.take n, by simp [w.toList_length]⟩ := by rfl

@[simp, grind =] theorem toList_vecInit {Q : Type*} {n : ℕ} (w : List.Vector Q (n + 1)) :
    (vecInit w).toList = w.toList.take n := by rfl

theorem toList_ne_nil_of_succ {Q : Type*} {n : ℕ} (w : List.Vector Q (n + 1)) :
    w.toList ≠ [] := fun h ↦ by simpa [h] using w.toList_length

/-- The last entry of `w : List.Vector Q (n + 1)`. -/
def vecLast {Q : Type*} {n : ℕ} (w : List.Vector Q (n + 1)) : Q :=
  w.toList.getLast (toList_ne_nil_of_succ w)

theorem vecLast_def {Q : Type*} {n : ℕ} (w : List.Vector Q (n + 1)) :
    vecLast w = w.toList.getLast (toList_ne_nil_of_succ w) := by rfl

@[grind =] theorem vecLast_apply {Q : Type*} {n : ℕ} (w : List.Vector Q (n + 1)) :
    vecLast w = w.toList.getLast (toList_ne_nil_of_succ w) := by rfl

@[simp, grind =] theorem vecInit_vecSnoc {Q : Type*} {n : ℕ} (u : List.Vector Q n) (x : Q) :
    vecInit (vecSnoc u x) = u := List.Vector.eq _ _ (by simp [u.toList_length])

@[simp, grind =] theorem vecLast_vecSnoc {Q : Type*} {n : ℕ} (u : List.Vector Q n) (x : Q) :
    vecLast (vecSnoc u x) = x := by rw [vecLast_apply]; simp

@[simp, grind =] theorem vecSnoc_vecInit_vecLast {Q : Type*} {n : ℕ}
    (w : List.Vector Q (n + 1)) : vecSnoc (vecInit w) (vecLast w) = w := by
  apply List.Vector.eq
  have hdrop : w.toList.take n = w.toList.dropLast := by
    rw [List.dropLast_eq_take, w.toList_length]; rfl
  rw [toList_vecSnoc, toList_vecInit, hdrop, vecLast_def,
    List.dropLast_append_getLast (toList_ne_nil_of_succ w)]

@[simp, grind =] theorem vecSnoc_inj {Q : Type*} {n : ℕ} {u₁ u₂ : List.Vector Q n} {x₁ x₂ : Q} :
    vecSnoc u₁ x₁ = vecSnoc u₂ x₂ ↔ u₁ = u₂ ∧ x₁ = x₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg vecInit h, by simpa using congrArg vecLast h⟩,
    fun ⟨hu, hx⟩ ↦ by rw [hu, hx]⟩

@[simp, grind =] theorem pow_succ_δ_vecSnoc (A : Mealy Q X) (n : ℕ) (i : X)
    (u : List.Vector Q n) (x : Q) :
    (A.pow (n + 1)).δ i (vecSnoc u x) =
      vecSnoc ((A.pow n).δ i u) (A.δ (A.rhoWord u.toList i) x) := by
  apply List.Vector.eq
  rw [toList_pow_δ, toList_vecSnoc, toList_vecSnoc, toList_pow_δ]
  simpa [prodWord_singleton, prodWord_cons_letter] using
    A.dual_prodWord_concat_state [i] u.toList x

@[simp, grind =] theorem vecInit_pow_succ_δ (A : Mealy Q X) (n : ℕ) (i : X)
    (w : List.Vector Q (n + 1)) :
    vecInit ((A.pow (n + 1)).δ i w) = (A.pow n).δ i (vecInit w) := by
  conv_lhs => rw [← vecSnoc_vecInit_vecLast w]
  rw [pow_succ_δ_vecSnoc, vecInit_vecSnoc]

theorem pow_reachable_vecInit (A : Mealy Q X) {n : ℕ} {w₁ w₂ : List.Vector Q (n + 1)}
    (h : (A.pow (n + 1)).underlyingGraph.Reachable w₁ w₂) :
    (A.pow n).underlyingGraph.Reachable (vecInit w₁) (vecInit w₂) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail u v _ hadj ih =>
    refine ih.trans ?_
    obtain ⟨_, i, hstep | hstep⟩ := hadj
    · rw [← hstep, A.vecInit_pow_succ_δ]; exact (A.pow n).reachable_δ i (vecInit u)
    · rw [← hstep, A.vecInit_pow_succ_δ]; exact ((A.pow n).reachable_δ i (vecInit v)).symm

theorem pow_isConnected_of_succ (A : Mealy Q X) {n : ℕ}
    (h : (A.pow (n + 1)).IsConnected) : (A.pow n).IsConnected := by
  obtain ⟨w₀⟩ := h.nonempty
  rw [isConnected_iff, SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨vecInit w₀⟩⟩
  simpa using A.pow_reachable_vecInit (h.reachable (vecSnoc u (vecLast w₀))
    (vecSnoc v (vecLast w₀)))

theorem pow_isConnected_of_le (A : Mealy Q X) {m n : ℕ} (hmn : m ≤ n)
    (hn : (A.pow n).IsConnected) : (A.pow m).IsConnected := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction k with
  | zero => simpa using hn
  | succ k ih => exact ih (A.pow_isConnected_of_succ hn)

/-- The connection degree `⋏(A) : ℕ∞` of a Mealy automaton `A`, defined as the supremum of all
`n : ℕ` for which `A^n` is connected (`0` if `A` is disconnected, `⊤` if all `A^n` are
connected). -/
noncomputable def connectionDegree (A : Mealy Q X) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' { n : ℕ | (A.pow n).IsConnected })

theorem connectionDegree_def (A : Mealy Q X) :
    A.connectionDegree = sSup ((Nat.cast : ℕ → ℕ∞) '' { n : ℕ | (A.pow n).IsConnected }) := by rfl

@[simp, grind =] theorem le_connectionDegree_iff (A : Mealy Q X) {n : ℕ} :
    (n : ℕ∞) ≤ A.connectionDegree ↔ (A.pow n).IsConnected := by
  rw [connectionDegree_def]
  refine ⟨fun h ↦ ?_, fun h ↦ le_sSup ⟨n, h, rfl⟩⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact A.isConnected_pow_zero
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hlt : (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self m)
    obtain ⟨_, ⟨k, hk, rfl⟩, hmk⟩ := lt_sSup_iff.mp (lt_of_lt_of_le hlt h)
    exact A.pow_isConnected_of_le (Nat.succ_le_of_lt (Nat.cast_lt.mp hmk)) hk

@[simp, grind =] theorem lt_connectionDegree_iff (A : Mealy Q X) {n : ℕ} :
    (n : ℕ∞) < A.connectionDegree ↔ (A.pow (n + 1)).IsConnected := by
  rw [← A.le_connectionDegree_iff, Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (by simp)]

@[simp, grind =] theorem connectionDegree_eq_zero_iff (A : Mealy Q X) :
    A.connectionDegree = 0 ↔ ¬ A.IsConnected := by
  rw [← nonpos_iff_eq_zero, ← not_lt, Nat.cast_zero.symm, A.lt_connectionDegree_iff,
    zero_add, A.isConnected_pow_one_iff]

@[simp, grind =] theorem connectionDegree_eq_top_iff (A : Mealy Q X) :
    A.connectionDegree = ⊤ ↔ ∀ n : ℕ, (A.pow n).IsConnected := by
  refine ⟨fun h n ↦ A.le_connectionDegree_iff.mp (h ▸ le_top), fun h ↦ ?_⟩
  rw [eq_top_iff, ← ENat.forall_natCast_le_iff_le]
  exact fun n _ ↦ A.le_connectionDegree_iff.mpr (h n)

@[simp, grind =] theorem connectionDegree_eq_coe_iff (A : Mealy Q X) {n : ℕ} :
    A.connectionDegree = (n : ℕ∞) ↔
      (A.pow n).IsConnected ∧ ¬ (A.pow (n + 1)).IsConnected := by
  rw [le_antisymm_iff, A.le_connectionDegree_iff, ← not_lt, A.lt_connectionDegree_iff, and_comm]

/-- A reversible Mealy automaton over a nonempty stateset `Q` has infinite connection degree if and
only if its dual group `⟨𝔡(A)⟩` acts level-transitively on the rooted tree `Q*`. -/
theorem IsReversible.connectionDegree_eq_top_iff_levelTransitive [Nonempty Q] {A : Mealy Q X}
    (hRev : A.IsReversible) :
    A.connectionDegree = ⊤ ↔
      ∀ (n : ℕ) (u v : List.Vector Q n),
        ∃ g ∈ A.dual.generatedGroup hRev.dual_isInvertible, TreeAut.levelHom n g u = v := by
  rw [A.connectionDegree_eq_top_iff]
  refine forall_congr' fun n ↦ ?_
  have hne : Nonempty (List.Vector Q n) := ⟨List.Vector.replicate n (Classical.arbitrary Q)⟩
  rw [isConnected_iff, SimpleGraph.connected_iff, and_iff_left hne]
  exact forall₂_congr fun u v ↦ hRev.pow_reachable_iff_mem_orbit_dual n u v

/-! ### 3. Klimann Fiber Regularity, `#C ∣ #D`, and `SplitsUp` -/

/-- The parent connected component in `A^n` of a connected component `D` in `A^(n+1)`, induced by
prefix truncation `vecInit : Q^(n+1) → Q^n`. -/
def componentParent (A : Mealy Q X) {n : ℕ} (D : (A.pow (n + 1)).Component) :
    (A.pow n).Component :=
  SimpleGraph.ConnectedComponent.lift (fun w ↦ (A.pow n).componentOf (vecInit w))
    (fun _ _ p _ ↦ (A.pow n).componentOf_eq_iff.mpr (A.pow_reachable_vecInit p.reachable)) D

theorem componentParent_def (A : Mealy Q X) {n : ℕ} :
    A.componentParent (n := n) =
      SimpleGraph.ConnectedComponent.lift (fun w ↦ (A.pow n).componentOf (vecInit w))
        (fun _ _ p _ ↦ (A.pow n).componentOf_eq_iff.mpr (A.pow_reachable_vecInit p.reachable)) :=
  by rfl

@[simp, grind =] theorem componentParent_componentOf (A : Mealy Q X) {n : ℕ}
    (w : List.Vector Q (n + 1)) :
    A.componentParent ((A.pow (n + 1)).componentOf w) = (A.pow n).componentOf (vecInit w) := by
  rw [componentParent_def, componentOf_apply, SimpleGraph.ConnectedComponent.lift_mk]

theorem vecInit_mem_supp_componentParent (A : Mealy Q X) {n : ℕ}
    {D : (A.pow (n + 1)).Component} {w : List.Vector Q (n + 1)} (hw : w ∈ D.supp) :
    vecInit w ∈ (A.componentParent D).supp := by
  rw [← (A.pow (n + 1)).componentOf_eq_of_mem_supp hw, componentParent_componentOf]
  exact (A.pow n).self_mem_supp_componentOf (vecInit w)

theorem componentParent_eq_of_vecSnoc_mem_supp (A : Mealy Q X) {n : ℕ}
    {C : (A.pow n).Component} {D : (A.pow (n + 1)).Component} {u : List.Vector Q n} {x : Q}
    (hu : u ∈ C.supp) (hux : vecSnoc u x ∈ D.supp) :
    A.componentParent D = C := by
  rw [← (A.pow (n + 1)).componentOf_eq_of_mem_supp hux, componentParent_componentOf,
    vecInit_vecSnoc, (A.pow n).componentOf_eq_of_mem_supp hu]

private theorem levelHom_vecSnoc {Q : Type*} {n : ℕ} (g : TreeAut Q) (u : List.Vector Q n)
    (x : Q) :
    TreeAut.levelHom (n + 1) g (vecSnoc u x) =
      vecSnoc (TreeAut.levelHom n g u) ((g.restrict u.toList).firstLevelPerm x) :=
  List.Vector.eq _ _ (by
    rw [TreeAut.levelHom_toList, toList_vecSnoc, toList_vecSnoc, TreeAut.levelHom_toList,
      TreeAut.apply_append, TreeAut.apply_singleton])

/-- Klimann fiber bijection: for a reversible Mealy automaton `A`, any two states `u, v` in the
same component of `A^n` have equinumerous extension fibers inside any component `D` of `A^(n+1)`. -/
noncomputable def IsReversible.componentFiberEquiv {A : Mealy Q X} (hRev : A.IsReversible)
    {n : ℕ} (D : (A.pow (n + 1)).Component) {u v : List.Vector Q n}
    (huv : (A.pow n).underlyingGraph.Reachable u v) :
    {x : Q | vecSnoc u x ∈ D.supp} ≃ {x : Q | vecSnoc v x ∈ D.supp} := by
  let hex := (hRev.pow_reachable_iff_mem_orbit_dual n u v).mp huv
  let g : TreeAut Q := Classical.choose hex
  let σ : Equiv.Perm Q := (g.restrict u.toList).firstLevelPerm
  have hmap : ∀ x : Q, vecSnoc u x ∈ D.supp ↔ vecSnoc v (σ x) ∈ D.supp := fun x ↦ by
    have hreach : (A.pow (n + 1)).underlyingGraph.Reachable (vecSnoc u x) (vecSnoc v (σ x)) :=
      (hRev.pow_reachable_iff_mem_orbit_dual (n + 1) _ _).mpr ⟨g, (Classical.choose_spec hex).1,
        by rw [levelHom_vecSnoc, (Classical.choose_spec hex).2]⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact ⟨fun hx ↦ hx ▸ (SimpleGraph.ConnectedComponent.sound hreach).symm,
      fun hx ↦ hx ▸ SimpleGraph.ConnectedComponent.sound hreach⟩
  exact
    { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, (hmap x).mp hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨σ.symm y, (hmap (σ.symm y)).mpr (by simpa using hy)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (σ.apply_symm_apply y) }

theorem IsReversible.exists_vecSnoc_mem_supp {A : Mealy Q X} (hRev : A.IsReversible)
    {n : ℕ} {C : (A.pow n).Component} {D : (A.pow (n + 1)).Component}
    (hCD : A.componentParent D = C) {v : List.Vector Q n} (hv : v ∈ C.supp) :
    ∃ x : Q, vecSnoc v x ∈ D.supp := by
  obtain ⟨w, hw⟩ := (A.pow (n + 1)).component_supp_nonempty D
  have huv : (A.pow n).underlyingGraph.Reachable (vecInit w) v := by
    rw [← (A.pow n).componentOf_eq_iff,
      (A.pow n).componentOf_eq_of_mem_supp (hCD ▸ A.vecInit_mem_supp_componentParent hw),
      (A.pow n).componentOf_eq_of_mem_supp hv]
  let y := hRev.componentFiberEquiv D huv ⟨vecLast w, by
    change vecSnoc (vecInit w) (vecLast w) ∈ D.supp
    rwa [vecSnoc_vecInit_vecLast]⟩
  exact ⟨y.1, y.2⟩

/-- Decomposition of `D.supp` as a sigma type of extension fibers over `(A.componentParent D).supp`.
-/
def componentSuppEquivSigmaFiber (A : Mealy Q X) {n : ℕ} {C : (A.pow n).Component}
    {D : (A.pow (n + 1)).Component} (hCD : A.componentParent D = C) :
    D.supp ≃ Σ v : C.supp, {x : Q | vecSnoc v.1 x ∈ D.supp} where
  toFun w := ⟨⟨vecInit w.1, hCD ▸ A.vecInit_mem_supp_componentParent w.2⟩,
    ⟨vecLast w.1, by
      change vecSnoc (vecInit w.1) (vecLast w.1) ∈ D.supp
      rw [vecSnoc_vecInit_vecLast]; exact w.2⟩⟩
  invFun p := ⟨vecSnoc p.1.1 p.2.1, p.2.2⟩
  left_inv w := Subtype.ext (vecSnoc_vecInit_vecLast w.1)
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp

theorem IsReversible.natCard_supp_eq_mul_fiber {A : Mealy Q X} (hRev : A.IsReversible)
    {n : ℕ} {C : (A.pow n).Component} {D : (A.pow (n + 1)).Component}
    (hCD : A.componentParent D = C) {u : List.Vector Q n} (hu : u ∈ C.supp) :
    Nat.card D.supp = Nat.card C.supp * Nat.card {x : Q | vecSnoc u x ∈ D.supp} := by
  rw [Nat.card_congr (A.componentSuppEquivSigmaFiber hCD)]
  have hcard : ∀ v : C.supp,
      Nat.card {x : Q | vecSnoc v.1 x ∈ D.supp} = Nat.card {x : Q | vecSnoc u x ∈ D.supp} :=
    fun ⟨v, hv⟩ ↦ Nat.card_congr (hRev.componentFiberEquiv D (by
      rw [← (A.pow n).componentOf_eq_iff, (A.pow n).componentOf_eq_of_mem_supp hv,
        (A.pow n).componentOf_eq_of_mem_supp hu]))
  rw [Nat.card_sigma_of_forall_card_eq hcard, mul_comm]

theorem IsReversible.natCard_supp_dvd_of_componentParent {A : Mealy Q X}
    (hRev : A.IsReversible) {n : ℕ} {C : (A.pow n).Component} {D : (A.pow (n + 1)).Component}
    (hCD : A.componentParent D = C) :
    Nat.card C.supp ∣ Nat.card D.supp :=
  let ⟨_, hu⟩ := (A.pow n).component_supp_nonempty C
  ⟨_, hRev.natCard_supp_eq_mul_fiber hCD hu⟩

theorem IsReversible.one_le_natCard_fiber [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    {n : ℕ} {C : (A.pow n).Component} {D : (A.pow (n + 1)).Component}
    (hCD : A.componentParent D = C) {u : List.Vector Q n} (hu : u ∈ C.supp) :
    1 ≤ Nat.card {x : Q | vecSnoc u x ∈ D.supp} := by
  obtain ⟨x, hx⟩ := hRev.exists_vecSnoc_mem_supp hCD hu
  have _ : Nonempty {x : Q | vecSnoc u x ∈ D.supp} := ⟨⟨x, hx⟩⟩
  exact Nat.succ_le_of_lt Nat.card_pos

theorem IsReversible.natCard_fiber_le_card [Finite Q] {A : Mealy Q X}
    {n : ℕ} (D : (A.pow (n + 1)).Component) (u : List.Vector Q n) :
    Nat.card {x : Q | vecSnoc u x ∈ D.supp} ≤ Nat.card Q :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem IsReversible.one_le_div_natCard_supp [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    {n : ℕ} {C : (A.pow n).Component} {D : (A.pow (n + 1)).Component}
    (hCD : A.componentParent D = C) :
    1 ≤ Nat.card D.supp / Nat.card C.supp := by
  obtain ⟨u, hu⟩ := (A.pow n).component_supp_nonempty C
  have _ : Nonempty C.supp := ⟨⟨u, hu⟩⟩
  have _ : Finite (List.Vector Q n) := Finite.of_equiv _ (Equiv.vectorEquivFin Q n).symm
  rw [hRev.natCard_supp_eq_mul_fiber hCD hu, Nat.mul_div_cancel_left _ Nat.card_pos]
  exact hRev.one_le_natCard_fiber hCD hu

theorem IsReversible.natCard_supp_le_mul_card [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    {n : ℕ} {C : (A.pow n).Component} {D : (A.pow (n + 1)).Component}
    (hCD : A.componentParent D = C) :
    Nat.card D.supp ≤ Nat.card C.supp * Nat.card Q := by
  obtain ⟨u, hu⟩ := (A.pow n).component_supp_nonempty C
  rw [hRev.natCard_supp_eq_mul_fiber hCD hu]
  exact Nat.mul_le_mul_left _ (IsReversible.natCard_fiber_le_card D u)

theorem IsReversible.natCard_supp_eq_iff_subsingleton_fiber [Finite Q] {A : Mealy Q X}
    (hRev : A.IsReversible) {n : ℕ} {C : (A.pow n).Component} {D : (A.pow (n + 1)).Component}
    (hCD : A.componentParent D = C) {u : List.Vector Q n} (hu : u ∈ C.supp) :
    Nat.card C.supp = Nat.card D.supp ↔
      ∀ x y : Q, vecSnoc u x ∈ D.supp → vecSnoc u y ∈ D.supp → x = y := by
  have _ : Nonempty C.supp := ⟨⟨u, hu⟩⟩
  have _ : Finite (List.Vector Q n) := Finite.of_equiv _ (Equiv.vectorEquivFin Q n).symm
  have hCpos : 0 < Nat.card C.supp := Nat.card_pos
  obtain ⟨x₀, hx₀⟩ := hRev.exists_vecSnoc_mem_supp hCD hu
  have _ : Nonempty {x : Q | vecSnoc u x ∈ D.supp} := ⟨⟨x₀, hx₀⟩⟩
  rw [hRev.natCard_supp_eq_mul_fiber hCD hu]
  have hmul : Nat.card C.supp = Nat.card C.supp * Nat.card {x : Q | vecSnoc u x ∈ D.supp} ↔
      Nat.card {x : Q | vecSnoc u x ∈ D.supp} = 1 :=
    ⟨fun h ↦ Nat.mul_left_cancel hCpos (by omega), fun h ↦ by rw [h, mul_one]⟩
  rw [hmul, Nat.card_eq_one_iff_unique]
  exact ⟨fun ⟨hsub, _⟩ x y hx hy ↦
      congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨x, hx⟩ ⟨y, hy⟩),
    fun h ↦ ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (h x y hx hy)⟩, inferInstance⟩⟩

/-- A connected component `C` of `A^n` *splits up* if at least two distinct connected components
of `A^(n+1)` project to `C` under `componentParent`. -/
def SplitsUp (A : Mealy Q X) {n : ℕ} (C : (A.pow n).Component) : Prop :=
  ∃ D₁ D₂ : (A.pow (n + 1)).Component,
    A.componentParent D₁ = C ∧ A.componentParent D₂ = C ∧ D₁ ≠ D₂

theorem splitsUp_def (A : Mealy Q X) {n : ℕ} (C : (A.pow n).Component) :
    A.SplitsUp C = ∃ D₁ D₂ : (A.pow (n + 1)).Component,
      A.componentParent D₁ = C ∧ A.componentParent D₂ = C ∧ D₁ ≠ D₂ := by rfl

@[grind =] theorem splitsUp_iff (A : Mealy Q X) {n : ℕ} (C : (A.pow n).Component) :
    A.SplitsUp C ↔ ∃ D₁ D₂ : (A.pow (n + 1)).Component,
      A.componentParent D₁ = C ∧ A.componentParent D₂ = C ∧ D₁ ≠ D₂ := by rfl

theorem not_splitsUp_iff_existsUnique_child [Nonempty Q] (A : Mealy Q X) {n : ℕ}
    (C : (A.pow n).Component) :
    ¬ A.SplitsUp C ↔ ∃! D : (A.pow (n + 1)).Component, A.componentParent D = C := by
  rw [splitsUp_iff]
  obtain ⟨u, hu⟩ := (A.pow n).component_supp_nonempty C
  let D₀ := (A.pow (n + 1)).componentOf (vecSnoc u (Classical.arbitrary Q))
  have hD₀ : A.componentParent D₀ = C := by
    dsimp only [D₀]
    rw [componentParent_componentOf, vecInit_vecSnoc, (A.pow n).componentOf_eq_of_mem_supp hu]
  exact ⟨fun hns ↦ ⟨D₀, hD₀, fun D hD ↦ by_contra fun hne ↦ hns ⟨D, D₀, hD, hD₀, hne⟩⟩,
    fun ⟨_, _, huniq⟩ ⟨D₁, D₂, h₁, h₂, hne⟩ ↦ hne ((huniq D₁ h₁).trans (huniq D₂ h₂).symm)⟩

theorem IsReversible.not_splitsUp_iff_exists_child_natCard_eq_mul [Nonempty Q] [Finite Q]
    {A : Mealy Q X} (hRev : A.IsReversible) {n : ℕ} (C : (A.pow n).Component) :
    ¬ A.SplitsUp C ↔
      ∃ D : (A.pow (n + 1)).Component,
        A.componentParent D = C ∧ Nat.card D.supp = Nat.card C.supp * Nat.card Q := by
  rw [A.not_splitsUp_iff_existsUnique_child C]
  obtain ⟨u, hu⟩ := (A.pow n).component_supp_nonempty C
  have _ : Nonempty C.supp := ⟨⟨u, hu⟩⟩
  have _ : Finite (List.Vector Q n) := Finite.of_equiv _ (Equiv.vectorEquivFin Q n).symm
  have hCpos : 0 < Nat.card C.supp := Nat.card_pos
  constructor
  · rintro ⟨D, hD, huniq⟩
    refine ⟨D, hD, ?_⟩
    rw [hRev.natCard_supp_eq_mul_fiber hD hu]
    have hall : ∀ x : Q, vecSnoc u x ∈ D.supp := fun x ↦ by
      have heq : (A.pow (n + 1)).componentOf (vecSnoc u x) = D := huniq _ (by
        dsimp only
        rw [componentParent_componentOf, vecInit_vecSnoc, (A.pow n).componentOf_eq_of_mem_supp hu])
      exact heq ▸ (A.pow (n + 1)).self_mem_supp_componentOf (vecSnoc u x)
    exact congrArg (Nat.card C.supp * ·) (Nat.card_congr
      ⟨Subtype.val, fun x ↦ ⟨x, hall x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩)
  · rintro ⟨D, hD, hcard⟩
    have hfib_card : Nat.card {x : Q | vecSnoc u x ∈ D.supp} = Nat.card Q :=
      Nat.mul_left_cancel hCpos ((hRev.natCard_supp_eq_mul_fiber hD hu).symm.trans hcard)
    have hall : ∀ x : Q, vecSnoc u x ∈ D.supp := by
      classical
      let _ : Fintype Q := Fintype.ofFinite Q
      let S : Finset Q := Finset.univ.filter fun x ↦ vecSnoc u x ∈ D.supp
      let eS : {x : Q // x ∈ S} ≃ {x : Q | vecSnoc u x ∈ D.supp} :=
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hScard : S.card = Fintype.card Q := by
        rw [← Nat.card_eq_finsetCard, Nat.card_congr eS, hfib_card, Nat.card_eq_fintype_card]
      intro x
      have hxS : x ∈ S := Finset.eq_univ_of_card S hScard ▸ Finset.mem_univ x
      exact (Finset.mem_filter.mp hxS).2
    refine ⟨D, hD, fun D' hD' ↦ ?_⟩
    obtain ⟨x, hx⟩ := hRev.exists_vecSnoc_mem_supp hD' hu
    rw [← (A.pow (n + 1)).componentOf_eq_of_mem_supp hx,
      (A.pow (n + 1)).componentOf_eq_of_mem_supp (hall x)]

/-! ### 4. Bounded Component Criteria for Group and Element Finiteness -/

/-- Subautomaton induced by restricting `A` to a connected component `C : A.Component`. -/
private def restrictComponent (A : Mealy Q X) (C : A.Component) : Mealy C.supp X where
  δ i x := ⟨A.δ i x.1, A.δ_mem_supp_of_mem_supp x.2 i⟩
  ρ x := A.ρ x.1

private theorem restrictComponent_prodState (A : Mealy Q X) (C : A.Component) (x : C.supp)
    (s : List X) :
    (A.restrictComponent C).prodState x s = A.prodState x.1 s := by
  induction s generalizing x with
  | nil => simp
  | cons i s ih =>
    rw [prodState_cons, prodState_cons, ← ih ⟨A.δ i x.1, A.δ_mem_supp_of_mem_supp x.2 i⟩]; rfl

private def transportStates {Q₁ Q₂ : Type*} (M : Mealy Q₁ X) (e : Q₁ ≃ Q₂) :
    Mealy Q₂ X := ⟨fun i q ↦ e (M.δ i (e.symm q)), fun q ↦ M.ρ (e.symm q)⟩

private theorem transportStates_prodState {Q₁ Q₂ : Type*} (M : Mealy Q₁ X) (e : Q₁ ≃ Q₂)
    (q : Q₁) (s : List X) :
    (M.transportStates e).prodState (e q) s = M.prodState q s := by
  induction s generalizing q with
  | nil => simp
  | cons i s ih =>
    rw [prodState_cons, prodState_cons]
    have hρ : (M.transportStates e).ρ (e q) i = M.ρ q i :=
      congrArg (M.ρ · i) (e.symm_apply_apply q)
    have hδ : (M.transportStates e).δ i (e q) = e (M.δ i q) :=
      congrArg (fun z ↦ e (M.δ i z)) (e.symm_apply_apply q)
    rw [hρ, hδ, ih]

private theorem finite_prodState_union_of_bounded_components [Finite Q] [Finite X]
    (A : Mealy Q X) {B : ℕ}
    (hB : ∀ (n : ℕ) (C : (A.pow n).Component), Nat.card C.supp ≤ B) :
    (⋃ n : ℕ, Set.range (A.pow n).prodState).Finite := by
  let Idx := Σ (k : Fin (B + 1)), Mealy (Fin k.1) X × Fin k.1
  have _ : Finite Idx := by
    have _ : ∀ k : Fin (B + 1), Finite (Mealy (Fin k.1) X) := fun k ↦
      Finite.of_equiv ((X → Fin k.1 → Fin k.1) × (Fin k.1 → X → X))
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun M ↦ ⟨M.δ, M.ρ⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    infer_instance
  refine (Set.finite_range fun p : Idx ↦ p.2.1.prodState p.2.2).subset ?_
  rintro f ⟨_, ⟨n, rfl⟩, ⟨u, rfl⟩⟩
  let C := (A.pow n).componentOf u
  have _ : Finite (List.Vector Q n) := Finite.of_equiv _ (Equiv.vectorEquivFin Q n).symm
  have _ : Finite C.supp := Subtype.finite
  let e : C.supp ≃ Fin (Nat.card C.supp) := Finite.equivFinOfCardEq rfl
  let M := ((A.pow n).restrictComponent C).transportStates e
  refine ⟨⟨⟨Nat.card C.supp, Nat.lt_succ_of_le (hB n C)⟩,
    (M, e ⟨u, (A.pow n).self_mem_supp_componentOf u⟩)⟩, funext fun s ↦ ?_⟩
  dsimp only [M]; rw [transportStates_prodState, restrictComponent_prodState]

/-- An invertible-reversible Mealy automaton over finite stateset `Q` and alphabet `X` generates a
finite group if and only if the connected components of its powers `A^n` have uniformly bounded
cardinality. -/
theorem finite_generatedGroup_iff_bounded_components [Finite Q] [Finite X] (A : Mealy Q X)
    (hInv : A.IsInvertible) (hRev : A.IsReversible) :
    Finite (A.generatedGroup hInv) ↔
      ∃ B : ℕ, ∀ (n : ℕ) (C : (A.pow n).Component), Nat.card C.supp ≤ B := by
  constructor
  · intro hFin
    have _ : Finite (A.dual.generatedGroup hRev.dual_isInvertible) :=
      (A.finite_generatedGroup_iff_dual hInv hRev).mp hFin
    refine ⟨Nat.card (A.dual.generatedGroup hRev.dual_isInvertible), fun n C ↦ ?_⟩
    obtain ⟨u₀, hu₀⟩ := (A.pow n).component_supp_nonempty C
    let φ : A.dual.generatedGroup hRev.dual_isInvertible → C.supp := fun g ↦
      ⟨TreeAut.levelHom n g.1 u₀, by
        rw [← (A.pow n).componentOf_eq_of_mem_supp hu₀, (A.pow n).mem_supp_componentOf_iff]
        exact (hRev.pow_reachable_iff_mem_orbit_dual n u₀ _).mpr ⟨g.1, g.2, rfl⟩⟩
    refine Nat.card_le_card_of_surjective φ fun ⟨v, hv⟩ ↦ ?_
    have hreach : (A.pow n).underlyingGraph.Reachable u₀ v := by
      rw [← (A.pow n).componentOf_eq_iff, (A.pow n).componentOf_eq_of_mem_supp hu₀,
        (A.pow n).componentOf_eq_of_mem_supp hv]
    obtain ⟨g, hg, heq⟩ := (hRev.pow_reachable_iff_mem_orbit_dual n u₀ v).mp hreach
    exact ⟨⟨g, hg⟩, Subtype.ext heq⟩
  · rintro ⟨B, hB⟩
    rw [A.finite_generatedGroup_iff_finite_generatedSemigroup hInv]
    refine ((A.finite_prodState_union_of_bounded_components hB).image
      (id : (List X → List X) → Function.End (List X))).subset fun f hf ↦ ?_
    obtain ⟨u, _, rfl⟩ := A.mem_generatedSemigroup_iff.mp hf
    exact ⟨A.prodWord u, Set.mem_iUnion.mpr ⟨u.length, ⟨u, rfl⟩, A.pow_prodState u.length _⟩, rfl⟩

end Mealy

/-- The `n`-th word power `u^n` obtained by concatenating `n` copies of `u : List Q`. -/
def wordPow {Q : Type*} (u : List Q) (n : ℕ) : List Q := (List.replicate n u).flatten

theorem wordPow_def {Q : Type*} (u : List Q) (n : ℕ) :
    wordPow u n = (List.replicate n u).flatten := by rfl

@[simp, grind =] theorem wordPow_zero {Q : Type*} (u : List Q) :
    wordPow u 0 = [] := by simp [wordPow_def]

@[grind =] theorem wordPow_one {Q : Type*} (u : List Q) :
    wordPow u 1 = u := by simp [wordPow_def]

@[simp, grind =] theorem wordPow_succ {Q : Type*} (u : List Q) (n : ℕ) :
    wordPow u (n + 1) = u ++ wordPow u n := by simp [wordPow_def, List.replicate_succ]

@[simp, grind =] theorem wordPow_add {Q : Type*} (u : List Q) (m n : ℕ) :
    wordPow u (m + n) = wordPow u m ++ wordPow u n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

theorem wordPow_succ' {Q : Type*} (u : List Q) (n : ℕ) :
    wordPow u (n + 1) = wordPow u n ++ u := by rw [wordPow_add, wordPow_one]

@[simp, grind =] theorem wordPow_mul {Q : Type*} (u : List Q) (m n : ℕ) :
    wordPow u (m * n) = wordPow (wordPow u m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, add_comm, wordPow_add, wordPow_succ, ih]

@[simp, grind =] theorem length_wordPow {Q : Type*} (u : List Q) (n : ℕ) :
    (wordPow u n).length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [wordPow_succ, List.length_append, ih, Nat.succ_mul, add_comm]

namespace Mealy

variable {Q X : Type*}

@[simp, grind =] theorem wordToTreeAut_wordPow (A : Mealy Q X) (hA : A.IsInvertible)
    (u : List Q) (n : ℕ) :
    A.wordToTreeAut hA (wordPow u n) = A.wordToTreeAut hA u ^ n := by
  rw [wordPow_def, wordToTreeAut_replicate_flatten]

/-- Canonical `List.Vector Q w.length` packaging a list `w : List Q`. -/
def vecOfList {Q : Type*} (w : List Q) : List.Vector Q w.length := ⟨w, rfl⟩

theorem vecOfList_def {Q : Type*} (w : List Q) : vecOfList w = ⟨w, rfl⟩ := by rfl

@[simp, grind =] theorem toList_vecOfList {Q : Type*} (w : List Q) :
    (vecOfList w).toList = w := by rfl

/-- The connected component of `w : List Q` inside `A^(w.length)`. -/
def wordComponent (A : Mealy Q X) (w : List Q) : (A.pow w.length).Component :=
  (A.pow w.length).componentOf (vecOfList w)

theorem wordComponent_def (A : Mealy Q X) (w : List Q) :
    A.wordComponent w = (A.pow w.length).componentOf (vecOfList w) := by rfl

@[simp, grind =] theorem wordComponent_apply (A : Mealy Q X) (w : List Q) :
    A.wordComponent w = (A.pow w.length).componentOf (vecOfList w) := by rfl

theorem mem_supp_wordComponent_iff (A : Mealy Q X) (w : List Q) (z : List.Vector Q w.length) :
    z ∈ (A.wordComponent w).supp ↔
      (A.pow w.length).underlyingGraph.Reachable (vecOfList w) z := by
  rw [wordComponent_def, (A.pow w.length).mem_supp_componentOf_iff]

/-- The cardinality of the connected component of `w : List Q` inside `A^(w.length)`. -/
noncomputable def wordComponentSize (A : Mealy Q X) (w : List Q) : ℕ :=
  Nat.card (A.wordComponent w).supp

theorem wordComponentSize_def (A : Mealy Q X) :
    A.wordComponentSize = fun w ↦ Nat.card (A.wordComponent w).supp := by rfl

@[grind =] theorem wordComponentSize_apply (A : Mealy Q X) (w : List Q) :
    A.wordComponentSize w = Nat.card (A.wordComponent w).supp := by rfl

@[simp, grind =] theorem wordComponentSize_nil (A : Mealy Q X) :
    A.wordComponentSize [] = 1 := by
  rw [wordComponentSize_apply]
  have _ : Subsingleton (List.Vector Q 0) := ⟨List.Vector.eq_of_length_zero rfl⟩
  have _ : Unique (A.wordComponent []).supp :=
    { default := ⟨vecOfList [], (A.pow 0).self_mem_supp_componentOf (vecOfList [])⟩
      uniq := fun ⟨v, _⟩ ↦ Subtype.ext (Subsingleton.elim v (vecOfList [])) }
  exact Nat.card_unique

/-- Submultiplicativity of connected-component sizes under left-concatenation by `v : List Q`. -/
theorem IsReversible.wordComponentSize_append_le [Finite Q] {A : Mealy Q X} (hRev : A.IsReversible)
    (v w : List Q) :
    A.wordComponentSize (v ++ w) ≤ Nat.card Q ^ v.length * A.wordComponentSize w := by
  rw [wordComponentSize_apply, wordComponentSize_apply]
  let splitMap : (A.wordComponent (v ++ w)).supp →
      List.Vector Q v.length × (A.wordComponent w).supp := fun z ↦
    let suff : List.Vector Q w.length := ⟨z.1.toList.drop v.length, by simp [z.1.toList_length]⟩
    have hsuff : suff ∈ (A.wordComponent w).supp := by
      have hz := (A.mem_supp_wordComponent_iff (v ++ w) z.1).mp z.2
      obtain ⟨g, hg, hgz⟩ :=
        (hRev.pow_reachable_iff_mem_orbit_dual (v ++ w).length (vecOfList (v ++ w)) z.1).mp hz
      have hg_rest : g.restrict v ∈ A.dual.generatedGroup hRev.dual_isInvertible :=
        TreeAut.isSelfSimilar_iff.mp (A.dual.isSelfSimilar_generatedGroup _) g hg v
      have hlist : g (v ++ w) = z.1.toList := by
        have hl := congrArg List.Vector.toList hgz
        rwa [TreeAut.levelHom_toList, toList_vecOfList] at hl
      rw [A.mem_supp_wordComponent_iff w suff, hRev.pow_reachable_iff_mem_orbit_dual w.length]
      refine ⟨g.restrict v, hg_rest, List.Vector.eq _ _ ?_⟩
      change (g.restrict v) w = z.1.toList.drop v.length
      rw [← hlist, TreeAut.apply_append, List.drop_left' (g.length_apply v)]
    (⟨z.1.toList.take v.length, by simp [z.1.toList_length]⟩, ⟨suff, hsuff⟩)
  have hinj : Function.Injective splitMap := fun z₁ z₂ h ↦ Subtype.ext <| List.Vector.eq _ _ <| by
    have h₁ : z₁.1.toList.take v.length = z₂.1.toList.take v.length :=
      congrArg (fun p ↦ p.1.toList) h
    have h₂ : z₁.1.toList.drop v.length = z₂.1.toList.drop v.length :=
      congrArg (fun p ↦ p.2.1.toList) h
    rw [← List.take_append_drop v.length z₁.1.toList,
      ← List.take_append_drop v.length z₂.1.toList, h₁, h₂]
  have _ : Finite (List.Vector Q v.length) := Finite.of_equiv _ (Equiv.vectorEquivFin Q _).symm
  have _ : Finite (List.Vector Q w.length) := Finite.of_equiv _ (Equiv.vectorEquivFin Q _).symm
  have _ : Finite (A.wordComponent w).supp := Subtype.finite
  calc
    Nat.card (A.wordComponent (v ++ w)).supp
      ≤ Nat.card (List.Vector Q v.length × (A.wordComponent w).supp) :=
        Nat.card_le_card_of_injective splitMap hinj
    _ = Nat.card Q ^ v.length * Nat.card (A.wordComponent w).supp := by
        rw [Nat.card_prod, Nat.card_congr (Equiv.vectorEquivFin Q v.length), Nat.card_fun,
          Nat.card_fin]

/-- Four equivalent characterizations of finite order of `u_* ∈ ⟨A⟩` in terms of bounded sizes of
connected components of `(u^n)` and `(v u^n)` for an invertible-reversible Mealy automaton over
finite stateset `Q` and alphabet `X`. -/
theorem isOfFinOrder_wordToTreeAut_tfae [Finite Q] [Finite X] (A : Mealy Q X)
    (hInv : A.IsInvertible) (hRev : A.IsReversible) (u : List Q) :
    List.TFAE [
      IsOfFinOrder (A.wordToTreeAut hInv u),
      ∃ B : ℕ, ∀ n : ℕ, A.wordComponentSize (wordPow u n) ≤ B,
      ∃ (v : List Q) (B : ℕ), ∀ n : ℕ, A.wordComponentSize (v ++ wordPow u n) ≤ B,
      ∀ v : List Q, ∃ B : ℕ, ∀ n : ℕ, A.wordComponentSize (v ++ wordPow u n) ≤ B] := by
  tfae_have 1 → 2 := fun hfin ↦ by
    obtain ⟨k, hkpos, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    let w := wordPow u k
    have hprod_id : ∀ s : List X, A.prodWord w s = s := fun s ↦ by
      have h1 : A.wordToTreeAut hInv w = 1 := by dsimp only [w]; rw [wordToTreeAut_wordPow, hgk]
      simpa using congrArg (fun g : TreeAut X ↦ g s) h1
    have hdual_pow : ∀ (s : List X) (q : ℕ),
        A.dual.prodWord s (wordPow w q) = wordPow (A.dual.prodWord s w) q := fun s q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [wordPow_succ, dual_prodWord_append, hprod_id s, ih, wordPow_succ]
    have hw_bound : ∀ q : ℕ, A.wordComponentSize (wordPow w q) ≤ A.wordComponentSize w := fun q ↦ by
      have _ : Finite (List.Vector Q w.length) := Finite.of_equiv _ (Equiv.vectorEquivFin Q _).symm
      have _ : Finite (A.wordComponent w).supp := Subtype.finite
      rcases eq_or_ne q 0 with rfl | hq
      · simp only [wordPow_zero, wordComponentSize_nil]
        obtain ⟨z₀, hz₀⟩ := (A.pow w.length).component_supp_nonempty (A.wordComponent w)
        have _ : Nonempty (A.wordComponent w).supp := ⟨⟨z₀, hz₀⟩⟩
        exact Nat.succ_le_of_lt Nat.card_pos
      · have hex_s : ∀ z : (A.wordComponent (wordPow w q)).supp,
            ∃ s : List X, A.dual.prodWord s (wordPow w q) = z.1.toList := fun z ↦ by
          simpa using (hRev.pow_reachable_iff_exists_dual_prodWord _ _ z.1).mp
            ((A.mem_supp_wordComponent_iff (wordPow w q) z.1).mp z.2)
        let sOf : (A.wordComponent (wordPow w q)).supp → List X := fun z ↦
          Classical.choose (hex_s z)
        let φ : (A.wordComponent (wordPow w q)).supp → (A.wordComponent w).supp := fun z ↦
          ⟨⟨A.dual.prodWord (sOf z) w, by simp⟩,
            (A.mem_supp_wordComponent_iff w _).mpr <|
              (hRev.pow_reachable_iff_exists_dual_prodWord w.length _ _).mpr ⟨sOf z, rfl⟩⟩
        refine Nat.card_le_card_of_injective φ fun z₁ z₂ h ↦ Subtype.ext <| List.Vector.eq _ _ ?_
        have hφ : A.dual.prodWord (sOf z₁) w = A.dual.prodWord (sOf z₂) w :=
          congrArg (fun x ↦ x.1.toList) h
        dsimp only [sOf] at hφ
        rw [← Classical.choose_spec (hex_s z₁), ← Classical.choose_spec (hex_s z₂),
          hdual_pow, hdual_pow, hφ]
    refine ⟨Nat.card Q ^ (k * u.length) * A.wordComponentSize w, fun n ↦ ?_⟩
    conv_lhs => rw [(Nat.mod_add_div n k).symm, wordPow_add, wordPow_mul u k (n / k)]
    refine (hRev.wordComponentSize_append_le _ _).trans (Nat.mul_le_mul ?_ (hw_bound (n / k)))
    rcases eq_or_ne (Nat.card Q) 0 with hQ0 | hQpos
    · rcases eq_or_ne u.length 0 with hu0 | hupos
      · simp [length_wordPow, hu0]
      · have _ : Nonempty Q :=
          (List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hupos)).elim fun q _ ↦ ⟨q⟩
        exact absurd hQ0 Nat.card_pos.ne'
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hQpos)
        (by rw [length_wordPow]; exact Nat.mul_le_mul_right _ (Nat.mod_lt n hkpos).le)
  tfae_have 2 → 4 := fun ⟨B, hB⟩ v ↦
    ⟨Nat.card Q ^ v.length * B, fun n ↦
      (hRev.wordComponentSize_append_le v (wordPow u n)).trans (Nat.mul_le_mul_left _ (hB n))⟩
  tfae_have 4 → 3 := fun h4 ↦ ⟨[], h4 []⟩
  tfae_have 3 → 1 := fun ⟨v, B, hB⟩ ↦ by
    let seq : ℕ → Function.End (List X) := fun n ↦ A.prodWord (v ++ wordPow u n)
    have hrange_fin : (Set.range seq).Finite := by
      let Idx := Σ (k : Fin (B + 1)), Mealy (Fin k.1) X × Fin k.1
      have _ : Finite Idx := by
        have _ : ∀ k : Fin (B + 1), Finite (Mealy (Fin k.1) X) := fun k ↦
          Finite.of_equiv ((X → Fin k.1 → Fin k.1) × (Fin k.1 → X → X))
            ⟨fun p ↦ ⟨p.1, p.2⟩, fun M ↦ ⟨M.δ, M.ρ⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
        infer_instance
      refine (Set.finite_range fun p : Idx ↦
        (p.2.1.prodState p.2.2 : Function.End (List X))).subset ?_
      rintro _ ⟨n, rfl⟩
      let wn := v ++ wordPow u n
      let C := A.wordComponent wn
      have _ : Finite (List.Vector Q wn.length) :=
        Finite.of_equiv _ (Equiv.vectorEquivFin Q wn.length).symm
      have _ : Finite C.supp := Subtype.finite
      let e : C.supp ≃ Fin (Nat.card C.supp) := Finite.equivFinOfCardEq rfl
      let M := ((A.pow wn.length).restrictComponent C).transportStates e
      let wC : C.supp := ⟨vecOfList wn, (A.pow wn.length).self_mem_supp_componentOf _⟩
      refine ⟨⟨⟨Nat.card C.supp, Nat.lt_succ_of_le (hB n)⟩, (M, e wC)⟩, funext fun s ↦ ?_⟩
      dsimp only [M, seq, wn, wC]
      rw [transportStates_prodState, restrictComponent_prodState, pow_prodState_apply,
        toList_vecOfList]
    have hex : ∃ p q : ℕ, p < q ∧ seq p = seq q := by
      by_contra! hinj
      have hseq_inj : Function.Injective seq := fun p q hpq ↦ by
        rcases lt_trichotomy p q with hlt | rfl | hgt
        · exact False.elim (hinj p q hlt hpq)
        · rfl
        · exact False.elim (hinj q p hgt hpq.symm)
      have _ : Finite (Set.range seq) := hrange_fin.to_subtype
      have _ : Finite ℕ := Finite.of_injective (Set.rangeFactorization seq)
        fun _ _ h ↦ hseq_inj (congrArg Subtype.val h)
      exact not_finite ℕ
    obtain ⟨p, q, hpq, heq⟩ := hex
    have htree := (A.wordToTreeAut_eq_iff hInv).mpr heq
    rw [wordToTreeAut_append, wordToTreeAut_append, wordToTreeAut_wordPow,
      wordToTreeAut_wordPow] at htree
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q - p, Nat.sub_pos_of_lt hpq, ?_⟩
    exact mul_left_cancel (a := A.wordToTreeAut hInv u ^ p) (by
      rw [← pow_add, Nat.add_sub_of_le hpq.le, mul_one]; exact (mul_right_cancel htree).symm)
  tfae_finish

theorem isOfFinOrder_wordToTreeAut_iff_bounded_wordComponentSize [Finite Q] [Finite X]
    (A : Mealy Q X) (hInv : A.IsInvertible) (hRev : A.IsReversible) (u : List Q) :
    IsOfFinOrder (A.wordToTreeAut hInv u) ↔
      ∃ B : ℕ, ∀ n : ℕ, A.wordComponentSize (wordPow u n) ≤ B :=
  (A.isOfFinOrder_wordToTreeAut_tfae hInv hRev u).out 1 2

end Mealy

end Papers.arxiv_1409_6142

end
