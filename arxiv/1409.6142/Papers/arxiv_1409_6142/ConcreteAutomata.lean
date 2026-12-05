module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ines Klimann, Matthieu Picantin, Dmytro
   Savchuk, "A connected 3-state reversible Mealy automaton cannot generate an infinite Burnside
   group", arXiv:1409.6142 (v1), https://arxiv.org/abs/1409.6142. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1409_6142.Components

/-!
# Benchmark Verifications for Connected and Disconnected 3-State Mealy Automata

Connectivity, power-component decompositions, connection degrees, subgroup finiteness, and
generated-group infiniteness for `figConnAutomaton` and `figDiscAutomaton` in
Klimann–Picantin–Savchuk (`arXiv:1409.6142v1`).

## Main declarations

* `isConnected_figConnAutomaton`, `isConnected_figConnAutomaton_pow_two`,
  `not_isConnected_figConnAutomaton_pow_three`, `connectionDegree_figConnAutomaton`,
  `figConnAutomaton_pow_three_components`, `natCard_figConn_comp_000`, `natCard_figConn_comp_012`,
  `not_isOfFinOrder_figConn_word_0002`, `infinite_generatedGroup_figConnAutomaton`
* `not_isConnected_figDiscAutomaton`, `connectionDegree_figDiscAutomaton`,
  `figDiscAutomaton_components`, `figDiscAutomaton_pow_two_component_card_le_two`,
  `finite_figDisc_closure_zero`, `finite_figDisc_closure_one_two`,
  `wordComponentSize_figDisc_wordPow_01`, `infinite_figDisc_closure_products`,
  `infinite_generatedGroup_figDiscAutomaton`

## Source correspondence & formalization notes

* `arXiv:1409.6142v1`, Section 2 (Figures 1 and 2) and Section 5 (Remark 28 and concluding
  infiniteness remarks). Formalization notes: None.
-/

public section

namespace Papers.arxiv_1409_6142

/-! ### 1. Connected 4-Letter, 3-State Automaton (`figConnAutomaton`) -/

private theorem vec_ext {Q : Type*} {n : ℕ} {u v : List.Vector Q n} (h : u.toList = v.toList) :
    u = v := List.Vector.eq u v h
private theorem vec_eq_iff {Q : Type*} {n : ℕ} {u v : List.Vector Q n} :
    u = v ↔ u.toList = v.toList := ⟨congrArg List.Vector.toList, vec_ext⟩
private theorem natCard_bool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
private def mkVec2 {Q : Type*} (a b : Q) : List.Vector Q 2 := ⟨[a, b], rfl⟩
private def mkVec3 {Q : Type*} (a b c : Q) : List.Vector Q 3 := ⟨[a, b, c], rfl⟩
@[simp] private theorem toList_mkVec2 {Q : Type*} (a b : Q) : (mkVec2 a b).toList = [a, b] := rfl
@[simp] private theorem toList_mkVec3 {Q : Type*} (a b c : Q) :
    (mkVec3 a b c).toList = [a, b, c] := rfl
@[simp] private theorem get_mkVec2_zero {Q : Type*} (a b : Q) : (mkVec2 a b).get 0 = a := rfl
@[simp] private theorem get_mkVec3_zero {Q : Type*} (a b c : Q) : (mkVec3 a b c).get 0 = a := rfl
@[simp] private theorem get_mkVec3_two {Q : Type*} (a b c : Q) : (mkVec3 a b c).get 2 = c := rfl
private theorem eq_mkVec2 {Q : Type*} (v : List.Vector Q 2) : v = mkVec2 (v.get 0) (v.get 1) := by
  rcases List.Vector.exists_eq_cons v with ⟨_, v₁, rfl⟩
  rcases List.Vector.exists_eq_cons v₁ with ⟨_, v₀, rfl⟩; rw [Subsingleton.elim v₀ .nil]; rfl
private theorem eq_mkVec3 {Q : Type*} (v : List.Vector Q 3) :
    v = mkVec3 (v.get 0) (v.get 1) (v.get 2) := by
  rcases List.Vector.exists_eq_cons v with ⟨_, v₁, rfl⟩
  rcases List.Vector.exists_eq_cons v₁ with ⟨_, v₂, rfl⟩
  rcases List.Vector.exists_eq_cons v₂ with ⟨_, v₀, rfl⟩; rw [Subsingleton.elim v₀ .nil]; rfl
private theorem eq_mkVec3_of_ends {Q : Type*} {v : List.Vector Q 3} (hv : v.get 0 = v.get 2) :
    v = mkVec3 (v.get 0) (v.get 1) (v.get 0) := by
  conv_lhs => rw [eq_mkVec3 v]
  rw [hv]
private theorem vecOfList_eq_mkVec3 {Q : Type*} (a b c : Q) :
    Mealy.vecOfList [a, b, c] = mkVec3 a b c := vec_ext (Mealy.toList_vecOfList [a, b, c])
private theorem infinite_subgroup_of_not_isOfFinOrder {G : Type*} [Group G] {H : Subgroup G}
    {g : G} (hg : g ∈ H) (hinf : ¬ IsOfFinOrder g) : Infinite H := by
  rw [← not_finite_iff_infinite]; intro _
  obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨g, hg⟩ : H))
  exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, congrArg Subtype.val hgk⟩)

/-- The 4-letter, 3-state benchmark Mealy automaton `figConnAutomaton` is connected. -/
theorem isConnected_figConnAutomaton : figConnAutomaton.IsConnected := by
  rw [Mealy.isConnected_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun q ↦ ?_⟩; have hreach := figConnAutomaton.reachable_transitionWord 0
  match q with | 0 => exact .rfl | 1 => simpa using hreach [3, 1] | 2 => simpa using hreach [3]

private def figConnPow2Witness : Fin 3 → Fin 3 → List (Fin 4)
  | 0, 0 => [] | 0, 1 => [2, 2] | 0, 2 => [2] | 1, 0 => [3, 3] | 1, 1 => [3, 3, 2, 2]
  | 1, 2 => [3, 3, 2] | 2, 0 => [3] | 2, 1 => [3, 2, 2] | 2, 2 => [3, 2]

/-- The second power `figConnAutomaton.pow 2` is connected on all `9` state pairs. -/
theorem isConnected_figConnAutomaton_pow_two : (figConnAutomaton.pow 2).IsConnected := by
  rw [Mealy.isConnected_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨mkVec2 0 0, fun v ↦ ?_⟩
  have hwit : ∀ a b : Fin 3, (figConnAutomaton.pow 2).transitionWord (mkVec2 0 0)
      (figConnPow2Witness a b) = mkVec2 a b := fun a b ↦ vec_ext <| by
    rw [Mealy.toList_pow_transitionWord]; fin_cases a <;> fin_cases b <;> simp [figConnPow2Witness]
  rw [eq_mkVec2 v, ← hwit (v.get 0) (v.get 1)]
  exact (figConnAutomaton.pow 2).reachable_transitionWord (mkVec2 0 0) _

private theorem figConnPow3_transitionWord_ends_eq (s : List (Fin 4))
    {v : List.Vector (Fin 3) 3} (hv : v.get 0 = v.get 2) :
    ((figConnAutomaton.pow 3).transitionWord v s).get 0 =
      ((figConnAutomaton.pow 3).transitionWord v s).get 2 := by
  induction s generalizing v with
  | nil => simpa only [Mealy.transitionWord_nil] using hv
  | cons i _ ih =>
    rw [Mealy.transitionWord_cons]; apply ih
    have hhead : ∀ u : List.Vector (Fin 3) 3,
        u.get 0 = u.get 2 ↔ u.toList.head? = u.toList.getLast? := fun u ↦ by
      rw [eq_mkVec3 u, get_mkVec3_zero, get_mkVec3_two, toList_mkVec3]; simp
    rw [eq_mkVec3_of_ends hv, hhead, Mealy.toList_pow_δ]
    generalize v.get 0 = a; generalize v.get 1 = b; fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp
private def figConnMidStep : Fin 3 → List (Fin 4) | 0 => [] | 1 => [2, 2] | 2 => [2]
private def figConnDiagStem : Fin 3 → List (Fin 4) | 0 => [] | 1 => [3, 3] | 2 => [3]
private def figConnOffDiagStem : Fin 3 → Fin 3 → List (Fin 4)
  | 0, 1 => [2, 1] | 0, 2 => [2] | 1, 0 => [2, 3, 1] | 1, 2 => [2, 1, 3, 1]
  | 2, 0 => [2, 1, 3] | 2, 1 => [2, 3] | _, _ => []

/-- Triple `v` lies in `(figConnAutomaton.wordComponent [0, 0, 0]).supp` iff `v.get 0 = v.get 2`. -/
theorem mem_supp_figConn_comp_000_iff (v : List.Vector (Fin 3) 3) :
    v ∈ (figConnAutomaton.wordComponent [0, 0, 0]).supp ↔ v.get 0 = v.get 2 := by
  rw [Mealy.mem_supp_wordComponent_iff, vecOfList_eq_mkVec3]
  refine ⟨fun hreach ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨s, rfl⟩ :=
      ((isReversible_figConnAutomaton.pow 3).reachable_iff_exists_transitionWord _ _).mp hreach
    exact figConnPow3_transitionWord_ends_eq s rfl
  · have hwit : ∀ a b : Fin 3, (figConnAutomaton.pow 3).transitionWord (mkVec3 0 0 0)
        (figConnDiagStem a ++ figConnMidStep b) = mkVec3 a b a := fun a b ↦ vec_ext <| by
      rw [Mealy.toList_pow_transitionWord]
      fin_cases a <;> fin_cases b <;> simp [figConnDiagStem, figConnMidStep]
    rw [eq_mkVec3_of_ends hv, ← hwit (v.get 0) (v.get 1)]
    exact (figConnAutomaton.pow 3).reachable_transitionWord (mkVec3 0 0 0) _

/-- The components of `[0, 0, 0]` and `[0, 1, 2]` in `figConnAutomaton.pow 3` are distinct. -/
theorem figConn_comp_000_ne_comp_012 :
    figConnAutomaton.wordComponent [0, 0, 0] ≠ figConnAutomaton.wordComponent [0, 1, 2] := by
  intro heq
  have hmem : Mealy.vecOfList [0, 1, 2] ∈ (figConnAutomaton.wordComponent [0, 0, 0]).supp := by
    rw [heq, Mealy.wordComponent_apply]; exact (figConnAutomaton.pow 3).self_mem_supp_componentOf _
  have hbad := (mem_supp_figConn_comp_000_iff (Mealy.vecOfList [0, 1, 2])).mp hmem
  rw [vecOfList_eq_mkVec3] at hbad; exact absurd hbad (by decide)

/-- Triple `v` lies in `(figConnAutomaton.wordComponent [0, 1, 2]).supp` iff `v.get 0 ≠ v.get 2`. -/
theorem mem_supp_figConn_comp_012_iff (v : List.Vector (Fin 3) 3) :
    v ∈ (figConnAutomaton.wordComponent [0, 1, 2]).supp ↔ v.get 0 ≠ v.get 2 := by
  refine ⟨fun hv heq ↦ figConn_comp_000_ne_comp_012 ?_, fun hne ↦ ?_⟩
  · rw [← (figConnAutomaton.pow 3).componentOf_eq_of_mem_supp
      ((mem_supp_figConn_comp_000_iff v).mpr heq),
      (figConnAutomaton.pow 3).componentOf_eq_of_mem_supp hv]
  · have hwit : ∀ a b c : Fin 3, a ≠ c → (figConnAutomaton.pow 3).transitionWord (mkVec3 0 1 2)
        (figConnOffDiagStem a c ++ figConnMidStep b) = mkVec3 a b c := fun a b c hac ↦ vec_ext <| by
      rw [Mealy.toList_pow_transitionWord]; fin_cases a <;> fin_cases b <;> fin_cases c
      all_goals first | exact absurd rfl hac | simp [figConnOffDiagStem, figConnMidStep]
    rw [Mealy.mem_supp_wordComponent_iff, vecOfList_eq_mkVec3, eq_mkVec3 v,
      ← hwit (v.get 0) (v.get 1) (v.get 2) hne]
    exact (figConnAutomaton.pow 3).reachable_transitionWord (mkVec3 0 1 2) _

/-- Every component of `figConnAutomaton.pow 3` is that of `[0, 0, 0]` or that of `[0, 1, 2]`. -/
theorem figConnAutomaton_pow_three_components (C : (figConnAutomaton.pow 3).Component) :
    C = figConnAutomaton.wordComponent [0, 0, 0] ∨
      C = figConnAutomaton.wordComponent [0, 1, 2] := by
  obtain ⟨v, hv⟩ := (figConnAutomaton.pow 3).component_supp_nonempty C
  have hC := ((figConnAutomaton.pow 3).componentOf_eq_of_mem_supp hv).symm
  by_cases h : v.get 0 = v.get 2
  · exact Or.inl <| hC.trans ((figConnAutomaton.pow 3).componentOf_eq_of_mem_supp
      ((mem_supp_figConn_comp_000_iff v).mpr h))
  · exact Or.inr <| hC.trans ((figConnAutomaton.pow 3).componentOf_eq_of_mem_supp
      ((mem_supp_figConn_comp_012_iff v).mpr h))

/-- The third power `figConnAutomaton.pow 3` is disconnected. -/
theorem not_isConnected_figConnAutomaton_pow_three : ¬ (figConnAutomaton.pow 3).IsConnected :=
  fun hconn ↦ figConn_comp_000_ne_comp_012 <| by
    rw [Mealy.wordComponent_apply, Mealy.wordComponent_apply]
    exact (figConnAutomaton.pow 3).componentOf_eq_iff.mpr (hconn.reachable _ _)

/-- The connection degree of `figConnAutomaton` equals `2`. -/
theorem connectionDegree_figConnAutomaton : figConnAutomaton.connectionDegree = 2 :=
  (figConnAutomaton.connectionDegree_eq_coe_iff (n := 2)).mpr
    ⟨isConnected_figConnAutomaton_pow_two, not_isConnected_figConnAutomaton_pow_three⟩

/-- The connected component of `[0, 0, 0]` in `figConnAutomaton.pow 3` has cardinality `9`. -/
theorem natCard_figConn_comp_000 : figConnAutomaton.wordComponentSize [0, 0, 0] = 9 := by
  rw [Mealy.wordComponentSize_apply]
  let e : (figConnAutomaton.wordComponent [0, 0, 0]).supp ≃ Fin 3 × Fin 3 :=
    { toFun := fun v ↦ (v.1.get 0, v.1.get 1), right_inv := fun _ ↦ rfl
      invFun := fun p ↦ ⟨mkVec3 p.1 p.2 p.1, (mem_supp_figConn_comp_000_iff _).mpr rfl⟩
      left_inv := fun v ↦ Subtype.ext <| by
        dsimp only; exact (eq_mkVec3_of_ends ((mem_supp_figConn_comp_000_iff v.1).mp v.2)).symm }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin]

/-- The connected component of `[0, 1, 2]` in `figConnAutomaton.pow 3` has cardinality `18`. -/
theorem natCard_figConn_comp_012 : figConnAutomaton.wordComponentSize [0, 1, 2] = 18 := by
  have : Finite (List.Vector (Fin 3) 3) :=
    Finite.of_equiv _ (Equiv.vectorEquivFin (Fin 3) 3).symm
  have htot : Nat.card (List.Vector (Fin 3) 3) = 27 := by
    rw [Nat.card_congr (Equiv.vectorEquivFin (Fin 3) 3), Nat.card_fun, Nat.card_fin]; rfl
  let P : List.Vector (Fin 3) 3 → Prop := fun v ↦ v.get 0 = v.get 2
  have hsum : Nat.card {v // P v} + Nat.card {v // ¬ P v} = Nat.card (List.Vector (Fin 3) 3) := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl P)
  let e0 : {v // P v} ≃ {x // x ∈ (figConnAutomaton.wordComponent [0, 0, 0]).supp} :=
    ⟨fun v ↦ ⟨v.1, (mem_supp_figConn_comp_000_iff v.1).mpr v.2⟩,
      fun v ↦ ⟨v.1, (mem_supp_figConn_comp_000_iff v.1).mp v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e1 : {v // ¬ P v} ≃ (figConnAutomaton.wordComponent [0, 1, 2]).supp :=
    ⟨fun v ↦ ⟨v.1, (mem_supp_figConn_comp_012_iff v.1).mpr v.2⟩,
      fun v ↦ ⟨v.1, (mem_supp_figConn_comp_012_iff v.1).mp v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h0 : Nat.card {v // P v} = 9 := by
    rw [Nat.card_congr e0, ← Mealy.wordComponentSize_apply]; exact natCard_figConn_comp_000
  rw [Mealy.wordComponentSize_apply, ← Nat.card_congr e1]; omega

/-- All cyclic shifts of `[0, 1, 2]` lie in `(figConnAutomaton.wordComponent [0, 1, 2]).supp`. -/
theorem figConn_cyclic_xyz_mem_comp_012 :
    Mealy.vecOfList [0, 1, 2] ∈ (figConnAutomaton.wordComponent [0, 1, 2]).supp ∧
      Mealy.vecOfList [1, 2, 0] ∈ (figConnAutomaton.wordComponent [0, 1, 2]).supp ∧
      Mealy.vecOfList [2, 0, 1] ∈ (figConnAutomaton.wordComponent [0, 1, 2]).supp := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [mem_supp_figConn_comp_012_iff, vecOfList_eq_mkVec3]; decide

/-- Cyclic shifts `[1, 2, 0]` and `[2, 0, 1]` share `figConnAutomaton.wordComponent [0, 1, 2]`. -/
theorem figConn_wordComponent_cyclic_xyz :
    figConnAutomaton.wordComponent [1, 2, 0] = figConnAutomaton.wordComponent [0, 1, 2] ∧
      figConnAutomaton.wordComponent [2, 0, 1] = figConnAutomaton.wordComponent [0, 1, 2] := by
  rw [Mealy.wordComponent_apply, Mealy.wordComponent_apply (w := [2, 0, 1])]
  exact ⟨(figConnAutomaton.pow 3).componentOf_eq_of_mem_supp figConn_cyclic_xyz_mem_comp_012.2.1,
    (figConnAutomaton.pow 3).componentOf_eq_of_mem_supp figConn_cyclic_xyz_mem_comp_012.2.2⟩

/-! ### 2. Infiniteness of `figConnAutomaton.generatedGroup` via Binary Parity-Halving -/

private def bellMealy : Mealy (Fin 3) Bool where
  δ b | 0 => if b then 2 else 0 | 1 => if b then 0 else 2 | 2 => 1
  ρ | 0, b => b | 1, b => b | 2, b => !b
@[simp] private theorem bellMealy_ρ_zero (b : Bool) : bellMealy.ρ 0 b = b := rfl
@[simp] private theorem bellMealy_ρ_one (b : Bool) : bellMealy.ρ 1 b = b := rfl
@[simp] private theorem bellMealy_ρ_two (b : Bool) : bellMealy.ρ 2 b = !b := rfl
@[simp] private theorem bellMealy_δ_f0 : bellMealy.δ false 0 = 0 := rfl
@[simp] private theorem bellMealy_δ_t0 : bellMealy.δ true 0 = 2 := rfl
@[simp] private theorem bellMealy_δ_f1 : bellMealy.δ false 1 = 2 := rfl
@[simp] private theorem bellMealy_δ_t1 : bellMealy.δ true 1 = 0 := rfl
@[simp] private theorem bellMealy_δ_two (b : Bool) : bellMealy.δ b 2 = 1 := rfl
private theorem isInvertible_bellMealy : bellMealy.IsInvertible := by
  rw [Mealy.isInvertible_iff]; intro q; fin_cases q <;> decide
private def bitToFin4 : Bool → Fin 4 | false => 0 | true => 2
private theorem bitToFin4_injective : Function.Injective bitToFin4 := by decide
private def bellStateWord : Fin 3 → List (Fin 3) | 0 => [0, 0] | 1 => [0, 1] | 2 => [0, 2]

private theorem figConn_prodWord_flatMap_bellStateWord (w : List (Fin 3)) (bs : List Bool) :
    figConnAutomaton.prodWord (w.flatMap bellStateWord) (bs.map bitToFin4) =
      (bellMealy.prodWord w bs).map bitToFin4 := by
  have hst : ∀ (q : Fin 3) (u : List Bool),
      figConnAutomaton.prodWord (bellStateWord q) (u.map bitToFin4) =
        (bellMealy.prodState q u).map bitToFin4 := fun q u ↦ by
    induction u generalizing q with
    | nil => simp
    | cons b u ih =>
      have h1 : figConnAutomaton.prodWord (bellStateWord q) (bitToFin4 b :: u.map bitToFin4) =
          bitToFin4 (bellMealy.ρ q b) ::
            figConnAutomaton.prodWord (bellStateWord (bellMealy.δ b q)) (u.map bitToFin4) := by
        fin_cases q <;> cases b <;> simp [bellStateWord, bitToFin4]
      rw [List.map_cons, h1, ih, bellMealy.prodState_cons, List.map_cons]
  induction w generalizing bs with
  | nil => simp
  | cons _ _ ih =>
    rw [List.flatMap_cons, figConnAutomaton.prodWord_append, hst, ih, bellMealy.prodWord_cons]

private theorem bellMealy_rhoWord_apply (w : List (Fin 3)) (b : Bool) :
    bellMealy.rhoWord w b = if w.count 2 % 2 = 1 then !b else b := by
  induction w generalizing b with
  | nil => simp
  | cons q u ih =>
    rw [bellMealy.rhoWord_cons, ih]
    match q with
    | 0 => simp | 1 => simp
    | 2 =>
      rw [show ((2 : Fin 3) :: u).count 2 = u.count 2 + 1 by simp, bellMealy_ρ_two]
      by_cases hodd : u.count 2 % 2 = 1
      · have hev : (u.count 2 + 1) % 2 ≠ 1 := by omega
        simp [hodd, hev]
      · have hodd' : (u.count 2 + 1) % 2 = 1 := by omega
        simp [hodd, hodd']

private theorem bellMealy_dual_count_two_sum (w : List (Fin 3)) :
    (bellMealy.dual.prodState false w).count 2 + (bellMealy.dual.prodState true w).count 2 =
      w.length - w.count 2 := by
  induction w with
  | nil => simp
  | cons q u ih =>
    have : u.count 2 ≤ u.length := List.count_le_length; fin_cases q <;> simp <;> omega

private def bellCarry : ℕ → List (Fin 3)
  | 0 => [0, 2]
  | n + 1 => bellMealy.dual.prodState false (bellCarry n) ++
      bellMealy.dual.prodState true (bellCarry n)
private theorem bellCarry_length_and_parity (n : ℕ) :
    (bellCarry n).length = 2 ^ (n + 1) ∧ (bellCarry n).count 2 % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hlen, hodd⟩ := ih; have : (bellCarry n).count 2 ≤ (bellCarry n).length :=
      List.count_le_length
    have heven : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    refine ⟨by simp only [bellCarry, List.length_append, Mealy.length_prodState, hlen]
               rw [pow_succ (a := 2) (n := n + 1)]; omega,
      by simp only [bellCarry, List.count_append, bellMealy_dual_count_two_sum, hlen]; omega⟩

private theorem bellMealy_pow_two_pow_spec (n : ℕ) :
    let g := bellMealy.wordToTreeAut isInvertible_bellMealy [0, 2]
    (g ^ (2 ^ n)) (List.replicate n false) = List.replicate n false ∧
      (g ^ (2 ^ n)).restrict (List.replicate n false) =
        bellMealy.wordToTreeAut isInvertible_bellMealy (bellCarry n) := by
  dsimp only; let g := bellMealy.wordToTreeAut isInvertible_bellMealy [0, 2]
  induction n with
  | zero => simp [bellCarry]
  | succ n ih =>
    obtain ⟨hfix, hrest⟩ := ih; have hodd := (bellCarry_length_and_parity n).2
    let z := List.replicate n false
    have hb : ∀ b : Bool, (g ^ (2 ^ n)) (z ++ [b]) = z ++ [!b] := fun b ↦ by
      rw [TreeAut.apply_append, hfix, hrest, TreeAut.apply_singleton,
        bellMealy.firstLevelPerm_wordToTreeAut_apply, bellMealy_rhoWord_apply]
      simp only [hodd, ↓reduceIte]; rfl
    have hpow : g ^ (2 ^ (n + 1)) = g ^ (2 ^ n) * g ^ (2 ^ n) := by rw [pow_succ, mul_two, pow_add]
    refine ⟨by rw [List.replicate_succ', hpow, TreeAut.mul_apply, hb false]; exact hb true, ?_⟩
    rw [List.replicate_succ', hpow, TreeAut.restrict_mul, hb false, TreeAut.restrict_append,
      TreeAut.restrict_append, hrest, TreeAut.restrict_singleton, TreeAut.restrict_singleton,
      bellMealy.restrictLetter_wordToTreeAut, bellMealy.restrictLetter_wordToTreeAut,
      ← bellMealy.wordToTreeAut_append]; rfl

private theorem treeAut_pow_fix {X : Type*} {h : TreeAut X} {z : List X} (hz : h z = z) (k : ℕ) :
    (h ^ k) z = z := by
  induction k with | zero => simp | succ _ ih => rw [pow_succ', TreeAut.mul_apply, ih, hz]

private theorem figConn_word_0002_pow_two_pow_injective :
    Function.Injective fun n : ℕ ↦
      figConnAutomaton.wordToTreeAut isInvertible_figConnAutomaton [0, 0, 0, 2] ^ (2 ^ n) := by
  let gConn := figConnAutomaton.wordToTreeAut isInvertible_figConnAutomaton [0, 0, 0, 2]
  let gBell := bellMealy.wordToTreeAut isInvertible_bellMealy [0, 2]
  have hflat : ∀ k : ℕ, wordPow ([0, 0, 0, 2] : List (Fin 3)) k =
      (wordPow ([0, 2] : List (Fin 3)) k).flatMap bellStateWord := fun k ↦ by
    induction k with
    | zero => simp | succ _ ih => rw [wordPow_succ, wordPow_succ, List.flatMap_append, ← ih]; rfl
  have hbridge : ∀ (k : ℕ) (bs : List Bool),
      (gConn ^ k) (bs.map bitToFin4) = ((gBell ^ k) bs).map bitToFin4 := fun k bs ↦ by
    rw [← figConnAutomaton.wordToTreeAut_wordPow, ← bellMealy.wordToTreeAut_wordPow,
      figConnAutomaton.wordToTreeAut_apply, bellMealy.wordToTreeAut_apply, hflat,
      figConn_prodWord_flatMap_bellStateWord]
  have hne_lt : ∀ {n m : ℕ}, n < m → gConn ^ (2 ^ n) ≠ gConn ^ (2 ^ m) := fun {n m} hnm heq ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hnm)
    obtain ⟨hfix_n, hrest_n⟩ := bellMealy_pow_two_pow_spec n
    have hodd_n := (bellCarry_length_and_parity n).2
    have hn_app : (gBell ^ (2 ^ n)) (List.replicate (n + 1) false) =
        List.replicate n false ++ [true] := by
      rw [List.replicate_succ', TreeAut.apply_append, hfix_n, hrest_n, TreeAut.apply_singleton,
        bellMealy.firstLevelPerm_wordToTreeAut_apply, bellMealy_rhoWord_apply]
      simp only [hodd_n, ↓reduceIte]; rfl
    have hm_fix : (gBell ^ (2 ^ (n + 1 + d))) (List.replicate (n + 1) false) =
        List.replicate (n + 1) false := by
      rw [pow_add, pow_mul]; exact treeAut_pow_fix (bellMealy_pow_two_pow_spec (n + 1)).1 (2 ^ d)
    have happ := congrArg (fun f : TreeAut (Fin 4) ↦
      f ((List.replicate (n + 1) false).map bitToFin4)) heq
    rw [hbridge, hbridge, hn_app, hm_fix] at happ
    have hbs := List.map_injective_iff.mpr bitToFin4_injective happ
    rw [List.replicate_succ'] at hbs; exact absurd (List.append_cancel_left hbs) (by simp)
  intro n m heq; rcases lt_trichotomy n m with hlt | rfl | hgt
  exacts [absurd heq (hne_lt hlt), rfl, absurd heq.symm (hne_lt hgt)]

/-- The element `(xxxz)_*` induced by `[0, 0, 0, 2]` in `figConnAutomaton` has infinite order. -/
theorem not_isOfFinOrder_figConn_word_0002 :
    ¬ IsOfFinOrder (figConnAutomaton.wordToTreeAut isInvertible_figConnAutomaton [0, 0, 0, 2]) := by
  intro hfin; let g := figConnAutomaton.wordToTreeAut isInvertible_figConnAutomaton [0, 0, 0, 2]
  obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hmod : ∀ a : ℕ, g ^ a = g ^ (a % k) := fun a ↦ by
    conv_lhs => rw [← Nat.mod_add_div a k]
    rw [pow_add, pow_mul, hgk, one_pow, mul_one]
  have hinj : Function.Injective (fun n : ℕ ↦ (⟨2 ^ n % k, Nat.mod_lt _ hk⟩ : Fin k)) :=
    fun n m hnm ↦ figConn_word_0002_pow_two_pow_injective <| by
      have hval : 2 ^ n % k = 2 ^ m % k := congrArg Fin.val hnm
      dsimp only; rw [hmod (2 ^ n), hmod (2 ^ m), hval]
  have : Finite ℕ := Finite.of_injective _ hinj; exact not_finite ℕ

/-- The group generated by the connected 4-letter automaton `figConnAutomaton` is infinite. -/
theorem infinite_generatedGroup_figConnAutomaton :
    Infinite (figConnAutomaton.generatedGroup isInvertible_figConnAutomaton) :=
  infinite_subgroup_of_not_isOfFinOrder
    (figConnAutomaton.wordToTreeAut_mem_generatedGroup isInvertible_figConnAutomaton [0, 0, 0, 2])
    not_isOfFinOrder_figConn_word_0002

/-! ### 3. Disconnected 3-Letter, 3-State Automaton (`figDiscAutomaton`): Components & Degree -/

private theorem figDisc_transitionWord_zero (s : List (Fin 3)) :
    figDiscAutomaton.transitionWord 0 s = 0 := by
  induction s with
  | nil => simp
  | cons i _ ih => rw [Mealy.transitionWord_cons, show figDiscAutomaton.δ i 0 = 0 by
      fin_cases i <;> simp, ih]

/-- State `0` forms a singleton connected component `{0}` in `figDiscAutomaton`. -/
theorem mem_supp_figDisc_comp_0_iff (q : Fin 3) :
    q ∈ (figDiscAutomaton.componentOf 0).supp ↔ q = 0 := by
  rw [figDiscAutomaton.mem_supp_componentOf_iff,
    isReversible_figDiscAutomaton.reachable_iff_exists_transitionWord]
  exact ⟨fun ⟨s, hs⟩ ↦ hs.symm.trans (figDisc_transitionWord_zero s), fun hq ↦ ⟨[], by simp [hq]⟩⟩

/-- States `1` and `2` form a two-element connected component `{1, 2}` in `figDiscAutomaton`. -/
theorem mem_supp_figDisc_comp_1_iff (q : Fin 3) :
    q ∈ (figDiscAutomaton.componentOf 1).supp ↔ q = 1 ∨ q = 2 := by
  have h1 := figDiscAutomaton.self_mem_supp_componentOf 1
  have h2 : (2 : Fin 3) ∈ (figDiscAutomaton.componentOf 1).supp := by
    simpa using figDiscAutomaton.δ_mem_supp_of_mem_supp h1 2
  match q with
  | 0 => refine ⟨fun h0 ↦ absurd ((mem_supp_figDisc_comp_0_iff 1).mp
      (figDiscAutomaton.componentOf_eq_of_mem_supp h0 ▸ h1)) (by decide), by simp⟩
  | 1 => simp [h1] | 2 => simp [h2]

/-- The connected components of `0` and `1` in `figDiscAutomaton` are distinct. -/
theorem figDisc_comp_0_ne_comp_1 :
    figDiscAutomaton.componentOf 0 ≠ figDiscAutomaton.componentOf 1 := fun heq ↦
  absurd ((mem_supp_figDisc_comp_0_iff 1).mp
    (heq ▸ figDiscAutomaton.self_mem_supp_componentOf 1)) (by decide)

/-- Every connected component of `figDiscAutomaton` is that of `0` or that of `1`. -/
theorem figDiscAutomaton_components (C : figDiscAutomaton.Component) :
    C = figDiscAutomaton.componentOf 0 ∨ C = figDiscAutomaton.componentOf 1 := by
  obtain ⟨q, hq⟩ := figDiscAutomaton.component_supp_nonempty C
  rw [← figDiscAutomaton.componentOf_eq_of_mem_supp hq]
  match q with
  | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl
  | 2 => exact Or.inr (figDiscAutomaton.componentOf_eq_of_mem_supp
      ((mem_supp_figDisc_comp_1_iff 2).mpr (Or.inr rfl)))

/-- The 3-letter, 3-state benchmark Mealy automaton `figDiscAutomaton` is disconnected. -/
theorem not_isConnected_figDiscAutomaton : ¬ figDiscAutomaton.IsConnected := fun hconn ↦
  figDisc_comp_0_ne_comp_1 (figDiscAutomaton.componentOf_eq_iff.mpr (hconn.reachable 0 1))

/-- The connection degree of `figDiscAutomaton` equals `0`. -/
theorem connectionDegree_figDiscAutomaton : figDiscAutomaton.connectionDegree = 0 :=
  figDiscAutomaton.connectionDegree_eq_zero_iff.mpr not_isConnected_figDiscAutomaton

/-- The connected component of `0` in `figDiscAutomaton` has cardinality `1`. -/
theorem natCard_figDisc_comp_0 : Nat.card (figDiscAutomaton.componentOf 0).supp = 1 := by
  have : Unique (figDiscAutomaton.componentOf 0).supp :=
    ⟨⟨⟨0, figDiscAutomaton.self_mem_supp_componentOf 0⟩⟩,
      fun ⟨q, hq⟩ ↦ Subtype.ext ((mem_supp_figDisc_comp_0_iff q).mp hq)⟩
  exact Nat.card_unique

/-- The connected component of `1` in `figDiscAutomaton` has cardinality `2`. -/
theorem natCard_figDisc_comp_1 : Nat.card (figDiscAutomaton.componentOf 1).supp = 2 := by
  let e : Bool ≃ (figDiscAutomaton.componentOf 1).supp :=
    { toFun := fun b ↦ if b then ⟨2, (mem_supp_figDisc_comp_1_iff 2).mpr (Or.inr rfl)⟩
        else ⟨1, (mem_supp_figDisc_comp_1_iff 1).mpr (Or.inl rfl)⟩
      invFun := fun q ↦ q.1 == 2, left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| by
        rcases (mem_supp_figDisc_comp_1_iff q).mp hq with rfl | rfl <;> rfl }
  rw [← Nat.card_congr e, natCard_bool]

private def figDiscPow2Partner (u : List.Vector (Fin 3) 2) : List.Vector (Fin 3) 2 :=
  if u.get 0 = 0 then (figDiscAutomaton.pow 2).δ 1 u else (figDiscAutomaton.pow 2).δ 2 u
private theorem figDiscPow2_δ_mem_pair (u : List.Vector (Fin 3) 2) (i : Fin 3)
    {v : List.Vector (Fin 3) 2} (hv : v = u ∨ v = figDiscPow2Partner u) :
    (figDiscAutomaton.pow 2).δ i v = u ∨
      (figDiscAutomaton.pow 2).δ i v = figDiscPow2Partner u := by
  rw [eq_mkVec2 u] at hv ⊢; generalize u.get 0 = a at hv ⊢; generalize u.get 1 = b at hv ⊢
  rcases hv with rfl | rfl <;> fin_cases a <;> fin_cases b <;> fin_cases i
  all_goals dsimp only [figDiscPow2Partner]; simp only [get_mkVec2_zero]
            split_ifs <;> · simp only [vec_eq_iff, Mealy.toList_pow_δ, toList_mkVec2]; simp

/-- Every connected component of `figDiscAutomaton.pow 2` has cardinality at most `2`. -/
theorem figDiscAutomaton_pow_two_component_card_le_two
    (C : (figDiscAutomaton.pow 2).Component) : Nat.card C.supp ≤ 2 := by
  obtain ⟨u, hu⟩ := (figDiscAutomaton.pow 2).component_supp_nonempty C
  have hclosed : ∀ (s : List (Fin 3)) (v : List.Vector (Fin 3) 2),
      (v = u ∨ v = figDiscPow2Partner u) → (figDiscAutomaton.pow 2).transitionWord v s = u ∨
        (figDiscAutomaton.pow 2).transitionWord v s = figDiscPow2Partner u := fun s ↦ by
    induction s with
    | nil => intro _ hv; simpa only [Mealy.transitionWord_nil] using hv
    | cons i _ ih =>
      intro _ hv; rw [Mealy.transitionWord_cons]; exact ih _ (figDiscPow2_δ_mem_pair u i hv)
  have hp : figDiscPow2Partner u ∈ C.supp := by
    dsimp only [figDiscPow2Partner]; split_ifs
    exacts [(figDiscAutomaton.pow 2).δ_mem_supp_of_mem_supp hu 1,
      (figDiscAutomaton.pow 2).δ_mem_supp_of_mem_supp hu 2]
  have hsurj : Function.Surjective (fun b : Bool ↦ if b then (⟨_, hp⟩ : C.supp) else ⟨u, hu⟩) :=
    fun ⟨v, hv⟩ ↦ by
      have hr : (figDiscAutomaton.pow 2).underlyingGraph.Reachable u v := by
        rw [← (figDiscAutomaton.pow 2).componentOf_eq_iff,
          (figDiscAutomaton.pow 2).componentOf_eq_of_mem_supp hu,
          (figDiscAutomaton.pow 2).componentOf_eq_of_mem_supp hv]
      obtain ⟨s, rfl⟩ :=
        ((isReversible_figDiscAutomaton.pow 2).reachable_iff_exists_transitionWord u v).mp hr
      rcases hclosed s u (Or.inl rfl) with h | h
      exacts [⟨false, Subtype.ext h.symm⟩, ⟨true, Subtype.ext h.symm⟩]
  exact (Nat.card_le_card_of_surjective _ hsurj).trans_eq natCard_bool

/-! ### 4. Finiteness of Component Subgroups `⟨x_*⟩` and `⟨y_*, z_*⟩` in `figDiscAutomaton` -/

private theorem figDisc_prodState_zero_involutive (s : List (Fin 3)) :
    figDiscAutomaton.prodState 0 (figDiscAutomaton.prodState 0 s) = s := by
  induction s with | nil => simp | cons i _ ih => fin_cases i <;> simp [ih]
private theorem figDisc_prodState_one_two_rels (s : List (Fin 3)) :
    figDiscAutomaton.prodState 1 (figDiscAutomaton.prodState 1 s) = s ∧
      figDiscAutomaton.prodState 2 (figDiscAutomaton.prodState 2 s) = s ∧
      figDiscAutomaton.prodState 1 (figDiscAutomaton.prodState 2 s) =
        figDiscAutomaton.prodState 2 (figDiscAutomaton.prodState 1 s) := by
  induction s with
  | nil => simp | cons i _ ih => obtain ⟨h1, h2, h12⟩ := ih; fin_cases i <;> simp [h1, h2, h12]
private theorem figDisc_state_sq_of_invol {q : Fin 3}
    (h : ∀ s, figDiscAutomaton.prodState q (figDiscAutomaton.prodState q s) = s) :
    figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton q ^ 2 = 1 :=
  TreeAut.ext fun s ↦ by
    rw [sq, TreeAut.mul_apply, TreeAut.one_apply, Mealy.stateToTreeAut_apply,
      Mealy.stateToTreeAut_apply, h]

/-- State `0` (`x`) of `figDiscAutomaton` induces an involution `x_* ^ 2 = 1`. -/
theorem figDisc_stateToTreeAut_zero_sq :
    figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0 ^ 2 = 1 :=
  figDisc_state_sq_of_invol figDisc_prodState_zero_involutive

/-- State `1` (`y`) of `figDiscAutomaton` induces an involution `y_* ^ 2 = 1`. -/
theorem figDisc_stateToTreeAut_one_sq :
    figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1 ^ 2 = 1 :=
  figDisc_state_sq_of_invol fun s ↦ (figDisc_prodState_one_two_rels s).1

/-- State `2` (`z`) of `figDiscAutomaton` induces an involution `z_* ^ 2 = 1`. -/
theorem figDisc_stateToTreeAut_two_sq :
    figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 2 ^ 2 = 1 :=
  figDisc_state_sq_of_invol fun s ↦ (figDisc_prodState_one_two_rels s).2.1

/-- States `1` (`y`) and `2` (`z`) of `figDiscAutomaton` induce commuting tree automorphisms. -/
theorem figDisc_stateToTreeAut_one_mul_two_comm :
    figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1 *
        figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 2 =
      figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 2 *
        figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1 :=
  TreeAut.ext fun s ↦ by
    simp only [TreeAut.mul_apply, Mealy.stateToTreeAut_apply]
    exact (figDisc_prodState_one_two_rels s).2.2

/-- Every single state `q : Fin 3` of `figDiscAutomaton` induces an element of finite order. -/
theorem isOfFinOrder_figDisc_stateToTreeAut (q : Fin 3) :
    IsOfFinOrder (figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton q) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, ?_⟩
  match q with
  | 0 => exact figDisc_stateToTreeAut_zero_sq | 1 => exact figDisc_stateToTreeAut_one_sq
  | 2 => exact figDisc_stateToTreeAut_two_sq

private theorem finite_closure_comm_invol {G : Type*} [Group G] (y z : G)
    (hy2 : y * y = 1) (hz2 : z * z = 1) (hyz : z * y = y * z) :
    Finite (Subgroup.closure ({y, z} : Set G)) := by
  have hyz2 : y * z * (y * z) = 1 := by
    rw [mul_assoc y z, ← mul_assoc z y z, hyz, mul_assoc y z z, hz2, mul_one, hy2]
  let S : Set G := {1, y, z, y * z}
  have hsq : ∀ {g}, g ∈ S → g * g = 1 := fun {g} hg ↦ by
    rcases hg with hg | hg | hg | hg <;> rw [hg]; exacts [mul_one 1, hy2, hz2, hyz2]
  let H : Subgroup G :=
    { carrier := S, one_mem' := Or.inl rfl
      mul_mem' := fun {a b} ha hb ↦ by
        rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
          rw [ha, hb] <;> simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, one_mul, mul_one,
            hy2, hz2, hyz, hyz2, true_or, or_true]
        exacts [Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, hy2, one_mul]))),
          Or.inr (Or.inl (by rw [← mul_assoc, hyz, mul_assoc, hz2, mul_one])),
          Or.inr (Or.inr (Or.inl (by rw [mul_assoc, hyz, ← mul_assoc, hy2, one_mul]))),
          Or.inr (Or.inl (by rw [mul_assoc, hz2, mul_one]))]
      inv_mem' := fun {a} ha ↦ by rw [inv_eq_of_mul_eq_one_right (hsq ha)]; exact ha }
  have hle : Subgroup.closure ({y, z} : Set G) ≤ H := by
    rw [Subgroup.closure_le]; intro g hg; rcases hg with hg | hg <;> rw [hg]
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
  let f : Bool × Bool → H
    | (false, false) => ⟨1, Or.inl rfl⟩ | (true, false) => ⟨y, Or.inr (Or.inl rfl)⟩
    | (false, true) => ⟨z, Or.inr (Or.inr (Or.inl rfl))⟩
    | (true, true) => ⟨y * z, Or.inr (Or.inr (Or.inr rfl))⟩
  have : Finite H := Finite.of_surjective f fun ⟨g, hg⟩ ↦ by
    rcases hg with hg | hg | hg | hg <;> subst hg
    exacts [⟨(false, false), rfl⟩, ⟨(true, false), rfl⟩, ⟨(false, true), rfl⟩, ⟨(true, true), rfl⟩]
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- The subgroup `⟨x_*⟩` generated by `{0}` in `figDiscAutomaton` is finite. -/
theorem finite_figDisc_closure_zero :
    Finite (Subgroup.closure ({figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0} :
      Set (TreeAut (Fin 3)))) := by
  let x := figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0
  have hx2 : x * x = 1 := by simpa only [sq] using figDisc_stateToTreeAut_zero_sq
  rw [← Set.pair_eq_singleton x]; exact finite_closure_comm_invol x x hx2 hx2 rfl

/-- The subgroup `⟨y_*, z_*⟩` generated by `{1, 2}` in `figDiscAutomaton` is finite. -/
theorem finite_figDisc_closure_one_two :
    Finite (Subgroup.closure ({figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1,
      figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 2} :
      Set (TreeAut (Fin 3)))) :=
  finite_closure_comm_invol _ _ (by simpa only [sq] using figDisc_stateToTreeAut_one_sq)
    (by simpa only [sq] using figDisc_stateToTreeAut_two_sq)
    figDisc_stateToTreeAut_one_mul_two_comm.symm

/-! ### 5. Exponential Component Growth and Infiniteness of `⟨x_* y_*, x_* z_*⟩` -/

private def discPairMealy : Mealy Bool (Fin 3) where
  δ | 0, b => b | 1, b => !b | 2, b => b
  ρ | false, 0 => 0 | false, 1 => 2 | false, 2 => 1 | true, 0 => 1 | true, 1 => 2 | true, 2 => 0
private theorem isReversible_discPairMealy : discPairMealy.IsReversible := by
  rw [Mealy.isReversible_iff]; intro i; fin_cases i <;> decide
private theorem discPairMealy_dual_zero_stem (m : ℕ) :
    discPairMealy.dual.prodState 0 (List.replicate m false ++ [true]) =
        List.replicate m false ++ [true] ∧
      discPairMealy.rhoWord (List.replicate m false ++ [true]) 0 = 1 := by
  induction m with
  | zero => simp [discPairMealy]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]; refine ⟨?_, by simpa [discPairMealy] using ih.2⟩
    rw [Mealy.prodState_cons, Mealy.dual_ρ, Mealy.dual_δ]
    change false :: discPairMealy.dual.prodState 0 (List.replicate m false ++ [true]) = _
    rw [ih.1]

private theorem isConnected_discPairMealy_pow (n : ℕ) : (discPairMealy.pow n).IsConnected := by
  induction n with
  | zero => exact discPairMealy.isConnected_pow_zero
  | succ n ih =>
    rcases n with _ | m
    · rw [discPairMealy.isConnected_pow_one_iff, Mealy.isConnected_iff,
        SimpleGraph.connected_iff_exists_forall_reachable]
      exact ⟨false, fun b ↦ by cases b; exacts [.rfl, discPairMealy.reachable_δ 1 false]⟩
    · let u₀ : List.Vector Bool (m + 1) := ⟨List.replicate m false ++ [true], by simp⟩
      let D := (discPairMealy.pow (m + 2)).componentOf (Mealy.vecSnoc u₀ false)
      have hf : Mealy.vecSnoc u₀ false ∈ D.supp :=
        (discPairMealy.pow (m + 2)).self_mem_supp_componentOf _
      have ht : Mealy.vecSnoc u₀ true ∈ D.supp := by
        have hu₀ : (discPairMealy.pow (m + 1)).δ 0 u₀ = u₀ :=
          vec_ext (by rw [Mealy.toList_pow_δ]; exact (discPairMealy_dual_zero_stem m).1)
        have hstep : (discPairMealy.pow (m + 2)).δ 0 (Mealy.vecSnoc u₀ false) =
            Mealy.vecSnoc u₀ true := by
          rw [Mealy.pow_succ_δ_vecSnoc, hu₀, show discPairMealy.rhoWord u₀.toList 0 = 1 from
            (discPairMealy_dual_zero_stem m).2]; rfl
        exact hstep ▸ (discPairMealy.pow (m + 2)).δ_mem_supp_of_mem_supp hf 0
      rw [Mealy.isConnected_iff, SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨Mealy.vecSnoc u₀ false, fun w ↦ ?_⟩
      rw [← (discPairMealy.pow (m + 2)).mem_supp_componentOf_iff]
      change w ∈ D.supp; rw [← Mealy.vecSnoc_vecInit_vecLast w]
      let e := isReversible_discPairMealy.componentFiberEquiv D (ih.reachable u₀ (Mealy.vecInit w))
      let p₀ := e ⟨false, hf⟩; let p₁ := e ⟨true, ht⟩
      have hne : p₀.1 ≠ p₁.1 := fun h ↦ Bool.false_ne_true <| congrArg Subtype.val <|
        e.injective (Subtype.ext h)
      have hcov : Mealy.vecLast w = p₀.1 ∨ Mealy.vecLast w = p₁.1 := by
        revert hne; cases p₀.1 <;> cases p₁.1 <;> cases Mealy.vecLast w <;> decide
      rcases hcov with h0 | h1; exacts [h0 ▸ p₀.2, h1 ▸ p₁.2]

private def encodeDiscPair : List Bool → List (Fin 3)
  | [] => [] | false :: bs => 0 :: 1 :: encodeDiscPair bs
  | true :: bs => 0 :: 2 :: encodeDiscPair bs
private def decodeDiscPair : List (Fin 3) → List Bool
  | _ :: 1 :: rest => false :: decodeDiscPair rest
  | _ :: 2 :: rest => true :: decodeDiscPair rest | _ => []
private theorem encodeDiscPair_length (bs : List Bool) :
    (encodeDiscPair bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl | cons b _ ih => cases b <;> simp [encodeDiscPair, ih, Nat.mul_succ]
private theorem encodeDiscPair_injective : Function.Injective encodeDiscPair :=
  Function.LeftInverse.injective (g := decodeDiscPair) fun bs ↦ by
    induction bs with | nil => rfl | cons b _ ih => cases b <;> exact congrArg (_ :: ·) ih
private theorem figDisc_dual_prodWord_encodeDiscPair (s : List (Fin 3)) (bs : List Bool) :
    figDiscAutomaton.dual.prodWord s (encodeDiscPair bs) =
      encodeDiscPair (discPairMealy.dual.prodWord s bs) := by
  have hst : ∀ (i : Fin 3) (u : List Bool), figDiscAutomaton.dual.prodState i (encodeDiscPair u) =
      encodeDiscPair (discPairMealy.dual.prodState i u) := fun i u ↦ by
    induction u generalizing i with
    | nil => simp [encodeDiscPair]
    | cons b _ ih => cases b <;> fin_cases i <;> simp [encodeDiscPair, discPairMealy, ih]
  induction s generalizing bs with
  | nil => simp | cons _ _ ih => simp only [Mealy.prodWord_cons, hst, ih]
private theorem encodeDiscPair_replicate_false (n : ℕ) :
    encodeDiscPair (List.replicate n false) = wordPow ([0, 1] : List (Fin 3)) n := by
  induction n with
  | zero => simp [encodeDiscPair]
  | succ _ ih => rw [List.replicate_succ, encodeDiscPair, ih, wordPow_succ]; rfl

/-- In `figDiscAutomaton`, `wordPow [0, 1] n` has connected-component cardinality `2 ^ n`. -/
theorem wordComponentSize_figDisc_wordPow_01 (n : ℕ) :
    figDiscAutomaton.wordComponentSize (wordPow [0, 1] n) = 2 ^ n := by
  let L := (wordPow ([0, 1] : List (Fin 3)) n).length
  let emb : List.Vector Bool n → List.Vector (Fin 3) L := fun v ↦
    ⟨encodeDiscPair v.toList, by
      dsimp only [L]; rw [encodeDiscPair_length, v.toList_length, length_wordPow]
      exact mul_comm 2 n⟩
  have hemb_mem : ∀ v : List.Vector Bool n,
      emb v ∈ (figDiscAutomaton.wordComponent (wordPow [0, 1] n)).supp := fun v ↦ by
    rw [Mealy.mem_supp_wordComponent_iff,
      isReversible_figDiscAutomaton.pow_reachable_iff_exists_dual_prodWord]
    let v₀ : List.Vector Bool n := ⟨List.replicate n false, List.length_replicate⟩
    obtain ⟨s, hs⟩ := (isReversible_discPairMealy.pow_reachable_iff_exists_dual_prodWord n v₀ v).mp
      ((isConnected_discPairMealy_pow n).reachable v₀ v)
    refine ⟨s, ?_⟩; rw [Mealy.toList_vecOfList]
    change figDiscAutomaton.dual.prodWord s (wordPow [0, 1] n) = encodeDiscPair v.toList
    rw [← encodeDiscPair_replicate_false, figDisc_dual_prodWord_encodeDiscPair]
    exact congrArg encodeDiscPair hs
  have hemb_surj : ∀ z : (figDiscAutomaton.wordComponent (wordPow [0, 1] n)).supp,
      ∃ v : List.Vector Bool n, emb v = z.1 := fun z ↦ by
    obtain ⟨s, hs⟩ := (isReversible_figDiscAutomaton.pow_reachable_iff_exists_dual_prodWord L _
      z.1).mp ((figDiscAutomaton.mem_supp_wordComponent_iff (wordPow [0, 1] n) z.1).mp z.2)
    let zl : List (Fin 3) := z.1.toList
    have hs' : figDiscAutomaton.dual.prodWord s (wordPow [0, 1] n) = zl := by
      rwa [Mealy.toList_vecOfList] at hs
    rw [← encodeDiscPair_replicate_false, figDisc_dual_prodWord_encodeDiscPair] at hs'
    exact ⟨⟨discPairMealy.dual.prodWord s (List.replicate n false), by simp⟩, vec_ext hs'⟩
  let e := Equiv.ofBijective (fun v : List.Vector Bool n ↦
      (⟨emb v, hemb_mem v⟩ : (figDiscAutomaton.wordComponent (wordPow [0, 1] n)).supp))
    ⟨fun _ _ h ↦ vec_ext (encodeDiscPair_injective (congrArg List.Vector.toList
        (congrArg Subtype.val h))), fun z ↦ let ⟨v, hv⟩ := hemb_surj z; ⟨v, Subtype.ext hv⟩⟩
  rw [Mealy.wordComponentSize_apply, ← Nat.card_congr e,
    Nat.card_congr (Equiv.vectorEquivFin Bool n), Nat.card_fun, natCard_bool, Nat.card_fin]

/-- The tree automorphism `(yx)_*` induced by `[0, 1]` in `figDiscAutomaton` has infinite order. -/
theorem not_isOfFinOrder_figDisc_word_01 :
    ¬ IsOfFinOrder (figDiscAutomaton.wordToTreeAut isInvertible_figDiscAutomaton [0, 1]) := by
  rw [figDiscAutomaton.isOfFinOrder_wordToTreeAut_iff_bounded_wordComponentSize
    isInvertible_figDiscAutomaton isReversible_figDiscAutomaton]
  rintro ⟨B, hB⟩; have hle := hB (B + 1); rw [wordComponentSize_figDisc_wordPow_01] at hle
  have hlt : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self; omega

/-- The product `x_* * y_*` across the two components of `figDiscAutomaton` has infinite order. -/
theorem not_isOfFinOrder_figDisc_mul_zero_one :
    ¬ IsOfFinOrder (figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0 *
      figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1) := by
  let x := figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0
  let y := figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1
  have hxinv : x⁻¹ = x :=
    inv_eq_of_mul_eq_one_right (by simpa only [sq] using figDisc_stateToTreeAut_zero_sq)
  have hyinv : y⁻¹ = y :=
    inv_eq_of_mul_eq_one_right (by simpa only [sq] using figDisc_stateToTreeAut_one_sq)
  have hinv : (x * y)⁻¹ = figDiscAutomaton.wordToTreeAut isInvertible_figDiscAutomaton [0, 1] := by
    rw [mul_inv_rev, hxinv, hyinv]; simp [x, y]
  rw [← isOfFinOrder_inv_iff, hinv]; exact not_isOfFinOrder_figDisc_word_01

/-- The subgroup `⟨x_* * y_*, x_* * z_*⟩` in `figDiscAutomaton` is infinite. -/
theorem infinite_figDisc_closure_products :
    Infinite (Subgroup.closure
      ({figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0 *
          figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 1,
        figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 0 *
          figDiscAutomaton.stateToTreeAut isInvertible_figDiscAutomaton 2} :
        Set (TreeAut (Fin 3)))) :=
  infinite_subgroup_of_not_isOfFinOrder (Subgroup.subset_closure (Or.inl rfl))
    not_isOfFinOrder_figDisc_mul_zero_one

/-- The group generated by the disconnected automaton `figDiscAutomaton` is infinite. -/
theorem infinite_generatedGroup_figDiscAutomaton :
    Infinite (figDiscAutomaton.generatedGroup isInvertible_figDiscAutomaton) :=
  infinite_subgroup_of_not_isOfFinOrder
    (figDiscAutomaton.wordToTreeAut_mem_generatedGroup isInvertible_figDiscAutomaton [0, 1])
    not_isOfFinOrder_figDisc_word_01

end Papers.arxiv_1409_6142

end
