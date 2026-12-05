module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Deák, "Limits of Random Trees",
   arXiv:1401.2521 (v1), https://arxiv.org/abs/1401.2521, DOI:
   https://doi.org/10.1007/s10474-013-0321-0. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Papers.arxiv_1401_2521.Asymptotics
public import Papers.arxiv_1401_2521.ForestDefs

/-!
# Labeled Forest Probabilities via Component Contraction

Formalizes the multinomial fiber-counting lemma, the component-contraction tree bijection, and
Lemma 6 (`\label{forest_prob}`), empty-regime vanishing, uniform `O(n^{c - m})` bounds, and the
tree subgraph expectation formula (Eq. (29), `\label{exp_subtree}`) from Sections 4–5 of Attila
Deák, *Limits of Random Trees* (`arXiv:1401.2521v1`, Acta Math. Hungar. 141 (2013), 185–201).

## Main declarations

- `Papers.«arxiv-1401.2521».deakTreeMeasure_real_hasLabeledForest`,
  `Papers.«arxiv-1401.2521».deakTreeMeasure_real_hasLabeledForest_eq_zero_of_lt`,
  `Papers.«arxiv-1401.2521».forestProb_isBigO`,
  `Papers.«arxiv-1401.2521».exists_const_hasLabeledForest_le`,
  `Papers.«arxiv-1401.2521».integral_forestCount`,
  `Papers.«arxiv-1401.2521».integral_forestCount_tree`
-/

@[expose] public section

namespace Papers.arxiv_1401_2521

open scoped Nat
open MeasureTheory Filter Asymptotics

/-! ### 1. Multinomial Fiber Counting and Component Contraction Bijection -/

section Contraction

private lemma card_fiberMaps_fin {B : Type*} [Fintype B] :
    ∀ (m : ℕ) (r : B → ℕ), m = ∑ b : B, r b →
      Nat.card {f : Fin m → B // ∀ b : B, Nat.card {a : Fin m // f a = b} = r b} =
        Nat.multinomial Finset.univ r
  | 0, r, hsum => by
    have hr0 : ∀ b : B, r b = 0 := fun b ↦
      Finset.sum_eq_zero_iff.mp hsum.symm b (Finset.mem_univ b)
    let instU : Unique {f : Fin 0 → B // ∀ b : B, Nat.card {a : Fin 0 // f a = b} = r b} :=
      { default := ⟨Fin.elim0, fun b ↦ by simp [hr0 b]⟩
        uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x) }
    rw [Nat.card_unique, Nat.multinomial, ← hsum]; simp [hr0]
  | m + 1, r, hsum => by
    classical
    let Cand := {b : B // 0 < r b}
    let Fiber (b : Cand) := {g : Fin m → B // ∀ x : B,
      Nat.card {i : Fin m // g i = x} = Function.update r b.1 (r b.1 - 1) x}
    let Target := {f : Fin (m + 1) → B // ∀ x : B, Nat.card {a : Fin (m + 1) // f a = x} = r x}
    have hcons_card : ∀ (b : B) (g : Fin m → B) (x : B),
        Nat.card {a : Fin (m + 1) // Fin.cons (α := fun _ ↦ B) b g a = x} =
          (if b = x then 1 else 0) + Nat.card {i : Fin m // g i = x} := by
      intro b g x
      by_cases hbx : b = x
      · have hite : (if b = x then 1 else 0) = 1 := by simp [hbx]
        have hLHS : Nat.card {a : Fin (m + 1) // Fin.cons (α := fun _ ↦ B) b g a = x} =
            Nat.card (Unit ⊕ {i : Fin m // g i = x}) :=
          Nat.card_congr
            { toFun := fun ⟨a, ha⟩ ↦ Fin.cases (fun _ ↦ .inl ())
                (fun i hi ↦ .inr ⟨i, hi⟩) a ha
              invFun := fun y ↦ match y with
                | .inl _ => ⟨0, by simp [hbx]⟩
                | .inr ⟨i, hi⟩ => ⟨i.succ, by simpa using hi⟩
              left_inv := fun ⟨a, ha⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) a ha
              right_inv := fun y ↦ match y with
                | .inl () => rfl
                | .inr ⟨_, _⟩ => rfl }
        rw [hite, hLHS, Nat.card_sum, @Nat.card_unique Unit _]
      · have hite : (if b = x then 1 else 0) = 0 := by simp [hbx]
        rw [hite, zero_add]
        refine Nat.card_congr
          { toFun := fun ⟨a, ha⟩ ↦ Fin.cases (fun h0 ↦ absurd (by simpa using h0) hbx)
              (fun i hi ↦ ⟨i, hi⟩) a ha
            invFun := fun ⟨i, hi⟩ ↦ ⟨i.succ, by simpa using hi⟩
            left_inv := fun ⟨a, ha⟩ ↦
              Fin.cases (fun h0 ↦ absurd (by simpa using h0) hbx) (fun _ _ ↦ rfl) a ha
            right_inv := fun ⟨_, _⟩ ↦ rfl }
    have heq : Target ≃ Σ b : Cand, Fiber b :=
      { toFun := fun f ↦
          let b0 : B := f.1 0
          have hb0 : 0 < r b0 := by
            rw [← f.2 b0, Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨0, rfl⟩⟩
          ⟨⟨b0, hb0⟩, ⟨Fin.tail f.1, fun x ↦ by
            have h1 := f.2 x
            have hcons : f.1 = Fin.cons (α := fun _ ↦ B) b0 (Fin.tail f.1) :=
              (Fin.cons_self_tail f.1).symm
            have h2 := hcons_card b0 (Fin.tail f.1) x
            have h1' : Nat.card {a : Fin (m + 1) //
                Fin.cons (α := fun _ ↦ B) b0 (Fin.tail f.1) a = x} = r x := by
              rw [← hcons]; exact h1
            rw [h1'] at h2
            by_cases hbx : b0 = x
            · subst hbx
              simp only [↓reduceIte] at h2
              change _ = Function.update r b0 (r b0 - 1) b0
              rw [Function.update_self]
              have hle : 1 ≤ r b0 := hb0
              have heq1 : 1 + Nat.card {i : Fin m // Fin.tail f.1 i = b0} = r b0 := h2.symm
              change Nat.card {i : Fin m // Fin.tail f.1 i = b0} = r b0 - 1
              omega
            · change _ = Function.update r b0 (r b0 - 1) x
              rw [Function.update_of_ne (Ne.symm hbx)]
              simp only [hbx, ↓reduceIte, zero_add] at h2
              exact h2.symm⟩⟩
        invFun := fun ⟨b, g⟩ ↦ ⟨Fin.cons b.1 g.1, fun x ↦ by
          rw [hcons_card]
          by_cases hbx : b.1 = x
          · subst hbx; have h2 := g.2 b.1; rw [Function.update_self] at h2
            simp only [↓reduceIte]; have hb := b.2; omega
          · have h2 := g.2 x; rw [Function.update_of_ne (Ne.symm hbx)] at h2
            simp only [hbx, ↓reduceIte, zero_add]; exact h2⟩
        left_inv := fun f ↦ Subtype.ext (Fin.cons_self_tail f.1)
        right_inv := fun ⟨b, g⟩ ↦ by
          dsimp only
          have hb0 : Fin.cons (α := fun _ ↦ B) b.1 g.1 0 = b.1 := rfl
          refine Sigma.ext (Subtype.ext hb0) ?_
          rw [Subtype.heq_iff_coe_eq (fun x ↦ by simp [hb0])]
          change Fin.tail (Fin.cons (α := fun _ ↦ B) b.1 g.1) = g.1
          ext i; rfl }
    have hupd_sum : ∀ b : Cand, ∑ x : B, Function.update r b.1 (r b.1 - 1) x = m := fun b ↦ by
      have h1 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ b.1)
      have h2 := Finset.add_sum_erase Finset.univ (Function.update r b.1 (r b.1 - 1))
        (Finset.mem_univ b.1)
      have her : ∑ x ∈ Finset.univ.erase b.1, Function.update r b.1 (r b.1 - 1) x =
          ∑ x ∈ Finset.univ.erase b.1, r x :=
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
      rw [Function.update_self, her] at h2; have hb := b.2; omega
    rw [Nat.card_congr heq, Nat.card_sigma]
    have hih : ∀ b : Cand, Nat.card (Fiber b) =
        Nat.multinomial Finset.univ (Function.update r b.1 (r b.1 - 1)) := fun b ↦
      card_fiberMaps_fin m (Function.update r b.1 (r b.1 - 1)) (hupd_sum b).symm
    have hsum_eq : ∑ b : Cand, Nat.card (Fiber b) =
        ∑ b : Cand, Nat.multinomial Finset.univ (Function.update r b.1 (r b.1 - 1)) :=
      Finset.sum_congr rfl fun b _ ↦ hih b
    rw [hsum_eq]
    have hpos : 0 < ∏ x ∈ (Finset.univ : Finset B), (r x)! :=
      Finset.prod_pos fun x _ ↦ Nat.factorial_pos (r x)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    rw [Nat.multinomial_spec, ← hsum, Finset.mul_sum]
    have hterm : ∀ b : Cand,
        (∏ x : B, (r x)!) * Nat.multinomial Finset.univ (Function.update r b.1 (r b.1 - 1)) =
          r b.1 * m ! := fun b ↦ by
      have hp1 := Finset.mul_prod_erase Finset.univ (fun x : B ↦ (r x)!) (Finset.mem_univ b.1)
      have hp2 := Finset.mul_prod_erase Finset.univ
        (fun x : B ↦ (Function.update r b.1 (r b.1 - 1) x)!) (Finset.mem_univ b.1)
      have her : ∏ x ∈ Finset.univ.erase b.1, (Function.update r b.1 (r b.1 - 1) x)! =
          ∏ x ∈ Finset.univ.erase b.1, (r x)! :=
        Finset.prod_congr rfl fun x hx ↦
          congrArg Nat.factorial (Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _)
      have hbfac : (r b.1)! = r b.1 * (r b.1 - 1)! := by
        have h1 := Nat.sub_add_cancel b.2; conv_lhs => rw [← h1, Nat.factorial_succ, h1]
      rw [Function.update_self, her] at hp2
      have hfac_eq : ∏ x : B, (r x)! =
          r b.1 * ∏ x : B, (Function.update r b.1 (r b.1 - 1) x)! := by
        rw [← hp1, ← hp2, hbfac, mul_assoc]
      rw [hfac_eq, mul_assoc, Nat.multinomial_spec, hupd_sum b]
    change ∑ b : Cand, (∏ x : B, (r x)!) *
      Nat.multinomial Finset.univ (Function.update r b.1 (r b.1 - 1)) = _
    simp_rw [hterm]
    rw [← Finset.sum_subtype (Finset.univ.filter fun b : B ↦ 0 < r b)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) (fun b ↦ r b * m !)]
    have hsub : ∑ b ∈ Finset.univ.filter (fun b : B ↦ 0 < r b), r b * m ! = ∑ b : B, r b * m ! :=
      Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ by
        rw [Finset.mem_filter] at hb
        have hb0 : r b = 0 := by by_contra hne; exact hb ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
        rw [hb0, zero_mul]
    rw [hsub, ← Finset.sum_mul, ← hsum, Nat.factorial_succ]

private lemma card_fiberMaps_eq_multinomial {A B : Type*} [Fintype A] [Fintype B]
    (r : B → ℕ) (hsum : Fintype.card A = ∑ b : B, r b) :
    Nat.card {f : A → B // ∀ b : B, Nat.card {a : A // f a = b} = r b} =
      Nat.multinomial Finset.univ r := by
  classical
  let e := Fintype.equivFin A
  rw [← card_fiberMaps_fin (Fintype.card A) r hsum]
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨fun i ↦ f.1 (e.symm i), fun b ↦ ?_⟩
      invFun := fun g ↦ ⟨fun a ↦ g.1 (e a), fun b ↦ ?_⟩
      left_inv := fun f ↦ Subtype.ext (funext fun a ↦ by simp [e])
      right_inv := fun g ↦ Subtype.ext (funext fun i ↦ by simp [e]) }
  · rw [← f.2 b]
    exact Nat.card_congr ⟨fun i ↦ ⟨e.symm i.1, i.2⟩, fun a ↦ ⟨e a.1, by simp [a.2]⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  · rw [← g.2 b]
    exact Nat.card_congr ⟨fun a ↦ ⟨e a.1, a.2⟩, fun i ↦ ⟨e.symm i.1, by simp [i.2]⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩

private lemma prod_split_range {n m : ℕ} (s : Fin m ↪ Fin n) (f : Fin n → ℕ) :
    ∏ v : Fin n, f v = (∏ i : Fin m, f (s i)) * ∏ w : {v : Fin n // v ∉ Set.range s}, f w.1 := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Set.range s) f]
  congr 1
  · have himg : Finset.univ.filter (· ∈ Set.range s) = Finset.univ.image s := by ext v; simp
    rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ s.injective h)]
  · exact Finset.prod_subtype (Finset.univ.filter (· ∉ Set.range s))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) f

private abbrev ContractVert {n m : ℕ} (F : SimpleGraph (Fin m)) (s : Fin m ↪ Fin n) : Type :=
  F.ConnectedComponent ⊕ {v : Fin n // v ∉ Set.range s}

private noncomputable def qMap {n m : ℕ} (F : SimpleGraph (Fin m)) (s : Fin m ↪ Fin n)
    (u : Fin n) : ContractVert F s := by
  classical
  exact if hu : u ∈ Set.range s then Sum.inl (F.connectedComponentMk (Classical.choose hu))
  else Sum.inr ⟨u, hu⟩

private lemma qMap_emb {n m : ℕ} (F : SimpleGraph (Fin m)) (s : Fin m ↪ Fin n) (i : Fin m) :
    qMap F s (s i) = .inl (F.connectedComponentMk i) := by
  classical
  have hmem : s i ∈ Set.range s := ⟨i, rfl⟩
  simp only [qMap, hmem, ↓reduceDIte]; rw [s.injective (Classical.choose_spec hmem)]

private lemma qMap_notMem {n m : ℕ} (F : SimpleGraph (Fin m)) (s : Fin m ↪ Fin n)
    {u : Fin n} (hu : u ∉ Set.range s) : qMap F s u = .inr ⟨u, hu⟩ := by
  classical simp [qMap, hu]

private lemma qMap_eq_inl_iff {n m : ℕ} {F : SimpleGraph (Fin m)} {s : Fin m ↪ Fin n}
    {u : Fin n} {C : F.ConnectedComponent} :
    qMap F s u = .inl C ↔ ∃ i : Fin m, s i = u ∧ F.connectedComponentMk i = C := by
  classical
  by_cases hu : u ∈ Set.range s
  · obtain ⟨i, rfl⟩ := hu; rw [qMap_emb]
    refine ⟨fun h ↦ ⟨i, rfl, Sum.inl.inj h⟩, ?_⟩
    rintro ⟨j, hj, hC⟩; rw [s.injective hj] at hC; exact congrArg Sum.inl hC
  · rw [qMap_notMem F s hu]
    refine ⟨fun h ↦ absurd h (by simp), ?_⟩
    rintro ⟨i, rfl, _⟩; exact absurd ⟨i, rfl⟩ hu

private lemma qMap_eq_inr_iff {n m : ℕ} {F : SimpleGraph (Fin m)} {s : Fin m ↪ Fin n}
    {u : Fin n} {w : {v : Fin n // v ∉ Set.range s}} : qMap F s u = .inr w ↔ u = w.1 := by
  classical
  by_cases hu : u ∈ Set.range s
  · obtain ⟨i, rfl⟩ := hu; rw [qMap_emb]
    exact ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd (h ▸ ⟨i, rfl⟩) w.2⟩
  · rw [qMap_notMem F s hu]
    exact ⟨fun h ↦ congrArg Subtype.val (Sum.inr.inj h), fun h ↦ by cases w; simp_all⟩

private lemma qMap_surjective {n m : ℕ} (F : SimpleGraph (Fin m)) (s : Fin m ↪ Fin n) :
    Function.Surjective (qMap F s) := by
  rintro (C | w)
  · obtain ⟨i, rfl⟩ := Quot.exists_rep C; exact ⟨s i, qMap_emb F s i⟩
  · exact ⟨w.1, qMap_notMem F s w.2⟩

private lemma card_contractVert {n m : ℕ} (F : SimpleGraph (Fin m)) (s : Fin m ↪ Fin n) :
    Nat.card (ContractVert F s) = Nat.card F.ConnectedComponent + (n - m) := by
  classical
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := {v : Fin n // v ∉ Set.range s}),
    card_compl_range s]

private lemma walk_adj_of_length_eq_one {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hl : p.length = 1) : G.Adj u v := by
  cases p with
  | nil => simp at hl
  | cons h rest => cases rest with | nil => exact h | cons _ _ => simp at hl

private lemma hasLabeledForest_adj_same_comp {n m : ℕ} {F : SimpleGraph (Fin m)}
    {r : Fin m → ℕ} {s : Fin m ↪ Fin n} {T : LabeledTree n}
    (hFT : HasLabeledForest F r s T) {i j : Fin m}
    (hcomp : F.connectedComponentMk i = F.connectedComponentMk j) :
    T.1.Adj (s i) (s j) ↔ F.Adj i j := by
  refine ⟨fun hadj ↦ ?_, hFT.1 i j⟩
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hcomp
  let q := p.toPath; let sHom : F →g T.1 := ⟨s, fun {_ _} h ↦ hFT.1 _ _ h⟩
  have heq : (⟨q.val.map sHom, q.isPath.map s.injective⟩ : T.1.Path (s i) (s j)) =
      SimpleGraph.Path.singleton hadj := (T.2.isAcyclic.subsingleton_path (s i) (s j)).elim _ _
  have hlen : q.val.length = 1 := by
    have hl := congrArg (fun x : T.1.Path (s i) (s j) ↦ x.val.length) heq
    simpa [sHom] using hl
  exact walk_adj_of_length_eq_one q.val hlen

private lemma hasLabeledForest_same_fiber_walk {n m : ℕ} {F : SimpleGraph (Fin m)}
    {r : Fin m → ℕ} {s : Fin m ↪ Fin n} {T : LabeledTree n}
    (hFT : HasLabeledForest F r s T) {u₁ u₂ : Fin n} (hq : qMap F s u₁ = qMap F s u₂) :
    ∃ p : T.1.Walk u₁ u₂, ∀ z ∈ p.support, qMap F s z = qMap F s u₁ := by
  classical
  by_cases hu₁ : u₁ ∈ Set.range s
  · obtain ⟨i, rfl⟩ := hu₁; rw [qMap_emb] at hq
    obtain ⟨j, rfl, hcomp⟩ := qMap_eq_inl_iff.mp hq.symm
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hcomp.symm
    refine ⟨p.map ⟨s, fun {_ _} h ↦ hFT.1 _ _ h⟩, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨k, hk, rfl⟩ := hz
    change qMap F s (s k) = qMap F s (s i); rw [qMap_emb, qMap_emb]
    exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr ⟨(p.takeUntil k hk).reverse⟩)
  · have hu2 : u₂ = u₁ := qMap_eq_inr_iff.mp (hq.symm.trans (qMap_notMem F s hu₁)); subst hu2
    exact ⟨.nil, fun z hz ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]⟩

private lemma sym2_mem_edges_iff_endpoints {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (hmem : s(x, y) ∈ p.edges) : x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => simp at hmem
  | @cons _ _ _ _ rest ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with hEq | hmem
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨SimpleGraph.Walk.start_mem_support _,
          SimpleGraph.Walk.support_subset_support_cons _ _ rest.start_mem_support⟩
      · exact ⟨SimpleGraph.Walk.support_subset_support_cons _ _ rest.start_mem_support,
          SimpleGraph.Walk.start_mem_support _⟩
    · obtain ⟨hx, hy⟩ := ih hmem
      exact ⟨SimpleGraph.Walk.support_subset_support_cons _ _ hx,
        SimpleGraph.Walk.support_subset_support_cons _ _ hy⟩

private lemma hasLabeledForest_unique_cross_edge {n m : ℕ} {F : SimpleGraph (Fin m)}
    {r : Fin m → ℕ} {s : Fin m ↪ Fin n} {T : LabeledTree n}
    (hFT : HasLabeledForest F r s T) {u₁ u₂ v₁ v₂ : Fin n}
    (hu : qMap F s u₁ = qMap F s u₂) (hv : qMap F s v₁ = qMap F s v₂)
    (huv : qMap F s u₁ ≠ qMap F s v₁) (hadj₁ : T.1.Adj u₁ v₁) (hadj₂ : T.1.Adj u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  by_contra hne
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp T.2.isAcyclic hadj₁
  rw [SimpleGraph.isBridge_iff] at hbr
  obtain ⟨pu, hpu⟩ := hasLabeledForest_same_fiber_walk hFT hu
  obtain ⟨pv, hpv⟩ := hasLabeledForest_same_fiber_walk hFT hv.symm
  let p : T.1.Walk u₁ v₁ := pu.append (.cons hadj₂ pv)
  have hnot : s(u₁, v₁) ∉ p.edges := by
    intro hmem; rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons,
      List.mem_cons] at hmem
    rcases hmem with hmem | hEq | hmem
    · obtain ⟨hu1, hv1⟩ := sym2_mem_edges_iff_endpoints pu hmem
      have hb : qMap F s v₁ = qMap F s u₁ := hpu v₁ hv1
      exact huv hb.symm
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
      · exact huv hu
    · obtain ⟨hu1, hv1⟩ := sym2_mem_edges_iff_endpoints pv hmem
      have h1 : qMap F s u₁ = qMap F s v₂ := hpv u₁ hu1
      have h2 : qMap F s v₁ = qMap F s v₂ := hpv v₁ hv1
      exact huv (h1.trans h2.symm)
  refine hbr ⟨p.transfer (T.1.deleteEdges {s(u₁, v₁)}) fun e he ↦ ?_⟩
  rw [SimpleGraph.edgeSet_deleteEdges]
  exact ⟨p.edges_subset_edgeSet he, fun hmem ↦ hnot (Set.mem_singleton_iff.mp hmem ▸ he)⟩

private lemma edgeSet_ncard_of_contraction {n m : ℕ} {F : SimpleGraph (Fin m)}
    {s : Fin m ↪ Fin n} (H : SimpleGraph (Fin n)) (G : SimpleGraph (ContractVert F s))
    (hsub : ∀ i j : Fin m, F.Adj i j → H.Adj (s i) (s j))
    (hind : ∀ i j : Fin m, F.connectedComponentMk i = F.connectedComponentMk j →
      H.Adj (s i) (s j) → F.Adj i j)
    (hG : ∀ x y : ContractVert F s, G.Adj x y ↔
      x ≠ y ∧ ∃ u v : Fin n, qMap F s u = x ∧ qMap F s v = y ∧ H.Adj u v)
    (huniq : ∀ {u₁ u₂ v₁ v₂ : Fin n}, qMap F s u₁ = qMap F s u₂ → qMap F s v₁ = qMap F s v₂ →
      qMap F s u₁ ≠ qMap F s v₁ → H.Adj u₁ v₁ → H.Adj u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    Nat.card F.edgeSet + Nat.card G.edgeSet = Nat.card H.edgeSet := by
  classical
  let pickEdge (e : G.edgeSet) : Fin n × Fin n :=
    let xy := Quot.out (r := Sym2.Rel (ContractVert F s)) e.1
    let h := (hG xy.1 xy.2).mp (by
      have he : e.1 = s(xy.1, xy.2) := (Quot.out_eq e.1).symm
      have hm := e.2
      rwa [he] at hm)
    (Classical.choose h.2, Classical.choose (Classical.choose_spec h.2))
  have hpick (e : G.edgeSet) :
      H.Adj (pickEdge e).1 (pickEdge e).2 ∧ qMap F s (pickEdge e).1 ≠ qMap F s (pickEdge e).2 ∧
        s(qMap F s (pickEdge e).1, qMap F s (pickEdge e).2) = e.1 := by
    let xy := Quot.out (r := Sym2.Rel (ContractVert F s)) e.1
    have h := (hG xy.1 xy.2).mp (by
      have he : e.1 = s(xy.1, xy.2) := (Quot.out_eq e.1).symm
      have hm := e.2
      rwa [he] at hm)
    obtain ⟨hu, hv, hadj⟩ := Classical.choose_spec (Classical.choose_spec h.2)
    exact ⟨hadj, by rw [hu, hv]; exact h.1, by rw [hu, hv]; exact Quot.out_eq e.1⟩
  let fn : F.edgeSet ⊕ G.edgeSet → H.edgeSet
    | .inl e => ⟨e.1.map s, Sym2.ind (fun i j hij ↦ hsub i j hij) e.1 e.2⟩
    | .inr e => ⟨s((pickEdge e).1, (pickEdge e).2), (hpick e).1⟩
  have hdiag : ∀ e₁ : F.edgeSet, ((e₁.1.map s).map (qMap F s)).IsDiag := fun e₁ ↦ by
    obtain ⟨⟨i, j⟩, hij⟩ := Quot.exists_rep e₁.1
    change s(i, j) = e₁.1 at hij
    rw [← hij, Sym2.map_mk, Sym2.map_mk, qMap_emb, qMap_emb,
      SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (hij ▸ e₁.2)),
      Sym2.mk_isDiag_iff]
  have hbij : Function.Bijective fn := by
    refine ⟨?_, ?_⟩
    · rintro (e₁ | e₁) (e₂ | e₂) heq
      · exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective s.injective (Subtype.mk.inj heq)))
      · exfalso; have hd := hdiag e₁
        have hmap := congrArg (Sym2.map (qMap F s)) (Subtype.mk.inj heq)
        change Sym2.map (qMap F s) (e₁.1.map s) = _ at hmap
        rw [hmap, Sym2.map_mk, Sym2.mk_isDiag_iff] at hd; exact (hpick e₂).2.1 hd
      · exfalso; have hd := hdiag e₂
        have hmap := congrArg (Sym2.map (qMap F s)) (Subtype.mk.inj heq).symm
        change Sym2.map (qMap F s) (e₂.1.map s) = _ at hmap
        rw [hmap, Sym2.map_mk, Sym2.mk_isDiag_iff] at hd; exact (hpick e₁).2.1 hd
      · apply congrArg Sum.inr; apply Subtype.ext
        have hmap := congrArg (Sym2.map (qMap F s)) (Subtype.mk.inj heq)
        change Sym2.map (qMap F s) s((pickEdge e₁).1, (pickEdge e₁).2) =
          Sym2.map (qMap F s) s((pickEdge e₂).1, (pickEdge e₂).2) at hmap
        rw [Sym2.map_mk, Sym2.map_mk, (hpick e₁).2.2, (hpick e₂).2.2] at hmap; exact hmap
    · rintro ⟨e, he⟩; obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
      have hadj : H.Adj u v := he
      by_cases hq : qMap F s u = qMap F s v
      · have hu : u ∈ Set.range s := by
          by_contra hnu
          exact hadj.ne (qMap_eq_inr_iff.mp (hq.symm.trans (qMap_notMem F s hnu))).symm
        obtain ⟨i, rfl⟩ := hu; rw [qMap_emb] at hq
        obtain ⟨j, rfl, hcomp⟩ := qMap_eq_inl_iff.mp hq.symm
        exact ⟨.inl ⟨s(i, j), hind i j hcomp.symm hadj⟩, Subtype.ext (Sym2.map_mk s i j)⟩
      · let eG : G.edgeSet := ⟨s(qMap F s u, qMap F s v), (hG _ _).mpr ⟨hq, u, v, rfl, rfl, hadj⟩⟩
        refine ⟨.inr eG, ?_⟩
        obtain ⟨hadj', hne', hpair⟩ := hpick eG
        change s(qMap F s (pickEdge eG).1, qMap F s (pickEdge eG).2) =
          s(qMap F s u, qMap F s v) at hpair
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu12 := huniq h1 h2 hne' hadj' hadj
          exact Subtype.ext (congrArg₂ (fun a b ↦ s(a, b)) hu12.1 hu12.2)
        · have hu12 := huniq h1 h2 hne' hadj' hadj.symm
          exact Subtype.ext ((congrArg₂ (fun a b ↦ s(a, b)) hu12.1 hu12.2).trans Sym2.eq_swap)
  rw [← Nat.card_sum, Nat.card_congr (Equiv.ofBijective fn hbij)]

private lemma card_emb_neighbor_same_comp {n m : ℕ} {F : SimpleGraph (Fin m)}
    {s : Fin m ↪ Fin n} (H : SimpleGraph (Fin n)) (i : Fin m)
    (hsub : ∀ a b : Fin m, F.Adj a b → H.Adj (s a) (s b))
    (hind : ∀ j : Fin m, F.connectedComponentMk i = F.connectedComponentMk j →
      H.Adj (s i) (s j) → F.Adj i j) :
    Nat.card {v : Fin n // H.Adj (s i) v ∧ qMap F s v = .inl (F.connectedComponentMk i)} =
      (F.neighborSet i).ncard := by
  rw [← Nat.card_coe_set_eq]
  let fwd : {v : Fin n // H.Adj (s i) v ∧ qMap F s v = .inl (F.connectedComponentMk i)} →
      ↑(F.neighborSet i) :=
    fun v ↦ ⟨Classical.choose (qMap_eq_inl_iff.mp v.2.2), by
      have hspec := Classical.choose_spec (qMap_eq_inl_iff.mp v.2.2)
      rw [SimpleGraph.mem_neighborSet]
      exact hind _ hspec.2.symm (hspec.1.symm ▸ v.2.1)⟩
  let bwd : ↑(F.neighborSet i) →
      {v : Fin n // H.Adj (s i) v ∧ qMap F s v = .inl (F.connectedComponentMk i)} :=
    fun j ↦ ⟨s j.1, hsub i j.1 j.2, by
      rw [qMap_emb]
      exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr j.2.reachable.symm)⟩
  refine Nat.card_congr
    { toFun := fwd
      invFun := bwd
      left_inv := fun v ↦ Subtype.ext (Classical.choose_spec (qMap_eq_inl_iff.mp v.2.2)).1
      right_inv := fun j ↦ Subtype.ext (s.injective <| by
        have hq : qMap F s (bwd j).1 = .inl (F.connectedComponentMk i) := (bwd j).2.2
        exact (Classical.choose_spec (qMap_eq_inl_iff.mp hq)).1) }

private lemma ncard_neighborSet_inr_of_contraction {n m : ℕ} {F : SimpleGraph (Fin m)}
    {s : Fin m ↪ Fin n} (H : SimpleGraph (Fin n)) (G : SimpleGraph (ContractVert F s))
    (w : {v : Fin n // v ∉ Set.range s})
    (hG : ∀ x y : ContractVert F s, G.Adj x y ↔
      x ≠ y ∧ ∃ u v : Fin n, qMap F s u = x ∧ qMap F s v = y ∧ H.Adj u v)
    (huniq : ∀ {u₁ u₂ v₁ v₂ : Fin n}, qMap F s u₁ = qMap F s u₂ → qMap F s v₁ = qMap F s v₂ →
      qMap F s u₁ ≠ qMap F s v₁ → H.Adj u₁ v₁ → H.Adj u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂) :
    (G.neighborSet (.inr w)).ncard = (H.neighborSet w.1).ncard := by
  let pickV (y : G.neighborSet (.inr w)) : Fin n × Fin n :=
    let h := (hG (.inr w) y.1).mp y.2
    (Classical.choose h.2, Classical.choose (Classical.choose_spec h.2))
  have hpickV (y : G.neighborSet (.inr w)) :
      qMap F s (pickV y).1 = .inr w ∧ qMap F s (pickV y).2 = y.1 ∧
        H.Adj (pickV y).1 (pickV y).2 :=
    Classical.choose_spec (Classical.choose_spec ((hG (.inr w) y.1).mp y.2).2)
  have hbij : ∃ f : G.neighborSet (.inr w) → H.neighborSet w.1, Function.Bijective f := by
    refine ⟨fun y ↦ ⟨(pickV y).2, ?_⟩, ?_, ?_⟩
    · have hp := hpickV y
      rw [SimpleGraph.mem_neighborSet, ← qMap_eq_inr_iff.mp hp.1]; exact hp.2.2
    · intro y₁ y₂ heq
      exact Subtype.ext (by rw [← (hpickV y₁).2.1, ← (hpickV y₂).2.1, Subtype.mk.inj heq])
    · intro v
      let y : G.neighborSet (.inr w) := ⟨qMap F s v.1, (hG (.inr w) (qMap F s v.1)).mpr
        ⟨fun h ↦ v.2.ne (qMap_eq_inr_iff.mp h.symm).symm, w.1, v.1, qMap_notMem F s w.2, rfl, v.2⟩⟩
      have hp := hpickV y
      have hu := huniq (hp.1.trans (qMap_notMem F s w.2).symm) hp.2.1
        (by rw [hp.1, hp.2.1]; exact ((hG (.inr w) y.1).mp y.2).1) hp.2.2 v.2
      exact ⟨y, Subtype.ext hu.2⟩
  obtain ⟨f, hf⟩ := hbij
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hf), Nat.card_coe_set_eq]

private abbrev CompVert {m : ℕ} (F : SimpleGraph (Fin m)) (C : F.ConnectedComponent) : Type :=
  {i : Fin m // F.connectedComponentMk i = C}

private noncomputable def compRem {m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (C : F.ConnectedComponent) : ℕ :=
  let _ : Fintype (CompVert F C) := Fintype.ofFinite _
  ∑ i : CompVert F C, r i.1

private lemma compRem_eq_filter {m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ)
    (C : F.ConnectedComponent) :
    compRem F r C =
      ∑ j ∈ @Finset.filter (Fin m) (fun j ↦ F.connectedComponentMk j = C)
        (Classical.decPred _) Finset.univ, r j := by
  classical
  let inst : Fintype (CompVert F C) := Fintype.ofFinite _
  change (∑ i : CompVert F C, r i.1) = _
  rw [Finset.sum_subtype (Finset.univ.filter fun j ↦ F.connectedComponentMk j = C)
    (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))) r]

private lemma sum_compRem {m : ℕ} (F : SimpleGraph (Fin m)) (r : Fin m → ℕ) :
    (let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
    ∑ C : F.ConnectedComponent, compRem F r C) = ∑ i : Fin m, r i := by
  classical
  let inst : Fintype F.ConnectedComponent := Fintype.ofFinite _
  simp_rw [compRem_eq_filter]
  exact Finset.sum_fiberwise Finset.univ F.connectedComponentMk r

private lemma contractTree_count_eq {n m : ℕ} (hn : 2 ≤ n) (hm : m < n)
    (F : SimpleGraph (Fin m)) (hF : F.IsAcyclic) (r : Fin m → ℕ) (s : Fin m ↪ Fin n)
    {d : Fin n → ℕ} (hds : ∀ i : Fin m, d (s i) = (F.neighborSet i).ncard + r i) :
    Nat.card {T : LabeledTree n // HasLabeledForest F r s T ∧ ∀ v : Fin n, treeDeg T v = d v} =
      Nat.card {G : SimpleGraph (ContractVert F s) // G.IsTree ∧
        ∀ x, (G.neighborSet x).ncard =
          Sum.elim (compRem F r) (fun w : {v : Fin n // v ∉ Set.range s} ↦ d w.1) x} *
        (let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
        ∏ C : F.ConnectedComponent,
          let _ : Fintype (CompVert F C) := Fintype.ofFinite _
          Nat.multinomial Finset.univ (fun j : CompVert F C ↦ r j.1)) := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (ContractVert F s) := by
    by_cases hm0 : m = 0
    · refine ⟨.inr ⟨⟨0, by omega⟩, ?_⟩⟩
      rintro ⟨i, _⟩; exact absurd i.isLt (by omega)
    · exact ⟨.inl (F.connectedComponentMk ⟨0, Nat.pos_of_ne_zero hm0⟩)⟩
  let instVC : Fintype (ContractVert F s) := Fintype.ofFinite _
  let instC : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let dC : ContractVert F s → ℕ :=
    Sum.elim (compRem F r) (fun w : {v : Fin n // v ∉ Set.range s} ↦ d w.1)
  let LHS := {T : LabeledTree n // HasLabeledForest F r s T ∧ ∀ v : Fin n, treeDeg T v = d v}
  let Base := {G : SimpleGraph (ContractVert F s) // G.IsTree ∧ ∀ x, (G.neighborSet x).ncard = dC x}
  let Attach (G : Base) :=
    ∀ C : F.ConnectedComponent,
      {f : G.1.neighborSet (.inl C) → CompVert F C //
        ∀ j : CompVert F C, Nat.card {y : G.1.neighborSet (.inl C) // f y = j} = r j.1}
  let fwdBase (T : LHS) : SimpleGraph (ContractVert F s) :=
    { Adj := fun x y ↦ x ≠ y ∧ ∃ u v : Fin n, qMap F s u = x ∧ qMap F s v = y ∧ T.1.1.Adj u v
      symm := ⟨by rintro x y ⟨hne, u, v, hu, hv, hadj⟩; exact ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hfwdBase_tree (T : LHS) : (fwdBase T).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.Connected.mk fun x y ↦ ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := qMap_surjective F s x; obtain ⟨v, rfl⟩ := qMap_surjective F s y
      obtain ⟨p⟩ := T.1.2.connected u v
      have hwalk : ∀ {a b : Fin n},
          T.1.1.Walk a b → (fwdBase T).Walk (qMap F s a) (qMap F s b) := by
        intro a b q; induction q with
        | nil => exact .nil
        | @cons a c b hac _ ih =>
          by_cases hq : qMap F s a = qMap F s c
          · exact ih.copy hq.symm rfl
          · exact .cons ⟨hq, a, c, rfl, rfl, hac⟩ ih
      exact ⟨hwalk p⟩
    · have he := edgeSet_ncard_of_contraction T.1.1 (fwdBase T) T.2.1.1
        (fun i j hc hadj ↦ (hasLabeledForest_adj_same_comp T.2.1 hc).mp hadj)
        (fun _ _ ↦ Iff.rfl) (hasLabeledForest_unique_cross_edge T.2.1)
      have hT := T.1.2.ncard_edgeSet_add_one
      have hF' := hF.ncard_edgeSet_add_card_connectedComponent
      rw [Nat.card_fin] at hT hF'
      have hT_nc : T.1.1.edgeSet.ncard = Nat.card T.1.1.edgeSet := Set.ncard_def _
      have hF_nc : F.edgeSet.ncard = Nat.card F.edgeSet := Set.ncard_def _
      have hFc := card_connectedComponent_le F
      change Nat.card ↑(fwdBase T).edgeSet + 1 = Nat.card (ContractVert F s)
      rw [card_contractVert F s]; omega
  let pickAdj (T : LHS) {x y : ContractVert F s} (h : (fwdBase T).Adj x y) : Fin n × Fin n :=
    (Classical.choose h.2, Classical.choose (Classical.choose_spec h.2))
  have hpickAdj_spec (T : LHS) {x y : ContractVert F s} (h : (fwdBase T).Adj x y) :
      qMap F s (pickAdj T h).1 = x ∧ qMap F s (pickAdj T h).2 = y ∧
        T.1.1.Adj (pickAdj T h).1 (pickAdj T h).2 :=
    Classical.choose_spec (Classical.choose_spec h.2)
  let fwdAttach (T : LHS) (C : F.ConnectedComponent) (y : (fwdBase T).neighborSet (.inl C)) :
      CompVert F C :=
    have hq : qMap F s (pickAdj T y.2).1 = .inl C := (hpickAdj_spec T y.2).1
    ⟨Classical.choose (qMap_eq_inl_iff.mp hq), (Classical.choose_spec (qMap_eq_inl_iff.mp hq)).2⟩
  have hfwdAttach_spec (T : LHS) (C : F.ConnectedComponent) (y : (fwdBase T).neighborSet (.inl C)) :
      s (fwdAttach T C y).1 = (pickAdj T y.2).1 :=
    (Classical.choose_spec (qMap_eq_inl_iff.mp (hpickAdj_spec T y.2).1)).1
  have hfwdAttach_card (T : LHS) (C : F.ConnectedComponent) (j : CompVert F C) :
      Nat.card {y : (fwdBase T).neighborSet (.inl C) // fwdAttach T C y = j} = r j.1 := by
    have hin := card_emb_neighbor_same_comp T.1.1 j.1 T.2.1.1
      (fun k hk ↦ (hasLabeledForest_adj_same_comp T.2.1 hk).mp)
    rw [j.2] at hin
    have hout : Nat.card {v : Fin n // T.1.1.Adj (s j.1) v ∧ qMap F s v ≠ .inl C} = r j.1 := by
      let S₁ := {v : Fin n // T.1.1.Adj (s j.1) v ∧ qMap F s v = .inl C}
      let S₂ := {v : Fin n // T.1.1.Adj (s j.1) v ∧ qMap F s v ≠ .inl C}
      have hsum : Nat.card S₁ + Nat.card S₂ = Nat.card {v : Fin n // T.1.1.Adj (s j.1) v} := by
        rw [← Nat.card_sum]
        refine Nat.card_congr
          ⟨fun x ↦ match x with | .inl v => ⟨v.1, v.2.1⟩ | .inr v => ⟨v.1, v.2.1⟩,
          fun v ↦ if hq : qMap F s v.1 = .inl C then .inl ⟨v.1, v.2, hq⟩ else .inr ⟨v.1, v.2, hq⟩,
          fun x ↦ by cases x with | inl v => simp [v.2.2] | inr v => simp [v.2.2],
          fun v ↦ by by_cases hq : qMap F s v.1 = .inl C <;> simp [hq]⟩
      have htot :
          Nat.card {v : Fin n // T.1.1.Adj (s j.1) v} = (F.neighborSet j.1).ncard + r j.1 := by
        rw [← T.2.1.2 j.1, treeDeg_def, ← Nat.card_coe_set_eq]; rfl
      have hsum' : Nat.card S₁ + Nat.card S₂ = (F.neighborSet j.1).ncard + r j.1 := by
        rw [hsum, htot]
      change Nat.card S₂ = r j.1
      rw [hin] at hsum'
      omega
    rw [← hout]
    refine Nat.card_congr ⟨fun y ↦ ⟨(pickAdj T y.1.2).2, by
        have hspec := hpickAdj_spec T y.1.2
        have hmem : y.1.1 ∈ (fwdBase T).neighborSet (.inl C) := y.1.2
        have hyadj : (fwdBase T).Adj (.inl C) y.1.1 := hmem
        refine ⟨?_, ?_⟩
        · have hsj : s j.1 = (pickAdj T y.1.2).1 :=
            (congrArg (fun z : CompVert F C ↦ s z.1) y.2).symm.trans (hfwdAttach_spec T C y.1)
          rw [hsj]; exact hspec.2.2
        · rw [hspec.2.1]; exact hyadj.1.symm⟩,
      fun v ↦
        let y : (fwdBase T).neighborSet (.inl C) :=
          ⟨qMap F s v.1, Ne.symm v.2.2, s j.1, v.1, (qMap_emb F s j.1).trans (congrArg Sum.inl j.2),
            rfl, v.2.1⟩
        ⟨y, Subtype.ext <| by
          have hspec := hpickAdj_spec T y.2
          have huniq := hasLabeledForest_unique_cross_edge T.2.1
            (hspec.1.trans ((qMap_emb F s j.1).trans (congrArg Sum.inl j.2)).symm)
            hspec.2.1 (by rw [hspec.1, hspec.2.1]; exact y.2.1) hspec.2.2 v.2.1
          exact s.injective ((hfwdAttach_spec T C y).trans huniq.1)⟩,
      fun y ↦ Subtype.ext <| Subtype.ext <| by
        rw [← (hpickAdj_spec T y.1.2).2.1],
      fun v ↦ Subtype.ext <| by
        let y : (fwdBase T).neighborSet (.inl C) :=
          ⟨qMap F s v.1, Ne.symm v.2.2, s j.1, v.1, (qMap_emb F s j.1).trans (congrArg Sum.inl j.2),
            rfl, v.2.1⟩
        have hspec := hpickAdj_spec T y.2
        exact (hasLabeledForest_unique_cross_edge T.2.1
          (hspec.1.trans ((qMap_emb F s j.1).trans (congrArg Sum.inl j.2)).symm)
          hspec.2.1 (by rw [hspec.1, hspec.2.1]; exact y.2.1) hspec.2.2 v.2.1).2⟩
  have hfwdBase_deg (T : LHS) (x : ContractVert F s) :
      ((fwdBase T).neighborSet x).ncard = dC x := by
    cases x with
    | inl C =>
      let _ : Fintype (CompVert F C) := Fintype.ofFinite _
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.sigmaFiberEquiv (fwdAttach T C)),
        Nat.card_sigma]
      simp_rw [hfwdAttach_card]; rfl
    | inr w =>
      rw [ncard_neighborSet_inr_of_contraction T.1.1 (fwdBase T) w (fun _ _ ↦ Iff.rfl)
        (hasLabeledForest_unique_cross_edge T.2.1), ← treeDeg_def, T.2.2 w.1]
      rfl
  let attachVert {G : SimpleGraph (ContractVert F s)} (attach : ∀ C,
      {f : G.neighborSet (.inl C) → CompVert F C //
        ∀ j : CompVert F C, Nat.card {y : G.neighborSet (.inl C) // f y = j} = r j.1})
      {x y : ContractVert F s} (h : G.Adj x y) : Fin n :=
    match x with | .inl C => s ((attach C).1 ⟨y, h⟩).1 | .inr w => w.1
  have hattachVert_qMap {G : SimpleGraph (ContractVert F s)} (attach : ∀ C,
      {f : G.neighborSet (.inl C) → CompVert F C //
        ∀ j : CompVert F C, Nat.card {y : G.neighborSet (.inl C) // f y = j} = r j.1})
      {x y : ContractVert F s} (h : G.Adj x y) : qMap F s (attachVert attach h) = x := by
    cases x with
    | inl C => dsimp only [attachVert]; rw [qMap_emb, ((attach C).1 ⟨y, h⟩).2]
    | inr w => exact qMap_notMem F s w.2
  let bwdGraph (G : Base) (attach : Attach G) : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ (∃ i j : Fin m, s i = u ∧ s j = v ∧ F.Adj i j) ∨
        ∃ (x y : ContractVert F s) (h : G.1.Adj x y),
          u = attachVert attach h ∧ v = attachVert attach h.symm
      symm := ⟨by
        rintro u v (⟨i, j, rfl, rfl, hij⟩ | ⟨x, y, h, rfl, rfl⟩)
        · exact Or.inl ⟨j, i, rfl, rfl, hij.symm⟩
        · exact Or.inr ⟨y, x, h.symm, rfl, rfl⟩⟩
      loopless := ⟨by
        rintro u (⟨i, j, hi, hj, hij⟩ | ⟨x, y, h, hu, hv⟩)
        · exact hij.ne (s.injective (hi.trans hj.symm))
        · have hqx := congrArg (qMap F s) (hu.symm.trans hv)
          rw [hattachVert_qMap, hattachVert_qMap] at hqx; exact h.ne hqx⟩ }
  have hbwd_adj_iff (G : Base) (attach : Attach G) (x y : ContractVert F s) : G.1.Adj x y ↔
      x ≠ y ∧ ∃ u v : Fin n, qMap F s u = x ∧ qMap F s v = y ∧ (bwdGraph G attach).Adj u v := by
    refine ⟨fun hxy ↦ ⟨hxy.ne, attachVert attach hxy, attachVert attach hxy.symm,
        hattachVert_qMap attach hxy, hattachVert_qMap attach hxy.symm,
        Or.inr ⟨x, y, hxy, rfl, rfl⟩⟩, ?_⟩
    rintro ⟨hne, u, v, rfl, rfl, (⟨i, j, rfl, rfl, hij⟩ | ⟨x', y', hxy, rfl, rfl⟩)⟩
    · exfalso; apply hne; rw [qMap_emb, qMap_emb]
      exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr hij.reachable)
    · rw [hattachVert_qMap, hattachVert_qMap]; exact hxy
  have hbwd_cross_uniq (G : Base) (attach : Attach G) {u₁ u₂ v₁ v₂ : Fin n}
      (hu : qMap F s u₁ = qMap F s u₂) (hv : qMap F s v₁ = qMap F s v₂)
      (huv : qMap F s u₁ ≠ qMap F s v₁)
      (hadj₁ : (bwdGraph G attach).Adj u₁ v₁) (hadj₂ : (bwdGraph G attach).Adj u₂ v₂) :
      u₁ = u₂ ∧ v₁ = v₂ := by
    rcases hadj₁ with ⟨i, j, rfl, rfl, hij⟩ | ⟨x₁, y₁, h₁, rfl, rfl⟩
    · exfalso; apply huv; rw [qMap_emb, qMap_emb]
      exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr hij.reachable)
    · rcases hadj₂ with ⟨i, j, rfl, rfl, hij⟩ | ⟨x₂, y₂, h₂, rfl, rfl⟩
      · exfalso; apply huv; rw [hu, hv, qMap_emb, qMap_emb]
        exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr hij.reachable)
      · rw [hattachVert_qMap, hattachVert_qMap] at hu hv; subst hu hv; exact ⟨rfl, rfl⟩
  have hbwd_ind (G : Base) (attach : Attach G) (i j : Fin m)
      (hc : F.connectedComponentMk i = F.connectedComponentMk j)
      (hadj : (bwdGraph G attach).Adj (s i) (s j)) : F.Adj i j := by
    rcases hadj with ⟨a, b, ha, hb, hab⟩ | ⟨x, y, hxy, hs1, hs2⟩
    · rw [← s.injective ha, ← s.injective hb]; exact hab
    · exfalso; have hqx := congrArg (qMap F s) hs1; have hqy := congrArg (qMap F s) hs2
      rw [qMap_emb, hattachVert_qMap] at hqx; rw [qMap_emb, hattachVert_qMap] at hqy
      exact hxy.ne (hqx.symm.trans ((congrArg Sum.inl hc).trans hqy))
  have hbwd_tree (G : Base) (attach : Attach G) : (bwdGraph G attach).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, ?_⟩
    · have hsame : ∀ {u₁ u₂ : Fin n}, qMap F s u₁ = qMap F s u₂ →
          (bwdGraph G attach).Reachable u₁ u₂ := by
        intro u₁ u₂ hq
        by_cases hu₁ : u₁ ∈ Set.range s
        · obtain ⟨i, rfl⟩ := hu₁; rw [qMap_emb] at hq
          obtain ⟨j, rfl, hcomp⟩ := qMap_eq_inl_iff.mp hq.symm
          obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp hcomp.symm
          exact SimpleGraph.Reachable.map
            (⟨s, fun {a b} hab ↦ Or.inl ⟨a, b, rfl, rfl, hab⟩⟩ : F →g bwdGraph G attach) ⟨p⟩
        · rw [qMap_eq_inr_iff.mp (hq.symm.trans (qMap_notMem F s hu₁))]
      have hwalk_lift : ∀ {x y : ContractVert F s} (p : G.1.Walk x y) {u v : Fin n},
          qMap F s u = x → qMap F s v = y → (bwdGraph G attach).Reachable u v := by
        intro x y p; induction p with
        | nil => intro u v hu hv; exact hsame (hu.trans hv.symm)
        | @cons x z y hxz _ ih =>
          intro u v hu hv
          exact (hsame (hu.trans (hattachVert_qMap attach hxz).symm)).trans
            ((SimpleGraph.Adj.reachable (Or.inr ⟨x, z, hxz, rfl, rfl⟩)).trans
              (ih (hattachVert_qMap attach hxz.symm) hv))
      obtain ⟨p⟩ := G.2.1.connected (qMap F s u) (qMap F s v)
      exact hwalk_lift p rfl rfl
    · have he := edgeSet_ncard_of_contraction (bwdGraph G attach) G.1
        (fun i j hij ↦ Or.inl ⟨i, j, rfl, rfl, hij⟩) (hbwd_ind G attach)
        (hbwd_adj_iff G attach) (hbwd_cross_uniq G attach)
      have hG := G.2.1.ncard_edgeSet_add_one
      have hF' := hF.ncard_edgeSet_add_card_connectedComponent
      rw [Nat.card_fin] at hF'; rw [card_contractVert F s] at hG
      have hG_nc : G.1.edgeSet.ncard = Nat.card G.1.edgeSet := Set.ncard_def _
      have hF_nc : F.edgeSet.ncard = Nat.card F.edgeSet := Set.ncard_def _
      change Nat.card ↑(bwdGraph G attach).edgeSet + 1 = Nat.card (Fin n)
      rw [Nat.card_fin]
      have hFc := card_connectedComponent_le F
      omega
  have hbwd_forest (G : Base) (attach : Attach G) :
      HasLabeledForest F r s ⟨bwdGraph G attach, hbwd_tree G attach⟩ ∧
        ∀ v : Fin n, treeDeg ⟨bwdGraph G attach, hbwd_tree G attach⟩ v = d v := by
    have hadjF : ∀ i j : Fin m, F.Adj i j → (bwdGraph G attach).Adj (s i) (s j) :=
      fun i j hij ↦ Or.inl ⟨i, j, rfl, rfl, hij⟩
    have hdeg_emb : ∀ i : Fin m,
        treeDeg ⟨bwdGraph G attach, hbwd_tree G attach⟩ (s i) = (F.neighborSet i).ncard + r i := by
      intro i
      let C := F.connectedComponentMk i
      have hin := card_emb_neighbor_same_comp (bwdGraph G attach) i hadjF (hbwd_ind G attach i)
      have hout : Nat.card {v : Fin n // (bwdGraph G attach).Adj (s i) v ∧ qMap F s v ≠ .inl C} =
          r i := by
        let j₀ : CompVert F C := ⟨i, rfl⟩
        rw [← (attach C).2 j₀, eq_comm]
        refine Nat.card_congr ⟨fun y ↦ ⟨attachVert attach y.1.2.symm, by
            refine ⟨Or.inr ⟨.inl C, y.1.1, y.1.2, ?_, rfl⟩, ?_⟩
            · change s i = s ((attach C).1 y.1).1; rw [y.2]
            · rw [hattachVert_qMap]; exact y.1.2.ne'⟩,
          fun v ↦
            ⟨⟨qMap F s v.1, by
              rcases v.2.1 with ⟨a, b, ha, hb, hab⟩ | ⟨x, y, hxy, hs, hv⟩
              · exfalso; apply v.2.2; rw [← hb, qMap_emb]
                exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr
                  (s.injective ha ▸ hab.reachable.symm))
              · have hx : x = .inl C := by
                  have hq := (congrArg (qMap F s) hs).symm
                  rw [qMap_emb, hattachVert_qMap] at hq; exact hq
                have hy : y = qMap F s v.1 := by rw [hv, hattachVert_qMap]
                change G.1.Adj (.inl C) (qMap F s v.1)
                exact hx ▸ hy ▸ hxy⟩,
              Subtype.ext <| by
                rcases v.2.1 with ⟨a, b, ha, hb, hab⟩ | ⟨x, y, hxy, hs, hv⟩
                · exfalso; apply v.2.2; rw [← hb, qMap_emb]
                  exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr
                    (s.injective ha ▸ hab.reachable.symm))
                · have hx : x = .inl C := by
                    have hq := (congrArg (qMap F s) hs).symm
                    rw [qMap_emb, hattachVert_qMap] at hq; exact hq
                  have hy : y = qMap F s v.1 := by rw [hv, hattachVert_qMap]
                  subst hx hy
                  exact s.injective hs.symm⟩,
          fun y ↦ Subtype.ext <| Subtype.ext <| by
            dsimp only
            exact hattachVert_qMap attach y.1.2.symm,
          fun v ↦ Subtype.ext <| by
            dsimp only
            rcases v.2.1 with ⟨a, b, ha, hb, hab⟩ | ⟨x, y, hxy, hs, hv⟩
            · exfalso; apply v.2.2; rw [← hb, qMap_emb]
              exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr
                (s.injective ha ▸ hab.reachable.symm))
            · have hx : x = .inl C := by
                have hq := (congrArg (qMap F s) hs).symm
                rw [qMap_emb, hattachVert_qMap] at hq; exact hq
              have hy : y = qMap F s v.1 := by rw [hv, hattachVert_qMap]
              subst hx hy
              exact hv.symm⟩
      let S₁ := {v : Fin n // (bwdGraph G attach).Adj (s i) v ∧ qMap F s v = .inl C}
      let S₂ := {v : Fin n // (bwdGraph G attach).Adj (s i) v ∧ qMap F s v ≠ .inl C}
      have hsum : Nat.card S₁ + Nat.card S₂ =
          Nat.card {v : Fin n // (bwdGraph G attach).Adj (s i) v} := by
        rw [← Nat.card_sum]
        refine Nat.card_congr
          ⟨fun x ↦ match x with | .inl v => ⟨v.1, v.2.1⟩ | .inr v => ⟨v.1, v.2.1⟩,
          fun v ↦ if hq : qMap F s v.1 = .inl C then .inl ⟨v.1, v.2, hq⟩ else .inr ⟨v.1, v.2, hq⟩,
          fun x ↦ by cases x with | inl v => simp [v.2.2] | inr v => simp [v.2.2],
          fun v ↦ by by_cases hq : qMap F s v.1 = .inl C <;> simp [hq]⟩
      rw [treeDeg_def, ← Nat.card_coe_set_eq]
      change Nat.card {v : Fin n // (bwdGraph G attach).Adj (s i) v} = _
      have hsum' : Nat.card S₁ + Nat.card S₂ = (F.neighborSet i).ncard + r i := by
        rw [← hin, ← hout]
      rw [← hsum, hsum']
    refine ⟨⟨hadjF, hdeg_emb⟩, fun v ↦ ?_⟩
    by_cases hv : v ∈ Set.range s
    · obtain ⟨i, rfl⟩ := hv; rw [hdeg_emb i, hds i]
    · rw [treeDeg_def]
      change ((bwdGraph G attach).neighborSet v).ncard = d v
      have hnb := ncard_neighborSet_inr_of_contraction (bwdGraph G attach) G.1 ⟨v, hv⟩
        (hbwd_adj_iff G attach) (hbwd_cross_uniq G attach)
      rw [← hnb, G.2.2 (.inr ⟨v, hv⟩)]
      rfl
  have hsigma_ext : ∀ {G₁ G₂ : Base} {a₁ : Attach G₁} {a₂ : Attach G₂}, G₁ = G₂ →
      (∀ C y₁ y₂, y₁.1 = y₂.1 → ((a₁ C).1 y₁).1 = ((a₂ C).1 y₂).1) →
      (⟨G₁, a₁⟩ : Σ G : Base, Attach G) = ⟨G₂, a₂⟩ := by
    rintro G₁ _ a₁ a₂ rfl h
    congr 1; funext C; apply Subtype.ext; funext y; exact Subtype.ext (h C y y rfl)
  have hLHS_equiv : LHS ≃ Σ G : Base, Attach G :=
    { toFun := fun T ↦
        ⟨⟨fwdBase T, hfwdBase_tree T, hfwdBase_deg T⟩,
          fun C ↦ ⟨fwdAttach T C, hfwdAttach_card T C⟩⟩
      invFun := fun ⟨G, attach⟩ ↦
        ⟨⟨bwdGraph G attach, hbwd_tree G attach⟩, hbwd_forest G attach⟩
      left_inv := fun T ↦ by
        apply Subtype.ext; apply Subtype.ext; ext u v
        change (bwdGraph _ _).Adj u v ↔ T.1.1.Adj u v
        by_cases hq : qMap F s u = qMap F s v
        · refine ⟨?_, fun hadj ↦ ?_⟩
          · rintro (⟨i, j, rfl, rfl, hij⟩ | ⟨x, y, hxy, rfl, rfl⟩)
            · exact T.2.1.1 i j hij
            · rw [hattachVert_qMap, hattachVert_qMap] at hq; exact absurd hq hxy.ne
          · have hu : u ∈ Set.range s := by
              by_contra hnu
              exact hadj.ne (qMap_eq_inr_iff.mp (hq.symm.trans (qMap_notMem F s hnu))).symm
            obtain ⟨i, rfl⟩ := hu; rw [qMap_emb] at hq
            obtain ⟨j, rfl, hcomp⟩ := qMap_eq_inl_iff.mp hq.symm
            exact Or.inl ⟨i, j, rfl, rfl, (hasLabeledForest_adj_same_comp T.2.1 hcomp.symm).mp hadj⟩
        · have hpick_match : ∀ {x y : ContractVert F s} (h : (fwdBase T).Adj x y),
              attachVert (fun C ↦ ⟨fwdAttach T C, hfwdAttach_card T C⟩) h = (pickAdj T h).1 := by
            intro x y h; cases x with
            | inl C => exact hfwdAttach_spec T C ⟨y, h⟩
            | inr w => exact (qMap_eq_inr_iff.mp (hpickAdj_spec T h).1).symm
          refine ⟨?_, fun hadj ↦ ?_⟩
          · rintro (⟨i, j, rfl, rfl, hij⟩ | ⟨x, y, hxy, rfl, rfl⟩)
            · exfalso; apply hq; rw [qMap_emb, qMap_emb]
              exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.eq.mpr hij.reachable)
            · rw [hpick_match hxy, hpick_match hxy.symm]
              have h1 := hpickAdj_spec T hxy; have h2 := hpickAdj_spec T hxy.symm
              have huniq := hasLabeledForest_unique_cross_edge T.2.1
                (h1.2.1.trans h2.1.symm) (h1.1.trans h2.2.1.symm)
                (by rw [h1.2.1, h1.1]; exact hxy.ne') h1.2.2.symm h2.2.2
              rw [← huniq.1]; exact h1.2.2
          · have hxy : (fwdBase T).Adj (qMap F s u) (qMap F s v) := ⟨hq, u, v, rfl, rfl, hadj⟩
            refine Or.inr ⟨qMap F s u, qMap F s v, hxy, ?_, ?_⟩
            · rw [hpick_match hxy]; have h1 := hpickAdj_spec T hxy
              exact (hasLabeledForest_unique_cross_edge T.2.1 h1.1.symm h1.2.1.symm hq hadj
                h1.2.2).1
            · rw [hpick_match hxy.symm]; have h2 := hpickAdj_spec T hxy.symm
              exact (hasLabeledForest_unique_cross_edge T.2.1 h2.1.symm h2.2.1.symm (Ne.symm hq)
                hadj.symm h2.2.2).1
      right_inv := fun ⟨G, attach⟩ ↦ by
        have hG_eq : (⟨fwdBase ⟨⟨bwdGraph G attach, hbwd_tree G attach⟩, hbwd_forest G attach⟩,
            hfwdBase_tree _, hfwdBase_deg _⟩ : Base) = G := by
          apply Subtype.ext; ext x y; exact (hbwd_adj_iff G attach x y).symm
        refine hsigma_ext hG_eq fun C y₁ y₂ hy ↦ ?_
        have hspec := hpickAdj_spec
          ⟨⟨bwdGraph G attach, hbwd_tree G attach⟩, hbwd_forest G attach⟩ y₁.2
        have h1 := hfwdAttach_spec
          ⟨⟨bwdGraph G attach, hbwd_tree G attach⟩, hbwd_forest G attach⟩ C y₁
        have hy1_adj : (fwdBase ⟨⟨bwdGraph G attach, hbwd_tree G attach⟩,
            hbwd_forest G attach⟩).Adj (.inl C) y₁.1 := y₁.2
        rcases hspec.2.2 with ⟨i, j, hi, hj, hij⟩ | ⟨x', y', hxy, hu, hv⟩
        · exfalso; have hq1 := congrArg (qMap F s) hi; have hq2 := congrArg (qMap F s) hj
          rw [qMap_emb] at hq1 hq2; rw [SimpleGraph.ConnectedComponent.eq.mpr hij.reachable] at hq1
          exact hy1_adj.ne ((hq1.trans hspec.1).symm.trans (hq2.trans hspec.2.1))
        · have hx' : x' = .inl C := by
            have hq := congrArg (qMap F s) hu; rw [hspec.1, hattachVert_qMap] at hq; exact hq.symm
          have hy' : y' = y₂.1 := by
            have hq := congrArg (qMap F s) hv; rw [hspec.2.1, hy, hattachVert_qMap] at hq
            exact hq.symm
          subst hx' hy'; exact s.injective (h1.trans hu) }
  rw [Nat.card_congr hLHS_equiv, Nat.card_sigma]
  have hfib : ∀ G : Base, Nat.card (Attach G) =
      ∏ C : F.ConnectedComponent,
        let _ : Fintype (CompVert F C) := Fintype.ofFinite _
        Nat.multinomial Finset.univ (fun j : CompVert F C ↦ r j.1) := by
    intro G; rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun C _ ↦ ?_
    let _ : Fintype (CompVert F C) := Fintype.ofFinite _
    refine card_fiberMaps_eq_multinomial _ ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, G.2.2 (.inl C)]; rfl
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rw [mul_comm]

private lemma sum_deakTreeWeight_hasLabeledForest_degSeq {n m : ℕ} (hn : 2 ≤ n) (hm : m < n)
    (F : SimpleGraph (Fin m)) (hF : F.IsAcyclic) (r : Fin m → ℕ) (s : Fin m ↪ Fin n)
    {d : Fin n → ℕ} (hd : d ∈ posCompositions n (2 * n - 2))
    (hds : ∀ i : Fin m, d (s i) = (F.neighborSet i).ncard + r i) :
    ∑ T ∈ @Finset.filter (LabeledTree n) (fun T ↦ HasLabeledForest F r s T ∧ ∀ v, treeDeg T v = d v)
        (Classical.decPred _) Finset.univ, deakTreeWeight T =
      (n + Nat.card F.ConnectedComponent - m - 2)! * forestConst F r *
        ∏ w : {v : Fin n // v ∉ Set.range s}, d w.1 := by
  classical
  let instDec :
      DecidablePred (fun T : LabeledTree n ↦ HasLabeledForest F r s T ∧ ∀ v, treeDeg T v = d v) :=
    Classical.decPred _
  let S := @Finset.filter (LabeledTree n)
    (fun T ↦ HasLabeledForest F r s T ∧ ∀ v, treeDeg T v = d v) instDec Finset.univ
  have hconst : ∀ T ∈ S, deakTreeWeight T = ∏ v : Fin n, (d v)! := fun T hT ↦
    Finset.prod_congr rfl fun v _ ↦ by rw [(Finset.mem_filter.mp hT).2.2 v]
  have hS_eq :
      (∑ T ∈ @Finset.filter (LabeledTree n)
          (fun T ↦ HasLabeledForest F r s T ∧ ∀ v, treeDeg T v = d v)
          (Classical.decPred _) Finset.univ, deakTreeWeight T) =
        ∑ T ∈ S, deakTreeWeight T := by
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext T; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hS_eq, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcard_eq : S.card =
      Nat.card {T : LabeledTree n // HasLabeledForest F r s T ∧ ∀ v, treeDeg T v = d v} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq, contractTree_count_eq hn hm F hF r s hds]
  let instVC : Fintype (ContractVert F s) := Fintype.ofFinite _
  let instC : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have ⟨hdpos, hdsum⟩ := (mem_posCompositions_iff (by omega) d).mp hd
  let dC : ContractVert F s → ℕ :=
    Sum.elim (compRem F r) (fun w : {v : Fin n // v ∉ Set.range s} ↦ d w.1)
  have hV2 : 2 ≤ Fintype.card (ContractVert F s) := by
    rw [← Nat.card_eq_fintype_card, card_contractVert F s]
    rcases m with _ | m'
    · omega
    · have hcpos : 1 ≤ Nat.card F.ConnectedComponent := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨F.connectedComponentMk ⟨0, Nat.succ_pos _⟩⟩
      omega
  change Nat.card {G : SimpleGraph (ContractVert F s) // G.IsTree ∧
    ∀ x, (G.neighborSet x).ncard = dC x} * _ * _ = _
  rw [SimpleGraph.natCard_isTree_ncard_neighborSet_eq hV2 dC]
  by_cases hCpos : ∀ C : F.ConnectedComponent, 1 ≤ compRem F r C
  · have hdCpos : ∀ x : ContractVert F s, 1 ≤ dC x := by
      rintro (C | w); exacts [hCpos C, hdpos w.1]
    have hsum_d := sum_split_range s d
    have hsum_F := sum_ncard_neighborSet_of_isAcyclic hF
    have hsum_emb : ∑ i : Fin m, d (s i) =
        (∑ i : Fin m, (F.neighborSet i).ncard) + ∑ i : Fin m, r i := by
      simp_rw [hds, Finset.sum_add_distrib]
    have hsum_dC : ∑ x : ContractVert F s, (dC x - 1) = Fintype.card (ContractVert F s) - 2 := by
      have hsplit : ∑ x : ContractVert F s, (dC x - 1) =
          (∑ C : F.ConnectedComponent, (compRem F r C - 1)) +
            ∑ w : {v : Fin n // v ∉ Set.range s}, (d w.1 - 1) := by
        convert Fintype.sum_sum_type (fun x : ContractVert F s ↦ dC x - 1) <;> rfl
      have h1 : ∑ C : F.ConnectedComponent, (compRem F r C - 1) + Nat.card F.ConnectedComponent =
          ∑ i : Fin m, r i := by
        have hsub : ∑ C : F.ConnectedComponent, (compRem F r C - 1) =
            (∑ C : F.ConnectedComponent, compRem F r C) - Fintype.card F.ConnectedComponent := by
          rw [Finset.sum_tsub_distrib Finset.univ (fun C _ ↦ hCpos C), Finset.sum_const,
            Finset.card_univ, smul_eq_mul, mul_one]
        have hge : Fintype.card F.ConnectedComponent ≤ ∑ C : F.ConnectedComponent, compRem F r C :=
          calc Fintype.card F.ConnectedComponent = ∑ _C : F.ConnectedComponent, 1 := by simp
            _ ≤ ∑ C : F.ConnectedComponent, compRem F r C := Finset.sum_le_sum fun C _ ↦ hCpos C
        have hsumR : ∑ C : F.ConnectedComponent, compRem F r C = ∑ i : Fin m, r i := by
          convert sum_compRem F r
        rw [hsub, hsumR, Nat.card_eq_fintype_card]; omega
      have h2 : ∑ w : {v : Fin n // v ∉ Set.range s}, (d w.1 - 1) + (n - m) =
          ∑ w : {v : Fin n // v ∉ Set.range s}, d w.1 := by
        have hsub : ∑ w : {v : Fin n // v ∉ Set.range s}, (d w.1 - 1) =
            (∑ w : {v : Fin n // v ∉ Set.range s}, d w.1) - (n - m) := by
          rw [Finset.sum_tsub_distrib Finset.univ (fun w _ ↦ hdpos w.1), Finset.sum_const,
            Finset.card_univ, card_compl_range s, smul_eq_mul, mul_one]
        have hge : n - m ≤ ∑ w : {v : Fin n // v ∉ Set.range s}, d w.1 :=
          calc n - m = ∑ _w : {v : Fin n // v ∉ Set.range s}, 1 := by
                rw [Finset.sum_const, Finset.card_univ, card_compl_range s, smul_eq_mul, mul_one]
            _ ≤ ∑ w : {v : Fin n // v ∉ Set.range s}, d w.1 := Finset.sum_le_sum fun w _ ↦ hdpos w.1
        rw [hsub] at *; omega
      have hFc := card_connectedComponent_le F
      have hF_le : Nat.card F.ConnectedComponent ≤ ∑ i : Fin m, r i := by
        rw [← sum_compRem F r, Nat.card_eq_fintype_card]
        calc Fintype.card F.ConnectedComponent = ∑ _C : F.ConnectedComponent, 1 := by simp
          _ ≤ ∑ C : F.ConnectedComponent, compRem F r C := Finset.sum_le_sum fun C _ ↦ hCpos C
      have hW_le : n - m ≤ ∑ w : {v : Fin n // v ∉ Set.range s}, d w.1 :=
        calc n - m = ∑ _w : {v : Fin n // v ∉ Set.range s}, 1 := by
              rw [Finset.sum_const, Finset.card_univ, card_compl_range s, smul_eq_mul, mul_one]
          _ ≤ ∑ w : {v : Fin n // v ∉ Set.range s}, d w.1 := Finset.sum_le_sum fun w _ ↦ hdpos w.1
      have hCcard : Fintype.card (ContractVert F s) = Nat.card F.ConnectedComponent + (n - m) := by
        rw [← Nat.card_eq_fintype_card, card_contractVert F s]
      rw [hsplit]
      omega
    have hcond : (∀ x : ContractVert F s, 1 ≤ dC x) ∧
        ∑ x : ContractVert F s, (dC x - 1) = Fintype.card (ContractVert F s) - 2 :=
      ⟨hdCpos, hsum_dC⟩
    have hite : (if (∀ x : ContractVert F s, 1 ≤ dC x) ∧
        ∑ x : ContractVert F s, (dC x - 1) = Fintype.card (ContractVert F s) - 2 then
          Nat.multinomial Finset.univ (fun x : ContractVert F s ↦ dC x - 1) else 0) =
        Nat.multinomial Finset.univ (fun x : ContractVert F s ↦ dC x - 1) := by
      simp [hcond]
    rw [hite]
    let K : ℕ := (∏ x : ContractVert F s, (dC x - 1)!) *
      ∏ C : F.ConnectedComponent,
        let _ : Fintype (CompVert F C) := Fintype.ofFinite _
        ∏ j : CompVert F C, (r j.1)!
    have hKpos : 0 < K := Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
      (Finset.prod_pos fun C _ ↦
        let _ : Fintype (CompVert F C) := Fintype.ofFinite _
        Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_left hKpos ?_
    have hmult1 : (∏ x : ContractVert F s, (dC x - 1)!) *
        Nat.multinomial Finset.univ (fun x : ContractVert F s ↦ dC x - 1) =
        (n + Nat.card F.ConnectedComponent - m - 2)! := by
      rw [Nat.multinomial_spec, hsum_dC, ← Nat.card_eq_fintype_card, card_contractVert F s]
      congr 1; omega
    have hmult2 :
        (∏ C : F.ConnectedComponent,
          let _ : Fintype (CompVert F C) := Fintype.ofFinite _
          ∏ j : CompVert F C, (r j.1)!) *
        (∏ C : F.ConnectedComponent,
          let _ : Fintype (CompVert F C) := Fintype.ofFinite _
          Nat.multinomial Finset.univ (fun j : CompVert F C ↦ r j.1)) =
        ∏ C : F.ConnectedComponent, (compRem F r C)! := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun C _ ↦ ?_
      let _ : Fintype (CompVert F C) := Fintype.ofFinite _
      exact Nat.multinomial_spec Finset.univ (fun j : CompVert F C ↦ r j.1)
    have hC_fac : ∏ C : F.ConnectedComponent, (compRem F r C)! =
        (∏ C : F.ConnectedComponent, compRem F r C) *
          ∏ C : F.ConnectedComponent, (compRem F r C - 1)! := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun C _ ↦ ?_
      have h1 := Nat.sub_add_cancel (hCpos C); conv_lhs => rw [← h1, Nat.factorial_succ, h1]
    have hw_fac : ∏ w : {v : Fin n // v ∉ Set.range s}, (d w.1)! =
        (∏ w : {v : Fin n // v ∉ Set.range s}, d w.1) *
          ∏ w : {v : Fin n // v ∉ Set.range s}, (d w.1 - 1)! := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      have h1 := Nat.sub_add_cancel (hdpos w.1); conv_lhs => rw [← h1, Nat.factorial_succ, h1]
    have hm_fac : ∏ i : Fin m, (d (s i))! =
        (∏ C : F.ConnectedComponent,
          let _ : Fintype (CompVert F C) := Fintype.ofFinite _
          ∏ j : CompVert F C, (((F.neighborSet j.1).ncard + r j.1)! / (r j.1)!)) *
        (∏ C : F.ConnectedComponent,
          let _ : Fintype (CompVert F C) := Fintype.ofFinite _
          ∏ j : CompVert F C, (r j.1)!) := by
      have hfib : ∀ f : Fin m → ℕ, ∏ i : Fin m, f i =
          ∏ C : F.ConnectedComponent,
            let _ : Fintype (CompVert F C) := Fintype.ofFinite _
            ∏ j : CompVert F C, f j.1 := fun f ↦ by
        rw [← Finset.prod_fiberwise Finset.univ F.connectedComponentMk f]
        refine Finset.prod_congr rfl fun C _ ↦ ?_
        let _ : Fintype (CompVert F C) := Fintype.ofFinite _
        rw [← Finset.prod_subtype (Finset.univ.filter fun j ↦ F.connectedComponentMk j = C)
          (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) f]
      rw [← Finset.prod_mul_distrib]
      have hpart : ∏ C : F.ConnectedComponent,
          ((let _ : Fintype (CompVert F C) := Fintype.ofFinite _
            ∏ j : CompVert F C, (((F.neighborSet j.1).ncard + r j.1)! / (r j.1)!)) *
            (let _ : Fintype (CompVert F C) := Fintype.ofFinite _
            ∏ j : CompVert F C, (r j.1)!)) =
          ∏ C : F.ConnectedComponent,
            let _ : Fintype (CompVert F C) := Fintype.ofFinite _
            ∏ j : CompVert F C, (d (s j.1))! := by
        refine Finset.prod_congr rfl fun C _ ↦ ?_
        let _ : Fintype (CompVert F C) := Fintype.ofFinite _
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [hds j.1]; exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))
      rw [hpart, ← hfib (fun i ↦ (d (s i))!)]
    have hH_eq : forestConst F r =
        (∏ C : F.ConnectedComponent, compRem F r C) *
          ∏ C : F.ConnectedComponent,
            let _ : Fintype (CompVert F C) := Fintype.ofFinite _
            ∏ j : CompVert F C, (((F.neighborSet j.1).ncard + r j.1)! / (r j.1)!) := by
      rw [forestConst_def, Finset.prod_mul_distrib]; congr 1
      · exact Finset.prod_congr rfl fun C _ ↦ (compRem_eq_filter F r C).symm
      · refine Finset.prod_congr rfl fun C _ ↦ ?_
        let _ : Fintype (CompVert F C) := Fintype.ofFinite _
        rw [← Finset.prod_subtype (Finset.univ.filter fun j ↦ F.connectedComponentMk j = C)
          (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
          (fun j ↦ ((F.neighborSet j).ncard + r j)! / (r j)!)]
    have hdC_prod : ∏ x : ContractVert F s, (dC x - 1)! =
        (∏ C : F.ConnectedComponent, (compRem F r C - 1)!) *
          ∏ w : {v : Fin n // v ∉ Set.range s}, (d w.1 - 1)! := by
      convert Fintype.prod_sum_type (fun x : ContractVert F s ↦ (dC x - 1)!) <;> rfl
    have hprod_d : ∏ v : Fin n, (d v)! =
        (∏ i : Fin m, (d (s i))!) * ∏ w : {v : Fin n // v ∉ Set.range s}, (d w.1)! :=
      prod_split_range s (fun v ↦ (d v)!)
    calc K * (Nat.multinomial Finset.univ (fun x : ContractVert F s ↦ dC x - 1) *
            (∏ C : F.ConnectedComponent,
              let _ : Fintype (CompVert F C) := Fintype.ofFinite _
              Nat.multinomial Finset.univ (fun j : CompVert F C ↦ r j.1)) *
            ∏ v : Fin n, (d v)!)
        = ((∏ x : ContractVert F s, (dC x - 1)!) *
              Nat.multinomial Finset.univ (fun x : ContractVert F s ↦ dC x - 1)) *
            ((∏ C : F.ConnectedComponent,
                let _ : Fintype (CompVert F C) := Fintype.ofFinite _
                ∏ j : CompVert F C, (r j.1)!) *
              ∏ C : F.ConnectedComponent,
                let _ : Fintype (CompVert F C) := Fintype.ofFinite _
                Nat.multinomial Finset.univ (fun j : CompVert F C ↦ r j.1)) *
            ((∏ i : Fin m, (d (s i))!) * ∏ w : {v : Fin n // v ∉ Set.range s}, (d w.1)!) := by
          rw [hprod_d]; dsimp only [K]; ring
      _ = (n + Nat.card F.ConnectedComponent - m - 2)! *
            (∏ C : F.ConnectedComponent, (compRem F r C)!) *
            ((∏ C : F.ConnectedComponent,
                let _ : Fintype (CompVert F C) := Fintype.ofFinite _
                ∏ j : CompVert F C, (((F.neighborSet j.1).ncard + r j.1)! / (r j.1)!)) *
              (∏ C : F.ConnectedComponent,
                let _ : Fintype (CompVert F C) := Fintype.ofFinite _
                ∏ j : CompVert F C, (r j.1)!)) *
            ((∏ w : {v : Fin n // v ∉ Set.range s}, d w.1) *
              ∏ w : {v : Fin n // v ∉ Set.range s}, (d w.1 - 1)!) := by
          rw [hmult1, hmult2, hm_fac, hw_fac]; ring
      _ = (n + Nat.card F.ConnectedComponent - m - 2)! *
            ((∏ C : F.ConnectedComponent, compRem F r C) *
              ∏ C : F.ConnectedComponent,
                let _ : Fintype (CompVert F C) := Fintype.ofFinite _
                ∏ j : CompVert F C, (((F.neighborSet j.1).ncard + r j.1)! / (r j.1)!)) *
            (∏ w : {v : Fin n // v ∉ Set.range s}, d w.1) *
            ((∏ C : F.ConnectedComponent, (compRem F r C - 1)!) *
              (∏ w : {v : Fin n // v ∉ Set.range s}, (d w.1 - 1)!) *
              (∏ C : F.ConnectedComponent,
                let _ : Fintype (CompVert F C) := Fintype.ofFinite _
                ∏ j : CompVert F C, (r j.1)!)) := by
          rw [hC_fac]; ring
      _ = K * ((n + Nat.card F.ConnectedComponent - m - 2)! * forestConst F r *
            ∏ w : {v : Fin n // v ∉ Set.range s}, d w.1) := by
          rw [← hH_eq, ← hdC_prod]; dsimp only [K]; ring
  · push Not at hCpos; obtain ⟨C₀, hC₀⟩ := hCpos
    have hnot : ¬ ((∀ x, 1 ≤ dC x) ∧ ∑ x, (dC x - 1) = Fintype.card (ContractVert F s) - 2) :=
      fun h ↦ by have h1 := h.1 (.inl C₀); change 1 ≤ compRem F r C₀ at h1; omega
    have hH0 : forestConst F r = 0 :=
      (forestConst_eq_zero_iff F r).mpr ⟨C₀, by rw [← compRem_eq_filter]; omega⟩
    have hite : (if (∀ x : ContractVert F s, 1 ≤ dC x) ∧
        ∑ x : ContractVert F s, (dC x - 1) = Fintype.card (ContractVert F s) - 2 then
          Nat.multinomial Finset.univ (fun x : ContractVert F s ↦ dC x - 1) else 0) = 0 := by
      rw [ite_eq_right_iff]; intro h; exact absurd h hnot
    rw [hite, hH0]; simp

end Contraction

/-! ### 2. Lemma 6 (`\label{forest_prob}`), Zero-Probability Regimes, and Eq. (29) -/

section ForestProbSection

/-- **Lemma 6** (`\label{forest_prob}`): exact probability under `Π_n` that a labeled forest `F` on
`m < n` vertices with remainder degrees `r` occurs at `s : Fin m ↪ Fin n`, provided
`(∑ i, r i) + m + 2 ≤ n + 2 * Nat.card F.ConnectedComponent`. -/
theorem deakTreeMeasure_real_hasLabeledForest {n m : ℕ} (hn : 2 ≤ n) (hm : m < n)
    (F : SimpleGraph (Fin m)) (hF : F.IsAcyclic) (r : Fin m → ℕ) (s : Fin m ↪ Fin n)
    (hR : (∑ i : Fin m, r i) + m + 2 ≤ n + 2 * Nat.card F.ConnectedComponent) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | HasLabeledForest F r s T} =
      forestBinomFactor n m (Nat.card F.ConnectedComponent) (∑ i : Fin m, r i) *
        (forestConst F r : ℝ) := by
  classical
  by_cases hxpos : ∀ i : Fin m, 0 < (F.neighborSet i).ncard + r i
  · let c := Nat.card F.ConnectedComponent
    let R := ∑ i : Fin m, r i
    let M := (∑ i : Fin m, (F.neighborSet i).ncard) + R
    have hFdeg := sum_ncard_neighborSet_of_isAcyclic hF
    have hM_eq : M + 2 * c = 2 * m + R := by dsimp only [M, c, R]; omega
    let x : Fin m → ℕ := fun i ↦ (F.neighborSet i).ncard + r i
    let eCompl : {v : Fin n // v ∉ Set.range s} ≃ Fin (n - m) :=
      (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin (card_compl_range s)))
    let D : Finset (Fin n → ℕ) :=
      (posCompositions n (2 * n - 2)).filter fun d ↦ ∀ i : Fin m, d (s i) = x i
    have hT_decomp :
        Finset.univ.filter (fun T : LabeledTree n ↦ HasLabeledForest F r s T) =
          D.biUnion fun d ↦
            Finset.univ.filter fun T : LabeledTree n ↦
              HasLabeledForest F r s T ∧ ∀ v, treeDeg T v = d v := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, D]
      refine ⟨fun hFT ↦ ⟨treeDeg T, ⟨(mem_posCompositions_iff (by omega) _).mpr
        ⟨treeDeg_pos hn T, sum_treeDeg hn T⟩, fun i ↦ hFT.2 i⟩, hFT, fun _ ↦ rfl⟩, ?_⟩
      rintro ⟨d, _, hFT, _⟩; exact hFT
    have hdisj : Set.PairwiseDisjoint (D : Set (Fin n → ℕ)) fun d ↦
        Finset.univ.filter fun T : LabeledTree n ↦
          HasLabeledForest F r s T ∧ ∀ v, treeDeg T v = d v := by
      intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro T hT₁ hT₂; apply hne; ext v
      exact ((Finset.mem_filter.mp hT₁).2.2 v).symm.trans ((Finset.mem_filter.mp hT₂).2.2 v)
    have hweight_sum :
        ∑ T ∈ Finset.univ.filter (fun T : LabeledTree n ↦ HasLabeledForest F r s T),
            deakTreeWeight T =
          (n + c - m - 2)! * forestConst F r *
            ∑ d ∈ D, ∏ w : {v : Fin n // v ∉ Set.range s}, d w.1 := by
      rw [hT_decomp, Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd' := Finset.mem_filter.mp hd
      convert sum_deakTreeWeight_hasLabeledForest_degSeq hn hm F hF r s hd'.1 hd'.2
    let extend (g : Fin (n - m) → ℕ) (v : Fin n) : ℕ :=
      if hv : v ∈ Set.range s then x (Classical.choose hv) else g (eCompl ⟨v, hv⟩)
    have hextend_mem : ∀ g i, extend g (s i) = x i := fun g i ↦ by
      have hsi : s i ∈ Set.range s := ⟨i, rfl⟩
      simp only [extend, hsi, ↓reduceDIte]; rw [s.injective (Classical.choose_spec hsi)]
    have hextend_notMem : ∀ g (w : {v : Fin n // v ∉ Set.range s}), extend g w.1 = g (eCompl w) :=
      fun g w ↦ by simp only [extend, w.2, ↓reduceDIte]
    have hextend_inj : Function.Injective extend := fun g₁ g₂ h ↦ by
      ext k; have h1 := congrFun h (eCompl.symm k).1
      rw [hextend_notMem g₁ (eCompl.symm k), hextend_notMem g₂ (eCompl.symm k)] at h1
      simpa using h1
    have hsum_x : ∑ i : Fin m, x i = M := by dsimp only [M, x, R]; rw [Finset.sum_add_distrib]
    have hD_eq : D = (posCompositions (n - m) (2 * n - 2 - M)).image extend := by
      ext d
      simp only [D, Finset.mem_filter, mem_posCompositions_iff (by omega : n ≤ 2 * n - 2),
        Finset.mem_image, mem_posCompositions_iff (by omega : n - m ≤ 2 * n - 2 - M)]
      constructor
      · rintro ⟨⟨hdpos, hdsum⟩, hdx⟩
        refine ⟨fun k ↦ d (eCompl.symm k).1, ⟨fun k ↦ hdpos _, ?_⟩, ?_⟩
        · have hs := sum_split_range s d
          have hxsum : ∑ i : Fin m, d (s i) = M := by
            rw [Finset.sum_congr rfl fun i _ ↦ hdx i, hsum_x]
          have hcomp : ∑ k : Fin (n - m), d (eCompl.symm k).1 =
              ∑ w : {v : Fin n // v ∉ Set.range s}, d w.1 :=
            Equiv.sum_comp eCompl.symm (fun w : {v : Fin n // v ∉ Set.range s} ↦ d w.1)
          have hpos_sum : n - m ≤ ∑ k : Fin (n - m), d (eCompl.symm k).1 :=
            calc n - m = ∑ _k : Fin (n - m), 1 := by simp
              _ ≤ ∑ k : Fin (n - m), d (eCompl.symm k).1 :=
                Finset.sum_le_sum fun k _ ↦ hdpos _
          have hsum_eq : M + ∑ k : Fin (n - m), d (eCompl.symm k).1 = 2 * n - 2 := by
            rw [← hdsum, hs, hxsum, ← hcomp]
          have hM_le : M ≤ 2 * n - 2 - (n - m) := by omega
          have heq' : ∑ k : Fin (n - m), d (eCompl.symm k).1 = 2 * n - 2 - M := by omega
          exact heq'
        · ext v; by_cases hv : v ∈ Set.range s
          · obtain ⟨i, rfl⟩ := hv
            exact (hextend_mem (fun k ↦ d (eCompl.symm k).1) i).trans (hdx i).symm
          · rw [hextend_notMem (fun k ↦ d (eCompl.symm k).1) ⟨v, hv⟩]; simp
      · rintro ⟨g, ⟨hgpos, hgsum⟩, rfl⟩
        refine ⟨⟨fun v ↦ ?_, ?_⟩, fun i ↦ hextend_mem g i⟩
        · by_cases hv : v ∈ Set.range s
          · obtain ⟨i, rfl⟩ := hv; rw [hextend_mem g i]; exact hxpos i
          · rw [hextend_notMem g ⟨v, hv⟩]; exact hgpos _
        · rw [sum_split_range s]
          have h1 : ∑ i : Fin m, extend g (s i) = M := by
            rw [Finset.sum_congr rfl fun i _ ↦ hextend_mem g i, hsum_x]
          have h2 : ∑ w : {v : Fin n // v ∉ Set.range s}, extend g w.1 =
              ∑ k : Fin (n - m), g k := by
            rw [Finset.sum_congr rfl fun w _ ↦ hextend_notMem g w]; exact Equiv.sum_comp eCompl g
          rw [h1, h2, hgsum]; omega
    have hsumD :
        ∑ d ∈ D, ∏ w : {v : Fin n // v ∉ Set.range s}, d w.1 =
          Nat.choose (3 * n + 2 * c - R - 3 * m - 3) (n + 2 * c - R - m - 2) := by
      rw [hD_eq, Finset.sum_image (fun g₁ _ g₂ _ h ↦ hextend_inj h)]
      have hterm : ∀ g ∈ posCompositions (n - m) (2 * n - 2 - M),
          ∏ w : {v : Fin n // v ∉ Set.range s}, extend g w.1 = ∏ k : Fin (n - m), g k := by
        intro g _; rw [Finset.prod_congr rfl fun w _ ↦ hextend_notMem g w]
        exact Equiv.prod_comp eCompl g
      rw [Finset.sum_congr rfl hterm, sum_prod_posCompositions (by omega) (by omega),
        show (n - m) + (2 * n - 2 - M) - 1 = 3 * n + 2 * c - R - 3 * m - 3 by omega,
        show 2 * n - 2 - M - (n - m) = n + 2 * c - R - m - 2 by omega]
    rw [deakTreeMeasure_real_apply]; simp only [Set.mem_ofPred_eq]
    rw [← Nat.cast_sum, hweight_sum, hsumD, deakTreeConst_def, forestBinomFactor_def]
    dsimp only [c, R]; push_cast; ring
  · push Not at hxpos; obtain ⟨i₀, hi₀⟩ := hxpos
    have hdeg0 : (F.neighborSet i₀).ncard = 0 ∧ r i₀ = 0 := ⟨by omega, by omega⟩
    have hH0 : forestConst F r = 0 := by
      rw [forestConst_eq_zero_iff]
      refine ⟨F.connectedComponentMk i₀, Finset.sum_eq_zero fun j hj ↦ ?_⟩
      have hc := SimpleGraph.ConnectedComponent.eq.mp (Finset.mem_filter.mp hj).2
      rcases eq_or_ne j i₀ with rfl | hne
      · exact hdeg0.2
      · obtain ⟨p⟩ := hc
        rcases p.reverse with _ | ⟨hadj, _⟩
        · exact absurd rfl hne
        · exfalso
          have hmem : _ ∈ F.neighborSet i₀ := (SimpleGraph.mem_neighborSet _ _ _).mpr hadj
          have hpos : 0 < (F.neighborSet i₀).ncard := by
            rw [Set.ncard_pos (Set.toFinite _)]; exact ⟨_, hmem⟩
          omega
    have hempty : {T : LabeledTree n | HasLabeledForest F r s T} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hFT
      have hpos := treeDeg_pos hn T (s i₀)
      have hzero := hFT.2 i₀
      omega
    rw [hempty, measureReal_empty, hH0, Nat.cast_zero, mul_zero]

/-- In the empty regime `(∑ i, r i) + m + 2 > n + 2 * c` (and `m < n`), no labeled tree has
the required degrees at `s`, so the occurrence probability vanishes. -/
theorem deakTreeMeasure_real_hasLabeledForest_eq_zero_of_lt {n m : ℕ} (hn : 2 ≤ n) (hm : m < n)
    (F : SimpleGraph (Fin m)) (hF : F.IsAcyclic) (r : Fin m → ℕ) (s : Fin m ↪ Fin n)
    (hgt : n + 2 * Nat.card F.ConnectedComponent < (∑ i : Fin m, r i) + m + 2) :
    (deakTreeMeasure n hn).real {T : LabeledTree n | HasLabeledForest F r s T} = 0 := by
  have hempty : {T : LabeledTree n | HasLabeledForest F r s T} = ∅ := by
    ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hFT
    have hFdeg := sum_ncard_neighborSet_of_isAcyclic hF
    have hsplit := sum_split_range s (treeDeg T)
    have hsumT := sum_treeDeg hn T
    have hsum_emb : ∑ i : Fin m, treeDeg T (s i) =
        (∑ i : Fin m, (F.neighborSet i).ncard) + ∑ i : Fin m, r i := by
      simp_rw [hFT.2, Finset.sum_add_distrib]
    have hcomp : n - m ≤ ∑ w : {v : Fin n // v ∉ Set.range s}, treeDeg T w.1 :=
      calc n - m = ∑ _w : {v : Fin n // v ∉ Set.range s}, 1 := by
            rw [Finset.sum_const, Finset.card_univ, card_compl_range s, smul_eq_mul, mul_one]
        _ ≤ ∑ w : {v : Fin n // v ∉ Set.range s}, treeDeg T w.1 :=
            Finset.sum_le_sum fun w _ ↦ treeDeg_pos hn T w.1
    omega
  rw [hempty, measureReal_empty]

/-- Big-O bound from Lemma 6: for fixed forest `(F, r)`,
`forestBinomFactor n m c R * forestConst F r = O(n^{c - m})`. -/
theorem forestProb_isBigO {m : ℕ} (F : SimpleGraph (Fin m)) (_hF : F.IsAcyclic) (r : Fin m → ℕ) :
    (fun n : ℕ ↦ forestBinomFactor n m (Nat.card F.ConnectedComponent) (∑ i : Fin m, r i) *
        (forestConst F r : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((Nat.card F.ConnectedComponent : ℤ) - (m : ℤ)) := by
  by_cases hH : forestConst F r = 0
  · simp only [hH, Nat.cast_zero, mul_zero]; exact isBigO_zero _ _
  · have hcm : Nat.card F.ConnectedComponent ≤ m := card_connectedComponent_le F
    have hRmc : 2 * Nat.card F.ConnectedComponent ≤ (∑ i : Fin m, r i) + m := by
      simpa [Fintype.card_fin] using
        two_mul_card_connectedComponent_le_of_forestConst_ne_zero F r hH
    simpa [mul_comm] using
      (forestBinomFactor_isBigO hcm hRmc).const_mul_left (forestConst F r : ℝ)

/-- Uniform constant bound from Lemma 6: for any fixed `(F, r)` with `F` acyclic, there exist
`C ≥ 0` and `N ≥ 2` such that for all `n ≥ N` and every embedding `s : Fin m ↪ Fin n`,
`Π_n(HasLabeledForest F r s) ≤ C * n^{c - m}`. -/
theorem exists_const_hasLabeledForest_le {m : ℕ} (F : SimpleGraph (Fin m)) (hF : F.IsAcyclic)
    (r : Fin m → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      ∀ s : Fin m ↪ Fin n,
        (deakTreeMeasure n hn).real {T : LabeledTree n | HasLabeledForest F r s T} ≤
          C * (n : ℝ) ^ ((Nat.card F.ConnectedComponent : ℤ) - (m : ℤ)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (forestProb_isBigO F hF r)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  refine ⟨max C 0, le_max_right _ _, max N₀ (max m 2 + 1), by omega, fun n hn hnN s ↦ ?_⟩
  have hm : m < n := by omega
  have hN : N₀ ≤ n := le_trans (le_max_left _ _) hnN
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hR : (∑ i : Fin m, r i) + m + 2 ≤ n + 2 * Nat.card F.ConnectedComponent
  · rw [deakTreeMeasure_real_hasLabeledForest hn hm F hF r s hR]
    have hb := hN₀ n hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (zpow_pos hnpos ((Nat.card F.ConnectedComponent : ℤ) - (m : ℤ)))] at hb
    calc forestBinomFactor n m (Nat.card F.ConnectedComponent) (∑ i : Fin m, r i) *
          (forestConst F r : ℝ)
        ≤ |forestBinomFactor n m (Nat.card F.ConnectedComponent) (∑ i : Fin m, r i) *
            (forestConst F r : ℝ)| := le_abs_self _
      _ ≤ C * (n : ℝ) ^ ((Nat.card F.ConnectedComponent : ℤ) - (m : ℤ)) := hb
      _ ≤ max C 0 * (n : ℝ) ^ ((Nat.card F.ConnectedComponent : ℤ) - (m : ℤ)) := by
          gcongr; exact le_max_left _ _
  · push Not at hR
    rw [deakTreeMeasure_real_hasLabeledForest_eq_zero_of_lt hn hm F hF r s hR]
    have hpow : 0 ≤ (n : ℝ) ^ ((Nat.card F.ConnectedComponent : ℤ) - (m : ℤ)) :=
      (zpow_pos hnpos _).le
    exact mul_nonneg (le_max_right C 0) hpow

/-- Exact expectation `E[X_n^F]` of the labeled forest count `forestCount F r` under `Π_n`. -/
theorem integral_forestCount {n m : ℕ} (hn : 2 ≤ n) (hm : m < n)
    (F : SimpleGraph (Fin m)) (hF : F.IsAcyclic) (r : Fin m → ℕ)
    (hR : (∑ i : Fin m, r i) + m + 2 ≤ n + 2 * Nat.card F.ConnectedComponent) :
    ∫ T, forestCount F r T ∂(deakTreeMeasure n hn) =
      (Nat.descFactorial n m : ℝ) *
        forestBinomFactor n m (Nat.card F.ConnectedComponent) (∑ i : Fin m, r i) *
        (forestConst F r : ℝ) := by
  simp only [forestCount_def]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin m ↪ Fin n)),
      ∫ T, forestIndicator F r s T ∂(deakTreeMeasure n hn) =
        forestBinomFactor n m (Nat.card F.ConnectedComponent) (∑ i : Fin m, r i) *
          (forestConst F r : ℝ) := by
    intro s _
    rw [integral_forestIndicator hn F r s,
      deakTreeMeasure_real_hasLabeledForest hn hm F hF r s hR]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Eq. (29)** (`\label{exp_subtree}`): for a tree `F` on `k < n` vertices with remainder sum
`R = ∑ i, r i` satisfying `R + k ≤ n`,
`E_n[X_n^F] = n^{k↓} * forestBinomFactor n k 1 R * forestConst F r`. -/
theorem integral_forestCount_tree {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (F : SimpleGraph (Fin k)) (hF : F.IsTree) (r : Fin k → ℕ)
    (hRk : (∑ i : Fin k, r i) + k ≤ n) :
    ∫ T, forestCount F r T ∂(deakTreeMeasure n hn) =
      (Nat.descFactorial n k : ℝ) *
        forestBinomFactor n k 1 (∑ i : Fin k, r i) *
        (forestConst F r : ℝ) := by
  have hc1 : Nat.card F.ConnectedComponent = 1 := by
    let _ : Unique F.ConnectedComponent :=
      ⟨⟨F.connectedComponentMk hF.connected.nonempty.some⟩,
        fun C ↦ Quot.inductionOn C fun v ↦ Quot.sound (hF.connected v _)⟩
    exact Nat.card_unique
  have hR : (∑ i : Fin k, r i) + k + 2 ≤ n + 2 * Nat.card F.ConnectedComponent := by omega
  simpa only [hc1] using integral_forestCount hn hk F hF.isAcyclic r hR

end ForestProbSection

end Papers.arxiv_1401_2521
