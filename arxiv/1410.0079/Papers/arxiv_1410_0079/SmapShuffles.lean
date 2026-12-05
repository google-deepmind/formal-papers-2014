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

public import Papers.arxiv_1410_0079.RestrictedOperations

/-!
# Smaps and Overlapping Shuffles in `QSym`

Formalizes `smapWeight`, `IsOverlappingShuffle`, `IsSmap`, `overlappingShuffleCount`, `smapCount`,
and the monomial-basis expansions `qsymMonomial_prec_qsymMonomial_eq_sum` and
`qsymMonomial_mul_eq_sum_overlappingShuffle` (Proposition 3.5 Claim 1 and Remark 3.6,
`eq.rmk.smaps.1`, `eq.rmk.smaps.2`) from Darij Grinberg, *"Dual immaculate creation operators and
a dendriform algebra structure on the quasisymmetric functions"* (`arXiv:1410.0079v10`) under
standard Lean axioms.

## Main declarations

- `smapWeight`, `IsOverlappingShuffle`, `IsSmap`, `overlappingShuffleCount`, `smapCount`.
- `overlappingShuffleCount_eq_zero_of_ne`, `smapCount_eq_zero_of_ne`.
- `qsymMonomial_prec_qsymMonomial_eq_sum`, `qsymMonomial_mul_eq_sum_overlappingShuffle`.
-/

public section

namespace Papers.arxiv_1410_0079

open Finset

section SmapShuffles

/-- Weight function `ρ` on `Fin α.length ⊕ Fin β.length` sending `(0, p)` to `α[p]` and
`(1, q)` to `β[q]`. -/
def smapWeight (α β : List ℕ+) : Fin α.length ⊕ Fin β.length → ℕ
  | Sum.inl p => α[p.val].val
  | Sum.inr q => β[q.val].val

theorem smapWeight_def (α β : List ℕ+) :
    smapWeight α β = Sum.elim (fun p : Fin α.length ↦ α[p.val].val)
      (fun q : Fin β.length ↦ β[q.val].val) := by
  funext s; cases s <;> rfl

@[simp, grind =]
theorem smapWeight_inl (α β : List ℕ+) (p : Fin α.length) :
    smapWeight α β (Sum.inl p) = α[p.val].val := by rw [smapWeight]

@[simp, grind =]
theorem smapWeight_inr (α β : List ℕ+) (q : Fin β.length) :
    smapWeight α β (Sum.inr q) = β[q.val].val := by rw [smapWeight]

/-- An overlapping shuffle `(α, β) → γ` (Remark `rmk.QSym.closed`): a map
`f : Fin α.length ⊕ Fin β.length → Fin γ.length` strictly increasing on both summands whose
fiber weight sums equal `γ`. -/
def IsOverlappingShuffle (α β γ : List ℕ+)
    (f : Fin α.length ⊕ Fin β.length → Fin γ.length) : Prop :=
  StrictMono (f ∘ Sum.inl) ∧ StrictMono (f ∘ Sum.inr) ∧
    ∀ u : Fin γ.length, ∑ s ∈ univ.filter (f · = u), smapWeight α β s = γ[u.val].val

theorem isOverlappingShuffle_def (α β γ : List ℕ+)
    (f : Fin α.length ⊕ Fin β.length → Fin γ.length) :
    IsOverlappingShuffle α β γ f =
      (StrictMono (f ∘ Sum.inl) ∧ StrictMono (f ∘ Sum.inr) ∧
        ∀ u : Fin γ.length, ∑ s ∈ univ.filter (f · = u), smapWeight α β s = γ[u.val].val) := by
  rw [IsOverlappingShuffle]

@[simp, grind =]
theorem isOverlappingShuffle_iff (α β γ : List ℕ+)
    (f : Fin α.length ⊕ Fin β.length → Fin γ.length) :
    IsOverlappingShuffle α β γ f ↔
      StrictMono (f ∘ Sum.inl) ∧ StrictMono (f ∘ Sum.inr) ∧
        ∀ u : Fin γ.length, ∑ s ∈ univ.filter (f · = u), smapWeight α β s = γ[u.val].val := by
  rw [isOverlappingShuffle_def]

/-- A `γ`-smap `(α, β) → γ` (Proposition 3.5, `prop.QSym.closed`): an overlapping shuffle
additionally satisfying `min (f(S₀)) < min (f(S₁))` in `ℕ∞` (with `min ∅ = ⊤`). -/
def IsSmap (α β γ : List ℕ+) (f : Fin α.length ⊕ Fin β.length → Fin γ.length) : Prop :=
  IsOverlappingShuffle α β γ f ∧
    (univ.inf (fun p : Fin α.length ↦ ((f (Sum.inl p)).val : ℕ∞)) <
      univ.inf (fun q : Fin β.length ↦ ((f (Sum.inr q)).val : ℕ∞)))

theorem isSmap_def (α β γ : List ℕ+)
    (f : Fin α.length ⊕ Fin β.length → Fin γ.length) :
    IsSmap α β γ f =
      (IsOverlappingShuffle α β γ f ∧
        (univ.inf (fun p : Fin α.length ↦ ((f (Sum.inl p)).val : ℕ∞)) <
          univ.inf (fun q : Fin β.length ↦ ((f (Sum.inr q)).val : ℕ∞)))) := by
  rw [IsSmap]

@[simp, grind =]
theorem isSmap_iff (α β γ : List ℕ+)
    (f : Fin α.length ⊕ Fin β.length → Fin γ.length) :
    IsSmap α β γ f ↔
      IsOverlappingShuffle α β γ f ∧
        (univ.inf (fun p : Fin α.length ↦ ((f (Sum.inl p)).val : ℕ∞)) <
          univ.inf (fun q : Fin β.length ↦ ((f (Sum.inr q)).val : ℕ∞))) := by
  rw [isSmap_def]

/-- Number `t_{α, β}^γ` of overlapping shuffles `(α, β) → γ`. -/
noncomputable def overlappingShuffleCount (α β γ : List ℕ+) : ℕ := by
  classical exact Fintype.card {f : Fin α.length ⊕ Fin β.length → Fin γ.length //
    IsOverlappingShuffle α β γ f}

/-- Number `s_{α, β}^γ` of `γ`-smaps `(α, β) → γ`. -/
noncomputable def smapCount (α β γ : List ℕ+) : ℕ := by
  classical exact Fintype.card {f : Fin α.length ⊕ Fin β.length → Fin γ.length //
    IsSmap α β γ f}

private lemma sum_smapWeight_eq (α β : List ℕ+) :
    ∑ s : Fin α.length ⊕ Fin β.length, smapWeight α β s =
      NSym.compWeight α + NSym.compWeight β := by
  rw [Fintype.sum_sum_type]
  have hL : (∑ p : Fin α.length, α[p.val].val) = NSym.compWeight α := by
    rw [NSym.compWeight_def, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ ↦ by simp)
  have hR : (∑ q : Fin β.length, β[q.val].val) = NSym.compWeight β := by
    rw [NSym.compWeight_def, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ ↦ by simp)
  simpa only [smapWeight_inl, smapWeight_inr] using congrArg₂ (· + ·) hL hR

private lemma compWeight_eq_of_isOverlappingShuffle {α β γ : List ℕ+}
    {f : Fin α.length ⊕ Fin β.length → Fin γ.length}
    (hf : IsOverlappingShuffle α β γ f) :
    NSym.compWeight γ = NSym.compWeight α + NSym.compWeight β := by
  classical
  have hsum : ∑ u : Fin γ.length, γ[u.val].val = NSym.compWeight γ := by
    rw [NSym.compWeight_def, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ ↦ by simp)
  rw [← hsum, ← sum_smapWeight_eq]
  simp_rw [← hf.2.2]
  exact Finset.sum_fiberwise univ f (smapWeight α β)

theorem overlappingShuffleCount_eq_zero_of_ne {α β γ : List ℕ+}
    (h : NSym.compWeight γ ≠ NSym.compWeight α + NSym.compWeight β) :
    overlappingShuffleCount α β γ = 0 := by
  classical rw [overlappingShuffleCount, Fintype.card_eq_zero_iff]
  exact ⟨fun f ↦ absurd (compWeight_eq_of_isOverlappingShuffle f.2) h⟩

theorem smapCount_eq_zero_of_ne {α β γ : List ℕ+}
    (h : NSym.compWeight γ ≠ NSym.compWeight α + NSym.compWeight β) :
    smapCount α β γ = 0 := by
  classical rw [smapCount, Fintype.card_eq_zero_iff]
  exact ⟨fun f ↦ absurd (compWeight_eq_of_isOverlappingShuffle f.2.1) h⟩

private lemma parikhComp_eq_orderEmb_sum_single (q : ℕ+ →₀ ℕ) :
    ∃ k : Fin (NSym.parikhComp q).length ↪o ℕ+,
      q = ∑ u : Fin (NSym.parikhComp q).length,
        Finsupp.single (k u) (NSym.parikhComp q)[u.val].val ∧
      q.support = univ.image k := by
  obtain ⟨k, hq, _⟩ := NSym.existsUnique_orderEmb_of_parikhComp_eq (m := q) rfl
  refine ⟨k, hq, ?_⟩
  conv_lhs => rw [hq]
  ext x
  simp only [Finsupp.mem_support_iff, mem_image, mem_univ, true_and, Finsupp.finsetSum_apply]
  refine ⟨fun hx ↦ by_contra fun hnot ↦ hx (Finset.sum_eq_zero fun u _ ↦
    Finsupp.single_eq_of_ne fun heq ↦ hnot ⟨u, heq.symm⟩), fun ⟨u, hu⟩ ↦ ?_⟩
  rw [← hu, Finset.sum_eq_single u (fun v _ hv ↦ Finsupp.single_eq_of_ne (k.injective.ne hv.symm))
    (fun h ↦ absurd (mem_univ u) h), Finsupp.single_eq_same]
  exact (NSym.parikhComp q)[u.val].pos.ne'

private lemma minSupp_sum_single_orderEmb {n : ℕ} (k : Fin n ↪o ℕ+)
    (g : Fin n → ℕ) (hg : ∀ i, 0 < g i) :
    minSupp (∑ i : Fin n, Finsupp.single (k i) (g i)) =
      univ.inf (fun i : Fin n ↦ ((k i).val : ℕ∞)) := by
  have hsupp : (∑ i : Fin n, Finsupp.single (k i) (g i)).support = univ.image k := by
    ext x
    simp only [Finsupp.mem_support_iff, mem_image, mem_univ, true_and, Finsupp.finsetSum_apply]
    refine ⟨fun hx ↦ by_contra fun hnot ↦ hx (Finset.sum_eq_zero fun i _ ↦
      Finsupp.single_eq_of_ne fun h ↦ hnot ⟨i, h.symm⟩), fun ⟨i, hi⟩ ↦ ?_⟩
    rw [← hi, Finset.sum_eq_single i (fun j _ hj ↦ Finsupp.single_eq_of_ne (k.injective.ne hj.symm))
      (fun h ↦ absurd (mem_univ i) h), Finsupp.single_eq_same]
    exact (hg i).ne'
  rw [minSupp_def, hsupp, Finset.inf_image]; rfl

private lemma strictMono_orderEmb_comp {n m : ℕ} (k : Fin m ↪o ℕ+) (f : Fin n → Fin m) :
    StrictMono f ↔ StrictMono (k ∘ f) :=
  ⟨fun hf _ _ h ↦ k.strictMono (hf h), fun hkf _ _ h ↦ k.lt_iff_lt.mp (hkf h)⟩

private lemma inf_orderEmb_lt_iff {n₁ n₂ m : ℕ} (k : Fin m ↪o ℕ+)
    (f₁ : Fin n₁ → Fin m) (f₂ : Fin n₂ → Fin m) :
    (univ.inf (fun p : Fin n₁ ↦ ((k (f₁ p)).val : ℕ∞)) <
      univ.inf (fun q : Fin n₂ ↦ ((k (f₂ q)).val : ℕ∞))) ↔
      (univ.inf (fun p : Fin n₁ ↦ ((f₁ p).val : ℕ∞)) <
        univ.inf (fun q : Fin n₂ ↦ ((f₂ q).val : ℕ∞))) := by
  cases n₁ with
  | zero => simp only [Finset.univ_eq_empty, Finset.inf_empty, not_top_lt]
  | succ n₁ =>
      cases n₂ with
      | zero =>
          simp only [Finset.univ_eq_empty, Finset.inf_empty]
          have h1 : (univ.inf fun p : Fin (n₁ + 1) ↦ ((k (f₁ p)).val : ℕ∞)) < ⊤ :=
            lt_of_le_of_lt (Finset.inf_le (mem_univ (0 : Fin (n₁ + 1)))) (ENat.natCast_lt_top _)
          have h2 : (univ.inf fun p : Fin (n₁ + 1) ↦ ((f₁ p).val : ℕ∞)) < ⊤ :=
            lt_of_le_of_lt (Finset.inf_le (mem_univ (0 : Fin (n₁ + 1)))) (ENat.natCast_lt_top _)
          simp [h1, h2]
      | succ n₂ =>
          obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_inf univ
            (Finset.univ_nonempty (α := Fin (n₁ + 1))) (fun p ↦ ((f₁ p).val : ℕ∞))
          obtain ⟨q₀, -, hq₀⟩ := Finset.exists_mem_eq_inf univ
            (Finset.univ_nonempty (α := Fin (n₂ + 1))) (fun q ↦ ((f₂ q).val : ℕ∞))
          have hinf {a : ℕ} (g : Fin (a + 1) → Fin m) (x₀ : Fin (a + 1))
              (hx₀ : univ.inf (fun t : Fin (a + 1) ↦ ((g t).val : ℕ∞)) = ((g x₀).val : ℕ∞)) :
              (univ.inf fun t : Fin (a + 1) ↦ ((k (g t)).val : ℕ∞)) = ((k (g x₀)).val : ℕ∞) := by
            refine le_antisymm (Finset.inf_le (mem_univ x₀)) (Finset.le_inf fun t _ ↦ ?_)
            have hle : (g x₀).val ≤ (g t).val :=
              ENat.natCast_le_natCast.mp (hx₀ ▸ Finset.inf_le (mem_univ t))
            exact ENat.natCast_le_natCast.mpr ((PNat.coe_le_coe _ _).mpr (k.monotone hle))
          rw [hinf f₁ p₀ hp₀, hinf f₂ q₀ hq₀, hp₀, hq₀, ENat.natCast_lt_natCast,
            ENat.natCast_lt_natCast, PNat.coe_lt_coe, k.lt_iff_lt, Fin.lt_def]

private lemma sum_single_eq_sum_filter {α β γ : List ℕ+}
    (k : Fin γ.length ↪o ℕ+) (f : Fin α.length ⊕ Fin β.length → Fin γ.length)
    (hf : ∀ u : Fin γ.length, ∑ s ∈ univ.filter (f · = u), smapWeight α β s = γ[u.val].val) :
    (∑ p : Fin α.length, Finsupp.single (k (f (Sum.inl p))) α[p.val].val) +
      (∑ r : Fin β.length, Finsupp.single (k (f (Sum.inr r))) β[r.val].val) =
      ∑ u : Fin γ.length, Finsupp.single (k u) γ[u.val].val := by
  classical
  have hL : (∑ p : Fin α.length, Finsupp.single (k (f (Sum.inl p))) α[p.val].val) +
      (∑ r : Fin β.length, Finsupp.single (k (f (Sum.inr r))) β[r.val].val) =
      ∑ s : Fin α.length ⊕ Fin β.length, Finsupp.single (k (f s)) (smapWeight α β s) := by
    rw [Fintype.sum_sum_type]; rfl
  rw [hL, ← Finset.sum_fiberwise univ f fun s ↦ Finsupp.single (k (f s)) (smapWeight α β s)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_congr rfl fun s hs ↦ by rw [(mem_filter.mp hs).2], ← hf u]
  ext x; simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hx : k u = x <;> simp [hx]

private lemma exists_preimage_orderEmb_of_le {γ : List ℕ+} {q : ℕ+ →₀ ℕ}
    (k : Fin γ.length ↪o ℕ+) (hk : q.support = univ.image k) {m : ℕ+ →₀ ℕ} (hm : m ≤ q)
    {α : List ℕ+} {iEmb : Fin α.length ↪o ℕ+}
    (hi : m = ∑ i : Fin α.length, Finsupp.single (iEmb i) α[i.val].val) (i : Fin α.length) :
    ∃ u : Fin γ.length, k u = iEmb i := by
  have him : iEmb i ∈ m.support := by
    rw [hi, Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ Finsupp.single_eq_of_ne (iEmb.injective.ne hj.symm))
      (fun h ↦ absurd (mem_univ i) h), Finsupp.single_eq_same]
    exact α[i.val].pos.ne'
  have hqx : iEmb i ∈ q.support := Finsupp.mem_support_iff.mpr (ne_zero_of_lt (lt_of_lt_of_le
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp him)) (hm (iEmb i))))
  simpa [hk] using hqx

private noncomputable def shuffleToSpair (α β : List ℕ+) (q : ℕ+ →₀ ℕ)
    (k : Fin (NSym.parikhComp q).length ↪o ℕ+)
    (hk : q = ∑ u : Fin (NSym.parikhComp q).length,
      Finsupp.single (k u) (NSym.parikhComp q)[u.val].val) :
    {f : Fin α.length ⊕ Fin β.length → Fin (NSym.parikhComp q).length //
      IsOverlappingShuffle α β (NSym.parikhComp q) f} →
    {p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) //
      p ∈ Finset.antidiagonal q ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β} :=
  fun ⟨f, hf⟩ ↦
    let kL : Fin α.length ↪o ℕ+ :=
      OrderEmbedding.ofStrictMono (k ∘ f ∘ Sum.inl) (k.strictMono.comp hf.1)
    let kR : Fin β.length ↪o ℕ+ :=
      OrderEmbedding.ofStrictMono (k ∘ f ∘ Sum.inr) (k.strictMono.comp hf.2.1)
    ⟨(∑ p : Fin α.length, Finsupp.single (kL p) α[p.val].val,
      ∑ r : Fin β.length, Finsupp.single (kR r) β[r.val].val),
     ⟨Finset.mem_antidiagonal.mpr ((sum_single_eq_sum_filter k f hf.2.2).trans hk.symm),
      NSym.parikhComp_sum_single kL, NSym.parikhComp_sum_single kR⟩⟩

private noncomputable def spairToShuffle (α β : List ℕ+) (q : ℕ+ →₀ ℕ)
    (k : Fin (NSym.parikhComp q).length ↪o ℕ+)
    (hkq : q = ∑ u : Fin (NSym.parikhComp q).length,
        Finsupp.single (k u) (NSym.parikhComp q)[u.val].val ∧
      q.support = univ.image k) :
    {p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) //
      p ∈ Finset.antidiagonal q ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β} →
    {f : Fin α.length ⊕ Fin β.length → Fin (NSym.parikhComp q).length //
      IsOverlappingShuffle α β (NSym.parikhComp q) f} :=
  fun ⟨p, hmem, hm_par, hn_par⟩ ↦
    have hmq : p.1 + p.2 = q := Finset.mem_antidiagonal.mp hmem
    let iEmb := (NSym.existsUnique_orderEmb_of_parikhComp_eq hm_par).exists.choose
    let jEmb := (NSym.existsUnique_orderEmb_of_parikhComp_eq hn_par).exists.choose
    have hi_eq : p.1 = ∑ i : Fin α.length, Finsupp.single (iEmb i) α[i.val].val :=
      (NSym.existsUnique_orderEmb_of_parikhComp_eq hm_par).exists.choose_spec
    have hj_eq : p.2 = ∑ j : Fin β.length, Finsupp.single (jEmb j) β[j.val].val :=
      (NSym.existsUnique_orderEmb_of_parikhComp_eq hn_par).exists.choose_spec
    have hi_mem : ∀ i : Fin α.length, ∃ u : Fin (NSym.parikhComp q).length, k u = iEmb i :=
      exists_preimage_orderEmb_of_le k hkq.2
        (fun x ↦ by rw [← hmq]; exact Nat.le_add_right _ _) hi_eq
    have hj_mem : ∀ j : Fin β.length, ∃ v : Fin (NSym.parikhComp q).length, k v = jEmb j :=
      exists_preimage_orderEmb_of_le k hkq.2
        (fun x ↦ by rw [← hmq]; exact Nat.le_add_left _ _) hj_eq
    let f : Fin α.length ⊕ Fin β.length → Fin (NSym.parikhComp q).length :=
      Sum.elim (fun i ↦ (hi_mem i).choose) (fun j ↦ (hj_mem j).choose)
    ⟨f, ⟨(strictMono_orderEmb_comp k _).mpr ((funext fun i ↦ (hi_mem i).choose_spec :
            k ∘ f ∘ Sum.inl = iEmb) ▸ iEmb.strictMono),
         (strictMono_orderEmb_comp k _).mpr ((funext fun j ↦ (hj_mem j).choose_spec :
            k ∘ f ∘ Sum.inr = jEmb) ▸ jEmb.strictMono), fun u ↦ by
      have hsum : (∑ s : Fin α.length ⊕ Fin β.length,
          Finsupp.single (k (f s)) (smapWeight α β s)) =
          ∑ v : Fin (NSym.parikhComp q).length,
            Finsupp.single (k v) (NSym.parikhComp q)[v.val].val := by
        rw [Fintype.sum_sum_type]
        calc (∑ p : Fin α.length, Finsupp.single (k (f (Sum.inl p))) α[p.val].val) +
            ∑ r : Fin β.length, Finsupp.single (k (f (Sum.inr r))) β[r.val].val
          _ = (∑ idx : Fin α.length, Finsupp.single (iEmb idx) α[idx.val].val) +
              ∑ idx : Fin β.length, Finsupp.single (jEmb idx) β[idx.val].val := by
              congr 1 <;> refine Finset.sum_congr rfl fun idx _ ↦ ?_
              · exact congrArg (Finsupp.single · α[idx.val].val) (hi_mem idx).choose_spec
              · exact congrArg (Finsupp.single · β[idx.val].val) (hj_mem idx).choose_spec
          _ = q := by rw [← hi_eq, ← hj_eq, hmq]
          _ = _ := hkq.1
      have hat := congrArg (fun t : ℕ+ →₀ ℕ ↦ t (k u)) hsum
      rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single u
        (fun v _ hv ↦ Finsupp.single_eq_of_ne (k.injective.ne hv.symm))
        (fun h ↦ absurd (mem_univ u) h), Finsupp.single_eq_same] at hat
      rw [← hat, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ ↦ by
        simp only [Finsupp.single_apply, k.injective.eq_iff, eq_comm]⟩⟩

private noncomputable def shuffleEquivSpair (α β : List ℕ+) (q : ℕ+ →₀ ℕ) :
    {f : Fin α.length ⊕ Fin β.length → Fin (NSym.parikhComp q).length //
      IsOverlappingShuffle α β (NSym.parikhComp q) f} ≃
    {p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) //
      p ∈ Finset.antidiagonal q ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β} := by
  classical
  let k := (parikhComp_eq_orderEmb_sum_single q).choose
  have hkq := (parikhComp_eq_orderEmb_sum_single q).choose_spec
  have hkl (p : {p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) //
      p ∈ Finset.antidiagonal q ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β}) (i) :
      k ((spairToShuffle α β q k hkq p).1 (Sum.inl i)) =
        (NSym.existsUnique_orderEmb_of_parikhComp_eq p.2.2.1).exists.choose i := by
    rcases p with ⟨p, hmem, hm_par, hn_par⟩
    exact (exists_preimage_orderEmb_of_le k hkq.2
      (fun x ↦ by rw [← Finset.mem_antidiagonal.mp hmem]; exact Nat.le_add_right _ _)
      (NSym.existsUnique_orderEmb_of_parikhComp_eq hm_par).exists.choose_spec i).choose_spec
  have hkr (p : {p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) //
      p ∈ Finset.antidiagonal q ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β}) (j) :
      k ((spairToShuffle α β q k hkq p).1 (Sum.inr j)) =
        (NSym.existsUnique_orderEmb_of_parikhComp_eq p.2.2.2).exists.choose j := by
    rcases p with ⟨p, hmem, hm_par, hn_par⟩
    exact (exists_preimage_orderEmb_of_le k hkq.2
      (fun x ↦ by rw [← Finset.mem_antidiagonal.mp hmem]; exact Nat.le_add_left _ _)
      (NSym.existsUnique_orderEmb_of_parikhComp_eq hn_par).exists.choose_spec j).choose_spec
  refine ⟨shuffleToSpair α β q k hkq.1, spairToShuffle α β q k hkq,
    fun ⟨f, hf⟩ ↦ Subtype.ext (funext fun s ↦ ?_), fun p ↦ Subtype.ext (Prod.ext ?_ ?_)⟩
  · let hto := shuffleToSpair α β q k hkq.1 ⟨f, hf⟩
    have hi := NSym.existsUnique_orderEmb_of_parikhComp_eq hto.2.2.1
    have hj := NSym.existsUnique_orderEmb_of_parikhComp_eq hto.2.2.2
    let kL : Fin α.length ↪o ℕ+ :=
      OrderEmbedding.ofStrictMono (k ∘ f ∘ Sum.inl) (k.strictMono.comp hf.1)
    let kR : Fin β.length ↪o ℕ+ :=
      OrderEmbedding.ofStrictMono (k ∘ f ∘ Sum.inr) (k.strictMono.comp hf.2.1)
    cases s with
    | inl i => exact k.injective ((hkl hto i).trans
        (congrFun (congrArg DFunLike.coe (hi.unique hi.exists.choose_spec rfl)) i))
    | inr j => exact k.injective ((hkr hto j).trans
        (congrFun (congrArg DFunLike.coe (hj.unique hj.exists.choose_spec rfl)) j))
  · dsimp [shuffleToSpair]
    conv_rhs => rw [(NSym.existsUnique_orderEmb_of_parikhComp_eq p.2.2.1).exists.choose_spec]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (Finsupp.single · α[i.val].val) (hkl p i)
  · dsimp [shuffleToSpair]
    conv_rhs => rw [(NSym.existsUnique_orderEmb_of_parikhComp_eq p.2.2.2).exists.choose_spec]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (Finsupp.single · β[j.val].val) (hkr p j)

private noncomputable def smapEquivSpair (α β : List ℕ+) (q : ℕ+ →₀ ℕ) :
    {f : Fin α.length ⊕ Fin β.length → Fin (NSym.parikhComp q).length //
      IsSmap α β (NSym.parikhComp q) f} ≃
    {p : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ) //
      p ∈ Finset.antidiagonal q ∧ NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β ∧
        minSupp p.1 < minSupp p.2} := by
  classical
  let k := (parikhComp_eq_orderEmb_sum_single q).choose
  have hkq := (parikhComp_eq_orderEmb_sum_single q).choose_spec
  let e := shuffleEquivSpair α β q
  have hmin (f : {f : Fin α.length ⊕ Fin β.length → Fin (NSym.parikhComp q).length //
      IsOverlappingShuffle α β (NSym.parikhComp q) f}) :
      minSupp (e f).1.1 < minSupp (e f).1.2 ↔
        (univ.inf (fun i : Fin α.length ↦ ((f.1 (Sum.inl i)).val : ℕ∞)) <
          univ.inf (fun j : Fin β.length ↦ ((f.1 (Sum.inr j)).val : ℕ∞))) := by
    rcases f with ⟨f, hf⟩
    change minSupp (shuffleToSpair α β q k hkq.1 ⟨f, hf⟩).1.1 <
      minSupp (shuffleToSpair α β q k hkq.1 ⟨f, hf⟩).1.2 ↔ _
    dsimp [shuffleToSpair]
    let kL : Fin α.length ↪o ℕ+ :=
      OrderEmbedding.ofStrictMono (k ∘ f ∘ Sum.inl) (k.strictMono.comp hf.1)
    let kR : Fin β.length ↪o ℕ+ :=
      OrderEmbedding.ofStrictMono (k ∘ f ∘ Sum.inr) (k.strictMono.comp hf.2.1)
    rw [show (∑ p : Fin α.length, Finsupp.single (k (f (Sum.inl p))) α[p.val].val) =
        ∑ p : Fin α.length, Finsupp.single (kL p) α[p.val].val from rfl,
      show (∑ r : Fin β.length, Finsupp.single (k (f (Sum.inr r))) β[r.val].val) =
        ∑ r : Fin β.length, Finsupp.single (kR r) β[r.val].val from rfl,
      minSupp_sum_single_orderEmb kL _ fun i ↦ α[i.val].pos,
      minSupp_sum_single_orderEmb kR _ fun j ↦ β[j.val].pos]
    exact inf_orderEmb_lt_iff k (f ∘ Sum.inl) (f ∘ Sum.inr)
  exact
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨(e ⟨f, hf.1⟩).1, (e ⟨f, hf.1⟩).2.1, (e ⟨f, hf.1⟩).2.2.1, (e ⟨f, hf.1⟩).2.2.2,
          (hmin ⟨f, hf.1⟩).mpr hf.2⟩
      invFun := fun ⟨p, hmem, hm, hn, _⟩ ↦
        ⟨(e.symm ⟨p, hmem, hm, hn⟩).1, (e.symm ⟨p, hmem, hm, hn⟩).2,
          (hmin (e.symm ⟨p, hmem, hm, hn⟩)).mp (by
            have he : (e (e.symm ⟨p, hmem, hm, hn⟩)).1 = p :=
              congrArg Subtype.val (e.apply_symm_apply ⟨p, hmem, hm, hn⟩)
            rwa [he])⟩
      left_inv := fun ⟨f, hf⟩ ↦
        Subtype.ext (congrArg (fun x : {f // IsOverlappingShuffle α β (NSym.parikhComp q) f} ↦
          x.1) (e.left_inv ⟨f, hf.1⟩))
      right_inv := fun ⟨p, hmem, hm, hn, _⟩ ↦
        Subtype.ext (congrArg (fun x : {p // p ∈ Finset.antidiagonal q ∧
            NSym.parikhComp p.1 = α ∧ NSym.parikhComp p.2 = β} ↦ x.1)
          (e.right_inv ⟨p, hmem, hm, hn⟩)) }

private lemma qsymMonomial_sum_helper {R : Type*} [CommSemiring R] (α β : List ℕ+)
    (c : List ℕ+ → ℕ)
    (hc_ne : ∀ {γ}, NSym.compWeight γ ≠ NSym.compWeight α + NSym.compWeight β → c γ = 0)
    (lhs : MvPowerSeries ℕ+ R)
    (hlhs : ∀ q, MvPowerSeries.coeff q lhs = (c (NSym.parikhComp q) : R)) :
    lhs = ∑ γ ∈ NSym.compsOfWeight (NSym.compWeight α + NSym.compWeight β),
      (c γ : R) • (NSym.qsymMonomial R γ : MvPowerSeries ℕ+ R) := by
  classical
  ext q; rw [hlhs q, map_sum]
  have hterm (γ : List ℕ+) : MvPowerSeries.coeff (R := R) q
      ((c γ : R) • (NSym.qsymMonomial R γ : MvPowerSeries ℕ+ R)) =
      if NSym.parikhComp q = γ then (c γ : R) else 0 := by
    rw [MvPowerSeries.coeff_smul, NSym.coeff_qsymMonomial]; split_ifs <;> simp
  simp_rw [hterm]
  by_cases hdeg : NSym.compWeight (NSym.parikhComp q) = NSym.compWeight α + NSym.compWeight β
  · rw [Finset.sum_eq_single (NSym.parikhComp q) (fun γ _ hne ↦ by simp [hne.symm])
      (fun hnot ↦ absurd (NSym.mem_compsOfWeight_iff.mpr hdeg) hnot)]; simp
  · rw [hc_ne hdeg, Nat.cast_zero, eq_comm]
    refine Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right_iff.mpr fun h ↦ by
      rw [← h, NSym.mem_compsOfWeight_iff] at hγ; exact absurd hγ hdeg

/-- Explicit combinatorial expansion of `M_α ≺ M_β` in the monomial basis (Remark 3.6,
`eq.rmk.smaps.1`). -/
theorem qsymMonomial_prec_qsymMonomial_eq_sum {R : Type*} [CommSemiring R] (α β : List ℕ+) :
    prec R (NSym.qsymMonomial R α : MvPowerSeries ℕ+ R) (NSym.qsymMonomial R β : _) =
      ∑ γ ∈ NSym.compsOfWeight (NSym.compWeight α + NSym.compWeight β),
        (smapCount α β γ : R) • (NSym.qsymMonomial R γ : MvPowerSeries ℕ+ R) := by
  classical
  refine qsymMonomial_sum_helper α β (smapCount α β) smapCount_eq_zero_of_ne _ fun q ↦ ?_
  rw [coeff_prec]
  have hsum : (∑ p ∈ Finset.antidiagonal q,
      if minSupp p.1 < minSupp p.2 then
        MvPowerSeries.coeff (R := R) p.1 (NSym.qsymMonomial R α : MvPowerSeries ℕ+ R) *
          MvPowerSeries.coeff (R := R) p.2 (NSym.qsymMonomial R β : MvPowerSeries ℕ+ R) else 0) =
      ∑ p ∈ (Finset.antidiagonal q).filter (fun p ↦ NSym.parikhComp p.1 = α ∧
        NSym.parikhComp p.2 = β ∧ minSupp p.1 < minSupp p.2), (1 : R) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [NSym.coeff_qsymMonomial, NSym.coeff_qsymMonomial]
    by_cases h0 : minSupp p.1 < minSupp p.2 <;> by_cases h1 : NSym.parikhComp p.1 = α <;>
      by_cases h2 : NSym.parikhComp p.2 = β <;> simp [h0, h1, h2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, smapCount]; congr 1; rw [← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun p ↦ by simp [Finset.mem_filter]).trans
    (smapEquivSpair α β q).symm)

/-- Explicit combinatorial expansion of `M_α * M_β` in the monomial basis (Remark 3.6,
`eq.rmk.smaps.2`). -/
theorem qsymMonomial_mul_eq_sum_overlappingShuffle {R : Type*} [CommSemiring R] (α β : List ℕ+) :
    (NSym.qsymMonomial R α : MvPowerSeries ℕ+ R) * (NSym.qsymMonomial R β : _) =
      ∑ γ ∈ NSym.compsOfWeight (NSym.compWeight α + NSym.compWeight β),
        (overlappingShuffleCount α β γ : R) • (NSym.qsymMonomial R γ : MvPowerSeries ℕ+ R) := by
  classical
  refine qsymMonomial_sum_helper α β (overlappingShuffleCount α β)
    overlappingShuffleCount_eq_zero_of_ne _ fun q ↦ ?_
  rw [MvPowerSeries.coeff_mul]
  have hsum : (∑ p ∈ Finset.antidiagonal q,
      MvPowerSeries.coeff (R := R) p.1 (NSym.qsymMonomial R α : MvPowerSeries ℕ+ R) *
        MvPowerSeries.coeff (R := R) p.2 (NSym.qsymMonomial R β : MvPowerSeries ℕ+ R)) =
      ∑ p ∈ (Finset.antidiagonal q).filter (fun p ↦ NSym.parikhComp p.1 = α ∧
        NSym.parikhComp p.2 = β), (1 : R) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [NSym.coeff_qsymMonomial, NSym.coeff_qsymMonomial]
    by_cases h1 : NSym.parikhComp p.1 = α <;> by_cases h2 : NSym.parikhComp p.2 = β <;>
      simp [h1, h2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, overlappingShuffleCount]
  congr 1; rw [← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun p ↦ by simp [Finset.mem_filter]).trans
    (shuffleEquivSpair α β q).symm)

end SmapShuffles

end Papers.arxiv_1410_0079
