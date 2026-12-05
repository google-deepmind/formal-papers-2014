module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil P Michnicki, "3-d topological quantum
   memory with a power-law energy barrier", arXiv:1406.4227, https://arxiv.org/abs/1406.4227,
   DOI: https://doi.org/10.1103/PhysRevLett.113.130501. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1406_4227.WeldingDefs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Finset.Max

/-!
# Appendix: Welding Theorem, Encoded-Qubit Count, and Locality Corollary

This module proves Lemma `\label{gen1}`, Theorem `\label{weldingtheorem}` (stabilizer and logical
generating sets under welding, plus the encoded-qubit count $n_1 + n_2 + m$), and Corollary
`\label{distance}` (locality preservation under welding) from the appendix (`main.tex:258-322`) of
Kamil P. Michnicki, *"3-d topological quantum memory with a power-law energy barrier"*
(`arXiv:1406.4227`).

## Main definitions

* `Papers.«arxiv-1406.4227».WellMatchedOn`, `Papers.«arxiv-1406.4227».WellMatchedNontrivialOn`:
  well-matched generating sets on the weld (`main.tex:258-260`).
* `Papers.«arxiv-1406.4227».LiteralIndepOnWeld`, `Papers.«arxiv-1406.4227».LinearIndepOnWeld`:
  literal and sharpened linear-independence-on-the-weld predicates (`main.tex:262-264`).
* `Papers.«arxiv-1406.4227».literalWeldedGen`, `Papers.«arxiv-1406.4227».localWeldedGen`:
  literal and local welded generating sets (`main.tex:270-271`).
* `Papers.«arxiv-1406.4227».opWidth`, `Papers.«arxiv-1406.4227».setWidth`:
  maximum qubit-support width $R(M)$ in a pseudometric space (`main.tex:308-310`).

## Main results

* `Papers.«arxiv-1406.4227».welding_lemma_gen1_right`,
  `Papers.«arxiv-1406.4227».welding_lemma_gen1_left` (Lemma `\label{gen1}`, `main.tex:278-290`).
* `Papers.«arxiv-1406.4227».welding_theorem_stabilizers`,
  `Papers.«arxiv-1406.4227».welding_theorem_logicals`,
  `Papers.«arxiv-1406.4227».welding_theorem_encoded_qubits` (Theorem `\label{weldingtheorem}`,
  `main.tex:266-303`).
* `Papers.«arxiv-1406.4227».welding_locality_corollary` (Corollary `\label{distance}`,
  `main.tex:312-322`).
-/

public section

noncomputable section

open Finset InformationTheory.Coding

namespace Papers.arxiv_1406_4227

/-! ### 1. Well-Matched and Independent-on-the-Weld Predicates -/

section WeldingPredicates

variable {ι : Type*} [DecidableEq ι]

/-- Two sets of operators `H₁` and `H₂` are *well matched* on the weld qubits `Q₁₂` when
$\theta_{12}(H_1) = \theta_{12}(H_2)$ (`main.tex:258-260`). -/
def WellMatchedOn (Q₁₂ : Finset ι) (H₁ H₂ : Set (PauliOp ι)) : Prop :=
  (∀ h₁ ∈ H₁, ∃ h₂ ∈ H₂, restrictOp Q₁₂ h₁ = restrictOp Q₁₂ h₂) ∧
    (∀ h₂ ∈ H₂, ∃ h₁ ∈ H₁, restrictOp Q₁₂ h₂ = restrictOp Q₁₂ h₁)

theorem wellMatchedOn_iff {Q₁₂ : Finset ι} {H₁ H₂ : Set (PauliOp ι)} :
    WellMatchedOn Q₁₂ H₁ H₂ ↔
      (∀ h₁ ∈ H₁, ∃ h₂ ∈ H₂, restrictOp Q₁₂ h₁ = restrictOp Q₁₂ h₂) ∧
        (∀ h₂ ∈ H₂, ∃ h₁ ∈ H₁, restrictOp Q₁₂ h₂ = restrictOp Q₁₂ h₁) :=
  Iff.rfl

/-- Two sets `H₁` and `H₂` are *well matched on nontrivial weld restrictions* when
$\{\theta_{12}(h) : h \in H_1, \theta_{12}(h) \neq 1\} =
\{\theta_{12}(h) : h \in H_2, \theta_{12}(h) \neq 1\}$. -/
def WellMatchedNontrivialOn (Q₁₂ : Finset ι) (H₁ H₂ : Set (PauliOp ι)) : Prop :=
  (∀ h₁ ∈ H₁, restrictOp Q₁₂ h₁ ≠ 1 → ∃ h₂ ∈ H₂, restrictOp Q₁₂ h₁ = restrictOp Q₁₂ h₂) ∧
    (∀ h₂ ∈ H₂, restrictOp Q₁₂ h₂ ≠ 1 → ∃ h₁ ∈ H₁, restrictOp Q₁₂ h₂ = restrictOp Q₁₂ h₁)

theorem wellMatchedNontrivialOn_iff {Q₁₂ : Finset ι} {H₁ H₂ : Set (PauliOp ι)} :
    WellMatchedNontrivialOn Q₁₂ H₁ H₂ ↔
      (∀ h₁ ∈ H₁, restrictOp Q₁₂ h₁ ≠ 1 → ∃ h₂ ∈ H₂, restrictOp Q₁₂ h₁ = restrictOp Q₁₂ h₂) ∧
        (∀ h₂ ∈ H₂, restrictOp Q₁₂ h₂ ≠ 1 → ∃ h₁ ∈ H₁, restrictOp Q₁₂ h₂ = restrictOp Q₁₂ h₁) :=
  Iff.rfl

/-- `WellMatchedOn` implies `WellMatchedNontrivialOn`. -/
theorem WellMatchedOn.toNontrivial {Q₁₂ : Finset ι} {H₁ H₂ : Set (PauliOp ι)}
    (h : WellMatchedOn Q₁₂ H₁ H₂) : WellMatchedNontrivialOn Q₁₂ H₁ H₂ :=
  ⟨fun h₁ hh₁ _ ↦ h.1 h₁ hh₁, fun h₂ hh₂ _ ↦ h.2 h₂ hh₂⟩

/-- Literal text of Definition 13 (`main.tex:262-264`): for $W = \{h \in H : \theta_{12}(h) \neq
1\}$, every nonempty finite subset $Y \subseteq W$ has product $\prod_{h \in Y} h \neq 1$. -/
def LiteralIndepOnWeld (Q₁₂ : Finset ι) (H : Set (PauliOp ι)) : Prop :=
  ∀ Y : Finset (PauliOp ι), (∀ h ∈ Y, h ∈ H ∧ restrictOp Q₁₂ h ≠ 1) → Y.Nonempty → zProd Y ≠ 1

theorem literalIndepOnWeld_iff {Q₁₂ : Finset ι} {H : Set (PauliOp ι)} :
    LiteralIndepOnWeld Q₁₂ H ↔
      ∀ Y : Finset (PauliOp ι),
        (∀ h ∈ Y, h ∈ H ∧ restrictOp Q₁₂ h ≠ 1) → Y.Nonempty → zProd Y ≠ 1 :=
  Iff.rfl

/-- Linear independence on the weld (`main.tex:262-264` sharpened per proof `main.tex:287` and
Corollary `main.tex:314`): for $W = \{h \in H : \theta_{12}(h) \neq 1\}$, every nonempty finite
subset $Y \subseteq W$ satisfies $\theta_{12}(\prod_{h \in Y} h) \neq 1$. -/
def LinearIndepOnWeld (Q₁₂ : Finset ι) (H : Set (PauliOp ι)) : Prop :=
  ∀ Y : Finset (PauliOp ι), (∀ h ∈ Y, h ∈ H ∧ restrictOp Q₁₂ h ≠ 1) →
    Y.Nonempty → restrictOp Q₁₂ (zProd Y) ≠ 1

theorem linearIndepOnWeld_iff {Q₁₂ : Finset ι} {H : Set (PauliOp ι)} :
    LinearIndepOnWeld Q₁₂ H ↔
      ∀ Y : Finset (PauliOp ι), (∀ h ∈ Y, h ∈ H ∧ restrictOp Q₁₂ h ≠ 1) →
        Y.Nonempty → restrictOp Q₁₂ (zProd Y) ≠ 1 :=
  Iff.rfl

/-- `LinearIndepOnWeld` strictly strengthens `LiteralIndepOnWeld`. -/
theorem LinearIndepOnWeld.toLiteral {Q₁₂ : Finset ι} {H : Set (PauliOp ι)}
    (h : LinearIndepOnWeld Q₁₂ H) : LiteralIndepOnWeld Q₁₂ H :=
  fun Y hY hne heq ↦ h Y hY hne (by rw [heq, restrictOp_one])

/-- `LinearIndepOnWeld` is inherited by subsets. -/
theorem LinearIndepOnWeld.mono {Q₁₂ : Finset ι} {H H' : Set (PauliOp ι)}
    (hsub : H ⊆ H') (h : LinearIndepOnWeld Q₁₂ H') : LinearIndepOnWeld Q₁₂ H :=
  fun Y hY ↦ h Y fun x hx ↦ ⟨hsub (hY x hx).1, (hY x hx).2⟩

end WeldingPredicates

/-! ### 2. Lemma `gen1`, Theorem `weldingtheorem`, and Encoded-Qubit Count -/

section WeldingTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `LinearIndepOnWeld` implies that `restrictOp Q₁₂` is injective on the weld-supported
subset $\{h \in H : \theta_{12}(h) \neq 1\}$. -/
theorem LinearIndepOnWeld.injOn_weld {Q₁₂ : Finset ι} {H : Set (PauliOp ι)}
    (hZ : ∀ h ∈ H, h ∈ zTypeSubgroup ι) (hInd : LinearIndepOnWeld Q₁₂ H)
    {a b : PauliOp ι} (ha : a ∈ H) (hb : b ∈ H)
    (ha_ne : restrictOp Q₁₂ a ≠ 1) (heq : restrictOp Q₁₂ a = restrictOp Q₁₂ b) : a = b := by
  by_contra hne
  have hb_ne : restrictOp Q₁₂ b ≠ 1 := heq ▸ ha_ne
  let Y : Finset (PauliOp ι) := {a, b}
  have hY : ∀ h ∈ Y, h ∈ H ∧ restrictOp Q₁₂ h ≠ 1 := by
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hb'
    · exact ⟨ha, ha_ne⟩
    · rw [Finset.mem_singleton.mp hb']; exact ⟨hb, hb_ne⟩
  have hprod : restrictOp Q₁₂ (zProd Y) = 1 := by
    rw [show Y = insert a {b} from rfl,
      zProd_insert (hZ a ha) (Finset.notMem_singleton.mpr hne),
      zProd_singleton (hZ b hb), restrictOp_mul_of_zType Q₁₂ (hZ a ha) (hZ b hb),
      ← heq, mul_self_of_mem_zTypeSubgroup (restrictOp_mem_zTypeSubgroup (hZ a ha))]
  exact hInd Y hY ⟨a, Finset.mem_insert_self a {b}⟩ hprod

/-- Literal welded generating set $\{h_1 h_2 \theta_{12}(h_1) : h_1 \in H_1, h_2 \in H_2,
\theta_{12}(h_1) = \theta_{12}(h_2)\}$ (`main.tex:270-271`). -/
def literalWeldedGen (Q₁₂ : Finset ι) (H₁ H₂ : Set (PauliOp ι)) : Set (PauliOp ι) :=
  {h | ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂,
    restrictOp Q₁₂ h₁ = restrictOp Q₁₂ h₂ ∧ h = h₁ * h₂ * restrictOp Q₁₂ h₁}

theorem mem_literalWeldedGen_iff {Q₁₂ : Finset ι} {H₁ H₂ : Set (PauliOp ι)} {h : PauliOp ι} :
    h ∈ literalWeldedGen Q₁₂ H₁ H₂ ↔
      ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂,
        restrictOp Q₁₂ h₁ = restrictOp Q₁₂ h₂ ∧ h = h₁ * h₂ * restrictOp Q₁₂ h₁ :=
  Iff.rfl

/-- Local welded generating set keeping bulk generators ($\theta_{12}(h) = 1$) intact and
welding only matching weld-supported pairs ($\theta_{12}(h_1) = \theta_{12}(h_2) \neq 1$). -/
def localWeldedGen (Q₁₂ : Finset ι) (H₁ H₂ : Set (PauliOp ι)) : Set (PauliOp ι) :=
  {h₁ ∈ H₁ | restrictOp Q₁₂ h₁ = 1} ∪
    {h₂ ∈ H₂ | restrictOp Q₁₂ h₂ = 1} ∪
    {h | ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂,
      restrictOp Q₁₂ h₁ = restrictOp Q₁₂ h₂ ∧
        restrictOp Q₁₂ h₁ ≠ 1 ∧ h = h₁ * h₂ * restrictOp Q₁₂ h₁}

theorem mem_localWeldedGen_iff {Q₁₂ : Finset ι} {H₁ H₂ : Set (PauliOp ι)} {h : PauliOp ι} :
    h ∈ localWeldedGen Q₁₂ H₁ H₂ ↔
      (h ∈ H₁ ∧ restrictOp Q₁₂ h = 1) ∨
        (h ∈ H₂ ∧ restrictOp Q₁₂ h = 1) ∨
        ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂,
          restrictOp Q₁₂ h₁ = restrictOp Q₁₂ h₂ ∧
            restrictOp Q₁₂ h₁ ≠ 1 ∧ h = h₁ * h₂ * restrictOp Q₁₂ h₁ := by
  simp only [localWeldedGen, Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- When `1 ∈ H₁` and `1 ∈ H₂`, `localWeldedGen` and `literalWeldedGen` generate the exact same
subgroup. -/
theorem closure_literalWeldedGen_eq_localWeldedGen {Q₁₂ : Finset ι} {H₁ H₂ : Set (PauliOp ι)}
    (h1 : (1 : PauliOp ι) ∈ H₁) (h2 : (1 : PauliOp ι) ∈ H₂) :
    Subgroup.closure (literalWeldedGen Q₁₂ H₁ H₂) =
      Subgroup.closure (localWeldedGen Q₁₂ H₁ H₂) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨a, ha, b, hb, heq, rfl⟩
    by_cases h12 : restrictOp Q₁₂ a = 1
    · have hb12 : restrictOp Q₁₂ b = 1 := heq.symm.trans h12
      rw [h12, mul_one]
      exact Subgroup.mul_mem _
        (Subgroup.subset_closure (.inl (.inl ⟨ha, h12⟩)))
        (Subgroup.subset_closure (.inl (.inr ⟨hb, hb12⟩)))
    · exact Subgroup.subset_closure (.inr ⟨a, ha, b, hb, heq, h12, rfl⟩)
  · rintro h ((⟨ha, h12⟩ | ⟨hb, h12⟩) | ⟨a, ha, b, hb, heq, _, rfl⟩)
    · exact Subgroup.subset_closure
        ⟨h, ha, 1, h2, by rw [h12, restrictOp_one], by rw [h12, mul_one, mul_one]⟩
    · exact Subgroup.subset_closure
        ⟨1, h1, h, hb, by rw [h12, restrictOp_one], by rw [restrictOp_one, one_mul, mul_one]⟩
    · exact Subgroup.subset_closure ⟨a, ha, b, hb, heq, rfl⟩

/-- Core linear-independence-on-the-weld lemma: if `H ⊆ zTypeOn Q₂` is linearly independent on
`Q₁ ∩ Q₂`, then every element $g \in \langle H \rangle$ with $\theta_1(g) = 1$ lies in the
subgroup generated by the bulk elements $\{h \in H : \theta_{12}(h) = 1\}$. -/
theorem mem_closure_bulk_of_restrictOp_eq_one {Q₁ Q₂ : Finset ι} {H : Set (PauliOp ι)}
    (hH : ∀ h ∈ H, h ∈ zTypeOn Q₂) (hInd : LinearIndepOnWeld (Q₁ ∩ Q₂) H)
    {g : PauliOp ι} (hg : g ∈ Subgroup.closure H) (h1 : restrictOp Q₁ g = 1) :
    g ∈ Subgroup.closure {h ∈ H | restrictOp (Q₁ ∩ Q₂) h = 1} := by
  classical
  have hHz : ∀ h ∈ H, h ∈ zTypeSubgroup ι := fun h hh ↦ (mem_zTypeOn_iff.mp (hH h hh)).1
  obtain ⟨Y, hY, rfl⟩ := (mem_closure_zType_iff hHz).mp hg
  let Y₀ : Finset (PauliOp ι) := Y.filter fun h ↦ restrictOp (Q₁ ∩ Q₂) h = 1
  let Yw : Finset (PauliOp ι) := Y.filter fun h ↦ restrictOp (Q₁ ∩ Q₂) h ≠ 1
  have hpart : Y = Y₀ ∪ Yw := by
    ext h; simp only [Y₀, Yw, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint Y₀ Yw :=
    Finset.disjoint_left.mpr fun h h0 hw ↦ (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp h0).2
  have hYw_empty : Yw = ∅ := by
    by_contra hne
    have hnonempty : Yw.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hY0_one : restrictOp (Q₁ ∩ Q₂) (zProd Y₀) = 1 := by
      rw [restrictOp_zProd]
      have hzero : (∑ h ∈ Y₀, (restrictOp (Q₁ ∩ Q₂) h).zVec) = 0 :=
        Finset.sum_eq_zero fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2, PauliOp.zVec_one]
      rw [hzero, PauliOp.pauliZ_zero]
    have hg12 : restrictOp (Q₁ ∩ Q₂) (zProd Y) = 1 := by
      have hg2 : zProd Y ∈ zTypeOn Q₂ := by
        rw [mem_zTypeOn_iff]
        refine ⟨zProd_mem_zTypeSubgroup Y, ?_⟩
        intro q hq
        rw [PauliOp.mem_support_iff] at hq
        have hqz : (∑ h ∈ Y, h.zVec) q ≠ 0 := by simpa [zProd_eq_pauliZ] using hq
        rw [Finset.sum_apply] at hqz
        obtain ⟨h, hhY, hhq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hqz
        exact (mem_zTypeOn_iff.mp (hH h (hY h hhY))).2 (PauliOp.mem_support_iff.mpr (.inr hhq))
      have hrew : restrictOp (Q₁ ∩ Q₂) (zProd Y) = restrictOp Q₁ (zProd Y) := by
        conv_rhs => rw [← restrictOp_eq_self_of_mem_zTypeOn hg2]
        exact (restrictOp_restrictOp Q₁ Q₂ (zProd Y)).symm
      rw [hrew, h1]
    have hYw_one : restrictOp (Q₁ ∩ Q₂) (zProd Yw) = 1 := by
      rw [hpart, zProd_union_disjoint hdisj,
        restrictOp_mul_of_zType (Q₁ ∩ Q₂) (zProd_mem_zTypeSubgroup Y₀)
          (zProd_mem_zTypeSubgroup Yw),
        hY0_one, one_mul] at hg12
      exact hg12
    exact hInd Yw (fun h hh ↦ ⟨hY h (Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2⟩)
      hnonempty hYw_one
  have hYeq : Y = Y₀ := by rw [hpart, hYw_empty, Finset.union_empty]
  rw [hYeq]
  have hH0 : ∀ h ∈ ({h ∈ H | restrictOp (Q₁ ∩ Q₂) h = 1} : Set (PauliOp ι)),
      h ∈ zTypeSubgroup ι := fun h hh ↦ hHz h hh.1
  exact (mem_closure_zType_iff hH0).mpr
    ⟨Y₀, fun h hh ↦ ⟨hY h (Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2⟩, rfl⟩

/-- **Lemma `\label{gen1}` (`main.tex:278-290`), stabilizer part (right side)**:
Under `LinearIndepOnWeld`, $H_3^{Z,\mathrm{loc}}$ generates every $h \in S_2^Z$ with
$\theta_1(h) = 1$. -/
theorem welding_lemma_gen1_stab_right {C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    {H₁Z H₂Z : Set (PauliOp ι)}
    (hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂)
    (hH₂_gen : Subgroup.closure H₂Z = zStabilizers C₂)
    (hInd₂ : LinearIndepOnWeld (Q₁ ∩ Q₂) H₂Z)
    {h : PauliOp ι} (hh : h ∈ zStabilizers C₂) (h1 : restrictOp Q₁ h = 1) :
    h ∈ Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) := by
  have hbulk := mem_closure_bulk_of_restrictOp_eq_one hH₂_supp hInd₂ (hH₂_gen.symm ▸ hh) h1
  refine Subgroup.closure_mono ?_ hbulk
  intro g hg; exact Or.inl (Or.inr hg)

/-- **Lemma `\label{gen1}` (`main.tex:278-290`), right side**:
Under `LinearIndepOnWeld`, $H_3^{Z,\mathrm{loc}} \cup L_3^{Z,\mathrm{loc}}$ generates every
$h \in N_2^Z(Q_2)$ with $\theta_1(h) = 1$. -/
theorem welding_lemma_gen1_right {C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    {H₁Z H₂Z L₁Z L₂Z : Set (PauliOp ι)}
    (hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂) (hL₂_supp : ∀ l ∈ L₂Z, l ∈ zTypeOn Q₂)
    (hH₂_gen : Subgroup.closure H₂Z = zStabilizers C₂)
    (hL₂_gen : IsMinimalZLogicalGen C₂ Q₂ L₂Z)
    (hInd₂ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₂Z ∪ L₂Z))
    {h : PauliOp ι} (hh : h ∈ zNormalizerOn C₂ Q₂) (h1 : restrictOp Q₁ h = 1) :
    h ∈ Subgroup.closure
      (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z ∪ localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z) := by
  have hgen : Subgroup.closure (H₂Z ∪ L₂Z) = zNormalizerOn C₂ Q₂ := by
    rw [Set.union_comm, Subgroup.closure_union, hH₂_gen,
      ← Subgroup.closure_eq (zStabilizers C₂), ← Subgroup.closure_union]
    exact (isMinimalZLogicalGen_iff.mp hL₂_gen).1
  have hsupp : ∀ g ∈ H₂Z ∪ L₂Z, g ∈ zTypeOn Q₂ := fun g hg ↦
    hg.elim (hH₂_supp g) (hL₂_supp g)
  have hbulk := mem_closure_bulk_of_restrictOp_eq_one hsupp hInd₂ (hgen.symm ▸ hh) h1
  refine Subgroup.closure_mono ?_ hbulk
  rintro g ⟨hgH | hgL, hg12⟩
  · exact Or.inl (Or.inl (Or.inr ⟨hgH, hg12⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨hgL, hg12⟩))

/-- **Lemma `\label{gen1}` (`main.tex:278-290`), left side**:
Under `LinearIndepOnWeld`, $H_3^{Z,\mathrm{loc}} \cup L_3^{Z,\mathrm{loc}}$ generates every
$h \in N_1^Z(Q_1)$ with $\theta_2(h) = 1$. -/
theorem welding_lemma_gen1_left {C₁ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    {H₁Z H₂Z L₁Z L₂Z : Set (PauliOp ι)}
    (hH₁_supp : ∀ h ∈ H₁Z, h ∈ zTypeOn Q₁) (hL₁_supp : ∀ l ∈ L₁Z, l ∈ zTypeOn Q₁)
    (hH₁_gen : Subgroup.closure H₁Z = zStabilizers C₁)
    (hL₁_gen : IsMinimalZLogicalGen C₁ Q₁ L₁Z)
    (hInd₁ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z))
    {h : PauliOp ι} (hh : h ∈ zNormalizerOn C₁ Q₁) (h2 : restrictOp Q₂ h = 1) :
    h ∈ Subgroup.closure
      (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z ∪ localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z) := by
  have hgen : Subgroup.closure (H₁Z ∪ L₁Z) = zNormalizerOn C₁ Q₁ := by
    rw [Set.union_comm, Subgroup.closure_union, hH₁_gen,
      ← Subgroup.closure_eq (zStabilizers C₁), ← Subgroup.closure_union]
    exact (isMinimalZLogicalGen_iff.mp hL₁_gen).1
  have hsupp : ∀ g ∈ H₁Z ∪ L₁Z, g ∈ zTypeOn Q₁ := fun g hg ↦
    hg.elim (hH₁_supp g) (hL₁_supp g)
  have hInd₁' : LinearIndepOnWeld (Q₂ ∩ Q₁) (H₁Z ∪ L₁Z) := by rwa [Finset.inter_comm]
  have hbulk := mem_closure_bulk_of_restrictOp_eq_one hsupp hInd₁' (hgen.symm ▸ hh) h2
  refine Subgroup.closure_mono ?_ hbulk
  rintro g ⟨hgH | hgL, hg12⟩
  · rw [Finset.inter_comm] at hg12; exact Or.inl (Or.inl (Or.inl ⟨hgH, hg12⟩))
  · rw [Finset.inter_comm] at hg12; exact Or.inr (Or.inl (Or.inl ⟨hgL, hg12⟩))

/-- Deduces nontrivial weld matching of `H₁Z` and `H₂Z` from the Theorem `\label{weldingtheorem}`
hypotheses. -/
theorem wellMatchedNontrivial_stab_of_union {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    {H₁Z H₂Z L₁Z L₂Z : Set (PauliOp ι)}
    (hH₁_supp : ∀ h ∈ H₁Z, h ∈ zTypeOn Q₁) (hL₁_supp : ∀ l ∈ L₁Z, l ∈ zTypeOn Q₁)
    (hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂) (hL₂_supp : ∀ l ∈ L₂Z, l ∈ zTypeOn Q₂)
    (hH₁_gen : Subgroup.closure H₁Z = zStabilizers C₁)
    (hH₂_gen : Subgroup.closure H₂Z = zStabilizers C₂)
    (hL₁_gen : IsMinimalZLogicalGen C₁ Q₁ L₁Z)
    (hL₂_gen : IsMinimalZLogicalGen C₂ Q₂ L₂Z)
    (hMatchUnion : WellMatchedNontrivialOn (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z) (H₂Z ∪ L₂Z))
    (hMatchL : WellMatchedNontrivialOn (Q₁ ∩ Q₂) L₁Z L₂Z)
    (hInd₁ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z))
    (hInd₂ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₂Z ∪ L₂Z)) :
    WellMatchedNontrivialOn (Q₁ ∩ Q₂) H₁Z H₂Z := by
  have h1z : ∀ g ∈ H₁Z ∪ L₁Z, g ∈ zTypeSubgroup ι := fun g hg ↦
    hg.elim (fun h ↦ (mem_zTypeOn_iff.mp (hH₁_supp g h)).1)
      (fun l ↦ (mem_zTypeOn_iff.mp (hL₁_supp g l)).1)
  have h2z : ∀ g ∈ H₂Z ∪ L₂Z, g ∈ zTypeSubgroup ι := fun g hg ↦
    hg.elim (fun h ↦ (mem_zTypeOn_iff.mp (hH₂_supp g h)).1)
      (fun l ↦ (mem_zTypeOn_iff.mp (hL₂_supp g l)).1)
  constructor
  · intro h₁ hh₁ h12
    obtain ⟨g₂, hg₂H | hg₂L, heq⟩ := hMatchUnion.1 h₁ (.inl hh₁) h12
    · exact ⟨g₂, hg₂H, heq⟩
    · exfalso
      have hg₂12 : restrictOp (Q₁ ∩ Q₂) g₂ ≠ 1 := heq ▸ h12
      obtain ⟨l₁, hl₁, heq'⟩ := hMatchL.2 g₂ hg₂L hg₂12
      have h_eq := hInd₁.injOn_weld h1z (.inl hh₁) (.inr hl₁) h12 (heq.trans heq')
      have hmem : h₁ ∈ Subgroup.closure L₁Z ⊓ zStabilizers C₁ :=
        ⟨h_eq ▸ Subgroup.subset_closure hl₁, hH₁_gen ▸ Subgroup.subset_closure hh₁⟩
      rw [(isMinimalZLogicalGen_iff.mp hL₁_gen).2, Subgroup.mem_bot] at hmem
      exact h12 (by rw [hmem, restrictOp_one])
  · intro h₂ hh₂ h12
    obtain ⟨g₁, hg₁H | hg₁L, heq⟩ := hMatchUnion.2 h₂ (.inl hh₂) h12
    · exact ⟨g₁, hg₁H, heq⟩
    · exfalso
      have hg₁12 : restrictOp (Q₁ ∩ Q₂) g₁ ≠ 1 := heq ▸ h12
      obtain ⟨l₂, hl₂, heq'⟩ := hMatchL.1 g₁ hg₁L hg₁12
      have h_eq := hInd₂.injOn_weld h2z (.inl hh₂) (.inr hl₂) h12 (heq.trans heq')
      have hmem : h₂ ∈ Subgroup.closure L₂Z ⊓ zStabilizers C₂ :=
        ⟨h_eq ▸ Subgroup.subset_closure hl₂, hH₂_gen ▸ Subgroup.subset_closure hh₂⟩
      rw [(isMinimalZLogicalGen_iff.mp hL₂_gen).2, Subgroup.mem_bot] at hmem
      exact h12 (by rw [hmem, restrictOp_one])

private lemma exists_mem_closure_localWeldedGen_restrictOp_left {Q₁ Q₂ : Finset ι}
    {H₁ H₂ : Set (PauliOp ι)}
    (hH₁ : ∀ h ∈ H₁, h ∈ zTypeOn Q₁) (hH₂ : ∀ h ∈ H₂, h ∈ zTypeOn Q₂)
    (hMatch : WellMatchedNontrivialOn (Q₁ ∩ Q₂) H₁ H₂)
    {g₁ : PauliOp ι} (hg₁ : g₁ ∈ Subgroup.closure H₁) :
    ∃ h ∈ Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) H₁ H₂),
      h ∈ zTypeOn (Q₁ ∪ Q₂) ∧ restrictOp Q₁ h = g₁ := by
  induction hg₁ using Subgroup.closure_induction with
  | mem a ha =>
    by_cases h12 : restrictOp (Q₁ ∩ Q₂) a = 1
    · exact ⟨a, Subgroup.subset_closure (Or.inl (Or.inl ⟨ha, h12⟩)),
        zTypeOn_mono Finset.subset_union_left (hH₁ a ha),
        restrictOp_eq_self_of_mem_zTypeOn (hH₁ a ha)⟩
    · obtain ⟨b, hb, heq⟩ := hMatch.1 a ha h12
      exact ⟨a * b * restrictOp (Q₁ ∩ Q₂) a,
        Subgroup.subset_closure (Or.inr ⟨a, ha, b, hb, heq, h12, rfl⟩),
        weld_mul_mem_zTypeOn (hH₁ a ha) (hH₂ b hb) heq,
        restrictOp_left_weld_mul (hH₁ a ha) (hH₂ b hb) heq⟩
  | one =>
    exact ⟨1, (Subgroup.closure _).one_mem, (zTypeOn _).one_mem, restrictOp_one Q₁⟩
  | mul _ _ _ _ ihA ihB =>
    obtain ⟨ha, ha_cl, ha_t, ha_eq⟩ := ihA
    obtain ⟨hb, hb_cl, hb_t, hb_eq⟩ := ihB
    refine ⟨ha * hb, (Subgroup.closure _).mul_mem ha_cl hb_cl, (zTypeOn _).mul_mem ha_t hb_t, ?_⟩
    rw [restrictOp_mul_of_zType Q₁ (mem_zTypeOn_iff.mp ha_t).1 (mem_zTypeOn_iff.mp hb_t).1,
      ha_eq, hb_eq]
  | inv a _ ihA =>
    obtain ⟨ha, ha_cl, ha_t, ha_eq⟩ := ihA
    have ha1_z : a ∈ zTypeSubgroup ι :=
      ha_eq ▸ restrictOp_mem_zTypeSubgroup (mem_zTypeOn_iff.mp ha_t).1
    rw [inv_eq_self_of_mem_zTypeSubgroup ha1_z]
    exact ⟨ha, ha_cl, ha_t, ha_eq⟩

/-- **Theorem `\label{weldingtheorem}`, item 1 (`main.tex:266-300`)**:
If $H_1^Z \cup L_1^Z$ and $H_2^Z \cup L_2^Z$ are well matched and linearly independent on the
weld, and $L_1^Z$ and $L_2^Z$ are well matched on the weld, then $H_3^{Z,\mathrm{loc}}$ generates
the welded $Z$-stabilizer subgroup $S_3^Z$. -/
theorem welding_theorem_stabilizers {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂)
    {H₁Z H₂Z L₁Z L₂Z : Set (PauliOp ι)}
    (hH₁_supp : ∀ h ∈ H₁Z, h ∈ zTypeOn Q₁) (hL₁_supp : ∀ l ∈ L₁Z, l ∈ zTypeOn Q₁)
    (hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂) (hL₂_supp : ∀ l ∈ L₂Z, l ∈ zTypeOn Q₂)
    (hH₁_gen : Subgroup.closure H₁Z = zStabilizers C₁)
    (hH₂_gen : Subgroup.closure H₂Z = zStabilizers C₂)
    (hL₁_gen : IsMinimalZLogicalGen C₁ Q₁ L₁Z)
    (hL₂_gen : IsMinimalZLogicalGen C₂ Q₂ L₂Z)
    (hMatchUnion : WellMatchedNontrivialOn (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z) (H₂Z ∪ L₂Z))
    (hMatchL : WellMatchedNontrivialOn (Q₁ ∩ Q₂) L₁Z L₂Z)
    (hInd₁ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z))
    (hInd₂ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₂Z ∪ L₂Z)) :
    Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) =
      zStabilizers (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) := by
  rw [zStabilizers_weldedStabilizerCode]
  have hMatchH := wellMatchedNontrivial_stab_of_union hH₁_supp hL₁_supp hH₂_supp hL₂_supp
    hH₁_gen hH₂_gen hL₁_gen hL₂_gen hMatchUnion hMatchL hInd₁ hInd₂
  have hle : Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) ≤
      weldedZStabilizers C₁ C₂ Q₁ Q₂ := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro h ((⟨h1, h12⟩ | ⟨h2, h12⟩) | ⟨a, ha, b, hb, heq, _, rfl⟩)
    · have ht1 := hH₁_supp h h1
      refine mem_weldedZStabilizers_iff.mpr ⟨zTypeOn_mono Finset.subset_union_left ht1, ?_, ?_⟩
      · rw [restrictOp_eq_self_of_mem_zTypeOn ht1]; exact hH₁_gen ▸ Subgroup.subset_closure h1
      · have hr2 : restrictOp Q₂ h = restrictOp (Q₁ ∩ Q₂) h := by
          conv_lhs => rw [← restrictOp_eq_self_of_mem_zTypeOn ht1]
          rw [restrictOp_restrictOp, Finset.inter_comm]
        rw [hr2, h12]; exact (zStabilizers C₂).one_mem
    · have ht2 := hH₂_supp h h2
      refine mem_weldedZStabilizers_iff.mpr ⟨zTypeOn_mono Finset.subset_union_right ht2, ?_, ?_⟩
      · have hr1 : restrictOp Q₁ h = restrictOp (Q₁ ∩ Q₂) h := by
          conv_lhs => rw [← restrictOp_eq_self_of_mem_zTypeOn ht2]
          exact restrictOp_restrictOp Q₁ Q₂ h
        rw [hr1, h12]; exact (zStabilizers C₁).one_mem
      · rw [restrictOp_eq_self_of_mem_zTypeOn ht2]; exact hH₂_gen ▸ Subgroup.subset_closure h2
    · refine mem_weldedZStabilizers_iff.mpr
        ⟨weld_mul_mem_zTypeOn (hH₁_supp a ha) (hH₂_supp b hb) heq, ?_, ?_⟩
      · rw [restrictOp_left_weld_mul (hH₁_supp a ha) (hH₂_supp b hb) heq]
        exact hH₁_gen ▸ Subgroup.subset_closure ha
      · rw [restrictOp_right_weld_mul (hH₁_supp a ha) (hH₂_supp b hb)]
        exact hH₂_gen ▸ Subgroup.subset_closure hb
  refine le_antisymm hle fun g hg ↦ ?_
  have hg' := mem_weldedZStabilizers_iff.mp hg
  obtain ⟨h, hh_cl, hh_t, hh_eq⟩ := exists_mem_closure_localWeldedGen_restrictOp_left
    hH₁_supp hH₂_supp hMatchH (hH₁_gen.symm ▸ hg'.2.1)
  have hhg : h * g ∈ weldedZStabilizers C₁ C₂ Q₁ Q₂ :=
    (weldedZStabilizers C₁ C₂ Q₁ Q₂).mul_mem (hle hh_cl) hg
  have hhg' := mem_weldedZStabilizers_iff.mp hhg
  have hhg1 : restrictOp Q₁ (h * g) = 1 := by
    rw [restrictOp_mul_of_zType Q₁ (mem_zTypeOn_iff.mp hh_t).1 (mem_zTypeOn_iff.mp hg'.1).1, hh_eq,
      mul_self_of_mem_zTypeSubgroup (restrictOp_mem_zTypeSubgroup (mem_zTypeOn_iff.mp hg'.1).1)]
  have ⟨_, hhg2_eq⟩ := eq_restrictOp_right_of_restrictOp_left_eq_one hhg'.1 hhg1
  have hhg2 : h * g ∈ zStabilizers C₂ := hhg2_eq ▸ hhg'.2.2
  have hhg_cl : h * g ∈ Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) :=
    welding_lemma_gen1_stab_right hH₂_supp hH₂_gen
      (hInd₂.mono Set.subset_union_left) hhg2 hhg1
  have hmul : h * (h * g) = g := by
    rw [← mul_assoc, mul_self_of_mem_zTypeSubgroup (mem_zTypeOn_iff.mp hh_t).1, one_mul]
  rw [← hmul]
  exact Subgroup.mul_mem _ hh_cl hhg_cl

/-- **Theorem `\label{weldingtheorem}`, item 2 (`main.tex:266-303`)**:
Under the hypotheses of Theorem `\label{weldingtheorem}`, $L_3^{Z,\mathrm{loc}}$ is a minimal
generating set for the $Z$-type logical operators of the welded code $S_3$:
$\langle L_3^{Z,\mathrm{loc}} \cup S_3^Z \rangle = N_3^Z(Q_1 \cup Q_2)$ and
$\langle L_3^{Z,\mathrm{loc}} \rangle \cap S_3^Z = \{1\}$. -/
theorem welding_theorem_logicals {C₁ C₂ : StabilizerCode ι} {Q₁ Q₂ : Finset ι}
    (hCSS₁ : IsCSSStabilizerCode C₁) (hCSS₂ : IsCSSStabilizerCode C₂)
    (hQ₁ : ∀ x ∈ xStabilizers C₁, x.support ⊆ Q₁)
    (hQ₂ : ∀ x ∈ xStabilizers C₂, x.support ⊆ Q₂)
    {H₁Z H₂Z L₁Z L₂Z : Set (PauliOp ι)}
    (hH₁_supp : ∀ h ∈ H₁Z, h ∈ zTypeOn Q₁) (hL₁_supp : ∀ l ∈ L₁Z, l ∈ zTypeOn Q₁)
    (hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂) (hL₂_supp : ∀ l ∈ L₂Z, l ∈ zTypeOn Q₂)
    (hH₁_gen : Subgroup.closure H₁Z = zStabilizers C₁)
    (hH₂_gen : Subgroup.closure H₂Z = zStabilizers C₂)
    (hL₁_gen : IsMinimalZLogicalGen C₁ Q₁ L₁Z)
    (hL₂_gen : IsMinimalZLogicalGen C₂ Q₂ L₂Z)
    (hMatchUnion : WellMatchedNontrivialOn (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z) (H₂Z ∪ L₂Z))
    (hMatchL : WellMatchedNontrivialOn (Q₁ ∩ Q₂) L₁Z L₂Z)
    (hInd₁ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₁Z ∪ L₁Z))
    (hInd₂ : LinearIndepOnWeld (Q₁ ∩ Q₂) (H₂Z ∪ L₂Z)) :
    IsMinimalZLogicalGen (weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂) (Q₁ ∪ Q₂)
      (localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z) := by
  let C₃ := weldedStabilizerCode C₁ C₂ Q₁ Q₂ hQ₁ hQ₂
  have hS3 : Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z) = zStabilizers C₃ :=
    welding_theorem_stabilizers hQ₁ hQ₂ hH₁_supp hL₁_supp hH₂_supp hL₂_supp
      hH₁_gen hH₂_gen hL₁_gen hL₂_gen hMatchUnion hMatchL hInd₁ hInd₂
  have hL3_sub : ∀ l ∈ localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z,
      l ∈ zTypeOn (Q₁ ∪ Q₂) ∧
        restrictOp Q₁ l ∈ Subgroup.closure L₁Z ∧ restrictOp Q₂ l ∈ Subgroup.closure L₂Z := by
    rintro l ((⟨hl1, h12⟩ | ⟨hl2, h12⟩) | ⟨a, ha, b, hb, heq, _, rfl⟩)
    · have ht1 := hL₁_supp l hl1
      refine ⟨zTypeOn_mono Finset.subset_union_left ht1, ?_, ?_⟩
      · rw [restrictOp_eq_self_of_mem_zTypeOn ht1]; exact Subgroup.subset_closure hl1
      · have hr2 : restrictOp Q₂ l = restrictOp (Q₁ ∩ Q₂) l := by
          conv_lhs => rw [← restrictOp_eq_self_of_mem_zTypeOn ht1]
          rw [restrictOp_restrictOp, Finset.inter_comm]
        rw [hr2, h12]; exact (Subgroup.closure L₂Z).one_mem
    · have ht2 := hL₂_supp l hl2
      refine ⟨zTypeOn_mono Finset.subset_union_right ht2, ?_, ?_⟩
      · have hr1 : restrictOp Q₁ l = restrictOp (Q₁ ∩ Q₂) l := by
          conv_lhs => rw [← restrictOp_eq_self_of_mem_zTypeOn ht2]
          exact restrictOp_restrictOp Q₁ Q₂ l
        rw [hr1, h12]; exact (Subgroup.closure L₁Z).one_mem
      · rw [restrictOp_eq_self_of_mem_zTypeOn ht2]; exact Subgroup.subset_closure hl2
    · refine ⟨weld_mul_mem_zTypeOn (hL₁_supp a ha) (hL₂_supp b hb) heq, ?_, ?_⟩
      · rw [restrictOp_left_weld_mul (hL₁_supp a ha) (hL₂_supp b hb) heq]
        exact Subgroup.subset_closure ha
      · rw [restrictOp_right_weld_mul (hL₁_supp a ha) (hL₂_supp b hb)]
        exact Subgroup.subset_closure hb
  have hL3_cl : ∀ g ∈ Subgroup.closure (localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z),
      g ∈ zTypeOn (Q₁ ∪ Q₂) ∧
        restrictOp Q₁ g ∈ Subgroup.closure L₁Z ∧ restrictOp Q₂ g ∈ Subgroup.closure L₂Z := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem l hl => exact hL3_sub l hl
    | one =>
      exact ⟨(zTypeOn _).one_mem, by rw [restrictOp_one]; exact (Subgroup.closure _).one_mem,
        by rw [restrictOp_one]; exact (Subgroup.closure _).one_mem⟩
    | mul _ _ _ _ ihA ihB =>
      obtain ⟨ha, ha1, ha2⟩ := ihA
      obtain ⟨hb, hb1, hb2⟩ := ihB
      exact ⟨(zTypeOn _).mul_mem ha hb,
        by
          rw [restrictOp_mul_of_zType Q₁ (mem_zTypeOn_iff.mp ha).1 (mem_zTypeOn_iff.mp hb).1]
          exact (Subgroup.closure _).mul_mem ha1 hb1,
        by
          rw [restrictOp_mul_of_zType Q₂ (mem_zTypeOn_iff.mp ha).1 (mem_zTypeOn_iff.mp hb).1]
          exact (Subgroup.closure _).mul_mem ha2 hb2⟩
    | inv _ _ ihA =>
      obtain ⟨ha, ha1, ha2⟩ := ihA
      rw [inv_eq_self_of_mem_zTypeSubgroup (mem_zTypeOn_iff.mp ha).1]; exact ⟨ha, ha1, ha2⟩
  have hL1_le_N1 : Subgroup.closure L₁Z ≤ zNormalizerOn C₁ Q₁ := by
    rw [← (isMinimalZLogicalGen_iff.mp hL₁_gen).1]
    exact Subgroup.closure_mono Set.subset_union_left
  have hL2_le_N2 : Subgroup.closure L₂Z ≤ zNormalizerOn C₂ Q₂ := by
    rw [← (isMinimalZLogicalGen_iff.mp hL₂_gen).1]
    exact Subgroup.closure_mono Set.subset_union_left
  rw [isMinimalZLogicalGen_iff]
  constructor
  · refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
    · rintro g (hgL | hgS)
      · have ⟨ht, h1, h2⟩ := hL3_sub g hgL
        exact (mem_zNormalizerOn_welded_iff hCSS₁ hCSS₂ hQ₁ hQ₂).mpr
          ⟨ht, hL1_le_N1 h1, hL2_le_N2 h2⟩
      · have hgS' := mem_zStabilizers_iff.mp hgS
        have hgSw := mem_weldedZStabilizers_iff.mp
          (zStabilizers_weldedStabilizerCode hQ₁ hQ₂ ▸ hgS)
        exact mem_zNormalizerOn_iff.mpr
          ⟨mem_zNormalizer_iff.mpr ⟨C₃.stabilizer_le_centralizer hgS'.1, hgS'.2⟩, hgSw.1⟩
    · intro g hg
      have hrewrite : Subgroup.closure
          (localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z ∪ (zStabilizers C₃ : Set (PauliOp ι))) =
          Subgroup.closure
            (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z ∪ localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z) := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, ← hS3,
          ← Subgroup.closure_union, Set.union_comm]
      rw [hrewrite]
      have h1N : restrictOp Q₁ g ∈ zNormalizerOn C₁ Q₁ :=
        ((mem_zNormalizerOn_welded_iff hCSS₁ hCSS₂ hQ₁ hQ₂).mp hg).2.1
      have hN1_eq : Subgroup.closure (H₁Z ∪ L₁Z) = zNormalizerOn C₁ Q₁ := by
        rw [Set.union_comm, Subgroup.closure_union, hH₁_gen,
          ← Subgroup.closure_eq (zStabilizers C₁), ← Subgroup.closure_union]
        exact (isMinimalZLogicalGen_iff.mp hL₁_gen).1
      have hMatchH := wellMatchedNontrivial_stab_of_union hH₁_supp hL₁_supp hH₂_supp hL₂_supp
        hH₁_gen hH₂_gen hL₁_gen hL₂_gen hMatchUnion hMatchL hInd₁ hInd₂
      have h1_decomp : ∃ h ∈ Subgroup.closure
          (localWeldedGen (Q₁ ∩ Q₂) H₁Z H₂Z ∪ localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z),
          h ∈ zNormalizerOn C₃ (Q₁ ∪ Q₂) ∧ restrictOp Q₁ h = restrictOp Q₁ g := by
        obtain ⟨u₁, hu₁, v₁, hv₁, huv⟩ :=
          (mem_closure_union_zType_iff (fun a ha ↦ (mem_zTypeOn_iff.mp (hH₁_supp a ha)).1)
            (fun l hl ↦ (mem_zTypeOn_iff.mp (hL₁_supp l hl)).1)).mp (hN1_eq.symm ▸ h1N)
        obtain ⟨hu, hu_cl, hu_t, hu_eq⟩ := exists_mem_closure_localWeldedGen_restrictOp_left
          hH₁_supp hH₂_supp hMatchH hu₁
        obtain ⟨hv, hv_cl, hv_t, hv_eq⟩ := exists_mem_closure_localWeldedGen_restrictOp_left
          hL₁_supp hL₂_supp hMatchL hv₁
        have hu_S3 : hu ∈ zStabilizers C₃ := hS3 ▸ hu_cl
        have hu_S3' := mem_zStabilizers_iff.mp hu_S3
        have hu_N3 : hu ∈ zNormalizerOn C₃ (Q₁ ∪ Q₂) :=
          mem_zNormalizerOn_iff.mpr
            ⟨mem_zNormalizer_iff.mpr ⟨C₃.stabilizer_le_centralizer hu_S3'.1, hu_S3'.2⟩, hu_t⟩
        have hv_N3 : hv ∈ zNormalizerOn C₃ (Q₁ ∪ Q₂) := by
          have ⟨hvt, hv1, hv2⟩ := hL3_cl hv hv_cl
          exact (mem_zNormalizerOn_welded_iff hCSS₁ hCSS₂ hQ₁ hQ₂).mpr
            ⟨hvt, hL1_le_N1 hv1, hL2_le_N2 hv2⟩
        refine ⟨hu * hv, Subgroup.mul_mem _
          (Subgroup.closure_mono Set.subset_union_left hu_cl)
          (Subgroup.closure_mono Set.subset_union_right hv_cl),
          (zNormalizerOn C₃ (Q₁ ∪ Q₂)).mul_mem hu_N3 hv_N3, ?_⟩
        rw [restrictOp_mul_of_zType Q₁ (mem_zTypeOn_iff.mp hu_t).1 (mem_zTypeOn_iff.mp hv_t).1,
          hu_eq, hv_eq, huv]
      obtain ⟨h, hh_cl, hh_N3, hh_eq⟩ := h1_decomp
      have hhg_N3 : h * g ∈ zNormalizerOn C₃ (Q₁ ∪ Q₂) :=
        (zNormalizerOn C₃ (Q₁ ∪ Q₂)).mul_mem hh_N3 hg
      have hh_z := (mem_zTypeOn_iff.mp (mem_zNormalizerOn_iff.mp hh_N3).2).1
      have hg_z := (mem_zTypeOn_iff.mp (mem_zNormalizerOn_iff.mp hg).2).1
      have hhg1 : restrictOp Q₁ (h * g) = 1 := by
        rw [restrictOp_mul_of_zType Q₁ hh_z hg_z, hh_eq,
          mul_self_of_mem_zTypeSubgroup (restrictOp_mem_zTypeSubgroup hg_z)]
      have ⟨_, hhg2_eq⟩ :=
        eq_restrictOp_right_of_restrictOp_left_eq_one (mem_zNormalizerOn_iff.mp hhg_N3).2 hhg1
      have hhg2 : h * g ∈ zNormalizerOn C₂ Q₂ :=
        hhg2_eq ▸ ((mem_zNormalizerOn_welded_iff hCSS₁ hCSS₂ hQ₁ hQ₂).mp hhg_N3).2.2
      have hhg_cl := welding_lemma_gen1_right (H₁Z := H₁Z) (L₁Z := L₁Z)
        hH₂_supp hL₂_supp hH₂_gen hL₂_gen hInd₂ hhg2 hhg1
      have hmul : h * (h * g) = g := by
        rw [← mul_assoc, mul_self_of_mem_zTypeSubgroup hh_z, one_mul]
      rw [← hmul]
      exact Subgroup.mul_mem _ hh_cl hhg_cl
  · rw [eq_bot_iff]
    rintro g ⟨hgL, hgS⟩
    have hgS' : g ∈ weldedZStabilizers C₁ C₂ Q₁ Q₂ := by
      rw [← zStabilizers_weldedStabilizerCode hQ₁ hQ₂]; exact hgS
    have hgSw := mem_weldedZStabilizers_iff.mp hgS'
    have ⟨hgt, hg1L, hg2L⟩ := hL3_cl g hgL
    have hg1_bot : restrictOp Q₁ g ∈ Subgroup.closure L₁Z ⊓ zStabilizers C₁ := ⟨hg1L, hgSw.2.1⟩
    rw [(isMinimalZLogicalGen_iff.mp hL₁_gen).2, Subgroup.mem_bot] at hg1_bot
    have hg2_bot : restrictOp Q₂ g ∈ Subgroup.closure L₂Z ⊓ zStabilizers C₂ := ⟨hg2L, hgSw.2.2⟩
    rw [(isMinimalZLogicalGen_iff.mp hL₂_gen).2, Subgroup.mem_bot] at hg2_bot
    have ⟨_, hgeq2⟩ := eq_restrictOp_right_of_restrictOp_left_eq_one hgt hg1_bot
    exact Subgroup.mem_bot.mpr (hgeq2.symm.trans hg2_bot)

/-- **Encoded-qubit count under welding (`main.tex:275`)**:
Suppose `L₁Z` and `L₂Z` are finite linearly independent sets of $Z$-type logical generators,
with `n₁` (resp. `n₂`) bulk logical generators supported away from `Q₁ ∩ Q₂` and `m`
weld-supported logical generators on each side that are well matched and linearly independent on
the weld. Then `localWeldedGen (Q₁ ∩ Q₂) L₁Z L₂Z` is linearly independent of cardinality
`n₁ + n₂ + m`. -/
theorem welding_theorem_encoded_qubits {Q₁ Q₂ : Finset ι}
    {L₁Z L₂Z : Finset (PauliOp ι)}
    (hL₁_supp : ∀ l ∈ L₁Z, l ∈ zTypeOn Q₁) (hL₂_supp : ∀ l ∈ L₂Z, l ∈ zTypeOn Q₂)
    (hLin₁ : ∀ Y ⊆ L₁Z, Y.Nonempty → zProd Y ≠ 1)
    (hLin₂ : ∀ Y ⊆ L₂Z, Y.Nonempty → zProd Y ≠ 1)
    (hMatchL : WellMatchedNontrivialOn (Q₁ ∩ Q₂) (L₁Z : Set (PauliOp ι)) (L₂Z : Set (PauliOp ι)))
    (hInd₁ : LinearIndepOnWeld (Q₁ ∩ Q₂) (L₁Z : Set (PauliOp ι)))
    (hInd₂ : LinearIndepOnWeld (Q₁ ∩ Q₂) (L₂Z : Set (PauliOp ι))) :
    let L₁_bulk := L₁Z.filter fun l ↦ restrictOp (Q₁ ∩ Q₂) l = 1
    let L₂_bulk := L₂Z.filter fun l ↦ restrictOp (Q₁ ∩ Q₂) l = 1
    let L₁_weld := L₁Z.filter fun l ↦ restrictOp (Q₁ ∩ Q₂) l ≠ 1
    let L₂_weld := L₂Z.filter fun l ↦ restrictOp (Q₁ ∩ Q₂) l ≠ 1
    L₁_weld.card = L₂_weld.card ∧
      ∃ L₃Z : Finset (PauliOp ι),
        (L₃Z : Set (PauliOp ι)) = localWeldedGen (Q₁ ∩ Q₂) (L₁Z : Set _) (L₂Z : Set _) ∧
        (∀ Y ⊆ L₃Z, Y.Nonempty → zProd Y ≠ 1) ∧
        L₃Z.card = L₁_bulk.card + L₂_bulk.card + L₁_weld.card := by
  classical
  intro L₁_bulk L₂_bulk L₁_weld L₂_weld
  have hL₁z : ∀ l ∈ (L₁Z : Set (PauliOp ι)), l ∈ zTypeSubgroup ι := fun l hl ↦
    (mem_zTypeOn_iff.mp (hL₁_supp l hl)).1
  have hL₂z : ∀ l ∈ (L₂Z : Set (PauliOp ι)), l ∈ zTypeSubgroup ι := fun l hl ↦
    (mem_zTypeOn_iff.mp (hL₂_supp l hl)).1
  have hbij : ∀ l₁ ∈ L₁_weld, ∃! l₂, l₂ ∈ L₂_weld ∧
      restrictOp (Q₁ ∩ Q₂) l₁ = restrictOp (Q₁ ∩ Q₂) l₂ := by
    intro l₁ hl₁
    obtain ⟨hl₁m, hl₁ne⟩ := Finset.mem_filter.mp hl₁
    obtain ⟨l₂, hl₂m, heq⟩ := hMatchL.1 l₁ hl₁m hl₁ne
    refine ⟨l₂, ⟨Finset.mem_filter.mpr ⟨hl₂m, heq ▸ hl₁ne⟩, heq⟩, ?_⟩
    rintro l₂' ⟨hl₂'w, heq'⟩
    exact hInd₂.injOn_weld hL₂z (Finset.mem_filter.mp hl₂'w).1 hl₂m
      (Finset.mem_filter.mp hl₂'w).2 (heq'.symm.trans heq)
  have hcard_weld : L₁_weld.card = L₂_weld.card := by
    refine Finset.card_bij (fun l₁ hl₁ ↦ (hbij l₁ hl₁).choose) ?_ ?_ ?_
    · intro l₁ hl₁; exact (hbij l₁ hl₁).choose_spec.1.1
    · intro a ha b hb hab
      have hea := (hbij a ha).choose_spec.1.2
      have heb := (hbij b hb).choose_spec.1.2
      rw [hab] at hea
      exact hInd₁.injOn_weld hL₁z (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp ha).2 (hea.trans heb.symm)
    · intro l₂ hl₂
      obtain ⟨hl₂m, hl₂ne⟩ := Finset.mem_filter.mp hl₂
      obtain ⟨l₁, hl₁m, heq⟩ := hMatchL.2 l₂ hl₂m hl₂ne
      have hl₁w : l₁ ∈ L₁_weld := Finset.mem_filter.mpr ⟨hl₁m, heq ▸ hl₂ne⟩
      refine ⟨l₁, hl₁w, ((hbij l₁ hl₁w).choose_spec.2 l₂ ⟨hl₂, heq.symm⟩).symm⟩
  let weldPair (l₁ : PauliOp ι) (hl₁ : l₁ ∈ L₁_weld) : PauliOp ι :=
    l₁ * (hbij l₁ hl₁).choose * restrictOp (Q₁ ∩ Q₂) l₁
  let L₃_weld : Finset (PauliOp ι) := L₁_weld.attach.image fun x ↦ weldPair x.1 x.2
  have hweld_spec : ∀ x : {l // l ∈ L₁_weld},
      let w := weldPair x.1 x.2
      w ∈ zTypeOn (Q₁ ∪ Q₂) ∧ restrictOp Q₁ w = x.1 ∧
        restrictOp Q₂ w = (hbij x.1 x.2).choose ∧ restrictOp (Q₁ ∩ Q₂) w ≠ 1 := by
    intro ⟨l₁, hl₁⟩
    set l₂ := (hbij l₁ hl₁).choose
    have hl₂w : l₂ ∈ L₂_weld := (hbij l₁ hl₁).choose_spec.1.1
    have heq : restrictOp (Q₁ ∩ Q₂) l₁ = restrictOp (Q₁ ∩ Q₂) l₂ :=
      (hbij l₁ hl₁).choose_spec.1.2
    have ht1 := hL₁_supp l₁ (Finset.mem_filter.mp hl₁).1
    have ht2 := hL₂_supp l₂ (Finset.mem_filter.mp hl₂w).1
    have hr1 := restrictOp_left_weld_mul ht1 ht2 heq
    have hr2 := restrictOp_right_weld_mul ht1 ht2
    refine ⟨weld_mul_mem_zTypeOn ht1 ht2 heq, hr1, hr2, ?_⟩
    have h12 : restrictOp (Q₁ ∩ Q₂) (weldPair l₁ hl₁) = restrictOp (Q₁ ∩ Q₂) l₁ := by
      rw [← Finset.inter_eq_left.mpr Finset.inter_subset_left, ← restrictOp_restrictOp, hr1,
        Finset.inter_eq_left.mpr Finset.inter_subset_left]
    rw [h12]; exact (Finset.mem_filter.mp hl₁).2
  have hweld_inj : Function.Injective (fun x : {l // l ∈ L₁_weld} ↦ weldPair x.1 x.2) := by
    intro x y hxy
    have hxy' : weldPair x.1 x.2 = weldPair y.1 y.2 := hxy
    have hx := (hweld_spec x).2.1
    have hy := (hweld_spec y).2.1
    rw [hxy'] at hx
    exact Subtype.ext (hx.symm.trans hy)
  have hcard_L3w : L₃_weld.card = L₁_weld.card := by
    rw [Finset.card_image_of_injective _ hweld_inj, Finset.card_attach]
  let L₃Z : Finset (PauliOp ι) := L₁_bulk ∪ L₂_bulk ∪ L₃_weld
  have hdisj12 : Disjoint L₁_bulk L₂_bulk := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    have h1m := (Finset.mem_filter.mp hl1).1
    have h1z := (Finset.mem_filter.mp hl1).2
    have h2m := (Finset.mem_filter.mp hl2).1
    have ht1 := hL₁_supp l h1m
    have ht2 := hL₂_supp l h2m
    have hl_eq1 : l = 1 := by
      have h12 : restrictOp (Q₁ ∩ Q₂) l = l := by
        rw [← restrictOp_restrictOp, restrictOp_eq_self_of_mem_zTypeOn ht2,
          restrictOp_eq_self_of_mem_zTypeOn ht1]
      exact h12.symm.trans h1z
    exact hLin₁ {l} (Finset.singleton_subset_iff.mpr h1m) (Finset.singleton_nonempty l)
      (by rw [zProd_singleton (mem_zTypeOn_iff.mp ht1).1, hl_eq1])
  have hdisj1w : Disjoint L₁_bulk L₃_weld := by
    rw [Finset.disjoint_left]; intro l hl1 hlw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hlw
    exact (hweld_spec x).2.2.2 (Finset.mem_filter.mp hl1).2
  have hdisj2w : Disjoint L₂_bulk L₃_weld := by
    rw [Finset.disjoint_left]; intro l hl2 hlw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hlw
    exact (hweld_spec x).2.2.2 (Finset.mem_filter.mp hl2).2
  have hset_eq : (L₃Z : Set (PauliOp ι)) =
      localWeldedGen (Q₁ ∩ Q₂) (L₁Z : Set _) (L₂Z : Set _) := by
    ext h
    simp only [L₃Z, Finset.coe_union, Set.mem_union, Finset.mem_coe, localWeldedGen,
      Set.mem_ofPred_eq, L₁_bulk, L₂_bulk, Finset.mem_filter]
    constructor
    · rintro ((h1 | h2) | hw)
      · exact .inl (.inl h1)
      · exact .inl (.inr h2)
      · obtain ⟨⟨l₁, hl₁⟩, _, rfl⟩ := Finset.mem_image.mp hw
        refine .inr ⟨l₁, (Finset.mem_filter.mp hl₁).1, (hbij l₁ hl₁).choose,
          (Finset.mem_filter.mp (hbij l₁ hl₁).choose_spec.1.1).1,
          (hbij l₁ hl₁).choose_spec.1.2, (Finset.mem_filter.mp hl₁).2, rfl⟩
    · rintro ((h1 | h2) | ⟨l₁, hl₁, l₂, hl₂, heq, hne, rfl⟩)
      · exact .inl (.inl h1)
      · exact .inl (.inr h2)
      · right
        have hl₁w : l₁ ∈ L₁_weld := Finset.mem_filter.mpr ⟨hl₁, hne⟩
        have hl₂w : l₂ ∈ L₂_weld := Finset.mem_filter.mpr ⟨hl₂, heq ▸ hne⟩
        have hch : (hbij l₁ hl₁w).choose = l₂ :=
          ((hbij l₁ hl₁w).choose_spec.2 l₂ ⟨hl₂w, heq⟩).symm
        exact Finset.mem_image.mpr ⟨⟨l₁, hl₁w⟩, Finset.mem_attach _ _,
          by dsimp only [weldPair]; rw [hch]⟩
  have hcard_L3 : L₃Z.card = L₁_bulk.card + L₂_bulk.card + L₁_weld.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj1w, hdisj2w⟩),
      Finset.card_union_of_disjoint hdisj12, hcard_L3w]
  have hLin3 : ∀ Y ⊆ L₃Z, Y.Nonempty → zProd Y ≠ 1 := by
    intro Y hY hne hprod1
    let Y₁ := Y ∩ L₁_bulk
    let Y₂ := Y ∩ L₂_bulk
    let Yw := Y ∩ L₃_weld
    have hY_part : Y = Y₁ ∪ Y₂ ∪ Yw := by
      ext x
      simp only [Y₁, Y₂, Yw, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        have hmem := hY hx
        simp only [L₃Z, Finset.mem_union] at hmem
        rcases hmem with (h1 | h2) | hw
        · exact .inl (.inl ⟨hx, h1⟩)
        · exact .inl (.inr ⟨hx, h2⟩)
        · exact .inr ⟨hx, hw⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hY₁_eq : ∀ h ∈ Y₁, restrictOp Q₁ h = h := fun h hh ↦
      restrictOp_eq_self_of_mem_zTypeOn
        (hL₁_supp h (Finset.mem_filter.mp (Finset.mem_inter.mp hh).2).1)
    have hY₂_eq1 : ∀ h ∈ Y₂, restrictOp Q₁ h = 1 := fun h hh ↦ by
      have hm := (Finset.mem_inter.mp hh).2
      have ht2 := hL₂_supp h (Finset.mem_filter.mp hm).1
      have hr : restrictOp Q₁ h = restrictOp (Q₁ ∩ Q₂) h := by
        conv_lhs => rw [← restrictOp_eq_self_of_mem_zTypeOn ht2]
        exact restrictOp_restrictOp Q₁ Q₂ h
      rw [hr, (Finset.mem_filter.mp hm).2]
    have hY₁_img : Y₁ ⊆ L₁_bulk := Finset.inter_subset_right
    have hYw_img : Yw.image (restrictOp Q₁) ⊆ L₁_weld := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      rw [(hweld_spec z).2.1]
      exact z.2
    have hYw_inj1 : Set.InjOn (restrictOp Q₁) (Yw : Set (PauliOp ι)) := by
      intro a ha b hb hab
      obtain ⟨xa, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
      obtain ⟨xb, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hb).2
      rw [(hweld_spec xa).2.1, (hweld_spec xb).2.1] at hab
      exact congrArg (fun x : {l // l ∈ L₁_weld} ↦ weldPair x.1 x.2) (Subtype.ext hab)
    have hr1_one : restrictOp Q₁ (zProd Y) = 1 := by rw [hprod1, restrictOp_one]
    have hr1_eq : restrictOp Q₁ (zProd Y) = zProd (Y₁ ∪ Yw.image (restrictOp Q₁)) := by
      have hd12 : Disjoint Y₁ Y₂ :=
        hdisj12.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd12w : Disjoint (Y₁ ∪ Y₂) Yw :=
        (Finset.disjoint_union_left.mpr ⟨hdisj1w, hdisj2w⟩).mono
          (Finset.union_subset_union Finset.inter_subset_right Finset.inter_subset_right)
          Finset.inter_subset_right
      have hdisj_img : Disjoint Y₁ (Yw.image (restrictOp Q₁)) := by
        rw [Finset.disjoint_left]; intro x hx1 hxw
        exact (Finset.mem_filter.mp (hYw_img hxw)).2 (Finset.mem_filter.mp (hY₁_img hx1)).2
      rw [hY_part, zProd_union_disjoint hd12w, zProd_union_disjoint hd12,
        restrictOp_mul_of_zType Q₁
          ((zTypeSubgroup ι).mul_mem (zProd_mem_zTypeSubgroup Y₁) (zProd_mem_zTypeSubgroup Y₂))
          (zProd_mem_zTypeSubgroup Yw),
        restrictOp_mul_of_zType Q₁ (zProd_mem_zTypeSubgroup Y₁) (zProd_mem_zTypeSubgroup Y₂),
        zProd_union_disjoint hdisj_img]
      have h1 : restrictOp Q₁ (zProd Y₁) = zProd Y₁ := by
        rw [restrictOp_zProd, zProd_eq_pauliZ]
        congr 1; exact Finset.sum_congr rfl fun h hh ↦ by rw [hY₁_eq h hh]
      have h2 : restrictOp Q₁ (zProd Y₂) = 1 := by
        rw [restrictOp_zProd]
        have hz : (∑ h ∈ Y₂, (restrictOp Q₁ h).zVec) = 0 :=
          Finset.sum_eq_zero fun h hh ↦ by rw [hY₂_eq1 h hh, PauliOp.zVec_one]
        rw [hz, PauliOp.pauliZ_zero]
      have hw : restrictOp Q₁ (zProd Yw) = zProd (Yw.image (restrictOp Q₁)) := by
        rw [restrictOp_zProd, zProd_eq_pauliZ, Finset.sum_image hYw_inj1]
      rw [h1, h2, hw, mul_one]
    rw [hr1_eq] at hr1_one
    have hsub1 : Y₁ ∪ Yw.image (restrictOp Q₁) ⊆ L₁Z :=
      Finset.union_subset (hY₁_img.trans (Finset.filter_subset _ _))
        (hYw_img.trans (Finset.filter_subset _ _))
    have hempty1 : Y₁ ∪ Yw.image (restrictOp Q₁) = ∅ := by
      by_contra hne1
      exact hLin₁ _ hsub1 (Finset.nonempty_iff_ne_empty.mpr hne1) hr1_one
    have hY₁_empty : Y₁ = ∅ := (Finset.union_eq_empty.mp hempty1).1
    have hYw_empty : Yw = ∅ := Finset.image_eq_empty.mp (Finset.union_eq_empty.mp hempty1).2
    have hY_eq2 : Y = Y₂ := by rw [hY_part, hY₁_empty, hYw_empty]; simp
    rw [hY_eq2] at hne hprod1
    exact hLin₂ Y₂ (Finset.inter_subset_right.trans (Finset.filter_subset _ _)) hne hprod1
  exact ⟨hcard_weld, L₃Z, hset_eq, hLin3, hcard_L3⟩

end WeldingTheorem

/-! ### 3. Operator Width and Locality Corollary (`main.tex:308-322`) -/

section Locality

variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]

/-- Maximum pairwise distance between qubits in the support of a Pauli operator $h$
(`main.tex:308-310`): $R(\{h\}) = \max_{q_1, q_2 \in \mathrm{supp}(h)} d(q_1, q_2)$ (taking `0`
when `h.support` is empty). -/
def opWidth (h : PauliOp ι) : ℝ := by
  classical
  exact Finset.sup' (insert (0 : ℝ) ((h.support ×ˢ h.support).image fun p ↦ dist p.1 p.2))
    (Finset.insert_nonempty _ _) id

theorem opWidth_nonneg (h : PauliOp ι) : 0 ≤ opWidth h := by
  classical
  rw [opWidth]
  exact Finset.le_sup' id (Finset.mem_insert_self 0 _)

theorem dist_le_opWidth {h : PauliOp ι} {q₁ q₂ : ι}
    (hq₁ : q₁ ∈ h.support) (hq₂ : q₂ ∈ h.support) :
    dist q₁ q₂ ≤ opWidth h := by
  classical
  rw [opWidth]
  have hm : dist q₁ q₂ ∈ (h.support ×ˢ h.support).image (fun p : ι × ι ↦ dist p.1 p.2) :=
    Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁, hq₂⟩, rfl⟩
  exact Finset.le_sup' id (Finset.mem_insert_of_mem hm)

theorem opWidth_le_iff {h : PauliOp ι} {r : ℝ} :
    opWidth h ≤ r ↔ 0 ≤ r ∧ ∀ q₁ ∈ h.support, ∀ q₂ ∈ h.support, dist q₁ q₂ ≤ r := by
  classical
  rw [opWidth, Finset.sup'_le_iff]
  constructor
  · intro H
    refine ⟨H 0 (Finset.mem_insert_self _ _), fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    have hm : dist q₁ q₂ ∈ (h.support ×ˢ h.support).image (fun p : ι × ι ↦ dist p.1 p.2) :=
      Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁, hq₂⟩, rfl⟩
    exact H (dist q₁ q₂) (Finset.mem_insert_of_mem hm)
  · rintro ⟨hr0, H⟩ x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hr0
    · obtain ⟨⟨q₁, q₂⟩, hp, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hp
      exact H q₁ hq₁ q₂ hq₂

/-- Maximum width $R(M) = \max_{h \in M} R(\{h\})$ of a finite set of Pauli operators
(`main.tex:308-310`). -/
def setWidth (M : Finset (PauliOp ι)) : ℝ := by
  classical
  exact Finset.sup' (insert (0 : ℝ) (M.image opWidth)) (Finset.insert_nonempty _ _) id

theorem setWidth_nonneg (M : Finset (PauliOp ι)) : 0 ≤ setWidth M := by
  classical
  rw [setWidth]
  exact Finset.le_sup' id (Finset.mem_insert_self 0 _)

theorem opWidth_le_setWidth {M : Finset (PauliOp ι)} {h : PauliOp ι} (hh : h ∈ M) :
    opWidth h ≤ setWidth M := by
  classical
  rw [setWidth]
  exact Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem opWidth hh))

theorem setWidth_le_iff {M : Finset (PauliOp ι)} {r : ℝ} :
    setWidth M ≤ r ↔ 0 ≤ r ∧ ∀ h ∈ M, opWidth h ≤ r := by
  classical
  rw [setWidth, Finset.sup'_le_iff]
  constructor
  · intro H
    exact ⟨H 0 (Finset.mem_insert_self _ _),
      fun h hh ↦ H (opWidth h) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem opWidth hh))⟩
  · rintro ⟨hr0, H⟩ x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hr0
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx'
      exact H h hh

/-- Triangle inequality for the width of two overlapping welded operators (`main.tex:321`). -/
theorem opWidth_weld_mul_le [DecidableEq ι] {Q₁ Q₂ : Finset ι} {h₁ h₂ : PauliOp ι}
    (hh₁ : h₁ ∈ zTypeOn Q₁) (hh₂ : h₂ ∈ zTypeOn Q₂)
    (heq : restrictOp (Q₁ ∩ Q₂) h₁ = restrictOp (Q₁ ∩ Q₂) h₂)
    (hne : restrictOp (Q₁ ∩ Q₂) h₁ ≠ 1) :
    opWidth (h₁ * h₂ * restrictOp (Q₁ ∩ Q₂) h₁) ≤ opWidth h₁ + opWidth h₂ := by
  have hq0 : ∃ q₀ : ι, q₀ ∈ h₁.support ∧ q₀ ∈ h₂.support := by
    have hsup_ne : (restrictOp (Q₁ ∩ Q₂) h₁).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      apply hne
      ext q
      · simp
      · simp [(mem_zTypeSubgroup_iff.mp (mem_zTypeOn_iff.mp hh₁).1).2]
      · by_contra hnz
        have hm : q ∈ (restrictOp (Q₁ ∩ Q₂) h₁).support :=
          PauliOp.mem_support_iff.mpr (.inr hnz)
        rw [hempty] at hm
        exact Finset.notMem_empty q hm
    obtain ⟨q₀, hq₀⟩ := hsup_ne
    have hq₀2 : q₀ ∈ (restrictOp (Q₁ ∩ Q₂) h₂).support := heq ▸ hq₀
    rw [support_restrictOp, Finset.mem_inter] at hq₀ hq₀2
    exact ⟨q₀, hq₀.1, hq₀2.1⟩
  obtain ⟨q₀, hq₀1, hq₀2⟩ := hq0
  rw [opWidth_le_iff]
  refine ⟨add_nonneg (opWidth_nonneg h₁) (opWidth_nonneg h₂), fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  rw [support_weld_mul hh₁ hh₂ heq, Finset.mem_union] at hq₁ hq₂
  rcases hq₁ with h1a | h1b <;> rcases hq₂ with h2a | h2b
  · exact (dist_le_opWidth h1a h2a).trans (le_add_of_nonneg_right (opWidth_nonneg h₂))
  · exact (dist_triangle q₁ q₀ q₂).trans (add_le_add (dist_le_opWidth h1a hq₀1)
      (dist_le_opWidth hq₀2 h2b))
  · exact (dist_triangle q₁ q₀ q₂).trans
      ((add_le_add (dist_le_opWidth h1b hq₀2) (dist_le_opWidth hq₀1 h2a)).trans
        (le_of_eq (add_comm _ _)))
  · exact (dist_le_opWidth h1b h2b).trans (le_add_of_nonneg_left (opWidth_nonneg h₁))

/-- **Corollary `\label{distance}` (`main.tex:312-322`)**:
For any finite generating sets $H_1^X, H_1^Z$ on $Q_1$ and $H_2^X, H_2^Z$ on $Q_2$, the local
welded generating set $H_3^{Z,\mathrm{loc}} \cup H_3^X$ satisfies
$R(H_3^{Z,\mathrm{loc}} \cup H_3^X) \le R(H_1^Z \cup H_1^X) + R(H_2^Z \cup H_2^X)$. -/
theorem welding_locality_corollary [DecidableEq ι] {Q₁ Q₂ : Finset ι}
    {H₁X H₁Z H₂X H₂Z H₃Z : Finset (PauliOp ι)}
    (hH₁_supp : ∀ h ∈ H₁Z, h ∈ zTypeOn Q₁) (hH₂_supp : ∀ h ∈ H₂Z, h ∈ zTypeOn Q₂)
    (hH₃_sub : ∀ h ∈ H₃Z, h ∈ localWeldedGen (Q₁ ∩ Q₂) (H₁Z : Set _) (H₂Z : Set _)) :
    setWidth (H₃Z ∪ (H₁X ∪ H₂X)) ≤ setWidth (H₁Z ∪ H₁X) + setWidth (H₂Z ∪ H₂X) := by
  rw [setWidth_le_iff]
  refine ⟨add_nonneg (setWidth_nonneg _) (setWidth_nonneg _), fun h hh ↦ ?_⟩
  rcases Finset.mem_union.mp hh with hhZ | hhX
  · rcases hH₃_sub h hhZ with (⟨h1, _⟩ | ⟨h2, _⟩) | ⟨a, ha, b, hb, heq, hne, rfl⟩
    · exact (opWidth_le_setWidth (Finset.mem_union_left H₁X h1)).trans
        (le_add_of_nonneg_right (setWidth_nonneg _))
    · exact (opWidth_le_setWidth (Finset.mem_union_left H₂X h2)).trans
        (le_add_of_nonneg_left (setWidth_nonneg _))
    · exact (opWidth_weld_mul_le (hH₁_supp a ha) (hH₂_supp b hb) heq hne).trans
        (add_le_add (opWidth_le_setWidth (Finset.mem_union_left H₁X ha))
          (opWidth_le_setWidth (Finset.mem_union_left H₂X hb)))
  · rcases Finset.mem_union.mp hhX with hx1 | hx2
    · exact (opWidth_le_setWidth (Finset.mem_union_right H₁Z hx1)).trans
        (le_add_of_nonneg_right (setWidth_nonneg _))
    · exact (opWidth_le_setWidth (Finset.mem_union_right H₂Z hx2)).trans
        (le_add_of_nonneg_left (setWidth_nonneg _))

end Locality

end Papers.arxiv_1406_4227
