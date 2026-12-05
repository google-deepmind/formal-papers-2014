module

public import Papers.arxiv_1410_5034.ImplicativeOCA
public import Papers.arxiv_1410_5034.Tripos

/-!
# Preorders, Meet Semi-Lattices, Heyting Preorders, and Triposes from OCAs (`arXiv:1410.5034v1`)

Formalization of Sections 4.2 (OCA and IOCA preorders, meet semi-lattices, Heyting preorders, and
classical double negation), 5.2 (from OCAs to indexed meet semi-lattices), and 5.3 (from IOCAs and
KOCAs to triposes) of Walter Ferrer Santos, Jonas Frey, Mauricio Guillermo, Octavio Malherbe, and
Alexandre Miquel, *Ordered combinatory algebras and realizability*
(`main.tex`, `arXiv:1410.5034v1`).

## Main declarations

- **OCA entailment preorder and meet semi-lattice (Section 4.2)**:
  - `Filter.RealizesEntail`, `Filter.entail`, `Filter.entail_refl`, `Filter.entail_trans`,
    `Filter.entailPreorder`, `OrderedCombinatoryAlgebra.meet`,
    `Filter.fstComb_realizesEntail_meet_left`, `Filter.sndComb_realizesEntail_meet_right`,
    `Filter.aComb_realizesEntail_meet`, `Filter.kComb_kComb_realizesEntail_kComb`,
    `Filter.kComb_realizesEntail_of_mem`, `Filter.meetPreorder`, `Filter.meetPreorderOfTop`,
    `exists_filter_mem_not_kComb_kComb_realizesEntail`.
- **IOCA Heyting preorder and KOCA classical double negation (Section 4.2)**:
  - `ImplicativeOCA.entail`, `ImplicativeOCA.entail_iff_exists_le_imp`,
    `ImplicativeOCA.meet_entail_iff_entail_imp`, `ImplicativeOCA.heytingPreorder`,
    `ImplicativeOCA.app_peirce_neg_neg_le`, `ImplicativeOCA.peirce_realizesEntail_neg_neg`,
    `KrivineOCA.cComb_realizesEntail_neg_neg`.
- **Indexed meet semi-lattices from OCAs (Section 5.2)**:
  - `Filter.RealizesFunEntail`, `Filter.funEntail`, `Filter.funEntail_refl`,
    `Filter.funEntail_trans`, `Filter.funEntail_comp`, `Filter.funEntailPreorder`,
    `Filter.funMeetPreorder`, `Filter.reindexMeetHom`, `Filter.indexedPreorder`,
    `Filter.indexedMeetPreorder`.
- **Triposes from IOCAs and classicality for KOCAs (Section 5.3)**:
  - `ImplicativeOCA.funEntail`, `ImplicativeOCA.funEntail_iff_exists_le_imp`,
    `ImplicativeOCA.funHeytingPreorder`, `ImplicativeOCA.reindexHeytingHom`,
    `ImplicativeOCA.indexedHeytingPreorder`, `ImplicativeOCA.forallQuant`,
    `ImplicativeOCA.reindexHeytingHom_isPreorderAdjoint_forallQuant`,
    `ImplicativeOCA.forallQuant_reindex_eq_of_isPullbackSquare`,
    `ImplicativeOCA.forallQuant_reindex_preorderIso_of_isPullbackSquare`,
    `ImplicativeOCA.tripos`, `KrivineOCA.tripos`, `ImplicativeOCA.funNeg`,
    `KrivineOCA.cComb_realizesFunEntail_neg_neg`, `KrivineOCA.funEntail_neg_neg`,
    `KrivineOCA.preorderIso_neg_neg`, `not_bool_krivineOCA_funEntail_true_false`.

## Source correspondence

Corresponds to Sections 4.2, 5.2, and 5.3 of `main.tex`
(`arXiv:1410.5034v1`):

- Section 4.2 (Definition 4.13, Lemma 4.14, lines 1283–1318):
  `Filter.RealizesEntail`, `Filter.entail`, `Filter.entailPreorder`,
  `OrderedCombinatoryAlgebra.meet`, `Filter.fstComb_realizesEntail_meet_left`,
  `Filter.sndComb_realizesEntail_meet_right`, `Filter.aComb_realizesEntail_meet`,
  `Filter.kComb_kComb_realizesEntail_kComb`, `Filter.kComb_realizesEntail_of_mem`,
  `Filter.meetPreorder`, `Filter.meetPreorderOfTop`.
- Section 4.2 (Theorem 4.15, Lemma 4.16, lines 1319–1385):
  `ImplicativeOCA.entail`, `ImplicativeOCA.entail_iff_exists_le_imp`,
  `ImplicativeOCA.meet_entail_iff_entail_imp`, `ImplicativeOCA.heytingPreorder`,
  `ImplicativeOCA.app_peirce_neg_neg_le`, `ImplicativeOCA.peirce_realizesEntail_neg_neg`,
  `KrivineOCA.cComb_realizesEntail_neg_neg`.
- Section 5.2 (Definition 5.6 / equation `(5.2)`, Lemma 5.7, lines 1611–1658):
  `Filter.RealizesFunEntail`, `Filter.funEntail`, `Filter.funEntailPreorder`,
  `Filter.funMeetPreorder`, `Filter.reindexMeetHom`, `Filter.indexedPreorder`,
  `Filter.indexedMeetPreorder`.
- Section 5.3 (Theorem 5.8, lines 1659–1731):
  `ImplicativeOCA.funEntail`, `ImplicativeOCA.funEntail_iff_exists_le_imp`,
  `ImplicativeOCA.funHeytingPreorder`, `ImplicativeOCA.reindexHeytingHom`,
  `ImplicativeOCA.indexedHeytingPreorder`, `ImplicativeOCA.forallQuant`,
  `ImplicativeOCA.reindexHeytingHom_isPreorderAdjoint_forallQuant`,
  `ImplicativeOCA.forallQuant_reindex_eq_of_isPullbackSquare`,
  `ImplicativeOCA.forallQuant_reindex_preorderIso_of_isPullbackSquare`,
  `ImplicativeOCA.tripos`, `KrivineOCA.tripos`, `ImplicativeOCA.funNeg`,
  `KrivineOCA.cComb_realizesFunEntail_neg_neg`, `KrivineOCA.funEntail_neg_neg`,
  `KrivineOCA.preorderIso_neg_neg`.

## Formalization notes

- **Section 4.2 (Definition 4.13(3) and Lemma 4.14(4), lines 1293, 1311 vs Lemma 5.7(1),
  line 1628)**: Definition 4.13(3) introduces an arbitrary element $\top \in \Phi$ without fixing
  $\top = \mathsf{k}$, and Lemma 4.14(4) then states $\mathsf{k}\mathsf{k} \Vdash a \sqsubseteq
  \top$. By the $\mathsf{k}$-axiom $(\mathsf{k}\mathsf{k}) a \le \mathsf{k}$, $\mathsf{k}\mathsf{k}$
  realizes $a \sqsubseteq \mathsf{k}$ (used when $\top = \mathsf{k}$ is fixed in Lemma 5.7(1);
  `Filter.kComb_kComb_realizesEntail_kComb` and `Filter.meetPreorder`), while for a general
  $t \in \Phi$ the realizer of $a \sqsubseteq t$ is $\mathsf{k} t \in \Phi$
  (`Filter.kComb_realizesEntail_of_mem`, `Filter.meetPreorderOfTop`), and $\mathsf{k}\mathsf{k}$
  need not satisfy $(\mathsf{k}\mathsf{k}) a \le t$
  (`exists_filter_mem_not_kComb_kComb_realizesEntail`). See `Papers/arxiv-1410.5034/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1410_5034

universe u w

section OCAPreorderAndMeet

namespace OrderedCombinatoryAlgebra

/-- Binary meet in an ordered combinatory algebra: $a \wedge b := \mathsf{p} a b$. -/
def meet (A : OrderedCombinatoryAlgebra.{u}) (a b : A.carrier) : A.carrier :=
  A.app (A.app (pairComb A) a) b

/-- Definitional expansion of `OrderedCombinatoryAlgebra.meet`. -/
theorem meet_def (A : OrderedCombinatoryAlgebra.{u}) (a b : A.carrier) :
    A.meet a b = A.app (A.app (pairComb A) a) b := rfl

/-- Monotonicity of binary meet in both arguments. -/
theorem meet_mono {A : OrderedCombinatoryAlgebra.{u}} {a₁ a₂ b₁ b₂ : A.carrier}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : A.meet a₁ b₁ ≤ A.meet a₂ b₂ :=
  A.app_mono (A.app_mono_right ha) hb

/-- First projection reduction on `A.meet`: $\mathsf{p}_0 (a \wedge b) \le a$. -/
@[simp]
theorem fstComb_meet_le (A : OrderedCombinatoryAlgebra.{u}) (a b : A.carrier) :
    A.app (fstComb A) (A.meet a b) ≤ a :=
  fstComb_pair A a b

/-- Second projection reduction on `A.meet`: $\mathsf{p}_1 (a \wedge b) \le b$. -/
@[simp]
theorem sndComb_meet_le (A : OrderedCombinatoryAlgebra.{u}) (a b : A.carrier) :
    A.app (sndComb A) (A.meet a b) ≤ b :=
  sndComb_pair A a b

/-- Parametric pairing inequality into `A.meet`. -/
theorem aComb_app_meet (A : OrderedCombinatoryAlgebra.{u}) {r s a b c : A.carrier}
    (hr : A.app r c ≤ a) (hs : A.app s c ≤ b) :
    A.app (aComb A r s) c ≤ A.meet a b :=
  aComb_app A hr hs

end OrderedCombinatoryAlgebra

namespace Filter

variable {A : OrderedCombinatoryAlgebra.{u}}

/-- Realizer relation `r ⊩ a ⊑_Φ b`: `r ∈ Φ` and `A.app r a ≤ b`. -/
def RealizesEntail (Φ : Filter A) (r a b : A.carrier) : Prop :=
  r ∈ Φ ∧ A.app r a ≤ b

/-- Definitional unfolding of `Filter.RealizesEntail`. -/
theorem realizesEntail_def (Φ : Filter A) (r a b : A.carrier) :
    Φ.RealizesEntail r a b = (r ∈ Φ ∧ A.app r a ≤ b) := rfl

/-- Characterization of `Filter.RealizesEntail`. -/
@[simp, grind =]
theorem realizesEntail_iff (Φ : Filter A) {r a b : A.carrier} :
    Φ.RealizesEntail r a b ↔ r ∈ Φ ∧ A.app r a ≤ b := Iff.rfl

/-- Entailment relation `a ⊑_Φ b` in a filtered ordered combinatory algebra: there exists
`f ∈ Φ` with `A.app f a ≤ b`. -/
def entail (Φ : Filter A) (a b : A.carrier) : Prop :=
  ∃ f ∈ Φ, A.app f a ≤ b

/-- Definitional unfolding of `Filter.entail`. -/
theorem entail_def (Φ : Filter A) (a b : A.carrier) :
    Φ.entail a b = (∃ f ∈ Φ, A.app f a ≤ b) := rfl

/-- Characterization of `Filter.entail`. -/
@[simp, grind =]
theorem entail_iff (Φ : Filter A) {a b : A.carrier} :
    Φ.entail a b ↔ ∃ f ∈ Φ, A.app f a ≤ b := Iff.rfl

/-- Any realizer witness of `a ⊑_Φ b` establishes `Φ.entail a b`. -/
theorem RealizesEntail.entail {Φ : Filter A} {r a b : A.carrier} (h : Φ.RealizesEntail r a b) :
    Φ.entail a b :=
  ⟨r, h.1, h.2⟩

/-- Identity combinator `iComb A` realizes `a ⊑_Φ a`. -/
theorem iComb_realizesEntail (Φ : Filter A) (a : A.carrier) :
    Φ.RealizesEntail (iComb A) a a :=
  ⟨iComb_mem Φ, iComb_app A a⟩

/-- Composition of entailment realizers via `bComb A`. -/
theorem RealizesEntail.trans {Φ : Filter A} {r s a b c : A.carrier}
    (hab : Φ.RealizesEntail r a b) (hbc : Φ.RealizesEntail s b c) :
    Φ.RealizesEntail (A.app (A.app (bComb A) s) r) a c :=
  ⟨Φ.mem_app (Φ.mem_app (bComb_mem Φ) hbc.1) hab.1,
    le_trans (bComb_app A s r a) (le_trans (A.app_mono_right hab.2) hbc.2)⟩

/-- Reflexivity of `Φ.entail`, witnessed by `iComb A`. -/
theorem entail_refl (Φ : Filter A) (a : A.carrier) : Φ.entail a a :=
  (Φ.iComb_realizesEntail a).entail

/-- Transitivity of `Φ.entail`, witnessed by `bComb A`. -/
theorem entail_trans {Φ : Filter A} {a b c : A.carrier}
    (hab : Φ.entail a b) (hbc : Φ.entail b c) : Φ.entail a c := by
  rcases hab with ⟨r, hr, hrb⟩
  rcases hbc with ⟨s, hs, hsc⟩
  exact (RealizesEntail.trans ⟨hr, hrb⟩ ⟨hs, hsc⟩).entail

/-- Non-instance entailment preorder on `A.carrier` determined by a filter `Φ : Filter A`. -/
@[instance_reducible]
def entailPreorder (Φ : Filter A) : Preorder A.carrier where
  le := Φ.entail
  lt a b := Φ.entail a b ∧ ¬ Φ.entail b a
  le_refl := Φ.entail_refl
  le_trans _ _ _ := Φ.entail_trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Characterization of the preorder relation of `Φ.entailPreorder`. -/
theorem entailPreorder_le_iff (Φ : Filter A) (a b : A.carrier) :
    Φ.entailPreorder.le a b ↔ Φ.entail a b := Iff.rfl

/-- First projection realizer `fstComb A ⊩ A.meet a b ⊑_Φ a`. -/
theorem fstComb_realizesEntail_meet_left (Φ : Filter A) (a b : A.carrier) :
    Φ.RealizesEntail (fstComb A) (A.meet a b) a :=
  ⟨fstComb_mem Φ, A.fstComb_meet_le a b⟩

/-- Second projection realizer `sndComb A ⊩ A.meet a b ⊑_Φ b`. -/
theorem sndComb_realizesEntail_meet_right (Φ : Filter A) (a b : A.carrier) :
    Φ.RealizesEntail (sndComb A) (A.meet a b) b :=
  ⟨sndComb_mem Φ, A.sndComb_meet_le a b⟩

/-- Pairing realizer `aComb A r s ⊩ c ⊑_Φ A.meet a b` from realizers of `c ⊑_Φ a` and
`c ⊑_Φ b`. -/
theorem aComb_realizesEntail_meet {Φ : Filter A} {r s c a b : A.carrier}
    (hr : Φ.RealizesEntail r c a) (hs : Φ.RealizesEntail s c b) :
    Φ.RealizesEntail (aComb A r s) c (A.meet a b) :=
  ⟨aComb_mem hr.1 hs.1, A.aComb_app_meet hr.2 hs.2⟩

/-- Realizer `A.app A.kComb A.kComb ⊩ a ⊑_Φ A.kComb` for the canonical top element `A.kComb`. -/
theorem kComb_kComb_realizesEntail_kComb (Φ : Filter A) (a : A.carrier) :
    Φ.RealizesEntail (A.app A.kComb A.kComb) a A.kComb :=
  ⟨Φ.mem_app Φ.kComb_mem Φ.kComb_mem, A.kComb_app A.kComb a⟩

/-- General top-element realizer `A.app A.kComb t ⊩ a ⊑_Φ t` for any element `t ∈ Φ`. -/
theorem kComb_realizesEntail_of_mem {Φ : Filter A} {t : A.carrier} (ht : t ∈ Φ) (a : A.carrier) :
    Φ.RealizesEntail (A.app A.kComb t) a t :=
  ⟨Φ.mem_app Φ.kComb_mem ht, A.kComb_app t a⟩

/-- Every element `t ∈ Φ` is a top element with respect to `Φ.entail`. -/
theorem entail_of_mem {Φ : Filter A} {t : A.carrier} (ht : t ∈ Φ) (a : A.carrier) :
    Φ.entail a t :=
  (kComb_realizesEntail_of_mem ht a).entail

/-- Meet semi-lattice preorder on `A.carrier` induced by `Φ : Filter A`, with binary meet
`A.meet` and canonical top element `A.kComb`. -/
def meetPreorder (Φ : Filter A) : MeetPreorder.{u} where
  carrier := A.carrier
  instPreorder := Φ.entailPreorder
  meet := A.meet
  top := A.kComb
  meet_le_left a b := (Φ.fstComb_realizesEntail_meet_left a b).entail
  meet_le_right a b := (Φ.sndComb_realizesEntail_meet_right a b).entail
  le_meet _ _ _ hca hcb := by
    rcases hca with ⟨r, hr, hrca⟩
    rcases hcb with ⟨s, hs, hscb⟩
    exact (Φ.aComb_realizesEntail_meet ⟨hr, hrca⟩ ⟨hs, hscb⟩).entail
  le_top a := (Φ.kComb_kComb_realizesEntail_kComb a).entail

@[grind =] theorem meetPreorder_carrier (Φ : Filter A) : Φ.meetPreorder.carrier = A.carrier := rfl
@[simp, grind =] theorem meetPreorder_le_iff (Φ : Filter A) {a b : Φ.meetPreorder.carrier} :
    a ≤ b ↔ Φ.entail a b := Iff.rfl
@[simp, grind =] theorem meetPreorder_meet (Φ : Filter A) (a b : Φ.meetPreorder.carrier) :
    Φ.meetPreorder.meet a b = A.meet a b := rfl
@[simp, grind =] theorem meetPreorder_top (Φ : Filter A) : Φ.meetPreorder.top = A.kComb := rfl

/-- Meet semi-lattice preorder on `A.carrier` induced by `Φ : Filter A` with an arbitrary chosen
top element `t ∈ Φ`. -/
def meetPreorderOfTop (Φ : Filter A) (t : A.carrier) (ht : t ∈ Φ) : MeetPreorder.{u} where
  carrier := A.carrier
  instPreorder := Φ.entailPreorder
  meet := A.meet
  top := t
  meet_le_left a b := (Φ.fstComb_realizesEntail_meet_left a b).entail
  meet_le_right a b := (Φ.sndComb_realizesEntail_meet_right a b).entail
  le_meet _ _ _ hca hcb := by
    rcases hca with ⟨r, hr, hrca⟩
    rcases hcb with ⟨s, hs, hscb⟩
    exact (Φ.aComb_realizesEntail_meet ⟨hr, hrca⟩ ⟨hs, hscb⟩).entail
  le_top a := (kComb_realizesEntail_of_mem ht a).entail

@[grind =] theorem meetPreorderOfTop_carrier (Φ : Filter A) (t : A.carrier) (ht : t ∈ Φ) :
    (Φ.meetPreorderOfTop t ht).carrier = A.carrier := rfl
@[simp, grind =] theorem meetPreorderOfTop_le_iff (Φ : Filter A) (t : A.carrier) (ht : t ∈ Φ)
    {a b : (Φ.meetPreorderOfTop t ht).carrier} : a ≤ b ↔ Φ.entail a b := Iff.rfl
@[simp, grind =] theorem meetPreorderOfTop_meet (Φ : Filter A) (t : A.carrier) (ht : t ∈ Φ)
    (a b : (Φ.meetPreorderOfTop t ht).carrier) :
    (Φ.meetPreorderOfTop t ht).meet a b = A.meet a b := rfl
@[simp, grind =] theorem meetPreorderOfTop_top (Φ : Filter A) (t : A.carrier) (ht : t ∈ Φ) :
    (Φ.meetPreorderOfTop t ht).top = t := rfl

end Filter

/-- Counterexample on a non-degenerate filtered OCA `(A, Φ)` (with non-trivial entailment preorder
`Φ.entail`) showing that for an arbitrary element `t ∈ Φ`, `A.app A.kComb A.kComb` need not
realize `a ⊑_Φ t`, whereas `A.app A.kComb t` always does (`Filter.kComb_realizesEntail_of_mem`). -/
theorem exists_filter_mem_not_kComb_kComb_realizesEntail :
    ∃ (A : OrderedCombinatoryAlgebra.{0}) (Φ : Filter A) (x y t a : A.carrier),
      ¬ Φ.entail x y ∧ t ∈ Φ ∧ ¬ Φ.RealizesEntail (A.app A.kComb A.kComb) a t := by
  let fin3OCA : OrderedCombinatoryAlgebra.{0} :=
    { carrier := Fin 3
      app := min
      app_mono := fun _ _ _ _ ha hb ↦ min_le_min ha hb
      kComb := 2
      sComb := 1
      kComb_app := by decide
      sComb_app := by decide }
  let fin3Filter : Filter fin3OCA :=
    { carrier := {z : Fin 3 | (1 : Fin 3) ≤ z}
      kComb_mem := by decide
      sComb_mem := by decide
      app_mem := fun a b ha hb ↦ show (1 : Fin 3) ≤ min a b from le_min ha hb }
  let c0 : Fin 3 := 0
  let c1 : Fin 3 := 1
  let c2 : Fin 3 := 2
  have hnot_entail : ¬ fin3Filter.entail c2 c0 := by
    rintro ⟨f, hf, hle⟩
    have hf1 : (1 : Fin 3) ≤ f := hf
    have hmin : (1 : Fin 3) ≤ min f c2 := le_min hf1 (by decide)
    have h10 : (1 : Fin 3) ≤ 0 := le_trans hmin hle
    exact absurd h10 (by decide)
  have ht : c1 ∈ fin3Filter := show (1 : Fin 3) ≤ 1 from le_rfl
  refine ⟨fin3OCA, fin3Filter, c2, c0, c1, c2, hnot_entail, ht, fun h ↦ ?_⟩
  have hle : (2 : Fin 3) ≤ 1 := h.2
  exact absurd hle (by decide)

end OCAPreorderAndMeet

section ImplicativeAndClassicalPreorder

namespace ImplicativeOCA

private lemma app_dComb_meet_le (A : ImplicativeOCA.{u}) {f a b c : A.carrier}
    (hf : A.app f a ≤ A.imp b c) :
    A.app (dComb A.toOCA f) (A.toOCA.meet a b) ≤ c := by
  have hd : A.toOCA.app (dComb A.toOCA f) (A.toOCA.meet a b) ≤
      A.toOCA.app (A.toOCA.app f (A.toOCA.app (fstComb A.toOCA) (A.toOCA.meet a b)))
        (A.toOCA.app (sndComb A.toOCA) (A.toOCA.meet a b)) :=
    dComb_app A.toOCA f (A.toOCA.meet a b)
  have hmono : A.toOCA.app (A.toOCA.app f (A.toOCA.app (fstComb A.toOCA) (A.toOCA.meet a b)))
        (A.toOCA.app (sndComb A.toOCA) (A.toOCA.meet a b)) ≤ A.app (A.app f a) b :=
    A.app_mono (A.app_mono_right (A.toOCA.fstComb_meet_le a b))
      (A.toOCA.sndComb_meet_le a b)
  exact le_trans hd (le_trans hmono (A.halfAdj hf))

private def curryMeetRealizer (A : ImplicativeOCA.{u}) (f : A.carrier) : A.carrier :=
  A.toOCA.app (A.toOCA.app (bComb A.toOCA) A.eComb)
    (A.toOCA.app (A.toOCA.app (bComb A.toOCA) (A.toOCA.app (bComb A.toOCA) f)) (pairComb A.toOCA))

private lemma curryMeetRealizer_mem (A : ImplicativeOCA.{u}) {f : A.carrier}
    (hf : f ∈ A.filter) : curryMeetRealizer A f ∈ A.filter := by
  rw [← A.mem_toFilter_iff] at hf ⊢
  exact A.toFilter.mem_app (A.toFilter.mem_app (bComb_mem A.toFilter) A.eComb_mem)
    (A.toFilter.mem_app (A.toFilter.mem_app (bComb_mem A.toFilter)
      (A.toFilter.mem_app (bComb_mem A.toFilter) hf)) (pairComb_mem A.toFilter))

private lemma app_curryMeetRealizer_le_imp (A : ImplicativeOCA.{u}) {f a b c : A.carrier}
    (hf : A.app f (A.toOCA.meet a b) ≤ c) :
    A.app (curryMeetRealizer A f) a ≤ A.imp b c := by
  let f' : A.toOCA.carrier := f
  let a' : A.toOCA.carrier := a
  let b' : A.toOCA.carrier := b
  have hb1 : A.toOCA.app (A.toOCA.app (A.toOCA.app (bComb A.toOCA) f')
      (A.toOCA.app (pairComb A.toOCA) a')) b' ≤ A.toOCA.app f' (A.toOCA.meet a' b') := by
    rw [OrderedCombinatoryAlgebra.meet_def]
    exact bComb_app A.toOCA f' (A.toOCA.app (pairComb A.toOCA) a') b'
  have hb2 : A.toOCA.app (A.toOCA.app (A.toOCA.app (bComb A.toOCA)
      (A.toOCA.app (bComb A.toOCA) f')) (pairComb A.toOCA)) a' ≤
      A.toOCA.app (A.toOCA.app (bComb A.toOCA) f') (A.toOCA.app (pairComb A.toOCA) a') :=
    bComb_app A.toOCA (A.toOCA.app (bComb A.toOCA) f') (pairComb A.toOCA) a'
  have hadj : A.app A.eComb
      (A.toOCA.app (A.toOCA.app (A.toOCA.app (bComb A.toOCA)
        (A.toOCA.app (bComb A.toOCA) f')) (pairComb A.toOCA)) a') ≤ A.imp b c :=
    A.adjunctor_le (le_trans (A.app_mono_left hb2) (le_trans hb1 hf))
  exact le_trans (bComb_app A.toOCA A.eComb _ a') hadj

/-- Entailment relation `a ⊑ b` in an `ImplicativeOCA`, defined as `A.toFilter.entail a b`. -/
def entail (A : ImplicativeOCA.{u}) (a b : A.carrier) : Prop :=
  A.toFilter.entail a b

/-- Definitional unfolding of `ImplicativeOCA.entail`. -/
theorem entail_def (A : ImplicativeOCA.{u}) (a b : A.carrier) :
    A.entail a b = A.toFilter.entail a b := rfl

/-- Characterization of `ImplicativeOCA.entail`. -/
@[simp, grind =]
theorem entail_iff (A : ImplicativeOCA.{u}) {a b : A.carrier} :
    A.entail a b ↔ ∃ f ∈ A.filter, A.app f a ≤ b := Iff.rfl

/-- Reflexivity of `ImplicativeOCA.entail`. -/
theorem entail_refl (A : ImplicativeOCA.{u}) (a : A.carrier) : A.entail a a :=
  A.toFilter.entail_refl a

/-- Transitivity of `ImplicativeOCA.entail`. -/
theorem entail_trans {A : ImplicativeOCA.{u}} {a b c : A.carrier}
    (hab : A.entail a b) (hbc : A.entail b c) : A.entail a c :=
  A.toFilter.entail_trans hab hbc

/-- In an `ImplicativeOCA`, `a ⊑ b` holds iff there is a filter element below `a → b`. -/
theorem entail_iff_exists_le_imp (A : ImplicativeOCA.{u}) (a b : A.carrier) :
    A.entail a b ↔ ∃ f ∈ A.filter, f ≤ A.imp a b := by
  constructor
  · rintro ⟨g, hg, hgab⟩
    exact ⟨A.app A.eComb g, A.filter_app A.eComb_mem hg, A.adjunctor_le hgab⟩
  · rintro ⟨f, hf, hfab⟩
    exact ⟨f, hf, A.halfAdj hfab⟩

/-- Heyting adjunction `(a ∧ b) ⊑ c ↔ a ⊑ (b → c)` in an `ImplicativeOCA`. -/
theorem meet_entail_iff_entail_imp (A : ImplicativeOCA.{u}) (a b c : A.carrier) :
    A.entail (A.toOCA.meet a b) c ↔ A.entail a (A.imp b c) := by
  constructor
  · rintro ⟨f, hf, hfabc⟩
    exact ⟨curryMeetRealizer A f, curryMeetRealizer_mem A hf,
      app_curryMeetRealizer_le_imp A hfabc⟩
  · rintro ⟨f, hf, hfabc⟩
    exact ⟨dComb A.toOCA f, dComb_mem (Φ := A.toFilter) hf, app_dComb_meet_le A hfabc⟩

/-- Heyting preorder structure on `A.carrier` induced by an `ImplicativeOCA`. -/
def heytingPreorder (A : ImplicativeOCA.{u}) : HeytingPreorder.{u} where
  carrier := A.carrier
  instPreorder := A.toFilter.entailPreorder
  meet := A.toOCA.meet
  top := A.kComb
  meet_le_left := A.toFilter.meetPreorder.meet_le_left
  meet_le_right := A.toFilter.meetPreorder.meet_le_right
  le_meet := A.toFilter.meetPreorder.le_meet
  le_top := A.toFilter.meetPreorder.le_top
  himp := A.imp
  meet_le_iff := A.meet_entail_iff_entail_imp

@[grind =] theorem heytingPreorder_carrier (A : ImplicativeOCA.{u}) :
    A.heytingPreorder.carrier = A.carrier := rfl
@[grind =] theorem heytingPreorder_toMeetPreorder (A : ImplicativeOCA.{u}) :
    A.heytingPreorder.toMeetPreorder = A.toFilter.meetPreorder := rfl
@[simp, grind =] theorem heytingPreorder_le_iff (A : ImplicativeOCA.{u})
    {a b : A.heytingPreorder.carrier} : a ≤ b ↔ A.entail a b := Iff.rfl
@[simp, grind =] theorem heytingPreorder_meet (A : ImplicativeOCA.{u})
    (a b : A.heytingPreorder.carrier) :
    A.heytingPreorder.meet a b = A.toOCA.meet a b := rfl
@[simp, grind =] theorem heytingPreorder_top (A : ImplicativeOCA.{u}) :
    A.heytingPreorder.top = A.kComb := rfl
@[simp, grind =] theorem heytingPreorder_himp (A : ImplicativeOCA.{u})
    (a b : A.heytingPreorder.carrier) :
    A.heytingPreorder.himp a b = A.imp a b := rfl

/-- Raw inequality for a Peirce-law element `cComb`: `A.app cComb ((a → ⊥) → ⊥) ≤ a`. -/
theorem app_peirce_neg_neg_le (A : ImplicativeOCA.{u}) {cComb : A.carrier}
    (hc : ∀ a b : A.carrier, cComb ≤ A.imp (A.imp (A.imp a b) a) a) (a : A.carrier) :
    A.app cComb (A.imp (A.imp a ⊥) ⊥) ≤ a := by
  have h1 : A.app cComb (A.imp (A.imp a ⊥) a) ≤ a := A.halfAdj (hc a ⊥)
  have h2 : A.imp (A.imp a ⊥) ⊥ ≤ A.imp (A.imp a ⊥) a := A.imp_mono_right bot_le
  exact le_trans (A.app_mono_right h2) h1

/-- Classical double-negation elimination realizer in an `ImplicativeOCA` equipped with a
Peirce-law combinator `cComb ∈ A.filter`. -/
theorem peirce_realizesEntail_neg_neg (A : ImplicativeOCA.{u}) {cComb : A.carrier}
    (hc_mem : cComb ∈ A.filter)
    (hc : ∀ a b : A.carrier, cComb ≤ A.imp (A.imp (A.imp a b) a) a) (a : A.carrier) :
    A.toFilter.RealizesEntail cComb (A.imp (A.imp a ⊥) ⊥) a :=
  ⟨hc_mem, A.app_peirce_neg_neg_le hc a⟩

end ImplicativeOCA

namespace KrivineOCA

/-- In a `KrivineOCA`, `K.cComb` realizes `((a → ⊥) → ⊥) ⊑ a` for every `a : K.carrier`. -/
theorem cComb_realizesEntail_neg_neg (K : KrivineOCA.{u}) (a : K.carrier) :
    K.toFilter.RealizesEntail K.cComb (K.imp (K.imp a ⊥) ⊥) a :=
  K.toImplicativeOCA.peirce_realizesEntail_neg_neg K.cComb_mem K.cComb_le a

/-- Double-negation elimination `((a → ⊥) → ⊥) ⊑ a` in a `KrivineOCA`. -/
theorem entail_neg_neg (K : KrivineOCA.{u}) (a : K.carrier) :
    K.toImplicativeOCA.entail (K.imp (K.imp a ⊥) ⊥) a :=
  (K.cComb_realizesEntail_neg_neg a).entail

end KrivineOCA

end ImplicativeAndClassicalPreorder

section IndexedMeetPreorders

namespace Filter

variable {A : OrderedCombinatoryAlgebra.{u}}

/-- Uniform realizer relation `r ⊩ φ ⊢ ψ` on `I → A.carrier`: `r ∈ Φ` and
`A.app r (φ i) ≤ ψ i` for all `i : I`. -/
def RealizesFunEntail (Φ : Filter A) {I : Type w} (r : A.carrier)
    (φ ψ : I → A.carrier) : Prop :=
  r ∈ Φ ∧ ∀ i : I, A.app r (φ i) ≤ ψ i

/-- Definitional unfolding of `Filter.RealizesFunEntail`. -/
theorem realizesFunEntail_def (Φ : Filter A) {I : Type w} (r : A.carrier)
    (φ ψ : I → A.carrier) :
    Φ.RealizesFunEntail r φ ψ = (r ∈ Φ ∧ ∀ i : I, A.app r (φ i) ≤ ψ i) := rfl

/-- Characterization of `Filter.RealizesFunEntail`. -/
@[simp, grind =]
theorem realizesFunEntail_iff (Φ : Filter A) {I : Type w} {r : A.carrier}
    {φ ψ : I → A.carrier} :
    Φ.RealizesFunEntail r φ ψ ↔ r ∈ Φ ∧ ∀ i : I, A.app r (φ i) ≤ ψ i := Iff.rfl

/-- Uniform entailment relation `φ ⊢ ψ` on `I → A.carrier`: there exists `r ∈ Φ` such that
`A.app r (φ i) ≤ ψ i` for all `i : I`. -/
def funEntail (Φ : Filter A) {I : Type w} (φ ψ : I → A.carrier) : Prop :=
  ∃ r ∈ Φ, ∀ i : I, A.app r (φ i) ≤ ψ i

/-- Definitional unfolding of `Filter.funEntail`. -/
theorem funEntail_def (Φ : Filter A) {I : Type w} (φ ψ : I → A.carrier) :
    Φ.funEntail φ ψ = (∃ r ∈ Φ, ∀ i : I, A.app r (φ i) ≤ ψ i) := rfl

/-- Characterization of `Filter.funEntail`. -/
@[simp, grind =]
theorem funEntail_iff (Φ : Filter A) {I : Type w} {φ ψ : I → A.carrier} :
    Φ.funEntail φ ψ ↔ ∃ r ∈ Φ, ∀ i : I, A.app r (φ i) ≤ ψ i := Iff.rfl

/-- Any uniform realizer witness establishes `Φ.funEntail φ ψ`. -/
theorem RealizesFunEntail.funEntail {Φ : Filter A} {I : Type w} {r : A.carrier}
    {φ ψ : I → A.carrier} (h : Φ.RealizesFunEntail r φ ψ) : Φ.funEntail φ ψ :=
  ⟨r, h.1, h.2⟩

/-- Reflexivity of uniform entailment on `I → A.carrier`, witnessed by `iComb A`. -/
theorem funEntail_refl (Φ : Filter A) {I : Type w} (φ : I → A.carrier) :
    Φ.funEntail φ φ :=
  ⟨iComb A, iComb_mem Φ, fun i ↦ iComb_app A (φ i)⟩

/-- Transitivity of uniform entailment on `I → A.carrier`, witnessed by `bComb A`. -/
theorem funEntail_trans (Φ : Filter A) {I : Type w} {φ ψ θ : I → A.carrier}
    (hφψ : Φ.funEntail φ ψ) (hψθ : Φ.funEntail ψ θ) : Φ.funEntail φ θ := by
  rcases hφψ with ⟨r, hr, hrf⟩
  rcases hψθ with ⟨s, hs, hsf⟩
  refine ⟨A.app (A.app (bComb A) s) r, Φ.mem_app (Φ.mem_app (bComb_mem Φ) hs) hr, fun i ↦ ?_⟩
  exact le_trans (bComb_app A s r (φ i)) (le_trans (A.app_mono_right (hrf i)) (hsf i))

/-- Precomposition along any map `f : J → I` preserves uniform entailment. -/
theorem funEntail_comp (Φ : Filter A) {I : Type w} {J : Type*} (f : J → I)
    {φ ψ : I → A.carrier} (h : Φ.funEntail φ ψ) : Φ.funEntail (φ ∘ f) (ψ ∘ f) := by
  rcases h with ⟨r, hr, hrf⟩
  exact ⟨r, hr, fun j ↦ hrf (f j)⟩

/-- Non-instance uniform entailment preorder on `I → A.carrier`. -/
@[instance_reducible]
def funEntailPreorder (Φ : Filter A) (I : Type w) : Preorder (I → A.carrier) where
  le := Φ.funEntail
  lt φ ψ := Φ.funEntail φ ψ ∧ ¬ Φ.funEntail ψ φ
  le_refl := Φ.funEntail_refl
  le_trans _ _ _ := Φ.funEntail_trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Characterization of the relation of `Φ.funEntailPreorder I`. -/
theorem funEntailPreorder_le_iff (Φ : Filter A) (I : Type w) (φ ψ : I → A.carrier) :
    (Φ.funEntailPreorder I).le φ ψ ↔ Φ.funEntail φ ψ := Iff.rfl

/-- Fiber meet semi-lattice preorder on `I → A.carrier` induced by `Φ : Filter A`. -/
def funMeetPreorder (Φ : Filter A) (I : Type w) : MeetPreorder.{max w u} where
  carrier := I → A.carrier
  instPreorder := Φ.funEntailPreorder I
  meet φ ψ i := A.meet (φ i) (ψ i)
  top _ := A.kComb
  meet_le_left φ ψ := ⟨fstComb A, fstComb_mem Φ, fun i ↦ A.fstComb_meet_le (φ i) (ψ i)⟩
  meet_le_right φ ψ := ⟨sndComb A, sndComb_mem Φ, fun i ↦ A.sndComb_meet_le (φ i) (ψ i)⟩
  le_meet _ _ _ hθφ hθψ := by
    rcases hθφ with ⟨r, hr, hrf⟩
    rcases hθψ with ⟨s, hs, hsf⟩
    exact ⟨aComb A r s, aComb_mem hr hs, fun i ↦ A.aComb_app_meet (hrf i) (hsf i)⟩
  le_top φ := ⟨A.app A.kComb A.kComb, Φ.mem_app Φ.kComb_mem Φ.kComb_mem,
    fun i ↦ A.kComb_app A.kComb (φ i)⟩

@[grind =] theorem funMeetPreorder_carrier (Φ : Filter A) (I : Type w) :
    (Φ.funMeetPreorder I).carrier = (I → A.carrier) := rfl
@[simp, grind =] theorem funMeetPreorder_le_iff (Φ : Filter A) (I : Type w)
    {φ ψ : (Φ.funMeetPreorder I).carrier} : φ ≤ ψ ↔ Φ.funEntail φ ψ := Iff.rfl
@[simp, grind =] theorem funMeetPreorder_meet (Φ : Filter A) (I : Type w)
    (φ ψ : (Φ.funMeetPreorder I).carrier) :
    (Φ.funMeetPreorder I).meet φ ψ = fun i ↦ A.meet (φ i) (ψ i) := rfl
@[simp, grind =] theorem funMeetPreorder_top (Φ : Filter A) (I : Type w) :
    (Φ.funMeetPreorder I).top = fun _ ↦ A.kComb := rfl

/-- Precomposition along `f : J → I` as a `MeetPreorderHom`. -/
def reindexMeetHom (Φ : Filter A) {I J : Type w} (f : J → I) :
    MeetPreorderHom (Φ.funMeetPreorder I) (Φ.funMeetPreorder J) where
  toOrderHom := @OrderHom.mk (I → A.carrier) (J → A.carrier)
    (Φ.funEntailPreorder I) (Φ.funEntailPreorder J)
    (fun φ ↦ φ ∘ f) (fun _ _ h ↦ Φ.funEntail_comp f h)
  map_meet φ ψ := PreorderIso.refl (D := (Φ.funMeetPreorder J).carrier)
    (fun j ↦ A.meet (φ (f j)) (ψ (f j)))
  map_top := PreorderIso.refl (D := (Φ.funMeetPreorder J).carrier) (fun _ ↦ A.kComb)

/-- Pointwise evaluation of `Φ.reindexMeetHom f`. -/
@[simp, grind =]
theorem reindexMeetHom_apply (Φ : Filter A) {I J : Type w} (f : J → I)
    (φ : (Φ.funMeetPreorder I).carrier) :
    Φ.reindexMeetHom f φ = (φ : I → A.carrier) ∘ f := rfl

/-- Indexed preorder over `Type w` associated with a filtered OCA `(A, Φ)`. -/
def indexedPreorder (Φ : Filter A) : IndexedPreorder.{w, max w u} where
  fiber I := I → A.carrier
  instPreorder I := Φ.funEntailPreorder I
  reindex {I J} f := @OrderHom.mk (I → A.carrier) (J → A.carrier)
    (Φ.funEntailPreorder I) (Φ.funEntailPreorder J)
    (fun φ ↦ φ ∘ f) (fun _ _ h ↦ Φ.funEntail_comp f h)
  reindex_id _ := rfl
  reindex_comp _ _ := rfl

@[grind =] theorem indexedPreorder_fiber (Φ : Filter A) (I : Type w) :
    Φ.indexedPreorder.{u, w}.fiber I = (I → A.carrier) := rfl
@[simp, grind =] theorem indexedPreorder_le_iff (Φ : Filter A) {I : Type w}
    {φ ψ : Φ.indexedPreorder.{u, w}.fiber I} : φ ≤ ψ ↔ Φ.funEntail φ ψ := Iff.rfl
@[simp, grind =] theorem indexedPreorder_reindex_apply (Φ : Filter A) {I J : Type w} (f : J → I)
    (φ : Φ.indexedPreorder.{u, w}.fiber I) : Φ.indexedPreorder.{u, w}.reindex f φ = φ ∘ f := rfl

/-- Indexed meet semi-lattice over `Type w` associated with a filtered OCA `(A, Φ)`. -/
def indexedMeetPreorder (Φ : Filter A) : IndexedMeetPreorder.{w, max w u} where
  fiber I := Φ.funMeetPreorder I
  reindex f := Φ.reindexMeetHom f
  reindex_id I := by
    apply DFunLike.ext
    intro φ
    rfl
  reindex_comp g f := by
    apply DFunLike.ext
    intro φ
    rfl

@[grind =] theorem indexedMeetPreorder_fiber (Φ : Filter A) (I : Type w) :
    Φ.indexedMeetPreorder.{u, w}.fiber I = Φ.funMeetPreorder I := rfl
@[simp, grind =] theorem indexedMeetPreorder_toIndexedPreorder (Φ : Filter A) :
    Φ.indexedMeetPreorder.{u, w}.toIndexedPreorder = Φ.indexedPreorder.{u, w} := rfl
@[simp, grind =] theorem indexedMeetPreorder_le_iff (Φ : Filter A) {I : Type w}
    {φ ψ : (Φ.indexedMeetPreorder.{u, w}.fiber I).carrier} :
    φ ≤ ψ ↔ Φ.funEntail φ ψ := Iff.rfl
@[simp, grind =] theorem indexedMeetPreorder_meet (Φ : Filter A) (I : Type w)
    (φ ψ : (Φ.indexedMeetPreorder.{u, w}.fiber I).carrier) :
    (Φ.indexedMeetPreorder.{u, w}.fiber I).meet φ ψ = fun i ↦ A.meet (φ i) (ψ i) := rfl
@[simp, grind =] theorem indexedMeetPreorder_top (Φ : Filter A) (I : Type w) :
    (Φ.indexedMeetPreorder.{u, w}.fiber I).top = fun _ ↦ A.kComb := rfl
@[simp, grind =] theorem indexedMeetPreorder_reindex_apply (Φ : Filter A) {I J : Type w}
    (f : J → I) (φ : (Φ.indexedMeetPreorder.{u, w}.fiber I).carrier) :
    Φ.indexedMeetPreorder.{u, w}.reindex f φ = (φ : I → A.carrier) ∘ f := rfl

end Filter

end IndexedMeetPreorders

section IOCATripos

namespace ImplicativeOCA

/-- Uniform entailment `φ ⊢ ψ` in an `ImplicativeOCA`, defined as `A.toFilter.funEntail φ ψ`. -/
def funEntail (A : ImplicativeOCA.{u}) {I : Type w} (φ ψ : I → A.carrier) : Prop :=
  A.toFilter.funEntail φ ψ

/-- Definitional unfolding of `ImplicativeOCA.funEntail`. -/
theorem funEntail_def (A : ImplicativeOCA.{u}) {I : Type w} (φ ψ : I → A.carrier) :
    A.funEntail φ ψ = A.toFilter.funEntail φ ψ := rfl

/-- Characterization of `ImplicativeOCA.funEntail`. -/
@[simp, grind =]
theorem funEntail_iff (A : ImplicativeOCA.{u}) {I : Type w} {φ ψ : I → A.carrier} :
    A.funEntail φ ψ ↔ ∃ r ∈ A.filter, ∀ i : I, A.app r (φ i) ≤ ψ i := Iff.rfl

/-- Reflexivity of uniform entailment in an `ImplicativeOCA`. -/
theorem funEntail_refl (A : ImplicativeOCA.{u}) {I : Type w} (φ : I → A.carrier) :
    A.funEntail φ φ :=
  A.toFilter.funEntail_refl φ

/-- Transitivity of uniform entailment in an `ImplicativeOCA`. -/
theorem funEntail_trans (A : ImplicativeOCA.{u}) {I : Type w} {φ ψ θ : I → A.carrier}
    (hφψ : A.funEntail φ ψ) (hψθ : A.funEntail ψ θ) : A.funEntail φ θ :=
  A.toFilter.funEntail_trans hφψ hψθ

/-- Precomposition preserves uniform entailment in an `ImplicativeOCA`. -/
theorem funEntail_comp (A : ImplicativeOCA.{u}) {I : Type w} {J : Type*} (f : J → I)
    {φ ψ : I → A.carrier} (h : A.funEntail φ ψ) : A.funEntail (φ ∘ f) (ψ ∘ f) :=
  A.toFilter.funEntail_comp f h

/-- Uniform entailment `φ ⊢ ψ` in an `ImplicativeOCA` holds iff a single filter element bounds
`φ i → ψ i` for all `i : I`. -/
theorem funEntail_iff_exists_le_imp (A : ImplicativeOCA.{u}) {I : Type w}
    (φ ψ : I → A.carrier) :
    A.funEntail φ ψ ↔ ∃ r ∈ A.filter, ∀ i : I, r ≤ A.imp (φ i) (ψ i) := by
  constructor
  · rintro ⟨g, hg, hgab⟩
    exact ⟨A.app A.eComb g, A.filter_app A.eComb_mem hg, fun i ↦ A.adjunctor_le (hgab i)⟩
  · rintro ⟨r, hr, hri⟩
    exact ⟨r, hr, fun i ↦ A.halfAdj (hri i)⟩

/-- Uniform Heyting adjunction `(φ ∧ ψ) ⊢ θ ↔ φ ⊢ (ψ → θ)` on `I → A.carrier`. -/
theorem meet_funEntail_iff_funEntail_imp (A : ImplicativeOCA.{u}) {I : Type w}
    (φ ψ θ : I → A.carrier) :
    A.funEntail (fun i ↦ A.toOCA.meet (φ i) (ψ i)) θ ↔
      A.funEntail φ (fun i ↦ A.imp (ψ i) (θ i)) := by
  constructor
  · rintro ⟨f, hf, hfabc⟩
    exact ⟨curryMeetRealizer A f, curryMeetRealizer_mem A hf,
      fun i ↦ app_curryMeetRealizer_le_imp A (hfabc i)⟩
  · rintro ⟨f, hf, hfabc⟩
    exact ⟨dComb A.toOCA f, dComb_mem (Φ := A.toFilter) hf,
      fun i ↦ app_dComb_meet_le A (hfabc i)⟩

/-- Fiber Heyting preorder on `I → A.carrier` induced by an `ImplicativeOCA`. -/
def funHeytingPreorder (A : ImplicativeOCA.{u}) (I : Type w) : HeytingPreorder.{max w u} where
  carrier := I → A.carrier
  instPreorder := A.toFilter.funEntailPreorder I
  meet φ ψ i := A.toOCA.meet (φ i) (ψ i)
  top _ := A.kComb
  meet_le_left := (A.toFilter.funMeetPreorder I).meet_le_left
  meet_le_right := (A.toFilter.funMeetPreorder I).meet_le_right
  le_meet := (A.toFilter.funMeetPreorder I).le_meet
  le_top := (A.toFilter.funMeetPreorder I).le_top
  himp φ ψ i := A.imp (φ i) (ψ i)
  meet_le_iff := A.meet_funEntail_iff_funEntail_imp

@[grind =] theorem funHeytingPreorder_carrier (A : ImplicativeOCA.{u}) (I : Type w) :
    (A.funHeytingPreorder I).carrier = (I → A.carrier) := rfl
@[grind =] theorem funHeytingPreorder_toMeetPreorder (A : ImplicativeOCA.{u}) (I : Type w) :
    (A.funHeytingPreorder I).toMeetPreorder = A.toFilter.funMeetPreorder I := rfl
@[simp, grind =] theorem funHeytingPreorder_le_iff (A : ImplicativeOCA.{u}) (I : Type w)
    {φ ψ : (A.funHeytingPreorder I).carrier} : φ ≤ ψ ↔ A.funEntail φ ψ := Iff.rfl
@[simp, grind =] theorem funHeytingPreorder_meet (A : ImplicativeOCA.{u}) (I : Type w)
    (φ ψ : (A.funHeytingPreorder I).carrier) :
    (A.funHeytingPreorder I).meet φ ψ = fun i ↦ A.toOCA.meet (φ i) (ψ i) := rfl
@[simp, grind =] theorem funHeytingPreorder_top (A : ImplicativeOCA.{u}) (I : Type w) :
    (A.funHeytingPreorder I).top = fun _ ↦ A.kComb := rfl
@[simp, grind =] theorem funHeytingPreorder_himp (A : ImplicativeOCA.{u}) (I : Type w)
    (φ ψ : (A.funHeytingPreorder I).carrier) :
    (A.funHeytingPreorder I).himp φ ψ = fun i ↦ A.imp (φ i) (ψ i) := rfl

/-- Precomposition along `f : J → I` as a `HeytingPreorderHom`. -/
def reindexHeytingHom (A : ImplicativeOCA.{u}) {I J : Type w} (f : J → I) :
    HeytingPreorderHom (A.funHeytingPreorder I) (A.funHeytingPreorder J) where
  toOrderHom := @OrderHom.mk (I → A.carrier) (J → A.carrier)
    (A.toFilter.funEntailPreorder I) (A.toFilter.funEntailPreorder J)
    (fun φ ↦ φ ∘ f) (fun _ _ h ↦ A.funEntail_comp f h)
  map_meet φ ψ := PreorderIso.refl (D := (A.funHeytingPreorder J).carrier)
    (fun j ↦ A.toOCA.meet (φ (f j)) (ψ (f j)))
  map_top := PreorderIso.refl (D := (A.funHeytingPreorder J).carrier) (fun _ ↦ A.kComb)
  map_himp φ ψ := PreorderIso.refl (D := (A.funHeytingPreorder J).carrier)
    (fun j ↦ A.imp (φ (f j)) (ψ (f j)))

/-- Pointwise evaluation of `A.reindexHeytingHom f`. -/
@[simp, grind =]
theorem reindexHeytingHom_apply (A : ImplicativeOCA.{u}) {I J : Type w} (f : J → I)
    (φ : (A.funHeytingPreorder I).carrier) :
    A.reindexHeytingHom f φ = (φ : I → A.carrier) ∘ f := rfl

/-- Indexed Heyting preorder over `Type w` associated with an `ImplicativeOCA`. -/
def indexedHeytingPreorder (A : ImplicativeOCA.{u}) :
    IndexedHeytingPreorder.{w, max w u} where
  fiber I := A.funHeytingPreorder I
  reindex f := A.reindexHeytingHom f
  reindex_id I := by
    apply DFunLike.ext
    intro φ
    rfl
  reindex_comp g f := by
    apply DFunLike.ext
    intro φ
    rfl

/-- Underlying indexed meet semi-lattice of `A.indexedHeytingPreorder`. -/
@[simp, grind =]
theorem indexedHeytingPreorder_toIndexedMeetPreorder (A : ImplicativeOCA.{u}) :
    A.indexedHeytingPreorder.{u, w}.toIndexedMeetPreorder =
      A.toFilter.indexedMeetPreorder.{u, w} := rfl

/-- Underlying indexed preorder of `A.indexedHeytingPreorder`. -/
@[simp, grind =]
theorem indexedHeytingPreorder_toIndexedPreorder (A : ImplicativeOCA.{u}) :
    A.indexedHeytingPreorder.{u, w}.toIndexedPreorder =
      A.toFilter.indexedPreorder.{u, w} := rfl

/-- Universal quantification along `f : J → I`, defined pointwise by
`(∀_f ψ) i := sInf (ψ '' {j : J | f j = i})`. -/
def forallQuant (A : ImplicativeOCA.{u}) {J I : Type w} (f : J → I) :
    (A.funHeytingPreorder J).carrier →o (A.funHeytingPreorder I).carrier :=
  @OrderHom.mk (J → A.carrier) (I → A.carrier)
    (A.toFilter.funEntailPreorder J) (A.toFilter.funEntailPreorder I)
    (fun ψ i ↦ sInf (ψ '' {j : J | f j = i}))
    (fun ψ₁ ψ₂ h ↦ by
      rcases h with ⟨r, hr, hrψ⟩
      refine ⟨r, hr, fun i ↦ ?_⟩
      change A.app r (sInf (ψ₁ '' {j : J | f j = i})) ≤ sInf (ψ₂ '' {j : J | f j = i})
      refine le_sInf ?_
      rintro y ⟨j, hj, rfl⟩
      have hrj : A.app r (ψ₁ j) ≤ ψ₂ j := hrψ j
      exact le_trans (A.app_mono_right (sInf_le ⟨j, hj, rfl⟩)) hrj)

/-- Pointwise evaluation of `A.forallQuant f`. -/
@[simp, grind =]
theorem forallQuant_apply (A : ImplicativeOCA.{u}) {J I : Type w} (f : J → I)
    (ψ : J → A.carrier) :
    A.forallQuant f ψ = fun i ↦ sInf (ψ '' {j : J | f j = i}) := rfl

/-- Adjunction equivalence `(φ ∘ f) ⊢ ψ ↔ φ ⊢ ∀_f ψ` at arbitrary index universes `w`. -/
theorem funEntail_comp_iff_funEntail_forallQuant (A : ImplicativeOCA.{u}) {J I : Type w}
    (f : J → I) (φ : I → A.carrier) (ψ : J → A.carrier) :
    A.funEntail (φ ∘ f) ψ ↔ A.funEntail φ (A.forallQuant f ψ) := by
  rw [forallQuant_apply, funEntail_iff, funEntail_iff]
  constructor
  · rintro ⟨r, hr, hrj⟩
    refine ⟨r, hr, fun i ↦ le_sInf ?_⟩
    rintro y ⟨j, hj : f j = i, rfl⟩
    rw [← hj]
    exact hrj j
  · rintro ⟨r, hr, hri⟩
    refine ⟨r, hr, fun j ↦ le_trans (hri (f j)) (sInf_le ⟨j, rfl, rfl⟩)⟩

/-- Universal quantification `A.forallQuant f` is right adjoint to reindexing
`A.reindexHeytingHom f` at arbitrary index universes `w`. -/
theorem reindexHeytingHom_isPreorderAdjoint_forallQuant (A : ImplicativeOCA.{u})
    {J I : Type w} (f : J → I) :
    IsPreorderAdjoint (A.reindexHeytingHom f).toOrderHom (A.forallQuant f) := by
  rw [isPreorderAdjoint_iff_galoisConnection]
  intro φ ψ
  exact A.funEntail_comp_iff_funEntail_forallQuant f φ ψ

/-- Exact Beck–Chevalley equality `∀_q (ψ ∘ p) = (∀_f ψ) ∘ g` for every pullback square. -/
theorem forallQuant_reindex_eq_of_isPullbackSquare (A : ImplicativeOCA.{u})
    {P J K I : Type w} {p : P → J} {q : P → K} {f : J → I} {g : K → I}
    (hpb : IsPullbackSquare p q f g) (ψ : J → A.carrier) :
    A.forallQuant q (ψ ∘ p) = (A.forallQuant f ψ) ∘ g := by
  funext k
  change sInf ((ψ ∘ p) '' {x : P | q x = k}) = sInf (ψ '' {j : J | f j = g k})
  refine congrArg sInf ?_
  ext y
  constructor
  · rintro ⟨x, hx : q x = k, rfl⟩
    exact ⟨p x, (hpb.comm x).trans (congrArg g hx), rfl⟩
  · rintro ⟨j, hj : f j = g k, rfl⟩
    obtain ⟨x, hx⟩ := (hpb.iff_exists j k).mp hj
    exact ⟨x, hx.2, congrArg ψ hx.1⟩

/-- Beck–Chevalley isomorphism `∀_q (p^* ψ) ≅ g^* (∀_f ψ)` for every pullback square. -/
theorem forallQuant_reindex_preorderIso_of_isPullbackSquare (A : ImplicativeOCA.{u})
    {P J K I : Type w} {p : P → J} {q : P → K} {f : J → I} {g : K → I}
    (hpb : IsPullbackSquare p q f g) (ψ : (A.funHeytingPreorder J).carrier) :
    PreorderIso (A.forallQuant q ((A.reindexHeytingHom p).toOrderHom ψ))
      ((A.reindexHeytingHom g).toOrderHom (A.forallQuant f ψ)) := by
  have heq : A.forallQuant q ((A.reindexHeytingHom p).toOrderHom ψ) =
      (A.reindexHeytingHom g).toOrderHom (A.forallQuant f ψ) :=
    A.forallQuant_reindex_eq_of_isPullbackSquare hpb ψ
  rw [heq]

/-- Realizability tripos $\mathrm{Trip}(\mathcal{A})$ associated with an `ImplicativeOCA` `A`,
with proposition object `A.carrier` and generic predicate `id`. -/
def tripos (A : ImplicativeOCA.{u}) : Tripos.{u, u} where
  toIndexedHeytingPreorder := A.indexedHeytingPreorder.{u, u}
  forallQuant := A.forallQuant
  adj_forall := A.reindexHeytingHom_isPreorderAdjoint_forallQuant
  beckChevalley hpb φ := A.forallQuant_reindex_preorderIso_of_isPullbackSquare hpb φ
  PropObj := A.carrier
  genericPred := (id : A.carrier → A.carrier)
  isGeneric _ φ := ⟨φ, PreorderIso.refl (D := (A.funHeytingPreorder _).carrier) φ⟩

@[simp, grind =] theorem tripos_toIndexedPreorder (A : ImplicativeOCA.{u}) :
    A.tripos.toIndexedPreorder = A.toFilter.indexedPreorder.{u, u} := rfl
@[grind =] theorem tripos_fiber_carrier (A : ImplicativeOCA.{u}) (I : Type u) :
    (A.tripos.fiber I).carrier = (I → A.carrier) := rfl
@[simp, grind =] theorem tripos_le_iff (A : ImplicativeOCA.{u}) {I : Type u}
    {φ ψ : (A.tripos.fiber I).carrier} : φ ≤ ψ ↔ A.funEntail φ ψ := Iff.rfl
@[simp, grind =] theorem tripos_meet (A : ImplicativeOCA.{u}) (I : Type u)
    (φ ψ : (A.tripos.fiber I).carrier) :
    (A.tripos.fiber I).meet φ ψ = fun i ↦ A.toOCA.meet (φ i) (ψ i) := rfl
@[simp, grind =] theorem tripos_top (A : ImplicativeOCA.{u}) (I : Type u) :
    (A.tripos.fiber I).top = fun _ ↦ A.kComb := rfl
@[simp, grind =] theorem tripos_himp (A : ImplicativeOCA.{u}) (I : Type u)
    (φ ψ : (A.tripos.fiber I).carrier) :
    (A.tripos.fiber I).himp φ ψ = fun i ↦ A.imp (φ i) (ψ i) := rfl
@[simp, grind =] theorem tripos_reindex_apply (A : ImplicativeOCA.{u}) {I J : Type u} (f : J → I)
    (φ : (A.tripos.fiber I).carrier) :
    A.tripos.reindex f φ = (φ : I → A.carrier) ∘ f := rfl
@[simp, grind =] theorem tripos_forallQuant_apply (A : ImplicativeOCA.{u}) {J I : Type u}
    (f : J → I) (ψ : (A.tripos.fiber J).carrier) :
    A.tripos.forallQuant f ψ = fun i ↦ sInf ((ψ : J → A.carrier) '' {j : J | f j = i}) := rfl
@[simp, grind =] theorem tripos_propObj (A : ImplicativeOCA.{u}) :
    A.tripos.PropObj = A.carrier := rfl
@[simp, grind =] theorem tripos_genericPred (A : ImplicativeOCA.{u}) :
    A.tripos.genericPred = (id : A.carrier → A.carrier) := rfl

/-- Pointwise negation `fun i ↦ A.imp (φ i) ⊥` on `I → A.carrier`. -/
def funNeg (A : ImplicativeOCA.{u}) {I : Type w} (φ : I → A.carrier) : I → A.carrier :=
  fun i ↦ A.imp (φ i) ⊥

/-- Definitional unfolding of `ImplicativeOCA.funNeg`. -/
theorem funNeg_def (A : ImplicativeOCA.{u}) {I : Type w} (φ : I → A.carrier) :
    A.funNeg φ = fun i ↦ A.imp (φ i) ⊥ := rfl

/-- Pointwise evaluation of `ImplicativeOCA.funNeg`. -/
@[simp, grind =]
theorem funNeg_apply (A : ImplicativeOCA.{u}) {I : Type w} (φ : I → A.carrier) (i : I) :
    A.funNeg φ i = A.imp (φ i) ⊥ := rfl

/-- Intuitionistic double-negation introduction `φ ⊢ ¬¬φ` in `A.funHeytingPreorder I`. -/
theorem funEntail_self_neg_neg (A : ImplicativeOCA.{u}) {I : Type w} (φ : I → A.carrier) :
    A.funEntail φ (A.funNeg (A.funNeg φ)) := by
  let H := A.funHeytingPreorder I
  let φ' : H.carrier := φ
  let bot : H.carrier := fun _ ↦ (⊥ : A.carrier)
  change φ' ≤ H.himp (H.himp φ' bot) bot
  rw [← H.meet_le_iff]
  refine le_trans ?_ (HeytingPreorder.meet_himp_le (A := H) φ' bot)
  exact H.le_meet (H.himp φ' bot) φ' _ (H.meet_le_right φ' _) (H.meet_le_left φ' _)

end ImplicativeOCA

namespace KrivineOCA

/-- Realizability tripos $\mathrm{Trip}(\mathcal{K})$ associated with a `KrivineOCA` `K`. -/
noncomputable def tripos (K : KrivineOCA.{u}) : Tripos.{u, u} :=
  K.toImplicativeOCA.tripos

/-- Definitional unfolding of `KrivineOCA.tripos`. -/
theorem tripos_def (K : KrivineOCA.{u}) :
    K.tripos = K.toImplicativeOCA.tripos := rfl

@[simp, grind =] theorem tripos_toIndexedPreorder (K : KrivineOCA.{u}) :
    K.tripos.toIndexedPreorder = K.toFilter.indexedPreorder.{u, u} := rfl
@[grind =] theorem tripos_fiber_carrier (K : KrivineOCA.{u}) (I : Type u) :
    (K.tripos.fiber I).carrier = (I → K.carrier) := rfl
@[simp, grind =] theorem tripos_le_iff (K : KrivineOCA.{u}) {I : Type u}
    {φ ψ : (K.tripos.fiber I).carrier} : φ ≤ ψ ↔ K.toFilter.funEntail φ ψ := Iff.rfl
@[simp, grind =] theorem tripos_meet (K : KrivineOCA.{u}) (I : Type u)
    (φ ψ : (K.tripos.fiber I).carrier) :
    (K.tripos.fiber I).meet φ ψ = fun i ↦ K.toOCA.meet (φ i) (ψ i) := rfl
@[simp, grind =] theorem tripos_top (K : KrivineOCA.{u}) (I : Type u) :
    (K.tripos.fiber I).top = fun _ ↦ K.kComb := rfl
@[simp, grind =] theorem tripos_himp (K : KrivineOCA.{u}) (I : Type u)
    (φ ψ : (K.tripos.fiber I).carrier) :
    (K.tripos.fiber I).himp φ ψ = fun i ↦ K.imp (φ i) (ψ i) := rfl
@[simp, grind =] theorem tripos_reindex_apply (K : KrivineOCA.{u}) {I J : Type u} (f : J → I)
    (φ : (K.tripos.fiber I).carrier) :
    K.tripos.reindex f φ = (φ : I → K.carrier) ∘ f := rfl
@[simp, grind =] theorem tripos_forallQuant_apply (K : KrivineOCA.{u}) {J I : Type u} (f : J → I)
    (ψ : (K.tripos.fiber J).carrier) :
    K.tripos.forallQuant f ψ = fun i ↦ sInf ((ψ : J → K.carrier) '' {j : J | f j = i}) := rfl
@[simp, grind =] theorem tripos_propObj (K : KrivineOCA.{u}) :
    K.tripos.PropObj = K.carrier := rfl
@[simp, grind =] theorem tripos_genericPred (K : KrivineOCA.{u}) :
    K.tripos.genericPred = (id : K.carrier → K.carrier) := rfl

/-- In a `KrivineOCA`, `K.cComb` uniformly realizes `¬¬φ ⊢ φ` for every predicate
`φ : I → K.carrier`. -/
theorem cComb_realizesFunEntail_neg_neg (K : KrivineOCA.{u}) {I : Type w}
    (φ : I → K.carrier) :
    K.toFilter.RealizesFunEntail K.cComb
      (K.toImplicativeOCA.funNeg (K.toImplicativeOCA.funNeg φ)) φ :=
  ⟨K.cComb_mem_toFilter, fun i ↦ (K.cComb_realizesEntail_neg_neg (φ i)).2⟩

/-- Classical double-negation elimination `¬¬φ ⊢ φ` in a `KrivineOCA`. -/
theorem funEntail_neg_neg (K : KrivineOCA.{u}) {I : Type w} (φ : I → K.carrier) :
    K.toImplicativeOCA.funEntail
      (K.toImplicativeOCA.funNeg (K.toImplicativeOCA.funNeg φ)) φ :=
  (K.cComb_realizesFunEntail_neg_neg φ).funEntail

/-- Classical double-negation isomorphism `¬¬φ ≅ φ` in `K.toImplicativeOCA.funHeytingPreorder I`.
-/
theorem preorderIso_neg_neg (K : KrivineOCA.{u}) {I : Type w} (φ : I → K.carrier) :
    PreorderIso (D := (K.toImplicativeOCA.funHeytingPreorder I).carrier)
      (K.toImplicativeOCA.funNeg (K.toImplicativeOCA.funNeg φ)) φ :=
  ⟨K.funEntail_neg_neg φ, K.toImplicativeOCA.funEntail_self_neg_neg φ⟩

end KrivineOCA

end IOCATripos

section NonVacuity

/-- Non-vacuity check on `KrivineOCA.ofCompleteBooleanAlgebra Bool`: the truth predicate
`fun _ : Unit ↦ true` does not entail the falsity predicate `fun _ : Unit ↦ false`. -/
theorem not_bool_krivineOCA_funEntail_true_false :
    ¬ (KrivineOCA.ofCompleteBooleanAlgebra Bool).toImplicativeOCA.funEntail
      (fun _ : Unit ↦ true) (fun _ : Unit ↦ false) := by
  intro h
  obtain ⟨r, hr, hru⟩ :=
    (ImplicativeOCA.funEntail_iff (KrivineOCA.ofCompleteBooleanAlgebra Bool).toImplicativeOCA).mp h
  change r ∈ (KrivineOCA.ofCompleteBooleanAlgebra Bool).filter at hr
  rw [KrivineOCA.ofCompleteBooleanAlgebra_filter, Set.mem_singleton_iff] at hr
  have hle : (KrivineOCA.ofCompleteBooleanAlgebra Bool).app r ⊤ ≤ ⊥ := hru ()
  rw [hr] at hle
  change ((⊤ : Bool) ⊓ ⊤) ≤ ⊥ at hle
  exact Bool.false_ne_true (Bool.eq_true_of_true_le (by simpa using hle))

end NonVacuity

end Papers.arxiv_1410_5034
