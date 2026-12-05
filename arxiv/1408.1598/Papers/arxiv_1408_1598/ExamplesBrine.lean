module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Vagner, David I. Spivak, Eugene Lerman, "Algebras of Open Dynamical Systems on the Operad
of Wiring Diagrams", arXiv:1408.1598, https://arxiv.org/abs/1408.1598. Original paper copyright
(c) 2014 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1408_1598.ExamplesBasic
public import Papers.arxiv_1408_1598.LinearAlgebra

/-!
# Two-Tank Brine Example and Linear-Algebra Discrepancy Counterexamples

Formalizes the running two-tank brine example from `arXiv:1408.1598` under standard Lean axioms:
the tank linear open systems (Eq. (18)), their parallel product (Eq. (19)), the wired outer open
system and its operadic evaluation via `linearAlgebra` (Example 5.7), recovery of the textbook
Boyce–DiPrima ODEs at constant inflows (Examples 1.1 and 4.1, Eq. (9)), the exact `5 × 5`
permutation matrix of `brineWiringDiagram ⟨1⟩`, and compiling real-carrier counterexamples for
three Section 5 statement discrepancies.

## Main declarations

* `Papers.arxiv_1408_1598.linSingleIso`, `Papers.arxiv_1408_1598.linPairIso`,
  `Papers.arxiv_1408_1598.brineStateIso`, `Papers.arxiv_1408_1598.brineInIso`,
  `Papers.arxiv_1408_1598.brineOutIso`, `Papers.arxiv_1408_1598.brineDomIso`,
  `Papers.arxiv_1408_1598.brineCodIso`: canonical coordinate isomorphisms for the two-tank spaces.
* `Papers.arxiv_1408_1598.brinePhiHomCoords`, `Papers.arxiv_1408_1598.brinePhiInvCoords`,
  `Papers.arxiv_1408_1598.actualBrineHomMatrix`, `Papers.arxiv_1408_1598.actualBrineInvMatrix`,
  `Papers.arxiv_1408_1598.brinePhiHomCoords_toMatrix`,
  `Papers.arxiv_1408_1598.brinePhiInvCoords_toMatrix`,
  `Papers.arxiv_1408_1598.brineWiringDiagram_blocks_toMatrix`: exact permutation-matrix and
  block-matrix presentation of `brineWiringDiagram ⟨1⟩`.
* `Papers.arxiv_1408_1598.tank1System`, `Papers.arxiv_1408_1598.tank2System`,
  `Papers.arxiv_1408_1598.tank1Matrix`, `Papers.arxiv_1408_1598.tank2Matrix`,
  `Papers.arxiv_1408_1598.tank1System_toMatrix`, `Papers.arxiv_1408_1598.tank2System_toMatrix`,
  `Papers.arxiv_1408_1598.tank1System_eq`, `Papers.arxiv_1408_1598.tank2System_eq`: individual
  tank linear open systems.
* `Papers.arxiv_1408_1598.brineCombinedRaw`, `Papers.arxiv_1408_1598.brineCombinedMatrix`,
  `Papers.arxiv_1408_1598.brineCombinedRaw_toMatrix`,
  `Papers.arxiv_1408_1598.brineCombinedRaw_eq`: parallel combined two-tank system.
* `Papers.arxiv_1408_1598.brineOuterRaw`, `Papers.arxiv_1408_1598.brineOuterMatrix`,
  `Papers.arxiv_1408_1598.linearAlgebra_eval_brineOperadicWD`,
  `Papers.arxiv_1408_1598.brineOuterRaw_toMatrix`, `Papers.arxiv_1408_1598.brineOuterRaw_eq`,
  `Papers.arxiv_1408_1598.brineOuterRaw_at_naive_inputs`: wired outer system and operadic
  evaluation recovering the Boyce–DiPrima ODEs.
* `Papers.arxiv_1408_1598.erratum_def_rewrite2_dim_mismatch`,
  `Papers.arxiv_1408_1598.printedPhiMatrix`,
  `Papers.arxiv_1408_1598.erratum_eqn_phimatrix_counterexample`,
  `Papers.arxiv_1408_1598.printedBrineOuterMatrix`,
  `Papers.arxiv_1408_1598.erratum_final_matrix_counterexample`: real-carrier counterexamples for
  Formalization Notes 1–3.

## Source correspondence

Corresponds to Examples 1.1, 4.1, and 5.7 and Definition 5.2 of
`main.tex` (`arXiv:1408.1598`):

* Example 1.1, Figure 1, Example 4.1, Eq. (9): `brineOuterRaw_at_naive_inputs`.
* Example 5.7, Eq. (17): `brinePhiHomCoords`, `brinePhiInvCoords`,
  `actualBrineHomMatrix`, `actualBrineInvMatrix`, `brinePhiHomCoords_toMatrix`,
  `brinePhiInvCoords_toMatrix`, `brinePhiHomCoords_apply`, `brineWiringDiagram_blocks_toMatrix`.
* Eq. (18): `tank1System`, `tank2System`, `tank1System_toMatrix`,
  `tank2System_toMatrix`, `tank1System_eq`, `tank2System_eq`.
* Eq. (19): `brineCombinedRaw`, `brineCombinedRaw_toMatrix`, `brineCombinedRaw_eq`.
* Final display matrix of Example 5.7: `brineOuterRaw`,
  `linearAlgebra_eval_brineOperadicWD`, `brineOuterRaw_toMatrix`, `brineOuterRaw_eq`.
* Discrepancy counterexamples: `erratum_def_rewrite2_dim_mismatch`,
  `erratum_eqn_phimatrix_counterexample`, `erratum_final_matrix_counterexample`.

## Formalization notes

Documents three minor printed discrepancies in Section 5 of `arXiv:1408.1598`:
1. In Definition 5.2, the printed off-diagonal block types
   `\overline{\varphi}^{X,Y} : \overline{X^{out}} → \overline{Y^{out}}` and
   `\overline{\varphi}^{Y,X} : \overline{Y^{in}} → \overline{X^{out}}` have mismatched dimensions
   on `brineWiringDiagram ⟨1⟩` (`erratum_def_rewrite2_dim_mismatch`).
2. In Eq. (17), the printed `5 × 5` permutation matrix disagrees with both the inverse and forward
   matrices of `(brineWiringDiagram ⟨1⟩).depProdIso` (`erratum_eqn_phimatrix_counterexample`).
3. In the final `3 × 4` matrix of Example 5.7, the `(3, 2)` entry is printed as `1` instead of
   `1 / 8 = 0.125` (`erratum_final_matrix_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_1408_1598

open CategoryTheory Limits MonoidalCategory BraidedCategory Opposite

/-! ### Coordinate evaluation and product-isomorphism helpers -/

private lemma linEuc_fst_eq (E F : LinEuc) :
    CartesianMonoidalCategory.fst E F = LinEuc.prodFst E F := rfl

private lemma linEuc_snd_eq (E F : LinEuc) :
    CartesianMonoidalCategory.snd E F = LinEuc.prodSnd E F := rfl

private lemma dim_eq_of_iso {E F : LinEuc} (e : E ≅ F) : E.dim = F.dim := by
  let f : E.space ≃ₗ[ℝ] F.space :=
    LinearEquiv.ofLinearMap e.hom.toLinearMap e.inv.toLinearMap
      (by rw [← LinEuc.comp_toLinearMap, e.inv_hom_id, LinEuc.id_toLinearMap])
      (by rw [← LinEuc.comp_toLinearMap, e.hom_inv_id, LinEuc.id_toLinearMap])
  have h := f.finrank_eq
  simpa using h

private def castLinHom {E F : LinEuc} {n m : ℕ} (hE : E = ⟨n⟩) (hF : F = ⟨m⟩) (g : E ⟶ F) :
    (⟨n⟩ : LinEuc) ⟶ ⟨m⟩ :=
  (eqToIso hE).inv ≫ g ≫ (eqToIso hF).hom

private lemma toMatrix_castLinHom {E F : LinEuc} {n m : ℕ} (hE : E = ⟨n⟩) (hF : F = ⟨m⟩)
    (g : E ⟶ F) (i : Fin m) (j : Fin n) :
    LinEuc.toMatrix (castLinHom hE hF g) i j =
      (g.toLinearMap ((EuclideanSpace.equiv (Fin E.dim) ℝ).symm
        (Pi.single (M := fun _ ↦ ℝ) (j.cast (congrArg LinEuc.dim hE.symm)) (1 : ℝ))))
        (i.cast (congrArg LinEuc.dim hF.symm)) := by
  subst hE; subst hF; simpa [castLinHom] using LinEuc.toMatrix_apply g i j

private lemma castLinHom_comp {D E F : LinEuc} {n k m : ℕ}
    (hD : D = ⟨n⟩) (hE : E = ⟨k⟩) (hF : F = ⟨m⟩) (f : D ⟶ E) (g : E ⟶ F) :
    castLinHom hD hE f ≫ castLinHom hE hF g = castLinHom hD hF (f ≫ g) := by
  subst hD; subst hE; subst hF; simp [castLinHom]

private lemma castLinHom_id {E : LinEuc} {n : ℕ} (hE : E = ⟨n⟩) :
    castLinHom hE hE (𝟙 E) = 𝟙 (⟨n⟩ : LinEuc) := by
  subst hE; simp [castLinHom]

private lemma castLinHom_zero {E F : LinEuc} {n m : ℕ} (hE : E = ⟨n⟩) (hF : F = ⟨m⟩) :
    castLinHom hE hF (0 : E ⟶ F) = 0 := by
  subst hE; subst hF; simp [castLinHom]

private lemma depProdMap_comp_π_of_eq {X Y : TypedFinSet LinEuc} (q : X ⟶ Y)
    {a : X.carrier} {b : Y.carrier} (hb : q.toFun a = b) (ht : Y.typing b = X.typing a) :
    TypedFinSet.depProdMap q ≫ Pi.π X.typing a = Pi.π Y.typing b ≫ eqToHom ht := by
  subst hb
  exact TypedFinSet.depProdMap_comp_π q a

private lemma linEuc_comp_smul {D E F : LinEuc} (f : D ⟶ E) (c : ℝ) (g : E ⟶ F) :
    f ≫ (c • g) = c • (f ≫ g) := by
  apply LinEuc.hom_ext; ext x; simp

private lemma linEuc_smul_comp {D E F : LinEuc} (c : ℝ) (f : D ⟶ E) (g : E ⟶ F) :
    (c • f) ≫ g = c • (f ≫ g) := by
  apply LinEuc.hom_ext; ext x; simp

private lemma lt_prod_dim (a : ℕ) (E F : LinEuc) :
    (a < (E.prod F).dim) = (a < E.dim + F.dim) := rfl

private lemma sub_prod_dim (a : ℕ) (E F : LinEuc) :
    a - (E.prod F).dim = a - (E.dim + F.dim) := rfl

private lemma prod_dim_add (E F : LinEuc) (a : ℕ) :
    (E.prod F).dim + a = E.dim + F.dim + a := rfl

private lemma add_prod_dim (a : ℕ) (E F : LinEuc) :
    a + (E.prod F).dim = a + (E.dim + F.dim) := rfl

private lemma prod_dim_eq (E F : LinEuc) (n : ℕ) :
    ((E.prod F).dim = n) = (E.dim + F.dim = n) := rfl

private lemma prodFst_apply_coord (E F : LinEuc) (v : (E.prod F).space) (i : Fin E.dim) :
    ((LinEuc.prodFst E F).toLinearMap v) i =
      v ⟨i.1, by change i.1 < E.dim + F.dim; omega⟩ := by
  change v (finSumFinEquiv (Sum.inl i)) = _
  rw [finSumFinEquiv_apply_left]; rfl

private lemma prodSnd_apply_coord (E F : LinEuc) (v : (E.prod F).space) (j : Fin F.dim) :
    ((LinEuc.prodSnd E F).toLinearMap v) j =
      v ⟨E.dim + j.1, by change E.dim + j.1 < E.dim + F.dim; omega⟩ := by
  change v (finSumFinEquiv (Sum.inr j)) = _
  rw [finSumFinEquiv_apply_right]; rfl

private lemma prodEquiv_fst_apply (E F : LinEuc) (v : (E.prod F).space) (i : Fin E.dim) :
    ((E.prodEquiv F v).1) i = v ⟨i.1, by change i.1 < E.dim + F.dim; omega⟩ := by
  rw [← LinEuc.prodFst_apply]; exact prodFst_apply_coord E F v i

private lemma prodEquiv_snd_apply (E F : LinEuc) (v : (E.prod F).space) (j : Fin F.dim) :
    ((E.prodEquiv F v).2) j = v ⟨E.dim + j.1, by change E.dim + j.1 < E.dim + F.dim; omega⟩ := by
  rw [← LinEuc.prodSnd_apply]; exact prodSnd_apply_coord E F v j

private lemma prodEquiv_symm_apply_coord (E F : LinEuc) (x : E.space) (y : F.space)
    (k : Fin (E.prod F).dim) :
    ((E.prodEquiv F).symm (x, y)) k =
      if h : k.1 < E.dim then x ⟨k.1, h⟩
      else y ⟨k.1 - E.dim, by have hk := k.2; change k.1 < E.dim + F.dim at hk; omega⟩ := by
  split_ifs with h
  · have h1 := prodEquiv_fst_apply E F ((E.prodEquiv F).symm (x, y)) ⟨k.1, h⟩
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  · have hk : k = ⟨E.dim + (k.1 - E.dim), by
        have hk2 := k.2; change k.1 < E.dim + F.dim at hk2; omega⟩ := by ext; dsimp; omega
    have h2 := prodEquiv_snd_apply E F ((E.prodEquiv F).symm (x, y)) ⟨k.1 - E.dim, by
      have hk2 := k.2; change k.1 < E.dim + F.dim at hk2; omega⟩
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    conv_lhs => rw [hk]
    exact h2.symm

private def depProdSumProdIso (A B : TypedFinSet LinEuc) :
    A.depProdObj.prod B.depProdObj ≅ (A.sum B).depProdObj where
  hom := (TypedFinSet.depProdSumIso A B).hom
  inv := (TypedFinSet.depProdSumIso A B).inv
  hom_inv_id := (TypedFinSet.depProdSumIso A B).hom_inv_id
  inv_hom_id := (TypedFinSet.depProdSumIso A B).inv_hom_id

private lemma depProdSumProdIso_hom_π_inl (A B : TypedFinSet LinEuc) (a : A.carrier) :
    (depProdSumProdIso A B).hom ≫ Pi.π (A.sum B).typing (Sum.inl a) =
      LinEuc.prodFst A.depProdObj B.depProdObj ≫ Pi.π A.typing a :=
  TypedFinSet.depProdSumIso_hom_π_inl A B a

private lemma depProdSumProdIso_hom_π_inr (A B : TypedFinSet LinEuc) (b : B.carrier) :
    (depProdSumProdIso A B).hom ≫ Pi.π (A.sum B).typing (Sum.inr b) =
      LinEuc.prodSnd A.depProdObj B.depProdObj ≫ Pi.π B.typing b :=
  TypedFinSet.depProdSumIso_hom_π_inr A B b

@[reassoc] private lemma depProdSumProdIso_inv_fst (A B : TypedFinSet LinEuc) :
    (depProdSumProdIso A B).inv ≫ LinEuc.prodFst A.depProdObj B.depProdObj =
      TypedFinSet.depProdMap (TypedFinSet.inl A B) :=
  TypedFinSet.depProdSumIso_inv_fst A B

@[reassoc] private lemma depProdSumProdIso_inv_snd (A B : TypedFinSet LinEuc) :
    (depProdSumProdIso A B).inv ≫ LinEuc.prodSnd A.depProdObj B.depProdObj =
      TypedFinSet.depProdMap (TypedFinSet.inr A B) :=
  TypedFinSet.depProdSumIso_inv_snd A B

private def prodIso {A B E F : LinEuc} (e₁ : A ≅ E) (e₂ : B ≅ F) :
    A.prod B ≅ E.prod F where
  hom := LinEuc.prodMap e₁.hom e₂.hom
  inv := LinEuc.prodMap e₁.inv e₂.inv
  hom_inv_id := by rw [LinEuc.prodMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, LinEuc.prodMap_id]
  inv_hom_id := by rw [LinEuc.prodMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, LinEuc.prodMap_id]

private lemma prodIso_hom {A B E F : LinEuc} (e₁ : A ≅ E) (e₂ : B ≅ F) :
    (prodIso e₁ e₂).hom = LinEuc.prodMap e₁.hom e₂.hom := rfl

private lemma prodIso_inv {A B E F : LinEuc} (e₁ : A ≅ E) (e₂ : B ≅ F) :
    (prodIso e₁ e₂).inv = LinEuc.prodMap e₁.inv e₂.inv := rfl

private def sumCoordIso {A B : TypedFinSet LinEuc} {E F : LinEuc}
    (e₁ : A.depProdObj ≅ E) (e₂ : B.depProdObj ≅ F) :
    (A.sum B).depProdObj ≅ E.prod F where
  hom := (depProdSumProdIso A B).inv ≫ LinEuc.prodMap e₁.hom e₂.hom
  inv := LinEuc.prodMap e₁.inv e₂.inv ≫ (depProdSumProdIso A B).hom
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (LinEuc.prodMap _ _), LinEuc.prodMap_comp,
      e₁.hom_inv_id, e₂.hom_inv_id, LinEuc.prodMap_id, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, LinEuc.prodMap_comp,
      e₁.inv_hom_id, e₂.inv_hom_id, LinEuc.prodMap_id]

private lemma sumCoordIso_hom {A B : TypedFinSet LinEuc} {E F : LinEuc}
    (e₁ : A.depProdObj ≅ E) (e₂ : B.depProdObj ≅ F) :
    (sumCoordIso e₁ e₂).hom = (depProdSumProdIso A B).inv ≫ LinEuc.prodMap e₁.hom e₂.hom := rfl

private lemma sumCoordIso_inv {A B : TypedFinSet LinEuc} {E F : LinEuc}
    (e₁ : A.depProdObj ≅ E) (e₂ : B.depProdObj ≅ F) :
    (sumCoordIso e₁ e₂).inv = LinEuc.prodMap e₁.inv e₂.inv ≫ (depProdSumProdIso A B).hom := rfl

private lemma conj_toProdHom {X : WiringBox LinEuc} (sys : RawLinOpenSystem X)
    {ES EI EO : LinEuc} (eS : sys.stateSpace ≅ ES) (eIn : X.input.depProdObj ≅ EI)
    (eOut : X.output.depProdObj ≅ EO) :
    (prodIso eS eIn).inv ≫ sys.toProdHom ≫ (prodIso eS eOut).hom =
      LinEuc.blockHom (eS.inv ≫ sys.dynMM ≫ eS.hom) (eIn.inv ≫ sys.dynMU ≫ eS.hom)
        (eS.inv ≫ sys.readout ≫ eOut.hom) 0 := by
  rw [RawLinOpenSystem.toProdHom_eq_blockHom, prodIso_inv, prodIso_hom,
    ← LinEuc.blockHom_prodMap, ← LinEuc.blockHom_prodMap]
  simp only [LinEuc.blockHom_comp, comp_zero, zero_comp, add_zero, zero_add]

private lemma conj_rawLinMap_toProdHom {X Y : WiringBox LinEuc} (Φ : X ⟶ Y)
    (sys : RawLinOpenSystem X) {ES EI EO : LinEuc}
    (eS : sys.stateSpace ≅ ES) (eIn : Y.input.depProdObj ≅ EI)
    (eOut : Y.output.depProdObj ≅ EO) :
    (prodIso eS eIn).inv ≫ (rawLinMap Φ sys).toProdHom ≫ (prodIso eS eOut).hom =
      LinEuc.blockHom
        (eS.inv ≫ (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM) ≫ eS.hom)
        (eIn.inv ≫ (linPhiXY Φ ≫ sys.dynMU) ≫ eS.hom)
        (eS.inv ≫ (sys.readout ≫ linPhiYX Φ) ≫ eOut.hom) 0 := by
  let f : sys.stateSpace.prod Y.input.depProdObj ⟶ sys.stateSpace.prod Y.output.depProdObj :=
    (rawLinMap Φ sys).toProdHom
  have hbh : f = LinEuc.blockHom (sys.readout ≫ linPhiXX Φ ≫ sys.dynMU + sys.dynMM)
      (linPhiXY Φ ≫ sys.dynMU) (sys.readout ≫ linPhiYX Φ) 0 :=
    rawLinMap_toProdHom_blockHom Φ sys
  change (prodIso eS eIn).inv ≫ f ≫ (prodIso eS eOut).hom = _
  rw [hbh, prodIso_inv, prodIso_hom, ← LinEuc.blockHom_prodMap, ← LinEuc.blockHom_prodMap]
  simp only [LinEuc.blockHom_comp, comp_zero, zero_comp, add_zero, zero_add]

/-! ### Canonical coordinate isomorphisms for the two-tank spaces -/

/-- Canonical 2-dimensional product carrier `ℝ¹ × ℝ¹` in `LinEuc`. -/
abbrev linR2 : LinEuc := (⟨1⟩ : LinEuc).prod ⟨1⟩

/-- Canonical 3-dimensional product carrier `ℝ¹ × (ℝ¹ × ℝ¹)` in `LinEuc`. -/
abbrev linR3 : LinEuc := (⟨1⟩ : LinEuc).prod linR2

/-- Canonical 4-dimensional product carrier `(ℝ¹ × ℝ¹) × (ℝ¹ × ℝ¹)` in `LinEuc`. -/
abbrev linR4 : LinEuc := linR2.prod linR2

private lemma linR2_eq : linR2 = ⟨2⟩ := rfl
private lemma linR3_eq : linR3 = ⟨3⟩ := rfl
private lemma linR4_eq : linR4 = ⟨4⟩ := rfl
private lemma linR3_prod_linR2_eq : linR3.prod linR2 = ⟨5⟩ := rfl
private lemma linR4_prod_one_eq : linR4.prod ⟨1⟩ = ⟨5⟩ := rfl
private lemma linR2_prod_linR4_eq : linR2.prod linR4 = ⟨6⟩ := rfl
private lemma linR2_prod_linR3_eq : linR2.prod linR3 = ⟨5⟩ := rfl
private lemma linR2_prod_one_eq : linR2.prod ⟨1⟩ = ⟨3⟩ := rfl

/-- Canonical isomorphism identifying `(singlePort ⟨1⟩).depProdObj` with `⟨1⟩` (`ℝ¹`). -/
def linSingleIso : (singlePort (⟨1⟩ : LinEuc)).depProdObj ≅ ⟨1⟩ where
  hom := Pi.π (singlePort (⟨1⟩ : LinEuc)).typing PUnit.unit
  inv := Pi.lift fun _ ↦ 𝟙 (⟨1⟩ : LinEuc)
  hom_inv_id := by
    apply Limits.Pi.hom_ext
    intro u; cases u; simp
  inv_hom_id := by simp

@[simp] lemma linSingleIso_hom :
    linSingleIso.hom = Pi.π (singlePort (⟨1⟩ : LinEuc)).typing PUnit.unit := by rfl

@[reassoc (attr := simp)] lemma linSingleIso_inv_comp_π (u : PUnit) :
    linSingleIso.inv ≫ Pi.π (singlePort (⟨1⟩ : LinEuc)).typing u = 𝟙 (⟨1⟩ : LinEuc) := by
  cases u; exact Pi.lift_comp_π _ PUnit.unit

/-- Canonical isomorphism identifying `(pairPort ⟨1⟩ ⟨1⟩).depProdObj` with `linR2` (`ℝ²`),
preserving port order `(0, 1)`. -/
def linPairIso : (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≅ linR2 where
  hom := LinEuc.prodLift
    (Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (0 : Fin 2) : _ ⟶ (⟨1⟩ : LinEuc))
    (Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (1 : Fin 2) : _ ⟶ (⟨1⟩ : LinEuc))
  inv := Pi.lift fun
    | ⟨0, _⟩ => LinEuc.prodFst ⟨1⟩ ⟨1⟩
    | ⟨1, _⟩ => LinEuc.prodSnd ⟨1⟩ ⟨1⟩
  hom_inv_id := by
    apply Limits.Pi.hom_ext
    intro i; fin_cases i
    · change LinEuc.prodLift _ _ ≫ Pi.lift _ ≫ Pi.π _ (0 : Fin 2) = _
      rw [Pi.lift_comp_π, LinEuc.prodLift_fst, Category.id_comp]; rfl
    · change LinEuc.prodLift _ _ ≫ Pi.lift _ ≫ Pi.π _ (1 : Fin 2) = _
      rw [Pi.lift_comp_π, LinEuc.prodLift_snd, Category.id_comp]; rfl
  inv_hom_id := by
    apply LinEuc.prod_hom_ext
    · rw [Category.assoc, LinEuc.prodLift_fst, Pi.lift_comp_π, Category.id_comp]
    · rw [Category.assoc, LinEuc.prodLift_snd, Pi.lift_comp_π, Category.id_comp]

@[reassoc (attr := simp)] lemma linPairIso_hom_comp_fst :
    linPairIso.hom ≫ LinEuc.prodFst ⟨1⟩ ⟨1⟩ =
      Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (0 : Fin 2) := by
  exact LinEuc.prodLift_fst _ _

@[reassoc (attr := simp)] lemma linPairIso_hom_comp_snd :
    linPairIso.hom ≫ LinEuc.prodSnd ⟨1⟩ ⟨1⟩ =
      Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (1 : Fin 2) := by
  exact LinEuc.prodLift_snd _ _

@[reassoc (attr := simp)] lemma linPairIso_inv_comp_π_zero :
    linPairIso.inv ≫ Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (0 : Fin 2) =
      LinEuc.prodFst ⟨1⟩ ⟨1⟩ := by
  exact Pi.lift_comp_π _ (0 : Fin 2)

@[reassoc (attr := simp)] lemma linPairIso_inv_comp_π_one :
    linPairIso.inv ≫ Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (1 : Fin 2) =
      LinEuc.prodSnd ⟨1⟩ ⟨1⟩ := by
  exact Pi.lift_comp_π _ (1 : Fin 2)

/-- Canonical coordinate isomorphism `((singlePort ⟨1⟩).sum (singlePort ⟨1⟩)).depProdObj ≅ linR2`
with coordinate order `[Q₁, Q₂]`. -/
def brineStateIso :
    ((singlePort (⟨1⟩ : LinEuc)).sum (singlePort ⟨1⟩)).depProdObj ≅ linR2 :=
  sumCoordIso linSingleIso linSingleIso

/-- Canonical coordinate isomorphism `(brineBox1 ⟨1⟩ ⊗ brineBox2 ⟨1⟩).input.depProdObj ≅ linR4`
with coordinate order `[X₁a^in, X₁b^in, X₂a^in, X₂b^in]`. -/
def brineInIso :
    (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.depProdObj ≅ linR4 :=
  sumCoordIso linPairIso linPairIso

/-- Canonical coordinate isomorphism `(brineBox1 ⟨1⟩ ⊗ brineBox2 ⟨1⟩).output.depProdObj ≅ linR3`
with coordinate order `[X₁a^out, X₂a^out, X₂b^out]`. -/
def brineOutIso :
    (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.depProdObj ≅ linR3 :=
  sumCoordIso linSingleIso linPairIso

/-- Canonical coordinate isomorphism for the domain of `(brineWiringDiagram ⟨1⟩).depProdIso`,
with coordinate order `[X₁a^out, X₂a^out, X₂b^out, Y_a^in, Y_b^in]`. -/
def brineDomIso :
    ((brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.depProdObj).prod
        (brineBoxY (⟨1⟩ : LinEuc)).input.depProdObj ≅ linR3.prod linR2 :=
  prodIso brineOutIso linPairIso

/-- Canonical coordinate isomorphism for the codomain of `(brineWiringDiagram ⟨1⟩).depProdIso`,
with coordinate order `[X₁a^in, X₁b^in, X₂a^in, X₂b^in, Y_a^out]`. -/
def brineCodIso :
    ((brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.depProdObj).prod
        (brineBoxY (⟨1⟩ : LinEuc)).output.depProdObj ≅ linR4.prod ⟨1⟩ :=
  prodIso brineInIso linSingleIso

/-! ### Exact `5 × 5` permutation matrix and blocks of `brineWiringDiagram ⟨1⟩` -/

/-- Forward dependent-product isomorphism `(brineWiringDiagram ⟨1⟩).depProdIso.hom` in standard
coordinates `ℝ⁵ ⟶ ℝ⁵` from `[X₁a^out, X₂a^out, X₂b^out, Y_a^in, Y_b^in]` to
`[X₁a^in, X₁b^in, X₂a^in, X₂b^in, Y_a^out]`. -/
def brinePhiHomCoords : (⟨5⟩ : LinEuc) ⟶ ⟨5⟩ :=
  castLinHom linR3_prod_linR2_eq linR4_prod_one_eq
    (brineDomIso.inv ≫ (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIso.hom ≫ brineCodIso.hom)

/-- Inverse dependent-product isomorphism `(brineWiringDiagram ⟨1⟩).depProdIso.inv` in standard
coordinates `ℝ⁵ ⟶ ℝ⁵` from `[X₁a^in, X₁b^in, X₂a^in, X₂b^in, Y_a^out]` to
`[X₁a^out, X₂a^out, X₂b^out, Y_a^in, Y_b^in]`. -/
def brinePhiInvCoords : (⟨5⟩ : LinEuc) ⟶ ⟨5⟩ :=
  castLinHom linR4_prod_one_eq linR3_prod_linR2_eq
    (brineCodIso.inv ≫ (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIso.inv ≫ brineDomIso.hom)

/-- True `5 × 5` permutation matrix of `brinePhiHomCoords`, sending
`[X₁a^out, X₂a^out, X₂b^out, Y_a^in, Y_b^in]` to `[X₁a^in, X₁b^in, X₂a^in, X₂b^in, Y_a^out]`. -/
def actualBrineHomMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 0, 1;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     1, 0, 0, 0, 0;
     0, 1, 0, 0, 0]

/-- True `5 × 5` permutation matrix of `brinePhiInvCoords`, sending
`[X₁a^in, X₁b^in, X₂a^in, X₂b^in, Y_a^out]` to `[X₁a^out, X₂a^out, X₂b^out, Y_a^in, Y_b^in]`. -/
def actualBrineInvMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 1, 0;
     0, 0, 0, 0, 1;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     1, 0, 0, 0, 0]

/-- `actualBrineInvMatrix` is the transpose of `actualBrineHomMatrix`. -/
theorem actualBrineInvMatrix_eq_transpose :
    actualBrineInvMatrix = actualBrineHomMatrix.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualBrineInvMatrix, actualBrineHomMatrix]

private def brinePhiXXProd : linR3 ⟶ linR4 :=
  brineOutIso.inv ≫ linPhiXX (brineWiringDiagram (⟨1⟩ : LinEuc)) ≫ brineInIso.hom

private def brinePhiXYProd : linR2 ⟶ linR4 :=
  linPairIso.inv ≫ linPhiXY (brineWiringDiagram (⟨1⟩ : LinEuc)) ≫ brineInIso.hom

private def brinePhiYXProd : linR3 ⟶ ⟨1⟩ :=
  brineOutIso.inv ≫ linPhiYX (brineWiringDiagram (⟨1⟩ : LinEuc)) ≫ linSingleIso.hom

private def brinePhiYYProd : linR2 ⟶ ⟨1⟩ :=
  linPairIso.inv ≫ linPhiYY (brineWiringDiagram (⟨1⟩ : LinEuc)) ≫ linSingleIso.hom

/-- The `(1,1)` block `linPhiXX` of `brineWiringDiagram ⟨1⟩` in standard coordinates (`ℝ³ ⟶ ℝ⁴`). -/
def brinePhiXXCoords : (⟨3⟩ : LinEuc) ⟶ ⟨4⟩ :=
  castLinHom linR3_eq linR4_eq brinePhiXXProd

/-- The `(1,2)` block `linPhiXY` of `brineWiringDiagram ⟨1⟩` in standard coordinates (`ℝ² ⟶ ℝ⁴`). -/
def brinePhiXYCoords : (⟨2⟩ : LinEuc) ⟶ ⟨4⟩ :=
  castLinHom linR2_eq linR4_eq brinePhiXYProd

/-- The `(2,1)` block `linPhiYX` of `brineWiringDiagram ⟨1⟩` in standard coordinates (`ℝ³ ⟶ ℝ¹`). -/
def brinePhiYXCoords : (⟨3⟩ : LinEuc) ⟶ ⟨1⟩ :=
  castLinHom linR3_eq (rfl : (⟨1⟩ : LinEuc) = ⟨1⟩) brinePhiYXProd

/-- The `(2,2)` block `linPhiYY` of `brineWiringDiagram ⟨1⟩` in standard coordinates (`ℝ² ⟶ ℝ¹`). -/
def brinePhiYYCoords : (⟨2⟩ : LinEuc) ⟶ ⟨1⟩ :=
  castLinHom linR2_eq (rfl : (⟨1⟩ : LinEuc) = ⟨1⟩) brinePhiYYProd

private lemma brineOutIso_inv_π_1a :
    brineOutIso.inv ≫ Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.typing
        (Sum.inl PUnit.unit) =
      LinEuc.prodFst ⟨1⟩ linR2 := by
  change (LinEuc.prodMap linSingleIso.inv linPairIso.inv ≫
      (depProdSumProdIso (singlePort (⟨1⟩ : LinEuc)) (pairPort ⟨1⟩ ⟨1⟩)).hom) ≫
    Pi.π ((singlePort (⟨1⟩ : LinEuc)).sum (pairPort ⟨1⟩ ⟨1⟩)).typing (Sum.inl PUnit.unit) = _
  rw [Category.assoc, depProdSumProdIso_hom_π_inl, LinEuc.prodMap_fst_assoc,
    linSingleIso_inv_comp_π, Category.comp_id]

private lemma brineOutIso_inv_π_2a :
    brineOutIso.inv ≫ Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.typing
        (Sum.inr (0 : Fin 2)) =
      LinEuc.prodSnd ⟨1⟩ linR2 ≫ LinEuc.prodFst ⟨1⟩ ⟨1⟩ := by
  change (LinEuc.prodMap linSingleIso.inv linPairIso.inv ≫
      (depProdSumProdIso (singlePort (⟨1⟩ : LinEuc)) (pairPort ⟨1⟩ ⟨1⟩)).hom) ≫
    Pi.π ((singlePort (⟨1⟩ : LinEuc)).sum (pairPort ⟨1⟩ ⟨1⟩)).typing (Sum.inr (0 : Fin 2)) = _
  rw [Category.assoc, depProdSumProdIso_hom_π_inr, LinEuc.prodMap_snd_assoc,
    linPairIso_inv_comp_π_zero]

private lemma brineOutIso_inv_π_2b :
    brineOutIso.inv ≫ Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.typing
        (Sum.inr (1 : Fin 2)) =
      LinEuc.prodSnd ⟨1⟩ linR2 ≫ LinEuc.prodSnd ⟨1⟩ ⟨1⟩ := by
  change (LinEuc.prodMap linSingleIso.inv linPairIso.inv ≫
      (depProdSumProdIso (singlePort (⟨1⟩ : LinEuc)) (pairPort ⟨1⟩ ⟨1⟩)).hom) ≫
    Pi.π ((singlePort (⟨1⟩ : LinEuc)).sum (pairPort ⟨1⟩ ⟨1⟩)).typing (Sum.inr (1 : Fin 2)) = _
  rw [Category.assoc, depProdSumProdIso_hom_π_inr, LinEuc.prodMap_snd_assoc,
    linPairIso_inv_comp_π_one]

private lemma brineInIso_hom_fst_fst :
    brineInIso.hom ≫ LinEuc.prodFst linR2 linR2 ≫ LinEuc.prodFst ⟨1⟩ ⟨1⟩ =
      Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.typing (Sum.inl (0 : Fin 2)) := by
  rw [brineInIso, sumCoordIso_hom, Category.assoc, LinEuc.prodMap_fst_assoc,
    linPairIso_hom_comp_fst, depProdSumProdIso_inv_fst_assoc, TypedFinSet.depProdMap_inl_comp_π]
  rfl

private lemma brineInIso_hom_fst_snd :
    brineInIso.hom ≫ LinEuc.prodFst linR2 linR2 ≫ LinEuc.prodSnd ⟨1⟩ ⟨1⟩ =
      Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.typing (Sum.inl (1 : Fin 2)) := by
  rw [brineInIso, sumCoordIso_hom, Category.assoc, LinEuc.prodMap_fst_assoc,
    linPairIso_hom_comp_snd, depProdSumProdIso_inv_fst_assoc, TypedFinSet.depProdMap_inl_comp_π]
  rfl

private lemma brineInIso_hom_snd_fst :
    brineInIso.hom ≫ LinEuc.prodSnd linR2 linR2 ≫ LinEuc.prodFst ⟨1⟩ ⟨1⟩ =
      Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.typing (Sum.inr (0 : Fin 2)) := by
  rw [brineInIso, sumCoordIso_hom, Category.assoc, LinEuc.prodMap_snd_assoc,
    linPairIso_hom_comp_fst, depProdSumProdIso_inv_snd_assoc, TypedFinSet.depProdMap_inr_comp_π]
  rfl

private lemma brineInIso_hom_snd_snd :
    brineInIso.hom ≫ LinEuc.prodSnd linR2 linR2 ≫ LinEuc.prodSnd ⟨1⟩ ⟨1⟩ =
      Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.typing (Sum.inr (1 : Fin 2)) := by
  rw [brineInIso, sumCoordIso_hom, Category.assoc, LinEuc.prodMap_snd_assoc,
    linPairIso_hom_comp_snd, depProdSumProdIso_inv_snd_assoc, TypedFinSet.depProdMap_inr_comp_π]
  rfl

private lemma brineDepProdIn_comp_π_1a :
    (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIn ≫
        Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.typing (Sum.inl (0 : Fin 2)) =
      LinEuc.prodSnd _ _ ≫ Pi.π (brineBoxY (⟨1⟩ : LinEuc)).input.typing (1 : Fin 2) := by
  change (TypedFinSet.depProdSumIso _ _).hom ≫
    TypedFinSet.depProdMap (brineWiringDiagram (⟨1⟩ : LinEuc)).inMap ≫ Pi.π _ (Sum.inl 0) = _
  rw [depProdMap_comp_π_of_eq _ (brineWiringDiagram_inMap_1a _) rfl, eqToHom_refl,
    Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inr, linEuc_snd_eq]

private lemma brineDepProdIn_comp_π_1b :
    (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIn ≫
        Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.typing (Sum.inl (1 : Fin 2)) =
      LinEuc.prodFst _ _ ≫
        Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.typing (Sum.inr (1 : Fin 2)) := by
  change (TypedFinSet.depProdSumIso _ _).hom ≫
    TypedFinSet.depProdMap (brineWiringDiagram (⟨1⟩ : LinEuc)).inMap ≫ Pi.π _ (Sum.inl 1) = _
  rw [depProdMap_comp_π_of_eq _ (brineWiringDiagram_inMap_1b _) rfl, eqToHom_refl,
    Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inl, linEuc_fst_eq]

private lemma brineDepProdIn_comp_π_2a :
    (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIn ≫
        Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.typing (Sum.inr (0 : Fin 2)) =
      LinEuc.prodSnd _ _ ≫ Pi.π (brineBoxY (⟨1⟩ : LinEuc)).input.typing (0 : Fin 2) := by
  change (TypedFinSet.depProdSumIso _ _).hom ≫
    TypedFinSet.depProdMap (brineWiringDiagram (⟨1⟩ : LinEuc)).inMap ≫ Pi.π _ (Sum.inr 0) = _
  rw [depProdMap_comp_π_of_eq _ (brineWiringDiagram_inMap_2a _) rfl, eqToHom_refl,
    Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inr, linEuc_snd_eq]

private lemma brineDepProdIn_comp_π_2b :
    (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIn ≫
        Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.typing (Sum.inr (1 : Fin 2)) =
      LinEuc.prodFst _ _ ≫
        Pi.π (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.typing (Sum.inl PUnit.unit) := by
  change (TypedFinSet.depProdSumIso _ _).hom ≫
    TypedFinSet.depProdMap (brineWiringDiagram (⟨1⟩ : LinEuc)).inMap ≫ Pi.π _ (Sum.inr 1) = _
  rw [depProdMap_comp_π_of_eq _ (brineWiringDiagram_inMap_2b _) rfl, eqToHom_refl,
    Category.comp_id, TypedFinSet.depProdSumIso_hom_π_inl, linEuc_fst_eq]

private lemma brinePhiXXProd_eq :
    brinePhiXXProd =
      LinEuc.prodLift
        (LinEuc.prodLift 0 (LinEuc.prodSnd ⟨1⟩ linR2 ≫ LinEuc.prodSnd ⟨1⟩ ⟨1⟩))
        (LinEuc.prodLift 0 (LinEuc.prodFst ⟨1⟩ linR2)) := by
  apply LinEuc.prod_hom_ext <;> apply LinEuc.prod_hom_ext
  · dsimp only [brinePhiXXProd]
    rw [linPhiXX_def]; simp only [Category.assoc]
    rw [brineInIso_hom_fst_fst, brineDepProdIn_comp_π_1a, LinEuc.prodInl_snd_assoc, zero_comp,
      comp_zero, ← Category.assoc, LinEuc.prodLift_fst, LinEuc.prodLift_fst]
  · dsimp only [brinePhiXXProd]
    rw [linPhiXX_def]; simp only [Category.assoc]
    rw [brineInIso_hom_fst_snd, brineDepProdIn_comp_π_1b, LinEuc.prodInl_fst_assoc,
      brineOutIso_inv_π_2b, ← Category.assoc, LinEuc.prodLift_fst, LinEuc.prodLift_snd]
  · dsimp only [brinePhiXXProd]
    rw [linPhiXX_def]; simp only [Category.assoc]
    rw [brineInIso_hom_snd_fst, brineDepProdIn_comp_π_2a, LinEuc.prodInl_snd_assoc, zero_comp,
      comp_zero, ← Category.assoc, LinEuc.prodLift_snd, LinEuc.prodLift_fst]
  · dsimp only [brinePhiXXProd]
    rw [linPhiXX_def]; simp only [Category.assoc]
    rw [brineInIso_hom_snd_snd, brineDepProdIn_comp_π_2b, LinEuc.prodInl_fst_assoc,
      brineOutIso_inv_π_1a, ← Category.assoc, LinEuc.prodLift_snd, LinEuc.prodLift_snd]

private lemma brinePhiXYProd_eq :
    brinePhiXYProd =
      LinEuc.prodLift
        (LinEuc.prodLift (LinEuc.prodSnd ⟨1⟩ ⟨1⟩) 0)
        (LinEuc.prodLift (LinEuc.prodFst ⟨1⟩ ⟨1⟩) 0) := by
  apply LinEuc.prod_hom_ext <;> apply LinEuc.prod_hom_ext
  · dsimp only [brinePhiXYProd]
    rw [linPhiXY_def]; simp only [Category.assoc]
    rw [brineInIso_hom_fst_fst, brineDepProdIn_comp_π_1a, LinEuc.prodInr_snd_assoc,
      linPairIso_inv_comp_π_one, ← Category.assoc, LinEuc.prodLift_fst, LinEuc.prodLift_fst]
  · dsimp only [brinePhiXYProd]
    rw [linPhiXY_def]; simp only [Category.assoc]
    rw [brineInIso_hom_fst_snd, brineDepProdIn_comp_π_1b, LinEuc.prodInr_fst_assoc, zero_comp,
      comp_zero, ← Category.assoc, LinEuc.prodLift_fst, LinEuc.prodLift_snd]
  · dsimp only [brinePhiXYProd]
    rw [linPhiXY_def]; simp only [Category.assoc]
    rw [brineInIso_hom_snd_fst, brineDepProdIn_comp_π_2a, LinEuc.prodInr_snd_assoc,
      linPairIso_inv_comp_π_zero, ← Category.assoc, LinEuc.prodLift_snd, LinEuc.prodLift_fst]
  · dsimp only [brinePhiXYProd]
    rw [linPhiXY_def]; simp only [Category.assoc]
    rw [brineInIso_hom_snd_snd, brineDepProdIn_comp_π_2b, LinEuc.prodInr_fst_assoc, zero_comp,
      comp_zero, ← Category.assoc, LinEuc.prodLift_snd, LinEuc.prodLift_snd]

private lemma brinePhiYXProd_eq :
    brinePhiYXProd = LinEuc.prodSnd ⟨1⟩ linR2 ≫ LinEuc.prodFst ⟨1⟩ ⟨1⟩ := by
  dsimp only [brinePhiYXProd]
  rw [linPhiYX_def, linSingleIso_hom]
  change brineOutIso.inv ≫
    TypedFinSet.depProdMap (brineWiringDiagram (⟨1⟩ : LinEuc)).outMap ≫ Pi.π _ PUnit.unit = _
  rw [depProdMap_comp_π_of_eq _ (brineWiringDiagram_outMap_a _) rfl, eqToHom_refl,
    Category.comp_id, brineOutIso_inv_π_2a]

private lemma brinePhiHomProd_eq_blockHom :
    brineDomIso.inv ≫ (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIso.hom ≫ brineCodIso.hom =
      LinEuc.blockHom brinePhiXXProd brinePhiXYProd brinePhiYXProd 0 := by
  dsimp only [brineDomIso, brineCodIso]
  rw [depProdIso_hom_eq_blockHom, prodIso_inv, prodIso_hom,
    ← LinEuc.blockHom_prodMap, ← LinEuc.blockHom_prodMap]
  simp only [LinEuc.blockHom_comp, comp_zero, zero_comp, add_zero, zero_add]
  rfl

/-- Explicit matrices of the four blocks `linPhiXX`, `linPhiXY`, `linPhiYX`, `linPhiYY` of
`brineWiringDiagram ⟨1⟩` in standard coordinates. -/
theorem brineWiringDiagram_blocks_toMatrix :
    LinEuc.toMatrix brinePhiXXCoords =
      !![0, 0, 0;
         0, 0, 1;
         0, 0, 0;
         1, 0, 0] ∧
    LinEuc.toMatrix brinePhiXYCoords =
      !![0, 1;
         0, 0;
         1, 0;
         0, 0] ∧
    LinEuc.toMatrix brinePhiYXCoords = !![0, 1, 0] ∧
    LinEuc.toMatrix brinePhiYYCoords = !![0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [brinePhiXXCoords, toMatrix_castLinHom, brinePhiXXProd_eq]
    fin_cases i <;> fin_cases j <;>
      simp [prodEquiv_fst_apply, prodEquiv_snd_apply, prodEquiv_symm_apply_coord,
        lt_prod_dim, sub_prod_dim, Fin.ext_iff]
  · ext i j
    rw [brinePhiXYCoords, toMatrix_castLinHom, brinePhiXYProd_eq]
    fin_cases i <;> fin_cases j <;>
      simp [prodEquiv_fst_apply, prodEquiv_snd_apply, prodEquiv_symm_apply_coord,
        lt_prod_dim, sub_prod_dim, Fin.ext_iff]
  · ext i j
    rw [brinePhiYXCoords, toMatrix_castLinHom, brinePhiYXProd_eq]
    fin_cases i; fin_cases j <;>
      simp [prodEquiv_fst_apply, prodEquiv_snd_apply, Fin.ext_iff]
  · ext i j
    have h0 : brinePhiYYProd = 0 := by simp [brinePhiYYProd]
    rw [brinePhiYYCoords, h0, castLinHom_zero, LinEuc.toMatrix_zero]
    fin_cases i; fin_cases j <;> simp

/-- The forward coordinate isomorphism `brinePhiHomCoords` has matrix `actualBrineHomMatrix`. -/
theorem brinePhiHomCoords_toMatrix :
    LinEuc.toMatrix brinePhiHomCoords = actualBrineHomMatrix := by
  ext i j
  rw [brinePhiHomCoords, toMatrix_castLinHom, brinePhiHomProd_eq_blockHom,
    brinePhiXXProd_eq, brinePhiXYProd_eq, brinePhiYXProd_eq, LinEuc.blockHom_def]
  fin_cases i <;> fin_cases j <;>
    simp [actualBrineHomMatrix, prodEquiv_fst_apply, prodEquiv_snd_apply,
      prodEquiv_symm_apply_coord, lt_prod_dim, sub_prod_dim, prod_dim_add, add_prod_dim,
      prod_dim_eq, Fin.ext_iff]

/-- The inverse coordinate isomorphism `brinePhiInvCoords` has matrix `actualBrineInvMatrix`. -/
theorem brinePhiInvCoords_toMatrix :
    LinEuc.toMatrix brinePhiInvCoords = actualBrineInvMatrix := by
  have hcomp : brinePhiInvCoords ≫ brinePhiHomCoords = 𝟙 (⟨5⟩ : LinEuc) := by
    rw [brinePhiInvCoords, brinePhiHomCoords, castLinHom_comp]
    have hid :
        (brineCodIso.inv ≫ (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIso.inv ≫ brineDomIso.hom) ≫
          (brineDomIso.inv ≫ (brineWiringDiagram (⟨1⟩ : LinEuc)).depProdIso.hom ≫ brineCodIso.hom) =
          𝟙 (linR4.prod ⟨1⟩) := by
      simp
    rw [hid, castLinHom_id]
  have hmul : actualBrineHomMatrix * LinEuc.toMatrix brinePhiInvCoords = 1 := by
    rw [← brinePhiHomCoords_toMatrix, ← LinEuc.toMatrix_comp, hcomp, LinEuc.toMatrix_id]
  have hleft : actualBrineInvMatrix * actualBrineHomMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [actualBrineInvMatrix, actualBrineHomMatrix, Matrix.mul_apply, Fin.sum_univ_five]
  calc LinEuc.toMatrix brinePhiInvCoords
      = (1 : Matrix (Fin 5) (Fin 5) ℝ) * LinEuc.toMatrix brinePhiInvCoords :=
          (Matrix.one_mul _).symm
    _ = (actualBrineInvMatrix * actualBrineHomMatrix) * LinEuc.toMatrix brinePhiInvCoords := by
        rw [hleft]
    _ = actualBrineInvMatrix * (actualBrineHomMatrix * LinEuc.toMatrix brinePhiInvCoords) :=
        Matrix.mul_assoc _ _ _
    _ = actualBrineInvMatrix := by rw [hmul, Matrix.mul_one]

/-- Coordinate action of `brinePhiHomCoords` matching the explicit wiring table:
`(X₁a^out, X₂a^out, X₂b^out, Y_a^in, Y_b^in) ↦ (Y_b^in, X₂b^out, Y_a^in, X₁a^out, X₂a^out)`. -/
theorem brinePhiHomCoords_apply (x1a x2a x2b ya yb : ℝ) :
    let v : (⟨5⟩ : LinEuc).space :=
      (EuclideanSpace.equiv (Fin 5) ℝ).symm ![x1a, x2a, x2b, ya, yb]
    (brinePhiHomCoords.toLinearMap v) 0 = yb ∧
    (brinePhiHomCoords.toLinearMap v) 1 = x2b ∧
    (brinePhiHomCoords.toLinearMap v) 2 = ya ∧
    (brinePhiHomCoords.toLinearMap v) 3 = x1a ∧
    (brinePhiHomCoords.toLinearMap v) 4 = x2a := by
  dsimp only
  have hof : brinePhiHomCoords = LinEuc.ofMatrix actualBrineHomMatrix := by
    rw [← brinePhiHomCoords_toMatrix, LinEuc.ofMatrix_toMatrix]
  rw [hof]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [actualBrineHomMatrix, dotProduct, Fin.sum_univ_five]

/-! ### Individual tank linear open systems (Eq. (18)) -/

private def tankDyn (c : ℝ) :
    (singlePort (⟨1⟩ : LinEuc)).depProdObj.prod (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ⟶
      (singlePort (⟨1⟩ : LinEuc)).depProdObj :=
  LinEuc.prodFst (singlePort (⟨1⟩ : LinEuc)).depProdObj
      (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≫
    (c • 𝟙 (singlePort (⟨1⟩ : LinEuc)).depProdObj) +
  LinEuc.prodSnd (singlePort (⟨1⟩ : LinEuc)).depProdObj
      (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≫
    (Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (0 : Fin 2) ≫ linSingleIso.inv +
      Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (1 : Fin 2) ≫ linSingleIso.inv)

private lemma tankDyn_inl (c : ℝ) :
    LinEuc.prodInl (singlePort (⟨1⟩ : LinEuc)).depProdObj
        (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≫ tankDyn c =
      c • 𝟙 (singlePort (⟨1⟩ : LinEuc)).depProdObj := by
  dsimp only [tankDyn]
  rw [Preadditive.comp_add, LinEuc.prodInl_fst_assoc, LinEuc.prodInl_snd_assoc,
    zero_comp, add_zero]

private lemma tankDyn_inr (c : ℝ) :
    LinEuc.prodInr (singlePort (⟨1⟩ : LinEuc)).depProdObj
        (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≫ tankDyn c =
      Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (0 : Fin 2) ≫ linSingleIso.inv +
        Pi.π (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).typing (1 : Fin 2) ≫ linSingleIso.inv := by
  dsimp only [tankDyn]
  rw [Preadditive.comp_add, LinEuc.prodInr_fst_assoc, LinEuc.prodInr_snd_assoc,
    zero_comp, zero_add]

/-- Tank-1 linear open system on `brineBox1 ⟨1⟩` (Eq. (18)):
`Q₁' = (-1/10) Q₁ + X₁a^in + X₁b^in`, `X₁a^out = (1/10) Q₁`. -/
def tank1System : RawLinOpenSystem (brineBox1 (⟨1⟩ : LinEuc)) where
  stateVars := singlePort ⟨1⟩
  dyn := tankDyn (-1 / 10 : ℝ)
  readout := (1 / 10 : ℝ) • 𝟙 (singlePort (⟨1⟩ : LinEuc)).depProdObj

/-- Tank-2 linear open system on `brineBox2 ⟨1⟩` (Eq. (18)):
`Q₂' = (-1/5) Q₂ + X₂a^in + X₂b^in`, `X₂a^out = (1/8) Q₂`, `X₂b^out = (3/40) Q₂`. -/
def tank2System : RawLinOpenSystem (brineBox2 (⟨1⟩ : LinEuc)) where
  stateVars := singlePort ⟨1⟩
  dyn := tankDyn (-1 / 5 : ℝ)
  readout := Pi.lift fun
    | ⟨0, _⟩ => (1 / 8 : ℝ) • linSingleIso.hom
    | ⟨1, _⟩ => (3 / 40 : ℝ) • linSingleIso.hom

private def tank1StateIso : tank1System.stateSpace ≅ ⟨1⟩ := linSingleIso
private def tank2StateIso : tank2System.stateSpace ≅ ⟨1⟩ := linSingleIso

/-- `2 × 3` matrix of `tank1System` (Eq. (18)). -/
def tank1Matrix : Matrix (Fin 2) (Fin 3) ℝ :=
  !![-1 / 10, 1, 1;
      1 / 10, 0, 0]

/-- `3 × 3` matrix of `tank2System` (Eq. (18)). -/
def tank2Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1 / 5,  1, 1;
      1 / 8,  0, 0;
      3 / 40, 0, 0]

private lemma tank1_blocks_coords :
    tank1StateIso.inv ≫ tank1System.dynMM ≫ tank1StateIso.hom = (-1 / 10 : ℝ) • 𝟙 (⟨1⟩ : LinEuc) ∧
    linPairIso.inv ≫ tank1System.dynMU ≫ tank1StateIso.hom =
      LinEuc.prodFst ⟨1⟩ ⟨1⟩ + LinEuc.prodSnd ⟨1⟩ ⟨1⟩ ∧
    tank1StateIso.inv ≫ tank1System.readout ≫ linSingleIso.hom =
      (1 / 10 : ℝ) • 𝟙 (⟨1⟩ : LinEuc) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RawLinOpenSystem.dynMM_def]
    change linSingleIso.inv ≫
      (LinEuc.prodInl (singlePort (⟨1⟩ : LinEuc)).depProdObj
        (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≫ tankDyn (-1 / 10 : ℝ)) ≫ linSingleIso.hom = _
    rw [tankDyn_inl, linEuc_smul_comp, linEuc_comp_smul, Category.id_comp, Iso.inv_hom_id]
  · rw [RawLinOpenSystem.dynMU_def]
    change linPairIso.inv ≫
      (LinEuc.prodInr (singlePort (⟨1⟩ : LinEuc)).depProdObj
        (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≫ tankDyn (-1 / 10 : ℝ)) ≫ linSingleIso.hom = _
    rw [tankDyn_inr, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
      linPairIso_inv_comp_π_zero_assoc, linPairIso_inv_comp_π_one_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.comp_id]
  · change linSingleIso.inv ≫ ((1 / 10 : ℝ) • 𝟙 (singlePort (⟨1⟩ : LinEuc)).depProdObj) ≫
      linSingleIso.hom = _
    rw [linEuc_smul_comp, linEuc_comp_smul, Category.id_comp, Iso.inv_hom_id]

private lemma tank2_blocks_coords :
    tank2StateIso.inv ≫ tank2System.dynMM ≫ tank2StateIso.hom = (-1 / 5 : ℝ) • 𝟙 (⟨1⟩ : LinEuc) ∧
    linPairIso.inv ≫ tank2System.dynMU ≫ tank2StateIso.hom =
      LinEuc.prodFst ⟨1⟩ ⟨1⟩ + LinEuc.prodSnd ⟨1⟩ ⟨1⟩ ∧
    tank2StateIso.inv ≫ tank2System.readout ≫ linPairIso.hom =
      LinEuc.prodLift ((1 / 8 : ℝ) • 𝟙 (⟨1⟩ : LinEuc)) ((3 / 40 : ℝ) • 𝟙 (⟨1⟩ : LinEuc)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RawLinOpenSystem.dynMM_def]
    change linSingleIso.inv ≫
      (LinEuc.prodInl (singlePort (⟨1⟩ : LinEuc)).depProdObj
        (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≫ tankDyn (-1 / 5 : ℝ)) ≫ linSingleIso.hom = _
    rw [tankDyn_inl, linEuc_smul_comp, linEuc_comp_smul, Category.id_comp, Iso.inv_hom_id]
  · rw [RawLinOpenSystem.dynMU_def]
    change linPairIso.inv ≫
      (LinEuc.prodInr (singlePort (⟨1⟩ : LinEuc)).depProdObj
        (pairPort (⟨1⟩ : LinEuc) ⟨1⟩).depProdObj ≫ tankDyn (-1 / 5 : ℝ)) ≫ linSingleIso.hom = _
    rw [tankDyn_inr, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc,
      linPairIso_inv_comp_π_zero_assoc, linPairIso_inv_comp_π_one_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.comp_id]
  · apply LinEuc.prod_hom_ext
    · rw [Category.assoc, Category.assoc, linPairIso_hom_comp_fst, LinEuc.prodLift_fst]
      change linSingleIso.inv ≫ Pi.lift _ ≫ Pi.π _ (0 : Fin 2) = _
      rw [Pi.lift_comp_π, linEuc_comp_smul, Iso.inv_hom_id]
    · rw [Category.assoc, Category.assoc, linPairIso_hom_comp_snd, LinEuc.prodLift_snd]
      change linSingleIso.inv ≫ Pi.lift _ ≫ Pi.π _ (1 : Fin 2) = _
      rw [Pi.lift_comp_π, linEuc_comp_smul, Iso.inv_hom_id]

/-- Coordinate presentation `(⟨3⟩ : LinEuc) ⟶ ⟨2⟩` of `tank1System.toProdHom`. -/
def tank1CoordsHom : (⟨3⟩ : LinEuc) ⟶ ⟨2⟩ :=
  castLinHom linR3_eq linR2_eq
    ((prodIso tank1StateIso linPairIso).inv ≫ tank1System.toProdHom ≫
      (prodIso tank1StateIso linSingleIso).hom)

/-- Coordinate presentation `(⟨3⟩ : LinEuc) ⟶ ⟨3⟩` of `tank2System.toProdHom`. -/
def tank2CoordsHom : (⟨3⟩ : LinEuc) ⟶ ⟨3⟩ :=
  castLinHom linR3_eq linR3_eq
    ((prodIso tank2StateIso linPairIso).inv ≫ tank2System.toProdHom ≫
      (prodIso tank2StateIso linPairIso).hom)

/-- Matrix verification of `tank1System` matching Eq. (18). -/
theorem tank1System_toMatrix : LinEuc.toMatrix tank1CoordsHom = tank1Matrix := by
  ext i j
  rw [tank1CoordsHom, toMatrix_castLinHom, conj_toProdHom tank1System,
    tank1_blocks_coords.1, tank1_blocks_coords.2.1, tank1_blocks_coords.2.2, LinEuc.blockHom_def]
  fin_cases i <;> fin_cases j <;>
    simp [tank1Matrix, prodEquiv_fst_apply, prodEquiv_snd_apply, prodEquiv_symm_apply_coord,
      Fin.ext_iff]

/-- Matrix verification of `tank2System` matching Eq. (18). -/
theorem tank2System_toMatrix : LinEuc.toMatrix tank2CoordsHom = tank2Matrix := by
  ext i j
  rw [tank2CoordsHom, toMatrix_castLinHom, conj_toProdHom tank2System,
    tank2_blocks_coords.1, tank2_blocks_coords.2.1, tank2_blocks_coords.2.2, LinEuc.blockHom_def]
  fin_cases i <;> fin_cases j <;>
    simp [tank2Matrix, prodEquiv_fst_apply, prodEquiv_snd_apply, prodEquiv_symm_apply_coord,
      Fin.ext_iff]

/-- Coordinate equations for `tank1System` matching Eq. (18). -/
theorem tank1System_eq (q1 x1a x1b : ℝ) :
    let v : (⟨3⟩ : LinEuc).space := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q1, x1a, x1b]
    (tank1CoordsHom.toLinearMap v) 0 = (-1 / 10 : ℝ) * q1 + x1a + x1b ∧
    (tank1CoordsHom.toLinearMap v) 1 = (1 / 10 : ℝ) * q1 := by
  dsimp only
  have hof : tank1CoordsHom = LinEuc.ofMatrix tank1Matrix := by
    rw [← tank1System_toMatrix, LinEuc.ofMatrix_toMatrix]
  rw [hof]
  constructor <;>
    simp [tank1Matrix, dotProduct, Fin.sum_univ_three]

/-- Coordinate equations for `tank2System` matching Eq. (18). -/
theorem tank2System_eq (q2 x2a x2b : ℝ) :
    let v : (⟨3⟩ : LinEuc).space := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q2, x2a, x2b]
    (tank2CoordsHom.toLinearMap v) 0 = (-1 / 5 : ℝ) * q2 + x2a + x2b ∧
    (tank2CoordsHom.toLinearMap v) 1 = (1 / 8 : ℝ) * q2 ∧
    (tank2CoordsHom.toLinearMap v) 2 = (3 / 40 : ℝ) * q2 := by
  dsimp only
  have hof : tank2CoordsHom = LinEuc.ofMatrix tank2Matrix := by
    rw [← tank2System_toMatrix, LinEuc.ofMatrix_toMatrix]
  rw [hof]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [tank2Matrix, dotProduct, Fin.sum_univ_three]

/-! ### Parallel combined two-tank system (Eq. (19)) -/

/-- Parallel product `rawLinMu (brineBox1 ⟨1⟩) (brineBox2 ⟨1⟩) (tank1System, tank2System)`
(Eq. (19)). -/
def brineCombinedRaw : RawLinOpenSystem (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩) :=
  rawLinMu (brineBox1 (⟨1⟩ : LinEuc)) (brineBox2 ⟨1⟩) (tank1System, tank2System)

/-- `5 × 6` matrix of `brineCombinedRaw` (Eq. (19)). -/
def brineCombinedMatrix : Matrix (Fin 5) (Fin 6) ℝ :=
  !![-1 / 10, 0,      1, 1, 0, 0;
      0,     -1 / 5,  0, 0, 1, 1;
      1 / 10, 0,      0, 0, 0, 0;
      0,      1 / 8,  0, 0, 0, 0;
      0,      3 / 40, 0, 0, 0, 0]

private lemma linOpenDynSys_prod_dynMM (L₁ L₂ : LinOpenDynSys) :
    LinEuc.prodInl (L₁.state.prod L₂.state) (L₁.input.prod L₂.input) ≫ (L₁.prod L₂).dyn =
      LinEuc.prodMap L₁.dynMM L₂.dynMM := by
  let d : (L₁.state.prod L₂.state).prod (L₁.input.prod L₂.input) ⟶ L₁.state.prod L₂.state :=
    (L₁.prod L₂).dyn
  have hd : d = LinEuc.prodLift
      (LinEuc.prodMap (LinEuc.prodFst L₁.state L₂.state)
        (LinEuc.prodFst L₁.input L₂.input) ≫ L₁.dyn)
      (LinEuc.prodMap (LinEuc.prodSnd L₁.state L₂.state)
        (LinEuc.prodSnd L₁.input L₂.input) ≫ L₂.dyn) :=
    LinOpenDynSys.prod_dyn_def L₁ L₂
  change LinEuc.prodInl (L₁.state.prod L₂.state) (L₁.input.prod L₂.input) ≫ d = _
  rw [hd]
  apply LinEuc.prod_hom_ext
  · rw [Category.assoc, LinEuc.prodLift_fst, ← Category.assoc, LinEuc.prodMap_fst,
      LinOpenDynSys.dynMM_def, ← Category.assoc]
    congr 1; apply LinEuc.prod_hom_ext <;> simp [LinEuc.prodInl_def, LinEuc.prodMap_def]
  · rw [Category.assoc, LinEuc.prodLift_snd, ← Category.assoc, LinEuc.prodMap_snd,
      LinOpenDynSys.dynMM_def, ← Category.assoc]
    congr 1; apply LinEuc.prod_hom_ext <;> simp [LinEuc.prodInl_def, LinEuc.prodMap_def]

private lemma linOpenDynSys_prod_dynMU (L₁ L₂ : LinOpenDynSys) :
    LinEuc.prodInr (L₁.state.prod L₂.state) (L₁.input.prod L₂.input) ≫ (L₁.prod L₂).dyn =
      LinEuc.prodMap L₁.dynMU L₂.dynMU := by
  let d : (L₁.state.prod L₂.state).prod (L₁.input.prod L₂.input) ⟶ L₁.state.prod L₂.state :=
    (L₁.prod L₂).dyn
  have hd : d = LinEuc.prodLift
      (LinEuc.prodMap (LinEuc.prodFst L₁.state L₂.state)
        (LinEuc.prodFst L₁.input L₂.input) ≫ L₁.dyn)
      (LinEuc.prodMap (LinEuc.prodSnd L₁.state L₂.state)
        (LinEuc.prodSnd L₁.input L₂.input) ≫ L₂.dyn) :=
    LinOpenDynSys.prod_dyn_def L₁ L₂
  change LinEuc.prodInr (L₁.state.prod L₂.state) (L₁.input.prod L₂.input) ≫ d = _
  rw [hd]
  apply LinEuc.prod_hom_ext
  · rw [Category.assoc, LinEuc.prodLift_fst, ← Category.assoc, LinEuc.prodMap_fst,
      LinOpenDynSys.dynMU_def, ← Category.assoc]
    congr 1; apply LinEuc.prod_hom_ext <;> simp [LinEuc.prodInr_def, LinEuc.prodMap_def]
  · rw [Category.assoc, LinEuc.prodLift_snd, ← Category.assoc, LinEuc.prodMap_snd,
      LinOpenDynSys.dynMU_def, ← Category.assoc]
    congr 1; apply LinEuc.prod_hom_ext <;> simp [LinEuc.prodInr_def, LinEuc.prodMap_def]

private lemma rawLinMu_blocks_coords {X Y : WiringBox LinEuc}
    (x : RawLinOpenSystem X) (y : RawLinOpenSystem Y)
    {ES₁ ES₂ EI₁ EI₂ EO₁ EO₂ : LinEuc}
    (eS₁ : x.stateSpace ≅ ES₁) (eS₂ : y.stateSpace ≅ ES₂)
    (eIn₁ : X.input.depProdObj ≅ EI₁) (eIn₂ : Y.input.depProdObj ≅ EI₂)
    (eOut₁ : X.output.depProdObj ≅ EO₁) (eOut₂ : Y.output.depProdObj ≅ EO₂) :
    (sumCoordIso eS₁ eS₂).inv ≫ (rawLinMu X Y (x, y)).dynMM ≫ (sumCoordIso eS₁ eS₂).hom =
      LinEuc.prodMap (eS₁.inv ≫ x.dynMM ≫ eS₁.hom) (eS₂.inv ≫ y.dynMM ≫ eS₂.hom) ∧
    (sumCoordIso eIn₁ eIn₂).inv ≫ (rawLinMu X Y (x, y)).dynMU ≫ (sumCoordIso eS₁ eS₂).hom =
      LinEuc.prodMap (eIn₁.inv ≫ x.dynMU ≫ eS₁.hom) (eIn₂.inv ≫ y.dynMU ≫ eS₂.hom) ∧
    (sumCoordIso eS₁ eS₂).inv ≫ (rawLinMu X Y (x, y)).readout ≫ (sumCoordIso eOut₁ eOut₂).hom =
      LinEuc.prodMap (eS₁.inv ≫ x.readout ≫ eOut₁.hom) (eS₂.inv ≫ y.readout ≫ eOut₂.hom) := by
  let d : (x.stateSpace.prod y.stateSpace).prod (X.input.depProdObj.prod Y.input.depProdObj) ⟶
      x.stateSpace.prod y.stateSpace :=
    (x.toLinOpenDynSys.prod y.toLinOpenDynSys).dyn
  refine ⟨?_, ?_, ?_⟩
  · rw [RawLinOpenSystem.dynMM_def, rawLinMu_dyn_def, sumCoordIso_inv, sumCoordIso_hom]
    have h1 : (depProdSumProdIso x.stateVars y.stateVars).hom ≫
        LinEuc.prodInl (x.stateVars.sum y.stateVars).depProdObj (X.input.sum Y.input).depProdObj ≫
        LinEuc.prodMap (depProdSumProdIso x.stateVars y.stateVars).inv
          (depProdSumProdIso X.input Y.input).inv =
        LinEuc.prodInl (x.stateSpace.prod y.stateSpace)
          (X.input.depProdObj.prod Y.input.depProdObj) := by
      apply LinEuc.prod_hom_ext <;> simp [LinEuc.prodInl_def, LinEuc.prodMap_def]
    have h2 : LinEuc.prodInl (x.stateSpace.prod y.stateSpace)
          (X.input.depProdObj.prod Y.input.depProdObj) ≫ d =
        LinEuc.prodMap x.dynMM y.dynMM := by
      have hx : x.toLinOpenDynSys.dynMM = x.dynMM := by
        rw [LinOpenDynSys.dynMM_def, RawLinOpenSystem.dynMM_def]; rfl
      have hy : y.toLinOpenDynSys.dynMM = y.dynMM := by
        rw [LinOpenDynSys.dynMM_def, RawLinOpenSystem.dynMM_def]; rfl
      have hprod := linOpenDynSys_prod_dynMM x.toLinOpenDynSys y.toLinOpenDynSys
      rw [hx, hy] at hprod
      exact hprod
    change (LinEuc.prodMap eS₁.inv eS₂.inv ≫ (depProdSumProdIso _ _).hom) ≫
      (LinEuc.prodInl _ _ ≫ LinEuc.prodMap (depProdSumProdIso _ _).inv
          (depProdSumProdIso _ _).inv ≫
        d ≫ (depProdSumProdIso _ _).hom) ≫
      ((depProdSumProdIso _ _).inv ≫ LinEuc.prodMap eS₁.hom eS₂.hom) = _
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc]
    rw [← Category.assoc (LinEuc.prodInl _ _), ← Category.assoc ((depProdSumProdIso _ _).hom), h1,
      ← Category.assoc (LinEuc.prodInl _ _), h2, ← Category.assoc,
      LinEuc.prodMap_comp, LinEuc.prodMap_comp]
    simp only [Category.assoc]
  · rw [RawLinOpenSystem.dynMU_def, rawLinMu_dyn_def, sumCoordIso_inv, sumCoordIso_hom]
    have h1 : (depProdSumProdIso X.input Y.input).hom ≫
        LinEuc.prodInr (x.stateVars.sum y.stateVars).depProdObj (X.input.sum Y.input).depProdObj ≫
        LinEuc.prodMap (depProdSumProdIso x.stateVars y.stateVars).inv
          (depProdSumProdIso X.input Y.input).inv =
        LinEuc.prodInr (x.stateSpace.prod y.stateSpace)
          (X.input.depProdObj.prod Y.input.depProdObj) := by
      apply LinEuc.prod_hom_ext <;> simp [LinEuc.prodInr_def, LinEuc.prodMap_def]
    have h2 : LinEuc.prodInr (x.stateSpace.prod y.stateSpace)
          (X.input.depProdObj.prod Y.input.depProdObj) ≫ d =
        LinEuc.prodMap x.dynMU y.dynMU := by
      have hx : x.toLinOpenDynSys.dynMU = x.dynMU := by
        rw [LinOpenDynSys.dynMU_def, RawLinOpenSystem.dynMU_def]; rfl
      have hy : y.toLinOpenDynSys.dynMU = y.dynMU := by
        rw [LinOpenDynSys.dynMU_def, RawLinOpenSystem.dynMU_def]; rfl
      have hprod := linOpenDynSys_prod_dynMU x.toLinOpenDynSys y.toLinOpenDynSys
      rw [hx, hy] at hprod
      exact hprod
    change (LinEuc.prodMap eIn₁.inv eIn₂.inv ≫ (depProdSumProdIso _ _).hom) ≫
      (LinEuc.prodInr _ _ ≫ LinEuc.prodMap (depProdSumProdIso _ _).inv
          (depProdSumProdIso _ _).inv ≫
        d ≫ (depProdSumProdIso _ _).hom) ≫
      ((depProdSumProdIso _ _).inv ≫ LinEuc.prodMap eS₁.hom eS₂.hom) = _
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc]
    rw [← Category.assoc (LinEuc.prodInr _ _), ← Category.assoc ((depProdSumProdIso _ _).hom), h1,
      ← Category.assoc (LinEuc.prodInr _ _), h2, ← Category.assoc,
      LinEuc.prodMap_comp, LinEuc.prodMap_comp]
    simp only [Category.assoc]
  · rw [rawLinMu_readout_def, sumCoordIso_inv, sumCoordIso_hom]
    change (LinEuc.prodMap eS₁.inv eS₂.inv ≫ (depProdSumProdIso _ _).hom) ≫
      ((depProdSumProdIso _ _).inv ≫ LinEuc.prodMap x.readout y.readout ≫
        (depProdSumProdIso _ _).hom) ≫
      ((depProdSumProdIso _ _).inv ≫ LinEuc.prodMap eOut₁.hom eOut₂.hom) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc, LinEuc.prodMap_comp]

private def brineCombinedStateIso : brineCombinedRaw.stateSpace ≅ linR2 :=
  sumCoordIso tank1StateIso tank2StateIso

private lemma brineCombinedRaw_blocks_coords :
    brineCombinedStateIso.inv ≫ brineCombinedRaw.dynMM ≫ brineCombinedStateIso.hom =
      LinEuc.prodMap ((-1 / 10 : ℝ) • 𝟙 (⟨1⟩ : LinEuc)) ((-1 / 5 : ℝ) • 𝟙 (⟨1⟩ : LinEuc)) ∧
    brineInIso.inv ≫ brineCombinedRaw.dynMU ≫ brineCombinedStateIso.hom =
      LinEuc.prodMap (LinEuc.prodFst ⟨1⟩ ⟨1⟩ + LinEuc.prodSnd ⟨1⟩ ⟨1⟩)
        (LinEuc.prodFst ⟨1⟩ ⟨1⟩ + LinEuc.prodSnd ⟨1⟩ ⟨1⟩) ∧
    brineCombinedStateIso.inv ≫ brineCombinedRaw.readout ≫ brineOutIso.hom =
      LinEuc.prodMap ((1 / 10 : ℝ) • 𝟙 (⟨1⟩ : LinEuc))
        (LinEuc.prodLift ((1 / 8 : ℝ) • 𝟙 (⟨1⟩ : LinEuc)) ((3 / 40 : ℝ) • 𝟙 (⟨1⟩ : LinEuc))) := by
  have h := rawLinMu_blocks_coords tank1System tank2System
    tank1StateIso tank2StateIso linPairIso linPairIso linSingleIso linPairIso
  rw [tank1_blocks_coords.1, tank1_blocks_coords.2.1, tank1_blocks_coords.2.2,
    tank2_blocks_coords.1, tank2_blocks_coords.2.1, tank2_blocks_coords.2.2] at h
  exact h

/-- Coordinate presentation `(⟨6⟩ : LinEuc) ⟶ ⟨5⟩` of `brineCombinedRaw.toProdHom`. -/
def brineCombinedCoordsHom : (⟨6⟩ : LinEuc) ⟶ ⟨5⟩ :=
  castLinHom linR2_prod_linR4_eq linR2_prod_linR3_eq
    ((prodIso brineCombinedStateIso brineInIso).inv ≫ brineCombinedRaw.toProdHom ≫
      (prodIso brineCombinedStateIso brineOutIso).hom)

/-- Matrix verification of `brineCombinedRaw` matching Eq. (19). -/
theorem brineCombinedRaw_toMatrix :
    LinEuc.toMatrix brineCombinedCoordsHom = brineCombinedMatrix := by
  ext i j
  rw [brineCombinedCoordsHom, toMatrix_castLinHom, conj_toProdHom brineCombinedRaw,
    brineCombinedRaw_blocks_coords.1, brineCombinedRaw_blocks_coords.2.1,
    brineCombinedRaw_blocks_coords.2.2, LinEuc.blockHom_def, LinEuc.prodMap_def,
    LinEuc.prodMap_def, LinEuc.prodMap_def]
  fin_cases i <;> fin_cases j <;>
    simp [brineCombinedMatrix, prodEquiv_fst_apply, prodEquiv_snd_apply,
      prodEquiv_symm_apply_coord, lt_prod_dim, sub_prod_dim, prod_dim_add, add_prod_dim,
      prod_dim_eq, Fin.ext_iff]

/-- Coordinate equations for `brineCombinedRaw` matching Eq. (19). -/
theorem brineCombinedRaw_eq (q1 q2 x1a x1b x2a x2b : ℝ) :
    let v : (⟨6⟩ : LinEuc).space :=
      (EuclideanSpace.equiv (Fin 6) ℝ).symm ![q1, q2, x1a, x1b, x2a, x2b]
    (brineCombinedCoordsHom.toLinearMap v) 0 = (-1 / 10 : ℝ) * q1 + x1a + x1b ∧
    (brineCombinedCoordsHom.toLinearMap v) 1 = (-1 / 5 : ℝ) * q2 + x2a + x2b ∧
    (brineCombinedCoordsHom.toLinearMap v) 2 = (1 / 10 : ℝ) * q1 ∧
    (brineCombinedCoordsHom.toLinearMap v) 3 = (1 / 8 : ℝ) * q2 ∧
    (brineCombinedCoordsHom.toLinearMap v) 4 = (3 / 40 : ℝ) * q2 := by
  dsimp only
  have hof : brineCombinedCoordsHom = LinEuc.ofMatrix brineCombinedMatrix := by
    rw [← brineCombinedRaw_toMatrix, LinEuc.ofMatrix_toMatrix]
  rw [hof]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [brineCombinedMatrix, dotProduct, Fin.sum_univ_six]

/-! ### Wired outer system and operadic evaluation (Example 5.7) -/

/-- Wired outer linear open system `rawLinMap (brineWiringDiagram ⟨1⟩) brineCombinedRaw` on
`brineBoxY ⟨1⟩` (Example 5.7). -/
def brineOuterRaw : RawLinOpenSystem (brineBoxY (⟨1⟩ : LinEuc)) :=
  rawLinMap (brineWiringDiagram (⟨1⟩ : LinEuc)) brineCombinedRaw

private lemma linearEval_pair {X₁ X₂ Y : WiringBox LinEuc} (Φ : X₁ ⊗ X₂ ⟶ Y)
    (x₁ : RawLinOpenSystem X₁) (x₂ : RawLinOpenSystem X₂) :
    SMCAlgebra.eval linearAlgebra
      (((X₁ ◁ (ρ_ X₂).hom) ≫ Φ : MonoidalOperad.Hom [X₁, X₂] Y))
      (linQuotList [X₁, X₂] (x₁, x₂, PUnit.unit)) =
      Quotient.mk (rawLinSetoid Y) (rawLinMap Φ (rawLinMu X₁ X₂ (x₁, x₂))) := by
  rw [linearEval_list]
  change Quotient.mk (rawLinSetoid Y)
      (rawLinMap ((X₁ ◁ (ρ_ X₂).hom) ≫ Φ)
        (rawLinMu X₁ (X₂ ⊗ 𝟙_ (WiringBox LinEuc))
          (x₁, rawLinMu X₂ (𝟙_ (WiringBox LinEuc)) (x₂, rawLinEps PUnit.unit)))) = _
  rw [rawLinMap_comp, ← rawLinMu_natural_right]
  exact Quotient.sound (rawLinMap_respects_stateIso Φ
    (rawLinMu_respects_stateIso X₁ X₂ (linStateIso_refl x₁)
      (rawLin_right_unitality_stateIso X₂ x₂)))

/-- Operadic evaluation of `linearAlgebra` on `brineOperadicWD ⟨1⟩` and the two tank systems
agrees with the quotient class of `brineOuterRaw`. -/
theorem linearAlgebra_eval_brineOperadicWD :
    SMCAlgebra.eval linearAlgebra (brineOperadicWD (⟨1⟩ : LinEuc))
      (linQuotList [brineBox1 ⟨1⟩, brineBox2 ⟨1⟩] (tank1System, tank2System, PUnit.unit)) =
      Quotient.mk (rawLinSetoid (brineBoxY ⟨1⟩)) brineOuterRaw := by
  have houter : brineOuterRaw =
      rawLinMap (brineWiringDiagram (⟨1⟩ : LinEuc))
        (rawLinMu (brineBox1 (⟨1⟩ : LinEuc)) (brineBox2 ⟨1⟩) (tank1System, tank2System)) := rfl
  rw [brineOperadicWD_eq, houter, linearEval_pair]

/-- Repaired `3 × 4` matrix of `brineOuterRaw` (with true `(3, 2)` entry `1 / 8 = 0.125`). -/
def brineOuterMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-1 / 10,  3 / 40, 0, 1;
      1 / 10, -1 / 5,  1, 0;
      0,       1 / 8,  0, 0]

private def brineOuterStateIso : brineOuterRaw.stateSpace ≅ linR2 :=
  brineCombinedStateIso

/-- Coordinate presentation `(⟨4⟩ : LinEuc) ⟶ ⟨3⟩` of `brineOuterRaw.toProdHom`. -/
def brineOuterCoordsHom : (⟨4⟩ : LinEuc) ⟶ ⟨3⟩ :=
  castLinHom linR4_eq linR2_prod_one_eq
    ((prodIso brineOuterStateIso linPairIso).inv ≫ brineOuterRaw.toProdHom ≫
      (prodIso brineOuterStateIso linSingleIso).hom)

/-- Matrix verification of `brineOuterRaw`, yielding `brineOuterMatrix` with `(3, 2)`
entry `1 / 8`. -/
theorem brineOuterRaw_toMatrix : LinEuc.toMatrix brineOuterCoordsHom = brineOuterMatrix := by
  have hcoords : (prodIso brineCombinedStateIso linPairIso).inv ≫
      (rawLinMap (brineWiringDiagram (⟨1⟩ : LinEuc)) brineCombinedRaw).toProdHom ≫
      (prodIso brineCombinedStateIso linSingleIso).hom =
      LinEuc.blockHom
        ((brineCombinedStateIso.inv ≫ brineCombinedRaw.readout ≫ brineOutIso.hom) ≫
            brinePhiXXProd ≫
            (brineInIso.inv ≫ brineCombinedRaw.dynMU ≫ brineCombinedStateIso.hom) +
          brineCombinedStateIso.inv ≫ brineCombinedRaw.dynMM ≫ brineCombinedStateIso.hom)
        (brinePhiXYProd ≫ (brineInIso.inv ≫ brineCombinedRaw.dynMU ≫ brineCombinedStateIso.hom))
        ((brineCombinedStateIso.inv ≫ brineCombinedRaw.readout ≫ brineOutIso.hom) ≫ brinePhiYXProd)
        0 := by
    rw [conj_rawLinMap_toProdHom (brineWiringDiagram (⟨1⟩ : LinEuc)) brineCombinedRaw
      brineCombinedStateIso linPairIso linSingleIso]
    congr 1
    · rw [Preadditive.add_comp, Preadditive.comp_add]
      congr 1
      simp only [brinePhiXXProd, Category.assoc, Iso.hom_inv_id_assoc]
    · simp only [brinePhiXYProd, Category.assoc, Iso.hom_inv_id_assoc]
    · simp only [brinePhiYXProd, Category.assoc, Iso.hom_inv_id_assoc]
  ext i j
  have hdef : brineOuterCoordsHom =
      castLinHom linR4_eq linR2_prod_one_eq
        ((prodIso brineCombinedStateIso linPairIso).inv ≫
          (rawLinMap (brineWiringDiagram (⟨1⟩ : LinEuc)) brineCombinedRaw).toProdHom ≫
          (prodIso brineCombinedStateIso linSingleIso).hom) := rfl
  rw [hdef, toMatrix_castLinHom, hcoords,
    brineCombinedRaw_blocks_coords.1, brineCombinedRaw_blocks_coords.2.1,
    brineCombinedRaw_blocks_coords.2.2,
    brinePhiXXProd_eq, brinePhiXYProd_eq, brinePhiYXProd_eq,
    LinEuc.blockHom_def, LinEuc.prodMap_def, LinEuc.prodMap_def, LinEuc.prodMap_def]
  fin_cases i <;> fin_cases j <;>
    simp [brineOuterMatrix, prodEquiv_fst_apply, prodEquiv_snd_apply,
      prodEquiv_symm_apply_coord, lt_prod_dim, sub_prod_dim, prod_dim_add,
      prod_dim_eq, Fin.ext_iff]

/-- Coordinate equations for `brineOuterRaw` on `(Q₁, Q₂, Y_a^in, Y_b^in)`:
`Q₁' = (-1/10) Q₁ + (3/40) Q₂ + Y_b^in`, `Q₂' = (1/10) Q₁ + (-1/5) Q₂ + Y_a^in`,
`Y_a^out = (1/8) Q₂`. -/
theorem brineOuterRaw_eq (q1 q2 ya yb : ℝ) :
    let v : (⟨4⟩ : LinEuc).space := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![q1, q2, ya, yb]
    (brineOuterCoordsHom.toLinearMap v) 0 = (-1 / 10 : ℝ) * q1 + (3 / 40 : ℝ) * q2 + yb ∧
    (brineOuterCoordsHom.toLinearMap v) 1 = (1 / 10 : ℝ) * q1 + (-1 / 5 : ℝ) * q2 + ya ∧
    (brineOuterCoordsHom.toLinearMap v) 2 = (1 / 8 : ℝ) * q2 := by
  dsimp only
  have hof : brineOuterCoordsHom = LinEuc.ofMatrix brineOuterMatrix := by
    rw [← brineOuterRaw_toMatrix, LinEuc.ofMatrix_toMatrix]
  rw [hof]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [brineOuterMatrix, dotProduct, Fin.sum_univ_four]

/-- Evaluating `brineOuterRaw` at the constant external salt-inflow rates
`(Y_a^in, Y_b^in) = (3, 3/2)` recovers the Boyce–DiPrima ODE system (Examples 1.1 and 4.1,
Eq. (9)). -/
theorem brineOuterRaw_at_naive_inputs (q1 q2 : ℝ) :
    let v : (⟨4⟩ : LinEuc).space :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![q1, q2, (3 : ℝ), (3 / 2 : ℝ)]
    (brineOuterCoordsHom.toLinearMap v) 0 = (-1 / 10 : ℝ) * q1 + (3 / 40 : ℝ) * q2 + (3 / 2 : ℝ) ∧
    (brineOuterCoordsHom.toLinearMap v) 1 = (1 / 10 : ℝ) * q1 + (-1 / 5 : ℝ) * q2 + (3 : ℝ) ∧
    (brineOuterCoordsHom.toLinearMap v) 2 = (1 / 8 : ℝ) * q2 :=
  brineOuterRaw_eq q1 q2 3 (3 / 2)

/-! ### Real-carrier counterexamples for Formalization Notes 1–3 -/

/-- Counterexample for Formalization Note 1 (Definition 5.2): on `brineWiringDiagram ⟨1⟩`, the
dimensions are `dim(X̄^out) = 3 ≠ 2 = dim(Ȳ^in)` and `dim(Ȳ^out) = 1 ≠ 4 = dim(X̄^in)`. Hence the
misprinted off-diagonal block types `X̄^out → Ȳ^out` and `Ȳ^in → X̄^out` cannot serve as the `(1,2)`
and `(2,1)` blocks of `φ̄ : X̄^out × Ȳ^in ⟶ X̄^in × Ȳ^out`, whose true off-diagonal blocks are
`linPhiXY : Ȳ^in ⟶ X̄^in` (`ℝ² ⟶ ℝ⁴`) and `linPhiYX : X̄^out ⟶ Ȳ^out` (`ℝ³ ⟶ ℝ¹`). -/
theorem erratum_def_rewrite2_dim_mismatch :
    (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.depProdObj.dim = 3 ∧
    (brineBoxY (⟨1⟩ : LinEuc)).input.depProdObj.dim = 2 ∧
    (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.depProdObj.dim ≠
      (brineBoxY (⟨1⟩ : LinEuc)).input.depProdObj.dim ∧
    (brineBoxY (⟨1⟩ : LinEuc)).output.depProdObj.dim = 1 ∧
    (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.depProdObj.dim = 4 ∧
    (brineBoxY (⟨1⟩ : LinEuc)).output.depProdObj.dim ≠
      (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.depProdObj.dim := by
  have hXout : (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).output.depProdObj.dim = 3 :=
    dim_eq_of_iso brineOutIso
  have hYin : (brineBoxY (⟨1⟩ : LinEuc)).input.depProdObj.dim = 2 :=
    dim_eq_of_iso linPairIso
  have hYout : (brineBoxY (⟨1⟩ : LinEuc)).output.depProdObj.dim = 1 :=
    dim_eq_of_iso linSingleIso
  have hXin : (brineBox1 (⟨1⟩ : LinEuc) ⊗ brineBox2 ⟨1⟩).input.depProdObj.dim = 4 :=
    dim_eq_of_iso brineInIso
  exact ⟨hXout, hYin, by omega, hYout, hXin, by omega⟩

/-- The `5 × 5` permutation matrix printed in Eq. (17). -/
def printedPhiMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 1, 0, 0;
     0, 0, 0, 0, 1;
     0, 1, 0, 0, 0;
     1, 0, 0, 0, 0;
     0, 0, 0, 1, 0]

/-- Counterexample for Formalization Note 2 (Eq. (17)): `printedPhiMatrix` disagrees with the true
inverse matrix `actualBrineInvMatrix` on rows `0`, `3`, and `4` (corresponding to `X₁a^out`,
`Y_a^in`, `Y_b^in`), and also disagrees with the forward matrix `actualBrineHomMatrix`. -/
theorem erratum_eqn_phimatrix_counterexample :
    printedPhiMatrix ≠ actualBrineInvMatrix ∧
    printedPhiMatrix ≠ actualBrineHomMatrix ∧
    printedPhiMatrix ≠ LinEuc.toMatrix brinePhiInvCoords ∧
    printedPhiMatrix ≠ LinEuc.toMatrix brinePhiHomCoords ∧
    (printedPhiMatrix 0 2 = 1 ∧ actualBrineInvMatrix 0 2 = 0) ∧
    (printedPhiMatrix 3 0 = 1 ∧ actualBrineInvMatrix 3 0 = 0) ∧
    (printedPhiMatrix 4 3 = 1 ∧ actualBrineInvMatrix 4 3 = 0) := by
  have hneInv : printedPhiMatrix ≠ actualBrineInvMatrix := by
    intro h
    have h02 : printedPhiMatrix 0 2 = actualBrineInvMatrix 0 2 := congrFun (congrFun h 0) 2
    simp [printedPhiMatrix, actualBrineInvMatrix] at h02
  have hneHom : printedPhiMatrix ≠ actualBrineHomMatrix := by
    intro h
    have h02 : printedPhiMatrix 0 2 = actualBrineHomMatrix 0 2 := congrFun (congrFun h 0) 2
    simp [printedPhiMatrix, actualBrineHomMatrix] at h02
  refine ⟨hneInv, hneHom, ?_, ?_, ?_, ?_, ?_⟩
  · rw [brinePhiInvCoords_toMatrix]; exact hneInv
  · rw [brinePhiHomCoords_toMatrix]; exact hneHom
  · constructor <;> rfl
  · constructor <;> rfl
  · constructor <;> rfl

/-- The `3 × 4` matrix printed at the end of Example 5.7, which has `(3, 2)` entry `1`
instead of `1 / 8`. -/
def printedBrineOuterMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-1 / 10,  3 / 40, 0, 1;
      1 / 10, -1 / 5,  1, 0;
      0,       1,      0, 0]

/-- Coordinate readout `(⟨2⟩ : LinEuc) ⟶ ⟨1⟩` of `brineOuterRaw.readout` on `(Q₁, Q₂)`. -/
def brineOuterReadoutCoords : (⟨2⟩ : LinEuc) ⟶ ⟨1⟩ :=
  castLinHom linR2_eq (rfl : (⟨1⟩ : LinEuc) = ⟨1⟩)
    (brineOuterStateIso.inv ≫ brineOuterRaw.readout ≫ linSingleIso.hom)

/-- Counterexample for Formalization Note 3 (final display matrix of Example 5.7): for
`brineOuterRaw`, evaluating the readout `Y_a^out` at `(Q₁, Q₂) = (0, 1)` yields `1 / 8 ≠ 1`,
refuting the printed `(3, 2)` entry `1`. -/
theorem erratum_final_matrix_counterexample :
    let q : (⟨2⟩ : LinEuc).space := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    (brineOuterReadoutCoords.toLinearMap q) 0 = (1 / 8 : ℝ) ∧
    (brineOuterReadoutCoords.toLinearMap q) 0 ≠ (1 : ℝ) ∧
    brineOuterMatrix 2 1 = (1 / 8 : ℝ) ∧
    brineOuterMatrix ≠ printedBrineOuterMatrix := by
  dsimp only
  have hro : brineOuterStateIso.inv ≫ brineOuterRaw.readout ≫ linSingleIso.hom =
      LinEuc.prodSnd ⟨1⟩ ⟨1⟩ ≫ ((1 / 8 : ℝ) • 𝟙 (⟨1⟩ : LinEuc)) := by
    have h1 : brineCombinedStateIso.inv ≫
        (rawLinMap (brineWiringDiagram (⟨1⟩ : LinEuc)) brineCombinedRaw).readout ≫
          linSingleIso.hom =
        (brineCombinedStateIso.inv ≫ brineCombinedRaw.readout ≫ brineOutIso.hom) ≫
          brinePhiYXProd := by
      rw [rawLinMap_readout]
      simp only [brinePhiYXProd, Category.assoc, Iso.hom_inv_id_assoc]
    have h2 : (brineCombinedStateIso.inv ≫ brineCombinedRaw.readout ≫ brineOutIso.hom) ≫
        brinePhiYXProd = LinEuc.prodSnd ⟨1⟩ ⟨1⟩ ≫ ((1 / 8 : ℝ) • 𝟙 (⟨1⟩ : LinEuc)) := by
      rw [brineCombinedRaw_blocks_coords.2.2, brinePhiYXProd_eq, ← Category.assoc,
        LinEuc.prodMap_snd, Category.assoc, LinEuc.prodLift_fst]
    exact h1.trans h2
  have hmat : LinEuc.toMatrix brineOuterReadoutCoords = !![(0 : ℝ), 1 / 8] := by
    ext i j
    rw [brineOuterReadoutCoords, toMatrix_castLinHom, hro]
    fin_cases i; fin_cases j <;>
      simp [prodEquiv_snd_apply, Fin.ext_iff]
  have hof : brineOuterReadoutCoords = LinEuc.ofMatrix !![(0 : ℝ), 1 / 8] := by
    rw [← hmat, LinEuc.ofMatrix_toMatrix]
  have heval : (brineOuterReadoutCoords.toLinearMap
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1])) 0 = (1 / 8 : ℝ) := by
    rw [hof]
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨heval, ?_, rfl, ?_⟩
  · rw [heval]; norm_num
  · intro h
    have h21 : brineOuterMatrix 2 1 = printedBrineOuterMatrix 2 1 := congrFun (congrFun h 2) 1
    simp [brineOuterMatrix, printedBrineOuterMatrix] at h21

end Papers.arxiv_1408_1598

end
