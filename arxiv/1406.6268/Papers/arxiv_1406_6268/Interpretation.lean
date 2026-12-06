module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v1 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1406_6268.Encodings
public import Papers.arxiv_1406_6268.TypeTheory

/-!
# Semantic Interpretation Relations, Uniqueness, and Eliminator Setups

Inductive interpretation relations (`ICtx`, `ISub`, `ITy`, `ITm`) mapping well-formed syntax
in `Papers.«arxiv-1406.6268».TypeTheory` into the simplicial database model, together with
covariance, display preservation, semantic uniqueness (`iCtxU`, `iSubU`, `iTyU`, `iTmU`), and
eliminator transport lemmas (`sigLift_sc`, `sigLift_coh`, `sigComp_ty`, `composeLiftCoh`,
`sigmaExtract`, `idExtract`, `sumExtract`, `oneExtract`).

## Main declarations

* **Interpretation relations**: `ICtx`, `ISub`, `ITy`, `ITm`.
* **Transport & display**: `iSubCv`, `iTyCv`, `iTmCv`, `isDisplay_subLift`, `iSubDisp`.
* **Semantic uniqueness**: `iCtxU`, `iSubU`, `iTyU`, `iTmU`, `iSubU_on`.
* **Coherence & eliminator setups**: `sigLift_sc`, `sigLift_sc_eq`, `sigLift_inv_lift`,
  `sigLift_coh`, `sigComp_ty`, `composeLiftCoh`, `subCast`, `tyCast`, `tmCast`, `tmEqCanon`,
  `tmEqCong`, `sigmaExtract`, `idExtract`, `sumExtract`, `oneExtract`.
-/

public section

namespace Papers.arxiv_1406_6268.TypeTheory

open Papers.arxiv_1406_6268 CategoryTheory

private abbrev Sch := SimplicialSchema.{0}
private abbrev El {X : Sch} (J : RelCat X) := elementsSchema J
private abbrev subI {X Y : Sch} (f : X ⟶ Y) (J : RelCat Y) := substInstance f J
private abbrev proj {X : Sch} (J : RelCat X) := elementsProj J
private abbrev sec {X : Sch} {I : RelCat X} (t : Trm I) := sectionHom t

/-! ### 1. Inductive semantic interpretation relations -/

mutual

/-- Semantic interpretation relation for context expressions `Γ` as encoded simplicial schemas. -/
@[expose] def ICtx : CtxExpr → ∀ (X : SimplicialSchema.{0}), SEnc X → Prop
  | .delta n, X, eX => X = simplexSchema n ∧ HEq eX (dSE n)
  | .ext Γ A, X, eX =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (J : RelCat X₀) (eJ : REnc J),
        ICtx Γ X₀ eX₀ ∧ ITy A eX₀ J eJ ∧ X = elementsSchema J ∧ HEq eX (eSE eX₀ eJ)

/-- Semantic interpretation relation for explicit substitution expressions `σ` as schema
morphisms. -/
@[expose] def ISub : SubExpr → ∀ {X Y : SimplicialSchema.{0}}, SEnc X → SEnc Y → (X ⟶ Y) → Prop
  | .comp τ σ, _, _, eX, eZ, h =>
      ∃ (X₀ Y₀ Z₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (eY₀ : SEnc Y₀) (eZ₀ : SEnc Z₀)
        (f₀ : X₀ ⟶ Y₀) (g₀ : Y₀ ⟶ Z₀),
        ISub σ eX₀ eY₀ f₀ ∧ ISub τ eY₀ eZ₀ g₀ ∧ SL eX eZ h eX₀ eZ₀ (f₀ ≫ g₀)
  | .id Γ, _, _, eX, eY, f =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀),
        ICtx Γ X₀ eX₀ ∧ SL eX eY f eX₀ eX₀ (𝟙 X₀)
  | .proj Γ A, _, _, eX, eY, f =>
      ∃ (Y₀ : SimplicialSchema.{0}) (eY₀ : SEnc Y₀) (J : RelCat Y₀) (eJ : REnc J),
        ICtx Γ Y₀ eY₀ ∧ ITy A eY₀ J eJ ∧ SL eX eY f (eSE eY₀ eJ) eY₀ (elementsProj J)
  | .eval Γ A a, _, _, eX, eY, f =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (J : RelCat X₀) (eJ : REnc J)
        (ta : Trm J), ICtx Γ X₀ eX₀ ∧ ITy A eX₀ J eJ ∧ ITm a eX₀ eJ ta ∧
        SL eX eY f eX₀ (eSE eX₀ eJ) (sectionHom ta)
  | .lift Γ Δ A σ, _, _, eX, eY, f =>
      ∃ (X₀ Y₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (eY₀ : SEnc Y₀) (J : RelCat X₀)
        (eJ : REnc J) (f₀ : Y₀ ⟶ X₀), ICtx Γ X₀ eX₀ ∧ ICtx Δ Y₀ eY₀ ∧ ITy A eX₀ J eJ ∧
        ISub σ eY₀ eX₀ f₀ ∧
        SL eX eY f (eSE eY₀ (subE f₀ eJ)) (eSE eX₀ eJ) (liftHom f₀ J)
  | .face n i, _, _, eX, eY, f => SL eX eY f (dSE n) (dSE (n + 1)) (faceMap n i)

/-- Semantic interpretation relation for type expressions `A` as encoded relational instances. -/
@[expose] def ITy : TyExpr → ∀ {X : SimplicialSchema.{0}}, SEnc X → ∀ (J : RelCat X), REnc J → Prop
  | .subst A σ, X, eX, _, eJ =>
      ∃ (Y : SimplicialSchema.{0}) (eY : SEnc Y) (f : X ⟶ Y) (K : RelCat Y) (eK : REnc K),
        ISub σ eX eY f ∧ ITy A eY K eK ∧ RC eJ (subE f eK)
  | .pi A B, X, eX, _, eJ =>
      ∃ (I : RelCat X) (eI : REnc I) (G : RelCat (elementsSchema I)) (eG : REnc G),
        ITy A eX I eI ∧ ITy B (eSE eX eI) G eG ∧ RC eJ (piR eI eG)
  | .sigma A B, X, eX, _, eJ =>
      ∃ (I : RelCat X) (eI : REnc I) (G : RelCat (elementsSchema I)) (eG : REnc G),
        ITy A eX I eI ∧ ITy B (eSE eX eI) G eG ∧ RC eJ (sgR eI eG)
  | .idTy A, _, eX, _, eJ =>
      ∃ (Y : SimplicialSchema.{0}) (eY : SEnc Y) (K : RelCat Y) (eK : REnc K)
        (hS : SC eX (idSE eY eK)), ITy A eY K eK ∧ RO (sIso hS).hom eJ (idR K)
  | .sum A B, X, eX, _, eJ =>
      ∃ (I₁ I₂ : RelCat X) (eI₁ : REnc I₁) (eI₂ : REnc I₂),
        ITy A eX I₁ eI₁ ∧ ITy B eX I₂ eI₂ ∧ RC eJ (smR eI₁ eI₂)
  | .zero, X, _, _, eJ => RC eJ (zrR X)
  | .one, X, _, _, eJ => RC eJ (tmR X)

/-- Semantic interpretation relation for term expressions `t` as full tuples. -/
@[expose] def ITm : TmExpr → ∀ {X : SimplicialSchema.{0}}, SEnc X → ∀ {J : RelCat X}, REnc J →
    Trm J → Prop
  | .subst Γ Δ A a σ, _, eX, _, eJ, tm =>
      ∃ (X₀ Y₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (eY₀ : SEnc Y₀) (K : RelCat X₀)
        (eK : REnc K) (ta : Trm K) (f : Y₀ ⟶ X₀), ICtx Γ X₀ eX₀ ∧ ICtx Δ Y₀ eY₀ ∧
        ITy A eX₀ K eK ∧ ITm a eX₀ eK ta ∧ ISub σ eY₀ eX₀ f ∧
        TL eX eJ tm eY₀ (subE f eK) (substTrm f ta)
  | .var Γ A, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K),
        ICtx Γ X₀ eX₀ ∧ ITy A eX₀ K eK ∧
        TL eX eJ tm (eSE eX₀ eK) (subE (elementsProj K) eK) (genericVar K)
  | .lam Γ A B b, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K)
        (G : RelCat (elementsSchema K)) (eG : REnc G) (tb : Trm G), ICtx Γ X₀ eX₀ ∧
        ITy A eX₀ K eK ∧ ITy B (eSE eX₀ eK) G eG ∧ ITm b (eSE eX₀ eK) eG tb ∧
        TL eX eJ tm eX₀ (piR eK eG) (lambdaPi tb)
  | .app Γ A B f, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K)
        (G : RelCat (elementsSchema K)) (eG : REnc G) (tf : Trm (piProd K G)),
        ICtx Γ X₀ eX₀ ∧ ITy A eX₀ K eK ∧ ITy B (eSE eX₀ eK) G eG ∧
        ITm f eX₀ (piR eK eG) tf ∧ TL eX eJ tm (eSE eX₀ eK) eG (appPi tf)
  | .pair Γ A B, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K)
        (G : RelCat (elementsSchema K)) (eG : REnc G), ICtx Γ X₀ eX₀ ∧ ITy A eX₀ K eK ∧
        ITy B (eSE eX₀ eK) G eG ∧
        TL eX eJ tm (eSE (eSE eX₀ eK) eG) (subE (elementsProj G) (subE (elementsProj K)
          (sgR eK eG))) (pairTrm K G)
  | .recSigma Γ A B C c₀, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K)
        (G : RelCat (elementsSchema K)) (eG : REnc G)
        (C' : RelCat (elementsSchema (sigmaProd K G))) (eC : REnc C') (tc₀ : Trm (SgC K G C')),
        ICtx Γ X₀ eX₀ ∧ ITy A eX₀ K eK ∧ ITy B (eSE eX₀ eK) G eG ∧
        ITy C (eSE eX₀ (sgR eK eG)) C' eC ∧ ITm c₀ (eSE (eSE eX₀ eK) eG) (sgE eC) tc₀ ∧
        TL eX eJ tm (eSE eX₀ (sgR eK eG)) eC (recSigma tc₀)
  | .refl Γ A, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K),
        ICtx Γ X₀ eX₀ ∧ ITy A eX₀ K eK ∧
        TL eX eJ tm (eSE eX₀ eK) (subE (sectionHom (genericVar K)) (idR K)) (reflTrm K)
  | .recId Γ A C c₀, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K)
        (C' : RelCat (elementsSchema (idInstance K))) (eC : REnc C') (tc₀ : Trm (IdC K C')),
        ICtx Γ X₀ eX₀ ∧ ITy A eX₀ K eK ∧ ITy C (eSE (idSE eX₀ eK) (idR K)) C' eC ∧
        ITm c₀ (eSE eX₀ eK) (idE eC) tc₀ ∧ TL eX eJ tm (eSE (idSE eX₀ eK) (idR K)) eC (recId tc₀)
  | .inl Γ A B, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (I K : RelCat X₀) (eI : REnc I)
        (eK : REnc K), ICtx Γ X₀ eX₀ ∧ ITy A eX₀ I eI ∧ ITy B eX₀ K eK ∧
        TL eX eJ tm (eSE eX₀ eI) (subE (elementsProj I) (smR eI eK)) (inlTrm I K)
  | .inr Γ A B, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (I K : RelCat X₀) (eI : REnc I)
        (eK : REnc K), ICtx Γ X₀ eX₀ ∧ ITy A eX₀ I eI ∧ ITy B eX₀ K eK ∧
        TL eX eJ tm (eSE eX₀ eK) (subE (elementsProj K) (smR eI eK)) (inrTrm I K)
  | .recSum Γ A B C c₀ c₁, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (I K : RelCat X₀) (eI : REnc I)
        (eK : REnc K) (C' : RelCat (elementsSchema (sumInstance I K))) (eC : REnc C')
        (tc₀ : Trm (IlC I K C')) (tc₁ : Trm (IrC I K C')), ICtx Γ X₀ eX₀ ∧ ITy A eX₀ I eI ∧
        ITy B eX₀ K eK ∧ ITy C (eSE eX₀ (smR eI eK)) C' eC ∧
        ITm c₀ (eSE eX₀ eI) (ilE eC) tc₀ ∧ ITm c₁ (eSE eX₀ eK) (irE eC) tc₁ ∧
        TL eX eJ tm (eSE eX₀ (smR eI eK)) eC (recSum tc₀ tc₁)
  | .recZero Γ C, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀)
        (C' : RelCat (elementsSchema (zeroInstance X₀))) (eC : REnc C'), ICtx Γ X₀ eX₀ ∧
        ITy C (eSE eX₀ (zrR X₀)) C' eC ∧ TL eX eJ tm (eSE eX₀ (zrR X₀)) eC (recZero C')
  | .star Γ, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀), ICtx Γ X₀ eX₀ ∧
        TL eX eJ tm eX₀ (tmR X₀) (starTrm X₀)
  | .recOne Γ C c₀, _, eX, _, eJ, tm =>
      ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀)
        (C' : RelCat (elementsSchema (terminalInstance X₀))) (eC : REnc C')
        (tc₀ : Trm (substInstance (sectionHom (starTrm X₀)) C')), ICtx Γ X₀ eX₀ ∧
        ITy C (eSE eX₀ (tmR X₀)) C' eC ∧
        ITm c₀ eX₀ (subE (sectionHom (starTrm X₀)) eC) tc₀ ∧
        TL eX eJ tm (eSE eX₀ (tmR X₀)) eC (recOne tc₀)

end

/-! ### 2. Covariance, display preservation, and semantic uniqueness -/

/-- Transport `ISub` across schema code equivalences `SC`. -/
theorem iSubCv {σ : SubExpr} {X₀ Y₀ X Y : SimplicialSchema.{0}} {eX₀ : SEnc X₀}
    {eY₀ : SEnc Y₀} {eX : SEnc X} {eY : SEnc Y} {f : X₀ ⟶ Y₀} (hσ : ISub σ eX₀ eY₀ f)
    (hX : SC eX eX₀) (hY : SC eY₀ eY) : ISub σ eX eY ((sIso hX).hom ≫ f ≫ (sIso hY).hom) := by
  cases σ <;> repeat' first | exact slCv hσ hX hY | (obtain ⟨w, hσ⟩ := hσ; refine ⟨w, ?_⟩)

/-- Transport `ITy` across schema and fiber code equivalences. -/
theorem iTyCv : ∀ (A : TyExpr) {X₀ X : SimplicialSchema.{0}} {eX₀ : SEnc X₀} {eX : SEnc X}
    {J₀ : RelCat X₀} {eJ₀ : REnc J₀} {J : RelCat X} {eJ : REnc J}, ITy A eX₀ J₀ eJ₀ →
    (hX : SC eX eX₀) → RO (sIso hX).hom eJ eJ₀ → ITy A eX J eJ
  | .subst A σ, _, _, _, _, _, _, _, _, hA, hX, hJ => by
    obtain ⟨Y, eY, f, K, eK, hσ, hA', hR⟩ := hA; have hσ' := iSubCv hσ hX (scRf eY)
    rw [sIso_scRf, Category.comp_id] at hσ'
    exact ⟨Y, eY, (sIso hX).hom ≫ f, K, eK, hσ', hA',
      rcTr (rcOnTS hJ hR) (rcSy (rcSC (sIso hX).hom f eK))⟩
  | .pi A B, _, _, _, _, _, _, _, _, hA, hX, hJ => by
    obtain ⟨I₀, eI₀, G₀, eG₀, hI₀, hG₀, hR⟩ := hA; let f := (sIso hX).hom
    have hf : IsDisplay f := .of_isIso f
    exact ⟨subI f I₀, subE f eI₀, subI (liftHom f I₀) G₀, subE (liftHom f I₀) eG₀,
      iTyCv A hI₀ hX (rcRf _), iTyCv B hG₀ (elCoh hX (rcRf _)) (liftElCoh hX eI₀ eG₀),
      rcTr (rcOnTS hJ hR) (rcSy (piSubPres_ro hf eI₀ eG₀))⟩
  | .sigma A B, _, _, _, _, _, _, _, _, hA, hX, hJ => by
    obtain ⟨I₀, eI₀, G₀, eG₀, hI₀, hG₀, hR⟩ := hA; let f := (sIso hX).hom
    exact ⟨subI f I₀, subE f eI₀, subI (liftHom f I₀) G₀, subE (liftHom f I₀) eG₀,
      iTyCv A hI₀ hX (rcRf _), iTyCv B hG₀ (elCoh hX (rcRf _)) (liftElCoh hX eI₀ eG₀),
      rcTr (rcOnTS hJ hR) (rcSy (sigmaSubPres f eI₀ eG₀))⟩
  | .idTy _, _, _, _, _, _, _, _, _, hA, hX, hJ => by
    obtain ⟨Y, eY, K, eK, hS, hA', hR⟩ := hA; have hS' := scTr hX hS
    have hc : (sIso hS').hom = (sIso hX).hom ≫ (sIso hS).hom := sIso_scTr hX hS
    refine ⟨Y, eY, K, eK, hS', hA', ?_⟩; rw [hc]; exact rcOnC hJ hR
  | .sum A B, _, _, _, _, _, _, _, _, hA, hX, hJ => by
    obtain ⟨I₁, I₂, eI₁, eI₂, hA', hB', hR⟩ := hA; let f := (sIso hX).hom
    exact ⟨subI f I₁, subI f I₂, subE f eI₁, subE f eI₂, iTyCv A hA' hX (rcRf _),
      iTyCv B hB' hX (rcRf _), rcTr (rcOnTS hJ hR) (rcSy (sumSubPres f eI₁ eI₂))⟩
  | .zero, _, _, _, _, _, _, _, _, hA, hX, hJ => let hA' : RC _ (zrR _) := hA
    rcTr (rcOnTS hJ hA') (rcSy (zeroSubPres (sIso hX).hom))
  | .one, _, _, _, _, _, _, _, _, hA, hX, hJ => let hA' : RC _ (tmR _) := hA
    rcTr (rcOnTS hJ hA') (rcSy (termSubPres (sIso hX).hom))

/-- Transport `ITm` across coherent schema, fiber, and term equivalences. -/
theorem iTmCv {t : TmExpr} {X₀ X : SimplicialSchema.{0}} {eX₀ : SEnc X₀} {eX : SEnc X}
    {J₀ : RelCat X₀} {eJ₀ : REnc J₀} {J : RelCat X} {eJ : REnc J} {tm₀ : Trm J₀} {tm : Trm J}
    (ht : ITm t eX₀ eJ₀ tm₀) (hX : SC eX eX₀) (hJ : RO (sIso hX).hom eJ eJ₀)
    (htm : TC hX hJ tm tm₀) : ITm t eX eJ tm := by
  cases t <;> repeat' first | exact tlCv ht hX hJ htm | (obtain ⟨w, ht⟩ := ht; refine ⟨w, ?_⟩)

/-- Schema-morphism lift preserves the display-map property. -/
theorem isDisplay_subLift {X Y X₀ Y₀ : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y}
    {f : X ⟶ Y} {eX₀ : SEnc X₀} {eY₀ : SEnc Y₀} {f₀ : X₀ ⟶ Y₀}
    (hl : SL eX eY f eX₀ eY₀ f₀) (hf₀ : IsDisplay f₀) : IsDisplay f := by
  obtain ⟨_, _, rfl⟩ := hl
  exact IsDisplay.comp (.of_isIso _) (IsDisplay.comp hf₀ (.of_isIso _))

/-- Every semantically interpreted substitution `ISub σ eX eY f` is a display map. -/
theorem iSubDisp : ∀ {σ : SubExpr} {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y}
    {f : X ⟶ Y}, ISub σ eX eY f → IsDisplay f
  | .comp _ _, _, _, _, _, _, h => let ⟨_, _, _, _, _, _, _, _, hσ, hτ, hl⟩ := h
    isDisplay_subLift hl (.comp (iSubDisp hσ) (iSubDisp hτ))
  | .id _, _, _, _, _, _, h => let ⟨X₀, _, _, hl⟩ := h; isDisplay_subLift hl (.id X₀)
  | .proj _ _, _, _, _, _, _, h => let ⟨_, _, J, _, _, _, hl⟩ := h
    isDisplay_subLift hl (isDisplay_elementsProj J)
  | .eval _ _ _, _, _, _, _, _, h => let ⟨_, _, _, _, ta, _, _, _, hl⟩ := h
    isDisplay_subLift hl (isDisplay_sectionHom ta)
  | .lift _ _ _ _, _, _, _, _, _, h => let ⟨_, _, _, _, J, _, _, _, _, _, hσ, hl⟩ := h
    isDisplay_subLift hl (isDisplay_liftHom (iSubDisp hσ) J)
  | .face n i, _, _, _, _, _, h => isDisplay_subLift h (isDisplay_faceMap n i)

mutual

/-- Uniqueness up to canonical `SC` isomorphism for interpreted contexts `ICtx Γ`. -/
theorem iCtxU : ∀ (Γ : CtxExpr) {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂},
    ICtx Γ X₁ eX₁ → ICtx Γ X₂ eX₂ → SC eX₁ eX₂
  | .delta n, _, _, _, _, ⟨rfl, h₁⟩, ⟨rfl, h₂⟩ => by cases h₁; cases h₂; exact scRf _
  | .ext Γ A, _, _, _, _, ⟨_, _, _, _, hΓ₁, hA₁, rfl, h₁⟩, ⟨_, _, _, _, hΓ₂, hA₂, rfl, h₂⟩ => by
    cases h₁; cases h₂; have hS := iCtxU Γ hΓ₁ hΓ₂; exact elCoh hS (iTyU A hA₁ hA₂ hS)

/-- Uniqueness up to canonical `SC` isomorphisms for interpreted substitutions `ISub σ`. -/
theorem iSubU : ∀ (σ : SubExpr) {X₁ Y₁ X₂ Y₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁}
    {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂} {eY₂ : SEnc Y₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂},
    ISub σ eX₁ eY₁ f₁ → ISub σ eX₂ eY₂ f₂ →
    ∃ (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂), f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂
  | .comp τ σ, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => by
    obtain ⟨_, _, _, _, _, _, _, _, hσ₁, hτ₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, _, _, hσ₂, hτ₂, hl₂⟩ := h₂
    obtain ⟨hX₀, hY₀, hcomm₁⟩ := iSubU σ hσ₁ hσ₂; obtain ⟨hY₀', hZ₀, hcomm₂⟩ := iSubU τ hτ₁ hτ₂
    have hYeq : (sIso hY₀).hom = (sIso hY₀').hom := sUniq hY₀' (sPres hY₀)
    refine slU hl₁ hl₂ hX₀ hZ₀ ?_
    rw [Category.assoc, hcomm₂, ← Category.assoc, ← hYeq, hcomm₁, Category.assoc]
  | .id Γ, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => by
    obtain ⟨_, _, hΓ₁, hl₁⟩ := h₁; obtain ⟨_, _, hΓ₂, hl₂⟩ := h₂; have hS := iCtxU Γ hΓ₁ hΓ₂
    exact slU hl₁ hl₂ hS hS (by rw [Category.id_comp, Category.comp_id])
  | .proj Γ A, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => by
    obtain ⟨_, _, _, _, hΓ₁, hA₁, hl₁⟩ := h₁; obtain ⟨_, _, _, _, hΓ₂, hA₂, hl₂⟩ := h₂
    have hS := iCtxU Γ hΓ₁ hΓ₂; have hJ := iTyU A hA₁ hA₂ hS
    exact slU hl₁ hl₂ (elCoh hS hJ) hS (elProj hS hJ).symm
  | .eval Γ A a, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => by
    obtain ⟨_, _, _, _, _, hΓ₁, hA₁, ha₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, hΓ₂, hA₂, ha₂, hl₂⟩ := h₂
    have hS := iCtxU Γ hΓ₁ hΓ₂; have hJ := iTyU A hA₁ hA₂ hS
    exact slU hl₁ hl₂ hS (elCoh hS hJ) (secTC hS hJ (iTmU a ha₁ ha₂ hS hJ))
  | .lift Γ Δ A σ, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => by
    obtain ⟨_, _, _, _, _, _, _, hΓ₁, hΔ₁, hA₁, hσ₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, _, hΓ₂, hΔ₂, hA₂, hσ₂, hl₂⟩ := h₂
    obtain ⟨hΔ, hΓ, hcomm⟩ := iSubU σ hσ₁ hσ₂
    have hJ := iTyU A hA₁ hA₂ hΓ; have hSub := rcComm hΓ hΔ hJ hcomm
    exact slU hl₁ hl₂ (elCoh hΔ hSub) (elCoh hΓ hJ) (liftComm hΓ hΔ hJ hcomm hSub).symm
  | .face _ _, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => slU h₁ h₂ (scRf _) (scRf _) (by
    rw [sIso_scRf, sIso_scRf, Category.id_comp, Category.comp_id])

/-- Uniqueness up to canonical `RO` equivalence for interpreted types `ITy A`. -/
theorem iTyU : ∀ (A : TyExpr) {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂},
    ITy A eX₁ J₁ eJ₁ → ITy A eX₂ J₂ eJ₂ → ∀ (hX : SC eX₁ eX₂), RO (sIso hX).hom eJ₁ eJ₂
  | .subst A σ, _, _, _, _, _, _, _, _, h₁, h₂, hX => by
    obtain ⟨_, _, _, _, _, hσ₁, hA₁, hR₁⟩ := h₁; obtain ⟨_, _, _, _, _, hσ₂, hA₂, hR₂⟩ := h₂
    obtain ⟨hX', hY, hcomm⟩ := iSubU σ hσ₁ hσ₂; have hK := iTyU A hA₁ hA₂ hY
    rw [sUniq hX' (sPres hX)]; exact rcSTOn hR₁ (rcOnTS (rcComm hY hX' hK hcomm) (rcSy hR₂))
  | .pi A B, _, _, _, _, _, _, _, _, h₁, h₂, hX => by
    obtain ⟨_, _, _, _, hA₁, hB₁, hR₁⟩ := h₁; obtain ⟨_, _, _, _, hA₂, hB₂, hR₂⟩ := h₂
    have hI := iTyU A hA₁ hA₂ hX; have hG := iTyU B hB₁ hB₂ (elCoh hX hI)
    exact rcSTOn hR₁ (rcOnTS (piRCoh hX hI hG) (rcSy hR₂))
  | .sigma A B, _, _, _, _, _, _, _, _, h₁, h₂, hX => by
    obtain ⟨_, _, _, _, hA₁, hB₁, hR₁⟩ := h₁; obtain ⟨_, _, _, _, hA₂, hB₂, hR₂⟩ := h₂
    have hI := iTyU A hA₁ hA₂ hX; have hG := iTyU B hB₁ hB₂ (elCoh hX hI)
    exact rcSTOn hR₁ (rcOnTS (sgRCoh hX hI hG) (rcSy hR₂))
  | .idTy _, _, _, _, _, _, _, _, _, h₁, h₂, hX => by
    obtain ⟨_, eY₁, K₁, eK₁, hS₁, _, hR₁⟩ := h₁; obtain ⟨_, eY₂, K₂, eK₂, hS₂, _, hR₂⟩ := h₂
    have hIdB := scTr (scSy hS₁) (scTr hX hS₂); have hId := idREncCoh eY₁ eY₂ eK₁ eK₂ hIdB
    have hc : ((sIso hS₁).hom ≫ (sIso hIdB).hom) ≫ (sIso hS₂).inv = (sIso hX).hom := by
      have h1 : (sIso hS₁).hom ≫ (sIso hIdB).hom = (sIso hX).hom ≫ (sIso hS₂).hom := presSExt
        (presSCmp (sPres hS₁) (sPres hIdB)) (presSCmp (sPres hX) (sPres hS₂))
      rw [h1, Category.assoc, (sIso hS₂).hom_inv_id, Category.comp_id]
    rw [← hc]; exact rcOnC (rcOnC hR₁ hId) (rcOnInv hR₂)
  | .sum A B, _, _, _, _, _, _, _, _, h₁, h₂, hX => by
    obtain ⟨_, _, _, _, hA₁, hB₁, hR₁⟩ := h₁; obtain ⟨_, _, _, _, hA₂, hB₂, hR₂⟩ := h₂
    have hI := iTyU A hA₁ hA₂ hX; have hK := iTyU B hB₁ hB₂ hX
    exact rcSTOn hR₁ (rcOnTS (smRCoh hX hI hK) (rcSy hR₂))
  | .zero, _, _, _, _, _, _, _, _, h₁, h₂, hX => let h₁' : RC _ (zrR _) := h₁
    let h₂' : RC _ (zrR _) := h₂; rcSTOn h₁' (rcOnTS (zrRCoh hX) (rcSy h₂'))
  | .one, _, _, _, _, _, _, _, _, h₁, h₂, hX => let h₁' : RC _ (tmR _) := h₁
    let h₂' : RC _ (tmR _) := h₂; rcSTOn h₁' (rcOnTS (tmRCoh hX) (rcSy h₂'))

/-- Uniqueness up to term coherence `TC` for interpreted terms `ITm t`. -/
theorem iTmU : ∀ (t : TmExpr) {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    {J₁ : RelCat X₁} {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {tm₁ : Trm J₁}
    {tm₂ : Trm J₂}, ITm t eX₁ eJ₁ tm₁ → ITm t eX₂ eJ₂ tm₂ → ∀ (hX : SC eX₁ eX₂)
    (hJ : RO (sIso hX).hom eJ₁ eJ₂), TC hX hJ tm₁ tm₂
  | .subst Γ Δ A a σ, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, _, _, f₁, hΓ₁, hΔ₁, hA₁, ha₁, hσ₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, _, f₂, hΓ₂, hΔ₂, hA₂, ha₂, hσ₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hΔ := iCtxU Δ hΔ₁ hΔ₂
    have hK := iTyU A hA₁ hA₂ hΓ; have hta := iTmU a ha₁ ha₂ hΓ hK
    obtain ⟨hΔ', hΓ', hc⟩ := iSubU σ hσ₁ hσ₂
    have hc' : f₁ ≫ (sIso hΓ).hom = (sIso hΔ).hom ≫ f₂ := by
      rw [sUniq hΓ' (sPres hΓ), sUniq hΔ' (sPres hΔ)]; exact hc
    have hSub := rcComm hΓ hΔ hK hc'
    exact tlU hl₁ hl₂ hΔ hSub (substTC hΓ hΔ hK hc' hSub hta) hX hJ
  | .var Γ A, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, hΓ₁, hA₁, hl₁⟩ := h₁; obtain ⟨_, _, _, _, hΓ₂, hA₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hK := iTyU A hA₁ hA₂ hΓ
    exact tlU hl₁ hl₂ (elCoh hΓ hK) _ (varTC hΓ hK) hX hJ
  | .lam Γ A B b, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, _, _, hΓ₁, hA₁, hB₁, hb₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, _, hΓ₂, hA₂, hB₂, hb₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hK := iTyU A hA₁ hA₂ hΓ
    have hG := iTyU B hB₁ hB₂ (elCoh hΓ hK); have hPi := piRCoh hΓ hK hG
    exact tlU hl₁ hl₂ hΓ hPi (lamTC hΓ hK hG (iTmU b hb₁ hb₂ (elCoh hΓ hK) hG) hPi) hX hJ
  | .app Γ A B f, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, _, _, hΓ₁, hA₁, hB₁, hf₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, _, hΓ₂, hA₂, hB₂, hf₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hK := iTyU A hA₁ hA₂ hΓ
    have hG := iTyU B hB₁ hB₂ (elCoh hΓ hK); have hPi := piRCoh hΓ hK hG
    exact tlU hl₁ hl₂ (elCoh hΓ hK) hG (appTC hΓ hK hG hPi (iTmU f hf₁ hf₂ hΓ hPi)) hX hJ
  | .pair Γ A B, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, _, hΓ₁, hA₁, hB₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, hΓ₂, hA₂, hB₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hK := iTyU A hA₁ hA₂ hΓ
    have hG := iTyU B hB₁ hB₂ (elCoh hΓ hK); have hSig := sgRCoh hΓ hK hG
    exact tlU hl₁ hl₂ (elCoh (elCoh hΓ hK) hG) _ (pairTC hΓ hK hG hSig) hX hJ
  | .recSigma Γ A B C c₀, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hΓ₁, hA₁, hB₁, hC₁, hc₀₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, _, _, _, hΓ₂, hA₂, hB₂, hC₂, hc₀₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hK := iTyU A hA₁ hA₂ hΓ
    have hG := iTyU B hB₁ hB₂ (elCoh hΓ hK); have hSig := sgRCoh hΓ hK hG
    have hC := iTyU C hC₁ hC₂ (elCoh hΓ hSig); have hEl := elCoh (elCoh hΓ hK) hG
    have hC₀ := rcComm2 hEl hC (sigComm hΓ hK hG hSig)
    exact tlU hl₁ hl₂ (elCoh hΓ hSig) hC
      (recSigTC hΓ hK hG hSig hC hC₀ (iTmU c₀ hc₀₁ hc₀₂ hEl hC₀)) hX hJ
  | .refl Γ A, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, eX₀₁, K₁, eK₁, hΓ₁, hA₁, hl₁⟩ := h₁
    obtain ⟨_, eX₀₂, K₂, eK₂, hΓ₂, hA₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hK := iTyU A hA₁ hA₂ hΓ
    have hEl := elCoh hΓ hK; have hEl₂ := elCoh hEl (rcComm hΓ hEl hK (elProj hΓ hK).symm)
    exact tlU hl₁ hl₂ hEl _ (reflTC hΓ hK hEl₂) hX hJ
  | .recId Γ A C c₀, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, eX₀₁, K₁, eK₁, _, _, _, hΓ₁, hA₁, hC₁, hc₀₁, hl₁⟩ := h₁
    obtain ⟨_, eX₀₂, K₂, eK₂, _, _, _, hΓ₂, hA₂, hC₂, hc₀₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hK := iTyU A hA₁ hA₂ hΓ; have hEl := elCoh hΓ hK
    have hEl₂ := elCoh hEl (rcComm hΓ hEl hK (elProj hΓ hK).symm)
    have hId := idREncCoh eX₀₁ eX₀₂ eK₁ eK₂ hEl₂; have hC := iTyU C hC₁ hC₂ (elCoh hEl₂ hId)
    have hC₀ := rcComm2 hEl hC (idComm hΓ hK hEl₂ hId)
    exact tlU hl₁ hl₂ (elCoh hEl₂ hId) hC
      (recIdTC hΓ hK hEl₂ hId hC hC₀ (iTmU c₀ hc₀₁ hc₀₂ hEl hC₀)) hX hJ
  | .inl Γ A B, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, _, hΓ₁, hA₁, hB₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, hΓ₂, hA₂, hB₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hI := iTyU A hA₁ hA₂ hΓ
    have hSum := smRCoh hΓ hI (iTyU B hB₁ hB₂ hΓ)
    exact tlU hl₁ hl₂ (elCoh hΓ hI) _ (inlTC hΓ hI hSum) hX hJ
  | .inr Γ A B, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, _, hΓ₁, hA₁, hB₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, hΓ₂, hA₂, hB₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hK := iTyU B hB₁ hB₂ hΓ
    have hSum := smRCoh hΓ (iTyU A hA₁ hA₂ hΓ) hK
    exact tlU hl₁ hl₂ (elCoh hΓ hK) _ (inrTC hΓ hK hSum) hX hJ
  | .recSum Γ A B C c₀ c₁, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hΓ₁, hA₁, hB₁, hC₁, hc₀₁, hc₁₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hΓ₂, hA₂, hB₂, hC₂, hc₀₂, hc₁₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hI := iTyU A hA₁ hA₂ hΓ; have hK := iTyU B hB₁ hB₂ hΓ
    have hSum := smRCoh hΓ hI hK; have hC := iTyU C hC₁ hC₂ (elCoh hΓ hSum)
    have hC₀ := rcComm2 (elCoh hΓ hI) hC (inlComm hΓ hI hSum)
    have hC₁ := rcComm2 (elCoh hΓ hK) hC (inrComm hΓ hK hSum)
    exact tlU hl₁ hl₂ (elCoh hΓ hSum) hC
      (recSumTC hΓ hI hK hSum hC hC₀ hC₁ (iTmU c₀ hc₀₁ hc₀₂ (elCoh hΓ hI) hC₀)
        (iTmU c₁ hc₁₁ hc₁₂ (elCoh hΓ hK) hC₁)) hX hJ
  | .recZero Γ C, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, hΓ₁, hC₁, hl₁⟩ := h₁; obtain ⟨_, _, _, _, hΓ₂, hC₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hZ := zrRCoh hΓ
    have hC := iTyU C hC₁ hC₂ (elCoh hΓ hZ)
    exact tlU hl₁ hl₂ (elCoh hΓ hZ) hC (recZeroTC hΓ hZ hC) hX hJ
  | .star Γ, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, hΓ₁, hl₁⟩ := h₁; obtain ⟨_, _, hΓ₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂
    exact tlU hl₁ hl₂ hΓ (tmRCoh hΓ) (starTC hΓ) hX hJ
  | .recOne Γ C c₀, _, _, _, _, _, _, _, _, _, _, h₁, h₂, hX, hJ => by
    obtain ⟨_, _, _, _, _, hΓ₁, hC₁, hc₀₁, hl₁⟩ := h₁
    obtain ⟨_, _, _, _, _, hΓ₂, hC₂, hc₀₂, hl₂⟩ := h₂
    have hΓ := iCtxU Γ hΓ₁ hΓ₂; have hOne := tmRCoh hΓ
    have hC := iTyU C hC₁ hC₂ (elCoh hΓ hOne)
    have hC₀ := rcComm (elCoh hΓ hOne) hΓ hC (starComm hΓ hOne)
    exact tlU hl₁ hl₂ (elCoh hΓ hOne) hC
      (recOneTC hΓ hOne hC hC₀ (iTmU c₀ hc₀₁ hc₀₂ hΓ hC₀)) hX hJ

end

/-- Exact `iSubU` commuting equation for specified `SC` equivalences `hX` and `hY`. -/
theorem iSubU_on {σ : SubExpr} {X₁ Y₁ X₂ Y₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁}
    {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂} {eY₂ : SEnc Y₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (h₁ : ISub σ eX₁ eY₁ f₁) (h₂ : ISub σ eX₂ eY₂ f₂) (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂) :
    f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂ := by
  obtain ⟨hX', hY', hc⟩ := iSubU σ h₁ h₂
  rwa [sUniq hX' (sPres hX), sUniq hY' (sPres hY)] at hc

/-! ### 3. Transport, canonical-equality, and eliminator setup lemmas -/

/-- Canonical schema equivalence between the two nested projections into `sigmaProd K G`. -/
theorem sigLift_sc {X₀ : SimplicialSchema.{0}} (eX₀ : SEnc X₀) {K : RelCat X₀} (eK : REnc K)
    {G : RelCat (elementsSchema K)} (eG : REnc G) :
    SC (eSE (eSE (eSE eX₀ eK) eG) (subE (elementsProj G ≫ elementsProj K) (sgR eK eG)))
      (eSE (eSE (eSE eX₀ eK) eG)
        (subE (elementsProj G) (subE (elementsProj K) (sgR eK eG)))) :=
  ⟨eqToIso (congrArg elementsSchema (substInstance_comp (elementsProj G) (elementsProj K)
      (sigmaProd K G))),
    presS_elEqToHom (eSE (eSE eX₀ eK) eG) _ _
      (substInstance_comp (elementsProj G) (elementsProj K) (sigmaProd K G))
      fun _ _ _ h ↦ by cases h; rfl⟩

/-- The forward morphism of `sIso (sigLift_sc eX₀ eK eG)` is the canonical `eqToHom`. -/
theorem sigLift_sc_eq {X₀ : SimplicialSchema.{0}} (eX₀ : SEnc X₀) {K : RelCat X₀}
    (eK : REnc K) {G : RelCat (elementsSchema K)} (eG : REnc G) :
    (sIso (sigLift_sc eX₀ eK eG)).hom = eqToHom (congrArg elementsSchema
      (substInstance_comp (elementsProj G) (elementsProj K) (sigmaProd K G))) :=
  (sUniq (sigLift_sc eX₀ eK eG) (presS_elEqToHom (eSE (eSE eX₀ eK) eG) _ _
    (substInstance_comp (elementsProj G) (elementsProj K) (sigmaProd K G))
    fun _ _ _ h ↦ by cases h; rfl)).symm

/-- Cancellation `(sIso (sigLift_sc eX₀ eK eG)).inv ≫ liftHom (proj G ≫ proj K) _ = sgL K G`. -/
theorem sigLift_inv_lift {X₀ : SimplicialSchema.{0}} (eX₀ : SEnc X₀) {K : RelCat X₀}
    (eK : REnc K) {G : RelCat (elementsSchema K)} (eG : REnc G) :
    (sIso (sigLift_sc eX₀ eK eG)).inv ≫
      liftHom (elementsProj G ≫ elementsProj K) (sigmaProd K G) = sgL K G := by
  rw [Iso.inv_comp_eq, sigLift_sc_eq eX₀ eK eG, sgL_def, ← Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp]

/-- Coherence of `sgL K G` with `liftHom (elementsProj G ≫ elementsProj K) (sigmaProd K G)`. -/
theorem sigLift_coh {X₀ : SimplicialSchema.{0}} (eX₀ : SEnc X₀) {K : RelCat X₀} (eK : REnc K)
    {G : RelCat (elementsSchema K)} (eG : REnc G)
    {C' : RelCat (elementsSchema (sigmaProd K G))} (eC : REnc C') :
    RO (sIso (sigLift_sc eX₀ eK eG)).hom
      (subE (liftHom (elementsProj G ≫ elementsProj K) (sigmaProd K G)) eC)
      (subE (sgL K G) eC) := by
  have h1 : (sIso (sigLift_sc eX₀ eK eG)).hom ≫ sgL K G =
      liftHom (elementsProj G ≫ elementsProj K) (sigmaProd K G) := by
    rw [← sigLift_inv_lift eX₀ eK eG, ← Category.assoc, (sIso _).hom_inv_id, Category.id_comp]
  rw [← h1]; exact rcSy (rcSC (sIso (sigLift_sc eX₀ eK eG)).hom (sgL K G) eC)

/-- Fiber-code equivalence for `Σ`-computation context substitution (`SgC K G C'`). -/
theorem sigComp_ty {X₀ : SimplicialSchema.{0}} (eX₀ : SEnc X₀) {K : RelCat X₀} (eK : REnc K)
    {G : RelCat (elementsSchema K)} (eG : REnc G)
    {C' : RelCat (elementsSchema (sigmaProd K G))} (eC : REnc C') :
    RC (subE (sectionHom (pairTrm K G) ≫ (sIso (sigLift_sc eX₀ eK eG)).inv)
        (subE (liftHom (elementsProj G ≫ elementsProj K) (sigmaProd K G)) eC))
      (sgE eC) := by
  have hEq : substInstance (sectionHom (pairTrm K G) ≫ (sIso (sigLift_sc eX₀ eK eG)).inv)
      (substInstance (liftHom (elementsProj G ≫ elementsProj K) (sigmaProd K G)) C') =
      SgC K G C' := by
    rw [← substInstance_comp (sectionHom (pairTrm K G) ≫ (sIso (sigLift_sc eX₀ eK eG)).inv)
        (liftHom (elementsProj G ≫ elementsProj K) (sigmaProd K G)) C',
      Category.assoc, sigLift_inv_lift eX₀ eK eG, substInstance_comp, ← SgC_def]
  exact ⟨eqToIso hEq, presREq hEq fun {A} hA v₁ v₂ hv ↦ by
    have hbase : liftHom (proj G ≫ proj K) (sigmaProd K G)
        ((sIso (sigLift_sc eX₀ eK eG)).inv (sec (pairTrm K G) A)) =
        sgL K G (sec (pairTrm K G) A) :=
      DFunLike.congr_fun (sigLift_inv_lift eX₀ eK eG) (sec (pairTrm K G) A)
    exact reEq eC _ _ hbase.symm hv.symm⟩

/-- Coherence of lifting along a composition `g ≫ f` with `liftHom g (subI f K) ≫ liftHom f K`. -/
theorem composeLiftCoh {X₀ Y₀ Z₀ : SimplicialSchema.{0}} (eZ₀ : SEnc Z₀) {K : RelCat X₀}
    (eK : REnc K) (f : Y₀ ⟶ X₀) (g : Z₀ ⟶ Y₀) :
    ∃ hEl : SC (eSE eZ₀ (subE g (subE f eK))) (eSE eZ₀ (subE (g ≫ f) eK)),
      liftHom g (substInstance f K) ≫ liftHom f K = (sIso hEl).hom ≫ liftHom (g ≫ f) K := by
  have hEl : SC (eSE eZ₀ (subE g (subE f eK))) (eSE eZ₀ (subE (g ≫ f) eK)) :=
    ⟨eqToIso (congrArg elementsSchema (substInstance_comp g f K).symm),
      presS_elEqToHom eZ₀ _ _ (substInstance_comp g f K).symm fun _ _ _ h ↦ by cases h; rfl⟩
  have hs : (sIso hEl).hom =
      eqToHom (congrArg elementsSchema (substInstance_comp g f K).symm) :=
    (sUniq hEl (presS_elEqToHom eZ₀ _ _ (substInstance_comp g f K).symm
      fun _ _ _ h ↦ by cases h; rfl)).symm
  refine ⟨hEl, ?_⟩
  rw [hs, liftHom_comp g f K, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Transport an `ISub` witness between equivalent context interpretations. -/
theorem subCast {σ : SubExpr} {Δ Γ : CtxExpr} {X X₀ Y Y₀ : SimplicialSchema.{0}}
    {eX : SEnc X} {eX₀ : SEnc X₀} {eY : SEnc Y} {eY₀ : SEnc Y₀} {f₀ : X₀ ⟶ Y₀}
    (hΔ : ICtx Δ X eX) (hΔ₀ : ICtx Δ X₀ eX₀) (hΓ : ICtx Γ Y eY) (hΓ₀ : ICtx Γ Y₀ eY₀)
    (hf₀ : ISub σ eX₀ eY₀ f₀) : ∃ f : X ⟶ Y, ISub σ eX eY f :=
  ⟨_, iSubCv hf₀ (iCtxU Δ hΔ hΔ₀) (iCtxU Γ hΓ₀ hΓ)⟩

/-- Transport an `ITy` witness between equivalent context interpretations. -/
theorem tyCast {A : TyExpr} {Γ : CtxExpr} {X X₀ : SimplicialSchema.{0}} {eX : SEnc X}
    {eX₀ : SEnc X₀} {K : RelCat X₀} {eK : REnc K} (hΓ : ICtx Γ X eX) (hΓ₀ : ICtx Γ X₀ eX₀)
    (hA₀ : ITy A eX₀ K eK) : ∃ (J : RelCat X) (eJ : REnc J), ITy A eX J eJ :=
  let hS := iCtxU Γ hΓ hΓ₀; ⟨_, _, iTyCv A hA₀ hS (rcRf _)⟩

/-- Transport an `ITm` witness between equivalent context and type interpretations. -/
theorem tmCast {t : TmExpr} {Γ : CtxExpr} {A : TyExpr} {X X₀ : SimplicialSchema.{0}}
    {eX : SEnc X} {eX₀ : SEnc X₀} {J : RelCat X} {K : RelCat X₀} {eJ : REnc J} {eK : REnc K}
    {tc : Trm K} (hΓ : ICtx Γ X eX) (hΓ₀ : ICtx Γ X₀ eX₀) (hA : ITy A eX J eJ)
    (hA₀ : ITy A eX₀ K eK) (htc : ITm t eX₀ eK tc) : ∃ tm : Trm J, ITm t eX eJ tm :=
  let hS := iCtxU Γ hΓ hΓ₀; let hR := iTyU A hA hA₀ hS
  let ⟨tm, htm⟩ := tcEx hS hR tc; ⟨tm, iTmCv htc hS hR htm⟩

/-- Generalized substitution-equality coherence from canonical witnesses. -/
theorem subEqCanon {σ τ : SubExpr} {X₁ Y₁ X₂ Y₂ X₀₁ Y₀₁ X₀₂ Y₀₂ : SimplicialSchema.{0}}
    {eX₁ : SEnc X₁} {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂} {eY₂ : SEnc Y₂}
    {eX₀₁ : SEnc X₀₁} {eY₀₁ : SEnc Y₀₁} {eX₀₂ : SEnc X₀₂} {eY₀₂ : SEnc Y₀₂}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {g₁ : X₀₁ ⟶ Y₀₁} {g₂ : X₀₂ ⟶ Y₀₂}
    (h₁ : ISub σ eX₁ eY₁ f₁) (h₂ : ISub τ eX₂ eY₂ f₂) (hc₁ : ISub σ eX₀₁ eY₀₁ g₁)
    (hc₂ : ISub τ eX₀₂ eY₀₂ g₂) (hX₀ : SC eX₀₁ eX₀₂) (hY₀ : SC eY₀₁ eY₀₂)
    (hcomm : g₁ ≫ (sIso hY₀).hom = (sIso hX₀).hom ≫ g₂) :
    ∀ (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂), f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂ := by
  intro hX hY; obtain ⟨hX₁, hY₁, c₁⟩ := iSubU σ h₁ hc₁; obtain ⟨hX₂, hY₂, c₂⟩ := iSubU τ hc₂ h₂
  have heX : (sIso hX).hom = (sIso hX₁).hom ≫ (sIso hX₀).hom ≫ (sIso hX₂).hom :=
    (sUniq hX (presSCmp (sPres hX₁) (presSCmp (sPres hX₀) (sPres hX₂)))).symm
  have heY : (sIso hY).hom = (sIso hY₁).hom ≫ (sIso hY₀).hom ≫ (sIso hY₂).hom :=
    (sUniq hY (presSCmp (sPres hY₁) (presSCmp (sPres hY₀) (sPres hY₂)))).symm
  calc f₁ ≫ (sIso hY).hom
      = (f₁ ≫ (sIso hY₁).hom) ≫ (sIso hY₀).hom ≫ (sIso hY₂).hom := by
          rw [heY, Category.assoc]
    _ = ((sIso hX₁).hom ≫ g₁) ≫ (sIso hY₀).hom ≫ (sIso hY₂).hom := by rw [c₁]
    _ = (sIso hX₁).hom ≫ (g₁ ≫ (sIso hY₀).hom) ≫ (sIso hY₂).hom := by
          simp only [Category.assoc]
    _ = (sIso hX₁).hom ≫ ((sIso hX₀).hom ≫ g₂) ≫ (sIso hY₂).hom := by rw [hcomm]
    _ = (sIso hX₁).hom ≫ (sIso hX₀).hom ≫ (g₂ ≫ (sIso hY₂).hom) := by
          simp only [Category.assoc]
    _ = (sIso hX₁).hom ≫ (sIso hX₀).hom ≫ (sIso hX₂).hom ≫ f₂ := by rw [c₂]
    _ = (sIso hX).hom ≫ f₂ := by rw [heX, Category.assoc, Category.assoc]

/-- Generalized substitution-equality coherence from identical canonical contexts. -/
theorem subEqId {σ τ : SubExpr} {X₁ Y₁ X₂ Y₂ X₀ Y₀ : SimplicialSchema.{0}} {eX₁ : SEnc X₁}
    {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂} {eY₂ : SEnc Y₂} {eX₀ : SEnc X₀} {eY₀ : SEnc Y₀}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {g₁ g₂ : X₀ ⟶ Y₀} (h₁ : ISub σ eX₁ eY₁ f₁)
    (h₂ : ISub τ eX₂ eY₂ f₂) (hc₁ : ISub σ eX₀ eY₀ g₁) (hc₂ : ISub τ eX₀ eY₀ g₂)
    (hg : g₁ = g₂) : ∀ (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂),
    f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂ :=
  subEqCanon h₁ h₂ hc₁ hc₂ (scRf eX₀) (scRf eY₀) (by
    rw [sIso_scRf, sIso_scRf, Category.comp_id, Category.id_comp, hg])

/-- Generalized type-equality coherence from canonical witnesses. -/
theorem tyEqCanon {A B : TyExpr} {X₁ X₂ X₀ : SimplicialSchema.{0}} {eX₁ : SEnc X₁}
    {eX₂ : SEnc X₂} {eX₀ : SEnc X₀} {J₁ : RelCat X₁} {J₂ : RelCat X₂} {K₁ K₂ : RelCat X₀}
    {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (h₁ : ITy A eX₁ J₁ eJ₁) (h₂ : ITy B eX₂ J₂ eJ₂) (hc₁ : ITy A eX₀ K₁ eK₁)
    (hc₂ : ITy B eX₀ K₂ eK₂) (hX₁₀ : SC eX₁ eX₀) (hX₀₂ : SC eX₀ eX₂) (hK : RC eK₁ eK₂) :
    ∀ (hX : SC eX₁ eX₂), RO (sIso hX).hom eJ₁ eJ₂ := fun hX ↦ by
  have hS : (sIso hX).hom = (sIso hX₁₀).hom ≫ (sIso hX₀₂).hom :=
    (sUniq hX (presSCmp (sPres hX₁₀) (sPres hX₀₂))).symm
  rw [hS]; exact rcOnC (rcOnTS (iTyU A h₁ hc₁ hX₁₀) hK) (iTyU B hc₂ h₂ hX₀₂)

/-- Generalized term-equality coherence from attribute-wise agreeing canonical tuples. -/
theorem tmEqCanon {t u : TmExpr} {X₁ X₂ X₀ : SimplicialSchema.{0}} {eX₁ : SEnc X₁}
    {eX₂ : SEnc X₂} {eX₀ : SEnc X₀} {J₁ : RelCat X₁} {J₂ : RelCat X₂} {K₁ K₂ : RelCat X₀}
    {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂} {tm₁ : Trm J₁}
    {tm₂ : Trm J₂} {tc₁ : Trm K₁} {tc₂ : Trm K₂} (h₁ : ITm t eX₁ eJ₁ tm₁)
    (h₂ : ITm u eX₂ eJ₂ tm₂) (hc₁ : ITm t eX₀ eK₁ tc₁) (hc₂ : ITm u eX₀ eK₂ tc₂)
    (hX₁₀ : SC eX₁ eX₀) (hX₀₂ : SC eX₀ eX₂) (hJ₁₀ : RO (sIso hX₁₀).hom eJ₁ eK₁)
    (hJ₀₂ : RO (sIso hX₀₂).hom eK₂ eJ₂)
    (htc : ∀ (A : X₀) (hA : IsAttr X₀ A), eK₁.enc hA (tc₁.app A) = eK₂.enc hA (tc₂.app A)) :
    ∀ (hX : SC eX₁ eX₂) (hJ : RO (sIso hX).hom eJ₁ eJ₂), TC hX hJ tm₁ tm₂ := fun hX hJ ↦ by
  have ht₁ := (tcIff hX₁₀ hJ₁₀ tm₁ tc₁).mp (iTmU t h₁ hc₁ hX₁₀ hJ₁₀)
  have ht₂ := (tcIff hX₀₂ hJ₀₂ tc₂ tm₂).mp (iTmU u hc₂ h₂ hX₀₂ hJ₀₂)
  have hS : (sIso hX).hom = (sIso hX₁₀).hom ≫ (sIso hX₀₂).hom :=
    (sUniq hX (presSCmp (sPres hX₁₀) (sPres hX₀₂))).symm
  rw [tcIff]; intro A hA
  refine (ht₁ A hA).trans ((htc _ ((sIso hX₁₀).hom.map_isAttr hA)).trans
    ((ht₂ ((sIso hX₁₀).hom A) ((sIso hX₁₀).hom.map_isAttr hA)).trans (reEq eJ₂ _ _ (by
      rw [← SimplicialSchemaHom.comp_apply, ← hS]) ?_)))
  generalize (sIso hX).hom = f at hS; subst hS; rfl

/-- Generalized term-equality congruence across canonical witnesses. -/
theorem tmEqCong {t u : TmExpr} {X₁ X₂ X₀₁ X₀₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁}
    {eX₂ : SEnc X₂} {eX₀₁ : SEnc X₀₁} {eX₀₂ : SEnc X₀₂} {J₁ : RelCat X₁} {J₂ : RelCat X₂}
    {K₁ : RelCat X₀₁} {K₂ : RelCat X₀₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {eK₁ : REnc K₁}
    {eK₂ : REnc K₂} {tm₁ : Trm J₁} {tm₂ : Trm J₂} {tc₁ : Trm K₁} {tc₂ : Trm K₂}
    (h₁ : ITm t eX₁ eJ₁ tm₁) (h₂ : ITm u eX₂ eJ₂ tm₂) (hc₁ : ITm t eX₀₁ eK₁ tc₁)
    (hc₂ : ITm u eX₀₂ eK₂ tc₂) (hX₁ : SC eX₁ eX₀₁) (hX₀ : SC eX₀₁ eX₀₂) (hX₂ : SC eX₀₂ eX₂)
    (hJ₁ : RO (sIso hX₁).hom eJ₁ eK₁) (hJ₀ : RO (sIso hX₀).hom eK₁ eK₂)
    (hJ₂ : RO (sIso hX₂).hom eK₂ eJ₂) (htc : TC hX₀ hJ₀ tc₁ tc₂) :
    ∀ (hX : SC eX₁ eX₂) (hJ : RO (sIso hX).hom eJ₁ eJ₂), TC hX hJ tm₁ tm₂ := fun hX hJ ↦ by
  have hX₁₂ := scTr hX₁ hX₀
  have hS₁₂ : (sIso hX₁₂).hom = (sIso hX₁).hom ≫ (sIso hX₀).hom := sIso_scTr hX₁ hX₀
  have hJ₁₂ : RO (sIso hX₁₂).hom eJ₁ eK₂ := by rw [hS₁₂]; exact rcOnC hJ₁ hJ₀
  exact tcTr hX hJ (tcTr hX₁₂ hJ₁₂ (iTmU t h₁ hc₁ hX₁ hJ₁) htc) (iTmU u hc₂ h₂ hX₂ hJ₂)

/-- Construct the minor-premise type interpretation for `Σ`-elimination from `ICtx`/`ITy`
witnesses. -/
theorem sigmaSetup_of {Γ : CtxExpr} {A B C : TyExpr} {X₀ : SimplicialSchema.{0}}
    {eX₀ : SEnc X₀} {K : RelCat X₀} {eK : REnc K} {G : RelCat (elementsSchema K)} {eG : REnc G}
    {C' : RelCat (elementsSchema (sigmaProd K G))} {eC : REnc C'}
    (hX₀ : ICtx Γ X₀ eX₀) (hA₀ : ITy A eX₀ K eK) (hB₀ : ITy B (eSE eX₀ eK) G eG)
    (hC₀ : ITy C (eSE eX₀ (sgR eK eG)) C' eC) :
    ITy (.subst (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
      (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
      (.eval (.ext (.ext Γ A) B)
        (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B)))
      (eSE (eSE eX₀ eK) eG) (SgC K G C') (sgE eC) := by
  have hEl₁ : ICtx (.ext Γ A) (El K) (eSE eX₀ eK) := ⟨_, _, _, _, hX₀, hA₀, rfl, HEq.rfl⟩
  have hEl₂ : ICtx (.ext (.ext Γ A) B) (El G) (eSE (eSE eX₀ eK) eG) :=
    ⟨_, _, _, _, hEl₁, hB₀, rfl, HEq.rfl⟩
  have hSig : ITy (.sigma A B) eX₀ (sigmaProd K G) (sgR eK eG) := ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
  have hSub : ISub (.comp (.proj Γ A) (.proj (.ext Γ A) B)) (eSE (eSE eX₀ eK) eG) eX₀
      (proj G ≫ proj K) :=
    ⟨_, _, _, _, _, _, proj G, proj K, ⟨_, _, G, eG, hEl₁, hB₀, slRf _ _ _⟩,
      ⟨_, _, K, eK, hX₀, hA₀, slRf _ _ _⟩, slRf _ _ _⟩
  have hLift : ISub (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
      (.comp (.proj Γ A) (.proj (.ext Γ A) B)))
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G ≫ proj K) (sgR eK eG))) (eSE eX₀ (sgR eK eG))
      (liftHom (proj G ≫ proj K) (sigmaProd K G)) :=
    ⟨_, _, _, _, _, _, _, hX₀, hEl₂, hSig, hSub, slRf _ _ _⟩
  have hE := sigLift_sc eX₀ eK eG
  have hSig₁ : ITy (.subst (.sigma A B) (.proj Γ A)) (eSE eX₀ eK)
      (subI (proj K) (sigmaProd K G)) (subE (proj K) (sgR eK eG)) :=
    ⟨_, _, proj K, _, _, ⟨_, eX₀, K, eK, hX₀, hA₀, slRf _ _ _⟩, hSig, rcRf _⟩
  have hSig₂ : ITy (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B))
      (eSE (eSE eX₀ eK) eG) (subI (proj G) (subI (proj K) (sigmaProd K G)))
      (subE (proj G) (subE (proj K) (sgR eK eG))) :=
    ⟨_, _, proj G, _, _, ⟨_, _, G, eG, hEl₁, hB₀, slRf _ _ _⟩, hSig₁, rcRf _⟩
  have hPair : ITm (.pair Γ A B) (eSE (eSE eX₀ eK) eG)
      (subE (proj G) (subE (proj K) (sgR eK eG))) (pairTrm K G) :=
    ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩
  have hEv₀ : ISub (.eval (.ext (.ext Γ A) B)
      (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B))
      (eSE (eSE eX₀ eK) eG)
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G) (subE (proj K) (sgR eK eG))))
      (sec (pairTrm K G)) :=
    ⟨_, _, _, _, pairTrm K G, hEl₂, hSig₂, hPair, slRf _ _ _⟩
  have hEv : ISub (.eval (.ext (.ext Γ A) B)
      (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B))
      (eSE (eSE eX₀ eK) eG)
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G ≫ proj K) (sgR eK eG)))
      (sec (pairTrm K G) ≫ (sIso hE).inv) := by
    have he := iSubCv hEv₀ (scRf _) (scSy hE)
    rwa [sIso_scRf, Category.id_comp, sIso_scSy hE] at he
  have hMid : ITy (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
      (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G ≫ proj K) (sgR eK eG)))
      (subI (liftHom (proj G ≫ proj K) (sigmaProd K G)) C')
      (subE (liftHom (proj G ≫ proj K) (sigmaProd K G)) eC) :=
    ⟨_, _, _, _, _, hLift, hC₀, rcRf _⟩
  exact ⟨_, _, _, _, _, hEv, hMid, rcSy (sigComp_ty eX₀ eK eG eC)⟩

/-- Extract canonical `Σ`-elimination setup from a context-and-motive interpretation. -/
theorem sigmaExtract {Γ : CtxExpr} {A B C : TyExpr} {X : SimplicialSchema.{0}} {eX : SEnc X}
    {C₁ : RelCat X} {eC₁ : REnc C₁} (hX : ICtx (.ext Γ (.sigma A B)) X eX)
    (hC₁ : ITy C eX C₁ eC₁) :
    ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K)
      (G : RelCat (elementsSchema K)) (eG : REnc G)
      (C₀ : RelCat (elementsSchema (sigmaProd K G))) (eC₀ : REnc C₀),
      ICtx Γ X₀ eX₀ ∧ ITy A eX₀ K eK ∧ ITy B (eSE eX₀ eK) G eG ∧
      ITy C (eSE eX₀ (sgR eK eG)) C₀ eC₀ ∧
      ITy (.subst (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
        (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
        (.eval (.ext (.ext Γ A) B)
          (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B)))
        (eSE (eSE eX₀ eK) eG) (SgC K G C₀) (sgE eC₀) := by
  obtain ⟨X₀, eX₀, S, eS, hX₀, hSig, rfl, h1⟩ := hX; cases h1
  obtain ⟨K, eK, G, eG, hA₀, hB₀, hRC⟩ := hSig
  have hElS := elCoh (scRf eX₀) (ro_id_of_rc eX₀ hRC)
  have hC₀ : ITy C (eSE eX₀ (sgR eK eG)) (subI (sIso (scSy hElS)).hom C₁)
      (subE (sIso (scSy hElS)).hom eC₁) := iTyCv C hC₁ (scSy hElS) (rcRf _)
  exact ⟨X₀, eX₀, K, eK, G, eG, _, _, hX₀, hA₀, hB₀, hC₀, sigmaSetup_of hX₀ hA₀ hB₀ hC₀⟩

/-- Canonical `Σ`-computation term interpretation for `recSigma tc₀`. -/
theorem sigmaComp_lhs {Γ : CtxExpr} {A B C : TyExpr} {c₀ : TmExpr} {X₀ : SimplicialSchema.{0}}
    {eX₀ : SEnc X₀} {K : RelCat X₀} {eK : REnc K} {G : RelCat (elementsSchema K)} {eG : REnc G}
    {C₀ : RelCat (elementsSchema (sigmaProd K G))} {eC₀ : REnc C₀} {tc₀ : Trm (SgC K G C₀)}
    (hX₀ : ICtx Γ X₀ eX₀) (hA₀ : ITy A eX₀ K eK) (hB₀ : ITy B (eSE eX₀ eK) G eG)
    (hC₀ : ITy C (eSE eX₀ (sgR eK eG)) C₀ eC₀)
    (htc₀ : ITm c₀ (eSE (eSE eX₀ eK) eG) (sgE eC₀) tc₀) :
    ∃ tm : Trm (SgC K G C₀),
      ITm (.subst (.ext (.ext (.ext Γ A) B) (.subst (.sigma A B)
          (.comp (.proj Γ A) (.proj (.ext Γ A) B)))) (.ext (.ext Γ A) B)
        (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
          (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
        (.subst (.ext Γ (.sigma A B)) (.ext (.ext (.ext Γ A) B)
            (.subst (.sigma A B) (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
          C (.recSigma Γ A B C c₀)
          (.lift Γ (.ext (.ext Γ A) B) (.sigma A B) (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
        (.eval (.ext (.ext Γ A) B)
          (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B)))
        (eSE (eSE eX₀ eK) eG) (sgE eC₀) tm ∧ tm = tc₀ := by
  have hEl₁ : ICtx (.ext Γ A) (El K) (eSE eX₀ eK) := ⟨_, _, _, _, hX₀, hA₀, rfl, HEq.rfl⟩
  have hEl₂ : ICtx (.ext (.ext Γ A) B) (El G) (eSE (eSE eX₀ eK) eG) :=
    ⟨_, _, _, _, hEl₁, hB₀, rfl, HEq.rfl⟩
  have hSig : ITy (.sigma A B) eX₀ (sigmaProd K G) (sgR eK eG) := ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
  have hElS : ICtx (.ext Γ (.sigma A B)) (El (sigmaProd K G)) (eSE eX₀ (sgR eK eG)) :=
    ⟨_, _, _, _, hX₀, hSig, rfl, HEq.rfl⟩
  have hSub : ISub (.comp (.proj Γ A) (.proj (.ext Γ A) B)) (eSE (eSE eX₀ eK) eG) eX₀
      (proj G ≫ proj K) :=
    ⟨_, _, _, _, _, _, proj G, proj K, ⟨_, _, G, eG, hEl₁, hB₀, slRf _ _ _⟩,
      ⟨_, _, K, eK, hX₀, hA₀, slRf _ _ _⟩, slRf _ _ _⟩
  have hLift : ISub (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
      (.comp (.proj Γ A) (.proj (.ext Γ A) B)))
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G ≫ proj K) (sgR eK eG))) (eSE eX₀ (sgR eK eG))
      (liftHom (proj G ≫ proj K) (sigmaProd K G)) :=
    ⟨_, _, _, _, _, _, _, hX₀, hEl₂, hSig, hSub, slRf _ _ _⟩
  have hE := sigLift_sc eX₀ eK eG
  have hSig₁ : ITy (.subst (.sigma A B) (.proj Γ A)) (eSE eX₀ eK)
      (subI (proj K) (sigmaProd K G)) (subE (proj K) (sgR eK eG)) :=
    ⟨_, _, proj K, _, _, ⟨_, eX₀, K, eK, hX₀, hA₀, slRf _ _ _⟩, hSig, rcRf _⟩
  have hSig₂ : ITy (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B))
      (eSE (eSE eX₀ eK) eG) (subI (proj G) (subI (proj K) (sigmaProd K G)))
      (subE (proj G) (subE (proj K) (sgR eK eG))) :=
    ⟨_, _, proj G, _, _, ⟨_, _, G, eG, hEl₁, hB₀, slRf _ _ _⟩, hSig₁, rcRf _⟩
  have hPair : ITm (.pair Γ A B) (eSE (eSE eX₀ eK) eG)
      (subE (proj G) (subE (proj K) (sgR eK eG))) (pairTrm K G) :=
    ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩
  have hEv₀ : ISub (.eval (.ext (.ext Γ A) B)
      (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B))
      (eSE (eSE eX₀ eK) eG)
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G) (subE (proj K) (sgR eK eG))))
      (sec (pairTrm K G)) :=
    ⟨_, _, _, _, pairTrm K G, hEl₂, hSig₂, hPair, slRf _ _ _⟩
  have hEv : ISub (.eval (.ext (.ext Γ A) B)
      (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B))
      (eSE (eSE eX₀ eK) eG)
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G ≫ proj K) (sgR eK eG)))
      (sec (pairTrm K G) ≫ (sIso hE).inv) := by
    have he := iSubCv hEv₀ (scRf _) (scSy hE)
    rwa [sIso_scRf, Category.id_comp, sIso_scSy hE] at he
  have hElLift : ICtx (.ext (.ext (.ext Γ A) B) (.subst (.sigma A B)
      (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
      (El (subI (proj G ≫ proj K) (sigmaProd K G)))
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G ≫ proj K) (sgR eK eG))) :=
    ⟨_, _, _, _, hEl₂, ⟨_, _, _, _, _, hSub, hSig, rcRf _⟩, rfl, HEq.rfl⟩
  have hRec : ITm (.recSigma Γ A B C c₀) (eSE eX₀ (sgR eK eG)) eC₀ (recSigma tc₀) :=
    ⟨_, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₀, tlRf _ _ _⟩
  have hMidTy : ITy (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
      (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G ≫ proj K) (sgR eK eG)))
      (subI (liftHom (proj G ≫ proj K) (sigmaProd K G)) C₀)
      (subE (liftHom (proj G ≫ proj K) (sigmaProd K G)) eC₀) :=
    ⟨_, _, _, _, _, hLift, hC₀, rcRf _⟩
  have hMidTm : ITm (.subst (.ext Γ (.sigma A B)) (.ext (.ext (.ext Γ A) B)
        (.subst (.sigma A B) (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
      C (.recSigma Γ A B C c₀)
      (.lift Γ (.ext (.ext Γ A) B) (.sigma A B) (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
      (eSE (eSE (eSE eX₀ eK) eG) (subE (proj G ≫ proj K) (sgR eK eG)))
      (subE (liftHom (proj G ≫ proj K) (sigmaProd K G)) eC₀)
      (substTrm (liftHom (proj G ≫ proj K) (sigmaProd K G)) (recSigma tc₀)) :=
    ⟨_, _, _, _, _, _, _, _, hElS, hElLift, hC₀, hRec, hLift, tlRf _ _ _⟩
  have hRaw : ITm (.subst (.ext (.ext (.ext Γ A) B) (.subst (.sigma A B)
        (.comp (.proj Γ A) (.proj (.ext Γ A) B)))) (.ext (.ext Γ A) B)
      (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
        (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
      (.subst (.ext Γ (.sigma A B)) (.ext (.ext (.ext Γ A) B)
          (.subst (.sigma A B) (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
        C (.recSigma Γ A B C c₀)
        (.lift Γ (.ext (.ext Γ A) B) (.sigma A B) (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
      (.eval (.ext (.ext Γ A) B)
        (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B)))
      (eSE (eSE eX₀ eK) eG)
      (subE (sec (pairTrm K G) ≫ (sIso hE).inv)
        (subE (liftHom (proj G ≫ proj K) (sigmaProd K G)) eC₀))
      (substTrm (sec (pairTrm K G) ≫ (sIso hE).inv)
        (substTrm (liftHom (proj G ≫ proj K) (sigmaProd K G)) (recSigma tc₀))) :=
    ⟨_, _, _, _, _, _, _, _, hElLift, hEl₂, hMidTy, hMidTm, hEv, tlRf _ _ _⟩
  have hTy := sigComp_ty eX₀ eK eG eC₀
  let eZ := eSE (eSE eX₀ eK) eG
  let lhs := substTrm (sec (pairTrm K G) ≫ (sIso hE).inv)
    (substTrm (liftHom (proj G ≫ proj K) (sigmaProd K G)) (recSigma tc₀))
  have hR := ro_id_of_rc eZ (rcSy hTy)
  obtain ⟨tm, htc⟩ := tcEx (scRf eZ) hR lhs
  refine ⟨tm, iTmCv hRaw (scRf eZ) hR htc, Trm.ext_on_attr fun e he ↦ (sgE eC₀).inj he ?_⟩
  have h1 := (tcIff (scRf eZ) hR tm lhs).mp htc e he
  have hs : (sIso (scRf eZ)).hom e = e := by rw [sIso_scRf]; rfl
  have hpt : liftHom (proj G ≫ proj K) (sigmaProd K G)
      ((sIso hE).inv (sec (pairTrm K G) ((sIso (scRf eZ)).hom e))) =
      sgL K G (sec (pairTrm K G) e) := by
    have hinv := sigLift_inv_lift eX₀ eK eG
    have hp := DFunLike.congr_fun hinv (sec (pairTrm K G) e)
    rw [hs]; exact hp
  have hrec : (recSigma tc₀).app (sgL K G (sec (pairTrm K G) e)) = tc₀.app e :=
    congrArg (fun u : Trm (SgC K G C₀) ↦ u.app e) (recSigma_comp tc₀)
  refine h1.trans (reEq eC₀ _ _ hpt ?_)
  change HEq ((recSigma tc₀).app (liftHom (proj G ≫ proj K) (sigmaProd K G)
      ((sIso hE).inv (sec (pairTrm K G) ((sIso (scRf eZ)).hom e))))) (tc₀.app e)
  rw [hpt, hrec]
  rfl

private theorem idBaseSetup {Γ : CtxExpr} {A : TyExpr} {X₀ : Sch} {eX₀ : SEnc X₀}
    {K : RelCat X₀} {eK : REnc K} (hX₀ : ICtx Γ X₀ eX₀) (hA₀ : ITy A eX₀ K eK) :
    ICtx (.ext Γ A) (El K) (eSE eX₀ eK) ∧
    ITy (.subst A (.proj Γ A)) (eSE eX₀ eK) (subI (proj K) K) (subE (proj K) eK) ∧
    ICtx (.ext (.ext Γ A) (.subst A (.proj Γ A))) (El (subI (proj K) K)) (idSE eX₀ eK) ∧
    ITy (.idTy A) (idSE eX₀ eK) (idInstance K) (idR K) ∧
    ISub (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)) (eSE eX₀ eK) (idSE eX₀ eK)
      (sec (genericVar K)) := by
  have hEl₁ : ICtx (.ext Γ A) (El K) (eSE eX₀ eK) := ⟨_, _, _, _, hX₀, hA₀, rfl, HEq.rfl⟩
  have hA₁ : ITy (.subst A (.proj Γ A)) (eSE eX₀ eK) (subI (proj K) K) (subE (proj K) eK) :=
    ⟨_, _, proj K, K, eK, ⟨_, eX₀, K, eK, hX₀, hA₀, slRf _ _ _⟩, hA₀, rcRf _⟩
  have hEl₂ : ICtx (.ext (.ext Γ A) (.subst A (.proj Γ A))) (El (subI (proj K) K))
      (idSE eX₀ eK) := ⟨_, _, _, _, hEl₁, hA₁, rfl, HEq.rfl⟩
  have hId : ITy (.idTy A) (idSE eX₀ eK) (idInstance K) (idR K) :=
    ⟨X₀, eX₀, K, eK, scRf _, hA₀, ro_refl _ _⟩
  have hEv₁ : ISub (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))
      (eSE eX₀ eK) (idSE eX₀ eK) (sec (genericVar K)) :=
    ⟨_, _, _, _, _, hEl₁, hA₁, ⟨_, _, _, _, hX₀, hA₀, tlRf _ _ _⟩, slRf _ _ _⟩
  exact ⟨hEl₁, hA₁, hEl₂, hId, hEv₁⟩

/-- Construct the minor-premise type interpretation for `Id`-elimination from `ICtx`/`ITy`
witnesses. -/
theorem idSetup_of {Γ : CtxExpr} {A C : TyExpr} {X₀ : SimplicialSchema.{0}} {eX₀ : SEnc X₀}
    {K : RelCat X₀} {eK : REnc K} {C' : RelCat (elementsSchema (idInstance K))} {eC : REnc C'}
    (hX₀ : ICtx Γ X₀ eX₀) (hA₀ : ITy A eX₀ K eK)
    (hC₀ : ITy C (eSE (idSE eX₀ eK) (idR K)) C' eC) :
    ITy (.subst (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
      (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
      (.eval (.ext Γ A) (.subst (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
        (.refl Γ A)))
      (eSE eX₀ eK) (IdC K C') (idE eC) := by
  obtain ⟨hEl₁, _, hEl₂, hId, hEv₁⟩ := idBaseSetup hX₀ hA₀
  have hLift : ISub (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
      (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
      (eSE (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K))) (eSE (idSE eX₀ eK) (idR K))
      (idL K) :=
    ⟨_, _, _, _, _, _, _, hEl₂, hEl₁, hId, hEv₁, slRf _ _ _⟩
  have hRefl : ITm (.refl Γ A) (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K)) (reflTrm K) :=
    ⟨_, _, _, _, hX₀, hA₀, tlRf _ _ _⟩
  have hEv₂ : ISub (.eval (.ext Γ A) (.subst (.idTy A)
      (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))) (.refl Γ A))
      (eSE eX₀ eK) (eSE (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K)))
      (sec (reflTrm K)) :=
    ⟨_, _, _, _, _, hEl₁, ⟨_, _, _, _, _, hEv₁, hId, rcRf _⟩, hRefl, slRf _ _ _⟩
  exact ⟨_, _, _, _, _, hEv₂, ⟨_, _, _, _, _, hLift, hC₀, rcRf _⟩, rcRf _⟩

/-- Extract canonical `Id`-elimination setup from a context-and-motive interpretation. -/
theorem idExtract {Γ : CtxExpr} {A C : TyExpr} {X : SimplicialSchema.{0}} {eX : SEnc X}
    {C₁ : RelCat X} {eC₁ : REnc C₁}
    (hX : ICtx (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A)) X eX)
    (hC₁ : ITy C eX C₁ eC₁) :
    ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (K : RelCat X₀) (eK : REnc K)
      (C₀ : RelCat (elementsSchema (idInstance K))) (eC₀ : REnc C₀),
      ICtx Γ X₀ eX₀ ∧ ITy A eX₀ K eK ∧
      ITy C (eSE (idSE eX₀ eK) (idR K)) C₀ eC₀ ∧
      ITy (.subst (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
        (.eval (.ext Γ A) (.subst (.idTy A)
          (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))) (.refl Γ A)))
        (eSE eX₀ eK) (IdC K C₀) (idE eC₀) := by
  obtain ⟨X₂, eX₂, J, eJ, hX₂, hIdTy, rfl, h1⟩ := hX; cases h1
  obtain ⟨X₁, eX₁, J₁, eJ₁, hX₁, hA₁', rfl, h2⟩ := hX₂; cases h2
  obtain ⟨X₀, eX₀, K, eK, hX₀, hA₀, rfl, h3⟩ := hX₁; cases h3
  obtain ⟨hEl₁, _, hEl₂, hId₀, _⟩ := idBaseSetup hX₀ hA₀
  have hEl₂' : ICtx (.ext (.ext Γ A) (.subst A (.proj Γ A))) (El J₁) (eSE (eSE eX₀ eK) eJ₁) :=
    ⟨_, _, _, _, hEl₁, hA₁', rfl, HEq.rfl⟩
  have hS_base : SC (eSE (eSE eX₀ eK) eJ₁) (idSE eX₀ eK) := iCtxU _ hEl₂' hEl₂
  have hRO := iTyU (.idTy A) hIdTy hId₀ hS_base
  have hElId := elCoh hS_base hRO
  have hC₀ : ITy C (eSE (idSE eX₀ eK) (idR K)) (subI (sIso (scSy hElId)).hom C₁)
      (subE (sIso (scSy hElId)).hom eC₁) := iTyCv C hC₁ (scSy hElId) (rcRf _)
  exact ⟨X₀, eX₀, K, eK, _, _, hX₀, hA₀, hC₀, idSetup_of hX₀ hA₀ hC₀⟩

/-- Canonical `Id`-computation term interpretation for `recId tc₀`. -/
theorem idComp_lhs {Γ : CtxExpr} {A C : TyExpr} {c₀ : TmExpr} {X₀ : SimplicialSchema.{0}}
    {eX₀ : SEnc X₀} {K : RelCat X₀} {eK : REnc K}
    {C₀ : RelCat (elementsSchema (idInstance K))} {eC₀ : REnc C₀} {tc₀ : Trm (IdC K C₀)}
    (hX₀ : ICtx Γ X₀ eX₀) (hA₀ : ITy A eX₀ K eK)
    (hC₀ : ITy C (eSE (idSE eX₀ eK) (idR K)) C₀ eC₀)
    (htc₀ : ITm c₀ (eSE eX₀ eK) (idE eC₀) tc₀) :
    ITm (.subst (.ext (.ext Γ A) (.subst (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))) (.ext Γ A)
      (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
      (.subst (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A))
        (.ext (.ext Γ A) (.subst (.idTy A)
          (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))) C (.recId Γ A C c₀)
        (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
          (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
      (.eval (.ext Γ A) (.subst (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))) (.refl Γ A)))
      (eSE eX₀ eK) (idE eC₀) tc₀ := by
  obtain ⟨hEl₁, _, hEl₂, hId, hEv₁⟩ := idBaseSetup hX₀ hA₀
  have hElId : ICtx (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A))
      (El (idInstance K)) (eSE (idSE eX₀ eK) (idR K)) :=
    ⟨_, _, _, _, hEl₂, hId, rfl, HEq.rfl⟩
  have hIdSub : ITy (.subst (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
      (eSE eX₀ eK) (subI (sec (genericVar K)) (idInstance K))
      (subE (sec (genericVar K)) (idR K)) :=
    ⟨_, _, _, _, _, hEv₁, hId, rcRf _⟩
  have hElEv : ICtx (.ext (.ext Γ A) (.subst (.idTy A)
      (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
      (El (subI (sec (genericVar K)) (idInstance K)))
      (eSE (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K))) :=
    ⟨_, _, _, _, hEl₁, hIdSub, rfl, HEq.rfl⟩
  have hLift : ISub (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
      (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
      (eSE (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K))) (eSE (idSE eX₀ eK) (idR K))
      (idL K) :=
    ⟨_, _, _, _, _, _, _, hEl₂, hEl₁, hId, hEv₁, slRf _ _ _⟩
  have hRefl : ITm (.refl Γ A) (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K)) (reflTrm K) :=
    ⟨_, _, _, _, hX₀, hA₀, tlRf _ _ _⟩
  have hEv₂ : ISub (.eval (.ext Γ A) (.subst (.idTy A)
      (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))) (.refl Γ A))
      (eSE eX₀ eK) (eSE (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K)))
      (sec (reflTrm K)) :=
    ⟨_, _, _, _, _, hEl₁, hIdSub, hRefl, slRf _ _ _⟩
  have hRec : ITm (.recId Γ A C c₀) (eSE (idSE eX₀ eK) (idR K)) eC₀ (recId tc₀) :=
    ⟨_, _, _, _, _, _, _, hX₀, hA₀, hC₀, htc₀, tlRf _ _ _⟩
  have hMidTy : ITy (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
      (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
      (eSE (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K)))
      (subI (idL K) C₀) (subE (idL K) eC₀) :=
    ⟨_, _, _, _, _, hLift, hC₀, rcRf _⟩
  have hMidTm : ITm (.subst (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A))
      (.ext (.ext Γ A) (.subst (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))) C (.recId Γ A C c₀)
      (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
      (eSE (eSE eX₀ eK) (subE (sec (genericVar K)) (idR K)))
      (subE (idL K) eC₀) (substTrm (idL K) (recId tc₀)) :=
    ⟨_, _, _, _, _, _, _, _, hElId, hElEv, hC₀, hRec, hLift, tlRf _ _ _⟩
  have hLhs : ITm (.subst (.ext (.ext Γ A) (.subst (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))) (.ext Γ A)
      (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
      (.subst (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A))
        (.ext (.ext Γ A) (.subst (.idTy A)
          (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))) C (.recId Γ A C c₀)
        (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
          (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
      (.eval (.ext Γ A) (.subst (.idTy A)
        (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))) (.refl Γ A)))
      (eSE eX₀ eK) (idE eC₀)
      (substTrm (sec (reflTrm K)) (substTrm (idL K) (recId tc₀))) :=
    ⟨_, _, _, _, _, _, _, _, hElEv, hEl₁, hMidTy, hMidTm, hEv₂, tlRf _ _ _⟩
  rwa [recId_comp] at hLhs

/-- Construct the left and right minor-premise type interpretations for `+`-elimination. -/
theorem sumSetup_of {Γ : CtxExpr} {A B C : TyExpr} {X₀ : SimplicialSchema.{0}} {eX₀ : SEnc X₀}
    {I K : RelCat X₀} {eI : REnc I} {eK : REnc K}
    {C' : RelCat (elementsSchema (sumInstance I K))} {eC : REnc C'}
    (hX₀ : ICtx Γ X₀ eX₀) (hA₀ : ITy A eX₀ I eI) (hB₀ : ITy B eX₀ K eK)
    (hC₀ : ITy C (eSE eX₀ (smR eI eK)) C' eC) :
    ITy (.subst (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
      (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B)))
      (eSE eX₀ eI) (IlC I K C') (ilE eC) ∧
    ITy (.subst (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
      (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B)))
      (eSE eX₀ eK) (IrC I K C') (irE eC) := by
  have hElI : ICtx (.ext Γ A) (El I) (eSE eX₀ eI) := ⟨_, _, _, _, hX₀, hA₀, rfl, HEq.rfl⟩
  have hElK : ICtx (.ext Γ B) (El K) (eSE eX₀ eK) := ⟨_, _, _, _, hX₀, hB₀, rfl, HEq.rfl⟩
  have hSum : ITy (.sum A B) eX₀ (sumInstance I K) (smR eI eK) :=
    ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
  have hProjI : ISub (.proj Γ A) (eSE eX₀ eI) eX₀ (proj I) :=
    ⟨_, eX₀, I, eI, hX₀, hA₀, slRf _ _ _⟩
  have hProjK : ISub (.proj Γ B) (eSE eX₀ eK) eX₀ (proj K) :=
    ⟨_, eX₀, K, eK, hX₀, hB₀, slRf _ _ _⟩
  have hLiftI : ISub (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A))
      (eSE (eSE eX₀ eI) (subE (proj I) (smR eI eK))) (eSE eX₀ (smR eI eK)) (slL I K) :=
    ⟨_, _, _, _, _, _, _, hX₀, hElI, hSum, hProjI, slRf _ _ _⟩
  have hLiftK : ISub (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B))
      (eSE (eSE eX₀ eK) (subE (proj K) (smR eI eK))) (eSE eX₀ (smR eI eK)) (slR I K) :=
    ⟨_, _, _, _, _, _, _, hX₀, hElK, hSum, hProjK, slRf _ _ _⟩
  have hInl : ITm (.inl Γ A B) (eSE eX₀ eI) (subE (proj I) (smR eI eK)) (inlTrm I K) :=
    ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩
  have hInr : ITm (.inr Γ A B) (eSE eX₀ eK) (subE (proj K) (smR eI eK)) (inrTrm I K) :=
    ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩
  have hEvI : ISub (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B))
      (eSE eX₀ eI) (eSE (eSE eX₀ eI) (subE (proj I) (smR eI eK))) (sec (inlTrm I K)) :=
    ⟨_, _, _, _, _, hElI, ⟨_, _, _, _, _, hProjI, hSum, rcRf _⟩, hInl, slRf _ _ _⟩
  have hEvK : ISub (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B))
      (eSE eX₀ eK) (eSE (eSE eX₀ eK) (subE (proj K) (smR eI eK))) (sec (inrTrm I K)) :=
    ⟨_, _, _, _, _, hElK, ⟨_, _, _, _, _, hProjK, hSum, rcRf _⟩, hInr, slRf _ _ _⟩
  exact ⟨⟨_, _, _, _, _, hEvI, ⟨_, _, _, _, _, hLiftI, hC₀, rcRf _⟩, rcRf _⟩,
         ⟨_, _, _, _, _, hEvK, ⟨_, _, _, _, _, hLiftK, hC₀, rcRf _⟩, rcRf _⟩⟩

/-- Extract canonical `+`-elimination setup from a context-and-motive interpretation. -/
theorem sumExtract {Γ : CtxExpr} {A B C : TyExpr} {X : SimplicialSchema.{0}} {eX : SEnc X}
    {C₁ : RelCat X} {eC₁ : REnc C₁} (hX : ICtx (.ext Γ (.sum A B)) X eX)
    (hC₁ : ITy C eX C₁ eC₁) :
    ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀) (I K : RelCat X₀) (eI : REnc I) (eK : REnc K)
      (C₀ : RelCat (elementsSchema (sumInstance I K))) (eC₀ : REnc C₀),
      ICtx Γ X₀ eX₀ ∧ ITy A eX₀ I eI ∧ ITy B eX₀ K eK ∧
      ITy C (eSE eX₀ (smR eI eK)) C₀ eC₀ ∧
      ITy (.subst (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
        (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B)))
        (eSE eX₀ eI) (IlC I K C₀) (ilE eC₀) ∧
      ITy (.subst (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
        (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B)))
        (eSE eX₀ eK) (IrC I K C₀) (irE eC₀) := by
  obtain ⟨X₀, eX₀, S, eS, hX₀, hSum, rfl, h1⟩ := hX; cases h1
  obtain ⟨I, K, eI, eK, hA₀, hB₀, hRC⟩ := hSum
  have hElS := elCoh (scRf eX₀) (ro_id_of_rc eX₀ hRC)
  have hC₀ : ITy C (eSE eX₀ (smR eI eK)) (subI (sIso (scSy hElS)).hom C₁)
      (subE (sIso (scSy hElS)).hom eC₁) := iTyCv C hC₁ (scSy hElS) (rcRf _)
  obtain ⟨hL, hR⟩ := sumSetup_of hX₀ hA₀ hB₀ hC₀
  exact ⟨X₀, eX₀, I, K, eI, eK, _, _, hX₀, hA₀, hB₀, hC₀, hL, hR⟩

/-- Canonical left `+`-computation term interpretation for `recSum tc₀ tc₁`. -/
theorem sumCompLeft_lhs {Γ : CtxExpr} {A B C : TyExpr} {c₀ c₁ : TmExpr}
    {X₀ : SimplicialSchema.{0}} {eX₀ : SEnc X₀} {I K : RelCat X₀} {eI : REnc I} {eK : REnc K}
    {C₀ : RelCat (elementsSchema (sumInstance I K))} {eC₀ : REnc C₀}
    {tc₀ : Trm (IlC I K C₀)} {tc₁ : Trm (IrC I K C₀)}
    (hX₀ : ICtx Γ X₀ eX₀) (hA₀ : ITy A eX₀ I eI) (hB₀ : ITy B eX₀ K eK)
    (hC₀ : ITy C (eSE eX₀ (smR eI eK)) C₀ eC₀)
    (htc₀ : ITm c₀ (eSE eX₀ eI) (ilE eC₀) tc₀) (htc₁ : ITm c₁ (eSE eX₀ eK) (irE eC₀) tc₁) :
    ITm (.subst (.ext (.ext Γ A) (.subst (.sum A B) (.proj Γ A))) (.ext Γ A)
      (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
      (.subst (.ext Γ (.sum A B)) (.ext (.ext Γ A) (.subst (.sum A B) (.proj Γ A)))
        C (.recSum Γ A B C c₀ c₁) (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
      (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B)))
      (eSE eX₀ eI) (ilE eC₀) tc₀ := by
  have hElI : ICtx (.ext Γ A) (El I) (eSE eX₀ eI) := ⟨_, _, _, _, hX₀, hA₀, rfl, HEq.rfl⟩
  have hSum : ITy (.sum A B) eX₀ (sumInstance I K) (smR eI eK) :=
    ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
  have hElS : ICtx (.ext Γ (.sum A B)) (El (sumInstance I K)) (eSE eX₀ (smR eI eK)) :=
    ⟨_, _, _, _, hX₀, hSum, rfl, HEq.rfl⟩
  have hProjI : ISub (.proj Γ A) (eSE eX₀ eI) eX₀ (proj I) :=
    ⟨_, eX₀, I, eI, hX₀, hA₀, slRf _ _ _⟩
  have hSumI : ITy (.subst (.sum A B) (.proj Γ A)) (eSE eX₀ eI)
      (subI (proj I) (sumInstance I K)) (subE (proj I) (smR eI eK)) :=
    ⟨_, _, _, _, _, hProjI, hSum, rcRf _⟩
  have hElL : ICtx (.ext (.ext Γ A) (.subst (.sum A B) (.proj Γ A)))
      (El (subI (proj I) (sumInstance I K))) (eSE (eSE eX₀ eI) (subE (proj I) (smR eI eK))) :=
    ⟨_, _, _, _, hElI, hSumI, rfl, HEq.rfl⟩
  have hLiftI : ISub (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A))
      (eSE (eSE eX₀ eI) (subE (proj I) (smR eI eK))) (eSE eX₀ (smR eI eK)) (slL I K) :=
    ⟨_, _, _, _, _, _, _, hX₀, hElI, hSum, hProjI, slRf _ _ _⟩
  have hInl : ITm (.inl Γ A B) (eSE eX₀ eI) (subE (proj I) (smR eI eK)) (inlTrm I K) :=
    ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩
  have hEvI : ISub (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B))
      (eSE eX₀ eI) (eSE (eSE eX₀ eI) (subE (proj I) (smR eI eK))) (sec (inlTrm I K)) :=
    ⟨_, _, _, _, _, hElI, hSumI, hInl, slRf _ _ _⟩
  have hRec : ITm (.recSum Γ A B C c₀ c₁) (eSE eX₀ (smR eI eK)) eC₀ (recSum tc₀ tc₁) :=
    ⟨_, _, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₀, htc₁, tlRf _ _ _⟩
  have hMidTy : ITy (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
      (eSE (eSE eX₀ eI) (subE (proj I) (smR eI eK)))
      (subI (slL I K) C₀) (subE (slL I K) eC₀) := ⟨_, _, _, _, _, hLiftI, hC₀, rcRf _⟩
  have hMidTm : ITm (.subst (.ext Γ (.sum A B)) (.ext (.ext Γ A) (.subst (.sum A B) (.proj Γ A)))
        C (.recSum Γ A B C c₀ c₁) (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
      (eSE (eSE eX₀ eI) (subE (proj I) (smR eI eK)))
      (subE (slL I K) eC₀) (substTrm (slL I K) (recSum tc₀ tc₁)) :=
    ⟨_, _, _, _, _, _, _, _, hElS, hElL, hC₀, hRec, hLiftI, tlRf _ _ _⟩
  have hLhs : ITm (.subst (.ext (.ext Γ A) (.subst (.sum A B) (.proj Γ A))) (.ext Γ A)
      (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
      (.subst (.ext Γ (.sum A B)) (.ext (.ext Γ A) (.subst (.sum A B) (.proj Γ A)))
        C (.recSum Γ A B C c₀ c₁) (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
      (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B)))
      (eSE eX₀ eI) (ilE eC₀)
      (substTrm (sec (inlTrm I K)) (substTrm (slL I K) (recSum tc₀ tc₁))) :=
    ⟨_, _, _, _, _, _, _, _, hElL, hElI, hMidTy, hMidTm, hEvI, tlRf _ _ _⟩
  rwa [recSum_inl] at hLhs

/-- Canonical right `+`-computation term interpretation for `recSum tc₀ tc₁`. -/
theorem sumCompRight_lhs {Γ : CtxExpr} {A B C : TyExpr} {c₀ c₁ : TmExpr}
    {X₀ : SimplicialSchema.{0}} {eX₀ : SEnc X₀} {I K : RelCat X₀} {eI : REnc I} {eK : REnc K}
    {C₀ : RelCat (elementsSchema (sumInstance I K))} {eC₀ : REnc C₀}
    {tc₀ : Trm (IlC I K C₀)} {tc₁ : Trm (IrC I K C₀)}
    (hX₀ : ICtx Γ X₀ eX₀) (hA₀ : ITy A eX₀ I eI) (hB₀ : ITy B eX₀ K eK)
    (hC₀ : ITy C (eSE eX₀ (smR eI eK)) C₀ eC₀)
    (htc₀ : ITm c₀ (eSE eX₀ eI) (ilE eC₀) tc₀) (htc₁ : ITm c₁ (eSE eX₀ eK) (irE eC₀) tc₁) :
    ITm (.subst (.ext (.ext Γ B) (.subst (.sum A B) (.proj Γ B))) (.ext Γ B)
      (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
      (.subst (.ext Γ (.sum A B)) (.ext (.ext Γ B) (.subst (.sum A B) (.proj Γ B)))
        C (.recSum Γ A B C c₀ c₁) (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
      (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B)))
      (eSE eX₀ eK) (irE eC₀) tc₁ := by
  have hElK : ICtx (.ext Γ B) (El K) (eSE eX₀ eK) := ⟨_, _, _, _, hX₀, hB₀, rfl, HEq.rfl⟩
  have hSum : ITy (.sum A B) eX₀ (sumInstance I K) (smR eI eK) :=
    ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
  have hElS : ICtx (.ext Γ (.sum A B)) (El (sumInstance I K)) (eSE eX₀ (smR eI eK)) :=
    ⟨_, _, _, _, hX₀, hSum, rfl, HEq.rfl⟩
  have hProjK : ISub (.proj Γ B) (eSE eX₀ eK) eX₀ (proj K) :=
    ⟨_, eX₀, K, eK, hX₀, hB₀, slRf _ _ _⟩
  have hSumK : ITy (.subst (.sum A B) (.proj Γ B)) (eSE eX₀ eK)
      (subI (proj K) (sumInstance I K)) (subE (proj K) (smR eI eK)) :=
    ⟨_, _, _, _, _, hProjK, hSum, rcRf _⟩
  have hElR : ICtx (.ext (.ext Γ B) (.subst (.sum A B) (.proj Γ B)))
      (El (subI (proj K) (sumInstance I K))) (eSE (eSE eX₀ eK) (subE (proj K) (smR eI eK))) :=
    ⟨_, _, _, _, hElK, hSumK, rfl, HEq.rfl⟩
  have hLiftK : ISub (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B))
      (eSE (eSE eX₀ eK) (subE (proj K) (smR eI eK))) (eSE eX₀ (smR eI eK)) (slR I K) :=
    ⟨_, _, _, _, _, _, _, hX₀, hElK, hSum, hProjK, slRf _ _ _⟩
  have hInr : ITm (.inr Γ A B) (eSE eX₀ eK) (subE (proj K) (smR eI eK)) (inrTrm I K) :=
    ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩
  have hEvK : ISub (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B))
      (eSE eX₀ eK) (eSE (eSE eX₀ eK) (subE (proj K) (smR eI eK))) (sec (inrTrm I K)) :=
    ⟨_, _, _, _, _, hElK, hSumK, hInr, slRf _ _ _⟩
  have hRec : ITm (.recSum Γ A B C c₀ c₁) (eSE eX₀ (smR eI eK)) eC₀ (recSum tc₀ tc₁) :=
    ⟨_, _, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₀, htc₁, tlRf _ _ _⟩
  have hMidTy : ITy (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
      (eSE (eSE eX₀ eK) (subE (proj K) (smR eI eK)))
      (subI (slR I K) C₀) (subE (slR I K) eC₀) := ⟨_, _, _, _, _, hLiftK, hC₀, rcRf _⟩
  have hMidTm : ITm (.subst (.ext Γ (.sum A B)) (.ext (.ext Γ B) (.subst (.sum A B) (.proj Γ B)))
        C (.recSum Γ A B C c₀ c₁) (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
      (eSE (eSE eX₀ eK) (subE (proj K) (smR eI eK)))
      (subE (slR I K) eC₀) (substTrm (slR I K) (recSum tc₀ tc₁)) :=
    ⟨_, _, _, _, _, _, _, _, hElS, hElR, hC₀, hRec, hLiftK, tlRf _ _ _⟩
  have hLhs : ITm (.subst (.ext (.ext Γ B) (.subst (.sum A B) (.proj Γ B))) (.ext Γ B)
      (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
      (.subst (.ext Γ (.sum A B)) (.ext (.ext Γ B) (.subst (.sum A B) (.proj Γ B)))
        C (.recSum Γ A B C c₀ c₁) (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
      (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B)))
      (eSE eX₀ eK) (irE eC₀)
      (substTrm (sec (inrTrm I K)) (substTrm (slR I K) (recSum tc₀ tc₁))) :=
    ⟨_, _, _, _, _, _, _, _, hElR, hElK, hMidTy, hMidTm, hEvK, tlRf _ _ _⟩
  rwa [recSum_inr] at hLhs

/-- Construct the premise type interpretation for `1`-elimination from `ICtx`/`ITy` witnesses. -/
theorem oneSetup_of {Γ : CtxExpr} {C : TyExpr} {X₀ : SimplicialSchema.{0}} {eX₀ : SEnc X₀}
    {C' : RelCat (elementsSchema (terminalInstance X₀))} {eC : REnc C'}
    (hX₀ : ICtx Γ X₀ eX₀) (hC₀ : ITy C (eSE eX₀ (tmR X₀)) C' eC) :
    ITy (.subst C (.eval Γ .one (.star Γ))) eX₀ (substInstance (sectionHom (starTrm X₀)) C')
      (subE (sectionHom (starTrm X₀)) eC) :=
  ⟨_, _, _, _, _, ⟨_, _, _, _, _, hX₀, rcRf _, ⟨_, _, hX₀, tlRf _ _ _⟩, slRf _ _ _⟩, hC₀,
    rcRf _⟩

/-- Extract canonical `1`-elimination setup from a context-and-motive interpretation. -/
theorem oneExtract {Γ : CtxExpr} {C : TyExpr} {X : SimplicialSchema.{0}} {eX : SEnc X}
    {C₁ : RelCat X} {eC₁ : REnc C₁} (hX : ICtx (.ext Γ .one) X eX)
    (hC₁ : ITy C eX C₁ eC₁) :
    ∃ (X₀ : SimplicialSchema.{0}) (eX₀ : SEnc X₀)
      (C₀ : RelCat (elementsSchema (terminalInstance X₀))) (eC₀ : REnc C₀),
      ICtx Γ X₀ eX₀ ∧ ITy C (eSE eX₀ (tmR X₀)) C₀ eC₀ ∧
      ITy (.subst C (.eval Γ .one (.star Γ))) eX₀ (substInstance (sectionHom (starTrm X₀)) C₀)
        (subE (sectionHom (starTrm X₀)) eC₀) := by
  obtain ⟨X₀, eX₀, U, eU, hX₀, hOne, rfl, h1⟩ := hX; cases h1
  have hRC : RC eU (tmR X₀) := hOne
  have hElU := elCoh (scRf eX₀) (ro_id_of_rc eX₀ hRC)
  have hC₀ : ITy C (eSE eX₀ (tmR X₀)) (subI (sIso (scSy hElU)).hom C₁)
      (subE (sIso (scSy hElU)).hom eC₁) := iTyCv C hC₁ (scSy hElU) (rcRf _)
  exact ⟨X₀, eX₀, _, _, hX₀, hC₀, oneSetup_of hX₀ hC₀⟩

end Papers.arxiv_1406_6268.TypeTheory

end
