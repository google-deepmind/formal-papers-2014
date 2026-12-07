module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v3 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1406_6268.Interpretation

/-!
# Soundness of the Simplicial Database Model

Formalization of Theorem 1 (Section 3.7, lines 1104–1107) and the model consistency
corollaries for Forssell, Gylterud, and Spivak, *Type theoretical databases* (`arXiv:1406.6268v3`,
`database-model.tex`).

Every well-formed context, substitution, type, and term admits a semantic interpretation in
simplicial schemas, display maps, relational instances, and full tuples, and every judgemental
equality (`CtxEq`, `SubEq`, `TyEq`, `TmEq`) is preserved up to canonical code-preserving
isomorphism (`SC`, `RO`, `TC`).

## Main declarations

* **Structural soundness**: `ctxWf_sound`, `subWf_sound`, `tyWf_sound`, `tmWf_sound`,
  `ctxEq_sound`, `subEq_sound`, `tyEq_sound`, `tmEq_sound`.
* **Chosen semantic interpretation functions**: `interpCtx`, `interpCtxEnc`, `interpSub`,
  `interpTy`, `interpTyEnc`, `interpTm`, together with `interpCtx_sound`, `interpSub_sound`,
  `interpTy_sound`, `interpTm_sound`.
* **Soundness theorem (Theorem 1)**: `ctxEq_interp_sound`, `subEq_interp_sound`,
  `tyEq_interp_sound`, `tmEq_interp_sound`, `typeTheory_soundness`.
* **Consistency corollaries**: `empty_type_uninhabited_in_delta`,
  `true_and_false_distinct_in_delta`, `empty_type_not_eq_unit_in_delta`.

## Source correspondence

* Section 3.7, Theorem 1 (`database-model.tex`, lines 1104–1107):
  `typeTheory_soundness` (covering all 8 judgement forms `CtxWf`, `SubWf`, `TyWf`, `TmWf`,
  `CtxEq`, `SubEq`, `TyEq`, `TmEq`).
-/

public section

namespace Papers.arxiv_1406_6268.TypeTheory

open Papers.arxiv_1406_6268 CategoryTheory

private abbrev Sch := SimplicialSchema.{0}
private abbrev El {X : Sch} (J : RelCat X) := elementsSchema J
private abbrev subI {X Y : Sch} (f : X ⟶ Y) (J : RelCat Y) := substInstance f J
private abbrev proj {X : Sch} (J : RelCat X) := elementsProj J
private abbrev sec {X : Sch} {I : RelCat X} (t : Trm I) := sectionHom t

private theorem iCtx_delta (n : ℕ) : ICtx (.delta n) (simplexSchema n) (dSE n) :=
  ⟨rfl, HEq.rfl⟩

private theorem iCtx_ext {Γ : CtxExpr} {A : TyExpr} {X : Sch} {eX : SEnc X} {J : RelCat X}
    {eJ : REnc J} (hΓ : ICtx Γ X eX) (hA : ITy A eX J eJ) :
    ICtx (.ext Γ A) (El J) (eSE eX eJ) :=
  ⟨X, eX, J, eJ, hΓ, hA, rfl, HEq.rfl⟩

private theorem iSub_proj {Γ : CtxExpr} {A : TyExpr} {X : Sch} {eX : SEnc X}
    {K : RelCat X} {eK : REnc K} (hX : ICtx Γ X eX) (hA : ITy A eX K eK) :
    ISub (.proj Γ A) (eSE eX eK) eX (proj K) :=
  ⟨X, eX, K, eK, hX, hA, slRf _ _ _⟩

private theorem iTy_sub {A : TyExpr} {σ : SubExpr} {X Y : Sch} {eX : SEnc X}
    {eY : SEnc Y} {f : Y ⟶ X} {K : RelCat X} {eK : REnc K}
    (hf : ISub σ eY eX f) (hA : ITy A eX K eK) :
    ITy (.subst A σ) eY (subI f K) (subE f eK) :=
  ⟨X, eX, f, K, eK, hf, hA, rcRf _⟩

private theorem ro_cancel_symm {X Y : Sch} {eX : SEnc X} {eY : SEnc Y} (hS : SC eX eY)
    {J : RelCat X} (eJ : REnc J) : RO (sIso hS).hom eJ (subE (sIso (scSy hS)).hom eJ) := by
  have hc := rcSC (sIso hS).hom (sIso (scSy hS)).hom eJ
  have hId : (sIso hS).hom ≫ (sIso (scSy hS)).hom = 𝟙 X := by
    rw [sIso_scSy hS, (sIso hS).hom_inv_id]
  rw [hId] at hc
  exact rcTr (rcSy (rcSId eJ)) hc

private theorem mkSubEq {Δ Γ : CtxExpr} {σ τ : SubExpr} {X₀₁ Y₀₁ X₀₂ Y₀₂ : Sch}
    {eX₀₁ : SEnc X₀₁} {eY₀₁ : SEnc Y₀₁} {eX₀₂ : SEnc X₀₂} {eY₀₂ : SEnc Y₀₂}
    {g₁ : X₀₁ ⟶ Y₀₁} {g₂ : X₀₂ ⟶ Y₀₂} (hX₀₁ : ICtx Δ X₀₁ eX₀₁) (hY₀₁ : ICtx Γ Y₀₁ eY₀₁)
    (hX₀₂ : ICtx Δ X₀₂ eX₀₂) (hY₀₂ : ICtx Γ Y₀₂ eY₀₂) (hg₁ : ISub σ eX₀₁ eY₀₁ g₁)
    (hg₂ : ISub τ eX₀₂ eY₀₂ g₂) (hX₀ : SC eX₀₁ eX₀₂) (hY₀ : SC eY₀₁ eY₀₂)
    (hcomm : g₁ ≫ (sIso hY₀).hom = (sIso hX₀).hom ≫ g₂) :
    (∃ X eX, ICtx Δ X eX) ∧ (∃ Y eY, ICtx Γ Y eY) ∧
    (∀ {X Y eX eY}, ICtx Δ X eX → ICtx Γ Y eY → ∃ f₁ : X ⟶ Y, ISub σ eX eY f₁) ∧
    (∀ {X Y eX eY}, ICtx Δ X eX → ICtx Γ Y eY → ∃ f₂ : X ⟶ Y, ISub τ eX eY f₂) ∧
    (∀ {X₁ Y₁ X₂ Y₂ : Sch} {eX₁ : SEnc X₁} {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂} {eY₂ : SEnc Y₂}
        {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂},
      ICtx Δ X₁ eX₁ → ICtx Γ Y₁ eY₁ → ICtx Δ X₂ eX₂ → ICtx Γ Y₂ eY₂ →
      ISub σ eX₁ eY₁ f₁ → ISub τ eX₂ eY₂ f₂ →
      ∀ (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂), f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂) :=
  ⟨⟨X₀₁, eX₀₁, hX₀₁⟩, ⟨Y₀₁, eY₀₁, hY₀₁⟩, fun hX hY ↦ subCast hX hX₀₁ hY hY₀₁ hg₁,
   fun hX hY ↦ subCast hX hX₀₂ hY hY₀₂ hg₂,
   fun _ _ _ _ h₁ h₂ hX hY ↦ subEqCanon h₁ h₂ hg₁ hg₂ hX₀ hY₀ hcomm hX hY⟩

private theorem mkSubEqId {Δ Γ : CtxExpr} {σ τ : SubExpr} {X₀ Y₀ : Sch} {eX₀ : SEnc X₀}
    {eY₀ : SEnc Y₀} {g₁ g₂ : X₀ ⟶ Y₀} (hX₀ : ICtx Δ X₀ eX₀) (hY₀ : ICtx Γ Y₀ eY₀)
    (hg₁ : ISub σ eX₀ eY₀ g₁) (hg₂ : ISub τ eX₀ eY₀ g₂) (hg : g₁ = g₂) :
    (∃ X eX, ICtx Δ X eX) ∧ (∃ Y eY, ICtx Γ Y eY) ∧
    (∀ {X Y eX eY}, ICtx Δ X eX → ICtx Γ Y eY → ∃ f₁ : X ⟶ Y, ISub σ eX eY f₁) ∧
    (∀ {X Y eX eY}, ICtx Δ X eX → ICtx Γ Y eY → ∃ f₂ : X ⟶ Y, ISub τ eX eY f₂) ∧
    (∀ {X₁ Y₁ X₂ Y₂ : Sch} {eX₁ : SEnc X₁} {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂} {eY₂ : SEnc Y₂}
        {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂},
      ICtx Δ X₁ eX₁ → ICtx Γ Y₁ eY₁ → ICtx Δ X₂ eX₂ → ICtx Γ Y₂ eY₂ →
      ISub σ eX₁ eY₁ f₁ → ISub τ eX₂ eY₂ f₂ →
      ∀ (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂), f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂) :=
  mkSubEq hX₀ hY₀ hX₀ hY₀ hg₁ hg₂ (scRf eX₀) (scRf eY₀)
    (by rw [sIso_scRf, sIso_scRf, Category.comp_id, Category.id_comp, hg])

private theorem mkTyEq {Γ : CtxExpr} {A B : TyExpr} {X₁ X₂ : Sch} {eX₁ : SEnc X₁}
    {eX₂ : SEnc X₂} {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    (hX₁ : ICtx Γ X₁ eX₁) (hX₂ : ICtx Γ X₂ eX₂) (hK₁ : ITy A eX₁ K₁ eK₁)
    (hK₂ : ITy B eX₂ K₂ eK₂) (hX₀ : SC eX₁ eX₂) (hR : RO (sIso hX₀).hom eK₁ eK₂) :
    (∃ X eX, ICtx Γ X eX) ∧
    (∀ {X eX}, ICtx Γ X eX → ∃ J₁ eJ₁, ITy A eX J₁ eJ₁) ∧
    (∀ {X eX}, ICtx Γ X eX → ∃ J₂ eJ₂, ITy B eX J₂ eJ₂) ∧
    (∀ {X₁' X₂' : Sch} {eX₁' : SEnc X₁'} {eX₂' : SEnc X₂'} {J₁ : RelCat X₁'}
        {J₂ : RelCat X₂'} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂},
      ICtx Γ X₁' eX₁' → ICtx Γ X₂' eX₂' → ITy A eX₁' J₁ eJ₁ → ITy B eX₂' J₂ eJ₂ →
      ∀ (hX : SC eX₁' eX₂'), RO (sIso hX).hom eJ₁ eJ₂) :=
  ⟨⟨X₁, eX₁, hX₁⟩, fun hX ↦ tyCast hX hX₁ hK₁, fun hX ↦ tyCast hX hX₂ hK₂,
   fun h₁ h₂ hJ₁ hJ₂ hX ↦ by
     have hA := iCtxU Γ h₁ hX₁; have hB := iCtxU Γ hX₂ h₂
     have hS : (sIso hX).hom = (sIso hA).hom ≫ (sIso hX₀).hom ≫ (sIso hB).hom :=
       (sUniq hX (presSCmp (sPres hA) (presSCmp (sPres hX₀) (sPres hB)))).symm
     rw [hS]; exact rcOnC (iTyU A hJ₁ hK₁ hA) (rcOnC hR (iTyU B hK₂ hJ₂ hB))⟩

private theorem mkTmEq {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr} {X₁ X₂ : Sch} {eX₁ : SEnc X₁}
    {eX₂ : SEnc X₂} {K₁ : RelCat X₁} {K₂ : RelCat X₂} {eK₁ : REnc K₁} {eK₂ : REnc K₂}
    {tc₁ : Trm K₁} {tc₂ : Trm K₂} (hX₁ : ICtx Γ X₁ eX₁) (hX₂ : ICtx Γ X₂ eX₂)
    (hK₁ : ITy A eX₁ K₁ eK₁) (hK₂ : ITy A eX₂ K₂ eK₂) (htc₁ : ITm t eX₁ eK₁ tc₁)
    (htc₂ : ITm u eX₂ eK₂ tc₂) (hX₀ : SC eX₁ eX₂) (hR₀ : RO (sIso hX₀).hom eK₁ eK₂)
    (htc : TC hX₀ hR₀ tc₁ tc₂) :
    (∃ X eX, ICtx Γ X eX) ∧
    (∀ {X eX}, ICtx Γ X eX → ∃ J eJ, ITy A eX J eJ) ∧
    (∀ {X eX J eJ}, ICtx Γ X eX → ITy A eX J eJ → ∃ tm₁, ITm t eX eJ tm₁) ∧
    (∀ {X eX J eJ}, ICtx Γ X eX → ITy A eX J eJ → ∃ tm₂, ITm u eX eJ tm₂) ∧
    (∀ {X₁' X₂' : Sch} {eX₁' : SEnc X₁'} {eX₂' : SEnc X₂'} {J₁ : RelCat X₁'}
        {J₂ : RelCat X₂'} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {tm₁ : Trm J₁} {tm₂ : Trm J₂},
      ICtx Γ X₁' eX₁' → ICtx Γ X₂' eX₂' → ITy A eX₁' J₁ eJ₁ → ITy A eX₂' J₂ eJ₂ →
      ITm t eX₁' eJ₁ tm₁ → ITm u eX₂' eJ₂ tm₂ →
      ∀ (hX : SC eX₁' eX₂') (hJ : RO (sIso hX).hom eJ₁ eJ₂), TC hX hJ tm₁ tm₂) :=
  ⟨⟨X₁, eX₁, hX₁⟩, fun hX ↦ tyCast hX hX₁ hK₁,
   fun hX hJ ↦ tmCast hX hX₁ hJ hK₁ htc₁,
   fun hX hJ ↦ tmCast hX hX₂ hJ hK₂ htc₂,
   fun h₁ h₂ hJ₁ hJ₂ ht₁ ht₂ hX hJ ↦
     let hA := iCtxU Γ h₁ hX₁; let hB := iCtxU Γ hX₂ h₂
     tmEqCong ht₁ ht₂ htc₁ htc₂ hA hX₀ hB (iTyU A hJ₁ hK₁ hA) hR₀ (iTyU A hK₂ hJ₂ hB) htc hX hJ⟩

private theorem mkTmEqId {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr} {X₀ : Sch} {eX₀ : SEnc X₀}
    {K₁ K₂ : RelCat X₀} {eK₁ : REnc K₁} {eK₂ : REnc K₂} {tc₁ : Trm K₁} {tc₂ : Trm K₂}
    (hX₀ : ICtx Γ X₀ eX₀) (hK₁ : ITy A eX₀ K₁ eK₁) (hK₂ : ITy A eX₀ K₂ eK₂)
    (htc₁ : ITm t eX₀ eK₁ tc₁) (htc₂ : ITm u eX₀ eK₂ tc₂)
    (hR₀ : RO (sIso (scRf eX₀)).hom eK₁ eK₂)
    (htc : ∀ (B : X₀) (hB : IsAttr X₀ B), eK₁.enc hB (tc₁.app B) = eK₂.enc hB (tc₂.app B)) :
    (∃ X eX, ICtx Γ X eX) ∧
    (∀ {X eX}, ICtx Γ X eX → ∃ J eJ, ITy A eX J eJ) ∧
    (∀ {X eX J eJ}, ICtx Γ X eX → ITy A eX J eJ → ∃ tm₁, ITm t eX eJ tm₁) ∧
    (∀ {X eX J eJ}, ICtx Γ X eX → ITy A eX J eJ → ∃ tm₂, ITm u eX eJ tm₂) ∧
    (∀ {X₁' X₂' : Sch} {eX₁' : SEnc X₁'} {eX₂' : SEnc X₂'} {J₁ : RelCat X₁'}
        {J₂ : RelCat X₂'} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {tm₁ : Trm J₁} {tm₂ : Trm J₂},
      ICtx Γ X₁' eX₁' → ICtx Γ X₂' eX₂' → ITy A eX₁' J₁ eJ₁ → ITy A eX₂' J₂ eJ₂ →
      ITm t eX₁' eJ₁ tm₁ → ITm u eX₂' eJ₂ tm₂ →
      ∀ (hX : SC eX₁' eX₂') (hJ : RO (sIso hX).hom eJ₁ eJ₂), TC hX hJ tm₁ tm₂) :=
  mkTmEq hX₀ hX₀ hK₁ hK₂ htc₁ htc₂ (scRf eX₀) hR₀ ((tcIff (scRf eX₀) hR₀ tc₁ tc₂).mpr fun B hB ↦ by
    have aux : ∀ (f : X₀ ⟶ X₀), f = 𝟙 X₀ → HEq (tc₂.app B) (tc₂.app (f B)) :=
      fun f hf ↦ by subst hf; rfl
    exact (htc B hB).trans (reEq eK₂ hB _ (by rw [sIso_scRf]; rfl) (aux _ (sIso_scRf eX₀))))

/-! ### 1. Structural soundness across all eight judgements -/

mutual

private theorem ctxWf_core : ∀ {Γ : CtxExpr}, CtxWf Γ → ∃ (X : Sch) (eX : SEnc X), ICtx Γ X eX
  | _, .deltaForm => ⟨_, _, iCtx_delta _⟩
  | _, .contExt hΓ hA =>
    let ⟨_, _, hX⟩ := ctxWf_core hΓ
    let ⟨_, _, hJ⟩ := (tyWf_core hA).2 hX
    ⟨_, _, iCtx_ext hX hJ⟩

private theorem subWf_core : ∀ {Δ Γ : CtxExpr} {σ : SubExpr}, SubWf Δ Γ σ →
    (∃ X eX, ICtx Δ X eX) ∧ (∃ Y eY, ICtx Γ Y eY) ∧
    (∀ {X Y : Sch} {eX : SEnc X} {eY : SEnc Y},
      ICtx Δ X eX → ICtx Γ Y eY → ∃ f : X ⟶ Y, ISub σ eX eY f)
  | _, _, _, .subConv h hΔ hΓ =>
    let ⟨⟨_, _, hX₀⟩, ⟨_, _, hY₀⟩, hs⟩ := subWf_core h
    let ⟨_, ⟨X', eX', hX'⟩, hSΔ⟩ := ctxEq_core hΔ
    let ⟨_, ⟨Y', eY', hY'⟩, hSΓ⟩ := ctxEq_core hΓ
    ⟨⟨X', eX', hX'⟩, ⟨Y', eY', hY'⟩, fun hX hY ↦
      let ⟨_, hf₀⟩ := hs hX₀ hY₀
      ⟨_, iSubCv hf₀ (scTr (iCtxU _ hX hX') (scSy (hSΔ hX₀ hX')))
        (scTr (hSΓ hY₀ hY') (iCtxU _ hY' hY))⟩⟩
  | _, _, _, .substComp hΓ hΔ hΘ hσ hτ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨_, _, hY₀⟩ := ctxWf_core hΔ
    let ⟨Z₀, eZ₀, hZ₀⟩ := ctxWf_core hΘ
    let ⟨f, hf⟩ := (subWf_core hσ).2.2 hX₀ hY₀; let ⟨g, hg⟩ := (subWf_core hτ).2.2 hY₀ hZ₀
    ⟨⟨X₀, eX₀, hX₀⟩, ⟨Z₀, eZ₀, hZ₀⟩, fun hX hZ ↦
      subCast hX hX₀ hZ hZ₀ ⟨_, _, _, _, _, _, f, g, hf, hg, slRf _ _ _⟩⟩
  | _, _, _, .substId hΓ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ
    ⟨⟨X₀, eX₀, hX₀⟩, ⟨X₀, eX₀, hX₀⟩, fun hX hY ↦
      subCast hX hX₀ hY hX₀ ⟨_, _, hX₀, slRf _ _ _⟩⟩
  | _, _, _, .projection hΓ hA =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hA₀⟩ := (tyWf_core hA).2 hX₀
    ⟨⟨_, _, iCtx_ext hX₀ hA₀⟩, ⟨X₀, eX₀, hX₀⟩, fun hX hY ↦
      subCast hX (iCtx_ext hX₀ hA₀) hY hX₀ ⟨_, eX₀, K, eK, hX₀, hA₀, slRf _ _ _⟩⟩
  | _, _, _, .evaluation hΓ hA ha =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hA₀⟩ := (tyWf_core hA).2 hX₀
    let ⟨ta, hta⟩ := (tmWf_core ha).2.2 hX₀ hA₀
    ⟨⟨X₀, eX₀, hX₀⟩, ⟨_, _, iCtx_ext hX₀ hA₀⟩, fun hX hY ↦
      subCast hX hX₀ hY (iCtx_ext hX₀ hA₀) ⟨_, eX₀, K, eK, ta, hX₀, hA₀, hta, slRf _ _ _⟩⟩
  | _, _, _, .lifting hΓ hΔ hA hσ =>
    let ⟨_, _, hX₀⟩ := ctxWf_core hΓ; let ⟨_, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨K, eK, hA₀⟩ := (tyWf_core hA).2 hX₀; let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀
    let hSub : ITy (.subst _ _) eY₀ (subI f K) (subE f eK) := ⟨_, _, f, K, eK, hf, hA₀, rcRf _⟩
    ⟨⟨_, _, iCtx_ext hY₀ hSub⟩, ⟨_, _, iCtx_ext hX₀ hA₀⟩, fun hX hY ↦
      subCast hX (iCtx_ext hY₀ hSub) hY (iCtx_ext hX₀ hA₀)
        ⟨_, _, _, _, _, _, _, hX₀, hY₀, hA₀, hf, slRf _ _ _⟩⟩
  | _, _, _, .faceIntro i =>
    ⟨⟨_, _, iCtx_delta _⟩, ⟨_, _, iCtx_delta _⟩, fun hX hY ↦
      subCast hX (iCtx_delta _) hY (iCtx_delta _) (slRf (dSE _) (dSE _) (faceMap _ i))⟩

private theorem tyWf_core : ∀ {Γ : CtxExpr} {A : TyExpr}, TyWf Γ A →
    (∃ X eX, ICtx Γ X eX) ∧
    (∀ {X : Sch} {eX : SEnc X}, ICtx Γ X eX → ∃ (J : RelCat X) (eJ : REnc J), ITy A eX J eJ)
  | _, _, .tyConv h hΓΔ =>
    let ⟨⟨_, _, hX₀⟩, ht⟩ := tyWf_core h
    let ⟨_, ⟨X', eX', hX'⟩, hS⟩ := ctxEq_core hΓΔ
    ⟨⟨X', eX', hX'⟩, fun hX ↦
      let ⟨_, _, hJ₀⟩ := ht hX₀
      ⟨_, _, iTyCv _ hJ₀ (scTr (iCtxU _ hX hX') (scSy (hS hX₀ hX'))) (rcRf _)⟩⟩
  | _, _, .typeTransfer hΓ hΔ hA hσ =>
    let ⟨_, _, hX₀⟩ := ctxWf_core hΓ; let ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨K, eK, hA₀⟩ := (tyWf_core hA).2 hX₀; let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀
    ⟨⟨Y₀, eY₀, hY₀⟩, fun hX ↦ tyCast hX hY₀ ⟨_, _, f, K, eK, hf, hA₀, rcRf _⟩⟩
  | _, _, .piForm hΓ hA hB =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨_, _, hA₀⟩ := (tyWf_core hA).2 hX₀
    let ⟨_, _, hB₀⟩ := (tyWf_core hB).2 (iCtx_ext hX₀ hA₀)
    ⟨⟨X₀, eX₀, hX₀⟩, fun hX ↦ tyCast hX hX₀ ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩⟩
  | _, _, .sigmaForm hΓ hA hB =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨_, _, hA₀⟩ := (tyWf_core hA).2 hX₀
    let ⟨_, _, hB₀⟩ := (tyWf_core hB).2 (iCtx_ext hX₀ hA₀)
    ⟨⟨X₀, eX₀, hX₀⟩, fun hX ↦ tyCast hX hX₀ ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩⟩
  | _, _, .idForm hΓ hA =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hA₀⟩ := (tyWf_core hA).2 hX₀
    let hA₁ := iTy_sub (iSub_proj hX₀ hA₀) hA₀
    let hEl₂ := iCtx_ext (iCtx_ext hX₀ hA₀) hA₁
    ⟨⟨_, _, hEl₂⟩, fun hX ↦ tyCast hX hEl₂ ⟨X₀, eX₀, K, eK, scRf _, hA₀, ro_refl _ _⟩⟩
  | _, _, .sumForm hΓ hA hB =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ
    let ⟨_, _, hA₀⟩ := (tyWf_core hA).2 hX₀; let ⟨_, _, hB₀⟩ := (tyWf_core hB).2 hX₀
    ⟨⟨X₀, eX₀, hX₀⟩, fun hX ↦ tyCast hX hX₀ ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩⟩
  | _, _, .zeroForm hΓ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ
    ⟨⟨X₀, eX₀, hX₀⟩, fun hX ↦ tyCast hX hX₀ (rcRf _)⟩
  | _, _, .oneForm hΓ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ
    ⟨⟨X₀, eX₀, hX₀⟩, fun hX ↦ tyCast hX hX₀ (rcRf _)⟩

private theorem tmWf_core : ∀ {Γ : CtxExpr} {A : TyExpr} {t : TmExpr}, TmWf Γ A t →
    (∃ X eX, ICtx Γ X eX) ∧
    (∀ {X : Sch} {eX : SEnc X}, ICtx Γ X eX → ∃ (J : RelCat X) (eJ : REnc J), ITy A eX J eJ) ∧
    (∀ {X : Sch} {eX : SEnc X} {J : RelCat X} {eJ : REnc J},
      ICtx Γ X eX → ITy A eX J eJ → ∃ tm : Trm J, ITm t eX eJ tm)
  | _, _, _, .tmConv h hΓΔ hAB =>
    let ⟨⟨X₀, eX₀, hX₀⟩, htA, htm⟩ := tmWf_core h
    let ⟨_, ⟨_, _, hX'⟩, hSΓ⟩ := ctxEq_core hΓΔ
    let ⟨_, _, htyB, hR⟩ := tyEq_core hAB
    let ⟨_, eJ₀, hJ₀⟩ := htA hX₀
    let ⟨_, eK₀, hK₀⟩ := htyB hX₀
    let ⟨tm₀, htm₀⟩ := htm hX₀ hJ₀
    ⟨⟨_, _, hX'⟩, fun hX ↦
      let hS := scTr (iCtxU _ hX hX') (scSy (hSΓ hX₀ hX'))
      ⟨_, _, iTyCv _ hK₀ hS (rcRf _)⟩,
     fun hX hJ ↦ by
      have hS := scTr (iCtxU _ hX hX') (scSy (hSΓ hX₀ hX'))
      have hJ' : ITy _ eX₀ (subI (sIso (scSy hS)).hom _) (subE (sIso (scSy hS)).hom _) :=
        iTyCv _ hJ (scSy hS) (rcRf _)
      have hR₁ := iTyU _ hJ' hK₀ (scRf eX₀)
      have hInv : (sIso (scRf eX₀)).inv = 𝟙 X₀ := by
        calc (sIso (scRf eX₀)).inv
            = 𝟙 X₀ ≫ (sIso (scRf eX₀)).inv := (Category.id_comp _).symm
          _ = (sIso (scRf eX₀)).hom ≫ (sIso (scRf eX₀)).inv := by rw [sIso_scRf]
          _ = 𝟙 X₀ := (sIso (scRf eX₀)).hom_inv_id
      have hR₂ : RO (𝟙 X₀) eK₀ eJ₀ :=
        (rcOnCg hInv).mp (rcOnInv (hR hX₀ hX₀ hJ₀ hK₀ (scRf eX₀)))
      have h' := rcOnC hR₁ hR₂
      rw [Category.comp_id] at h'
      have hRO : RO (sIso hS).hom _ eJ₀ := rcOnTS (ro_cancel_symm hS _) (rc_of_ro_id h')
      have ⟨tm, htc⟩ := tcEx hS hRO tm₀
      exact ⟨tm, iTmCv htm₀ hS hRO htc⟩⟩
  | _, _, _, .termTransfer hΓ hΔ hA ha hσ =>
    let ⟨_, _, hX₀⟩ := ctxWf_core hΓ; let ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨K, eK, hA₀⟩ := (tyWf_core hA).2 hX₀; let ⟨ta, hta⟩ := (tmWf_core ha).2.2 hX₀ hA₀
    let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀
    let hSub : ITy (.subst _ _) eY₀ (subI f K) (subE f eK) := ⟨_, _, f, K, eK, hf, hA₀, rcRf _⟩
    ⟨⟨Y₀, eY₀, hY₀⟩, fun hX ↦ tyCast hX hY₀ hSub, fun hX hJ ↦
      tmCast hX hY₀ hJ hSub ⟨_, _, _, _, _, _, _, _, hX₀, hY₀, hA₀, hta, hf, tlRf _ _ _⟩⟩
  | _, _, _, .variable hΓ hA =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hA₀⟩ := (tyWf_core hA).2 hX₀
    let hEl := iCtx_ext hX₀ hA₀
    let hA₁ := iTy_sub (iSub_proj hX₀ hA₀) hA₀
    ⟨⟨_, _, hEl⟩, fun hX ↦ tyCast hX hEl hA₁, fun hX hJ ↦
      tmCast hX hEl hJ hA₁ ⟨_, _, _, _, hX₀, hA₀, tlRf _ _ _⟩⟩
  | _, _, _, .piIntro hb => by
    obtain ⟨⟨_, _, hX₁⟩, hB_ty, htm⟩ := tmWf_core hb
    obtain ⟨X₀, eX₀, K, eK, hX₀, hA₀, rfl, h1⟩ := hX₁; cases h1
    let hEl := iCtx_ext hX₀ hA₀
    obtain ⟨G, eG, hB₀⟩ := hB_ty hEl
    obtain ⟨tb, htb⟩ := htm hEl hB₀
    have hPi : ITy (.pi _ _) eX₀ (piProd K G) (piR eK eG) := ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
    exact ⟨⟨X₀, eX₀, hX₀⟩, fun hX ↦ tyCast hX hX₀ hPi, fun hX hJ ↦
      tmCast hX hX₀ hJ hPi ⟨_, _, _, _, _, _, _, hX₀, hA₀, hB₀, htb, tlRf _ _ _⟩⟩
  | _, _, _, .piElim hf => by
    obtain ⟨⟨X₀, eX₀, hX₀⟩, hPi_ty, htm⟩ := tmWf_core hf
    obtain ⟨_, _, hPi₀⟩ := hPi_ty hX₀
    obtain ⟨tf₀, htf₀⟩ := htm hX₀ hPi₀
    obtain ⟨K, eK, G, eG, hA₀, hB₀, hRC⟩ := hPi₀
    obtain ⟨tf, htc⟩ := tcEx (scRf eX₀) (ro_id_of_rc eX₀ (rcSy hRC)) tf₀
    have htf : ITm _ eX₀ (piR eK eG) tf :=
      iTmCv htf₀ (scRf eX₀) (ro_id_of_rc eX₀ (rcSy hRC)) htc
    exact ⟨⟨_, _, iCtx_ext hX₀ hA₀⟩, fun hX ↦ tyCast hX (iCtx_ext hX₀ hA₀) hB₀, fun hX hJ ↦
      tmCast hX (iCtx_ext hX₀ hA₀) hJ hB₀ ⟨_, _, _, _, _, _, _, hX₀, hA₀, hB₀, htf, tlRf _ _ _⟩⟩
  | _, _, _, .sigmaIntro hB => by
    obtain ⟨⟨_, _, hX₁⟩, hB_ty⟩ := tyWf_core hB
    obtain ⟨X₀, eX₀, K, eK, hX₀, hA₀, rfl, h1⟩ := hX₁; cases h1
    let hEl₁ := iCtx_ext hX₀ hA₀
    obtain ⟨G, eG, hB₀⟩ := hB_ty hEl₁
    let hEl₂ := iCtx_ext hEl₁ hB₀
    have hSig₀ : ITy (.sigma _ _) eX₀ (sigmaProd K G) (sgR eK eG) := ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
    have hSig₁ := iTy_sub (iSub_proj hX₀ hA₀) hSig₀
    have hSig₂ := iTy_sub (iSub_proj hEl₁ hB₀) hSig₁
    exact ⟨⟨_, _, hEl₂⟩, fun hX ↦ tyCast hX hEl₂ hSig₂, fun hX hJ ↦
      tmCast hX hEl₂ hJ hSig₂ ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩⟩
  | _, _, _, .sigmaElim hC hc₀ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, K, eK, G, eG, C₀, eC₀, hX₀, hA₀, hB₀, hC₀, hC₀_ty⟩ := sigmaExtract hX_c hC_c
    have hSig : ITy (.sigma _ _) eX₀ (sigmaProd K G) (sgR eK eG) := ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
    let hElS := iCtx_ext hX₀ hSig
    obtain ⟨tc₀, htc₀⟩ := (tmWf_core hc₀).2.2 (iCtx_ext (iCtx_ext hX₀ hA₀) hB₀) hC₀_ty
    exact ⟨⟨_, _, hElS⟩, fun hX ↦ tyCast hX hElS hC₀, fun hX hJ ↦
      tmCast hX hElS hJ hC₀ ⟨_, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₀, tlRf _ _ _⟩⟩
  | _, _, _, .idIntro hA => by
    obtain ⟨⟨X₀, eX₀, hX₀⟩, hA_ty⟩ := tyWf_core hA
    obtain ⟨K, eK, hA₀⟩ := hA_ty hX₀
    let hEl₁ := iCtx_ext hX₀ hA₀
    have hA₁ := iTy_sub (iSub_proj hX₀ hA₀) hA₀
    have hEv : ISub (.eval _ _ (.var _ _)) (eSE eX₀ eK) (idSE eX₀ eK) (sec (genericVar K)) :=
      ⟨_, _, _, _, _, hEl₁, hA₁, ⟨_, _, _, _, hX₀, hA₀, tlRf _ _ _⟩, slRf _ _ _⟩
    have hIdT : ITy (.subst (.idTy _) (.eval _ _ (.var _ _))) (eSE eX₀ eK)
        (subI (sec (genericVar K)) (idInstance K)) (subE (sec (genericVar K)) (idR K)) :=
      ⟨_, _, sec (genericVar K), idInstance K, idR K, hEv,
        ⟨X₀, eX₀, K, eK, scRf _, hA₀, ro_refl _ _⟩, rcRf _⟩
    exact ⟨⟨_, _, hEl₁⟩, fun hX ↦ tyCast hX hEl₁ hIdT, fun hX hJ ↦
      tmCast hX hEl₁ hJ hIdT ⟨_, _, _, _, hX₀, hA₀, tlRf _ _ _⟩⟩
  | _, _, _, .idElim hC hc₀ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, K, eK, C₀, eC₀, hX₀, hA₀, hC₀, hC₀_ty⟩ := idExtract hX_c hC_c
    have hA₁ := iTy_sub (iSub_proj hX₀ hA₀) hA₀
    have hIdT : ITy (.idTy _) (idSE eX₀ eK) (idInstance K) (idR K) :=
      ⟨X₀, eX₀, K, eK, scRf _, hA₀, ro_refl _ _⟩
    let hElId := iCtx_ext (iCtx_ext (iCtx_ext hX₀ hA₀) hA₁) hIdT
    obtain ⟨tc₀, htc₀⟩ := (tmWf_core hc₀).2.2 (iCtx_ext hX₀ hA₀) hC₀_ty
    exact ⟨⟨_, _, hElId⟩, fun hX ↦ tyCast hX hElId hC₀, fun hX hJ ↦
      tmCast hX hElId hJ hC₀ ⟨_, _, _, _, _, _, _, hX₀, hA₀, hC₀, htc₀, tlRf _ _ _⟩⟩
  | _, _, _, .sumIntroLeft hΓ hA hB =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ
    let ⟨I, eI, hA₀⟩ := (tyWf_core hA).2 hX₀; let ⟨K, eK, hB₀⟩ := (tyWf_core hB).2 hX₀
    let hEl := iCtx_ext hX₀ hA₀
    let hSumT : ITy (.subst (.sum _ _) (.proj _ _)) (eSE eX₀ eI)
        (subI (proj I) (sumInstance I K)) (subE (proj I) (smR eI eK)) :=
      ⟨_, _, proj I, _, _, ⟨_, eX₀, I, eI, hX₀, hA₀, slRf _ _ _⟩,
        ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩, rcRf _⟩
    ⟨⟨_, _, hEl⟩, fun hX ↦ tyCast hX hEl hSumT, fun hX hJ ↦
      tmCast hX hEl hJ hSumT ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩⟩
  | _, _, _, .sumIntroRight hΓ hA hB =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ
    let ⟨I, eI, hA₀⟩ := (tyWf_core hA).2 hX₀; let ⟨K, eK, hB₀⟩ := (tyWf_core hB).2 hX₀
    let hEl := iCtx_ext hX₀ hB₀
    let hSumT : ITy (.subst (.sum _ _) (.proj _ _)) (eSE eX₀ eK)
        (subI (proj K) (sumInstance I K)) (subE (proj K) (smR eI eK)) :=
      ⟨_, _, proj K, _, _, ⟨_, eX₀, K, eK, hX₀, hB₀, slRf _ _ _⟩,
        ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩, rcRf _⟩
    ⟨⟨_, _, hEl⟩, fun hX ↦ tyCast hX hEl hSumT, fun hX hJ ↦
      tmCast hX hEl hJ hSumT ⟨_, _, _, _, _, _, hX₀, hA₀, hB₀, tlRf _ _ _⟩⟩
  | _, _, _, .sumElim hC hc₀ hc₁ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, I, K, eI, eK, C₀, eC₀, hX₀, hA₀, hB₀, hC₀, hC₀_ty, hC₁_ty⟩ :=
      sumExtract hX_c hC_c
    have hSum : ITy (.sum _ _) eX₀ (sumInstance I K) (smR eI eK) := ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
    let hElS := iCtx_ext hX₀ hSum
    obtain ⟨tc₀, htc₀⟩ := (tmWf_core hc₀).2.2 (iCtx_ext hX₀ hA₀) hC₀_ty
    obtain ⟨tc₁, htc₁⟩ := (tmWf_core hc₁).2.2 (iCtx_ext hX₀ hB₀) hC₁_ty
    exact ⟨⟨_, _, hElS⟩, fun hX ↦ tyCast hX hElS hC₀, fun hX hJ ↦
      tmCast hX hElS hJ hC₀ ⟨_, _, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₀, htc₁,
        tlRf _ _ _⟩⟩
  | _, _, _, .zeroElim hC => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨X₀, eX₀, _, eZ, hX₀, hZ, rfl, h1⟩ := hX_c; cases h1
    have hZ' : RC eZ (zrR X₀) := hZ
    have hZero : ITy .zero eX₀ (zeroInstance X₀) (zrR X₀) := rcRf (zrR X₀)
    have hElZ := iCtx_ext hX₀ hZero
    have hS := elCoh (scRf eX₀) (ro_id_of_rc eX₀ hZ')
    obtain ⟨_, _, hC₀⟩ := hC_ty (iCtx_ext hX₀ hZ)
    have hC₀' := iTyCv _ hC₀ (scSy hS) (rcRf _)
    exact ⟨⟨_, _, hElZ⟩, fun hX ↦ tyCast hX hElZ hC₀', fun hX hJ ↦
      tmCast hX hElZ hJ hC₀' ⟨_, _, _, _, hX₀, hC₀', tlRf _ _ _⟩⟩
  | _, _, _, .starIntro hΓ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ
    ⟨⟨X₀, eX₀, hX₀⟩, fun hX ↦ tyCast hX hX₀ (rcRf (tmR X₀)), fun hX hJ ↦
      tmCast hX hX₀ hJ (rcRf (tmR X₀)) ⟨_, _, hX₀, tlRf _ _ _⟩⟩
  | _, _, _, .oneElim hC hc₀ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, _, eC₀, hX₀, hC₀, hC₀_ty⟩ := oneExtract hX_c hC_c
    have hOne : ITy .one eX₀ (terminalInstance X₀) (tmR X₀) := rcRf (tmR X₀)
    let hEl := iCtx_ext hX₀ hOne
    obtain ⟨tc₀, htc₀⟩ := (tmWf_core hc₀).2.2 hX₀ hC₀_ty
    exact ⟨⟨_, _, hEl⟩, fun hX ↦ tyCast hX hEl hC₀, fun hX hJ ↦
      tmCast hX hEl hJ hC₀ ⟨_, _, _, _, _, hX₀, hC₀, htc₀, tlRf _ _ _⟩⟩

private theorem ctxEq_core : ∀ {Γ Δ : CtxExpr}, CtxEq Γ Δ →
    (∃ X₁ eX₁, ICtx Γ X₁ eX₁) ∧ (∃ X₂ eX₂, ICtx Δ X₂ eX₂) ∧
    (∀ {X₁ X₂ : Sch} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂},
      ICtx Γ X₁ eX₁ → ICtx Δ X₂ eX₂ → SC eX₁ eX₂)
  | _, _, .ctxRefl hΓ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ
    ⟨⟨X₀, eX₀, hX₀⟩, ⟨X₀, eX₀, hX₀⟩, fun h₁ h₂ ↦ iCtxU _ h₁ h₂⟩
  | _, _, .ctxSymm h =>
    let ⟨h₁, h₂, hS⟩ := ctxEq_core h
    ⟨h₂, h₁, fun hX₁ hX₂ ↦ scSy (hS hX₂ hX₁)⟩
  | _, _, .ctxTrans h₁ h₂ =>
    let ⟨hΓ, ⟨_, _, hY⟩, hS₁⟩ := ctxEq_core h₁
    let ⟨_, hΘ, hS₂⟩ := ctxEq_core h₂
    ⟨hΓ, hΘ, fun hX₁ hX₂ ↦ scTr (hS₁ hX₁ hY) (hS₂ hY hX₂)⟩
  | _, _, .extCong hΓ hA => by
    obtain ⟨⟨X₁, eX₁, hX₁⟩, ⟨X₂, eX₂, hX₂⟩, hSΓ⟩ := ctxEq_core hΓ
    obtain ⟨_, hA₁_ty, hA₂_ty, hRA⟩ := tyEq_core hA
    obtain ⟨_, eK₁, hK₁⟩ := hA₁_ty hX₁
    obtain ⟨_, eK₀, hK₀⟩ := hA₂_ty hX₁
    have hS₀ := hSΓ hX₁ hX₂
    have hK₂ : ITy _ eX₂ (subI (sIso (scSy hS₀)).hom _) (subE (sIso (scSy hS₀)).hom eK₀) :=
      iTyCv _ hK₀ (scSy hS₀) (rcRf _)
    exact ⟨⟨_, _, iCtx_ext hX₁ hK₁⟩, ⟨_, _, iCtx_ext hX₂ hK₂⟩, fun h₁ h₂ ↦ by
      obtain ⟨_, _, _, _, hΓ₁, hA₁, rfl, c₁⟩ := h₁
      obtain ⟨_, _, _, _, hΓ₂, hA₂, rfl, c₂⟩ := h₂
      cases c₁; cases c₂
      have hS := hSΓ hΓ₁ hΓ₂
      have hc := rcSC (sIso hS₀).hom (sIso (scSy hS₀)).hom eK₀
      have hId : (sIso hS₀).hom ≫ (sIso (scSy hS₀)).hom = 𝟙 _ := by
        rw [sIso_scSy hS₀, (sIso hS₀).hom_inv_id]
      rw [hId] at hc
      have hR₃ : RO (sIso hS₀).hom eK₀ (subE (sIso (scSy hS₀)).hom eK₀) :=
        rcTr (rcSy (rcSId eK₀)) hc
      have h14 := rcOnC (iTyU _ hA₁ hK₁ (iCtxU _ hΓ₁ hX₁))
        (rcOnC (hRA hX₁ hX₁ hK₁ hK₀ (scRf eX₁))
          (rcOnC hR₃ (iTyU _ hK₂ hA₂ (iCtxU _ hX₂ hΓ₂))))
      have hEqS : (sIso (iCtxU _ hΓ₁ hX₁)).hom ≫ (sIso (scRf eX₁)).hom ≫ (sIso hS₀).hom ≫
          (sIso (iCtxU _ hX₂ hΓ₂)).hom = (sIso hS).hom :=
        sUniq hS (presSCmp (sPres _) (presSCmp (sPres _) (presSCmp (sPres hS₀) (sPres _))))
      exact elCoh hS ((rcOnCg hEqS).mp h14)⟩

private theorem subEq_core : ∀ {Δ Γ : CtxExpr} {σ τ : SubExpr}, SubEq Δ Γ σ τ →
    (∃ X eX, ICtx Δ X eX) ∧ (∃ Y eY, ICtx Γ Y eY) ∧
    (∀ {X Y : Sch} {eX : SEnc X} {eY : SEnc Y}, ICtx Δ X eX → ICtx Γ Y eY →
      ∃ f₁ : X ⟶ Y, ISub σ eX eY f₁) ∧
    (∀ {X Y : Sch} {eX : SEnc X} {eY : SEnc Y}, ICtx Δ X eX → ICtx Γ Y eY →
      ∃ f₂ : X ⟶ Y, ISub τ eX eY f₂) ∧
    (∀ {X₁ Y₁ X₂ Y₂ : Sch} {eX₁ : SEnc X₁} {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂} {eY₂ : SEnc Y₂}
        {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂},
      ICtx Δ X₁ eX₁ → ICtx Γ Y₁ eY₁ → ICtx Δ X₂ eX₂ → ICtx Γ Y₂ eY₂ →
      ISub σ eX₁ eY₁ f₁ → ISub τ eX₂ eY₂ f₂ →
      ∀ (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂), f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂)
  | _, _, _, _, .subRefl hσ =>
    let ⟨⟨X₀, eX₀, hX₀⟩, ⟨Y₀, eY₀, hY₀⟩, hs⟩ := subWf_core hσ
    ⟨⟨X₀, eX₀, hX₀⟩, ⟨Y₀, eY₀, hY₀⟩, hs, hs, fun _ _ _ _ h₁ h₂ hX hY ↦ iSubU_on h₁ h₂ hX hY⟩
  | _, _, _, _, .subSymm h =>
    let ⟨hΔ, hΓ, hs, ht, hsq⟩ := subEq_core h
    ⟨hΔ, hΓ, ht, hs, @fun _ _ _ _ _ _ _ _ f₁ f₂ hX₁ hY₁ hX₂ hY₂ h₁ h₂ hX hY ↦ by
      have hcomm := hsq hX₂ hY₂ hX₁ hY₁ h₂ h₁ (scSy hX) (scSy hY)
      rw [(sUniq (scSy hX) (presSInv (sIso hX) (sPres hX))).symm,
        (sUniq (scSy hY) (presSInv (sIso hY) (sPres hY))).symm] at hcomm
      calc f₁ ≫ (sIso hY).hom
          = ((sIso hX).hom ≫ (sIso hX).inv) ≫ f₁ ≫ (sIso hY).hom := by
              rw [(sIso hX).hom_inv_id, Category.id_comp]
        _ = (sIso hX).hom ≫ ((sIso hX).inv ≫ f₁) ≫ (sIso hY).hom := by
              simp only [Category.assoc]
        _ = (sIso hX).hom ≫ (f₂ ≫ (sIso hY).inv) ≫ (sIso hY).hom := by rw [hcomm]
        _ = (sIso hX).hom ≫ f₂ := by
              simp only [Category.assoc, (sIso hY).inv_hom_id, Category.comp_id]⟩
  | _, _, _, _, .subTrans h₁ h₂ =>
    let ⟨⟨X₀, eX₀, hX₀⟩, ⟨Y₀, eY₀, hY₀⟩, hs₁, ht₁, hsq₁⟩ := subEq_core h₁
    let ⟨_, _, _, ht₂, hsq₂⟩ := subEq_core h₂
    let ⟨f₀, hf₀⟩ := ht₁ hX₀ hY₀
    ⟨⟨X₀, eX₀, hX₀⟩, ⟨Y₀, eY₀, hY₀⟩, hs₁, ht₂, fun hX₁ hY₁ hX₂ hY₂ hf₁ hf₂ hX hY ↦ by
      have hX₁₀ := iCtxU _ hX₁ hX₀; have hX₀₂ := iCtxU _ hX₀ hX₂
      have hY₁₀ := iCtxU _ hY₁ hY₀; have hY₀₂ := iCtxU _ hY₀ hY₂
      have c₁ := hsq₁ hX₁ hY₁ hX₀ hY₀ hf₁ hf₀ hX₁₀ hY₁₀
      have c₂ := hsq₂ hX₀ hY₀ hX₂ hY₂ hf₀ hf₂ hX₀₂ hY₀₂
      rw [(sUniq hX (presSCmp (sPres hX₁₀) (sPres hX₀₂))).symm,
        (sUniq hY (presSCmp (sPres hY₁₀) (sPres hY₀₂))).symm,
        ← Category.assoc _ (sIso hY₁₀).hom, c₁, Category.assoc, c₂, Category.assoc]⟩
  | _, _, _, _, .subEqConv h hΔ hΓ =>
    let ⟨⟨X₀, eX₀, hX₀⟩, ⟨Y₀, eY₀, hY₀⟩, hs, ht, hsq⟩ := subEq_core h
    let ⟨_, ⟨X', eX', hX'⟩, hSΔ⟩ := ctxEq_core hΔ
    let ⟨_, ⟨Y', eY', hY'⟩, hSΓ⟩ := ctxEq_core hΓ
    let ⟨g₁, hg₁⟩ := hs hX₀ hY₀; let ⟨g₂, hg₂⟩ := ht hX₀ hY₀
    let hSX := hSΔ hX₀ hX'; let hSY := hSΓ hY₀ hY'
    have c₀ := hsq hX₀ hY₀ hX₀ hY₀ hg₁ hg₂ (scRf eX₀) (scRf eY₀)
    have cg : g₁ = g₂ := by simpa [sIso_scRf] using c₀
    mkSubEqId hX' hY' (iSubCv hg₁ (scSy hSX) hSY) (iSubCv hg₂ (scSy hSX) hSY) (by rw [cg])
  | _, _, _, _, .compCong hσ hτ =>
    let ⟨⟨X₀, eX₀, hX₀⟩, ⟨Y₀, eY₀, hY₀⟩, hs₁, hs₂, hsq₁⟩ := subEq_core hσ
    let ⟨_, ⟨Z₀, eZ₀, hZ₀⟩, ht₁, ht₂, hsq₂⟩ := subEq_core hτ
    let ⟨f₁, hf₁⟩ := hs₁ hX₀ hY₀; let ⟨f₂, hf₂⟩ := hs₂ hX₀ hY₀
    let ⟨g₁, hg₁⟩ := ht₁ hY₀ hZ₀; let ⟨g₂, hg₂⟩ := ht₂ hY₀ hZ₀
    have hcf := hsq₁ hX₀ hY₀ hX₀ hY₀ hf₁ hf₂ (scRf eX₀) (scRf eY₀)
    have hcg := hsq₂ hY₀ hZ₀ hY₀ hZ₀ hg₁ hg₂ (scRf eY₀) (scRf eZ₀)
    have hf : f₁ = f₂ := by simpa [sIso_scRf] using hcf
    have hg : g₁ = g₂ := by simpa [sIso_scRf] using hcg
    mkSubEqId hX₀ hZ₀ ⟨_, _, _, _, _, _, f₁, g₁, hf₁, hg₁, slRf _ _ _⟩
      ⟨_, _, _, _, _, _, f₂, g₂, hf₂, hg₂, slRf _ _ _⟩ (by rw [hf, hg])
  | _, _, _, _, .projCong hΓ hA => by
    obtain ⟨⟨X₀₁, eX₀₁, hX₀₁⟩, ⟨X₀₂, eX₀₂, hX₀₂⟩, hSΓ⟩ := ctxEq_core hΓ
    obtain ⟨_, hA₁_ty, hA₂_ty, hRA⟩ := tyEq_core hA
    obtain ⟨K₁, eK₁, hK₁⟩ := hA₁_ty hX₀₁; obtain ⟨K₀, eK₀, hK₀⟩ := hA₂_ty hX₀₁
    have hX₀ := hSΓ hX₀₁ hX₀₂
    have hK₀_ro := hRA hX₀₁ hX₀₁ hK₁ hK₀ (scRf eX₀₁)
    have hK₂ : ITy _ eX₀₂ (subI (sIso (scSy hX₀)).hom K₀) (subE (sIso (scSy hX₀)).hom eK₀) :=
      iTyCv _ hK₀ (scSy hX₀) (rcRf _)
    have hc := rcSC (sIso hX₀).hom (sIso (scSy hX₀)).hom eK₀
    have hId : (sIso hX₀).hom ≫ (sIso (scSy hX₀)).hom = 𝟙 _ := by
      rw [sIso_scSy hX₀, (sIso hX₀).hom_inv_id]
    rw [hId] at hc
    have hK : RO (sIso hX₀).hom eK₁ (subE (sIso (scSy hX₀)).hom eK₀) :=
      rcSTOn (rc_of_ro_id hK₀_ro) (rcTr (rcSy (rcSId eK₀)) hc)
    have hProj₂ : ISub (.proj _ _) (eSE eX₀₂ (subE (sIso (scSy hX₀)).hom eK₀)) eX₀₂
        (proj (subI (sIso (scSy hX₀)).hom K₀)) := iSub_proj hX₀₂ hK₂
    have hEqP : proj K₁ = (sIso (elCoh hX₀ hK)).hom ≫
        proj (subI (sIso (scSy hX₀)).hom K₀) ≫ (sIso (scSy hX₀)).hom := by
      rw [← Category.assoc, elProj hX₀ hK, Category.assoc, sIso_scSy hX₀,
        (sIso hX₀).hom_inv_id, Category.comp_id]
    exact mkSubEqId (iCtx_ext hX₀₁ hK₁) hX₀₁ (iSub_proj hX₀₁ hK₁)
      (iSubCv hProj₂ (elCoh hX₀ hK) (scSy hX₀)) hEqP
  | _, _, _, _, .evalCong ha =>
    let ⟨⟨X₀, eX₀, hX₀⟩, hA_ty, hm₁, hm₂, htm⟩ := tmEq_core ha
    let ⟨K, eK, hK⟩ := hA_ty hX₀
    let ⟨ta₁, hta₁⟩ := hm₁ hX₀ hK; let ⟨ta₂, hta₂⟩ := hm₂ hX₀ hK
    have htc := htm hX₀ hX₀ hK hK hta₁ hta₂ (scRf eX₀) (ro_refl eX₀ eK)
    have hEl := elCoh (scRf eX₀) (ro_refl eX₀ eK)
    mkSubEq hX₀ (iCtx_ext hX₀ hK) hX₀ (iCtx_ext hX₀ hK)
      ⟨_, eX₀, K, eK, ta₁, hX₀, hK, hta₁, slRf _ _ _⟩
      ⟨_, eX₀, K, eK, ta₂, hX₀, hK, hta₂, slRf _ _ _⟩
      (scRf eX₀) hEl (secTC (scRf eX₀) (ro_refl eX₀ eK) htc)
  | _, _, _, _, .liftCong hA hσ => by
    obtain ⟨⟨X₀, eX₀, hX₀⟩, hA_ty⟩ := tyWf_core hA
    obtain ⟨⟨Y₀, eY₀, hY₀⟩, _, hs₁, hs₂, hsq⟩ := subEq_core hσ
    obtain ⟨K, eK, hK⟩ := hA_ty hX₀
    obtain ⟨f₁, hf₁⟩ := hs₁ hY₀ hX₀; obtain ⟨f₂, hf₂⟩ := hs₂ hY₀ hX₀
    have hc := hsq hY₀ hX₀ hY₀ hX₀ hf₁ hf₂ (scRf eY₀) (scRf eX₀)
    have hSub := rcComm (scRf eX₀) (scRf eY₀) (ro_refl eX₀ eK) hc
    let hSub₁ := iTy_sub hf₁ hK
    let hLift₂ : ISub (.lift _ _ _ _) (eSE eY₀ (subE f₂ eK)) (eSE eX₀ eK) (liftHom f₂ K) :=
      ⟨_, _, _, _, _, _, _, hX₀, hY₀, hK, hf₂, slRf _ _ _⟩
    have hid : (sIso (elCoh (scRf eX₀) (ro_refl eX₀ eK))).hom = 𝟙 _ :=
      (sUniq _ (presSId _)).symm
    have hcomm := liftComm (scRf eX₀) (scRf eY₀) (ro_refl eX₀ eK) hc hSub
    rw [hid, Category.comp_id] at hcomm
    exact mkSubEqId (iCtx_ext hY₀ hSub₁) (iCtx_ext hX₀ hK)
      ⟨_, _, eX₀, eY₀, K, eK, f₁, hX₀, hY₀, hK, hf₁, slRf _ _ _⟩
      (iSubCv hLift₂ (elCoh (scRf eY₀) hSub) (scRf _))
      (by rw [sIso_scRf, Category.comp_id, hcomm])
  | _, _, _, _, .substAssoc hΓ hΔ hΘ hΛ hσ hτ hυ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨Z₀, eZ₀, hZ₀⟩ := ctxWf_core hΘ; let ⟨W₀, eW₀, hW₀⟩ := ctxWf_core hΛ
    let ⟨f, hf⟩ := (subWf_core hσ).2.2 hX₀ hY₀; let ⟨g, hg⟩ := (subWf_core hτ).2.2 hY₀ hZ₀
    let ⟨k, hk⟩ := (subWf_core hυ).2.2 hZ₀ hW₀
    mkSubEqId hX₀ hW₀ ⟨_, _, _, _, _, _, f, g ≫ k, hf, ⟨_, _, _, _, _, _, g, k, hg, hk, slRf _ _ _⟩,
      slRf _ _ _⟩ ⟨_, _, _, _, _, _, f ≫ g, k, ⟨_, _, _, _, _, _, f, g, hf, hg, slRf _ _ _⟩, hk,
      slRf _ _ _⟩ (Category.assoc f g k).symm
  | _, _, _, _, .substIdLeft hΓ hΔ hσ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨f, hf⟩ := (subWf_core hσ).2.2 hX₀ hY₀
    mkSubEqId hX₀ hY₀ ⟨_, _, _, _, _, _, f, 𝟙 Y₀, hf, ⟨_, eY₀, hY₀, slRf _ _ _⟩, slRf _ _ _⟩ hf
      (Category.comp_id f)
  | _, _, _, _, .substIdRight hΓ hΔ hσ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨f, hf⟩ := (subWf_core hσ).2.2 hX₀ hY₀
    mkSubEqId hX₀ hY₀ ⟨_, _, _, _, _, _, 𝟙 X₀, f, ⟨_, eX₀, hX₀, slRf _ _ _⟩, hf, slRf _ _ _⟩ hf
      (Category.id_comp f)
  | _, _, _, _, .sectionRule hΓ hA ha =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀
    let ⟨ta, hta⟩ := (tmWf_core ha).2.2 hX₀ hK
    mkSubEqId hX₀ hX₀ ⟨_, _, _, _, _, _, sec ta, proj K, ⟨_, eX₀, K, eK, ta, hX₀, hK, hta,
      slRf _ _ _⟩, ⟨_, eX₀, K, eK, hX₀, hK, slRf _ _ _⟩, slRf _ _ _⟩ ⟨_, eX₀, hX₀, slRf _ _ _⟩
      (sectionHom_comp_elementsProj ta)
  | _, _, _, _, .projectLift hΓ hΔ hA hσ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀; let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀
    let hSub : ITy (.subst _ _) eY₀ (subI f K) (subE f eK) := ⟨_, _, f, K, eK, hf, hK, rcRf _⟩
    mkSubEqId (iCtx_ext hY₀ hSub) hX₀ ⟨_, _, _, _, _, _, liftHom f K, proj K,
        ⟨_, _, eX₀, eY₀, K, eK, f, hX₀, hY₀, hK, hf, slRf _ _ _⟩,
        ⟨_, eX₀, K, eK, hX₀, hK, slRf _ _ _⟩, slRf _ _ _⟩
      ⟨_, _, _, _, _, _, proj (subI f K), f, ⟨_, eY₀, subI f K, subE f eK, hY₀, hSub, slRf _ _ _⟩,
        hf, slRf _ _ _⟩ (liftHom_comp_elementsProj f K)
  | _, _, _, _, .evalLift hΓ hΔ hA ha hσ =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀; let ⟨ta, hta⟩ := (tmWf_core ha).2.2 hX₀ hK
    let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀
    let hSubK : ITy (.subst _ _) eY₀ (subI f K) (subE f eK) := ⟨_, _, f, K, eK, hf, hK, rcRf _⟩
    let hSubTa : ITm (.subst _ _ _ _ _) eY₀ (subE f eK) (substTrm f ta) :=
      ⟨_, _, _, _, _, _, _, f, hX₀, hY₀, hK, hta, hf, tlRf _ _ _⟩
    mkSubEqId hY₀ (iCtx_ext hX₀ hK) ⟨_, _, _, _, _, _, sec (substTrm f ta), liftHom f K,
        ⟨_, eY₀, subI f K, subE f eK, substTrm f ta, hY₀, hSubK, hSubTa, slRf _ _ _⟩,
        ⟨_, _, eX₀, eY₀, K, eK, f, hX₀, hY₀, hK, hf, slRf _ _ _⟩, slRf _ _ _⟩
      ⟨_, _, _, _, _, _, f, sec ta, hf, ⟨_, eX₀, K, eK, ta, hX₀, hK, hta, slRf _ _ _⟩,
        slRf _ _ _⟩ (sectionHom_substTrm_comp_liftHom f ta)
  | _, _, _, _, .composeLift hΓ hΔ hΘ hA hσ hτ => by
    obtain ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; obtain ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    obtain ⟨Z₀, eZ₀, hZ₀⟩ := ctxWf_core hΘ; obtain ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀
    obtain ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀; obtain ⟨g, hg⟩ := (subWf_core hτ).2.2 hZ₀ hY₀
    let hKσ : ITy (.subst _ _) eY₀ (subI f K) (subE f eK) := ⟨_, _, f, K, eK, hf, hK, rcRf _⟩
    let hfg : ISub (.comp _ _) eZ₀ eX₀ (g ≫ f) := ⟨_, _, _, _, _, _, g, f, hg, hf, slRf _ _ _⟩
    let hKcomp : ITy (.subst _ (.comp _ _)) eZ₀ (subI (g ≫ f) K) (subE (g ≫ f) eK) :=
      ⟨_, _, g ≫ f, K, eK, hfg, hK, rcRf _⟩
    obtain ⟨hEl, hEq⟩ := composeLiftCoh eZ₀ eK f g
    let hComp : ISub (.comp (.lift _ _ _ _) (.lift _ _ _ _)) (eSE eZ₀ (subE g (subE f eK)))
        (eSE eX₀ eK) (liftHom g (subI f K) ≫ liftHom f K) :=
      ⟨_, _, _, _, _, _, liftHom g (subI f K), liftHom f K,
        ⟨_, _, _, _, _, _, g, hY₀, hZ₀, hKσ, hg, slRf _ _ _⟩,
        ⟨_, _, _, _, _, _, f, hX₀, hY₀, hK, hf, slRf _ _ _⟩, slRf _ _ _⟩
    exact mkSubEq (iCtx_ext hZ₀ hKcomp) (iCtx_ext hX₀ hK) (iCtx_ext hZ₀ hKcomp) (iCtx_ext hX₀ hK)
      (iSubCv hComp (scSy hEl) (scRf _))
      ⟨_, _, _, _, _, _, g ≫ f, hX₀, hZ₀, hK, hfg, slRf _ _ _⟩ (scRf _) (scRf _) (by
        simp only [sIso_scRf, Category.comp_id, Category.id_comp, sIso_scSy hEl,
          ← Category.assoc, hEq, Iso.inv_hom_id, Category.id_comp])
  | _, _, _, _, .diagonalLift hΓ hA =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀
    let hEl := iCtx_ext hX₀ hK
    let hProj : ISub (.proj _ _) (eSE eX₀ eK) eX₀ (proj K) := ⟨_, eX₀, K, eK, hX₀, hK, slRf _ _ _⟩
    let hK₁ : ITy (.subst _ _) (eSE eX₀ eK) (subI (proj K) K) (subE (proj K) eK) :=
      ⟨_, _, proj K, K, eK, hProj, hK, rcRf _⟩
    mkSubEqId hEl hEl ⟨_, _, _, _, _, _, sec (genericVar K), liftHom (proj K) K,
        ⟨_, _, _, _, genericVar K, hEl, hK₁, ⟨_, _, _, _, hX₀, hK, tlRf _ _ _⟩, slRf _ _ _⟩,
        ⟨_, _, _, _, _, _, proj K, hX₀, hEl, hK, hProj, slRf _ _ _⟩, slRf _ _ _⟩
      ⟨_, _, hEl, slRf _ _ _⟩ (sectionHom_genericVar_comp_liftHom_elementsProj K)
  | _, _, _, _, .faceComp i j hij =>
    mkSubEqId (iCtx_delta _) (iCtx_delta _)
      ⟨_, _, _, _, _, _, faceMap _ i, faceMap _ j, slRf _ _ _, slRf _ _ _, slRf _ _ _⟩
      ⟨_, _, _, _, _, _, faceMap _ _, faceMap _ i.castSucc, slRf _ _ _, slRf _ _ _, slRf _ _ _⟩
      (by convert faceMap_comp_faceMap hij using 3; ext; simp)

private theorem tyEq_core : ∀ {Γ : CtxExpr} {A B : TyExpr}, TyEq Γ A B →
    (∃ X eX, ICtx Γ X eX) ∧
    (∀ {X : Sch} {eX : SEnc X}, ICtx Γ X eX → ∃ (J₁ : RelCat X) (eJ₁ : REnc J₁), ITy A eX J₁ eJ₁) ∧
    (∀ {X : Sch} {eX : SEnc X}, ICtx Γ X eX → ∃ (J₂ : RelCat X) (eJ₂ : REnc J₂), ITy B eX J₂ eJ₂) ∧
    (∀ {X₁ X₂ : Sch} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} {J₁ : RelCat X₁} {J₂ : RelCat X₂}
        {eJ₁ : REnc J₁} {eJ₂ : REnc J₂}, ICtx Γ X₁ eX₁ → ICtx Γ X₂ eX₂ →
      ITy A eX₁ J₁ eJ₁ → ITy B eX₂ J₂ eJ₂ → ∀ (hX : SC eX₁ eX₂), RO (sIso hX).hom eJ₁ eJ₂)
  | _, _, _, .tyRefl hA =>
    let ⟨⟨X₀, eX₀, hX₀⟩, ht⟩ := tyWf_core hA
    ⟨⟨X₀, eX₀, hX₀⟩, ht, ht, fun _ _ hA₁ hA₂ hX ↦ iTyU _ hA₁ hA₂ hX⟩
  | _, _, _, .tySymm h =>
    let ⟨hΓ, hA, hB, hR⟩ := tyEq_core h
    ⟨hΓ, hB, hA, fun hΓ₁ hΓ₂ hB₁ hA₂ hX ↦ by
      have hInv : (sIso hX).hom = (sIso (scSy hX)).inv :=
        (sUniq hX (presSInv (sIso (scSy hX)) (sPres _))).symm
      rw [hInv]; exact rcOnInv (hR hΓ₂ hΓ₁ hA₂ hB₁ (scSy hX))⟩
  | _, _, _, .tyTrans h₁ h₂ =>
    let ⟨⟨X₀, eX₀, hΓ₀⟩, hA_ty, hB_ty, hR₁⟩ := tyEq_core h₁
    let ⟨_, _, hC_ty, hR₂⟩ := tyEq_core h₂
    let ⟨_, _, hB₀⟩ := hB_ty hΓ₀
    ⟨⟨X₀, eX₀, hΓ₀⟩, hA_ty, hC_ty, fun hΓ₁ hΓ₂ hA₁ hC₂ hX ↦ by
      have hX₁₀ := iCtxU _ hΓ₁ hΓ₀; have hX₀₂ := iCtxU _ hΓ₀ hΓ₂
      have hS : (sIso hX).hom = (sIso hX₁₀).hom ≫ (sIso hX₀₂).hom :=
        (sUniq hX (presSCmp (sPres hX₁₀) (sPres hX₀₂))).symm
      rw [hS]; exact rcOnC (hR₁ hΓ₁ hΓ₀ hA₁ hB₀ hX₁₀) (hR₂ hΓ₀ hΓ₂ hB₀ hC₂ hX₀₂)⟩
  | _, _, _, .tyEqConv h hΓΔ =>
    let ⟨⟨_, eX₀, hΓ₀⟩, hA_ty, hB_ty, hR⟩ := tyEq_core h
    let ⟨_, ⟨_, eX', hX'⟩, hSΓ⟩ := ctxEq_core hΓΔ
    let ⟨_, _, hKA⟩ := hA_ty hΓ₀; let ⟨_, _, hKB⟩ := hB_ty hΓ₀
    let hS := scSy (hSΓ hΓ₀ hX')
    mkTyEq hX' hX' (iTyCv _ hKA hS (rcRf _)) (iTyCv _ hKB hS (rcRf _)) (scRf eX')
      (rcComm (scRf eX₀) (scRf eX') (hR hΓ₀ hΓ₀ hKA hKB (scRf eX₀))
        (by rw [sIso_scRf, sIso_scRf, Category.comp_id, Category.id_comp]))
  | _, _, _, .tySubstCong hA hσ =>
    let ⟨⟨_, eX₀, hX₀⟩, hA₁_ty, hA₂_ty, hRA⟩ := tyEq_core hA
    let ⟨⟨Y₀, eY₀, hY₀⟩, _, hs₁, hs₂, hsq⟩ := subEq_core hσ
    let ⟨f₁, hf₁⟩ := hs₁ hY₀ hX₀; let ⟨f₂, hf₂⟩ := hs₂ hY₀ hX₀
    let ⟨K₁, eK₁, hK₁⟩ := hA₁_ty hX₀; let ⟨K₂, eK₂, hK₂⟩ := hA₂_ty hX₀
    have hcomm := hsq hY₀ hX₀ hY₀ hX₀ hf₁ hf₂ (scRf eY₀) (scRf eX₀)
    have hKA := hRA hX₀ hX₀ hK₁ hK₂ (scRf eX₀)
    have hR := rcComm (scRf eX₀) (scRf eY₀) hKA hcomm
    mkTyEq hY₀ hY₀ ⟨_, _, f₁, K₁, eK₁, hf₁, hK₁, rcRf _⟩ ⟨_, _, f₂, K₂, eK₂, hf₂, hK₂, rcRf _⟩
      (scRf eY₀) hR
  | _, _, _, .piCong hA hB => by
    obtain ⟨⟨X₀, eX₀, hX₀⟩, hA₁_ty, hA₂_ty, hRA⟩ := tyEq_core hA
    obtain ⟨_, hB₁_ty, hB₂_ty, hRB⟩ := tyEq_core hB
    obtain ⟨I₁, eI₁, hI₁⟩ := hA₁_ty hX₀; obtain ⟨I₂, eI₂, hI₂⟩ := hA₂_ty hX₀
    have hEl₁ := iCtx_ext hX₀ hI₁
    obtain ⟨G₁, eG₁, hG₁⟩ := hB₁_ty hEl₁; obtain ⟨G₂, eG₂, hG₂⟩ := hB₂_ty hEl₁
    have hI := hRA hX₀ hX₀ hI₁ hI₂ (scRf eX₀)
    have hG := hRB hEl₁ hEl₁ hG₁ hG₂ (scRf _)
    have hElC := elCoh (scRf eX₀) hI
    have hG₂' : ITy _ (eSE eX₀ eI₂) (subI (sIso hElC).inv G₂) (subE (sIso hElC).inv eG₂) :=
      iTyCv _ hG₂ (scSy hElC) (by rw [sIso_scSy hElC]; exact rcRf _)
    have hG' : RO (sIso hElC).hom eG₁ (subE (sIso hElC).inv eG₂) := by
      have hc := rcSC (sIso hElC).hom (sIso hElC).inv eG₂
      rw [(sIso hElC).hom_inv_id] at hc
      exact rcTr (rc_of_ro_id hG) (rcTr (rcSy (rcSId eG₂)) hc)
    exact mkTyEq hX₀ hX₀ ⟨_, _, _, _, hI₁, hG₁, rcRf _⟩ ⟨_, _, _, _, hI₂, hG₂', rcRf _⟩
      (scRf eX₀) (piRCoh (scRf eX₀) hI hG')
  | _, _, _, .sigmaCong hA hB => by
    obtain ⟨⟨X₀, eX₀, hX₀⟩, hA₁_ty, hA₂_ty, hRA⟩ := tyEq_core hA
    obtain ⟨_, hB₁_ty, hB₂_ty, hRB⟩ := tyEq_core hB
    obtain ⟨I₁, eI₁, hI₁⟩ := hA₁_ty hX₀; obtain ⟨I₂, eI₂, hI₂⟩ := hA₂_ty hX₀
    have hEl₁ := iCtx_ext hX₀ hI₁
    obtain ⟨G₁, eG₁, hG₁⟩ := hB₁_ty hEl₁; obtain ⟨G₂, eG₂, hG₂⟩ := hB₂_ty hEl₁
    have hI := hRA hX₀ hX₀ hI₁ hI₂ (scRf eX₀)
    have hG := hRB hEl₁ hEl₁ hG₁ hG₂ (scRf _)
    have hElC := elCoh (scRf eX₀) hI
    have hG₂' : ITy _ (eSE eX₀ eI₂) (subI (sIso hElC).inv G₂) (subE (sIso hElC).inv eG₂) :=
      iTyCv _ hG₂ (scSy hElC) (by rw [sIso_scSy hElC]; exact rcRf _)
    have hG' : RO (sIso hElC).hom eG₁ (subE (sIso hElC).inv eG₂) := by
      have hc := rcSC (sIso hElC).hom (sIso hElC).inv eG₂
      rw [(sIso hElC).hom_inv_id] at hc
      exact rcTr (rc_of_ro_id hG) (rcTr (rcSy (rcSId eG₂)) hc)
    exact mkTyEq hX₀ hX₀ ⟨_, _, _, _, hI₁, hG₁, rcRf _⟩ ⟨_, _, _, _, hI₂, hG₂', rcRf _⟩
      (scRf eX₀) (sgRCoh (scRf eX₀) hI hG')
  | _, _, _, .idCong hA => by
    obtain ⟨⟨X₀, eX₀, hX₀⟩, hA₁_ty, hA₂_ty, hRA⟩ := tyEq_core hA
    obtain ⟨K₁, eK₁, hK₁⟩ := hA₁_ty hX₀; obtain ⟨K₂, eK₂, hK₂⟩ := hA₂_ty hX₀
    have hK := hRA hX₀ hX₀ hK₁ hK₂ (scRf eX₀)
    have hK₁' := iTy_sub (iSub_proj hX₀ hK₁) hK₁
    have hEl₂ := iCtx_ext (iCtx_ext hX₀ hK₁) hK₁'
    have hElC := elCoh (scRf eX₀) hK
    have hSub := rcComm (scRf eX₀) hElC hK (elProj (scRf eX₀) hK).symm
    have hIdB := elCoh hElC hSub
    have h2 : ITy (.idTy _) (idSE eX₀ eK₂) (idInstance K₂) (idR K₂) :=
      ⟨X₀, eX₀, K₂, eK₂, scRf _, hK₂, ro_refl _ _⟩
    exact mkTyEq hEl₂ hEl₂ ⟨X₀, eX₀, K₁, eK₁, scRf _, hK₁, ro_refl _ _⟩
      (iTyCv _ h2 hIdB (rcRf _)) (scRf _) (ro_id_of_rc _ (idREncCoh eX₀ eX₀ eK₁ eK₂ hIdB))
  | _, _, _, .sumCong hA hB =>
    let ⟨⟨X₀, eX₀, hX₀⟩, hA₁_ty, hA₂_ty, hRA⟩ := tyEq_core hA
    let ⟨_, hB₁_ty, hB₂_ty, hRB⟩ := tyEq_core hB
    let ⟨_, _, hI₁⟩ := hA₁_ty hX₀; let ⟨_, _, hI₂⟩ := hA₂_ty hX₀
    let ⟨_, _, hK₁⟩ := hB₁_ty hX₀; let ⟨_, _, hK₂⟩ := hB₂_ty hX₀
    have hI := hRA hX₀ hX₀ hI₁ hI₂ (scRf eX₀)
    have hK := hRB hX₀ hX₀ hK₁ hK₂ (scRf eX₀)
    mkTyEq hX₀ hX₀ ⟨_, _, _, _, hI₁, hK₁, rcRf _⟩ ⟨_, _, _, _, hI₂, hK₂, rcRf _⟩
      (scRf eX₀) (smRCoh (scRf eX₀) hI hK)
  | _, _, _, .typeTransferComp hΓ hΔ hΘ hA hσ hτ =>
    let ⟨_, _, hX₀⟩ := ctxWf_core hΓ; let ⟨_, _, hY₀⟩ := ctxWf_core hΔ
    let ⟨Z₀, eZ₀, hZ₀⟩ := ctxWf_core hΘ; let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀
    let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀; let ⟨g, hg⟩ := (subWf_core hτ).2.2 hZ₀ hY₀
    mkTyEq hZ₀ hZ₀ ⟨_, _, g ≫ f, K, eK, ⟨_, _, _, _, _, _, g, f, hg, hf, slRf _ _ _⟩, hK,
      rcRf _⟩ ⟨_, _, g, subI f K, subE f eK, hg, ⟨_, _, f, K, eK, hf, hK, rcRf _⟩, rcRf _⟩
      (scRf eZ₀) (ro_id_of_rc eZ₀ (rcSC g f eK))
  | _, _, _, .typeTransferId hΓ hA =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀
    mkTyEq hX₀ hX₀ ⟨_, _, 𝟙 X₀, K, eK, ⟨_, eX₀, hX₀, slRf _ _ _⟩, hK, rcRf _⟩ hK
      (scRf eX₀) (ro_id_of_rc eX₀ (rcSId eK))
  | _, _, _, .piSubst hΓ hΔ hA hB hσ =>
    let ⟨_, _, hX₀⟩ := ctxWf_core hΓ; let ⟨Y₀, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨I, eI, hI⟩ := (tyWf_core hA).2 hX₀; let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀
    let ⟨G, eG, hG⟩ := (tyWf_core hB).2 (iCtx_ext hX₀ hI)
    let hfD := iSubDisp (by exact hf)
    mkTyEq hY₀ hY₀ ⟨_, _, f, piProd I G, piR eI eG, hf, ⟨_, _, _, _, hI, hG, rcRf _⟩, rcRf _⟩
      ⟨_, _, _, _, ⟨_, _, f, I, eI, hf, hI, rcRf _⟩,
        ⟨_, _, liftHom f I, G, eG, ⟨_, _, _, _, _, _, f, hX₀, hY₀, hI, hf, slRf _ _ _⟩, hG, rcRf _⟩,
        rcRf _⟩
      (scRf eY₀) (ro_id_of_rc eY₀ ⟨piProdSubstIso hfD I G, piSubPres hfD eI eG⟩)

private theorem tmEq_core : ∀ {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr}, TmEq Γ A t u →
    (∃ X eX, ICtx Γ X eX) ∧
    (∀ {X : Sch} {eX : SEnc X}, ICtx Γ X eX → ∃ (J : RelCat X) (eJ : REnc J), ITy A eX J eJ) ∧
    (∀ {X : Sch} {eX : SEnc X} {J : RelCat X} {eJ : REnc J},
      ICtx Γ X eX → ITy A eX J eJ → ∃ tm₁ : Trm J, ITm t eX eJ tm₁) ∧
    (∀ {X : Sch} {eX : SEnc X} {J : RelCat X} {eJ : REnc J},
      ICtx Γ X eX → ITy A eX J eJ → ∃ tm₂ : Trm J, ITm u eX eJ tm₂) ∧
    (∀ {X₁ X₂ : Sch} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} {J₁ : RelCat X₁} {J₂ : RelCat X₂}
        {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {tm₁ : Trm J₁} {tm₂ : Trm J₂},
      ICtx Γ X₁ eX₁ → ICtx Γ X₂ eX₂ → ITy A eX₁ J₁ eJ₁ → ITy A eX₂ J₂ eJ₂ →
      ITm t eX₁ eJ₁ tm₁ → ITm u eX₂ eJ₂ tm₂ →
      ∀ (hX : SC eX₁ eX₂) (hJ : RO (sIso hX).hom eJ₁ eJ₂), TC hX hJ tm₁ tm₂)
  | _, _, _, _, .tmRefl ht =>
    let ⟨hΓ, hA, htm⟩ := tmWf_core ht
    ⟨hΓ, hA, htm, htm, fun _ _ _ _ ht₁ ht₂ hX hJ ↦ iTmU _ ht₁ ht₂ hX hJ⟩
  | _, _, _, _, .tmSymm h =>
    let ⟨hΓ, hA, hm₁, hm₂, htc⟩ := tmEq_core h
    ⟨hΓ, hA, hm₂, hm₁, fun h₁ h₂ hJ₁ hJ₂ ht₁ ht₂ hX hJ ↦
      tcSy hX hJ (htc h₂ h₁ hJ₂ hJ₁ ht₂ ht₁ (scSy hX) (ro_symm hX hJ))⟩
  | _, _, _, _, .tmTrans h₁ h₂ =>
    let ⟨⟨X₀, eX₀, hΓ₀⟩, hA_ty, hm₁, hm_mid, htc₁⟩ := tmEq_core h₁
    let ⟨_, _, _, hm₂, htc₂⟩ := tmEq_core h₂
    let ⟨_, _, hA₀⟩ := hA_ty hΓ₀
    let ⟨tm₀, htm₀⟩ := hm_mid hΓ₀ hA₀
    ⟨⟨X₀, eX₀, hΓ₀⟩, hA_ty, hm₁, hm₂, fun hΓ₁ hΓ₂ hJ₁ hJ₂ ht₁ ht₂ hX hJ ↦ by
      have hX₁₀ := iCtxU _ hΓ₁ hΓ₀; have hX₀₂ := iCtxU _ hΓ₀ hΓ₂
      have hJ₁₀ := iTyU _ hJ₁ hA₀ hX₁₀; have hJ₀₂ := iTyU _ hA₀ hJ₂ hX₀₂
      exact tcTr hX hJ (htc₁ hΓ₁ hΓ₀ hJ₁ hA₀ ht₁ htm₀ hX₁₀ hJ₁₀)
        (htc₂ hΓ₀ hΓ₂ hA₀ hJ₂ htm₀ ht₂ hX₀₂ hJ₀₂)⟩
  | _, _, _, _, .tmEqConv h hΓΔ hAB => by
    obtain ⟨⟨_, eX₀, hΓ₀⟩, hA_ty, hm₁, hm₂, htc_fn⟩ := tmEq_core h
    obtain ⟨_, ⟨_, eX', hX'⟩, hSΓ⟩ := ctxEq_core hΓΔ
    obtain ⟨_, _, hB_ty, hR⟩ := tyEq_core hAB
    obtain ⟨_, eK₁, hA₀⟩ := hA_ty hΓ₀; obtain ⟨_, eK₂, hB₀⟩ := hB_ty hΓ₀
    obtain ⟨ta₁, hta₁⟩ := hm₁ hΓ₀ hA₀; obtain ⟨ta₂, hta₂⟩ := hm₂ hΓ₀ hA₀
    have htc := htc_fn hΓ₀ hΓ₀ hA₀ hA₀ hta₁ hta₂ (scRf eX₀) (ro_refl eX₀ eK₁)
    have hR₀ := hR hΓ₀ hΓ₀ hA₀ hB₀ (scRf eX₀)
    have hR_inv : RO (sIso (scRf eX₀)).hom eK₂ eK₁ := ro_id_of_rc eX₀ (rcSy (rc_of_ro_id hR₀))
    obtain ⟨tb₁, htb₁⟩ := tcEx (scRf eX₀) hR_inv ta₁
    obtain ⟨tb₂, htb₂⟩ := tcEx (scRf eX₀) hR_inv ta₂
    have htb₁' : ITm _ eX₀ eK₂ tb₁ := iTmCv hta₁ (scRf eX₀) hR_inv htb₁
    have htb₂' : ITm _ eX₀ eK₂ tb₂ := iTmCv hta₂ (scRf eX₀) hR_inv htb₂
    have htc' : TC (scRf eX₀) (ro_refl eX₀ eK₂) tb₁ tb₂ :=
      tcTr (scRf eX₀) (ro_refl eX₀ eK₂) htb₁ (tcTr (scRf eX₀) hR₀ htc
        (tcSy (scRf eX₀) hR₀ htb₂))
    have hS := scSy (hSΓ hΓ₀ hX')
    have hB' : ITy _ eX' (subI (sIso hS).hom _) (subE (sIso hS).hom eK₂) := iTyCv _ hB₀ hS (rcRf _)
    obtain ⟨tc₁, htc₁⟩ := tcEx hS (rcRf _) tb₁; obtain ⟨tc₂, htc₂⟩ := tcEx hS (rcRf _) tb₂
    exact mkTmEq hX' hX' hB' hB' (iTmCv htb₁' hS (rcRf _) htc₁) (iTmCv htb₂' hS (rcRf _) htc₂)
      (scRf eX') (ro_refl eX' _) (tcTr (scRf eX') (ro_refl eX' _) htc₁
        (tcTr (scSy hS) (ro_symm hS (rcRf _)) htc'
          (tcSy (scSy hS) (ro_symm hS (rcRf _)) htc₂)))
  | _, _, _, _, .tmSubstCong ha hσ =>
    let ⟨⟨X₀, eX₀, hX₀⟩, hA_ty, hm₁, hm₂, hta_fn⟩ := tmEq_core ha
    let ⟨⟨_, eY₀, hY₀⟩, _, hs₁, hs₂, hsq⟩ := subEq_core hσ
    let ⟨K, eK, hK⟩ := hA_ty hX₀
    let ⟨ta₁, hta₁⟩ := hm₁ hX₀ hK; let ⟨ta₂, hta₂⟩ := hm₂ hX₀ hK
    let ⟨f₁, hf₁⟩ := hs₁ hY₀ hX₀; let ⟨f₂, hf₂⟩ := hs₂ hY₀ hX₀
    have hcomm := hsq hY₀ hX₀ hY₀ hX₀ hf₁ hf₂ (scRf eY₀) (scRf eX₀)
    have hSub := rcComm (scRf eX₀) (scRf eY₀) (ro_refl eX₀ eK) hcomm
    have hta := hta_fn hX₀ hX₀ hK hK hta₁ hta₂ (scRf eX₀) (ro_refl eX₀ eK)
    have htc := substTC (scRf eX₀) (scRf eY₀) (ro_refl eX₀ eK) hcomm hSub hta
    have hS₁ : ITm (.subst _ _ _ _ _) eY₀ (subE f₁ eK) (substTrm f₁ ta₁) :=
      ⟨_, _, _, _, _, _, _, _, hX₀, hY₀, hK, hta₁, hf₁, tlRf _ _ _⟩
    have hS₂ : ITm (.subst _ _ _ _ _) eY₀ (subE f₂ eK) (substTrm f₂ ta₂) :=
      ⟨_, _, _, _, _, _, _, _, hX₀, hY₀, hK, hta₂, hf₂, tlRf _ _ _⟩
    have hTY₁ := iTy_sub hf₁ hK
    have hTY₂ : ITy (.subst _ _) eY₀ (subI f₂ K) (subE f₂ eK) :=
      iTyCv _ hTY₁ (scRf eY₀) (ro_id_of_rc eY₀ (rcSy (rc_of_ro_id hSub)))
    mkTmEq hY₀ hY₀ hTY₁ hTY₂ hS₁ hS₂ (scRf eY₀) hSub htc
  | _, _, _, _, .lamCong hb => by
    obtain ⟨⟨_, _, hX₁⟩, hB_ty, hm₁, hm₂, htb_fn⟩ := tmEq_core hb
    obtain ⟨X₀, eX₀, K, eK, hX₀, hK, rfl, h1⟩ := hX₁; cases h1
    have hEl := iCtx_ext hX₀ hK
    obtain ⟨G, eG, hG⟩ := hB_ty hEl
    obtain ⟨tb₁, htb₁⟩ := hm₁ hEl hG; obtain ⟨tb₂, htb₂⟩ := hm₂ hEl hG
    have htc := lamTC (scRf eX₀) (ro_refl eX₀ eK) (ro_refl _ eG)
      (htb_fn hEl hEl hG hG htb₁ htb₂ (scRf _) (ro_refl _ eG)) (ro_refl eX₀ (piR eK eG))
    have hPi : ITy (.pi _ _) eX₀ (piProd K G) (piR eK eG) := ⟨_, _, _, _, hK, hG, rcRf _⟩
    exact mkTmEq hX₀ hX₀ hPi hPi ⟨_, _, _, _, _, _, _, hX₀, hK, hG, htb₁, tlRf _ _ _⟩
      ⟨_, _, _, _, _, _, _, hX₀, hK, hG, htb₂, tlRf _ _ _⟩ (scRf eX₀) (ro_refl eX₀ _) htc
  | _, _, _, _, .appCong hf => by
    obtain ⟨⟨X₀, eX₀, hX₀⟩, hPi_ty, hm₁, hm₂, htf_fn⟩ := tmEq_core hf
    obtain ⟨_, _, hPi₀⟩ := hPi_ty hX₀
    obtain ⟨tf₀₁, htf₀₁⟩ := hm₁ hX₀ hPi₀; obtain ⟨tf₀₂, htf₀₂⟩ := hm₂ hX₀ hPi₀
    obtain ⟨K, eK, G, eG, hK, hG, hRC⟩ := id hPi₀
    have hRinv := ro_id_of_rc eX₀ (rcSy hRC)
    obtain ⟨tf₁, htc₁⟩ := tcEx (scRf eX₀) hRinv tf₀₁
    obtain ⟨tf₂, htc₂⟩ := tcEx (scRf eX₀) hRinv tf₀₂
    have htf₁ : ITm _ eX₀ (piR eK eG) tf₁ := iTmCv htf₀₁ (scRf eX₀) hRinv htc₁
    have htf₂ : ITm _ eX₀ (piR eK eG) tf₂ := iTmCv htf₀₂ (scRf eX₀) hRinv htc₂
    have htf := tcTr (scRf eX₀) (ro_refl eX₀ (piR eK eG))
      (tcTr (scRf eX₀) hRinv htc₁ (htf_fn hX₀ hX₀ hPi₀ hPi₀ htf₀₁ htf₀₂ (scRf eX₀)
        (ro_refl eX₀ _)))
      (tcSy (scRf eX₀) (ro_id_of_rc eX₀ hRC) htc₂)
    have htc := appTC (scRf eX₀) (ro_refl eX₀ eK) (ro_refl _ eG) (ro_refl eX₀ (piR eK eG)) htf
    exact mkTmEq (iCtx_ext hX₀ hK) (iCtx_ext hX₀ hK) hG hG
      ⟨_, _, _, _, _, _, _, hX₀, hK, hG, htf₁, tlRf _ _ _⟩
      ⟨_, _, _, _, _, _, _, hX₀, hK, hG, htf₂, tlRf _ _ _⟩ (scRf _) (ro_refl _ eG) htc
  | _, _, _, _, .recSigmaCong hC hc₀ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, K, eK, G, eG, C₀, eC₀, hX₀, hA₀, hB₀, hC₀, hC₀_ty⟩ := sigmaExtract hX_c hC_c
    have hEl₂ := iCtx_ext (iCtx_ext hX₀ hA₀) hB₀
    have hSig : ITy (.sigma _ _) eX₀ (sigmaProd K G) (sgR eK eG) := ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
    have hElS := iCtx_ext hX₀ hSig
    obtain ⟨_, _, hm₁, hm₂, htc_fn⟩ := tmEq_core hc₀
    obtain ⟨tc₁, htc₁⟩ := hm₁ hEl₂ hC₀_ty; obtain ⟨tc₂, htc₂⟩ := hm₂ hEl₂ hC₀_ty
    have htc := recSigTC (scRf eX₀) (ro_refl eX₀ eK) (ro_refl _ eG) (ro_refl eX₀ (sgR eK eG))
      (ro_refl _ eC₀) (ro_refl _ (sgE eC₀))
      (htc_fn hEl₂ hEl₂ hC₀_ty hC₀_ty htc₁ htc₂ (scRf _) (ro_refl _ (sgE eC₀)))
    exact mkTmEq hElS hElS hC₀ hC₀
      ⟨_, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₁, tlRf _ _ _⟩
      ⟨_, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₂, tlRf _ _ _⟩
      (scRf _) (ro_refl _ eC₀) htc
  | _, _, _, _, .recIdCong hC hc₀ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, K, eK, _, eC₀, hX₀, hA₀, hC₀, hC₀_ty⟩ := idExtract hX_c hC_c
    have hEl₁ := iCtx_ext hX₀ hA₀
    have hA₁ := iTy_sub (iSub_proj hX₀ hA₀) hA₀
    have hIdT : ITy (.idTy _) (idSE eX₀ eK) (idInstance K) (idR K) :=
      ⟨X₀, eX₀, K, eK, scRf _, hA₀, ro_refl _ _⟩
    have hElId := iCtx_ext (iCtx_ext hEl₁ hA₁) hIdT
    obtain ⟨_, _, hm₁, hm₂, htc_fn⟩ := tmEq_core hc₀
    obtain ⟨tc₁, htc₁⟩ := hm₁ hEl₁ hC₀_ty; obtain ⟨tc₂, htc₂⟩ := hm₂ hEl₁ hC₀_ty
    have htc := recIdTC (scRf eX₀) (ro_refl eX₀ eK) (scRf _) (ro_refl _ (idR K))
      (ro_refl _ eC₀) (ro_refl _ (idE eC₀))
      (htc_fn hEl₁ hEl₁ hC₀_ty hC₀_ty htc₁ htc₂ (scRf _) (ro_refl _ (idE eC₀)))
    exact mkTmEq hElId hElId hC₀ hC₀
      ⟨_, _, _, _, _, _, _, hX₀, hA₀, hC₀, htc₁, tlRf _ _ _⟩
      ⟨_, _, _, _, _, _, _, hX₀, hA₀, hC₀, htc₂, tlRf _ _ _⟩ (scRf _) (ro_refl _ eC₀) htc
  | _, _, _, _, .recSumCong hC hc₀ hc₁ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, I, K, eI, eK, _, eC₀, hX₀, hA₀, hB₀, hC₀, hC₀_ty, hC₁_ty⟩ :=
      sumExtract hX_c hC_c
    have hElI := iCtx_ext hX₀ hA₀; have hElK := iCtx_ext hX₀ hB₀
    have hSum : ITy (.sum _ _) eX₀ (sumInstance I K) (smR eI eK) := ⟨_, _, _, _, hA₀, hB₀, rcRf _⟩
    have hElS := iCtx_ext hX₀ hSum
    obtain ⟨_, _, hm₀₁, hm₀₂, htc₀_fn⟩ := tmEq_core hc₀
    obtain ⟨_, _, hm₁₁, hm₁₂, htc₁_fn⟩ := tmEq_core hc₁
    obtain ⟨tc₀₁, htc₀₁⟩ := hm₀₁ hElI hC₀_ty; obtain ⟨tc₀₂, htc₀₂⟩ := hm₀₂ hElI hC₀_ty
    obtain ⟨tc₁₁, htc₁₁⟩ := hm₁₁ hElK hC₁_ty; obtain ⟨tc₁₂, htc₁₂⟩ := hm₁₂ hElK hC₁_ty
    have htc := recSumTC (scRf eX₀) (ro_refl eX₀ eI) (ro_refl eX₀ eK) (ro_refl eX₀ (smR eI eK))
      (ro_refl _ eC₀) (ro_refl _ (ilE eC₀)) (ro_refl _ (irE eC₀))
      (htc₀_fn hElI hElI hC₀_ty hC₀_ty htc₀₁ htc₀₂ (scRf _) (ro_refl _ (ilE eC₀)))
      (htc₁_fn hElK hElK hC₁_ty hC₁_ty htc₁₁ htc₁₂ (scRf _) (ro_refl _ (irE eC₀)))
    exact mkTmEq hElS hElS hC₀ hC₀
      ⟨_, _, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₀₁, htc₁₁, tlRf _ _ _⟩
      ⟨_, _, _, _, _, _, _, _, _, _, hX₀, hA₀, hB₀, hC₀, htc₀₂, htc₁₂, tlRf _ _ _⟩
      (scRf _) (ro_refl _ eC₀) htc
  | _, _, _, _, .recOneCong hC hc₀ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, _, eC₀, hX₀, hC₀, hC₀_ty⟩ := oneExtract hX_c hC_c
    have hOne : ITy .one eX₀ (terminalInstance X₀) (tmR X₀) := rcRf (tmR X₀)
    have hEl := iCtx_ext hX₀ hOne
    obtain ⟨_, _, hm₁, hm₂, htc_fn⟩ := tmEq_core hc₀
    obtain ⟨tc₁, htc₁⟩ := hm₁ hX₀ hC₀_ty; obtain ⟨tc₂, htc₂⟩ := hm₂ hX₀ hC₀_ty
    have hC₀_tc : RO (sIso (scRf eX₀)).hom (subE (sec (starTrm X₀)) eC₀)
        (subE (sec (starTrm X₀)) eC₀) := ro_refl eX₀ _
    have htc := recOneTC (scRf eX₀) (ro_refl eX₀ (tmR X₀)) (ro_refl _ eC₀) hC₀_tc
      (htc_fn hX₀ hX₀ hC₀_ty hC₀_ty htc₁ htc₂ (scRf eX₀) hC₀_tc)
    exact mkTmEq hEl hEl hC₀ hC₀ ⟨_, _, _, _, _, hX₀, hC₀, htc₁, tlRf _ _ _⟩
      ⟨_, _, _, _, _, hX₀, hC₀, htc₂, tlRf _ _ _⟩ (scRf _) (ro_refl _ eC₀) htc
  | _, _, _, _, .termTransferComp hΓ hΔ hΘ hA ha hσ hτ =>
    let ⟨_, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨_, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨Z₀, eZ₀, hZ₀⟩ := ctxWf_core hΘ; let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀
    let ⟨ta, hta⟩ := (tmWf_core ha).2.2 hX₀ hK
    let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀; let ⟨g, hg⟩ := (subWf_core hτ).2.2 hZ₀ hY₀
    let hgf : ISub (.comp _ _) eZ₀ eX₀ (g ≫ f) := ⟨_, _, _, _, _, _, g, f, hg, hf, slRf _ _ _⟩
    let hRhsT := iTy_sub hg (iTy_sub hf hK)
    let hLhsT := iTyCv _ hRhsT (scRf eZ₀) (ro_id_of_rc eZ₀ (rcSC g f eK))
    let hLhs : ITm (.subst _ _ _ _ (.comp _ _)) eZ₀ (subE (g ≫ f) eK) (substTrm (g ≫ f) ta) :=
      ⟨_, _, _, _, _, _, _, g ≫ f, hX₀, hZ₀, hK, hta, hgf, tlRf _ _ _⟩
    let hMid : ITm (.subst _ _ _ _ _) eY₀ (subE f eK) (substTrm f ta) :=
      ⟨_, _, _, _, _, _, _, f, hX₀, hY₀, hK, hta, hf, tlRf _ _ _⟩
    let hRhs : ITm (.subst _ _ _ (.subst _ _ _ _ _) _) eZ₀ (subE g (subE f eK))
        (substTrm g (substTrm f ta)) :=
      ⟨_, _, _, _, _, _, _, g, hY₀, hZ₀, iTy_sub hf hK, hMid, hg, tlRf _ _ _⟩
    mkTmEqId hZ₀ hLhsT hRhsT hLhs hRhs (ro_id_of_rc eZ₀ (rcSC g f eK))
      fun _ _ ↦ by rw [substTrm_comp]; rfl
  | _, _, _, _, .termTransferId hΓ hA ha =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀
    let ⟨ta, hta⟩ := (tmWf_core ha).2.2 hX₀ hK
    let hIdS : ISub (.id _) eX₀ eX₀ (𝟙 X₀) := ⟨_, eX₀, hX₀, slRf _ _ _⟩
    let hLhsT : ITy _ eX₀ (subI (𝟙 X₀) K) (subE (𝟙 X₀) eK) :=
      iTyCv _ hK (scRf eX₀) (ro_id_of_rc eX₀ (rcSy (rcSId eK)))
    let hLhs : ITm (.subst _ _ _ _ (.id _)) eX₀ (subE (𝟙 X₀) eK) (substTrm (𝟙 X₀) ta) :=
      ⟨_, _, _, _, _, _, _, 𝟙 X₀, hX₀, hX₀, hK, hta, hIdS, tlRf _ _ _⟩
    mkTmEqId hX₀ hLhsT hK hLhs hta (ro_id_of_rc eX₀ (rcSId eK))
      fun _ _ ↦ by rw [substTrm_id]; rfl
  | _, _, _, _, .varEval hΓ hA ha =>
    let ⟨X₀, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀
    let ⟨ta, hta⟩ := (tmWf_core ha).2.2 hX₀ hK
    let hEl := iCtx_ext hX₀ hK
    let hK₁ := iTy_sub (iSub_proj hX₀ hK) hK
    let hEv : ISub (.eval _ _ _) eX₀ (eSE eX₀ eK) (sec ta) :=
      ⟨_, _, _, _, _, hX₀, hK, hta, slRf _ _ _⟩
    let hEqR : RC (subE (sec ta) (subE (proj K) eK)) eK :=
      rcTr (rcSy (rcSC (sec ta) (proj K) eK)) (by rw [sectionHom_comp_elementsProj]; exact rcSId eK)
    let hLhsT : ITy _ eX₀ (subI (sec ta) (subI (proj K) K))
        (subE (sec ta) (subE (proj K) eK)) :=
      iTyCv _ hK (scRf eX₀) (ro_id_of_rc eX₀ (rcSy hEqR))
    let hLhs : ITm (.subst _ _ _ (.var _ _) _) eX₀ (subE (sec ta) (subE (proj K) eK))
        (substTrm (sec ta) (genericVar K)) :=
      ⟨_, _, _, _, _, _, _, sec ta, hEl, hX₀, hK₁, ⟨_, _, _, _, hX₀, hK, tlRf _ _ _⟩, hEv,
        tlRf _ _ _⟩
    mkTmEqId hX₀ hLhsT hK hLhs hta (ro_id_of_rc eX₀ hEqR)
      fun _ _ ↦ by rw [substTrm_sectionHom_genericVar]; rfl
  | _, _, _, _, .variableLift hΓ hΔ hA hσ =>
    let ⟨_, eX₀, hX₀⟩ := ctxWf_core hΓ; let ⟨_, eY₀, hY₀⟩ := ctxWf_core hΔ
    let ⟨K, eK, hK⟩ := (tyWf_core hA).2 hX₀; let ⟨f, hf⟩ := (subWf_core hσ).2.2 hY₀ hX₀
    let hElX := iCtx_ext hX₀ hK
    let hKf := iTy_sub hf hK
    let hElY := iCtx_ext hY₀ hKf
    let hKX := iTy_sub (iSub_proj hX₀ hK) hK
    let hKY := iTy_sub (iSub_proj hY₀ hKf) hKf
    let hLift : ISub (.lift _ _ _ _) (eSE eY₀ (subE f eK)) (eSE eX₀ eK) (liftHom f K) :=
      ⟨_, _, _, _, _, _, _, hX₀, hY₀, hK, hf, slRf _ _ _⟩
    have hEqR :
        RC (subE (liftHom f K) (subE (proj K) eK)) (subE (proj (subI f K)) (subE f eK)) := by
      have h1 := rcSC (liftHom f K) (proj K) eK
      have h2 := rcSC (proj (subI f K)) f eK
      rw [liftHom_comp_elementsProj] at h1
      exact rcTr (rcSy h1) h2
    let hLhsT : ITy (.subst (.subst _ _) _) (eSE eY₀ (subE f eK))
        (subI (liftHom f K) (subI (proj K) K)) (subE (liftHom f K) (subE (proj K) eK)) :=
      iTyCv _ hKY (scRf _) (ro_id_of_rc _ (rcSy hEqR))
    let hLhs : ITm (.subst _ _ _ (.var _ _) (.lift _ _ _ _)) (eSE eY₀ (subE f eK))
        (subE (liftHom f K) (subE (proj K) eK)) (substTrm (liftHom f K) (genericVar K)) :=
      ⟨_, _, _, _, _, _, _, liftHom f K, hElX, hElY, hKX,
        ⟨_, _, _, _, hX₀, hK, tlRf _ _ _⟩, hLift, tlRf _ _ _⟩
    let hRhs : ITm (.var _ (.subst _ _)) (eSE eY₀ (subE f eK))
        (subE (proj (subI f K)) (subE f eK)) (genericVar (subI f K)) :=
      ⟨_, _, _, _, hY₀, hKf, tlRf _ _ _⟩
    mkTmEqId hElY hLhsT hKY hLhs hRhs (ro_id_of_rc _ hEqR)
      fun _ _ ↦ by rw [substTrm_liftHom_genericVar]; rfl
  | _, _, _, _, .piComp hb => by
    obtain ⟨⟨_, _, hX₁⟩, hB_ty, htm⟩ := tmWf_core hb
    obtain ⟨X₀, eX₀, K, eK, hX₀, hK, rfl, h1⟩ := hX₁; cases h1
    have hEl := iCtx_ext hX₀ hK
    obtain ⟨G, eG, hG⟩ := hB_ty hEl
    obtain ⟨tb, htb⟩ := htm hEl hG
    have hLhs : ITm (.app _ _ _ (.lam _ _ _ _)) (eSE eX₀ eK) eG (appPi (lambdaPi tb)) :=
      ⟨_, _, _, _, _, _, _, hX₀, hK, hG, ⟨_, _, _, _, _, _, _, hX₀, hK, hG, htb, tlRf _ _ _⟩,
        tlRf _ _ _⟩
    exact mkTmEqId hEl hG hG hLhs htb (ro_refl _ eG) fun _ _ ↦ by rw [appPi_lambdaPi]
  | _, _, _, _, .sigmaComp hC hc₀ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, _, _, _, _, C₀, _, hX₀, hA₀, hB₀, hC₀, hC₀_ty⟩ := sigmaExtract hX_c hC_c
    have hEl₂ := iCtx_ext (iCtx_ext hX₀ hA₀) hB₀
    obtain ⟨tc₀, htc₀⟩ := (tmWf_core hc₀).2.2 hEl₂ hC₀_ty
    obtain ⟨_, hLhs, heq⟩ := sigmaComp_lhs hX₀ hA₀ hB₀ hC₀ htc₀
    exact mkTmEqId hEl₂ hC₀_ty hC₀_ty hLhs htc₀ (ro_refl _ _) fun _ _ ↦ by rw [heq]
  | _, _, _, _, .idComp hC hc₀ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, _, _, C₀, _, hX₀, hA₀, hC₀, hC₀_ty⟩ := idExtract hX_c hC_c
    have hEl₁ := iCtx_ext hX₀ hA₀
    obtain ⟨tc₀, htc₀⟩ := (tmWf_core hc₀).2.2 hEl₁ hC₀_ty
    exact mkTmEqId hEl₁ hC₀_ty hC₀_ty (idComp_lhs hX₀ hA₀ hC₀ htc₀) htc₀ (ro_refl _ _)
      fun _ _ ↦ rfl
  | _, _, _, _, .sumCompLeft hC hc₀ hc₁ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, _, _, _, _, C₀, _, hX₀, hA₀, hB₀, hC₀, hC₀_ty, hC₁_ty⟩ :=
      sumExtract hX_c hC_c
    have hElI := iCtx_ext hX₀ hA₀; have hElK := iCtx_ext hX₀ hB₀
    obtain ⟨tc₀, htc₀⟩ := (tmWf_core hc₀).2.2 hElI hC₀_ty
    obtain ⟨tc₁, htc₁⟩ := (tmWf_core hc₁).2.2 hElK hC₁_ty
    exact mkTmEqId hElI hC₀_ty hC₀_ty (sumCompLeft_lhs hX₀ hA₀ hB₀ hC₀ htc₀ htc₁) htc₀
      (ro_refl _ _) fun _ _ ↦ rfl
  | _, _, _, _, .sumCompRight hC hc₀ hc₁ => by
    obtain ⟨⟨_, _, hX_c⟩, hC_ty⟩ := tyWf_core hC
    obtain ⟨_, _, hC_c⟩ := hC_ty hX_c
    obtain ⟨X₀, eX₀, _, _, _, _, C₀, _, hX₀, hA₀, hB₀, hC₀, hC₀_ty, hC₁_ty⟩ :=
      sumExtract hX_c hC_c
    have hElI := iCtx_ext hX₀ hA₀; have hElK := iCtx_ext hX₀ hB₀
    obtain ⟨tc₀, htc₀⟩ := (tmWf_core hc₀).2.2 hElI hC₀_ty
    obtain ⟨tc₁, htc₁⟩ := (tmWf_core hc₁).2.2 hElK hC₁_ty
    exact mkTmEqId hElK hC₁_ty hC₁_ty (sumCompRight_lhs hX₀ hA₀ hB₀ hC₀ htc₀ htc₁) htc₁
      (ro_refl _ _) fun _ _ ↦ rfl

end

/-- Soundness for context well-formedness: every `CtxWf Γ` admits a simplicial schema and
canonical attribute encoding satisfying `ICtx Γ`. -/
theorem ctxWf_sound {Γ : CtxExpr} (hΓ : CtxWf Γ) :
    ∃ (X : SimplicialSchema.{0}) (eX : SEnc X), ICtx Γ X eX := by
  obtain ⟨X, eX, hX⟩ := ctxWf_core hΓ; exact ⟨X, eX, hX⟩

/-- Soundness for substitution well-formedness: every `SubWf Δ Γ σ` admits a display-compatible
schema morphism satisfying `ISub σ` relative to any interpretations of `Δ` and `Γ`. -/
theorem subWf_sound {Δ Γ : CtxExpr} {σ : SubExpr} (hσ : SubWf Δ Γ σ)
    {X Y : SimplicialSchema.{0}} {eX : SEnc X} {eY : SEnc Y}
    (hX : ICtx Δ X eX) (hY : ICtx Γ Y eY) : ∃ f : X ⟶ Y, ISub σ eX eY f :=
  (subWf_core hσ).2.2 hX hY

/-- Soundness for type well-formedness: every `TyWf Γ A` admits a relational instance and fiber
encoding satisfying `ITy A` over any interpretation of `Γ`. -/
theorem tyWf_sound {Γ : CtxExpr} {A : TyExpr} (hA : TyWf Γ A)
    {X : SimplicialSchema.{0}} {eX : SEnc X} (hX : ICtx Γ X eX) :
    ∃ (J : RelCat X) (eJ : REnc J), ITy A eX J eJ := by
  obtain ⟨J, eJ, hJ⟩ := (tyWf_core hA).2 hX; exact ⟨J, eJ, hJ⟩

/-- Soundness for term well-formedness: every `TmWf Γ A t` admits a full tuple satisfying `ITm t`
relative to any interpretations of `Γ` and `A`. -/
theorem tmWf_sound {Γ : CtxExpr} {A : TyExpr} {t : TmExpr} (ht : TmWf Γ A t)
    {X : SimplicialSchema.{0}} {eX : SEnc X} {J : RelCat X} {eJ : REnc J}
    (hX : ICtx Γ X eX) (hJ : ITy A eX J eJ) : ∃ tm : Trm J, ITm t eX eJ tm :=
  (tmWf_core ht).2.2 hX hJ

/-- Soundness for judgemental context equality: `CtxEq Γ Δ` induces a code-preserving schema
isomorphism between any interpretations of `Γ` and `Δ`. -/
theorem ctxEq_sound {Γ Δ : CtxExpr} (h : CtxEq Γ Δ)
    {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂}
    (h₁ : ICtx Γ X₁ eX₁) (h₂ : ICtx Δ X₂ eX₂) : SC eX₁ eX₂ :=
  (ctxEq_core h).2.2 h₁ h₂

/-- Soundness for judgemental substitution equality: `SubEq Δ Γ σ τ` induces a commuting square
with the canonical context isomorphisms. -/
theorem subEq_sound {Δ Γ : CtxExpr} {σ τ : SubExpr} (h : SubEq Δ Γ σ τ)
    {X₁ Y₁ X₂ Y₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eY₁ : SEnc Y₁} {eX₂ : SEnc X₂}
    {eY₂ : SEnc Y₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (hX₁ : ICtx Δ X₁ eX₁) (hY₁ : ICtx Γ Y₁ eY₁)
    (hX₂ : ICtx Δ X₂ eX₂) (hY₂ : ICtx Γ Y₂ eY₂) (hf₁ : ISub σ eX₁ eY₁ f₁)
    (hf₂ : ISub τ eX₂ eY₂ f₂) (hX : SC eX₁ eX₂) (hY : SC eY₁ eY₂) :
    f₁ ≫ (sIso hY).hom = (sIso hX).hom ≫ f₂ :=
  (subEq_core h).2.2.2.2 hX₁ hY₁ hX₂ hY₂ hf₁ hf₂ hX hY

/-- Soundness for judgemental type equality: `TyEq Γ A B` induces a code-preserving instance
equivalence `RO` across the canonical context isomorphism. -/
theorem tyEq_sound {Γ : CtxExpr} {A B : TyExpr} (h : TyEq Γ A B)
    {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} {J₁ : RelCat X₁}
    {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} (hΓ₁ : ICtx Γ X₁ eX₁)
    (hΓ₂ : ICtx Γ X₂ eX₂) (hA₁ : ITy A eX₁ J₁ eJ₁) (hB₂ : ITy B eX₂ J₂ eJ₂)
    (hX : SC eX₁ eX₂) : RO (sIso hX).hom eJ₁ eJ₂ :=
  (tyEq_core h).2.2.2 hΓ₁ hΓ₂ hA₁ hB₂ hX

/-- Soundness for judgemental term equality: `TmEq Γ A t u` induces term coherence `TC` across
any interpretations of `Γ`, `A`, `t`, and `u`. -/
theorem tmEq_sound {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr} (h : TmEq Γ A t u)
    {X₁ X₂ : SimplicialSchema.{0}} {eX₁ : SEnc X₁} {eX₂ : SEnc X₂} {J₁ : RelCat X₁}
    {J₂ : RelCat X₂} {eJ₁ : REnc J₁} {eJ₂ : REnc J₂} {tm₁ : Trm J₁} {tm₂ : Trm J₂}
    (hΓ₁ : ICtx Γ X₁ eX₁) (hΓ₂ : ICtx Γ X₂ eX₂) (hJ₁ : ITy A eX₁ J₁ eJ₁)
    (hJ₂ : ITy A eX₂ J₂ eJ₂) (ht₁ : ITm t eX₁ eJ₁ tm₁) (ht₂ : ITm u eX₂ eJ₂ tm₂)
    (hX : SC eX₁ eX₂) (hJ : RO (sIso hX).hom eJ₁ eJ₂) : TC hX hJ tm₁ tm₂ :=
  (tmEq_core h).2.2.2.2 hΓ₁ hΓ₂ hJ₁ hJ₂ ht₁ ht₂ hX hJ

/-! ### 2. Public interpretation API, Theorem 1, and consistency -/

/-- Chosen semantic interpretation of a well-formed context `Γ` as a simplicial schema. -/
@[expose] noncomputable def interpCtx {Γ : CtxExpr} (hΓ : CtxWf Γ) : SimplicialSchema.{0} :=
  (ctxWf_sound hΓ).choose

/-- Chosen canonical attribute encoding on `interpCtx hΓ`. -/
@[expose] noncomputable def interpCtxEnc {Γ : CtxExpr} (hΓ : CtxWf Γ) : SEnc (interpCtx hΓ) :=
  (ctxWf_sound hΓ).choose_spec.choose

/-- The chosen schema `interpCtx hΓ` satisfies `ICtx Γ`. -/
theorem interpCtx_sound {Γ : CtxExpr} (hΓ : CtxWf Γ) :
    ICtx Γ (interpCtx hΓ) (interpCtxEnc hΓ) :=
  (ctxWf_sound hΓ).choose_spec.choose_spec

/-- Chosen semantic interpretation of a well-formed substitution `σ : Δ → Γ` as a display map
`interpCtx hΔ ⟶ interpCtx hΓ`. -/
@[expose] noncomputable def interpSub {Δ Γ : CtxExpr} {σ : SubExpr} (hσ : SubWf Δ Γ σ) :
    interpCtx (subWf_presup hσ).1 ⟶ interpCtx (subWf_presup hσ).2 :=
  (subWf_sound hσ (interpCtx_sound (subWf_presup hσ).1)
    (interpCtx_sound (subWf_presup hσ).2)).choose

/-- The chosen substitution `interpSub hσ` satisfies `ISub σ` and is a display map. -/
theorem interpSub_sound {Δ Γ : CtxExpr} {σ : SubExpr} (hσ : SubWf Δ Γ σ) :
    ISub σ (interpCtxEnc (subWf_presup hσ).1) (interpCtxEnc (subWf_presup hσ).2)
      (interpSub hσ) ∧ IsDisplay (interpSub hσ) :=
  let h := (subWf_sound hσ (interpCtx_sound (subWf_presup hσ).1)
    (interpCtx_sound (subWf_presup hσ).2)).choose_spec
  ⟨h, iSubDisp h⟩

/-- Chosen semantic interpretation of a well-formed type `A` in `Γ` as a relational instance
over `interpCtx (tyWf_presup hA)`. -/
@[expose] noncomputable def interpTy {Γ : CtxExpr} {A : TyExpr} (hA : TyWf Γ A) :
    RelCat (interpCtx (tyWf_presup hA)) :=
  (tyWf_sound hA (interpCtx_sound (tyWf_presup hA))).choose

/-- Chosen canonical fiber encoding on `interpTy hA`. -/
@[expose] noncomputable def interpTyEnc {Γ : CtxExpr} {A : TyExpr} (hA : TyWf Γ A) :
    REnc (interpTy hA) :=
  (tyWf_sound hA (interpCtx_sound (tyWf_presup hA))).choose_spec.choose

/-- The chosen relational instance `interpTy hA` satisfies `ITy A`. -/
theorem interpTy_sound {Γ : CtxExpr} {A : TyExpr} (hA : TyWf Γ A) :
    ITy A (interpCtxEnc (tyWf_presup hA)) (interpTy hA) (interpTyEnc hA) :=
  (tyWf_sound hA (interpCtx_sound (tyWf_presup hA))).choose_spec.choose_spec

/-- Chosen semantic interpretation of a well-formed term `Γ ⊢ t : A` as a full tuple of
`interpTy (tmWf_presup ht).2`. -/
@[expose] noncomputable def interpTm {Γ : CtxExpr} {A : TyExpr} {t : TmExpr} (ht : TmWf Γ A t) :
    Trm (interpTy (tmWf_presup ht).2) :=
  (tmWf_sound ht (interpCtx_sound (tyWf_presup (tmWf_presup ht).2))
    (interpTy_sound (tmWf_presup ht).2)).choose

/-- The chosen full tuple `interpTm ht` satisfies `ITm t`. -/
theorem interpTm_sound {Γ : CtxExpr} {A : TyExpr} {t : TmExpr} (ht : TmWf Γ A t) :
    ITm t (interpCtxEnc (tyWf_presup (tmWf_presup ht).2)) (interpTyEnc (tmWf_presup ht).2)
      (interpTm ht) :=
  (tmWf_sound ht (interpCtx_sound (tyWf_presup (tmWf_presup ht).2))
    (interpTy_sound (tmWf_presup ht).2)).choose_spec

/-- Semantic soundness of judgemental context equality `CtxEq Γ Δ`. -/
theorem ctxEq_interp_sound {Γ Δ : CtxExpr} (h : CtxEq Γ Δ) :
    SC (interpCtxEnc (ctxEq_presup h).1) (interpCtxEnc (ctxEq_presup h).2) :=
  ctxEq_sound h (interpCtx_sound _) (interpCtx_sound _)

/-- Semantic soundness of judgemental substitution equality `SubEq Δ Γ σ τ`. -/
theorem subEq_interp_sound {Δ Γ : CtxExpr} {σ τ : SubExpr} (h : SubEq Δ Γ σ τ) :
    ∃ (hΔ : SC (interpCtxEnc (subWf_presup (subEq_presup h).2.2.1).1)
        (interpCtxEnc (subWf_presup (subEq_presup h).2.2.2).1))
      (hΓ : SC (interpCtxEnc (subWf_presup (subEq_presup h).2.2.1).2)
        (interpCtxEnc (subWf_presup (subEq_presup h).2.2.2).2)),
      interpSub (subEq_presup h).2.2.1 ≫ (sIso hΓ).hom =
        (sIso hΔ).hom ≫ interpSub (subEq_presup h).2.2.2 := by
  have h1 := interpSub_sound (subEq_presup h).2.2.1
  have h2 := interpSub_sound (subEq_presup h).2.2.2
  exact ⟨scRf _, scRf _, subEq_sound h (interpCtx_sound _) (interpCtx_sound _)
    (interpCtx_sound _) (interpCtx_sound _) h1.1 h2.1 (scRf _) (scRf _)⟩

/-- Semantic soundness of judgemental type equality `TyEq Γ A B`. -/
theorem tyEq_interp_sound {Γ : CtxExpr} {A B : TyExpr} (h : TyEq Γ A B) :
    RO (sIso (scRf (interpCtxEnc (tyWf_presup (tyEq_presup h).2.1)))).hom
      (interpTyEnc (tyEq_presup h).2.1) (interpTyEnc (tyEq_presup h).2.2) :=
  tyEq_sound h (interpCtx_sound _) (interpCtx_sound _) (interpTy_sound _) (interpTy_sound _)
    (scRf _)

/-- Semantic soundness of judgemental term equality `TmEq Γ A t u`. -/
theorem tmEq_interp_sound {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr} (h : TmEq Γ A t u) :
    TC (scRf (interpCtxEnc (tyWf_presup (tmEq_presup h).2.1)))
      (ro_id_of_rc (interpCtxEnc (tyWf_presup (tmEq_presup h).2.1))
        (rc_of_ro_id (tyEq_interp_sound (.tyRefl (tmEq_presup h).2.1))))
      (interpTm (tmEq_presup h).2.2.1) (interpTm (tmEq_presup h).2.2.2) := by
  have hS := scRf (interpCtxEnc (tyWf_presup (tmEq_presup h).2.1))
  have hR := ro_id_of_rc (interpCtxEnc (tyWf_presup (tmEq_presup h).2.1))
    (rc_of_ro_id (tyEq_interp_sound (.tyRefl (tmEq_presup h).2.1)))
  exact tmEq_sound h (interpCtx_sound _) (interpCtx_sound _) (interpTy_sound _)
    (interpTy_sound _) (interpTm_sound _) (interpTm_sound _) hS hR

/-- **Theorem 1** (`database-model.tex`, Section 3.7, lines 1104–1107):
The simplicial database semantics is sound with respect to all eight judgement forms of
`Papers.«arxiv-1406.6268».TypeTheory`: well-formed contexts interpret as simplicial schemas,
substitutions as display maps, types as relational instances, terms as full tuples, and
judgemental equalities are preserved up to canonical code-preserving schema/instance
isomorphism. -/
theorem typeTheory_soundness :
    (∀ {Γ : CtxExpr} (hΓ : CtxWf Γ), ICtx Γ (interpCtx hΓ) (interpCtxEnc hΓ)) ∧
    (∀ {Δ Γ : CtxExpr} {σ : SubExpr} (hσ : SubWf Δ Γ σ),
      ISub σ (interpCtxEnc (subWf_presup hσ).1) (interpCtxEnc (subWf_presup hσ).2)
        (interpSub hσ) ∧ IsDisplay (interpSub hσ)) ∧
    (∀ {Γ : CtxExpr} {A : TyExpr} (hA : TyWf Γ A),
      ITy A (interpCtxEnc (tyWf_presup hA)) (interpTy hA) (interpTyEnc hA)) ∧
    (∀ {Γ : CtxExpr} {A : TyExpr} {t : TmExpr} (ht : TmWf Γ A t),
      ITm t (interpCtxEnc (tyWf_presup (tmWf_presup ht).2)) (interpTyEnc (tmWf_presup ht).2)
        (interpTm ht)) ∧
    (∀ {Γ Δ : CtxExpr} (h : CtxEq Γ Δ),
      SC (interpCtxEnc (ctxEq_presup h).1) (interpCtxEnc (ctxEq_presup h).2)) ∧
    (∀ {Δ Γ : CtxExpr} {σ τ : SubExpr} (h : SubEq Δ Γ σ τ),
      ∃ (hΔ : SC (interpCtxEnc (subWf_presup (subEq_presup h).2.2.1).1)
          (interpCtxEnc (subWf_presup (subEq_presup h).2.2.2).1))
        (hΓ : SC (interpCtxEnc (subWf_presup (subEq_presup h).2.2.1).2)
          (interpCtxEnc (subWf_presup (subEq_presup h).2.2.2).2)),
        interpSub (subEq_presup h).2.2.1 ≫ (sIso hΓ).hom =
          (sIso hΔ).hom ≫ interpSub (subEq_presup h).2.2.2) ∧
    (∀ {Γ : CtxExpr} {A B : TyExpr} (h : TyEq Γ A B),
      RO (sIso (scRf (interpCtxEnc (tyWf_presup (tyEq_presup h).2.1)))).hom
        (interpTyEnc (tyEq_presup h).2.1) (interpTyEnc (tyEq_presup h).2.2)) ∧
    (∀ {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr} (h : TmEq Γ A t u),
      TC (scRf (interpCtxEnc (tyWf_presup (tmEq_presup h).2.1)))
        (ro_id_of_rc (interpCtxEnc (tyWf_presup (tmEq_presup h).2.1))
          (rc_of_ro_id (tyEq_interp_sound (.tyRefl (tmEq_presup h).2.1))))
        (interpTm (tmEq_presup h).2.2.1) (interpTm (tmEq_presup h).2.2.2)) :=
  ⟨fun hΓ ↦ interpCtx_sound hΓ, fun hσ ↦ interpSub_sound hσ, fun hA ↦ interpTy_sound hA,
   fun ht ↦ interpTm_sound ht, fun h ↦ ctxEq_interp_sound h, fun h ↦ subEq_interp_sound h,
   fun h ↦ tyEq_interp_sound h, fun h ↦ tmEq_interp_sound h⟩

/-- **Consistency Corollary 1**: The empty type `0` has no well-formed terms in any
standard simplex context $\Delta_n$. -/
theorem empty_type_uninhabited_in_delta (n : ℕ) (t : TmExpr) : ¬ TmWf (.delta n) .zero t := by
  intro ht
  obtain ⟨tm, _⟩ := tmWf_sound ht (iCtx_delta n) (rcRf (zrR (simplexSchema n)))
  let v : simplexSchema n := ⟨{0}, Finset.singleton_nonempty 0⟩
  exact PEmpty.elim (tm.app v)

/-- **Consistency Corollary 2**: The two canonical inhabitants `inl *` and `inr *` of `1 + 1`
are not judgementally equal in $\Delta_n$. -/
theorem true_and_false_distinct_in_delta (n : ℕ) :
    ¬ TmEq (.delta n) (.sum .one .one)
      (.subst (.ext (.delta n) .one) (.delta n)
        (.subst (.sum .one .one) (.proj (.delta n) .one))
        (.inl (.delta n) .one .one) (.eval (.delta n) .one (.star (.delta n))))
      (.subst (.ext (.delta n) .one) (.delta n)
        (.subst (.sum .one .one) (.proj (.delta n) .one))
        (.inr (.delta n) .one .one) (.eval (.delta n) .one (.star (.delta n)))) := by
  intro hEq
  let X := simplexSchema n
  let eX := dSE n
  have hX := iCtx_delta n
  have hOne : ITy .one eX (terminalInstance X) (tmR X) := rcRf _
  have hSum : ITy (.sum .one .one) eX (sumInstance (terminalInstance X) (terminalInstance X))
      (smR (tmR X) (tmR X)) := ⟨_, _, _, _, hOne, hOne, rcRf _⟩
  have hEl := iCtx_ext hX hOne
  have hStar : ITm (.star (.delta n)) eX (tmR X) (starTrm X) := ⟨_, _, hX, tlRf _ _ _⟩
  have hEv : ISub (.eval (.delta n) .one (.star (.delta n))) eX (eSE eX (tmR X))
      (sec (starTrm X)) := ⟨_, _, _, _, _, hX, hOne, hStar, slRf _ _ _⟩
  have hSumP : ITy (.subst (.sum .one .one) (.proj (.delta n) .one)) (eSE eX (tmR X))
      (subI (proj (terminalInstance X)) (sumInstance (terminalInstance X) (terminalInstance X)))
      (subE (proj (terminalInstance X)) (smR (tmR X) (tmR X))) :=
    ⟨_, _, _, _, _, ⟨_, eX, terminalInstance X, tmR X, hX, hOne, slRf _ _ _⟩, hSum, rcRf _⟩
  have hInl : ITm (.inl (.delta n) .one .one) (eSE eX (tmR X))
      (subE (proj (terminalInstance X)) (smR (tmR X) (tmR X)))
      (inlTrm (terminalInstance X) (terminalInstance X)) :=
    ⟨_, _, _, _, _, _, hX, hOne, hOne, tlRf _ _ _⟩
  have hInr : ITm (.inr (.delta n) .one .one) (eSE eX (tmR X))
      (subE (proj (terminalInstance X)) (smR (tmR X) (tmR X)))
      (inrTrm (terminalInstance X) (terminalInstance X)) :=
    ⟨_, _, _, _, _, _, hX, hOne, hOne, tlRf _ _ _⟩
  have hL : ITm (.subst (.ext (.delta n) .one) (.delta n)
        (.subst (.sum .one .one) (.proj (.delta n) .one))
        (.inl (.delta n) .one .one) (.eval (.delta n) .one (.star (.delta n))))
      eX (subE (sec (starTrm X)) (subE (proj (terminalInstance X)) (smR (tmR X) (tmR X))))
      (substTrm (sec (starTrm X)) (inlTrm (terminalInstance X) (terminalInstance X))) :=
    ⟨_, _, _, _, _, _, _, sec (starTrm X), hEl, hX, hSumP, hInl, hEv, tlRf _ _ _⟩
  have hR : ITm (.subst (.ext (.delta n) .one) (.delta n)
        (.subst (.sum .one .one) (.proj (.delta n) .one))
        (.inr (.delta n) .one .one) (.eval (.delta n) .one (.star (.delta n))))
      eX (subE (sec (starTrm X)) (subE (proj (terminalInstance X)) (smR (tmR X) (tmR X))))
      (substTrm (sec (starTrm X)) (inrTrm (terminalInstance X) (terminalInstance X))) :=
    ⟨_, _, _, _, _, _, _, sec (starTrm X), hEl, hX, hSumP, hInr, hEv, tlRf _ _ _⟩
  have hSc := rcSC (sec (starTrm X)) (proj (terminalInstance X)) (smR (tmR X) (tmR X))
  rw [sectionHom_comp_elementsProj] at hSc
  have hSumS : ITy (.sum .one .one) eX (subI (sec (starTrm X))
      (subI (proj (terminalInstance X)) (sumInstance (terminalInstance X) (terminalInstance X))))
      (subE (sec (starTrm X)) (subE (proj (terminalInstance X)) (smR (tmR X) (tmR X)))) :=
    iTyCv _ hSum (scRf eX) (ro_id_of_rc eX (rcSy (rcTr (rcSy (rcSId _)) hSc)))
  have hTC := tmEq_sound hEq hX hX hSumS hSumS hL hR (scRf eX) (ro_refl eX _)
  have heq := tcEqRefl (scRf eX) (ro_refl eX _) hTC
  let v : X := ⟨{0}, Finset.singleton_nonempty 0⟩
  have happ := congrArg (fun u : Trm _ ↦ u.app v) heq
  cases happ

/-- **Consistency Corollary 3**: The empty type `0` and the unit type `1` are not
judgementally equal in $\Delta_n$. -/
theorem empty_type_not_eq_unit_in_delta (n : ℕ) : ¬ TyEq (.delta n) .zero .one := by
  intro hEq
  let X := simplexSchema n
  let eX := dSE n
  have hX := iCtx_delta n
  have hRO := tyEq_sound hEq hX hX (rcRf (zrR X)) (rcRf (tmR X)) (scRf eX)
  have hRC := rc_of_ro_id hRO
  let v : X := ⟨{0}, Finset.singleton_nonempty 0⟩
  exact PEmpty.elim ((rIso hRC).inv.hom.app v PUnit.unit)

end Papers.arxiv_1406_6268.TypeTheory

end
