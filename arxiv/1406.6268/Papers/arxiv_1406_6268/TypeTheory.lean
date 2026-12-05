module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henrik Forssell, Håkon Robbestad Gylterud, David I. Spivak, "Type theoretical databases",
arXiv:1406.6268v1 (2014-06-24), https://arxiv.org/abs/1406.6268, DOI: 10.1093/logcom/exaa009.
Original paper copyright (c) 2014 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Fin.Basic

/-!
# Martin-Löf Type Theory with Explicit Substitutions and Simplicial Constants

Formalization of the syntactic Martin-Löf dependent type theory with explicit substitutions,
context and substitution constants ($\Delta_n$ and $d_i^n$), and standard type formers
($\Pi$, $\Sigma$, $\mathrm{Id}$, $+$, $0$, $1$) from Section 3 and Appendix Part 2 of
Forssell, Gylterud, and Spivak, *Type theoretical databases* (`arXiv:1406.6268v1`).

## Main declarations

- `Papers.«arxiv-1406.6268».TypeTheory.CtxExpr`,
  `Papers.«arxiv-1406.6268».TypeTheory.SubExpr`,
  `Papers.«arxiv-1406.6268».TypeTheory.TyExpr`,
  `Papers.«arxiv-1406.6268».TypeTheory.TmExpr`: mutually inductive raw syntax for contexts,
  substitutions, types, and terms.
- `Papers.«arxiv-1406.6268».TypeTheory.CtxWf`, `Papers.«arxiv-1406.6268».TypeTheory.SubWf`,
  `Papers.«arxiv-1406.6268».TypeTheory.TyWf`, `Papers.«arxiv-1406.6268».TypeTheory.TmWf`,
  `Papers.«arxiv-1406.6268».TypeTheory.CtxEq`, `Papers.«arxiv-1406.6268».TypeTheory.SubEq`,
  `Papers.«arxiv-1406.6268».TypeTheory.TyEq`, `Papers.«arxiv-1406.6268».TypeTheory.TmEq`: the eight
  mutually inductive judgement relations for well-formedness and judgemental equality.
- `Papers.«arxiv-1406.6268».TypeTheory.ctxWf_ext_inv`,
  `Papers.«arxiv-1406.6268».TypeTheory.tyWf_pi_inv`,
  `Papers.«arxiv-1406.6268».TypeTheory.tyWf_sigma_inv`,
  `Papers.«arxiv-1406.6268».TypeTheory.tyWf_sum_inv`: inversion lemmas for context extension and
  type formers.
- `Papers.«arxiv-1406.6268».TypeTheory.wf_presuppositions` (and per-judgement `*_presup`
  theorems): well-formedness presuppositions across all eight judgement relations.
- `Papers.«arxiv-1406.6268».TypeTheory.reading_subst_example_part1`,
  `Papers.«arxiv-1406.6268».TypeTheory.reading_subst_example_part2`,
  `Papers.«arxiv-1406.6268».TypeTheory.simplicial_face_identity_delta0_delta2`,
  `Papers.«arxiv-1406.6268».TypeTheory.delta2_pi_one_one_wf`,
  `Papers.«arxiv-1406.6268».TypeTheory.delta2_app_lam_star_eq`: concrete derivability witnesses.

## Source correspondence

Corresponds to `database-model.tex` Section 3
(`\label{Section: The type theory}`, `\label{simplicia-identity}`) and Appendix Part 2
(with `\showelim` set to `true`):

- Raw syntax and eight judgements (§3.1): `CtxExpr`, `SubExpr`, `TyExpr`, `TmExpr`, `CtxWf`,
  `SubWf`, `TyWf`, `TmWf`, `CtxEq`, `SubEq`, `TyEq`, `TmEq`.
- Substitutions (§3.2): `substComp`, `substAssoc`, `substId`, `substIdLeft`, `substIdRight`,
  `typeTransfer`, `typeTransferComp`, `typeTransferId`, `termTransfer`, `termTransferComp`,
  `termTransferId`.
- Context extension (§3.3): `contExt`, `projection`, `variable`, `evaluation`, `sectionRule`,
  `varEval`, `lifting`, `projectLift`, `variableLift`, `evalLift`, `composeLift`, `diagonalLift`.
- Reading explicit substitutions (§3.3.1 / Appendix Part 2 Example, lines 904–910 and 1497–1503):
  `reading_subst_example_part1`, `reading_subst_example_part2`.
- Dependent product $\Pi$-type (§3.4): `piForm`, `piSubst`, `piIntro`, `piElim`, `piComp`.
- Other types (§3.5 & Appendix Part 2): `sigmaForm`, `sigmaIntro`, `sigmaElim`, `sigmaComp`,
  `idForm`, `idIntro`, `idElim`, `idComp`, `sumForm`, `sumIntroLeft`, `sumIntroRight`, `sumElim`,
  `sumCompLeft`, `sumCompRight`, `zeroForm`, `zeroElim`, `oneForm`, `starIntro`, `oneElim`.
- Context and substitution constants (§3.6): `deltaForm`, `faceIntro`, `faceComp`.

## Formalization Notes

The following typographical discrepancies in Section 3 / Appendix Part 2 of `arXiv:1406.6268v1` are
repaired in the formalized rules:

1. `subst-id-left`: conclusion states `id_Γ ∘ σ ≡ σ : Γ → Δ`; corrected to `id_Δ ∘ σ ≡ σ`.
2. `term-transfer-id`: conclusion context is written `Δ ⊢`; corrected to `Γ ⊢`.
3. `variable-lift`: written `v[f.A] ≡ v : Δ.A[σ]` with stray `f`; formalized as
   `Δ.A[σ] ⊢ v[σ.A] ≡ v : A[σ][↓]`.
4. `diagonal-lift`: unused context premise `Δ context` is omitted.
5. `Π-subst`: conclusion written `Γ ⊢ Π_A B[σ] ≡ Π_{A[Σ]} B[σ.A]`; corrected to
   `Δ ⊢ Π_A B[σ] ≡ Π_{A[σ]} B[σ.A]`.
6. `Σ-comp`: RHS written `c`; corrected to `c₀`.
7. `+-intro-right`: second premise repeats `Γ ⊢ A type`; corrected to `Γ ⊢ B type`.
8. `+-elim`: minor premises omit `↑` on `left` and `right`; corrected to `[left↑]` and `[right↑]`.
9. `1-elimination`: premise written `Γ.0 ⊢ C type`; corrected to `Γ.1 ⊢ C type`.
10. `d_i^n-comp`: written `d_i^{n+1} ∘ d_j^n ≡ d_{j-1}^{n+1} ∘ d_i^n` for `i < j ≤ n + 2`;
    corrected to `d_j^{n+1} ∘ d_i^n ≡ d_i^{n+1} ∘ d_{j-1}^n` for `i.castSucc < j`.
-/

@[expose] public section

namespace Papers.arxiv_1406_6268.TypeTheory

mutual

/-- Raw context expressions of the type theory: simplex schema constants $\Delta_n$ and context
extensions $\Gamma.A$. -/
inductive CtxExpr : Type where
  /-- Simplex context constant $\Delta_n$ for $n \in \mathbb{N}$. -/
  | delta (n : ℕ) : CtxExpr
  /-- Context extension $\Gamma.A$. -/
  | ext (Γ : CtxExpr) (A : TyExpr) : CtxExpr

/-- Raw explicit substitution expressions: composition, identity, canonical projection, section
evaluation, lifting, and simplicial face constants $d_i^n$. -/
inductive SubExpr : Type where
  /-- Substitution composition $\tau \circ \sigma$. -/
  | comp (τ σ : SubExpr) : SubExpr
  /-- Identity substitution $\mathrm{id}_\Gamma$. -/
  | id (Γ : CtxExpr) : SubExpr
  /-- Canonical projection $\downarrow : \Gamma.A \to \Gamma$. -/
  | proj (Γ : CtxExpr) (A : TyExpr) : SubExpr
  /-- Section evaluation $a\uparrow : \Gamma \to \Gamma.A$. -/
  | eval (Γ : CtxExpr) (A : TyExpr) (a : TmExpr) : SubExpr
  /-- Lifting $\sigma.A : \Delta.A[\sigma] \to \Gamma.A$. -/
  | lift (Γ Δ : CtxExpr) (A : TyExpr) (σ : SubExpr) : SubExpr
  /-- Simplicial face constant $d_i^n : \Delta_n \to \Delta_{n+1}$ for $i \in \mathrm{Fin}(n+2)$. -/
  | face (n : ℕ) (i : Fin (n + 2)) : SubExpr

/-- Raw type expressions: explicit substitution $A[\sigma]$, $\Pi$, $\Sigma$, $\mathrm{Id}$, $+$,
$0$, and $1$. -/
inductive TyExpr : Type where
  /-- Substituted type $A[\sigma]$. -/
  | subst (A : TyExpr) (σ : SubExpr) : TyExpr
  /-- Dependent product $\Pi_A B$. -/
  | pi (A B : TyExpr) : TyExpr
  /-- Dependent sum $\Sigma_A B$. -/
  | sigma (A B : TyExpr) : TyExpr
  /-- Identity type $\mathrm{Id}_A$. -/
  | idTy (A : TyExpr) : TyExpr
  /-- Disjoint union type $A + B$. -/
  | sum (A B : TyExpr) : TyExpr
  /-- Empty type $0$. -/
  | zero : TyExpr
  /-- Unit type $1$. -/
  | one : TyExpr

/-- Raw term expressions: explicit term substitution, de Bruijn variable $v$, $\lambda$,
$\mathrm{apply}$, $\mathrm{pair}$, $\mathrm{rec}_\Sigma$, $\mathrm{refl}$,
$\mathrm{rec}_{\mathrm{Id}}$, $\mathrm{left}$, $\mathrm{right}$, $\mathrm{rec}_+$, $\mathrm{rec}_0$,
$*$, and $\mathrm{rec}_1$. -/
inductive TmExpr : Type where
  /-- Substituted term $a[\sigma]$. -/
  | subst (Γ Δ : CtxExpr) (A : TyExpr) (a : TmExpr) (σ : SubExpr) : TmExpr
  /-- Generic variable $v$ in $\Gamma.A$. -/
  | var (Γ : CtxExpr) (A : TyExpr) : TmExpr
  /-- $\lambda$-abstraction $\lambda b$. -/
  | lam (Γ : CtxExpr) (A B : TyExpr) (b : TmExpr) : TmExpr
  /-- Application $\mathrm{apply}\,f$. -/
  | app (Γ : CtxExpr) (A B : TyExpr) (f : TmExpr) : TmExpr
  /-- Pair constructor $\mathrm{pair}$ in $\Gamma.A.B$. -/
  | pair (Γ : CtxExpr) (A B : TyExpr) : TmExpr
  /-- Eliminator $\mathrm{rec}_\Sigma\,c_0$. -/
  | recSigma (Γ : CtxExpr) (A B C : TyExpr) (c₀ : TmExpr) : TmExpr
  /-- Reflexivity constructor $\mathrm{refl}$ in $\Gamma.A$. -/
  | refl (Γ : CtxExpr) (A : TyExpr) : TmExpr
  /-- Identity eliminator $\mathrm{rec}_{\mathrm{Id}}\,c_0$. -/
  | recId (Γ : CtxExpr) (A C : TyExpr) (c₀ : TmExpr) : TmExpr
  /-- Left injection $\mathrm{left}$ in $\Gamma.A$. -/
  | inl (Γ : CtxExpr) (A B : TyExpr) : TmExpr
  /-- Right injection $\mathrm{right}$ in $\Gamma.B$. -/
  | inr (Γ : CtxExpr) (A B : TyExpr) : TmExpr
  /-- Sum eliminator $\mathrm{rec}_+\,c_0\,c_1$. -/
  | recSum (Γ : CtxExpr) (A B C : TyExpr) (c₀ c₁ : TmExpr) : TmExpr
  /-- Empty type eliminator $\mathrm{rec}_0$ in $\Gamma.0$. -/
  | recZero (Γ : CtxExpr) (C : TyExpr) : TmExpr
  /-- Unit term $*$ in $\Gamma$. -/
  | star (Γ : CtxExpr) : TmExpr
  /-- Unit type eliminator $\mathrm{rec}_1\,c_0$. -/
  | recOne (Γ : CtxExpr) (C : TyExpr) (c₀ : TmExpr) : TmExpr

end

/-- `CtxExpr` is nontrivial since `.delta 0 ≠ .delta 1`. -/
instance CtxExpr.instNontrivial : Nontrivial CtxExpr :=
  ⟨⟨.delta 0, .delta 1, fun h ↦ by cases h⟩⟩

/-- `SubExpr` is nontrivial since `.id (.delta 0) ≠ .id (.delta 1)`. -/
instance SubExpr.instNontrivial : Nontrivial SubExpr :=
  ⟨⟨.id (.delta 0), .id (.delta 1), fun h ↦ by cases h⟩⟩

/-- `TyExpr` is nontrivial since `.zero ≠ .one`. -/
instance TyExpr.instNontrivial : Nontrivial TyExpr :=
  ⟨⟨.zero, .one, fun h ↦ by cases h⟩⟩

/-- `TmExpr` is nontrivial since `.star (.delta 0) ≠ .star (.delta 1)`. -/
instance TmExpr.instNontrivial : Nontrivial TmExpr :=
  ⟨⟨.star (.delta 0), .star (.delta 1), fun h ↦ by cases h⟩⟩

mutual

/-- Context well-formedness judgement $\Gamma\ \mathtt{context}$. -/
inductive CtxWf : CtxExpr → Prop where
  /-- Context extension formation `cont-ext`: $\Gamma.A\ \mathtt{context}$. -/
  | contExt {Γ : CtxExpr} {A : TyExpr} : CtxWf Γ → TyWf Γ A → CtxWf (.ext Γ A)
  /-- Simplex context constant formation $\Delta_n$-`form`: $\Delta_n\ \mathtt{context}$. -/
  | deltaForm {n : ℕ} : CtxWf (.delta n)

/-- Substitution well-formedness judgement `SubWf Δ Γ σ` representing
$\sigma : \Delta \to \Gamma$. -/
inductive SubWf : CtxExpr → CtxExpr → SubExpr → Prop where
  /-- Substitution conversion along equal source and target contexts. -/
  | subConv {Δ Γ Δ' Γ' : CtxExpr} {σ : SubExpr} :
      SubWf Δ Γ σ → CtxEq Δ Δ' → CtxEq Γ Γ' → SubWf Δ' Γ' σ
  /-- Substitution composition `subst-comp`: $\tau \circ \sigma : \Gamma \to \Theta$. -/
  | substComp {Γ Δ Θ : CtxExpr} {σ τ : SubExpr} :
      CtxWf Γ → CtxWf Δ → CtxWf Θ → SubWf Γ Δ σ → SubWf Δ Θ τ → SubWf Γ Θ (.comp τ σ)
  /-- Identity substitution `subst-id`: $\mathrm{id}_\Gamma : \Gamma \to \Gamma$. -/
  | substId {Γ : CtxExpr} : CtxWf Γ → SubWf Γ Γ (.id Γ)
  /-- Canonical projection `projection`: $\downarrow : \Gamma.A \to \Gamma$. -/
  | projection {Γ : CtxExpr} {A : TyExpr} : CtxWf Γ → TyWf Γ A → SubWf (.ext Γ A) Γ (.proj Γ A)
  /-- Section evaluation `evaluation`: $a\uparrow : \Gamma \to \Gamma.A$. -/
  | evaluation {Γ : CtxExpr} {A : TyExpr} {a : TmExpr} :
      CtxWf Γ → TyWf Γ A → TmWf Γ A a → SubWf Γ (.ext Γ A) (.eval Γ A a)
  /-- Substitution lifting `lifting`: $\sigma.A : \Delta.A[\sigma] \to \Gamma.A$. -/
  | lifting {Γ Δ : CtxExpr} {A : TyExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → TyWf Γ A → SubWf Δ Γ σ →
      SubWf (.ext Δ (.subst A σ)) (.ext Γ A) (.lift Γ Δ A σ)
  /-- Simplicial face constant $d_i^n$-`intro`: $d_i^n : \Delta_n \to \Delta_{n+1}$. -/
  | faceIntro {n : ℕ} (i : Fin (n + 2)) : SubWf (.delta n) (.delta (n + 1)) (.face n i)

/-- Type well-formedness judgement $\Gamma \vdash A\ \mathtt{type}$. -/
inductive TyWf : CtxExpr → TyExpr → Prop where
  /-- Type conversion along an equal context. -/
  | tyConv {Γ Δ : CtxExpr} {A : TyExpr} : TyWf Γ A → CtxEq Γ Δ → TyWf Δ A
  /-- Type substitution `type-transfer`: $\Delta \vdash A[\sigma]\ \mathtt{type}$. -/
  | typeTransfer {Γ Δ : CtxExpr} {A : TyExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → TyWf Γ A → SubWf Δ Γ σ → TyWf Δ (.subst A σ)
  /-- Dependent product formation $\Pi$-`form`: $\Gamma \vdash \Pi_A B\ \mathtt{type}$. -/
  | piForm {Γ : CtxExpr} {A B : TyExpr} : CtxWf Γ → TyWf Γ A → TyWf (.ext Γ A) B → TyWf Γ (.pi A B)
  /-- Dependent sum formation $\Sigma$-`form`: $\Gamma \vdash \Sigma_A B\ \mathtt{type}$. -/
  | sigmaForm {Γ : CtxExpr} {A B : TyExpr} :
      CtxWf Γ → TyWf Γ A → TyWf (.ext Γ A) B → TyWf Γ (.sigma A B)
  /-- Identity type formation $\mathrm{Id}$-`form`:
  $\Gamma.A.A[\downarrow] \vdash \mathrm{Id}_A\ \mathtt{type}$. -/
  | idForm {Γ : CtxExpr} {A : TyExpr} :
      CtxWf Γ → TyWf Γ A → TyWf (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A)
  /-- Disjoint union formation $+$-`form`: $\Gamma \vdash A + B\ \mathtt{type}$. -/
  | sumForm {Γ : CtxExpr} {A B : TyExpr} : CtxWf Γ → TyWf Γ A → TyWf Γ B → TyWf Γ (.sum A B)
  /-- Empty type formation $0$-`formation`: $\Gamma \vdash 0\ \mathtt{type}$. -/
  | zeroForm {Γ : CtxExpr} : CtxWf Γ → TyWf Γ .zero
  /-- Unit type formation $1$-`formation`: $\Gamma \vdash 1\ \mathtt{type}$. -/
  | oneForm {Γ : CtxExpr} : CtxWf Γ → TyWf Γ .one

/-- Term well-formedness judgement $\Gamma \vdash t : A$. -/
inductive TmWf : CtxExpr → TyExpr → TmExpr → Prop where
  /-- Term conversion along equal contexts and equal types. -/
  | tmConv {Γ Δ : CtxExpr} {A B : TyExpr} {t : TmExpr} :
      TmWf Γ A t → CtxEq Γ Δ → TyEq Γ A B → TmWf Δ B t
  /-- Term substitution `term-transfer`: $\Delta \vdash a[\sigma] : A[\sigma]$. -/
  | termTransfer {Γ Δ : CtxExpr} {A : TyExpr} {a : TmExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → TyWf Γ A → TmWf Γ A a → SubWf Δ Γ σ →
      TmWf Δ (.subst A σ) (.subst Γ Δ A a σ)
  /-- Variable rule `variable`: $\Gamma.A \vdash v : A[\downarrow]$. -/
  | variable {Γ : CtxExpr} {A : TyExpr} :
      CtxWf Γ → TyWf Γ A → TmWf (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)
  /-- $\Pi$-introduction $\Pi$-`intro`: $\Gamma \vdash \lambda b : \Pi_A B$. -/
  | piIntro {Γ : CtxExpr} {A B : TyExpr} {b : TmExpr} :
      TmWf (.ext Γ A) B b → TmWf Γ (.pi A B) (.lam Γ A B b)
  /-- $\Pi$-elimination $\Pi$-`elim`: $\Gamma.A \vdash \mathrm{apply}\,f : B$. -/
  | piElim {Γ : CtxExpr} {A B : TyExpr} {f : TmExpr} :
      TmWf Γ (.pi A B) f → TmWf (.ext Γ A) B (.app Γ A B f)
  /-- $\Sigma$-introduction $\Sigma$-`intro`:
  $\Gamma.A.B \vdash \mathrm{pair} : (\Sigma_A B)[\downarrow][\downarrow]$. -/
  | sigmaIntro {Γ : CtxExpr} {A B : TyExpr} : TyWf (.ext Γ A) B →
      TmWf (.ext (.ext Γ A) B) (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B))
        (.pair Γ A B)
  /-- $\Sigma$-elimination $\Sigma$-`elim`:
  $\Gamma.\Sigma_A B \vdash \mathrm{rec}_\Sigma\,c_0 : C$. -/
  | sigmaElim {Γ : CtxExpr} {A B C : TyExpr} {c₀ : TmExpr} :
      TyWf (.ext Γ (.sigma A B)) C →
      TmWf (.ext (.ext Γ A) B)
        (.subst (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
            (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
          (.eval (.ext (.ext Γ A) B)
            (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B))) c₀ →
      TmWf (.ext Γ (.sigma A B)) C (.recSigma Γ A B C c₀)
  /-- Identity introduction $\mathrm{Id}$-`intro`:
  $\Gamma.A \vdash \mathrm{refl} : \mathrm{Id}_A[v\uparrow]$. -/
  | idIntro {Γ : CtxExpr} {A : TyExpr} :
      TyWf Γ A →
      TmWf (.ext Γ A) (.subst (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
        (.refl Γ A)
  /-- Identity elimination $\mathrm{Id}$-`elim`:
  $\Gamma.A.A[\downarrow].\mathrm{Id}_A \vdash \mathrm{rec}_{\mathrm{Id}}\,c_0 : C$. -/
  | idElim {Γ : CtxExpr} {A C : TyExpr} {c₀ : TmExpr} :
      TyWf (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A)) C →
      TmWf (.ext Γ A)
        (.subst (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
            (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
          (.eval (.ext Γ A) (.subst (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
            (.refl Γ A))) c₀ →
      TmWf (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A)) C (.recId Γ A C c₀)
  /-- Left sum injection $+$-`intro-left`: $\Gamma.A \vdash \mathrm{left} : (A + B)[\downarrow]$. -/
  | sumIntroLeft {Γ : CtxExpr} {A B : TyExpr} :
      CtxWf Γ → TyWf Γ A → TyWf Γ B →
      TmWf (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B)
  /-- Right sum injection $+$-`intro-right`:
  $\Gamma.B \vdash \mathrm{right} : (A + B)[\downarrow]$. -/
  | sumIntroRight {Γ : CtxExpr} {A B : TyExpr} :
      CtxWf Γ → TyWf Γ A → TyWf Γ B →
      TmWf (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B)
  /-- Sum elimination $+$-`elim`: $\Gamma.(A+B) \vdash \mathrm{rec}_+\,c_0\,c_1 : C$. -/
  | sumElim {Γ : CtxExpr} {A B C : TyExpr} {c₀ c₁ : TmExpr} :
      TyWf (.ext Γ (.sum A B)) C →
      TmWf (.ext Γ A) (.subst (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
        (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B))) c₀ →
      TmWf (.ext Γ B) (.subst (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
        (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B))) c₁ →
      TmWf (.ext Γ (.sum A B)) C (.recSum Γ A B C c₀ c₁)
  /-- Empty type elimination $0$-`elimination`: $\Gamma.0 \vdash \mathrm{rec}_0 : C$. -/
  | zeroElim {Γ : CtxExpr} {C : TyExpr} :
      TyWf (.ext Γ .zero) C → TmWf (.ext Γ .zero) C (.recZero Γ C)
  /-- Unit introduction $*$-`intro`: $\Gamma \vdash * : 1$. -/
  | starIntro {Γ : CtxExpr} : CtxWf Γ → TmWf Γ .one (.star Γ)
  /-- Unit elimination $1$-`elimination`: $\Gamma.1 \vdash \mathrm{rec}_1\,c_0 : C$. -/
  | oneElim {Γ : CtxExpr} {C : TyExpr} {c₀ : TmExpr} :
      TyWf (.ext Γ .one) C → TmWf Γ (.subst C (.eval Γ .one (.star Γ))) c₀ →
      TmWf (.ext Γ .one) C (.recOne Γ C c₀)

/-- Judgemental equality of contexts $\Gamma \equiv \Delta$. -/
inductive CtxEq : CtxExpr → CtxExpr → Prop where
  /-- Reflexivity of context equality. -/
  | ctxRefl {Γ : CtxExpr} : CtxWf Γ → CtxEq Γ Γ
  /-- Symmetry of context equality. -/
  | ctxSymm {Γ Δ : CtxExpr} : CtxEq Γ Δ → CtxEq Δ Γ
  /-- Transitivity of context equality. -/
  | ctxTrans {Γ Δ Θ : CtxExpr} : CtxEq Γ Δ → CtxEq Δ Θ → CtxEq Γ Θ
  /-- Congruence of context extension. -/
  | extCong {Γ Δ : CtxExpr} {A B : TyExpr} : CtxEq Γ Δ → TyEq Γ A B → CtxEq (.ext Γ A) (.ext Δ B)

/-- Judgemental equality of substitutions `SubEq Δ Γ σ τ`
($\sigma \equiv \tau : \Delta \to \Gamma$). -/
inductive SubEq : CtxExpr → CtxExpr → SubExpr → SubExpr → Prop where
  /-- Reflexivity of substitution equality. -/
  | subRefl {Δ Γ : CtxExpr} {σ : SubExpr} : SubWf Δ Γ σ → SubEq Δ Γ σ σ
  /-- Symmetry of substitution equality. -/
  | subSymm {Δ Γ : CtxExpr} {σ τ : SubExpr} : SubEq Δ Γ σ τ → SubEq Δ Γ τ σ
  /-- Transitivity of substitution equality. -/
  | subTrans {Δ Γ : CtxExpr} {σ τ υ : SubExpr} :
      SubEq Δ Γ σ τ → SubEq Δ Γ τ υ → SubEq Δ Γ σ υ
  /-- Conversion of substitution equality along equal contexts. -/
  | subEqConv {Δ Γ Δ' Γ' : CtxExpr} {σ τ : SubExpr} :
      SubEq Δ Γ σ τ → CtxEq Δ Δ' → CtxEq Γ Γ' → SubEq Δ' Γ' σ τ
  /-- Congruence of substitution composition. -/
  | compCong {Γ Δ Θ : CtxExpr} {σ₁ σ₂ τ₁ τ₂ : SubExpr} :
      SubEq Γ Δ σ₁ σ₂ → SubEq Δ Θ τ₁ τ₂ → SubEq Γ Θ (.comp τ₁ σ₁) (.comp τ₂ σ₂)
  /-- Congruence of canonical projection along equal contexts and types. -/
  | projCong {Γ₁ Γ₂ : CtxExpr} {A₁ A₂ : TyExpr} :
      CtxEq Γ₁ Γ₂ → TyEq Γ₁ A₁ A₂ → SubEq (.ext Γ₁ A₁) Γ₁ (.proj Γ₁ A₁) (.proj Γ₂ A₂)
  /-- Congruence of section evaluation. -/
  | evalCong {Γ : CtxExpr} {A : TyExpr} {a₁ a₂ : TmExpr} :
      TmEq Γ A a₁ a₂ → SubEq Γ (.ext Γ A) (.eval Γ A a₁) (.eval Γ A a₂)
  /-- Congruence of substitution lifting. -/
  | liftCong {Γ Δ : CtxExpr} {A : TyExpr} {σ₁ σ₂ : SubExpr} :
      TyWf Γ A → SubEq Δ Γ σ₁ σ₂ →
      SubEq (.ext Δ (.subst A σ₁)) (.ext Γ A) (.lift Γ Δ A σ₁) (.lift Γ Δ A σ₂)
  /-- Associativity of substitution composition `subst-assoc`. -/
  | substAssoc {Γ Δ Θ Λ : CtxExpr} {σ τ υ : SubExpr} :
      CtxWf Γ → CtxWf Δ → CtxWf Θ → CtxWf Λ →
      SubWf Γ Δ σ → SubWf Δ Θ τ → SubWf Θ Λ υ →
      SubEq Γ Λ (.comp (.comp υ τ) σ) (.comp υ (.comp τ σ))
  /-- Left identity law `subst-id-left`: $\mathrm{id}_\Delta \circ \sigma \equiv \sigma$. -/
  | substIdLeft {Γ Δ : CtxExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → SubWf Γ Δ σ → SubEq Γ Δ (.comp (.id Δ) σ) σ
  /-- Right identity law `subst-id-right`: $\sigma \circ \mathrm{id}_\Gamma \equiv \sigma$. -/
  | substIdRight {Γ Δ : CtxExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → SubWf Γ Δ σ → SubEq Γ Δ (.comp σ (.id Γ)) σ
  /-- Section law `section`: $\downarrow \circ (a\uparrow) \equiv \mathrm{id}_\Gamma$. -/
  | sectionRule {Γ : CtxExpr} {A : TyExpr} {a : TmExpr} :
      CtxWf Γ → TyWf Γ A → TmWf Γ A a →
      SubEq Γ Γ (.comp (.proj Γ A) (.eval Γ A a)) (.id Γ)
  /-- Projection-lifting law `project-lift`:
  $\downarrow \circ (\sigma.A) \equiv \sigma \circ \downarrow$. -/
  | projectLift {Γ Δ : CtxExpr} {A : TyExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → TyWf Γ A → SubWf Δ Γ σ →
      SubEq (.ext Δ (.subst A σ)) Γ
        (.comp (.proj Γ A) (.lift Γ Δ A σ)) (.comp σ (.proj Δ (.subst A σ)))
  /-- Evaluation-lifting law `eval-lift`:
  $(\sigma.A) \circ (a[\sigma]\uparrow) \equiv a\uparrow \circ \sigma$. -/
  | evalLift {Γ Δ : CtxExpr} {A : TyExpr} {a : TmExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → TyWf Γ A → TmWf Γ A a → SubWf Δ Γ σ →
      SubEq Δ (.ext Γ A)
        (.comp (.lift Γ Δ A σ) (.eval Δ (.subst A σ) (.subst Γ Δ A a σ)))
        (.comp (.eval Γ A a) σ)
  /-- Lifting-composition law `compose-lift`:
  $(\sigma.A) \circ (\tau.A[\sigma]) \equiv (\sigma \circ \tau).A$. -/
  | composeLift {Γ Δ Θ : CtxExpr} {A : TyExpr} {σ τ : SubExpr} :
      CtxWf Γ → CtxWf Δ → CtxWf Θ → TyWf Γ A → SubWf Δ Γ σ → SubWf Θ Δ τ →
      SubEq (.ext Θ (.subst A (.comp σ τ))) (.ext Γ A)
        (.comp (.lift Γ Δ A σ) (.lift Δ Θ (.subst A σ) τ))
        (.lift Γ Θ A (.comp σ τ))
  /-- Diagonal-lifting law `diagonal-lift`:
  $\downarrow.A \circ v\uparrow \equiv \mathrm{id}_{\Gamma.A}$. -/
  | diagonalLift {Γ : CtxExpr} {A : TyExpr} :
      CtxWf Γ → TyWf Γ A →
      SubEq (.ext Γ A) (.ext Γ A)
        (.comp (.lift Γ (.ext Γ A) A (.proj Γ A))
          (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
        (.id (.ext Γ A))
  /-- Simplicial face identity $d_i^n$-`comp`:
  $d_j^{n+1} \circ d_i^n \equiv d_i^{n+1} \circ d_{j-1}^n$ for $i < j$. -/
  | faceComp {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) :
      i.castSucc < j →
      SubEq (.delta n) (.delta (n + 2))
        (.comp (.face (n + 1) j) (.face n i))
        (.comp (.face (n + 1) i.castSucc) (.face n ⟨j.val - 1, by have := j.isLt; omega⟩))

/-- Judgemental equality of types $\Gamma \vdash A \equiv B$. -/
inductive TyEq : CtxExpr → TyExpr → TyExpr → Prop where
  /-- Reflexivity of type equality. -/
  | tyRefl {Γ : CtxExpr} {A : TyExpr} : TyWf Γ A → TyEq Γ A A
  /-- Symmetry of type equality. -/
  | tySymm {Γ : CtxExpr} {A B : TyExpr} : TyEq Γ A B → TyEq Γ B A
  /-- Transitivity of type equality. -/
  | tyTrans {Γ : CtxExpr} {A B C : TyExpr} : TyEq Γ A B → TyEq Γ B C → TyEq Γ A C
  /-- Conversion of type equality along an equal context. -/
  | tyEqConv {Γ Δ : CtxExpr} {A B : TyExpr} : TyEq Γ A B → CtxEq Γ Δ → TyEq Δ A B
  /-- Congruence of type substitution. -/
  | tySubstCong {Γ Δ : CtxExpr} {A₁ A₂ : TyExpr} {σ₁ σ₂ : SubExpr} :
      TyEq Γ A₁ A₂ → SubEq Δ Γ σ₁ σ₂ → TyEq Δ (.subst A₁ σ₁) (.subst A₂ σ₂)
  /-- Congruence of $\Pi$-types. -/
  | piCong {Γ : CtxExpr} {A₁ A₂ B₁ B₂ : TyExpr} :
      TyEq Γ A₁ A₂ → TyEq (.ext Γ A₁) B₁ B₂ → TyEq Γ (.pi A₁ B₁) (.pi A₂ B₂)
  /-- Congruence of $\Sigma$-types. -/
  | sigmaCong {Γ : CtxExpr} {A₁ A₂ B₁ B₂ : TyExpr} :
      TyEq Γ A₁ A₂ → TyEq (.ext Γ A₁) B₁ B₂ → TyEq Γ (.sigma A₁ B₁) (.sigma A₂ B₂)
  /-- Congruence of identity types. -/
  | idCong {Γ : CtxExpr} {A₁ A₂ : TyExpr} :
      TyEq Γ A₁ A₂ →
      TyEq (.ext (.ext Γ A₁) (.subst A₁ (.proj Γ A₁))) (.idTy A₁) (.idTy A₂)
  /-- Congruence of disjoint union types. -/
  | sumCong {Γ : CtxExpr} {A₁ A₂ B₁ B₂ : TyExpr} :
      TyEq Γ A₁ A₂ → TyEq Γ B₁ B₂ → TyEq Γ (.sum A₁ B₁) (.sum A₂ B₂)
  /-- Functoriality of type substitution `type-transfer-comp`:
  $A[\sigma \circ \tau] \equiv A[\sigma][\tau]$. -/
  | typeTransferComp {Γ Δ Θ : CtxExpr} {A : TyExpr} {σ τ : SubExpr} :
      CtxWf Γ → CtxWf Δ → CtxWf Θ → TyWf Γ A → SubWf Δ Γ σ → SubWf Θ Δ τ →
      TyEq Θ (.subst A (.comp σ τ)) (.subst (.subst A σ) τ)
  /-- Identity law for type substitution `type-transfer-id`: $A[\mathrm{id}_\Gamma] \equiv A$. -/
  | typeTransferId {Γ : CtxExpr} {A : TyExpr} :
      CtxWf Γ → TyWf Γ A → TyEq Γ (.subst A (.id Γ)) A
  /-- Substitution commuting with $\Pi$-types $\Pi$-`subst`:
  $(\Pi_A B)[\sigma] \equiv \Pi_{A[\sigma]} B[\sigma.A]$. -/
  | piSubst {Γ Δ : CtxExpr} {A B : TyExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → TyWf Γ A → TyWf (.ext Γ A) B → SubWf Δ Γ σ →
      TyEq Δ (.subst (.pi A B) σ) (.pi (.subst A σ) (.subst B (.lift Γ Δ A σ)))

/-- Judgemental equality of terms $\Gamma \vdash t \equiv u : A$. -/
inductive TmEq : CtxExpr → TyExpr → TmExpr → TmExpr → Prop where
  /-- Reflexivity of term equality. -/
  | tmRefl {Γ : CtxExpr} {A : TyExpr} {t : TmExpr} : TmWf Γ A t → TmEq Γ A t t
  /-- Symmetry of term equality. -/
  | tmSymm {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr} : TmEq Γ A t u → TmEq Γ A u t
  /-- Transitivity of term equality. -/
  | tmTrans {Γ : CtxExpr} {A : TyExpr} {t u v : TmExpr} :
      TmEq Γ A t u → TmEq Γ A u v → TmEq Γ A t v
  /-- Conversion of term equality along equal contexts and equal types. -/
  | tmEqConv {Γ Δ : CtxExpr} {A B : TyExpr} {t u : TmExpr} :
      TmEq Γ A t u → CtxEq Γ Δ → TyEq Γ A B → TmEq Δ B t u
  /-- Congruence of term substitution. -/
  | tmSubstCong {Γ Δ : CtxExpr} {A : TyExpr} {a₁ a₂ : TmExpr} {σ₁ σ₂ : SubExpr} :
      TmEq Γ A a₁ a₂ → SubEq Δ Γ σ₁ σ₂ →
      TmEq Δ (.subst A σ₁) (.subst Γ Δ A a₁ σ₁) (.subst Γ Δ A a₂ σ₂)
  /-- Congruence of $\lambda$-abstraction. -/
  | lamCong {Γ : CtxExpr} {A B : TyExpr} {b₁ b₂ : TmExpr} :
      TmEq (.ext Γ A) B b₁ b₂ → TmEq Γ (.pi A B) (.lam Γ A B b₁) (.lam Γ A B b₂)
  /-- Congruence of $\Pi$-application. -/
  | appCong {Γ : CtxExpr} {A B : TyExpr} {f₁ f₂ : TmExpr} :
      TmEq Γ (.pi A B) f₁ f₂ → TmEq (.ext Γ A) B (.app Γ A B f₁) (.app Γ A B f₂)
  /-- Congruence of $\Sigma$-eliminator. -/
  | recSigmaCong {Γ : CtxExpr} {A B C : TyExpr} {c₀₁ c₀₂ : TmExpr} :
      TyWf (.ext Γ (.sigma A B)) C →
      TmEq (.ext (.ext Γ A) B)
        (.subst (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
            (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
          (.eval (.ext (.ext Γ A) B)
            (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B)))
        c₀₁ c₀₂ →
      TmEq (.ext Γ (.sigma A B)) C (.recSigma Γ A B C c₀₁) (.recSigma Γ A B C c₀₂)
  /-- Congruence of identity eliminator. -/
  | recIdCong {Γ : CtxExpr} {A C : TyExpr} {c₀₁ c₀₂ : TmExpr} :
      TyWf (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A)) C →
      TmEq (.ext Γ A)
        (.subst (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
            (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
          (.eval (.ext Γ A) (.subst (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
            (.refl Γ A))) c₀₁ c₀₂ →
      TmEq (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A)) C
        (.recId Γ A C c₀₁) (.recId Γ A C c₀₂)
  /-- Congruence of sum eliminator. -/
  | recSumCong {Γ : CtxExpr} {A B C : TyExpr} {c₀₁ c₀₂ c₁₁ c₁₂ : TmExpr} :
      TyWf (.ext Γ (.sum A B)) C →
      TmEq (.ext Γ A) (.subst (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
        (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B))) c₀₁ c₀₂ →
      TmEq (.ext Γ B) (.subst (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
        (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B))) c₁₁ c₁₂ →
      TmEq (.ext Γ (.sum A B)) C (.recSum Γ A B C c₀₁ c₁₁) (.recSum Γ A B C c₀₂ c₁₂)
  /-- Congruence of unit eliminator. -/
  | recOneCong {Γ : CtxExpr} {C : TyExpr} {c₀₁ c₀₂ : TmExpr} :
      TyWf (.ext Γ .one) C → TmEq Γ (.subst C (.eval Γ .one (.star Γ))) c₀₁ c₀₂ →
      TmEq (.ext Γ .one) C (.recOne Γ C c₀₁) (.recOne Γ C c₀₂)
  /-- Functoriality of term substitution `term-transfer-comp`:
  $a[\sigma \circ \tau] \equiv a[\sigma][\tau] : A[\sigma][\tau]$. -/
  | termTransferComp {Γ Δ Θ : CtxExpr} {A : TyExpr} {a : TmExpr} {σ τ : SubExpr} :
      CtxWf Γ → CtxWf Δ → CtxWf Θ → TyWf Γ A → TmWf Γ A a → SubWf Δ Γ σ → SubWf Θ Δ τ →
      TmEq Θ (.subst (.subst A σ) τ)
        (.subst Γ Θ A a (.comp σ τ)) (.subst Δ Θ (.subst A σ) (.subst Γ Δ A a σ) τ)
  /-- Identity law for term substitution `term-transfer-id`: $a[\mathrm{id}_\Gamma] \equiv a$. -/
  | termTransferId {Γ : CtxExpr} {A : TyExpr} {a : TmExpr} :
      CtxWf Γ → TyWf Γ A → TmWf Γ A a → TmEq Γ A (.subst Γ Γ A a (.id Γ)) a
  /-- Evaluation of generic variable `var-eval`: $v[a\uparrow] \equiv a : A$. -/
  | varEval {Γ : CtxExpr} {A : TyExpr} {a : TmExpr} :
      CtxWf Γ → TyWf Γ A → TmWf Γ A a →
      TmEq Γ A (.subst (.ext Γ A) Γ (.subst A (.proj Γ A)) (.var Γ A) (.eval Γ A a)) a
  /-- Lifting of generic variable `variable-lift`:
  $v[\sigma.A] \equiv v : A[\sigma][\downarrow]$. -/
  | variableLift {Γ Δ : CtxExpr} {A : TyExpr} {σ : SubExpr} :
      CtxWf Γ → CtxWf Δ → TyWf Γ A → SubWf Δ Γ σ →
      TmEq (.ext Δ (.subst A σ)) (.subst (.subst A σ) (.proj Δ (.subst A σ)))
        (.subst (.ext Γ A) (.ext Δ (.subst A σ)) (.subst A (.proj Γ A))
          (.var Γ A) (.lift Γ Δ A σ))
        (.var Δ (.subst A σ))
  /-- $\Pi$-computation ($\beta$-rule) $\Pi$-`comp`: $\mathrm{apply}(\lambda b) \equiv b$. -/
  | piComp {Γ : CtxExpr} {A B : TyExpr} {b : TmExpr} :
      TmWf (.ext Γ A) B b → TmEq (.ext Γ A) B (.app Γ A B (.lam Γ A B b)) b
  /-- $\Sigma$-computation $\Sigma$-`comp`:
  $(\mathrm{rec}_\Sigma\,c_0)[(\downarrow \circ \downarrow).\Sigma_A B][\mathrm{pair}\uparrow]
  \equiv c_0$. -/
  | sigmaComp {Γ : CtxExpr} {A B C : TyExpr} {c₀ : TmExpr} :
      TyWf (.ext Γ (.sigma A B)) C →
      TmWf (.ext (.ext Γ A) B) (.subst (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
        (.comp (.proj Γ A) (.proj (.ext Γ A) B)))) (.eval (.ext (.ext Γ A) B)
          (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B))) c₀ →
      TmEq (.ext (.ext Γ A) B) (.subst (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
        (.comp (.proj Γ A) (.proj (.ext Γ A) B)))) (.eval (.ext (.ext Γ A) B)
          (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B)))
        (.subst (.ext (.ext (.ext Γ A) B) (.subst (.sigma A B)
            (.comp (.proj Γ A) (.proj (.ext Γ A) B)))) (.ext (.ext Γ A) B)
          (.subst C (.lift Γ (.ext (.ext Γ A) B) (.sigma A B)
            (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
          (.subst (.ext Γ (.sigma A B)) (.ext (.ext (.ext Γ A) B)
              (.subst (.sigma A B) (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
            C (.recSigma Γ A B C c₀)
            (.lift Γ (.ext (.ext Γ A) B) (.sigma A B) (.comp (.proj Γ A) (.proj (.ext Γ A) B))))
          (.eval (.ext (.ext Γ A) B)
            (.subst (.subst (.sigma A B) (.proj Γ A)) (.proj (.ext Γ A) B)) (.pair Γ A B))) c₀
  /-- Identity computation $\mathrm{Id}$-`comp`:
  $(\mathrm{rec}_{\mathrm{Id}}\,c_0)[(v\uparrow).\mathrm{Id}_A][\mathrm{refl}\uparrow]
  \equiv c_0$. -/
  | idComp {Γ : CtxExpr} {A C : TyExpr} {c₀ : TmExpr} :
      TyWf (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A)) C →
      TmWf (.ext Γ A) (.subst (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A)))
          (.ext Γ A) (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
        (.eval (.ext Γ A) (.subst (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
          (.refl Γ A))) c₀ →
      TmEq (.ext Γ A) (.subst (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A)))
          (.ext Γ A) (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
        (.eval (.ext Γ A) (.subst (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
          (.refl Γ A)))
        (.subst (.ext (.ext Γ A) (.subst (.idTy A)
            (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))) (.ext Γ A)
          (.subst C (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
            (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
          (.subst (.ext (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.idTy A))
            (.ext (.ext Γ A) (.subst (.idTy A)
              (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))) C (.recId Γ A C c₀)
            (.lift (.ext (.ext Γ A) (.subst A (.proj Γ A))) (.ext Γ A) (.idTy A)
              (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A))))
          (.eval (.ext Γ A) (.subst (.idTy A) (.eval (.ext Γ A) (.subst A (.proj Γ A)) (.var Γ A)))
            (.refl Γ A))) c₀
  /-- Left sum computation $+$-`comp-left`:
  $(\mathrm{rec}_+\,c_0\,c_1)[(\downarrow).(A+B)][\mathrm{left}\uparrow] \equiv c_0$. -/
  | sumCompLeft {Γ : CtxExpr} {A B C : TyExpr} {c₀ c₁ : TmExpr} :
      TyWf (.ext Γ (.sum A B)) C →
      TmWf (.ext Γ A) (.subst (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
        (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B))) c₀ →
      TmWf (.ext Γ B) (.subst (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
        (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B))) c₁ →
      TmEq (.ext Γ A) (.subst (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
        (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B)))
        (.subst (.ext (.ext Γ A) (.subst (.sum A B) (.proj Γ A))) (.ext Γ A)
          (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
          (.subst (.ext Γ (.sum A B)) (.ext (.ext Γ A) (.subst (.sum A B) (.proj Γ A)))
            C (.recSum Γ A B C c₀ c₁) (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
          (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B))) c₀
  /-- Right sum computation $+$-`comp-right`:
  $(\mathrm{rec}_+\,c_0\,c_1)[(\downarrow).(A+B)][\mathrm{right}\uparrow] \equiv c_1$. -/
  | sumCompRight {Γ : CtxExpr} {A B C : TyExpr} {c₀ c₁ : TmExpr} :
      TyWf (.ext Γ (.sum A B)) C →
      TmWf (.ext Γ A) (.subst (.subst C (.lift Γ (.ext Γ A) (.sum A B) (.proj Γ A)))
        (.eval (.ext Γ A) (.subst (.sum A B) (.proj Γ A)) (.inl Γ A B))) c₀ →
      TmWf (.ext Γ B) (.subst (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
        (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B))) c₁ →
      TmEq (.ext Γ B) (.subst (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
        (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B)))
        (.subst (.ext (.ext Γ B) (.subst (.sum A B) (.proj Γ B))) (.ext Γ B)
          (.subst C (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
          (.subst (.ext Γ (.sum A B)) (.ext (.ext Γ B) (.subst (.sum A B) (.proj Γ B)))
            C (.recSum Γ A B C c₀ c₁) (.lift Γ (.ext Γ B) (.sum A B) (.proj Γ B)))
          (.eval (.ext Γ B) (.subst (.sum A B) (.proj Γ B)) (.inr Γ A B))) c₁

end

/-- Inverting context well-formedness on an extended context $\Gamma.A$. -/
theorem ctxWf_ext_inv {Γ : CtxExpr} {A : TyExpr} : CtxWf (.ext Γ A) → CtxWf Γ ∧ TyWf Γ A
  | .contExt hΓ hA => ⟨hΓ, hA⟩

private theorem tyWf_pi_inv_aux {Γ : CtxExpr} {T : TyExpr} :
    TyWf Γ T → ∀ {A B : TyExpr}, T = .pi A B → TyWf Γ A ∧ TyWf (.ext Γ A) B
  | .tyConv h₀ hΓΔ, _, _, hEq =>
    let ⟨hA, hB⟩ := tyWf_pi_inv_aux h₀ hEq
    ⟨.tyConv hA hΓΔ, .tyConv hB (.extCong hΓΔ (.tyRefl hA))⟩
  | .piForm _ hA hB, _, _, rfl => ⟨hA, hB⟩

/-- Inverting type well-formedness on a dependent product type $\Pi_A B$. -/
theorem tyWf_pi_inv {Γ : CtxExpr} {A B : TyExpr} (h : TyWf Γ (.pi A B)) :
    TyWf Γ A ∧ TyWf (.ext Γ A) B := tyWf_pi_inv_aux h rfl

private theorem tyWf_sigma_inv_aux {Γ : CtxExpr} {T : TyExpr} :
    TyWf Γ T → ∀ {A B : TyExpr}, T = .sigma A B → TyWf Γ A ∧ TyWf (.ext Γ A) B
  | .tyConv h₀ hΓΔ, _, _, hEq =>
    let ⟨hA, hB⟩ := tyWf_sigma_inv_aux h₀ hEq
    ⟨.tyConv hA hΓΔ, .tyConv hB (.extCong hΓΔ (.tyRefl hA))⟩
  | .sigmaForm _ hA hB, _, _, rfl => ⟨hA, hB⟩

/-- Inverting type well-formedness on a dependent sum type $\Sigma_A B$. -/
theorem tyWf_sigma_inv {Γ : CtxExpr} {A B : TyExpr} (h : TyWf Γ (.sigma A B)) :
    TyWf Γ A ∧ TyWf (.ext Γ A) B := tyWf_sigma_inv_aux h rfl

private theorem tyWf_sum_inv_aux {Γ : CtxExpr} {T : TyExpr} :
    TyWf Γ T → ∀ {A B : TyExpr}, T = .sum A B → TyWf Γ A ∧ TyWf Γ B
  | .tyConv h₀ hΓΔ, _, _, hEq =>
    let ⟨hA, hB⟩ := tyWf_sum_inv_aux h₀ hEq; ⟨.tyConv hA hΓΔ, .tyConv hB hΓΔ⟩
  | .sumForm _ hA hB, _, _, rfl => ⟨hA, hB⟩

/-- Inverting type well-formedness on a disjoint union type $A + B$. -/
theorem tyWf_sum_inv {Γ : CtxExpr} {A B : TyExpr} (h : TyWf Γ (.sum A B)) :
    TyWf Γ A ∧ TyWf Γ B := tyWf_sum_inv_aux h rfl

mutual

/-- Well-formedness presupposition for substitution derivations: `SubWf Δ Γ σ` entails
`CtxWf Δ ∧ CtxWf Γ`. -/
theorem subWf_presup {Δ Γ : CtxExpr} {σ : SubExpr} :
    SubWf Δ Γ σ → CtxWf Δ ∧ CtxWf Γ
  | .subConv _ hΔ hΓ => ⟨(ctxEq_presup hΔ).2, (ctxEq_presup hΓ).2⟩
  | .substComp hΓ _ hΘ _ _ => ⟨hΓ, hΘ⟩
  | .substId hΓ => ⟨hΓ, hΓ⟩
  | .projection hΓ hA => ⟨.contExt hΓ hA, hΓ⟩
  | .evaluation hΓ hA _ => ⟨hΓ, .contExt hΓ hA⟩
  | .lifting hΓ hΔ hA hσ => ⟨.contExt hΔ (.typeTransfer hΓ hΔ hA hσ), .contExt hΓ hA⟩
  | .faceIntro _ => ⟨.deltaForm, .deltaForm⟩

/-- Well-formedness presupposition for type derivations: `TyWf Γ A` entails `CtxWf Γ`. -/
theorem tyWf_presup {Γ : CtxExpr} {A : TyExpr} : TyWf Γ A → CtxWf Γ
  | .tyConv _ hΓΔ => (ctxEq_presup hΓΔ).2
  | .typeTransfer _ hΔ _ _ => hΔ
  | .piForm hΓ _ _ => hΓ
  | .sigmaForm hΓ _ _ => hΓ
  | .idForm hΓ hA =>
    .contExt (.contExt hΓ hA) (.typeTransfer hΓ (.contExt hΓ hA) hA (.projection hΓ hA))
  | .sumForm hΓ _ _ => hΓ
  | .zeroForm hΓ => hΓ
  | .oneForm hΓ => hΓ

/-- Well-formedness presupposition for term derivations: `TmWf Γ A t` entails
`CtxWf Γ ∧ TyWf Γ A`. -/
theorem tmWf_presup {Γ : CtxExpr} {A : TyExpr} {t : TmExpr} :
    TmWf Γ A t → CtxWf Γ ∧ TyWf Γ A
  | .tmConv _ hΓΔ hAB => ⟨(ctxEq_presup hΓΔ).2, .tyConv (tyEq_presup hAB).2.2 hΓΔ⟩
  | .termTransfer hΓ hΔ hA _ hσ => ⟨hΔ, .typeTransfer hΓ hΔ hA hσ⟩
  | .variable hΓ hA =>
    ⟨.contExt hΓ hA, .typeTransfer hΓ (.contExt hΓ hA) hA (.projection hΓ hA)⟩
  | .piIntro hb =>
    let ⟨hΓA, hB⟩ := tmWf_presup hb
    let ⟨hΓ, hA⟩ := ctxWf_ext_inv hΓA
    ⟨hΓ, .piForm hΓ hA hB⟩
  | .piElim hf =>
    let ⟨hΓ, hPi⟩ := tmWf_presup hf
    let ⟨hA, hB⟩ := tyWf_pi_inv hPi
    ⟨.contExt hΓ hA, hB⟩
  | .sigmaIntro hB =>
    let hΓA := tyWf_presup hB
    let ⟨hΓ, hA⟩ := ctxWf_ext_inv hΓA
    let hSig1 := TyWf.typeTransfer hΓ hΓA (.sigmaForm hΓ hA hB) (.projection hΓ hA)
    ⟨.contExt hΓA hB, .typeTransfer hΓA (.contExt hΓA hB) hSig1 (.projection hΓA hB)⟩
  | .sigmaElim hC _ => ⟨tyWf_presup hC, hC⟩
  | .idIntro hA =>
    let hΓ := tyWf_presup hA
    let hΓA := CtxWf.contExt hΓ hA
    let hA1 := TyWf.typeTransfer hΓ hΓA hA (.projection hΓ hA)
    ⟨hΓA, .typeTransfer (.contExt hΓA hA1) hΓA (.idForm hΓ hA)
      (.evaluation hΓA hA1 (.variable hΓ hA))⟩
  | .idElim hC _ => ⟨tyWf_presup hC, hC⟩
  | .sumIntroLeft hΓ hA hB =>
    ⟨.contExt hΓ hA, .typeTransfer hΓ (.contExt hΓ hA) (.sumForm hΓ hA hB) (.projection hΓ hA)⟩
  | .sumIntroRight hΓ hA hB =>
    ⟨.contExt hΓ hB, .typeTransfer hΓ (.contExt hΓ hB) (.sumForm hΓ hA hB) (.projection hΓ hB)⟩
  | .sumElim hC _ _ => ⟨tyWf_presup hC, hC⟩
  | .zeroElim hC => ⟨tyWf_presup hC, hC⟩
  | .starIntro hΓ => ⟨hΓ, .oneForm hΓ⟩
  | .oneElim hC _ => ⟨tyWf_presup hC, hC⟩

/-- Well-formedness presupposition for context equality: `CtxEq Γ Δ` entails
`CtxWf Γ ∧ CtxWf Δ`. -/
theorem ctxEq_presup {Γ Δ : CtxExpr} : CtxEq Γ Δ → CtxWf Γ ∧ CtxWf Δ
  | .ctxRefl hΓ => ⟨hΓ, hΓ⟩
  | .ctxSymm h => let ⟨hΔ, hΓ⟩ := ctxEq_presup h; ⟨hΓ, hΔ⟩
  | .ctxTrans h₁ h₂ => ⟨(ctxEq_presup h₁).1, (ctxEq_presup h₂).2⟩
  | .extCong hΓΔ hAB =>
    let ⟨hΓ, hΔ⟩ := ctxEq_presup hΓΔ; let ⟨_, hA, hB⟩ := tyEq_presup hAB
    ⟨.contExt hΓ hA, .contExt hΔ (.tyConv hB hΓΔ)⟩

/-- Well-formedness presupposition for substitution equality: `SubEq Δ Γ σ τ` entails
`CtxWf Δ ∧ CtxWf Γ ∧ SubWf Δ Γ σ ∧ SubWf Δ Γ τ`. -/
theorem subEq_presup {Δ Γ : CtxExpr} {σ τ : SubExpr} :
    SubEq Δ Γ σ τ → CtxWf Δ ∧ CtxWf Γ ∧ SubWf Δ Γ σ ∧ SubWf Δ Γ τ
  | .subRefl hσ => let ⟨hΔ, hΓ⟩ := subWf_presup hσ; ⟨hΔ, hΓ, hσ, hσ⟩
  | .subSymm h => let ⟨hΔ, hΓ, hσ, hτ⟩ := subEq_presup h; ⟨hΔ, hΓ, hτ, hσ⟩
  | .subTrans h₁ h₂ =>
    let ⟨hΔ, hΓ, hσ, _⟩ := subEq_presup h₁; ⟨hΔ, hΓ, hσ, (subEq_presup h₂).2.2.2⟩
  | .subEqConv h hΔ' hΓ' =>
    let ⟨_, _, hσ, hτ⟩ := subEq_presup h
    ⟨(ctxEq_presup hΔ').2, (ctxEq_presup hΓ').2, .subConv hσ hΔ' hΓ', .subConv hτ hΔ' hΓ'⟩
  | .compCong hσ hτ =>
    let ⟨hΓ, hΔ, hσ₁, hσ₂⟩ := subEq_presup hσ
    let ⟨_, hΘ, hτ₁, hτ₂⟩ := subEq_presup hτ
    ⟨hΓ, hΘ, .substComp hΓ hΔ hΘ hσ₁ hτ₁, .substComp hΓ hΔ hΘ hσ₂ hτ₂⟩
  | .projCong hΓ hA =>
    let ⟨hΓ₁, hΓ₂⟩ := ctxEq_presup hΓ
    let ⟨_, hA₁, hA₂⟩ := tyEq_presup hA
    ⟨.contExt hΓ₁ hA₁, hΓ₁, .projection hΓ₁ hA₁,
      .subConv (.projection hΓ₂ (.tyConv hA₂ hΓ))
        (.extCong (.ctxSymm hΓ) (.tyEqConv (.tySymm hA) hΓ)) (.ctxSymm hΓ)⟩
  | .evalCong ha =>
    let ⟨hΓ, hA, ha₁, ha₂⟩ := tmEq_presup ha
    ⟨hΓ, .contExt hΓ hA, .evaluation hΓ hA ha₁, .evaluation hΓ hA ha₂⟩
  | .liftCong hA hσ =>
    let hΓ := tyWf_presup hA
    let ⟨hΔ, _, hσ₁, hσ₂⟩ := subEq_presup hσ
    let hExtΓ := CtxWf.contExt hΓ hA
    let hCtxEq := CtxEq.extCong (.ctxRefl hΔ) (.tySubstCong (.tyRefl hA) (.subSymm hσ))
    ⟨.contExt hΔ (.typeTransfer hΓ hΔ hA hσ₁), hExtΓ, .lifting hΓ hΔ hA hσ₁,
      .subConv (.lifting hΓ hΔ hA hσ₂) hCtxEq (.ctxRefl hExtΓ)⟩
  | .substAssoc hΓ hΔ hΘ hΛ hσ hτ hυ =>
    ⟨hΓ, hΛ, .substComp hΓ hΔ hΛ hσ (.substComp hΔ hΘ hΛ hτ hυ),
      .substComp hΓ hΘ hΛ (.substComp hΓ hΔ hΘ hσ hτ) hυ⟩
  | .substIdLeft hΓ hΔ hσ => ⟨hΓ, hΔ, .substComp hΓ hΔ hΔ hσ (.substId hΔ), hσ⟩
  | .substIdRight hΓ hΔ hσ => ⟨hΓ, hΔ, .substComp hΓ hΓ hΔ (.substId hΓ) hσ, hσ⟩
  | .sectionRule hΓ hA ha =>
    ⟨hΓ, hΓ, .substComp hΓ (.contExt hΓ hA) hΓ (.evaluation hΓ hA ha) (.projection hΓ hA),
      .substId hΓ⟩
  | .projectLift hΓ hΔ hA hσ =>
    let hAσ := TyWf.typeTransfer hΓ hΔ hA hσ
    let hExtΔ := CtxWf.contExt hΔ hAσ
    ⟨hExtΔ, hΓ,
      .substComp hExtΔ (.contExt hΓ hA) hΓ (.lifting hΓ hΔ hA hσ) (.projection hΓ hA),
      .substComp hExtΔ hΔ hΓ (.projection hΔ hAσ) hσ⟩
  | .evalLift hΓ hΔ hA ha hσ =>
    let hAσ := TyWf.typeTransfer hΓ hΔ hA hσ
    ⟨hΔ, .contExt hΓ hA,
      .substComp hΔ (.contExt hΔ hAσ) (.contExt hΓ hA)
        (.evaluation hΔ hAσ (.termTransfer hΓ hΔ hA ha hσ)) (.lifting hΓ hΔ hA hσ),
      .substComp hΔ hΓ (.contExt hΓ hA) hσ (.evaluation hΓ hA ha)⟩
  | .composeLift hΓ hΔ hΘ hA hσ hτ =>
    let hστ := SubWf.substComp hΘ hΔ hΓ hτ hσ
    let hAσ := TyWf.typeTransfer hΓ hΔ hA hσ
    let hExtΘ := CtxWf.contExt hΘ (.typeTransfer hΓ hΘ hA hστ)
    let hExtΓ := CtxWf.contExt hΓ hA
    let hComp := SubWf.substComp (.contExt hΘ (.typeTransfer hΔ hΘ hAσ hτ))
      (.contExt hΔ hAσ) hExtΓ (.lifting hΔ hΘ hAσ hτ) (.lifting hΓ hΔ hA hσ)
    let hCtxEq := CtxEq.extCong (.ctxRefl hΘ) (.tySymm (.typeTransferComp hΓ hΔ hΘ hA hσ hτ))
    ⟨hExtΘ, hExtΓ, .subConv hComp hCtxEq (.ctxRefl hExtΓ), .lifting hΓ hΘ hA hστ⟩
  | .diagonalLift hΓ hA =>
    let hΓA := CtxWf.contExt hΓ hA
    let hA1 := TyWf.typeTransfer hΓ hΓA hA (.projection hΓ hA)
    ⟨hΓA, hΓA, .substComp hΓA (.contExt hΓA hA1) hΓA
      (.evaluation hΓA hA1 (.variable hΓ hA)) (.lifting hΓ hΓA hA (.projection hΓ hA)),
      .substId hΓA⟩
  | .faceComp i j _ =>
    ⟨.deltaForm, .deltaForm,
      .substComp .deltaForm .deltaForm .deltaForm (.faceIntro i) (.faceIntro j),
      .substComp .deltaForm .deltaForm .deltaForm (.faceIntro _) (.faceIntro i.castSucc)⟩

/-- Well-formedness presupposition for type equality: `TyEq Γ A B` entails
`CtxWf Γ ∧ TyWf Γ A ∧ TyWf Γ B`. -/
theorem tyEq_presup {Γ : CtxExpr} {A B : TyExpr} :
    TyEq Γ A B → CtxWf Γ ∧ TyWf Γ A ∧ TyWf Γ B
  | .tyRefl hA => ⟨tyWf_presup hA, hA, hA⟩
  | .tySymm h => let ⟨hΓ, hA, hB⟩ := tyEq_presup h; ⟨hΓ, hB, hA⟩
  | .tyTrans h₁ h₂ => let ⟨hΓ, hA, _⟩ := tyEq_presup h₁; ⟨hΓ, hA, (tyEq_presup h₂).2.2⟩
  | .tyEqConv h hΓΔ =>
    let ⟨_, hA, hB⟩ := tyEq_presup h; ⟨(ctxEq_presup hΓΔ).2, .tyConv hA hΓΔ, .tyConv hB hΓΔ⟩
  | .tySubstCong hA hσ =>
    let ⟨hΓ, hA₁, hA₂⟩ := tyEq_presup hA; let ⟨hΔ, _, hσ₁, hσ₂⟩ := subEq_presup hσ
    ⟨hΔ, .typeTransfer hΓ hΔ hA₁ hσ₁, .typeTransfer hΓ hΔ hA₂ hσ₂⟩
  | .piCong hA hB =>
    let ⟨hΓ, hA₁, hA₂⟩ := tyEq_presup hA; let ⟨_, hB₁, hB₂⟩ := tyEq_presup hB
    ⟨hΓ, .piForm hΓ hA₁ hB₁, .piForm hΓ hA₂ (.tyConv hB₂ (.extCong (.ctxRefl hΓ) hA))⟩
  | .sigmaCong hA hB =>
    let ⟨hΓ, hA₁, hA₂⟩ := tyEq_presup hA; let ⟨_, hB₁, hB₂⟩ := tyEq_presup hB
    ⟨hΓ, .sigmaForm hΓ hA₁ hB₁, .sigmaForm hΓ hA₂ (.tyConv hB₂ (.extCong (.ctxRefl hΓ) hA))⟩
  | .idCong hA =>
    let ⟨hΓ, hA₁, hA₂⟩ := tyEq_presup hA
    let hΓA₁ := CtxWf.contExt hΓ hA₁
    let hCtxEq := CtxEq.extCong (.extCong (.ctxRefl hΓ) (.tySymm hA))
      (.tySubstCong (.tySymm hA) (.projCong (.ctxRefl hΓ) (.tySymm hA)))
    ⟨.contExt hΓA₁ (.typeTransfer hΓ hΓA₁ hA₁ (.projection hΓ hA₁)),
      .idForm hΓ hA₁, .tyConv (.idForm hΓ hA₂) hCtxEq⟩
  | .sumCong hA hB =>
    let ⟨hΓ, hA₁, hA₂⟩ := tyEq_presup hA; let ⟨_, hB₁, hB₂⟩ := tyEq_presup hB
    ⟨hΓ, .sumForm hΓ hA₁ hB₁, .sumForm hΓ hA₂ hB₂⟩
  | .typeTransferComp hΓ hΔ hΘ hA hσ hτ =>
    ⟨hΘ, .typeTransfer hΓ hΘ hA (.substComp hΘ hΔ hΓ hτ hσ),
      .typeTransfer hΔ hΘ (.typeTransfer hΓ hΔ hA hσ) hτ⟩
  | .typeTransferId hΓ hA => ⟨hΓ, .typeTransfer hΓ hΓ hA (.substId hΓ), hA⟩
  | .piSubst hΓ hΔ hA hB hσ =>
    ⟨hΔ, .typeTransfer hΓ hΔ (.piForm hΓ hA hB) hσ,
      .piForm hΔ (.typeTransfer hΓ hΔ hA hσ)
        (.typeTransfer (.contExt hΓ hA) (.contExt hΔ (.typeTransfer hΓ hΔ hA hσ)) hB
          (.lifting hΓ hΔ hA hσ))⟩

/-- Well-formedness presupposition for term equality: `TmEq Γ A t u` entails
`CtxWf Γ ∧ TyWf Γ A ∧ TmWf Γ A t ∧ TmWf Γ A u`. -/
theorem tmEq_presup {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr} :
    TmEq Γ A t u → CtxWf Γ ∧ TyWf Γ A ∧ TmWf Γ A t ∧ TmWf Γ A u
  | .tmRefl ht => let ⟨hΓ, hA⟩ := tmWf_presup ht; ⟨hΓ, hA, ht, ht⟩
  | .tmSymm h => let ⟨hΓ, hA, ht, hu⟩ := tmEq_presup h; ⟨hΓ, hA, hu, ht⟩
  | .tmTrans h₁ h₂ => let ⟨hΓ, hA, ht, _⟩ := tmEq_presup h₁; ⟨hΓ, hA, ht, (tmEq_presup h₂).2.2.2⟩
  | .tmEqConv h hΓΔ hAB =>
    let ⟨_, _, ht, hu⟩ := tmEq_presup h
    ⟨(ctxEq_presup hΓΔ).2, .tyConv (tyEq_presup hAB).2.2 hΓΔ,
      .tmConv ht hΓΔ hAB, .tmConv hu hΓΔ hAB⟩
  | .tmSubstCong ha hσ =>
    let ⟨hΓ, hA, ha₁, ha₂⟩ := tmEq_presup ha; let ⟨hΔ, _, hσ₁, hσ₂⟩ := subEq_presup hσ
    ⟨hΔ, .typeTransfer hΓ hΔ hA hσ₁, .termTransfer hΓ hΔ hA ha₁ hσ₁,
      .tmConv (.termTransfer hΓ hΔ hA ha₂ hσ₂) (.ctxRefl hΔ)
        (.tySubstCong (.tyRefl hA) (.subSymm hσ))⟩
  | .lamCong hb =>
    let ⟨hΓA, hB, hb₁, hb₂⟩ := tmEq_presup hb; let ⟨hΓ, hA⟩ := ctxWf_ext_inv hΓA
    ⟨hΓ, .piForm hΓ hA hB, .piIntro hb₁, .piIntro hb₂⟩
  | .appCong hf =>
    let ⟨hΓ, hPi, hf₁, hf₂⟩ := tmEq_presup hf; let ⟨hA, hB⟩ := tyWf_pi_inv hPi
    ⟨.contExt hΓ hA, hB, .piElim hf₁, .piElim hf₂⟩
  | .recSigmaCong hC hc =>
    let ⟨_, _, hc₁, hc₂⟩ := tmEq_presup hc
    ⟨tyWf_presup hC, hC, .sigmaElim hC hc₁, .sigmaElim hC hc₂⟩
  | .recIdCong hC hc =>
    let ⟨_, _, hc₁, hc₂⟩ := tmEq_presup hc; ⟨tyWf_presup hC, hC, .idElim hC hc₁, .idElim hC hc₂⟩
  | .recSumCong hC hc₀ hc₁ =>
    let ⟨_, _, hc₀₁, hc₀₂⟩ := tmEq_presup hc₀; let ⟨_, _, hc₁₁, hc₁₂⟩ := tmEq_presup hc₁
    ⟨tyWf_presup hC, hC, .sumElim hC hc₀₁ hc₁₁, .sumElim hC hc₀₂ hc₁₂⟩
  | .recOneCong hC hc =>
    let ⟨_, _, hc₁, hc₂⟩ := tmEq_presup hc; ⟨tyWf_presup hC, hC, .oneElim hC hc₁, .oneElim hC hc₂⟩
  | .termTransferComp hΓ hΔ hΘ hA ha hσ hτ =>
    let hAσ := TyWf.typeTransfer hΓ hΔ hA hσ
    ⟨hΘ, .typeTransfer hΔ hΘ hAσ hτ,
      .tmConv (.termTransfer hΓ hΘ hA ha (.substComp hΘ hΔ hΓ hτ hσ)) (.ctxRefl hΘ)
        (.typeTransferComp hΓ hΔ hΘ hA hσ hτ),
      .termTransfer hΔ hΘ hAσ (.termTransfer hΓ hΔ hA ha hσ) hτ⟩
  | .termTransferId hΓ hA ha =>
    ⟨hΓ, hA, .tmConv (.termTransfer hΓ hΓ hA ha (.substId hΓ)) (.ctxRefl hΓ)
      (.typeTransferId hΓ hA), ha⟩
  | .varEval hΓ hA ha =>
    let hΓA := CtxWf.contExt hΓ hA
    let hEval := SubWf.evaluation hΓ hA ha
    let hLHS := TmWf.termTransfer hΓA hΓ
      (.typeTransfer hΓ hΓA hA (.projection hΓ hA)) (.variable hΓ hA) hEval
    let hTyEq := TyEq.tyTrans
      (.tySymm (.typeTransferComp hΓ hΓA hΓ hA (.projection hΓ hA) hEval))
      (.tyTrans (.tySubstCong (.tyRefl hA) (.sectionRule hΓ hA ha)) (.typeTransferId hΓ hA))
    ⟨hΓ, hA, .tmConv hLHS (.ctxRefl hΓ) hTyEq, ha⟩
  | .variableLift hΓ hΔ hA hσ =>
    let hΓA := CtxWf.contExt hΓ hA
    let hAσ := TyWf.typeTransfer hΓ hΔ hA hσ
    let hΔAσ := CtxWf.contExt hΔ hAσ
    let hLift := SubWf.lifting hΓ hΔ hA hσ
    let hLHS := TmWf.termTransfer hΓA hΔAσ
      (.typeTransfer hΓ hΓA hA (.projection hΓ hA)) (.variable hΓ hA) hLift
    let hTyEq := TyEq.tyTrans
      (.tySymm (.typeTransferComp hΓ hΓA hΔAσ hA (.projection hΓ hA) hLift))
      (.tyTrans (.tySubstCong (.tyRefl hA) (.projectLift hΓ hΔ hA hσ))
        (.typeTransferComp hΓ hΔ hΔAσ hA hσ (.projection hΔ hAσ)))
    ⟨hΔAσ, .typeTransfer hΔ hΔAσ hAσ (.projection hΔ hAσ),
      .tmConv hLHS (.ctxRefl hΔAσ) hTyEq, .variable hΔ hAσ⟩
  | .piComp hb => let ⟨hΓA, hB⟩ := tmWf_presup hb; ⟨hΓA, hB, .piElim (.piIntro hb), hb⟩
  | .sigmaComp hC hc =>
    let hExt := tyWf_presup hC
    let ⟨hΓ, hSig⟩ := ctxWf_ext_inv hExt; let ⟨hA, hB⟩ := tyWf_sigma_inv hSig
    let hΓA := CtxWf.contExt hΓ hA; let hΓAB := CtxWf.contExt hΓA hB
    let hProj2 := SubWf.substComp hΓAB hΓA hΓ (.projection hΓA hB) (.projection hΓ hA)
    let hMid := CtxWf.contExt hΓAB (.typeTransfer hΓ hΓAB hSig hProj2)
    let hLift := SubWf.lifting hΓ hΓAB hSig hProj2
    let hSig11 := TyWf.typeTransfer hΓA hΓAB
      (.typeTransfer hΓ hΓA hSig (.projection hΓ hA)) (.projection hΓA hB)
    let hCtxEq := CtxEq.extCong (.ctxRefl hΓAB)
      (.tySymm (.typeTransferComp hΓ hΓA hΓAB hSig (.projection hΓ hA) (.projection hΓA hB)))
    let hEval' := SubWf.subConv (.evaluation hΓAB hSig11 (.sigmaIntro hB)) (.ctxRefl hΓAB) hCtxEq
    ⟨hΓAB, (tmWf_presup hc).2, .termTransfer hMid hΓAB (.typeTransfer hExt hMid hC hLift)
      (.termTransfer hExt hMid hC (.sigmaElim hC hc) hLift) hEval', hc⟩
  | .idComp hC hc =>
    let hExt := tyWf_presup hC
    let ⟨hΓAA, _⟩ := ctxWf_ext_inv hExt; let ⟨hΓA, _⟩ := ctxWf_ext_inv hΓAA
    let ⟨hΓ, hA⟩ := ctxWf_ext_inv hΓA
    let hvEval := SubWf.evaluation hΓA (TyWf.typeTransfer hΓ hΓA hA (.projection hΓ hA))
      (.variable hΓ hA)
    let hIdSubst := TyWf.typeTransfer hΓAA hΓA (TyWf.idForm hΓ hA) hvEval
    let hMid := CtxWf.contExt hΓA hIdSubst
    let hLift := SubWf.lifting hΓAA hΓA (.idForm hΓ hA) hvEval
    ⟨hΓA, (tmWf_presup hc).2, .termTransfer hMid hΓA (.typeTransfer hExt hMid hC hLift)
      (.termTransfer hExt hMid hC (.idElim hC hc) hLift)
      (.evaluation hΓA hIdSubst (.idIntro hA)), hc⟩
  | .sumCompLeft hC hc₀ hc₁ =>
    let hExt := tyWf_presup hC
    let ⟨hΓ, hSum⟩ := ctxWf_ext_inv hExt; let ⟨hA, hB⟩ := tyWf_sum_inv hSum
    let hΓA := CtxWf.contExt hΓ hA
    let hSum1 := TyWf.typeTransfer hΓ hΓA hSum (.projection hΓ hA)
    let hMid := CtxWf.contExt hΓA hSum1; let hLift := SubWf.lifting hΓ hΓA hSum (.projection hΓ hA)
    ⟨hΓA, (tmWf_presup hc₀).2, .termTransfer hMid hΓA (.typeTransfer hExt hMid hC hLift)
      (.termTransfer hExt hMid hC (.sumElim hC hc₀ hc₁) hLift)
      (.evaluation hΓA hSum1 (.sumIntroLeft hΓ hA hB)), hc₀⟩
  | .sumCompRight hC hc₀ hc₁ =>
    let hExt := tyWf_presup hC
    let ⟨hΓ, hSum⟩ := ctxWf_ext_inv hExt; let ⟨hA, hB⟩ := tyWf_sum_inv hSum
    let hΓB := CtxWf.contExt hΓ hB
    let hSum1 := TyWf.typeTransfer hΓ hΓB hSum (.projection hΓ hB)
    let hMid := CtxWf.contExt hΓB hSum1; let hLift := SubWf.lifting hΓ hΓB hSum (.projection hΓ hB)
    ⟨hΓB, (tmWf_presup hc₁).2, .termTransfer hMid hΓB (.typeTransfer hExt hMid hC hLift)
      (.termTransfer hExt hMid hC (.sumElim hC hc₀ hc₁) hLift)
      (.evaluation hΓB hSum1 (.sumIntroRight hΓ hA hB)), hc₁⟩

end

/-- Bundled well-formedness presupposition theorem across all seven nontrivial judgement
relations (`SubWf`, `TyWf`, `TmWf`, `CtxEq`, `SubEq`, `TyEq`, `TmEq`). -/
theorem wf_presuppositions :
    (∀ {Δ Γ : CtxExpr} {σ : SubExpr}, SubWf Δ Γ σ → CtxWf Δ ∧ CtxWf Γ) ∧
    (∀ {Γ : CtxExpr} {A : TyExpr}, TyWf Γ A → CtxWf Γ) ∧
    (∀ {Γ : CtxExpr} {A : TyExpr} {t : TmExpr}, TmWf Γ A t → CtxWf Γ ∧ TyWf Γ A) ∧
    (∀ {Γ Δ : CtxExpr}, CtxEq Γ Δ → CtxWf Γ ∧ CtxWf Δ) ∧
    (∀ {Δ Γ : CtxExpr} {σ τ : SubExpr},
      SubEq Δ Γ σ τ → CtxWf Δ ∧ CtxWf Γ ∧ SubWf Δ Γ σ ∧ SubWf Δ Γ τ) ∧
    (∀ {Γ : CtxExpr} {A B : TyExpr}, TyEq Γ A B → CtxWf Γ ∧ TyWf Γ A ∧ TyWf Γ B) ∧
    (∀ {Γ : CtxExpr} {A : TyExpr} {t u : TmExpr},
      TmEq Γ A t u → CtxWf Γ ∧ TyWf Γ A ∧ TmWf Γ A t ∧ TmWf Γ A u) :=
  ⟨fun h ↦ subWf_presup h, fun h ↦ tyWf_presup h, fun h ↦ tmWf_presup h,
   fun h ↦ ctxEq_presup h, fun h ↦ subEq_presup h, fun h ↦ tyEq_presup h,
   fun h ↦ tmEq_presup h⟩

/-- Concrete simplicial face identity witness $d_2^1 \circ d_0^0 \equiv d_0^1 \circ d_1^0$
as a substitution equality $\Delta_0 \to \Delta_2$. -/
theorem simplicial_face_identity_delta0_delta2 :
    SubEq (.delta 0) (.delta 2) (.comp (.face 1 2) (.face 0 0)) (.comp (.face 1 0) (.face 0 1)) :=
  .faceComp (n := 0) 0 2 (by decide)

/-- Concrete type formation witness $\Delta_2 \vdash \Pi_1 1\ \mathtt{type}$. -/
theorem delta2_pi_one_one_wf : TyWf (.delta 2) (.pi .one .one) :=
  .piForm .deltaForm (.oneForm .deltaForm) (.oneForm (.contExt .deltaForm (.oneForm .deltaForm)))

/-- Concrete $\beta$-computation witness
$\Delta_2.1 \vdash \mathrm{apply}(\lambda *) \equiv * : 1$. -/
theorem delta2_app_lam_star_eq :
    TmEq (.ext (.delta 2) .one) .one
      (.app (.delta 2) .one .one (.lam (.delta 2) .one .one (.star (.ext (.delta 2) .one))))
      (.star (.ext (.delta 2) .one)) :=
  .piComp (.starIntro (.contExt .deltaForm (.oneForm .deltaForm)))

/-- Concrete variable-evaluation witness $\Delta_0 \vdash v[*\uparrow] \equiv * : 1$. -/
theorem delta0_var_eval_star_eq :
    TmEq (.delta 0) .one
      (.subst (.ext (.delta 0) .one) (.delta 0) (.subst .one (.proj (.delta 0) .one))
        (.var (.delta 0) .one) (.eval (.delta 0) .one (.star (.delta 0))))
      (.star (.delta 0)) :=
  .varEval .deltaForm (.oneForm .deltaForm) (.starIntro .deltaForm)

/-- Concrete section witness
$\downarrow \circ (*\uparrow) \equiv \mathrm{id}_{\Delta_0} : \Delta_0 \to \Delta_0$. -/
theorem delta0_section_star_eq :
    SubEq (.delta 0) (.delta 0)
      (.comp (.proj (.delta 0) .one) (.eval (.delta 0) .one (.star (.delta 0))))
      (.id (.delta 0)) :=
  .sectionRule .deltaForm (.oneForm .deltaForm) (.starIntro .deltaForm)

/-- Concrete identity-type formation witness
$\Delta_1.1.1[\downarrow] \vdash \mathrm{Id}_1\ \mathtt{type}$. -/
theorem delta1_id_one_wf :
    TyWf (.ext (.ext (.delta 1) .one) (.subst .one (.proj (.delta 1) .one))) (.idTy .one) :=
  .idForm .deltaForm (.oneForm .deltaForm)

/-- Concrete empty-type elimination witness
$\Delta_0.0 \vdash \mathrm{rec}_0 : 1$. -/
theorem delta0_zero_elim_one_wf :
    TmWf (.ext (.delta 0) .zero) .one (.recZero (.delta 0) .one) :=
  .zeroElim (.oneForm (.contExt .deltaForm (.zeroForm .deltaForm)))

/-- Section 3.3.1 / Appendix Part 2 Example (part 1, lines 904–905 and 1497–1498):
from `Γ context`, `Γ ⊢ A type`, and `Γ ⊢ C type`, derive `Γ.C ⊢ A[↓] type`. -/
theorem reading_subst_example_part1 {Γ : CtxExpr} {A C : TyExpr}
    (hΓ : CtxWf Γ) (hA : TyWf Γ A) (hC : TyWf Γ C) :
    TyWf (.ext Γ C) (.subst A (.proj Γ C)) :=
  .typeTransfer hΓ (.contExt hΓ hC) hA (.projection hΓ hC)

/-- Section 3.3.1 / Appendix Part 2 Example (part 2, lines 908–909 and 1501–1502):
from `Γ context`, `Γ ⊢ A type`, `Γ ⊢ C type`, `Γ.A ⊢ B type`, `Γ.C ⊢ D type`, and
`Γ.C ⊢ a : A[↓]`, derive `Γ.C.D ⊢ B[↓.A][a↑][↓] type`. -/
theorem reading_subst_example_part2 {Γ : CtxExpr} {A B C D : TyExpr} {a : TmExpr}
    (hΓ : CtxWf Γ) (hA : TyWf Γ A) (hC : TyWf Γ C)
    (hB : TyWf (.ext Γ A) B) (hD : TyWf (.ext Γ C) D)
    (ha : TmWf (.ext Γ C) (.subst A (.proj Γ C)) a) :
    TyWf (.ext (.ext Γ C) D)
      (.subst (.subst (.subst B (.lift Γ (.ext Γ C) A (.proj Γ C)))
        (.eval (.ext Γ C) (.subst A (.proj Γ C)) a)) (.proj (.ext Γ C) D)) :=
  let hΓC := CtxWf.contExt hΓ hC
  let hAproj := reading_subst_example_part1 hΓ hA hC
  let hB₁ := TyWf.typeTransfer (.contExt hΓ hA) (.contExt hΓC hAproj) hB
    (.lifting hΓ hΓC hA (.projection hΓ hC))
  let hB₂ := TyWf.typeTransfer (.contExt hΓC hAproj) hΓC hB₁
    (.evaluation hΓC hAproj ha)
  .typeTransfer hΓC (.contExt hΓC hD) hB₂ (.projection hΓC hD)

end Papers.arxiv_1406_6268.TypeTheory
