module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Popescu, "Depth and Stanley Depth of
   the Canonical Form of a factor of monomial ideals", arXiv:1402.5826,
   https://arxiv.org/abs/1402.5826. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_5826.PolynomialTower

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Constancy of Graded Depth on Extended Polynomial-Tower Factors

For monotone towers `I₀ ≤ … ≤ Iₑ` and `U₀ ≤ … ≤ Uₑ` of homogeneous ideals in `R = MvPolynomial τ K`
and homogeneous ideals `V ≤ J` in `S = MvPolynomial (Option τ) K` with `Uᵢ ≤ Iᵢ` (`i ≤ e`),
`Iₑ S ≤ J`, and `Uₑ S ≤ V`, the graded depth of
`polyTowerExtIdeal e k I J / polyTowerExtIdeal e k U V` is constant for all `k > e`.

## Main declarations

- `Papers.arxiv_1402_5826.mvPolyGradedDepth_polyTowerExtIdeal_eq`: invariance of graded depth of
  `polyTowerExtIdeal e k I J / polyTowerExtIdeal e k U V` for all `k, l > e`.
- `Papers.arxiv_1402_5826.exists_mvPolyGradedDepth_polyTowerExtIdeal_const`: existence of a
  uniform graded depth value for all `k > e`.

## Source correspondence

Cites `main.tex` (`arXiv:1402.5826`), Lemma 2 (lines 236–270).
-/

public section
namespace Papers.arxiv_1402_5826
open CategoryTheory MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
universe u v w

private noncomputable abbrev renameHom {K : Type u} {τ : Type v} [CommSemiring K] :
    MvPolynomial τ K →+* MvPolynomial (Option τ) K := (rename (some : τ → Option τ)).toRingHom
private noncomputable abbrev mapSome {K : Type u} {τ : Type v} [CommSemiring K]
    (A : Ideal (MvPolynomial τ K)) : Ideal (MvPolynomial (Option τ) K) := Ideal.map renameHom A
private lemma mapSome_mem {K : Type u} {τ : Type v} [CommSemiring K]
    {A : Ideal (MvPolynomial τ K)} {x : MvPolynomial τ K} (hx : x ∈ A) :
    rename (some : τ → Option τ) x ∈ mapSome A := Ideal.mem_map_of_mem renameHom hx
private noncomputable abbrev sp1 {A : Type*} [CommSemiring A] (x : A) : Ideal A := Ideal.span {x}
private lemma sp1_mem {A : Type*} [CommSemiring A] (x : A) : x ∈ sp1 x := Ideal.subset_span rfl
private abbrev MonoT {A : Type*} [CommRing A] (e : ℕ) (I : ℕ → Ideal A) : Prop :=
  ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j
private abbrev HomogT {K : Type u} {σ : Type v} [CommRing K] (e : ℕ)
    (I : ℕ → Ideal (MvPolynomial σ K)) : Prop :=
  ∀ i ≤ e, (I i).IsHomogeneous (homogeneousSubmodule σ K)

section InternalProofs
local notation "𝔪[" K ", " σ "]" => coordVarIdeal K (Set.univ : Set σ)
local notation "MF[" K ", " σ "]" => MonomialFactor K σ
local notation "MFS[" K ", " τ "]" => MonomialFactor K (Option τ)
local notation "gd[" K ", " σ "]" => mvPolyGradedDepth K σ
local notation "gdS[" K ", " τ "]" => mvPolyGradedDepth K (Option τ)
local notation "Xₙ[" τ "]" => X (none : Option τ)
local notation "ιᵣ[" τ "]" => rename (some : τ → Option τ)
local notation "R[" K ", " τ "]" => MvPolynomial τ K
local notation "S[" K ", " τ "]" => MvPolynomial (Option τ) K
local notation "T[" e ", " k ", " I ", " J "]" => polyTowerExtIdeal e k I J
local notation "P[" e ", " I "]" => polyTowerIdeal e I
local notation "qm" => Submodule.Quotient.mk
local notation "IsHom[" σ ", " K "]" => Ideal.IsHomogeneous (homogeneousSubmodule σ K)
local notation "pc" => polyCoeff
local notation "supL" => Submodule.mem_sup_left
local notation "supR" => Submodule.mem_sup_right
local notation "supMp" => Submodule.mem_sup.mp
local notation "qInd" => Submodule.Quotient.induction_on
local notation "MC" => ModuleCat.of
local notation "iMM" => Ideal.mul_mem_mul
local notation "iPow" => Ideal.pow_le_pow_right
local notation "iMap" => Ideal.map_mono
private noncomputable abbrev hcM {K : Type u} {σ : Type v} [CommRing K] {I : Ideal R[K, σ]}
    (hI : IsHom[σ, K] I) {x : R[K, σ]} (hx : x ∈ I) (d : ℕ) :=
  homogeneousComponent_mem_of_mem hI hx d
private noncomputable abbrev xP {K : Type u} {τ : Type v} [CommRing K] (e k : ℕ)
    (I : ℕ → Ideal R[K, τ]) {J : Ideal S[K, τ]} {x : S[K, τ]} (hx : x ∈ J) :=
  X_none_pow_mul_mem_polyTowerExtIdeal e k I hx
/-! ### 1. Exact sequences of `MonomialFactor`s, `QuotSMulTop`, and depth-zero criteria -/
section FactorPlumbing
variable {K : Type u} {σ τ : Type v}
private lemma mem_sp1_mul {A : Type*} [CommRing A] {x p : A} {I : Ideal A} (h : p ∈ sp1 x * I) :
    ∃ r ∈ I, x * r = p := Ideal.mem_span_singleton_mul.mp h
private lemma pc_X_mul [CommRing K] (m : ℕ) (p : S[K, τ]) : pc (m + 1) (Xₙ[τ] * p) = pc m p := by
  rw [← pow_one (Xₙ[τ] : S[K, τ]), polyCoeff_X_none_pow_mul, ite_eq_right (by omega)]; simp
private lemma pc_Xp_mul [CommRing K] (k m : ℕ) (p : S[K, τ]) :
    pc (m + k) (Xₙ[τ] ^ k * p) = pc m p := by
  rw [polyCoeff_X_none_pow_mul, ite_eq_right (by omega), Nat.add_sub_cancel]
private lemma pc_Xp_mul_lt [CommRing K] {k m : ℕ} (h : m < k) (p : S[K, τ]) :
    pc m (Xₙ[τ] ^ k * p) = 0 := by rw [polyCoeff_X_none_pow_mul, ite_eq_left h]
private lemma mem_pt [CommRing K] {e : ℕ} {I : ℕ → Ideal R[K, τ]} (h : MonoT e I)
    {p : S[K, τ]} (hp : p ∈ P[e, I]) (m : ℕ) : pc m p ∈ I (min m e) :=
  (mem_polyTowerIdeal_iff h).mp hp m
private lemma pc_mem_of_ext [CommRing K] {e k i : ℕ} {U : ℕ → Ideal R[K, τ]} {V : Ideal S[K, τ]}
    (hU : MonoT e U) (hik : i < k) {w : S[K, τ]} (hw : w ∈ T[e, k, U, V]) :
    pc i w ∈ U (min i e) := by
  rw [polyTowerExtIdeal_def] at hw; rcases supMp hw with ⟨p, hp, _, hz, rfl⟩
  obtain ⟨_, _, rfl⟩ := mem_sp1_mul hz; rw [polyCoeff_add, pc_Xp_mul_lt hik, add_zero]
  exact mem_pt hU hp i
private lemma mf_mk_zero {A : Type*} [CommRing A] {T W : Ideal A} (t : T) :
    (qm t : T ⧸ Submodule.comap T.subtype W) = 0 ↔ t.1 ∈ W := Submodule.Quotient.mk_eq_zero _
private lemma mf_mk_eq {A : Type*} [CommRing A] {T W : Ideal A} (t₁ t₂ : T) :
    (qm t₁ : T ⧸ Submodule.comap T.subtype W) = qm t₂ ↔ t₁.1 - t₂.1 ∈ W :=
  (Submodule.Quotient.eq _).trans Submodule.mem_comap
private noncomputable def mfInl [CommRing K] {W J : Ideal R[K, σ]} (hWJ : W ≤ J)
    (V : Ideal R[K, σ]) : MF[K, σ] W V →ₗ[R[K, σ]] MF[K, σ] J V :=
  Submodule.liftQ _ ((Submodule.mkQ _).comp (Submodule.inclusion hWJ)) fun _ hw ↦ by
    simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using Submodule.mem_comap.mp hw
private lemma mfInl_inj [CommRing K] {W J : Ideal R[K, σ]} (hWJ : W ≤ J) (V : Ideal R[K, σ]) :
    Function.Injective (mfInl hWJ V) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq; induction q using qInd with | H w =>
  change qm ⟨w.1, hWJ w.2⟩ = (0 : MF[K, σ] J V) at hq
  rw [mf_mk_zero] at hq; rwa [Submodule.mem_bot, mf_mk_zero]
private noncomputable def mfSnd [CommRing K] (J : Ideal R[K, σ]) {V W : Ideal R[K, σ]}
    (hVW : V ≤ W) : MF[K, σ] J V →ₗ[R[K, σ]] MF[K, σ] J W :=
  Submodule.factor (Submodule.comap_mono hVW)
private lemma mfSnd_surj [CommRing K] (J : Ideal R[K, σ]) {V W : Ideal R[K, σ]}
    (hVW : V ≤ W) : Function.Surjective (mfSnd J hVW) :=
  Submodule.factor_surjective (Submodule.comap_mono hVW)
private lemma exact_mfInl_mfSnd [CommRing K] {V W J : Ideal R[K, σ]} (hVW : V ≤ W)
    (hWJ : W ≤ J) : Function.Exact (mfInl hWJ V) (mfSnd J hVW) := by
  rw [LinearMap.exact_iff]; ext q; induction q using qInd with | H j =>
  change qm j = (0 : MF[K, σ] J W) ↔ qm j ∈ LinearMap.range (mfInl hWJ V)
  rw [mf_mk_zero, LinearMap.mem_range]; refine ⟨fun hjW ↦ ⟨qm ⟨j.1, hjW⟩, rfl⟩, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
  induction q₀ using qInd with | H w =>
  change qm ⟨w.1, hWJ w.2⟩ = qm j at hq₀; rw [mf_mk_eq] at hq₀
  simpa [sub_sub_cancel] using W.sub_mem w.2 (hVW hq₀)
private noncomputable def mfSupEquiv [CommRing K] {L U W T : Ideal R[K, σ]} (hT : L ⊔ W = T)
    (hinf : L ⊓ W = U) : MF[K, σ] L U ≃ₗ[R[K, σ]] MF[K, σ] T W := by
  subst hT hinf; have hLT : L ≤ L ⊔ W := le_sup_left
  let φ : MF[K, σ] L (L ⊓ W) →ₗ[R[K, σ]] MF[K, σ] (L ⊔ W) W :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp (Submodule.inclusion hLT)) fun _ hx ↦ by
      simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using (Submodule.mem_comap.mp hx).2
  refine LinearEquiv.ofBijective φ ⟨?_, fun q ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq; induction q using qInd with | H x =>
    change qm ⟨x.1, hLT x.2⟩ = (0 : MF[K, σ] (L ⊔ W) W) at hq; rw [mf_mk_zero] at hq
    rw [Submodule.mem_bot, mf_mk_zero]; exact ⟨x.2, hq⟩
  · induction q using qInd with | H t =>
    rcases supMp t.2 with ⟨l, hl, w, hw, hlw⟩; refine ⟨qm ⟨l, hl⟩, ?_⟩
    change qm ⟨l, hLT hl⟩ = qm t; rw [mf_mk_eq]; change l - t.1 ∈ W; rw [← hlw]
    simpa using W.neg_mem hw
private noncomputable def quotSMulTopMFEquiv [CommRing K] (r : R[K, σ]) (T W : Ideal R[K, σ]) :
    QuotSMulTop r (MF[K, σ] T W) ≃ₗ[R[K, σ]] MF[K, σ] T (W ⊔ sp1 r * T) := by
  let g := mfSnd T (le_sup_left : W ≤ W ⊔ sp1 r * T)
  have hker : r • (⊤ : Submodule R[K, σ] (MF[K, σ] T W)) = LinearMap.ker g := by
    refine le_antisymm ?_ fun q hq ↦ ?_
    · rintro _ ⟨q, -, rfl⟩; induction q using qInd with | H t =>
      change r • qm t ∈ g.ker
      rw [← Submodule.Quotient.mk_smul, LinearMap.mem_ker]
      change qm ⟨r * t.1, T.mul_mem_left r t.2⟩ = (0 : MF[K, σ] T (W ⊔ sp1 r * T))
      rw [mf_mk_zero]; exact supR (iMM (sp1_mem r) t.2)
    · induction q using qInd with | H t =>
      change qm t = (0 : MF[K, σ] T (W ⊔ sp1 r * T)) at hq; rw [mf_mk_zero] at hq
      rcases supMp hq with ⟨w, hw, z, hz, hwz⟩; obtain ⟨t', ht', rfl⟩ := mem_sp1_mul hz
      have hmk : (qm t : MF[K, σ] T W) = r • qm ⟨t', ht'⟩ := by
        rw [← Submodule.Quotient.mk_smul, mf_mk_eq]; change t.1 - r * t' ∈ W; rw [← hwz]; simpa
      rw [hmk]; exact Submodule.smul_mem_pointwise_smul _ r ⊤ trivial
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (LinearMap.quotKerEquivOfSurjective g (mfSnd_surj _ _))
private lemma isSMulRegular_mf_iff [CommRing K] {T W : Ideal R[K, σ]} {r : R[K, σ]} :
    IsSMulRegular (MF[K, σ] T W) r ↔ ∀ x ∈ T, r * x ∈ W → x ∈ W := by
  refine ⟨fun hreg x hxT hrxW ↦ ?_, fun h q₁ q₂ hq ↦ ?_⟩
  · have h0 : r • (qm ⟨x, hxT⟩ : MF[K, σ] T W) = r • 0 := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, mf_mk_zero]; exact hrxW
    simpa [mf_mk_zero] using hreg h0
  · dsimp only at hq; rw [← sub_eq_zero]
    obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (q₁ - q₂); rw [← hp]
    have h0 : r • (qm p : MF[K, σ] T W) = 0 := by rw [hp, smul_sub, hq, sub_self]
    rw [← Submodule.Quotient.mk_smul, mf_mk_zero] at h0; rw [mf_mk_zero]; exact h p.1 p.2 h0
private lemma mem_torsion_mf_iff [CommRing K] {𝔪 I U : Ideal R[K, σ]} {r : I} :
    (qm r : MF[K, σ] I U) ∈ Submodule.torsionBySet R[K, σ] (MF[K, σ] I U) 𝔪 ↔
      ∀ a ∈ 𝔪, a * r.1 ∈ U := by
  rw [Submodule.mem_torsionBySet_iff]; refine ⟨fun h a ha ↦ ?_, fun h ⟨a, ha⟩ ↦ ?_⟩
  · have hsmul := h ⟨a, ha⟩; change a • (qm r : MF[K, σ] I U) = 0 at hsmul
    rwa [← Submodule.Quotient.mk_smul, mf_mk_zero] at hsmul
  · change a • (qm r : MF[K, σ] I U) = 0; rw [← Submodule.Quotient.mk_smul, mf_mk_zero]
    exact h a ha
private lemma gdepth_sup_span_mul_add_one [CommRing K] {T W : Ideal R[K, σ]} {r : R[K, σ]}
    (hr : r ∈ 𝔪[K, σ]) (hreg : IsSMulRegular (MF[K, σ] T W) r) :
    gd[K, σ] (MF[K, σ] T (W ⊔ sp1 r * T)) + 1 = gd[K, σ] (MF[K, σ] T W) := by
  rw [mvPolyGradedDepth_def, mvPolyGradedDepth_def,
    ← Ideal.depth_quotSMulTop_succ_eq_depth 𝔪[K, σ] (MC _ (MF[K, σ] T W)) hr hreg,
    Ideal.depth_eq_of_linearEquiv 𝔪[K, σ] (quotSMulTopMFEquiv r T W)]
private lemma gd_snd_eq_inf [CommRing K] {M₁ M₂ M₃ : Type (max u v)} [AddCommGroup M₁]
    [Module S[K, τ] M₁] [AddCommGroup M₂] [Module S[K, τ] M₂] [AddCommGroup M₃]
    [Module S[K, τ] M₃] {ι : M₁ →ₗ[S[K, τ]] M₂} {π : M₂ →ₗ[S[K, τ]] M₃}
    (hι : Function.Injective ι) (hex : Function.Exact ι π) (hπ : Function.Surjective π)
    (hne : gdS[K, τ] M₁ ≠ gdS[K, τ] M₃ + 1) :
    gdS[K, τ] M₂ = gdS[K, τ] M₁ ⊓ gdS[K, τ] M₃ :=
  Ideal.depth_snd_eq_inf_of_ne_add_one_of_exact 𝔪[K, Option τ] ι π hex hι hπ hne
private lemma mem_map_some_iff [CommRing K] {A : Ideal R[K, τ]} {p : S[K, τ]} :
    p ∈ mapSome A ↔ ∀ m : ℕ, pc m p ∈ A := by
  have heq : P[0, fun _ ↦ A] = mapSome A := by simp [polyTowerIdeal_def]; rfl
  rw [← heq, mem_polyTowerIdeal_iff (fun _ _ ↦ le_rfl)]
private lemma map_𝔪_le [CommRing K] : mapSome 𝔪[K, τ] ≤ 𝔪[K, Option τ] := by
  rw [mapSome, Ideal.map_le_iff_le_comap, coordVarIdeal_def K (Set.univ : Set τ), Ideal.span_le]
  rintro _ ⟨y, -, rfl⟩; change ιᵣ[τ] (X y) ∈ 𝔪[K, Option τ]; rw [rename_X, coordVarIdeal_def]
  exact Ideal.subset_span ⟨some y, Set.mem_univ _, rfl⟩
private lemma X_none_mem_𝔪 [CommRing K] : (Xₙ[τ] : S[K, τ]) ∈ 𝔪[K, Option τ] := by
  rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨none, Set.mem_univ _, rfl⟩
private lemma rad_map_pow_sup_X_none [CommRing K] {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    (mapSome 𝔪[K, τ] ^ s ⊔ sp1 (Xₙ[τ] ^ m)).radical = 𝔪[K, Option τ].radical := by
  refine le_antisymm
    (Ideal.radical_mono (sup_le ((Ideal.pow_le_self (by omega)).trans map_𝔪_le) ?_))
    (Ideal.radical_le_radical_iff.mpr ?_)
  · rw [sp1, Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_of_mem _ X_none_mem_𝔪 m (by omega)
  · rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨o, -, rfl⟩; cases o with
    | some y =>
      have hy : (X y : R[K, τ]) ∈ 𝔪[K, τ] := by
        rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨y, Set.mem_univ _, rfl⟩
      refine ⟨s, supL ?_⟩
      rw [← rename_X (f := (some : τ → Option τ))]; exact Ideal.pow_mem_pow (mapSome_mem hy) s
    | none => exact ⟨m, supR (sp1_mem _)⟩
private lemma depth_zero_of_ann [Field K] [Finite τ] {T W : Ideal S[K, τ]} {w : S[K, τ]}
    (hwT : w ∈ T) (hwW : w ∉ W) {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hR : ∀ a ∈ mapSome 𝔪[K, τ] ^ s, a * w ∈ W) (hX : Xₙ[τ] ^ m * w ∈ W) :
    gdS[K, τ] (MFS[K, τ] T W) = 0 := by
  let A : Ideal S[K, τ] := mapSome 𝔪[K, τ] ^ s ⊔ sp1 (Xₙ[τ] ^ m)
  rw [mvPolyGradedDepth_def, ← Ideal.depth_eq_of_radical_eq (rad_map_pow_sup_X_none hs hm),
    Ideal.depth_eq_zero_iff_torsionBySet_ne_bot]
  intro hbot; have hx : (qm ⟨w, hwT⟩ : MFS[K, τ] T W) ∈ Submodule.torsionBySet S[K, τ] _ A := by
    rw [mem_torsion_mf_iff]; intro a ha; rcases supMp ha with ⟨b, hb, c, hc, rfl⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [add_mul, show Xₙ[τ] ^ m * q * w = q * (Xₙ[τ] ^ m * w) by ring]
    exact W.add_mem (hR b hb) (W.mul_mem_left q hX)
  rw [hbot, Submodule.mem_bot, mf_mk_zero] at hx; exact hwW hx
private lemma not_le_assPrime_of_one_le_depth {A M : Type w} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] {𝔪 P : Ideal A} (h1 : 1 ≤ 𝔪.depth (MC A M))
    (hP : P ∈ associatedPrimes A M) : ¬ 𝔪 ≤ P := fun hle ↦ by
  obtain ⟨hp, x, rfl⟩ := isAssociatedPrime_iff.mp hP
  have hbot := (Ideal.one_le_depth_iff_torsionBySet_eq_bot 𝔪 (MC A M)).mp h1
  refine (fun h0 ↦ hp.ne_top (by simp [h0])) ((Submodule.eq_bot_iff _).mp hbot x ?_)
  rw [Submodule.mem_torsionBySet_iff]
  exact fun ⟨a, ha⟩ ↦ (Submodule.mem_bot A).mp (Submodule.mem_colon_singleton.mp (hle ha))
end FactorPlumbing

/-! ### 2. Homogeneous torsion-lift ideals over `MvPolynomial σ K` -/
section TorsionLift
variable {K : Type u} {σ : Type v}
private def tLift {A : Type*} [CommRing A] (𝔪 I U : Ideal A) : Ideal A where
  carrier := { r : A | r ∈ I ∧ ∃ s : ℕ, 1 ≤ s ∧ ∀ a ∈ 𝔪 ^ s, a * r ∈ U }
  zero_mem' := ⟨I.zero_mem, 1, le_rfl, fun _ _ ↦ by rw [mul_zero]; exact U.zero_mem⟩
  add_mem' {r₁ r₂} hr₁ hr₂ := by
    rcases hr₁ with ⟨hI₁, s₁, _, hU₁⟩; rcases hr₂ with ⟨hI₂, s₂, _, hU₂⟩
    refine ⟨I.add_mem hI₁ hI₂, s₁ + s₂, by omega, fun a ha ↦ ?_⟩; rw [mul_add]
    exact U.add_mem (hU₁ a (iPow (by omega) ha)) (hU₂ a (iPow (by omega) ha))
  smul_mem' c {r} hr := by
    rcases hr with ⟨hI, s, hs, hU⟩; refine ⟨I.mul_mem_left c hI, s, hs, fun a ha ↦ ?_⟩
    change a * (c * r) ∈ U; rw [mul_left_comm]; exact U.mul_mem_left c (hU a ha)
private lemma le_tLift {A : Type*} [CommRing A] {𝔪 I U : Ideal A} (hUI : U ≤ I) :
    U ≤ tLift 𝔪 I U := fun _ hu ↦ ⟨hUI hu, 1, le_rfl, fun a _ ↦ U.mul_mem_left a hu⟩
private lemma tLift_le {A : Type*} [CommRing A] (𝔪 I U : Ideal A) : tLift 𝔪 I U ≤ I := fun _ h ↦ h.1
private lemma tLift_mono {A : Type*} [CommRing A] {𝔪 I₁ I₂ U₁ U₂ : Ideal A} (hI : I₁ ≤ I₂)
    (hU : U₁ ≤ U₂) : tLift 𝔪 I₁ U₁ ≤ tLift 𝔪 I₂ U₂ :=
  fun _ ⟨hrI, s, hs, hrU⟩ ↦ ⟨hI hrI, s, hs, fun a ha ↦ hU (hrU a ha)⟩
private lemma isHomog_pow [CommRing K] {𝔪 : Ideal R[K, σ]} (h𝔪 : IsHom[σ, K] 𝔪) :
    ∀ s : ℕ, IsHom[σ, K] (𝔪 ^ s)
  | 0 => by rw [pow_zero, Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top _
  | s + 1 => by rw [pow_succ]; exact (isHomog_pow h𝔪 s).mul h𝔪
private lemma isHomog_tLift [CommRing K] {𝔪 I U : Ideal R[K, σ]} (h𝔪 : IsHom[σ, K] 𝔪)
    (hI : IsHom[σ, K] I) (hU : IsHom[σ, K] U) : IsHom[σ, K] (tLift 𝔪 I U) := by
  intro d r ⟨hrI, s, hs, hrU⟩; change (decomposition.decompose' r d : R[K, σ]) ∈ tLift 𝔪 I U
  rw [decomposition.decompose'_apply]; refine ⟨hcM hI hrI d, s, hs, fun a ha ↦ ?_⟩
  have h𝔪s := isHomog_pow h𝔪 s; rw [← sum_homogeneousComponent (φ := a), Finset.sum_mul]
  refine U.sum_mem fun c _ ↦ ?_
  have hcomp := hcM hU (mul_comm r _ ▸ hrU _ (hcM h𝔪s ha c)) (d + c)
  rwa [(homogeneousComponent_isHomogeneous c a).homogeneousComponent_mul_right r (d + c),
    ite_eq_left (by omega), Nat.add_sub_cancel, mul_comm] at hcomp
private lemma exists_pow_mul_tLift_le {A : Type*} [CommRing A] [IsNoetherianRing A]
    (𝔪 I U : Ideal A) : ∃ s : ℕ, 1 ≤ s ∧ (𝔪 ^ s) * tLift 𝔪 I U ≤ U := by
  classical
  obtain ⟨S_gen, hS_gen⟩ := (IsNoetherian.noetherian (tLift 𝔪 I U) : (tLift 𝔪 I U).FG)
  choose s _ hU using fun g : S_gen ↦ (hS_gen ▸ Ideal.subset_span g.2 : g.1 ∈ tLift 𝔪 I U).2
  refine ⟨1 + ∑ g ∈ S_gen.attach, s g, by omega, ?_⟩; rw [← hS_gen, Submodule.mul_le]
  intro a ha b hb
  refine Submodule.span_induction (fun g hg ↦ ?_) (by rw [mul_zero]; exact U.zero_mem)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact U.add_mem h₁ h₂)
    (fun c _ _ h₁ ↦ by change a * (c * _) ∈ U; rw [mul_left_comm]; exact U.mul_mem_left c h₁) hb
  exact hU ⟨g, hg⟩ a (iPow (Nat.le_add_left_of_le
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨g, hg⟩))) ha)
private lemma lt_tLift_of_depth_zero [CommRing K] {𝔪 I U : Ideal R[K, σ]} (hUI : U ≤ I)
    (h0 : 𝔪.depth (MC R[K, σ] (MF[K, σ] I U)) = 0) : U < tLift 𝔪 I U := by
  refine lt_of_le_of_ne (le_tLift hUI) fun heq ↦ ?_
  rw [Ideal.depth_eq_zero_iff_torsionBySet_ne_bot] at h0
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  induction x using qInd with | H r =>
  rw [mem_torsion_mf_iff] at hx_mem; apply hx_ne; rw [mf_mk_zero, heq]
  exact ⟨r.2, 1, le_rfl, fun a ha ↦ hx_mem a (pow_one 𝔪 ▸ ha)⟩
private lemma one_le_depth_tLift [Field K] [Finite σ] (𝔪 I U : Ideal R[K, σ]) :
    1 ≤ 𝔪.depth (MC R[K, σ] (MF[K, σ] I (tLift 𝔪 I U))) := by
  obtain ⟨s₀, _, hmul⟩ := exists_pow_mul_tLift_le 𝔪 I U
  rw [Ideal.one_le_depth_iff_torsionBySet_eq_bot, eq_bot_iff]; intro x hx
  induction x using qInd with | H r =>
  rw [mem_torsion_mf_iff] at hx; rw [Submodule.mem_bot, mf_mk_zero]
  refine ⟨r.2, s₀ + 1, by omega, fun a ha ↦ ?_⟩; rw [pow_succ] at ha
  refine Submodule.mul_induction_on ha (fun c hc b hb ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact U.add_mem h₁ h₂)
  rw [mul_assoc]; exact hmul (iMM hc (hx b hb))
end TorsionLift

/-! ### 3. Case `t = 0`: torsion-lift analysis on `T_k / W_k` -/
section CaseZero
variable {K : Type u} {τ : Type v}
private lemma X_pow_mul_mem_tower [CommRing K] {e m : ℕ} {I : ℕ → Ideal R[K, τ]} {p : S[K, τ]}
    (hp : p ∈ mapSome (I (min m e))) : Xₙ[τ] ^ m * p ∈ P[e, I] := by
  have hi_le : ∀ i ≤ e, sp1 (Xₙ[τ] ^ i) * mapSome (I i) ≤ P[e, I] := fun i hi ↦ by
    rw [polyTowerIdeal_def]
    exact Finset.single_le_sum (f := fun j ↦ sp1 (Xₙ[τ] ^ j) * mapSome (I j))
      (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  by_cases hme : m ≤ e
  · rw [Nat.min_eq_left hme] at hp; exact hi_le m hme (iMM (sp1_mem _) hp)
  · rw [Nat.min_eq_right (by omega : e ≤ m)] at hp
    rw [show (Xₙ[τ] : S[K, τ]) ^ m = Xₙ[τ] ^ (m - e) * Xₙ[τ] ^ e by
      rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_assoc]
    exact Ideal.mul_mem_left _ _ (hi_le e le_rfl (iMM (sp1_mem _) hp))
private lemma map_pow_mul_le [CommRing K] {𝔪 A B : Ideal R[K, τ]} {s : ℕ} (h : (𝔪 ^ s) * A ≤ B) :
    (mapSome 𝔪 ^ s) * mapSome A ≤ mapSome B := by
  rw [mapSome, ← Ideal.map_pow, ← Ideal.map_mul]; exact iMap h

section CaseZeroField
variable [Field K] [Finite τ] {e : ℕ} {I U : ℕ → Ideal R[K, τ]} {J V : Ideal S[K, τ]}
private lemma subcase_3a (hU_mono : MonoT e U) {i : ℕ} (hi : i ≤ e)
    {u : R[K, τ]} (huL : u ∈ tLift 𝔪[K, τ] (I i) (U i)) (huV : ιᵣ[τ] u ∈ V) (huU : u ∉ U i)
    {k : ℕ} (hk : e < k) : gdS[K, τ] (MFS[K, τ] T[e, k, I, J] T[e, k, U, V]) = 0 := by
  rcases huL with ⟨huI, s, hs, hu_ann⟩; let w : S[K, τ] := Xₙ[τ] ^ i * ιᵣ[τ] u
  have hwT : w ∈ T[e, k, I, J] := by
    rw [polyTowerExtIdeal_def]; refine supL (X_pow_mul_mem_tower ?_)
    rw [Nat.min_eq_left hi]; exact mapSome_mem huI
  have hwW : w ∉ T[e, k, U, V] := fun hmem ↦ by
    have hpi := pc_mem_of_ext hU_mono (by omega : i < k) hmem
    have hpw : pc i w = u := by simp [w, polyCoeff_X_none_pow_mul, polyCoeff_rename_some]
    rw [Nat.min_eq_left hi, hpw] at hpi; exact huU hpi
  refine depth_zero_of_ann hwT hwW hs (m := k - i) (by omega) (fun a ha ↦ ?_) ?_
  · rw [polyTowerExtIdeal_def]; refine supL ?_
    have hspan : (𝔪[K, τ] ^ s) * sp1 u ≤ U i := by
      rw [Submodule.mul_le]; intro b hb c hc; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc
      rw [show b * (u * r) = r * (b * u) by ring]; exact (U i).mul_mem_left r (hu_ann b hb)
    rw [show a * w = Xₙ[τ] ^ i * (a * ιᵣ[τ] u) by ring]; refine X_pow_mul_mem_tower ?_
    rw [Nat.min_eq_left hi]; exact map_pow_mul_le hspan (iMM ha (mapSome_mem (sp1_mem u)))
  · rw [show Xₙ[τ] ^ (k - i) * w = Xₙ[τ] ^ k * ιᵣ[τ] u by
      dsimp only [w]; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]]
    exact xP e k U huV
private lemma subcase_3b (hU_mono : MonoT e U) (hUeV : mapSome (U e) ≤ V)
    (hnot : ¬ (mapSome (tLift 𝔪[K, τ] (I e) (U e)) ⊓ V ≤ mapSome (U e))) {k : ℕ} (hk : e < k) :
    gdS[K, τ] (MFS[K, τ] T[e, k, I, J] T[e, k, U, V]) = 0 := by
  classical
  let Le := tLift 𝔪[K, τ] (I e) (U e); obtain ⟨z, ⟨hzL, hzV⟩, hzU⟩ := Set.not_subset.mp hnot
  have hex_m : ∃ m : ℕ, pc m z ∉ U e := by by_contra! hall; exact hzU (mem_map_some_iff.mpr hall)
  let j₀ := Nat.find hex_m; have hj₀_notMem : pc j₀ z ∉ U e := Nat.find_spec hex_m
  let supp := (optionEquivLeft K τ z).support
  let z_low : S[K, τ] := ∑ m ∈ supp.filter (· < j₀), Xₙ[τ] ^ m * ιᵣ[τ] (pc m z)
  let h : S[K, τ] := ∑ m ∈ supp.filter (¬ · < j₀), Xₙ[τ] ^ (m - j₀) * ιᵣ[τ] (pc m z)
  have hsplit : z_low + Xₙ[τ] ^ j₀ * h = z := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (g := fun m ↦ Xₙ[τ] ^ m * ιᵣ[τ] (pc m z))
      fun m hm ↦ by rw [← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (Nat.not_lt.mp (Finset.mem_filter.mp hm).2)]]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).trans (sum_X_none_pow_mul_rename_polyCoeff z)
  have hXh_V : Xₙ[τ] ^ j₀ * h ∈ V := by
    rw [show Xₙ[τ] ^ j₀ * h = z - z_low by rw [← hsplit]; ring]
    exact V.sub_mem hzV (hUeV (Submodule.sum_mem _ fun m hm ↦ Ideal.mul_mem_left _ _
      (mapSome_mem (of_not_not (Nat.find_min hex_m (Finset.mem_filter.mp hm).2)))))
  have hh_L : h ∈ mapSome Le := Submodule.sum_mem _ fun m _ ↦
    Ideal.mul_mem_left _ _ (mapSome_mem (mem_map_some_iff.mp hzL m))
  have hh0 : pc 0 h = pc j₀ z := by
    simp only [h, polyCoeff_sum, polyCoeff_X_none_pow_mul, polyCoeff_rename_some]
    have hj₀_supp : j₀ ∈ supp.filter (¬ · < j₀) := by
      rw [Finset.mem_filter, Polynomial.mem_support_iff]
      exact ⟨fun h0 ↦ hj₀_notMem ((polyCoeff_def j₀ z ▸ h0) ▸ (U e).zero_mem), by omega⟩
    rw [Finset.sum_eq_single j₀ (fun m hm hne ↦ ite_eq_left
        (Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.not_lt.mp (Finset.mem_filter.mp hm).2) hne.symm)))
      (fun hnotMem ↦ absurd hj₀_supp hnotMem)]; simp
  let w : S[K, τ] := Xₙ[τ] ^ e * h
  have hwT : w ∈ T[e, k, I, J] := by
    rw [polyTowerExtIdeal_def]; refine supL (X_pow_mul_mem_tower ?_)
    rw [Nat.min_eq_right le_rfl]; exact iMap (tLift_le _ (I e) (U e)) hh_L
  have hwW : w ∉ T[e, k, U, V] := fun hmem ↦ by
    have hpe := pc_mem_of_ext hU_mono hk hmem
    have hpw : pc e w = pc j₀ z := by simp [w, polyCoeff_X_none_pow_mul, hh0]
    rw [Nat.min_eq_left le_rfl, hpw] at hpe; exact hj₀_notMem hpe
  obtain ⟨se, hse, hLe_Ue⟩ := exists_pow_mul_tLift_le 𝔪[K, τ] (I e) (U e)
  refine depth_zero_of_ann hwT hwW hse (m := k - e + j₀) (by omega) (fun a ha ↦ ?_) ?_
  · rw [polyTowerExtIdeal_def]; refine supL ?_; rw [show a * w = Xₙ[τ] ^ e * (a * h) by ring]
    refine X_pow_mul_mem_tower ?_; rw [Nat.min_eq_right le_rfl]
    exact map_pow_mul_le hLe_Ue (iMM ha hh_L)
  · rw [show Xₙ[τ] ^ (k - e + j₀) * w = Xₙ[τ] ^ k * (Xₙ[τ] ^ j₀ * h) by
      dsimp only [w]; rw [← mul_assoc, ← pow_add, show k - e + j₀ + e = k + j₀ by omega, pow_add,
        mul_assoc]]; exact xP e k U hXh_V
private lemma subcase_3c (hU_mono : MonoT e U) (hUeI : U e ≤ I e) (hUeV : mapSome (U e) ≤ V)
    (h0 : gdS[K, τ] (MFS[K, τ] J (V ⊔ mapSome (tLift 𝔪[K, τ] (I e) (U e)))) = 0) {k : ℕ}
    (hk : e < k) : gdS[K, τ] (MFS[K, τ] T[e, k, I, J] T[e, k, U, V]) = 0 := by
  let Le := tLift 𝔪[K, τ] (I e) (U e); let V' := V ⊔ mapSome Le
  rw [mvPolyGradedDepth_def, Ideal.depth_eq_zero_iff_torsionBySet_ne_bot] at h0
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  induction x₀ using qInd with | H g_sub =>
  rw [mem_torsion_mf_iff] at hx₀_mem; let g := g_sub.1
  have hgV' : g ∉ V' := by rwa [Ne, mf_mk_zero] at hx₀_ne
  rcases supMp (hx₀_mem _ X_none_mem_𝔪) with ⟨v, hvV, ℓ, hℓL, hvℓ⟩
  obtain ⟨se, _, hLe_Ue⟩ := exists_pow_mul_tLift_le 𝔪[K, τ] (I e) (U e)
  have hg_Rann : ∀ a ∈ mapSome 𝔪[K, τ] ^ (se + 1), a * g ∈ V := fun a ha ↦ by
    rw [pow_succ] at ha; refine Submodule.mul_induction_on ha (fun c hc b hb ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact V.add_mem h₁ h₂)
    rcases supMp (hx₀_mem b (map_𝔪_le hb)) with ⟨v₁, hv₁, ℓ₁, hℓ₁, hbg⟩
    rw [mul_assoc, ← hbg, mul_add]
    exact V.add_mem (V.mul_mem_left c hv₁) (hUeV (map_pow_mul_le hLe_Ue (iMM hc hℓ₁)))
  let zk : S[K, τ] := Xₙ[τ] ^ k * g - Xₙ[τ] ^ (k - 1) * ℓ
  have hzkT : zk ∈ T[e, k, I, J] := by
    refine T[e, k, I, J].sub_mem (xP e k I g_sub.2) ?_; rw [polyTowerExtIdeal_def]
    refine supL (X_pow_mul_mem_tower ?_); rw [Nat.min_eq_right (by omega : e ≤ k - 1)]
    exact iMap (tLift_le _ (I e) (U e)) hℓL
  have hzkW : zk ∉ T[e, k, U, V] := fun hmem ↦ by
    rw [polyTowerExtIdeal_def] at hmem; rcases supMp hmem with ⟨u, huU, z₁, hz₁, huz₁⟩
    obtain ⟨v₁, hv₁, rfl⟩ := mem_sp1_mul hz₁
    have hzk_eq : Xₙ[τ] ^ k * g - Xₙ[τ] ^ (k - 1) * ℓ = u + Xₙ[τ] ^ k * v₁ := huz₁.symm
    have heq : Xₙ[τ] ^ k * (g - v₁) = u + Xₙ[τ] ^ (k - 1) * ℓ := calc
      Xₙ[τ] ^ k * (g - v₁) = (Xₙ[τ] ^ k * g - Xₙ[τ] ^ (k - 1) * ℓ) + Xₙ[τ] ^ (k - 1) * ℓ -
          Xₙ[τ] ^ k * v₁ := by ring
      _ = u + Xₙ[τ] ^ (k - 1) * ℓ := by rw [hzk_eq]; ring
    have hgv_L : g - v₁ ∈ mapSome Le := by
      rw [mem_map_some_iff]; intro m; have hc := congrArg (pc (m + k)) heq
      rw [pc_Xp_mul, polyCoeff_add, polyCoeff_X_none_pow_mul, ite_eq_right (by omega),
        show m + k - (k - 1) = m + 1 by omega] at hc
      rw [hc]; refine Le.add_mem ?_ (mem_map_some_iff.mp hℓL (m + 1))
      have hu_m := mem_pt hU_mono huU (m + k)
      rw [Nat.min_eq_right (by omega : e ≤ m + k)] at hu_m; exact le_tLift hUeI hu_m
    exact hgV' (by simpa [add_sub_cancel] using V'.add_mem (supL hv₁) (supR hgv_L))
  refine depth_zero_of_ann hzkT hzkW (s := se + 1) (m := 1) (by omega) le_rfl (fun a ha ↦ ?_) ?_
  · dsimp only [zk]; rw [mul_sub]; refine T[e, k, U, V].sub_mem ?_ ?_
    · rw [show a * (Xₙ[τ] ^ k * g) = Xₙ[τ] ^ k * (a * g) by ring]; exact xP e k U (hg_Rann a ha)
    · rw [polyTowerExtIdeal_def]; refine supL ?_
      rw [show a * (Xₙ[τ] ^ (k - 1) * ℓ) = Xₙ[τ] ^ (k - 1) * (a * ℓ) by ring]
      refine X_pow_mul_mem_tower ?_; rw [Nat.min_eq_right (by omega : e ≤ k - 1)]
      exact map_pow_mul_le hLe_Ue (iMM (iPow (Nat.le_succ se) ha) hℓL)
  · have hpow : (Xₙ[τ] : S[K, τ]) ^ k = Xₙ[τ] * Xₙ[τ] ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hXzk : Xₙ[τ] ^ 1 * zk = Xₙ[τ] ^ k * v := calc
      Xₙ[τ] ^ 1 * (Xₙ[τ] ^ k * g - Xₙ[τ] ^ (k - 1) * ℓ)
        = Xₙ[τ] ^ k * (Xₙ[τ] * g) - (Xₙ[τ] * Xₙ[τ] ^ (k - 1)) * ℓ := by ring
      _ = Xₙ[τ] ^ k * v := by rw [← hvℓ, ← hpow]; ring
    rw [hXzk]; exact xP e k U hvV
private lemma subcase_3d (hI_mono : MonoT e I) (hU_mono : MonoT e U) (hUI : ∀ i ≤ e, U i ≤ I i)
    (hIeJ : mapSome (I e) ≤ J) (hVJ : V ≤ J) (hUeV : mapSome (U e) ≤ V)
    (hex_lt : ∃ i₀ ≤ e, U i₀ < tLift 𝔪[K, τ] (I i₀) (U i₀))
    (hnot3a : ¬ ∃ i ≤ e, ∃ u ∈ tLift 𝔪[K, τ] (I i) (U i), ιᵣ[τ] u ∈ V ∧ u ∉ U i)
    (h3b_le : mapSome (tLift 𝔪[K, τ] (I e) (U e)) ⊓ V ≤ mapSome (U e))
    (h1_JV' : 1 ≤ gdS[K, τ] (MFS[K, τ] J (V ⊔ mapSome (tLift 𝔪[K, τ] (I e) (U e)))))
    {k : ℕ} (hk : e < k) : gdS[K, τ] (MFS[K, τ] T[e, k, I, J] T[e, k, U, V]) = 1 := by
  classical
  let L : ℕ → Ideal R[K, τ] := fun i ↦ tLift 𝔪[K, τ] (I i) (U i); let V' := V ⊔ mapSome (L e)
  have hUL : ∀ i ≤ e, U i ≤ L i := fun i hi ↦ le_tLift (hUI i hi)
  have hLI : ∀ i ≤ e, L i ≤ I i := fun i _ ↦ tLift_le _ (I i) (U i)
  have hL_mono : MonoT e L := fun hij hje ↦ tLift_mono (hI_mono hij hje) (hU_mono hij hje)
  have hV'J : V' ≤ J := sup_le hVJ ((iMap (hLI e le_rfl)).trans hIeJ)
  have hXk_map_le : ∀ A : ℕ → Ideal R[K, τ], sp1 (Xₙ[τ] ^ k) * mapSome (A e) ≤ P[e, A] :=
    fun A ↦ by
      rw [Submodule.mul_le]; intro a ha b hb; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [show Xₙ[τ] ^ k * q * b = q * (Xₙ[τ] ^ k * b) by ring]
      refine Ideal.mul_mem_left _ _ (X_pow_mul_mem_tower ?_); rwa [Nat.min_eq_right hk.le]
  let Tk := T[e, k, I, J]; let Wk := T[e, k, U, V]; let W'k := T[e, k, L, V']
  have hWk_W'k : Wk ≤ W'k := polyTowerExtIdeal_mono hUL le_sup_left
  have hW'k_Tk : W'k ≤ Tk := polyTowerExtIdeal_mono hLI hV'J
  have hW'k_eq : P[e, L] ⊔ Wk = W'k := by
    refine le_antisymm (sup_le (by dsimp only [W'k]; rw [polyTowerExtIdeal_def]; exact le_sup_left)
      hWk_W'k) ?_
    dsimp only [W'k, V']; rw [polyTowerExtIdeal_def, Ideal.mul_sup]
    refine sup_le le_sup_left (sup_le ?_ ((hXk_map_le L).trans le_sup_left))
    exact (by dsimp only [Wk]; rw [polyTowerExtIdeal_def]; exact le_sup_right : _ ≤ Wk).trans
      le_sup_right
  have hW'k_inf : P[e, L] ⊓ Wk = P[e, U] := by
    dsimp only [Wk]; rw [polyTowerExtIdeal_def, inf_comm,
      sup_inf_assoc_of_le _ (polyTowerIdeal_mono hUL), inf_comm,
      polyTowerIdeal_inf_span_X_pow_mul hk hL_mono]
    exact sup_eq_left.mpr ((Ideal.mul_mono_right h3b_le).trans (hXk_map_le U))
  have hMLU_depth : gdS[K, τ] (MFS[K, τ] P[e, L] P[e, U]) = 1 := by
    have hinf_LU : ∀ {i j : ℕ}, i ≤ j → j ≤ e → L i ⊓ U j ≤ U i := fun hij hje c ⟨hcL, hcU⟩ ↦ by
      by_contra hc_notU
      exact hnot3a ⟨_, hij.trans hje, c, hcL, hUeV (mapSome_mem (hU_mono hje le_rfl hcU)), hc_notU⟩
    have hreg : IsSMulRegular (MFS[K, τ] P[e, L] P[e, U]) (Xₙ[τ] : S[K, τ]) := by
      rw [isSMulRegular_mf_iff]; intro p hp hXp; rw [mem_polyTowerIdeal_iff hU_mono]; intro m
      have hmL := mem_pt hL_mono hp m; have hmU := mem_pt hU_mono hXp (m + 1); rw [pc_X_mul] at hmU
      exact hinf_LU (min_le_min (Nat.le_succ m) le_rfl) (min_le_right _ _) ⟨hmL, hmU⟩
    have hex_i : ∃ i : ℕ, i ≤ e ∧ ¬ L i ≤ U i :=
      let ⟨i₀, hi₀, hlt⟩ := hex_lt; ⟨i₀, hi₀, hlt.not_ge⟩
    let m₀ := Nat.find hex_i; rcases Nat.find_spec hex_i with ⟨hm₀_le, hm₀_notle⟩
    obtain ⟨u₀, hu₀L, hu₀U⟩ := Set.not_subset.mp hm₀_notle; let w := Xₙ[τ] ^ m₀ * ιᵣ[τ] u₀
    let Q_sup := P[e, U] ⊔ sp1 (Xₙ[τ]) * P[e, L]
    have hw_L : w ∈ P[e, L] := by
      refine X_pow_mul_mem_tower ?_; rw [Nat.min_eq_left hm₀_le]; exact mapSome_mem hu₀L
    have hw_notQ : w ∉ Q_sup := fun hmem ↦ by
      rcases supMp hmem with ⟨a, haU, b, hbL, hab⟩; obtain ⟨c, hcL, rfl⟩ := mem_sp1_mul hbL
      have hc := congrArg (pc m₀) hab
      have hpw : pc m₀ w = u₀ := by simp [w, polyCoeff_X_none_pow_mul, polyCoeff_rename_some]
      rw [polyCoeff_add, ← pow_one (Xₙ[τ] : S[K, τ]), polyCoeff_X_none_pow_mul, hpw] at hc
      have ha_m₀ := mem_pt hU_mono haU m₀; rw [Nat.min_eq_left hm₀_le] at ha_m₀
      have hb_m₀ : (if m₀ < 1 then 0 else pc (m₀ - 1) c) ∈ U m₀ := by
        split_ifs with h0; · exact (U m₀).zero_mem
        · have hc_prev := mem_pt hL_mono hcL (m₀ - 1)
          rw [Nat.min_eq_left (by omega : m₀ - 1 ≤ e)] at hc_prev
          exact hU_mono (by omega) hm₀_le
            ((of_not_not fun h ↦ Nat.find_min hex_i (by omega) ⟨by omega, h⟩) hc_prev)
      exact hu₀U (hc ▸ (U m₀).add_mem ha_m₀ hb_m₀)
    obtain ⟨s₀, hs₀, hLm₀_Um₀⟩ := exists_pow_mul_tLift_le 𝔪[K, τ] (I m₀) (U m₀)
    have hQ0 : gdS[K, τ] (MFS[K, τ] P[e, L] Q_sup) = 0 := by
      refine depth_zero_of_ann hw_L hw_notQ hs₀ (m := 1) le_rfl (fun a ha ↦ supL ?_) ?_
      · rw [show a * w = Xₙ[τ] ^ m₀ * (a * ιᵣ[τ] u₀) by ring]; refine X_pow_mul_mem_tower ?_
        rw [Nat.min_eq_left hm₀_le]; exact map_pow_mul_le hLm₀_Um₀ (iMM ha (mapSome_mem hu₀L))
      · rw [pow_one]; exact supR (iMM (sp1_mem _) hw_L)
    rw [← gdepth_sup_span_mul_add_one X_none_mem_𝔪 hreg, hQ0, zero_add]
  have hW'k_Wk_depth : gdS[K, τ] (MFS[K, τ] W'k Wk) = 1 :=
    (mvPolyGradedDepth_congr (mfSupEquiv hW'k_eq hW'k_inf)).symm.trans hMLU_depth
  have h1_Tk_W'k : 1 ≤ gdS[K, τ] (MFS[K, τ] Tk W'k) := by
    have h1_H'k : 1 ≤ gdS[K, τ] (polyTowerQuotient K τ e k I L J) := by
      rw [mvPolyGradedDepth_polyTowerQuotient hk hI_mono hL_mono hIeJ]
      exact le_iInf fun j ↦ one_le_depth_tLift 𝔪[K, τ] (I j.1) (U j.1)
    exact (le_inf h1_JV' h1_H'k).trans (Ideal.depth_min_fst_trd_le_snd_of_exact 𝔪[K, Option τ]
      (polyTowerInl e k I L J V') (polyTowerSnd e k I L hV'J)
      (exact_polyTowerInl_polyTowerSnd e k I L hV'J)
      (polyTowerInl_injective hk hL_mono le_sup_right) (polyTowerSnd_surjective e k I L hV'J))
  have hne : gdS[K, τ] (MFS[K, τ] W'k Wk) ≠ gdS[K, τ] (MFS[K, τ] Tk W'k) + 1 := by
    rw [hW'k_Wk_depth]; intro heq; have h2 : (1 : ℕ∞) + 1 ≤ _ + 1 := add_le_add h1_Tk_W'k le_rfl
    rw [← heq] at h2; exact absurd h2 (by decide)
  rw [gd_snd_eq_inf (mfInl_inj hW'k_Tk Wk) (exact_mfInl_mfSnd hWk_W'k hW'k_Tk)
    (mfSnd_surj Tk hWk_W'k) hne, hW'k_Wk_depth, inf_eq_left.mpr h1_Tk_W'k]
private lemma depth_const_of_t_zero (hI_mono : MonoT e I) (hU_mono : MonoT e U)
    (hUI : ∀ i ≤ e, U i ≤ I i) (hIeJ : mapSome (I e) ≤ J) (hVJ : V ≤ J)
    (hUeV : mapSome (U e) ≤ V)
    (ht0 : (⨅ i : Fin (e + 1), gd[K, τ] (MF[K, τ] (I i.1) (U i.1))) = 0) : ∃ c : ℕ∞,
    ∀ k : ℕ, e < k → gdS[K, τ] (MFS[K, τ] T[e, k, I, J] T[e, k, U, V]) = c := by
  let L : ℕ → Ideal R[K, τ] := fun i ↦ tLift 𝔪[K, τ] (I i) (U i)
  by_cases h3a : ∃ i ≤ e, ∃ u ∈ L i, ιᵣ[τ] u ∈ V ∧ u ∉ U i
  · rcases h3a with ⟨i, hi, u, huL, huV, huU⟩
    exact ⟨0, fun _ hk ↦ subcase_3a hU_mono hi huL huV huU hk⟩
  · by_cases h3b : ¬ (mapSome (L e) ⊓ V ≤ mapSome (U e))
    · exact ⟨0, fun _ hk ↦ subcase_3b hU_mono hUeV h3b hk⟩
    · push Not at h3b; let V' := V ⊔ mapSome (L e)
      by_cases h3c : gdS[K, τ] (MFS[K, τ] J V') = 0
      · exact ⟨0, fun _ hk ↦ subcase_3c hU_mono (hUI e le_rfl) hUeV h3c hk⟩
      · have hex_i0 : ∃ i : Fin (e + 1), gd[K, τ] (MF[K, τ] (I i.1) (U i.1)) = 0 := by
          by_contra! hall
          have h1 : (1 : ℕ∞) ≤ ⨅ i : Fin (e + 1), gd[K, τ] (MF[K, τ] (I i.1) (U i.1)) :=
            le_iInf fun i ↦ Order.one_le_iff_ne_zero.mpr (hall i)
          rw [ht0] at h1; exact absurd h1 (by decide)
        obtain ⟨i₀, hi₀_0⟩ := hex_i0
        exact ⟨1, fun _ hk ↦ subcase_3d hI_mono hU_mono hUI hIeJ hVJ hUeV
          ⟨i₀.1, Nat.lt_succ_iff.mp i₀.2,
            lt_tLift_of_depth_zero (hUI i₀.1 (Nat.lt_succ_iff.mp i₀.2)) hi₀_0⟩
          h3a h3b (Order.one_le_iff_ne_zero.mpr h3c) hk⟩
end CaseZeroField
end CaseZero

/-! ### 4. Case `0 < t`: homogeneous prime avoidance and regular hyperplane section -/
section CasePos
private lemma isSMulRegular_of_exact {A M₁ M₂ M₃ : Type*} [CommRing A]
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
    {ι : M₁ →ₗ[A] M₂} {π : M₂ →ₗ[A] M₃} (hι : Function.Injective ι) (hex : Function.Exact ι π)
    {r : A} (h₁ : IsSMulRegular M₁ r) (h₃ : IsSMulRegular M₃ r) : IsSMulRegular M₂ r := by
  intro b₁ b₂ hb; dsimp only at hb; rw [← sub_eq_zero]; set b := b₁ - b₂
  have hrb : r • b = 0 := by rw [smul_sub, hb, sub_self]
  obtain ⟨a, ha⟩ := (hex b).mp (h₃ (by dsimp only; rw [← map_smul, hrb, map_zero, smul_zero]))
  have hra : a = 0 := h₁ (hι (by dsimp only; simp only [map_smul, ha, hrb, smul_zero, map_zero]))
  rw [← ha, hra, map_zero]
private lemma isSMulRegular_polyTowerQuotient {K : Type u} {τ : Type v} [CommRing K]
    {e k : ℕ} {I U : ℕ → Ideal R[K, τ]} {J : Ideal S[K, τ]} (hk : e < k)
    (hI_mono : MonoT e I) (hU_mono : MonoT e U) (hIeJ : mapSome (I e) ≤ J)
    {f : R[K, τ]} (hf : ∀ i ≤ e, IsSMulRegular (MF[K, τ] (I i) (U i)) f) :
    IsSMulRegular (polyTowerQuotient K τ e k I U J) (ιᵣ[τ] f) := by
  refine isSMulRegular_mf_iff.mpr fun pval hp_ext hfq ↦ ?_; rw [polyTowerExtIdeal_def] at hp_ext
  rcases supMp hp_ext with ⟨a, haI, z, hzJ, haz⟩; obtain ⟨j, _, rfl⟩ := mem_sp1_mul hzJ
  rcases supMp hfq with ⟨u, huU, z', hz'J, huz'⟩; obtain ⟨j', _, rfl⟩ := mem_sp1_mul hz'J
  change a + Xₙ[τ] ^ k * j = pval at haz; rw [← haz]; refine Submodule.add_mem _ ?_ (supR hzJ)
  have ha_coeff : ∀ m < k, pc m a ∈ U (min m e) := fun m hm ↦ by
    have hmI := mem_pt hI_mono haI m; have hc := congrArg (pc m) huz'
    change pc m (u + Xₙ[τ] ^ k * j') = pc m (ιᵣ[τ] f * pval) at hc
    rw [← haz, mul_add, polyCoeff_add, pc_Xp_mul_lt hm, add_zero, polyCoeff_add,
      polyCoeff_rename_some_mul, show ιᵣ[τ] f * (Xₙ[τ] ^ k * j) = Xₙ[τ] ^ k * (ιᵣ[τ] f * j)
        by ring, pc_Xp_mul_lt hm, add_zero] at hc
    exact (isSMulRegular_mf_iff.mp (hf (min m e) (min_le_right m e))) _ hmI
      (hc ▸ mem_pt hU_mono huU m)
  rw [← sum_X_none_pow_mul_rename_polyCoeff a]; refine Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases hmk : m < k
  · exact supL (X_pow_mul_mem_tower (mapSome_mem (ha_coeff m hmk)))
  · have hpe : pc m a ∈ I e := by
      simpa [Nat.min_eq_right (by omega : e ≤ m)] using mem_pt hI_mono haI m
    rw [show (Xₙ[τ] : S[K, τ]) ^ m = Xₙ[τ] ^ k * Xₙ[τ] ^ (m - k) by
      rw [← pow_add, Nat.add_sub_of_le (by omega)], mul_assoc]
    exact supR (iMM (sp1_mem _) (Ideal.mul_mem_left _ _ (hIeJ (mapSome_mem hpe))))
private lemma polyTowerExtIdeal_sup_span_mul {K : Type u} {τ : Type v} [CommRing K]
    (e k : ℕ) (I U : ℕ → Ideal R[K, τ]) (J V : Ideal S[K, τ]) (f : R[K, τ]) :
    T[e, k, fun i ↦ U i ⊔ sp1 f * I i, V ⊔ sp1 (ιᵣ[τ] f) * J] =
      T[e, k, U, V] ⊔ sp1 (ιᵣ[τ] f) * T[e, k, I, J] := by
  let fS := sp1 (ιᵣ[τ] f)
  have hmap_f : mapSome (sp1 f) = fS := by
    rw [mapSome, sp1, Ideal.map_span, Set.image_singleton]; rfl
  have htower : P[e, fun i ↦ U i ⊔ sp1 f * I i] = P[e, U] ⊔ fS * P[e, I] := by
    rw [polyTowerIdeal_def, polyTowerIdeal_def, polyTowerIdeal_def, Finset.mul_sum,
      ← Submodule.add_eq_sup, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change sp1 (Xₙ[τ] ^ i) * mapSome _ =
      sp1 (Xₙ[τ] ^ i) * mapSome (U i) + fS * (sp1 (Xₙ[τ] ^ i) * mapSome (I i))
    dsimp only [mapSome]; rw [Ideal.map_sup, Ideal.map_mul,
      show Ideal.map renameHom (sp1 f) = fS from hmap_f,
      Submodule.add_eq_sup, Ideal.mul_sup, mul_left_comm]
  rw [polyTowerExtIdeal_def, polyTowerExtIdeal_def, polyTowerExtIdeal_def, htower, Ideal.mul_sup,
    Ideal.mul_sup, mul_left_comm fS]; dsimp only [fS]
  simp only [sup_assoc, sup_left_comm, sup_comm]
section CasePosField
variable {K : Type u} {τ : Type v} [Field K] [Finite τ]
private lemma one_le_map_𝔪_depth_of_two_le {J V : Ideal S[K, τ]}
    (hJ_homog : IsHom[Option τ, K] J) (hV_homog : IsHom[Option τ, K] V) (hVJ : V ≤ J)
    (h2 : 2 ≤ gdS[K, τ] (MFS[K, τ] J V)) :
    1 ≤ (mapSome 𝔪[K, τ]).depth (MC S[K, τ] (MFS[K, τ] J V)) := by
  classical
  let 𝔪R' := mapSome 𝔪[K, τ]; by_contra hnot1; rw [Order.one_le_iff_ne_zero, not_not] at hnot1
  let WN := tLift 𝔪R' J V; have hV_WN : V < WN := lt_tLift_of_depth_zero hVJ hnot1
  have hWN_J : WN ≤ J := tLift_le 𝔪R' J V
  have h𝔪R'_homog : IsHom[Option τ, K] 𝔪R' := by
    dsimp only [𝔪R', mapSome]; rw [coordVarIdeal_def K (Set.univ : Set τ), Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_; rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
    change ∃ i, ιᵣ[τ] (X y) ∈ _; rw [rename_X]; exact ⟨1, isHomogeneous_X K (some y)⟩
  have hWN_homog := isHomog_tLift h𝔪R'_homog hJ_homog hV_homog
  obtain ⟨s₀, hs₀, hWN_V⟩ := exists_pow_mul_tLift_le 𝔪R' J V
  have h1_JWN : 1 ≤ gdS[K, τ] (MFS[K, τ] J WN) :=
    (one_le_depth_tLift 𝔪R' J V).trans (Ideal.depth_mono map_𝔪_le (MC S[K, τ] (MFS[K, τ] J WN)))
  have hWNV_le1 : gdS[K, τ] (MFS[K, τ] WN V) ≤ 1 := by
    by_cases hreg : IsSMulRegular (MFS[K, τ] WN V) (Xₙ[τ] : S[K, τ])
    · let Vsup := V ⊔ sp1 (Xₙ[τ]) * WN
      have hex : ∃ d : ℕ, ∃ q : S[K, τ], q ∈ WN ∧ q ∉ V ∧ q.IsHomogeneous d := by
        obtain ⟨p₀, hp₀W, hp₀V⟩ := Set.not_subset.mp hV_WN.not_ge
        by_contra hnot; apply hp₀V; change p₀ ∈ V; rw [mem_iff_homogeneousComponent_mem hV_homog]
        exact fun d ↦ of_not_not fun hdV ↦ hnot ⟨d, homogeneousComponent d p₀,
          hcM hWN_homog hp₀W d, hdV, homogeneousComponent_isHomogeneous d p₀⟩
      let d₀ := Nat.find hex; rcases Nat.find_spec hex with ⟨q₀, hq₀W, hq₀V, hq₀_hom⟩
      have hq₀_notVsup : q₀ ∉ Vsup := fun hmem ↦ by
        rcases supMp hmem with ⟨v, hvV, z, hz, hvz⟩; obtain ⟨w, hwW, rfl⟩ := mem_sp1_mul hz
        apply hq₀V; rw [← homogeneousComponent_eq_self hq₀_hom, ← hvz, map_add]
        refine V.add_mem (hcM hV_homog hvV d₀) ?_
        rw [mul_comm, (isHomogeneous_X K (none : Option τ)).homogeneousComponent_mul_right w d₀]
        split_ifs with h1d
        · exact V.mul_mem_right _ (of_not_not fun h ↦ Nat.find_min hex (by omega)
            ⟨_, hcM hWN_homog hwW (d₀ - 1), h, homogeneousComponent_isHomogeneous (d₀ - 1) w⟩)
        · exact V.zero_mem
      have hQ0 : gdS[K, τ] (MFS[K, τ] WN Vsup) = 0 := by
        refine depth_zero_of_ann hq₀W hq₀_notVsup hs₀ (m := 1) le_rfl
          (fun a ha ↦ supL (hWN_V (iMM ha hq₀W))) ?_
        rw [pow_one]; exact supR (iMM (sp1_mem _) hq₀W)
      rw [← gdepth_sup_span_mul_add_one X_none_mem_𝔪 hreg, hQ0, zero_add]
    · rw [isSMulRegular_mf_iff] at hreg; push Not at hreg; rcases hreg with ⟨w, hwW, hXwV, hwV⟩
      rw [depth_zero_of_ann hwW hwV hs₀ (m := 1) le_rfl
        (fun a ha ↦ hWN_V (iMM ha hwW)) (by simpa using hXwV)]; exact zero_le
  have hexact := Ideal.depth_min_snd_trd_add_one_le_fst_of_exact 𝔪[K, Option τ]
    (mfInl hWN_J V) (mfSnd J hV_WN.le) (exact_mfInl_mfSnd hV_WN.le hWN_J) (mfInl_inj hWN_J V)
    (mfSnd_surj J hV_WN.le)
  rw [← mvPolyGradedDepth_def, ← mvPolyGradedDepth_def, ← mvPolyGradedDepth_def] at hexact
  exact absurd ((le_inf h2 (add_le_add h1_JWN (le_rfl : (1 : ℕ∞) ≤ 1))).trans
    (hexact.trans hWNV_le1)) (by decide)
private lemma exists_regular_hyperplane_step {e i₀ : ℕ} {I U : ℕ → Ideal R[K, τ]}
    {J V : Ideal S[K, τ]} (hI_homog : HomogT e I) (hU_homog : HomogT e U)
    (hJ_homog : IsHom[Option τ, K] J) (hV_homog : IsHom[Option τ, K] V)
    (hI_mono : MonoT e I) (hU_mono : MonoT e U) (hUI : ∀ i ≤ e, U i ≤ I i)
    (hIeJ : mapSome (I e) ≤ J) (hVJ : V ≤ J) (hUeV : mapSome (U e) ≤ V) (hi₀ : i₀ ≤ e)
    (hlt_i₀ : U i₀ < I i₀) (h1_i : ∀ i ≤ e, 1 ≤ gd[K, τ] (MF[K, τ] (I i) (U i)))
    (h2_dJV : 2 ≤ gdS[K, τ] (MFS[K, τ] J V)) :
    ∃ (U'' : ℕ → Ideal R[K, τ]) (V'' : Ideal S[K, τ]),
      ((∀ i ≤ e, U i ≤ U'' i) ∧ ∃ j ≤ e, U j < U'' j) ∧ HomogT e U'' ∧
      IsHom[Option τ, K] V'' ∧ MonoT e U'' ∧ (∀ i ≤ e, U'' i ≤ I i) ∧ V'' ≤ J ∧
      mapSome (U'' e) ≤ V'' ∧ ∀ {m : ℕ}, e < m →
        gdS[K, τ] (MFS[K, τ] T[e, m, I, J] T[e, m, U'', V'']) + 1 =
        gdS[K, τ] (MFS[K, τ] T[e, m, I, J] T[e, m, U, V]) := by
  classical
  have hτ_ne : Nonempty τ := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty
    have hcard0 : Nat.card τ = 0 := Nat.card_eq_zero.mpr (Or.inl h_empty)
    have hle0 : gd[K, τ] (MF[K, τ] (I i₀) (U i₀)) ≤ 0 := by
      simpa [hcard0] using mvPolyGradedDepth_monomialFactor_le_natCard
        (hI_homog i₀ hi₀) (hU_homog i₀ hi₀) hlt_i₀.not_ge
    exact absurd ((h1_i i₀ hi₀).trans hle0) (by decide)
  have h1_R'_JV := one_le_map_𝔪_depth_of_two_le hJ_homog hV_homog hVJ h2_dJV
  set 𝒜R : Finset (Ideal R[K, τ]) := (Finset.range (e + 1)).biUnion fun i ↦
    (associatedPrimes.finite R[K, τ] (MF[K, τ] (I i) (U i))).toFinset
  set 𝒜S : Finset (Ideal R[K, τ]) :=
    ((associatedPrimes.finite S[K, τ] (MFS[K, τ] J V)).toFinset).image (Ideal.comap renameHom)
  have hprime : ∀ P ∈ 𝒜R ∪ 𝒜S, P.IsPrime := fun P hP ↦ by
    rcases Finset.mem_union.mp hP with hPR | hPS
    · obtain ⟨i, -, hiP⟩ := Finset.mem_biUnion.mp hPR
      exact ((Set.Finite.mem_toFinset _).mp hiP).isPrime
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hPS
      exact Ideal.IsPrime.comap (hK := ((Set.Finite.mem_toFinset _).mp hQ).isPrime) renameHom
  have hnotle : ∀ P ∈ 𝒜R ∪ 𝒜S, ¬ 𝔪[K, τ] ≤ P := fun P hP ↦ by
    rcases Finset.mem_union.mp hP with hPR | hPS
    · obtain ⟨i, hi_mem, hiP⟩ := Finset.mem_biUnion.mp hPR
      exact not_le_assPrime_of_one_le_depth
        (h1_i i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)))
        ((Set.Finite.mem_toFinset _).mp hiP)
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hPS; intro hle
      exact not_le_assPrime_of_one_le_depth h1_R'_JV ((Set.Finite.mem_toFinset _).mp hQ)
        (Ideal.map_le_iff_le_comap.mpr hle)
  obtain ⟨f, ⟨d, _, hf_hom⟩, hf_𝔪, hf_avoid⟩ :=
    @exists_homogeneous_mem_coordVarIdeal_notMem_primes K τ _ hτ_ne (𝒜R ∪ 𝒜S) hprime hnotle
  have hf_reg_R : ∀ i ≤ e, IsSMulRegular (MF[K, τ] (I i) (U i)) f := fun i hi ↦ by
    by_contra hnot_reg
    have hmem : f ∈ ⋃ P ∈ associatedPrimes R[K, τ] (MF[K, τ] (I i) (U i)), (P : Set R[K, τ]) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]; exact hnot_reg
    obtain ⟨P, _, hfP⟩ := Set.mem_iUnion₂.mp hmem
    exact hf_avoid P (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), (Set.Finite.mem_toFinset _).mpr ‹_›⟩)) hfP
  have hf_reg_JV : IsSMulRegular (MFS[K, τ] J V) (ιᵣ[τ] f) := by
    by_contra hnot_reg
    have hmem : ιᵣ[τ] f ∈ ⋃ Q ∈ associatedPrimes S[K, τ] (MFS[K, τ] J V), (Q : Set S[K, τ]) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]; exact hnot_reg
    obtain ⟨Q, hQ_ass, hfQ⟩ := Set.mem_iUnion₂.mp hmem
    exact hf_avoid (Ideal.comap renameHom Q) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hQ_ass))) hfQ
  let U'' : ℕ → Ideal R[K, τ] := fun i ↦ U i ⊔ sp1 f * I i
  let V'' : Ideal S[K, τ] := V ⊔ sp1 (ιᵣ[τ] f) * J
  have hf_hom_span : IsHom[τ, K] (sp1 f) := Ideal.homogeneous_span _ _ fun _ hx ↦ hx ▸ ⟨d, hf_hom⟩
  have hfS_hom_span : IsHom[Option τ, K] (sp1 (ιᵣ[τ] f)) :=
    Ideal.homogeneous_span _ _ fun _ hx ↦ hx ▸ ⟨d, hf_hom.rename_isHomogeneous⟩
  refine ⟨U'', V'', ⟨fun i _ ↦ le_sup_left, i₀, hi₀, lt_of_le_of_ne le_sup_left fun heq ↦ ?_⟩,
    fun i hi ↦ (hU_homog i hi).sup (hf_hom_span.mul (hI_homog i hi)),
    hV_homog.sup (hfS_hom_span.mul hJ_homog),
    fun hij hje ↦ sup_le_sup (hU_mono hij hje) (Ideal.mul_mono_right (hI_mono hij hje)),
    fun i hi ↦ sup_le (hUI i hi) Ideal.mul_le_right, sup_le hVJ Ideal.mul_le_right, ?_,
    fun {m} hm ↦ ?_⟩
  · obtain ⟨x, hxI, hxU⟩ := Set.not_subset.mp hlt_i₀.not_ge
    exact hxU ((isSMulRegular_mf_iff.mp (hf_reg_R i₀ hi₀)) x hxI
      (heq ▸ supR (iMM (sp1_mem f) hxI)))
  · change mapSome (U e ⊔ sp1 f * I e) ≤ V''
    rw [mapSome, sp1, Ideal.map_sup, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    exact sup_le_sup hUeV (Ideal.mul_mono_right hIeJ)
  · have hreg_m := isSMulRegular_of_exact (polyTowerInl_injective hm hU_mono hUeV)
      (exact_polyTowerInl_polyTowerSnd e m I U hVJ) hf_reg_JV
      (isSMulRegular_polyTowerQuotient hm hI_mono hU_mono hIeJ hf_reg_R)
    rw [polyTowerExtIdeal_sup_span_mul]
    exact gdepth_sup_span_mul_add_one (map_𝔪_le (mapSome_mem hf_𝔪)) hreg_m
end CasePosField
end CasePos

private def towerLtRel {R₀ : Type*} [CommRing R₀] (e : ℕ) (U' U : ℕ → Ideal R₀) : Prop :=
  (∀ i ≤ e, U i ≤ U' i) ∧ ∃ i₀ ≤ e, U i₀ < U' i₀
private lemma wellFounded_towerLtRel (K : Type u) (τ : Type v) [Field K] [Finite τ] (e : ℕ) :
    WellFounded (towerLtRel (R₀ := R[K, τ]) e) := by
  classical
  let ψ : (ℕ → Ideal R[K, τ]) → Submodule R[K, τ] (Fin (e + 1) → R[K, τ]) :=
    fun U ↦ Submodule.pi Set.univ fun i ↦ (U i.1 : Submodule R[K, τ] R[K, τ])
  refine Subrelation.wf (fun {U' U} ⟨hle, i₀, hi₀, hlt⟩ ↦ ?_)
    (InvImage.wf ψ (isNoetherian_iff.mp inferInstance))
  change ψ U < ψ U'
  refine lt_of_le_not_ge (fun g hg i _ ↦ hle i.1 (Nat.lt_succ_iff.mp i.2) (hg i trivial))
    fun hge ↦ ?_
  obtain ⟨x, hxU', hxU⟩ := Set.not_subset.mp hlt.not_ge
  let j₀ : Fin (e + 1) := ⟨i₀, Nat.lt_succ_of_le hi₀⟩
  let g : Fin (e + 1) → R[K, τ] := Function.update 0 j₀ x
  have hgU' : g ∈ ψ U' := fun j _ ↦ by
    by_cases hj : j = j₀; · subst hj; simpa [g] using hxU'
    · simp [g, hj]
  exact hxU (by simpa [g] using hge hgU' j₀ trivial)
private lemma mvPolyGradedDepth_polyTowerExtIdeal_eq_aux {K : Type u} {τ : Type v} [Field K]
    [Finite τ] {e : ℕ} {I U : ℕ → Ideal R[K, τ]} {J V : Ideal S[K, τ]} (hI_homog : HomogT e I)
    (hU_homog : HomogT e U) (hJ_homog : IsHom[Option τ, K] J) (hV_homog : IsHom[Option τ, K] V)
    (hI_mono : MonoT e I) (hU_mono : MonoT e U) (hUI : ∀ i ≤ e, U i ≤ I i)
    (hIeJ : mapSome (I e) ≤ J) (hVJ : V ≤ J) (hUeV : mapSome (U e) ≤ V) {k l : ℕ} (hk : e < k)
    (hl : e < l) :
    gdS[K, τ] (MFS[K, τ] T[e, k, I, J] T[e, k, U, V]) =
      gdS[K, τ] (MFS[K, τ] T[e, l, I, J] T[e, l, U, V]) := by
  let motive : (ℕ → Ideal R[K, τ]) → Prop := fun U₀ ↦
    HomogT e U₀ → MonoT e U₀ → (∀ i ≤ e, U₀ i ≤ I i) → ∀ V₀ : Ideal S[K, τ],
      IsHom[Option τ, K] V₀ → V₀ ≤ J → mapSome (U₀ e) ≤ V₀ →
      gdS[K, τ] (MFS[K, τ] T[e, k, I, J] T[e, k, U₀, V₀]) =
        gdS[K, τ] (MFS[K, τ] T[e, l, I, J] T[e, l, U₀, V₀])
  refine (wellFounded_towerLtRel K τ e).induction (C := motive) U ?_ hU_homog hU_mono hUI V hV_homog
    hVJ hUeV
  clear hU_homog hU_mono hUI hV_homog hVJ hUeV U V
  intro U ih hU_homog hU_mono hUI V hV_homog hVJ hUeV
  by_cases hIU : ∀ i ≤ e, I i = U i
  · rw [mvPolyGradedDepth_polyTowerExtFactor_of_eq hk hU_mono hUeV hIU,
      mvPolyGradedDepth_polyTowerExtFactor_of_eq hl hU_mono hUeV hIU]
  · push Not at hIU; rcases hIU with ⟨i₀, hi₀, hne_i₀⟩
    have hlt_i₀ : U i₀ < I i₀ := lt_of_le_of_ne (hUI i₀ hi₀) hne_i₀.symm
    set t : ℕ∞ := ⨅ i : Fin (e + 1), gd[K, τ] (MF[K, τ] (I i.1) (U i.1))
    have ht_lt_top : t < ⊤ := (iInf_le _ (⟨i₀, Nat.lt_succ_of_le hi₀⟩ : Fin (e + 1))).trans_lt
      (mvPolyGradedDepth_monomialFactor_lt_top (hI_homog i₀ hi₀) (hU_homog i₀ hi₀) hlt_i₀)
    by_cases hJV : J ≤ V
    · have hVJ_eq : V = J := le_antisymm hVJ hJV; subst hVJ_eq
      have heq_quot : ∀ {m : ℕ}, e < m →
          gdS[K, τ] (MFS[K, τ] T[e, m, I, V] T[e, m, U, V]) = t := fun {m} hm ↦
        (mvPolyGradedDepth_congr (Submodule.quotEquivOfEq _ _
          (congrArg (Submodule.comap _) (polyTowerExtIdeal_def e m U V)))).trans
          (mvPolyGradedDepth_polyTowerQuotient hm hI_mono hU_mono hIeJ)
      rw [heq_quot hk, heq_quot hl]
    · set dJV := gdS[K, τ] (MFS[K, τ] J V)
      have hdJV_lt_top : dJV < ⊤ :=
        mvPolyGradedDepth_monomialFactor_lt_top_of_not_le hJ_homog hV_homog hJV
      obtain ⟨tn, htn⟩ := ENat.ne_top_iff_exists.mp ht_lt_top.ne
      obtain ⟨dn, hdn⟩ := ENat.ne_top_iff_exists.mp hdJV_lt_top.ne
      by_cases hd_le : dJV ≤ t
      · have hconst : ∀ {m : ℕ}, e < m →
            gdS[K, τ] (MFS[K, τ] T[e, m, I, J] T[e, m, U, V]) = dJV := fun {m} hm ↦ by
          have hHm : gdS[K, τ] (polyTowerQuotient K τ e m I U J) = t :=
            mvPolyGradedDepth_polyTowerQuotient hm hI_mono hU_mono hIeJ
          have hne : dJV ≠ gdS[K, τ] (polyTowerQuotient K τ e m I U J) + 1 := by
            rw [hHm, ← htn, ← hdn]; have : dn ≤ tn := by exact_mod_cast (hdn ▸ htn ▸ hd_le)
            exact_mod_cast (by omega : dn ≠ tn + 1)
          rw [gd_snd_eq_inf (polyTowerInl_injective hm hU_mono hUeV)
            (exact_polyTowerInl_polyTowerSnd e m I U hVJ)
            (polyTowerSnd_surjective e m I U hVJ) hne, hHm, inf_eq_left.mpr hd_le]
        rw [hconst hk, hconst hl]
      · by_cases ht0 : t = 0
        · obtain ⟨c, hc⟩ := depth_const_of_t_zero hI_mono hU_mono hUI hIeJ hVJ hUeV ht0
          rw [hc k hk, hc l hl]
        · have h1_t : 1 ≤ t := Order.one_le_iff_ne_zero.mpr ht0
          have h2_dJV : 2 ≤ dJV := by
            have h1_tn : 1 ≤ tn := by exact_mod_cast (htn ▸ h1_t)
            have htn_dn : tn < dn := by exact_mod_cast (htn ▸ hdn ▸ not_le.mp hd_le)
            rw [← hdn]; exact_mod_cast (by omega : 2 ≤ dn)
          obtain ⟨U'', V'', hrel, hU''_hom, hV''_hom, hU''_mono, hU''I, hV''J, hU''eV'', hsucc⟩ :=
            exists_regular_hyperplane_step hI_homog hU_homog hJ_homog hV_homog hI_mono hU_mono hUI
              hIeJ hVJ hUeV hi₀ hlt_i₀
              (fun i hi ↦ h1_t.trans (iInf_le _ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (e + 1))))
              h2_dJV
          rw [← hsucc hk, ← hsucc hl,
            ih U'' hrel hU''_hom hU''_mono hU''I V'' hV''_hom hV''J hU''eV'']
end InternalProofs

/-! ### 5. Noetherian induction and constancy of graded depth for `k > e` -/
section MainTheorem
/-- For monotone families `I₀ ≤ … ≤ Iₑ` and `U₀ ≤ … ≤ Uₑ` of homogeneous ideals in
`MvPolynomial τ K` and homogeneous ideals `V ≤ J` in `MvPolynomial (Option τ) K` satisfying
`Uᵢ ≤ Iᵢ` (`i ≤ e`), `Ideal.map (rename some) (I e) ≤ J`, and `Ideal.map (rename some) (U e) ≤ V`,
the graded depth of `polyTowerExtIdeal e k I J / polyTowerExtIdeal e k U V` is independent of
`k` for all `k > e`. -/
theorem mvPolyGradedDepth_polyTowerExtIdeal_eq
    {K : Type u} {τ : Type v} [Field K] [Finite τ]
    {e : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)} {J V : Ideal (MvPolynomial (Option τ) K)}
    (hI_homog : ∀ i ≤ e, (I i).IsHomogeneous (MvPolynomial.homogeneousSubmodule τ K))
    (hU_homog : ∀ i ≤ e, (U i).IsHomogeneous (MvPolynomial.homogeneousSubmodule τ K))
    (hJ_homog : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option τ) K))
    (hV_homog : V.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option τ) K))
    (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j) (hUI : ∀ i ≤ e, U i ≤ I i)
    (hIeJ : Ideal.map (MvPolynomial.rename (some : τ → Option τ)) (I e) ≤ J) (hVJ : V ≤ J)
    (hUeV : Ideal.map (MvPolynomial.rename (some : τ → Option τ)) (U e) ≤ V)
    {k l : ℕ} (hk : e < k) (hl : e < l) :
    mvPolyGradedDepth K (Option τ)
        (MonomialFactor K (Option τ) (polyTowerExtIdeal e k I J) (polyTowerExtIdeal e k U V)) =
      mvPolyGradedDepth K (Option τ)
        (MonomialFactor K (Option τ) (polyTowerExtIdeal e l I J) (polyTowerExtIdeal e l U V)) :=
  mvPolyGradedDepth_polyTowerExtIdeal_eq_aux hI_homog hU_homog hJ_homog hV_homog hI_mono hU_mono hUI
    hIeJ hVJ hUeV hk hl

/-- Under the hypotheses of `mvPolyGradedDepth_polyTowerExtIdeal_eq`, there exists a constant
`d : ℕ∞` equal to the graded depth of `polyTowerExtIdeal e k I J / polyTowerExtIdeal e k U V`
for every `k > e`. -/
theorem exists_mvPolyGradedDepth_polyTowerExtIdeal_const
    {K : Type u} {τ : Type v} [Field K] [Finite τ]
    {e : ℕ} {I U : ℕ → Ideal (MvPolynomial τ K)} {J V : Ideal (MvPolynomial (Option τ) K)}
    (hI_homog : ∀ i ≤ e, (I i).IsHomogeneous (MvPolynomial.homogeneousSubmodule τ K))
    (hU_homog : ∀ i ≤ e, (U i).IsHomogeneous (MvPolynomial.homogeneousSubmodule τ K))
    (hJ_homog : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option τ) K))
    (hV_homog : V.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option τ) K))
    (hI_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → I i ≤ I j)
    (hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ e → U i ≤ U j) (hUI : ∀ i ≤ e, U i ≤ I i)
    (hIeJ : Ideal.map (MvPolynomial.rename (some : τ → Option τ)) (I e) ≤ J) (hVJ : V ≤ J)
    (hUeV : Ideal.map (MvPolynomial.rename (some : τ → Option τ)) (U e) ≤ V) :
    ∃ d : ℕ∞, ∀ k : ℕ, e < k → mvPolyGradedDepth K (Option τ)
      (MonomialFactor K (Option τ) (polyTowerExtIdeal e k I J) (polyTowerExtIdeal e k U V)) = d :=
  ⟨_, fun _ hk ↦ mvPolyGradedDepth_polyTowerExtIdeal_eq hI_homog hU_homog hJ_homog hV_homog
    hI_mono hU_mono hUI hIeJ hVJ hUeV hk (Nat.lt_succ_self e)⟩
end MainTheorem
end Papers.arxiv_1402_5826
