module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqi Wang, Shixin Zhu, "On the Construction
   of Optimal Asymmetric Quantum Codes", arXiv:1403.7755 (v1), https://arxiv.org/abs/1403.7755.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.HermitianDual
public import PaperLib.InformationTheory.Coding.QuditCSSCode
public import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# Asymmetric Quantum Codes, Hermitian CSS Construction, and Asymmetric Singleton Bound

This module formalizes Section 3 (`main.tex:131-169`) of Liqi Wang and Shixin Zhu, *On the
Construction of Optimal Asymmetric Quantum Codes* (`arXiv:1403.7755v1`), connecting directly to
`Matrix.quditPauli`, `InformationTheory.Coding.cssCodeSubspace`, and `Submodule.hermitianDual`:

1. **Qudit Pauli error weights (`main.tex:135-158`)**:
   `pauliQuantumWeight`, `pauliXWeight`, and `pauliZWeight` for `Matrix.quditPauli α β a b` on
   `EuclideanSpace ℂ (Fin n → I → ZMod p)`.
2. **Asymmetric quantum codes (`Definition 3.1`, `main.tex:160`)**:
   `IsAsymmetricQuantumCode α β n k d_z d_x Q`, asserting that `Q` is a `(Nat.card F) ^ k`-
   dimensional `ℂ`-subspace of `EuclideanSpace ℂ (Fin n → I → ZMod p)` detecting all Pauli errors
   `quditPauli α β a b` with `hammingNorm a < d_x` and `hammingNorm b < d_z` (including the pure
   stabilizer condition `c = 0` for `(a, b) ≠ (0, 0)` when `k = 0`), together with
   `IsAsymmetricQuantumCode.corrects_pauli_errors` proving Knill–Laflamme error correction for all
   qudit-flip errors up to `(d_x - 1) / 2` and all phase-shift errors up to `(d_z - 1) / 2`.
3. **Hermitian CSS construction (`Theorem 3.2`, `main.tex:164`)**:
   via the componentwise `q`-Frobenius twist `frobTwistCode q hq C₁` (`x ↦ fun i ↦ (x i) ^ q`),
   `Submodule.hermitianDual q hq C₁ = (frobTwistCode q hq C₁).euclideanDual`, so
   `hermitianCSSCodeSubspace α β q hq C₁ C₂ := cssCodeSubspace α β (frobTwistCode q hq C₁) C₂`
   yields an asymmetric quantum code with parameters
   `[[n, k₂ + k₁ - n, asymDistZ q hq C₁ C₂ / asymDistX q hq C₁ C₂]]_{q^2}` whenever
   `Submodule.hermitianDual q hq C₁ ≤ C₂` (`hermitianCSS_isAsymmetricQuantumCode`, handling both
   `Submodule.hermitianDual q hq C₁ < C₂` and the `k = 0` pure-stabilizer case `C₁^{⊥_H} = C₂`).
4. **Asymmetric quantum Singleton bound (`Theorem 3.3`, `main.tex:168`) and MDS optimality**:
   `hermitianCSS_singleton_bound` proves `k + d_z + d_x ≤ n + 2` for every Hermitian CSS code
   with `Submodule.hermitianDual q hq C₁ ≤ C₂`, `IsOptimalAsymmetricQuantumCode` formalizes
   attainment `k + d_z + d_x = n + 2`, and `hermitianCSS_mds_exact_parameters` proves that when
   `C₁` and `C₂` are classical MDS codes (`d₁ = n - k₁ + 1`, `d₂ = n - k₂ + 1`) with
   `Submodule.hermitianDual q hq C₁ ≤ C₂`, the resulting asymmetric quantum code achieves exact
   asymmetric distances `d_z = d₂`, `d_x = d₁` and attains the asymmetric quantum Singleton bound.

## Main declarations

* `Papers.arxiv_1403_7755.pauliQuantumWeight`, `Papers.arxiv_1403_7755.pauliXWeight`,
  `Papers.arxiv_1403_7755.pauliZWeight`: quantum, `X`-, and `Z`-weights of Pauli errors.
* `Papers.arxiv_1403_7755.IsAsymmetricQuantumCode`,
  `Papers.arxiv_1403_7755.IsAsymmetricQuantumCode.corrects_pauli_errors`: Definition 3.1.
* `Papers.arxiv_1403_7755.frobTwistCode`, `Papers.arxiv_1403_7755.hermitianCSSCodeSubspace`,
  `Papers.arxiv_1403_7755.asymDistZ`, `Papers.arxiv_1403_7755.asymDistX`,
  `Papers.arxiv_1403_7755.hermitianCSS_isAsymmetricQuantumCode`: Theorem 3.2.
* `Papers.arxiv_1403_7755.hermitianCSS_singleton_bound`,
  `Papers.arxiv_1403_7755.IsOptimalAsymmetricQuantumCode`,
  `Papers.arxiv_1403_7755.hermitianCSS_mds_exact_parameters`: Theorem 3.3 and MDS optimality.

## Source correspondence

* `main.tex` (`arXiv:1403.7755v1`), Section 3:
  * Error weights (`main.tex:155-158`): `pauliQuantumWeight`, `pauliXWeight`, `pauliZWeight`.
  * Definition 3.1 (`main.tex:160`): `IsAsymmetricQuantumCode`,
    `IsAsymmetricQuantumCode.corrects_pauli_errors`.
  * Theorem 3.2 (`main.tex:164`): `hermitianCSSCodeSubspace`, `asymDistZ`, `asymDistX`,
    `hermitianCSS_isAsymmetricQuantumCode`.
  * Theorem 3.3 (`main.tex:168`): `hermitianCSS_singleton_bound`,
    `IsOptimalAsymmetricQuantumCode`, `hermitianCSS_mds_exact_parameters`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1403_7755

open TauCeti InformationTheory.Coding

/-! ### 1. Pauli error weights and Definition 3.1 -/

section AsymmetricDefinition

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I]

/-- Quantum symplectic weight `w_Q(e) = #{i | (a_i, b_i) ≠ (0, 0)}` (`main.tex:156`). -/
noncomputable def pauliQuantumWeight {n : ℕ} (a b : Fin n → F) : ℕ :=
  pauliWeight a b

/-- `X`-weight `w_X(e) = #{i | a_i ≠ 0}` of a qudit-flip error (`main.tex:157`). -/
def pauliXWeight [DecidableEq F] {n : ℕ} (a : Fin n → F) : ℕ :=
  hammingNorm a

/-- `Z`-weight `w_Z(e) = #{i | b_i ≠ 0}` of a phase-shift error (`main.tex:158`). -/
def pauliZWeight [DecidableEq F] {n : ℕ} (b : Fin n → F) : ℕ :=
  hammingNorm b

/-- **Definition 3.1 (`main.tex:160`)**: a subspace
`Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))` is a `|F|`-ary asymmetric quantum code
with parameters `[[n, k, d_z / d_x]]_{|F|}` (`1 ≤ d_z`, `1 ≤ d_x`) if `Module.finrank ℂ Q =
(Nat.card F) ^ k` and `Q` satisfies the Knill–Laflamme detection condition for every multi-qudit
Pauli operator `Matrix.quditPauli α β a b` with `hammingNorm a < d_x` and `hammingNorm b < d_z`
(together with the standard pure-stabilizer distance condition `c = 0` for non-identity low-weight
errors when `k = 0`). -/
def IsAsymmetricQuantumCode [DecidableEq F]
    (α β : Module.Basis I (ZMod p) F) (n k d_z d_x : ℕ)
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) : Prop :=
  1 ≤ d_z ∧ 1 ≤ d_x ∧
  Module.finrank ℂ Q = (Nat.card F) ^ k ∧
  ∀ a b : Fin n → F, hammingNorm a < d_x → hammingNorm b < d_z →
    ∃ c : ℂ, (k = 0 → (a, b) ≠ (0, 0) → c = 0) ∧
      ∀ ψ₁ ∈ Q, ∀ ψ₂ ∈ Q,
        inner ℂ ψ₁ (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂) = c * inner ℂ ψ₁ ψ₂

omit [Finite F] in
/-- Definitional expansion of `IsAsymmetricQuantumCode`. -/
theorem isAsymmetricQuantumCode_def [DecidableEq F]
    (α β : Module.Basis I (ZMod p) F) (n k d_z d_x : ℕ)
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) :
    IsAsymmetricQuantumCode α β n k d_z d_x Q ↔
      1 ≤ d_z ∧ 1 ≤ d_x ∧
      Module.finrank ℂ Q = (Nat.card F) ^ k ∧
      ∀ a b : Fin n → F, hammingNorm a < d_x → hammingNorm b < d_z →
        ∃ c : ℂ, (k = 0 → (a, b) ≠ (0, 0) → c = 0) ∧
          ∀ ψ₁ ∈ Q, ∀ ψ₂ ∈ Q,
            inner ℂ ψ₁ (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂) =
              c * inner ℂ ψ₁ ψ₂ := by
  rfl

/-- **Error-correction consequence of Definition 3.1 (`main.tex:160`)**: any
`[[n, k, d_z / d_x]]_{|F|}` asymmetric quantum code `Q` corrects all Pauli errors
`E₁ = quditPauli α β a₁ b₁`, `E₂ = quditPauli α β a₂ b₂` with `hammingNorm a₁, hammingNorm a₂ ≤
(d_x - 1) / 2` and `hammingNorm b₁, hammingNorm b₂ ≤ (d_z - 1) / 2` in the Knill–Laflamme
sense (`E₁ᴴ * E₂` acts as a scalar on `Q`, with `c = 0` when `k = 0` and `(a₁, b₁) ≠ (a₂, b₂)`). -/
theorem IsAsymmetricQuantumCode.corrects_pauli_errors [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {n k d_z d_x : ℕ} {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))}
    (hQ : IsAsymmetricQuantumCode α β n k d_z d_x Q)
    {a₁ b₁ a₂ b₂ : Fin n → F}
    (ha₁ : hammingNorm a₁ ≤ (d_x - 1) / 2) (ha₂ : hammingNorm a₂ ≤ (d_x - 1) / 2)
    (hb₁ : hammingNorm b₁ ≤ (d_z - 1) / 2) (hb₂ : hammingNorm b₂ ≤ (d_z - 1) / 2) :
    ∃ c : ℂ, ∀ ψ₁ ∈ Q, ∀ ψ₂ ∈ Q,
      inner ℂ ψ₁
        (Matrix.toEuclideanLin
          ((Matrix.quditPauli α β a₁ b₁)ᴴ * Matrix.quditPauli α β a₂ b₂) ψ₂) =
        c * inner ℂ ψ₁ ψ₂ := by
  rcases hQ with ⟨hdz, hdx, _, hkl⟩
  have hdiff_a : hammingNorm (a₂ - a₁) < d_x := by
    have htri : hammingNorm (a₂ - a₁) ≤ hammingNorm a₂ + hammingNorm a₁ := by
      simpa [sub_eq_add_neg] using hammingNorm_add_le a₂ (-a₁)
    omega
  have hdiff_b : hammingNorm (b₂ - b₁) < d_z := by
    have htri : hammingNorm (b₂ - b₁) ≤ hammingNorm b₂ + hammingNorm b₁ := by
      simpa [sub_eq_add_neg] using hammingNorm_add_le b₂ (-b₁)
    omega
  obtain ⟨c₀, _, hc₀⟩ := hkl (a₂ - a₁) (b₂ - b₁) hdiff_a hdiff_b
  let φ : ZMod p :=
    Matrix.quditSymplecticTrace p a₁ b₁ + Matrix.quditSymplecticTrace p a₂ (-b₁)
  refine ⟨WeylHeisenberg.rootOfUnity φ * c₀, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
  have hprod : (Matrix.quditPauli α β a₁ b₁)ᴴ * Matrix.quditPauli α β a₂ b₂ =
      WeylHeisenberg.rootOfUnity φ • Matrix.quditPauli α β (a₂ - a₁) (b₂ - b₁) := by
    rw [Matrix.quditPauli_conjTranspose hαβ, Matrix.smul_mul, Matrix.quditPauli_mul hαβ,
      smul_smul, ← WeylHeisenberg.rootOfUnity_add]
    have ha_eq : -a₁ + a₂ = a₂ - a₁ := by abel
    have hb_eq : -b₁ + b₂ = b₂ - b₁ := by abel
    dsimp only [φ]
    rw [ha_eq, hb_eq]
  rw [hprod, map_smul, LinearMap.smul_apply, inner_smul_right, hc₀ ψ₁ hψ₁ ψ₂ hψ₂]
  ring

/-- When `k = 0` (`dim Q = 1`), distinct correctable Pauli errors `(a₁, b₁) ≠ (a₂, b₂)` map `Q`
to mutually orthogonal subspaces (`⟨ψ₁, E₁ᴴ E₂ ψ₂⟩ = 0`). -/
theorem IsAsymmetricQuantumCode.corrects_pauli_errors_of_ne [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {n d_z d_x : ℕ} {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))}
    (hQ : IsAsymmetricQuantumCode α β n 0 d_z d_x Q)
    {a₁ b₁ a₂ b₂ : Fin n → F} (hne : (a₁, b₁) ≠ (a₂, b₂))
    (ha₁ : hammingNorm a₁ ≤ (d_x - 1) / 2) (ha₂ : hammingNorm a₂ ≤ (d_x - 1) / 2)
    (hb₁ : hammingNorm b₁ ≤ (d_z - 1) / 2) (hb₂ : hammingNorm b₂ ≤ (d_z - 1) / 2) :
    ∀ ψ₁ ∈ Q, ∀ ψ₂ ∈ Q,
      inner ℂ ψ₁
        (Matrix.toEuclideanLin
          ((Matrix.quditPauli α β a₁ b₁)ᴴ * Matrix.quditPauli α β a₂ b₂) ψ₂) = 0 := by
  rcases hQ with ⟨hdz, hdx, _, hkl⟩
  have hdiff_a : hammingNorm (a₂ - a₁) < d_x := by
    have htri : hammingNorm (a₂ - a₁) ≤ hammingNorm a₂ + hammingNorm a₁ := by
      simpa [sub_eq_add_neg] using hammingNorm_add_le a₂ (-a₁)
    omega
  have hdiff_b : hammingNorm (b₂ - b₁) < d_z := by
    have htri : hammingNorm (b₂ - b₁) ≤ hammingNorm b₂ + hammingNorm b₁ := by
      simpa [sub_eq_add_neg] using hammingNorm_add_le b₂ (-b₁)
    omega
  have hdiff_ne : (a₂ - a₁, b₂ - b₁) ≠ (0, 0) := by
    intro h0
    apply hne
    have ha : a₂ - a₁ = 0 := congrArg Prod.fst h0
    have hb : b₂ - b₁ = 0 := congrArg Prod.snd h0
    exact Prod.ext (sub_eq_zero.mp ha).symm (sub_eq_zero.mp hb).symm
  obtain ⟨c₀, hc₀_pure, hc₀⟩ := hkl (a₂ - a₁) (b₂ - b₁) hdiff_a hdiff_b
  have hc0 : c₀ = 0 := hc₀_pure rfl hdiff_ne
  let φ : ZMod p :=
    Matrix.quditSymplecticTrace p a₁ b₁ + Matrix.quditSymplecticTrace p a₂ (-b₁)
  intro ψ₁ hψ₁ ψ₂ hψ₂
  have hprod : (Matrix.quditPauli α β a₁ b₁)ᴴ * Matrix.quditPauli α β a₂ b₂ =
      WeylHeisenberg.rootOfUnity φ • Matrix.quditPauli α β (a₂ - a₁) (b₂ - b₁) := by
    rw [Matrix.quditPauli_conjTranspose hαβ, Matrix.smul_mul, Matrix.quditPauli_mul hαβ,
      smul_smul, ← WeylHeisenberg.rootOfUnity_add]
    have ha_eq : -a₁ + a₂ = a₂ - a₁ := by abel
    have hb_eq : -b₁ + b₂ = b₂ - b₁ := by abel
    dsimp only [φ]
    rw [ha_eq, hb_eq]
  rw [hprod, map_smul, LinearMap.smul_apply, inner_smul_right, hc₀ ψ₁ hψ₁ ψ₂ hψ₂, hc0,
    zero_mul, mul_zero]

end AsymmetricDefinition

/-! ### 2. Frobenius twist and Hermitian CSS construction (Theorem 3.2) -/

section FrobeniusTwist

variable {F : Type*} [Field F] [Finite F]

/-- Componentwise `q`-Frobenius map `x ↦ (fun i ↦ (x i) ^ q)` on `Fin n → F`. -/
def frobTwistVec (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ} (x : Fin n → F) : Fin n → F :=
  fun i ↦ FiniteField.qFrobeniusEquiv F q hq (x i)

@[simp]
theorem frobTwistVec_apply (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ} (x : Fin n → F) (i : Fin n) :
    frobTwistVec q hq x i = FiniteField.qFrobeniusEquiv F q hq (x i) := by
  rfl

@[simp]
theorem frobTwistVec_involutive (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ} (x : Fin n → F) :
    frobTwistVec q hq (frobTwistVec q hq x) = x := by
  ext i
  exact FiniteField.qFrobeniusEquiv_involutive hq (x i)

theorem hammingNorm_frobTwistVec [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    (x : Fin n → F) :
    hammingNorm (frobTwistVec q hq x) = hammingNorm x := by
  refine hammingNorm_eq_hammingNorm_of_support_eq ?_
  ext i
  simp only [Function.mem_support, ne_eq, frobTwistVec_apply, map_eq_zero]

/-- Componentwise `q`-Frobenius twist of a linear code `C : LinearCode F (Fin n)`. -/
def frobTwistCode (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ} (C : LinearCode F (Fin n)) :
    LinearCode F (Fin n) where
  carrier := {u | frobTwistVec q hq u ∈ C}
  add_mem' {u v} hu hv := by
    change frobTwistVec q hq (u + v) ∈ C
    have hadd : frobTwistVec q hq (u + v) = frobTwistVec q hq u + frobTwistVec q hq v := by
      ext i
      simp only [frobTwistVec_apply, Pi.add_apply, map_add]
    rw [hadd]
    exact C.add_mem hu hv
  zero_mem' := by
    change frobTwistVec q hq (0 : Fin n → F) ∈ C
    have hz : frobTwistVec q hq (0 : Fin n → F) = 0 := by
      ext i
      simp only [frobTwistVec_apply, Pi.zero_apply, map_zero]
    rw [hz]
    exact C.zero_mem
  smul_mem' c {u} hu := by
    change frobTwistVec q hq (c • u) ∈ C
    have hsmul : frobTwistVec q hq (c • u) =
        FiniteField.qFrobeniusEquiv F q hq c • frobTwistVec q hq u := by
      ext i
      simp only [frobTwistVec_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [hsmul]
    exact C.smul_mem _ hu

@[simp]
theorem mem_frobTwistCode (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ} {C : LinearCode F (Fin n)}
    {u : Fin n → F} :
    u ∈ frobTwistCode q hq C ↔ frobTwistVec q hq u ∈ C :=
  Iff.rfl

@[simp]
theorem frobTwistCode_frobTwistCode (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    (C : LinearCode F (Fin n)) :
    frobTwistCode q hq (frobTwistCode q hq C) = C := by
  ext u
  simp

theorem finrank_frobTwistCode (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    (C : LinearCode F (Fin n)) :
    Module.finrank F (frobTwistCode q hq C) = Module.finrank F C := by
  let e : frobTwistCode q hq C ≃ C :=
    { toFun := fun u ↦ ⟨frobTwistVec q hq u.1, u.2⟩
      invFun := fun v ↦ ⟨frobTwistVec q hq v.1, by simp [v.2]⟩
      left_inv := fun u ↦ Subtype.ext (frobTwistVec_involutive q hq u.1)
      right_inv := fun v ↦ Subtype.ext (frobTwistVec_involutive q hq v.1) }
  have hcard : Nat.card (frobTwistCode q hq C) = Nat.card C := Nat.card_congr e
  rw [Module.natCard_eq_pow_finrank (K := F) (V := frobTwistCode q hq C),
    Module.natCard_eq_pow_finrank (K := F) (V := C)] at hcard
  have h1 : 1 < Nat.card F := by
    rw [hq]
    have := FiniteField.one_lt_of_natCard_eq_sq hq
    nlinarith
  exact Nat.pow_right_injective h1 hcard

/-- Exact duality bridge: `Submodule.hermitianDual q hq C = (frobTwistCode q hq C).euclideanDual`.
-/
theorem hermitianDual_eq_euclideanDual_frobTwistCode (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    (C : LinearCode F (Fin n)) :
    Submodule.hermitianDual q hq C = (frobTwistCode q hq C).euclideanDual := by
  ext y
  rw [Submodule.mem_hermitianDual', Submodule.mem_euclideanDual]
  constructor
  · intro hy u hu
    have h := hy (frobTwistVec q hq u) hu
    rw [dotProduct]
    rw [CodingTheory.hermitianInner_def] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [frobTwistVec]
    rw [← FiniteField.qFrobeniusEquiv_apply hq, FiniteField.qFrobeniusEquiv_involutive hq]
  · intro hy x hx
    have hx' : frobTwistVec q hq x ∈ frobTwistCode q hq C := by simp [hx]
    have h := hy (frobTwistVec q hq x) hx'
    rw [CodingTheory.hermitianInner_def]
    rw [dotProduct] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [frobTwistVec]
    rw [← FiniteField.qFrobeniusEquiv_apply hq]

theorem frobTwistCode_hermitianDual_eq_euclideanDual (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    (C : LinearCode F (Fin n)) :
    frobTwistCode q hq (Submodule.hermitianDual q hq C) = C.euclideanDual := by
  rw [hermitianDual_eq_euclideanDual_frobTwistCode]
  ext u
  rw [mem_frobTwistCode, Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
  constructor
  · intro hu x hx
    have hx' : frobTwistVec q hq x ∈ frobTwistCode q hq C := by simp [hx]
    have h := hu (frobTwistVec q hq x) hx'
    have hmap := congrArg (FiniteField.qFrobeniusEquiv F q hq) h
    rw [dotProduct] at hmap ⊢
    rw [map_sum, map_zero] at hmap
    refine Eq.trans ?_ hmap
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [frobTwistVec]
    rw [map_mul, FiniteField.qFrobeniusEquiv_involutive hq,
      FiniteField.qFrobeniusEquiv_involutive hq]
  · intro hu v hv
    have h := hu (frobTwistVec q hq v) hv
    have hmap := congrArg (FiniteField.qFrobeniusEquiv F q hq) h
    rw [dotProduct] at hmap ⊢
    rw [map_sum, map_zero] at hmap
    refine Eq.trans ?_ hmap
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [frobTwistVec]
    rw [map_mul, FiniteField.qFrobeniusEquiv_involutive hq]

theorem hermitianDual_le_iff_euclideanDual_le_frobTwistCode (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} :
    Submodule.hermitianDual q hq C₁ ≤ C₂ ↔ C₂.euclideanDual ≤ frobTwistCode q hq C₁ := by
  rw [hermitianDual_eq_euclideanDual_frobTwistCode]
  exact ⟨fun h ↦ (Submodule.euclideanDual_le_euclideanDual_iff.mpr h).trans_eq
      (Submodule.euclideanDual_euclideanDual _),
    fun h ↦ (Submodule.euclideanDual_le_euclideanDual_iff.mpr h).trans_eq
      (Submodule.euclideanDual_euclideanDual _)⟩

/-- Asymmetric `Z`-distance `d_z`: `wt(C₂ \ C₁^{⊥_H})` when `C₁^{⊥_H} ≠ C₂`, and the pure-code
minimum distance `wt(C₂ \ {0})` (or `n + 1` when `C₂ = ⊥`) at the `k = 0` boundary `C₁^{⊥_H} = C₂`
(`main.tex:164`). -/
@[expose] noncomputable def asymDistZ [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) : ℕ :=
  if Submodule.hermitianDual q hq C₁ = C₂ then
    if C₂ = ⊥ then n + 1 else Set.hammingMinDist (C₂ : Set (Fin n → F))
  else
    sInf (hammingNorm ''
      ((C₂ : Set (Fin n → F)) \ (Submodule.hermitianDual q hq C₁ : Set (Fin n → F))))

/-- Asymmetric `X`-distance `d_x`: `wt(C₁ \ C₂^{⊥_H})` when `C₂^{⊥_H} ≠ C₁`, and the pure-code
minimum distance `wt(C₁ \ {0})` (or `n + 1` when `C₁ = ⊥`) at the `k = 0` boundary `C₂^{⊥_H} = C₁`
(`main.tex:164`). -/
@[expose] noncomputable def asymDistX [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) : ℕ :=
  if Submodule.hermitianDual q hq C₂ = C₁ then
    if C₁ = ⊥ then n + 1 else Set.hammingMinDist (C₁ : Set (Fin n → F))
  else
    sInf (hammingNorm ''
      ((C₁ : Set (Fin n → F)) \ (Submodule.hermitianDual q hq C₂ : Set (Fin n → F))))

theorem asymDistZ_eq_asymDistX_swap [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) :
    asymDistZ q hq C₁ C₂ = asymDistX q hq C₂ C₁ := by
  rfl

theorem hermitianDual_swap_le (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (hle : Submodule.hermitianDual q hq C₁ ≤ C₂) :
    Submodule.hermitianDual q hq C₂ ≤ C₁ := by
  have hcomm := Submodule.hermitianDual_antitone hq hle
  rwa [Submodule.hermitianDual_hermitianDual] at hcomm

theorem hermitianDual_swap_lt (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (hlt : Submodule.hermitianDual q hq C₁ < C₂) :
    Submodule.hermitianDual q hq C₂ < C₁ := by
  have hle : Submodule.hermitianDual q hq C₂ ≤ C₁ := hermitianDual_swap_le q hq (le_of_lt hlt)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h := congrArg (Submodule.hermitianDual q hq) heq
  rw [Submodule.hermitianDual_hermitianDual] at h
  exact (ne_of_lt hlt) h.symm

theorem hermitianDual_swap_eq_iff (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} :
    Submodule.hermitianDual q hq C₂ = C₁ ↔ Submodule.hermitianDual q hq C₁ = C₂ := by
  constructor <;> intro h <;> have h' := congrArg (Submodule.hermitianDual q hq) h <;>
    simpa [Submodule.hermitianDual_hermitianDual] using h'.symm

theorem asymDistZ_eq_of_lt [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (hlt : Submodule.hermitianDual q hq C₁ < C₂) :
    asymDistZ q hq C₁ C₂ =
      sInf (hammingNorm ''
        ((C₂ : Set (Fin n → F)) \ (Submodule.hermitianDual q hq C₁ : Set (Fin n → F)))) := by
  simp only [asymDistZ, hlt.ne, ↓reduceIte]

theorem asymDistX_eq_of_lt [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (hlt : Submodule.hermitianDual q hq C₁ < C₂) :
    asymDistX q hq C₁ C₂ =
      sInf (hammingNorm ''
        ((C₁ : Set (Fin n → F)) \ (Submodule.hermitianDual q hq C₂ : Set (Fin n → F)))) := by
  simp only [asymDistX, (hermitianDual_swap_lt q hq hlt).ne, ↓reduceIte]

theorem asymDistZ_eq_of_eq [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (heq : Submodule.hermitianDual q hq C₁ = C₂) :
    asymDistZ q hq C₁ C₂ =
      if C₂ = ⊥ then n + 1 else Set.hammingMinDist (C₂ : Set (Fin n → F)) := by
  simp only [asymDistZ, heq, ↓reduceIte]

theorem asymDistX_eq_of_eq [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (heq : Submodule.hermitianDual q hq C₁ = C₂) :
    asymDistX q hq C₁ C₂ =
      if C₁ = ⊥ then n + 1 else Set.hammingMinDist (C₁ : Set (Fin n → F)) := by
  simp only [asymDistX, (hermitianDual_swap_eq_iff q hq).mpr heq, ↓reduceIte]

theorem hermitianDual_lt_iff_finrank (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (hle : Submodule.hermitianDual q hq C₁ ≤ C₂) :
    Submodule.hermitianDual q hq C₁ < C₂ ↔ n < Module.finrank F C₁ + Module.finrank F C₂ := by
  have hsum := Submodule.finrank_add_finrank_hermitianDual hq C₁
  rw [Fintype.card_fin] at hsum
  constructor
  · intro hlt
    have hlt_fr := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · intro hgt
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hfr := congrArg (fun M : Submodule F (Fin n → F) ↦ Module.finrank F M) heq
    omega

theorem one_le_asymDistZ_of_hermitianDual_lt [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hlt : Submodule.hermitianDual q hq C₁ < C₂) :
    1 ≤ asymDistZ q hq C₁ C₂ := by
  obtain ⟨v, hv₂, hv_not⟩ := Set.not_subset.mp (not_le_of_gt hlt)
  have hne : (hammingNorm ''
      ((C₂ : Set (Fin n → F)) \ (Submodule.hermitianDual q hq C₁ : Set (Fin n → F)))).Nonempty :=
    ⟨hammingNorm v, v, ⟨hv₂, hv_not⟩, rfl⟩
  obtain ⟨w, ⟨_, hw_not⟩, hw_eq⟩ := Nat.sInf_mem hne
  have hw0 : w ≠ 0 := fun h0 ↦ hw_not (h0 ▸ (Submodule.hermitianDual q hq C₁).zero_mem)
  rw [asymDistZ_eq_of_lt q hq hlt, ← hw_eq]
  exact hammingNorm_pos_iff.mpr hw0

theorem one_le_asymDistX_of_hermitianDual_lt [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hlt : Submodule.hermitianDual q hq C₁ < C₂) :
    1 ≤ asymDistX q hq C₁ C₂ :=
  one_le_asymDistZ_of_hermitianDual_lt q hq (hermitianDual_swap_lt q hq hlt)

theorem one_le_asymDistZ_of_hermitianDual_le [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hle : Submodule.hermitianDual q hq C₁ ≤ C₂) :
    1 ≤ asymDistZ q hq C₁ C₂ := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [asymDistZ_eq_of_eq q hq heq]
    split_ifs with hbot
    · omega
    · have hnt : (C₂ : Set (Fin n → F)).Nontrivial := by
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        exact ⟨x, hx, 0, C₂.zero_mem, hx0⟩
      exact Set.hammingMinDist_pos_iff.mpr hnt
  · exact one_le_asymDistZ_of_hermitianDual_lt q hq hlt

theorem one_le_asymDistX_of_hermitianDual_le [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hle : Submodule.hermitianDual q hq C₁ ≤ C₂) :
    1 ≤ asymDistX q hq C₁ C₂ :=
  one_le_asymDistZ_of_hermitianDual_le q hq (hermitianDual_swap_le q hq hle)

theorem asymDistZ_le_of_hermitianDual_lt [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hlt : Submodule.hermitianDual q hq C₁ < C₂) :
    asymDistZ q hq C₁ C₂ ≤ n := by
  obtain ⟨v, hv₂, hv_not⟩ := Set.not_subset.mp (not_le_of_gt hlt)
  have hle : asymDistZ q hq C₁ C₂ ≤ hammingNorm v := by
    rw [asymDistZ_eq_of_lt q hq hlt]
    exact Nat.sInf_le ⟨v, ⟨hv₂, hv_not⟩, rfl⟩
  have hwt_le : hammingNorm v ≤ n := by
    simpa [hammingNorm] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0))
  exact hle.trans hwt_le

theorem asymDistX_le_of_hermitianDual_lt [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hlt : Submodule.hermitianDual q hq C₁ < C₂) :
    asymDistX q hq C₁ C₂ ≤ n :=
  asymDistZ_le_of_hermitianDual_lt q hq (hermitianDual_swap_lt q hq hlt)

theorem hammingMinDist_le_asymDistZ [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hle : Submodule.hermitianDual q hq C₁ ≤ C₂) :
    Set.hammingMinDist (C₂ : Set (Fin n → F)) ≤ asymDistZ q hq C₁ C₂ := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [asymDistZ_eq_of_eq q hq heq]
    split_ifs with hbot
    · simp [hbot]
    · exact le_rfl
  · obtain ⟨v, hv₂, hv_not⟩ := Set.not_subset.mp (not_le_of_gt hlt)
    have hne : (hammingNorm ''
        ((C₂ : Set (Fin n → F)) \ (Submodule.hermitianDual q hq C₁ : Set (Fin n → F)))).Nonempty :=
      ⟨hammingNorm v, v, ⟨hv₂, hv_not⟩, rfl⟩
    obtain ⟨w, ⟨hw₂, hw_not⟩, hw_eq⟩ := Nat.sInf_mem hne
    rw [asymDistZ_eq_of_lt q hq hlt, ← hw_eq]
    exact Set.hammingMinDist_le_hammingNorm C₂.zero_mem hw₂
      (fun h0 ↦ hw_not (h0 ▸ (Submodule.hermitianDual q hq C₁).zero_mem))

theorem hammingMinDist_le_asymDistX [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hle : Submodule.hermitianDual q hq C₁ ≤ C₂) :
    Set.hammingMinDist (C₁ : Set (Fin n → F)) ≤ asymDistX q hq C₁ C₂ :=
  hammingMinDist_le_asymDistZ q hq (hermitianDual_swap_le q hq hle)

end FrobeniusTwist

section HermitianCSSTheorem

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I]

/-- The Hermitian CSS quantum code subspace
`cssCodeSubspace α β (frobTwistCode q hq C₁) C₂` (`Theorem 3.2`, `main.tex:164`). -/
@[expose] noncomputable def hermitianCSSCodeSubspace (α β : Module.Basis I (ZMod p) F)
    (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ} (C₁ C₂ : LinearCode F (Fin n)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p)) :=
  cssCodeSubspace α β (frobTwistCode q hq C₁) C₂

/-- Definitional expansion of `hermitianCSSCodeSubspace`. -/
theorem hermitianCSSCodeSubspace_def (α β : Module.Basis I (ZMod p) F)
    (q : ℕ) (hq : Nat.card F = q ^ 2) {n : ℕ} (C₁ C₂ : LinearCode F (Fin n)) :
    hermitianCSSCodeSubspace α β q hq C₁ C₂ = cssCodeSubspace α β (frobTwistCode q hq C₁) C₂ :=
  rfl

omit [Finite F] in
private lemma quditSymplecticTrace_eq_trace_dot {n : ℕ} (a b : Fin n → F) :
    Matrix.quditSymplecticTrace p a b = Algebra.trace (ZMod p) F (a ⬝ᵥ b) := by
  rw [Matrix.quditSymplecticTrace_def, ← map_sum]
  rfl

private lemma toEuclideanLin_quditPauli_repr
    {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {n : ℕ} (a b y : Fin n → F)
    (ψ : EuclideanSpace ℂ (Fin n → I → ZMod p)) :
    (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ) (fun j ↦ α.repr (y j)) =
      WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b (y - a)) *
        ψ (fun j ↦ α.repr ((y - a) j)) := by
  classical
  let _ := Fintype.ofFinite F
  let e : (Fin n → F) ≃ (Fin n → I → ZMod p) :=
    Equiv.piCongrRight fun _ ↦ α.repr.toEquiv.trans Finsupp.equivFunOnFinite
  have he_apply : ∀ z : Fin n → F, e z = fun j ↦ (α.repr (z j) : I → ZMod p) := fun _ ↦ rfl
  change (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ) (e y) =
    WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p b (y - a)) * ψ (e (y - a))
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    ← e.sum_comp, Finset.sum_eq_single (y - a)]
  · have h := Matrix.quditPauli_repr_apply hαβ a b y (y - a)
    have hsub : y = (y - a) + a := by abel
    rw [ite_eq_left hsub] at h
    rw [he_apply y, he_apply (y - a)]
    exact congrArg (· * ψ.ofLp (fun j ↦ (α.repr ((y - a) j) : I → ZMod p))) h
  · intro x _ hxne
    have h := Matrix.quditPauli_repr_apply hαβ a b y x
    have hne : y ≠ x + a := fun heq ↦ hxne (by linear_combination heq.symm)
    rw [ite_eq_right hne, ← he_apply y, ← he_apply x] at h
    change Matrix.quditPauli α β a b (e y) (e x) * ψ.ofLp (e x) = 0
    rw [h, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ (y - a)) hnot

/-- **Theorem 3.2 (`main.tex:164`, Hermitian CSS construction)**: if `C₁, C₂ : LinearCode F (Fin n)`
over a finite field `F` with `Nat.card F = q ^ 2` satisfy `Submodule.hermitianDual q hq C₁ ≤ C₂`,
then `hermitianCSSCodeSubspace α β q hq C₁ C₂` is an asymmetric quantum code with parameters
`[[n, k₂ + k₁ - n, asymDistZ q hq C₁ C₂ / asymDistX q hq C₁ C₂]]_{q^2}` (including the pure
`k = 0` boundary `C₁^{⊥_H} = C₂`). -/
theorem hermitianCSS_isAsymmetricQuantumCode [DecidableEq F]
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {q n : ℕ} (hq : Nat.card F = q ^ 2) {C₁ C₂ : LinearCode F (Fin n)}
    (hle : Submodule.hermitianDual q hq C₁ ≤ C₂) :
    IsAsymmetricQuantumCode α β n
      (Module.finrank F C₂ + Module.finrank F C₁ - n)
      (asymDistZ q hq C₁ C₂) (asymDistX q hq C₁ C₂)
      (hermitianCSSCodeSubspace α β q hq C₁ C₂) := by
  let _ := Fintype.ofFinite F
  have hsub : C₂.euclideanDual ≤ frobTwistCode q hq C₁ :=
    (hermitianDual_le_iff_euclideanDual_le_frobTwistCode q hq).mp hle
  refine ⟨one_le_asymDistZ_of_hermitianDual_le q hq hle,
    one_le_asymDistX_of_hermitianDual_le q hq hle, ?_, ?_⟩
  · change Module.finrank ℂ (cssCodeSubspace α β (frobTwistCode q hq C₁) C₂) =
      Nat.card F ^ (Module.finrank F C₂ + Module.finrank F C₁ - n)
    rw [finrank_cssCodeSubspace hαβ hsub, Nat.card_eq_fintype_card, finrank_frobTwistCode,
      Fintype.card_fin, add_comm (Module.finrank F C₁)]
  · intro a b ha hb
    let e : (Fin n → F) ≃ (Fin n → I → ZMod p) :=
      Equiv.piCongrRight fun _ ↦ α.repr.toEquiv.trans Finsupp.equivFunOnFinite
    by_cases ha₁ : a ∈ frobTwistCode q hq C₁
    · by_cases hb₂ : b ∈ C₂
      · rcases eq_or_lt_of_le hle with heq | hlt
        · have ha0 : a = 0 := by
            have haf : frobTwistVec q hq a ∈ C₁ := ha₁
            have haf0 : frobTwistVec q hq a = 0 := by
              by_cases hC₁ : C₁ = ⊥
              · rw [hC₁] at haf
                exact haf
              · by_contra hne
                have hmin : Set.hammingMinDist (C₁ : Set (Fin n → F)) ≤
                    hammingNorm (frobTwistVec q hq a) :=
                  Set.hammingMinDist_le_hammingNorm C₁.zero_mem haf hne
                rw [asymDistX_eq_of_eq q hq heq] at ha
                simp only [hC₁, ↓reduceIte] at ha
                rw [hammingNorm_frobTwistVec] at hmin
                omega
            have hz : frobTwistVec q hq (0 : Fin n → F) = 0 := by
              ext i
              simp only [frobTwistVec_apply, Pi.zero_apply, map_zero]
            have ha0' := congrArg (frobTwistVec q hq) haf0
            rwa [frobTwistVec_involutive, hz] at ha0'
          have hb0 : b = 0 := by
            by_cases hC₂ : C₂ = ⊥
            · rw [hC₂] at hb₂
              exact hb₂
            · by_contra hne
              have hmin : Set.hammingMinDist (C₂ : Set (Fin n → F)) ≤ hammingNorm b :=
                Set.hammingMinDist_le_hammingNorm C₂.zero_mem hb₂ hne
              rw [asymDistZ_eq_of_eq q hq heq] at hb
              simp only [hC₂, ↓reduceIte] at hb
              omega
          refine ⟨1, fun _ hne ↦ absurd (Prod.ext ha0 hb0) hne, fun ψ₁ _ ψ₂ _ ↦ ?_⟩
          rw [ha0, hb0, Matrix.quditPauli_zero_zero, Matrix.toLpLin_one, LinearMap.id_apply,
            one_mul]
        · have hk_ne : Module.finrank F C₂ + Module.finrank F C₁ - n ≠ 0 := by
            have hgt := (hermitianDual_lt_iff_finrank q hq hle).mp hlt
            omega
          refine ⟨1, fun hk0 ↦ absurd hk0 hk_ne, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
          have ha_not_diff : frobTwistVec q hq a ∉
              ((C₁ : Set (Fin n → F)) \ (Submodule.hermitianDual q hq C₂ : Set (Fin n → F))) := by
            rintro ⟨_, hnot⟩
            have hle_x : asymDistX q hq C₁ C₂ ≤ hammingNorm a := by
              rw [asymDistX_eq_of_lt q hq hlt, ← hammingNorm_frobTwistVec q hq a]
              exact Nat.sInf_le ⟨frobTwistVec q hq a, ⟨ha₁, hnot⟩, rfl⟩
            omega
          have ha_hdual : frobTwistVec q hq a ∈ Submodule.hermitianDual q hq C₂ := by
            by_contra hnot
            exact ha_not_diff ⟨ha₁, hnot⟩
          have ha_edual : a ∈ C₂.euclideanDual := by
            rw [← frobTwistCode_hermitianDual_eq_euclideanDual q hq C₂, mem_frobTwistCode]
            simpa only [frobTwistVec_involutive q hq a] using ha_hdual
          have hb_not_diff : b ∉
              ((C₂ : Set (Fin n → F)) \ (Submodule.hermitianDual q hq C₁ : Set (Fin n → F))) := by
            rintro ⟨_, hnot⟩
            have hle_z : asymDistZ q hq C₁ C₂ ≤ hammingNorm b := by
              rw [asymDistZ_eq_of_lt q hq hlt]
              exact Nat.sInf_le ⟨b, ⟨hb₂, hnot⟩, rfl⟩
            omega
          have hb_edual : b ∈ (frobTwistCode q hq C₁).euclideanDual := by
            rw [← hermitianDual_eq_euclideanDual_frobTwistCode q hq C₁]
            by_contra hnot
            exact hb_not_diff ⟨hb₂, hnot⟩
          have hfix : Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂ = ψ₂ := by
            have hmul : Matrix.quditPauli α β a 0 * Matrix.quditPauli α β 0 b =
                Matrix.quditPauli α β a b := by
              rw [Matrix.quditPauli_mul hαβ, Matrix.quditSymplecticTrace_zero_left,
                WeylHeisenberg.rootOfUnity_zero, one_smul, add_zero, zero_add]
            rw [← hmul, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
              ((mem_cssCodeSubspace_iff α β (frobTwistCode q hq C₁) C₂).mp hψ₂).2 b hb_edual,
              ((mem_cssCodeSubspace_iff α β (frobTwistCode q hq C₁) C₂).mp hψ₂).1 a ha_edual]
          rw [hfix, one_mul]
      · refine ⟨0, fun _ _ ↦ rfl, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
        rw [zero_mul]
        have hb_not_ddual : b ∉ C₂.euclideanDual.euclideanDual := by
          rwa [Submodule.euclideanDual_euclideanDual]
        rw [Submodule.mem_euclideanDual] at hb_not_ddual
        push Not at hb_not_ddual
        obtain ⟨d₀, hd₀, hdot⟩ := hb_not_ddual
        have hnd : ¬ ∀ t : F, Algebra.trace (ZMod p) F (t * (d₀ ⬝ᵥ b)) = 0 := fun hall ↦
          hdot ((traceForm_nondegenerate (ZMod p) F).2 (d₀ ⬝ᵥ b) fun t ↦ by
            simpa [Algebra.traceForm_apply] using hall t)
        obtain ⟨t, ht⟩ := not_forall.mp hnd
        let d : Fin n → F := t • d₀
        have hd : d ∈ C₂.euclideanDual := C₂.euclideanDual.smul_mem t hd₀
        have htr : Matrix.quditSymplecticTrace p d b ≠ 0 := by
          rw [quditSymplecticTrace_eq_trace_dot, smul_dotProduct, smul_eq_mul]
          exact ht
        have hconj : (Matrix.quditPauli α β d 0)ᴴ * Matrix.quditPauli α β a b *
            Matrix.quditPauli α β d 0 =
            WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p d b) •
              Matrix.quditPauli α β a b := by
          rw [Matrix.mul_assoc, Matrix.quditPauli_mul_comm hαβ a b d 0,
            Matrix.quditSymplecticTrace_zero_right, sub_zero, mul_smul_comm, ← Matrix.mul_assoc,
            Matrix.quditPauli_conjTranspose_mul_self, Matrix.one_mul]
        have hfix₁ : Matrix.toEuclideanLin (Matrix.quditPauli α β d 0) ψ₁ = ψ₁ :=
          ((mem_cssCodeSubspace_iff α β (frobTwistCode q hq C₁) C₂).mp hψ₁).1 d hd
        have hfix₂ : Matrix.toEuclideanLin (Matrix.quditPauli α β d 0) ψ₂ = ψ₂ :=
          ((mem_cssCodeSubspace_iff α β (frobTwistCode q hq C₁) C₂).mp hψ₂).1 d hd
        have hin : inner ℂ ψ₁
            (Matrix.toEuclideanLin ((Matrix.quditPauli α β d 0)ᴴ * Matrix.quditPauli α β a b *
              Matrix.quditPauli α β d 0) ψ₂) =
            inner ℂ ψ₁ (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂) := by
          rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
            LinearMap.comp_apply, hfix₂, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right, hfix₁]
        rw [hconj, map_smul, LinearMap.smul_apply, inner_smul_right] at hin
        have hsub0 : (WeylHeisenberg.rootOfUnity (Matrix.quditSymplecticTrace p d b) - 1) *
            inner ℂ ψ₁ (Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂) = 0 := by
          linear_combination hin
        exact (mul_eq_zero.mp hsub0).resolve_left
          (sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp htr))
    · refine ⟨0, fun _ _ ↦ rfl, fun ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_⟩
      rw [zero_mul, PiLp.inner_apply, ← e.sum_comp]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      change inner ℂ (ψ₁ (fun j ↦ α.repr (y j)))
        ((Matrix.toEuclideanLin (Matrix.quditPauli α β a b) ψ₂) (fun j ↦ α.repr (y j))) = 0
      rw [toEuclideanLin_quditPauli_repr hαβ a b y ψ₂]
      by_cases hy : y ∈ frobTwistCode q hq C₁
      · have hya : y - a ∉ frobTwistCode q hq C₁ := fun hm ↦
          ha₁ (by simpa using (frobTwistCode q hq C₁).sub_mem hy hm)
        rw [((mem_cssCodeSubspace_iff_coord hαβ _ _ ψ₂).mp hψ₂).1 (y - a) hya]
        simp
      · rw [((mem_cssCodeSubspace_iff_coord hαβ _ _ ψ₁).mp hψ₁).1 y hy]
        simp

end HermitianCSSTheorem

/-! ### 3. Asymmetric quantum Singleton bound (Theorem 3.3) and MDS optimality -/

section AsymmetricSingletonBound

variable {F : Type*} [Field F] [Finite F]

/-- Optimality predicate (`main.tex:168`): an `[[n, k, d_z / d_x]]` asymmetric quantum code is
optimal if it attains the asymmetric quantum Singleton bound `k + d_z + d_x = n + 2` (equivalently
`k = n - d_z - d_x + 2`). -/
def IsOptimalAsymmetricQuantumCode (n k d_z d_x : ℕ) : Prop :=
  k + d_z + d_x = n + 2

/-- Definitional expansion of `IsOptimalAsymmetricQuantumCode`. -/
theorem isOptimalAsymmetricQuantumCode_def (n k d_z d_x : ℕ) :
    IsOptimalAsymmetricQuantumCode n k d_z d_x ↔ k + d_z + d_x = n + 2 :=
  Iff.rfl

private lemma finrank_add_asymDistZ_le [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hlt : Submodule.hermitianDual q hq C₁ < C₂) :
    (Module.finrank F C₂ + Module.finrank F C₁ - n) + asymDistZ q hq C₁ C₂ ≤ n + 1 := by
  have hdz_pos : 1 ≤ asymDistZ q hq C₁ C₂ := one_le_asymDistZ_of_hermitianDual_lt q hq hlt
  have hdz_le : asymDistZ q hq C₁ C₂ ≤ n := asymDistZ_le_of_hermitianDual_lt q hq hlt
  set d_z := asymDistZ q hq C₁ C₂
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n - (d_z - 1))
  have hT_card : T.card = n - (d_z - 1) := by
    let emb : Fin (n - (d_z - 1)) ↪ Fin n := Fin.castLEEmb (by omega)
    have hT_eq : T = Finset.univ.map emb := by
      ext i
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Fin.coe_castLEEmb]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hT_eq, Finset.card_map, Finset.card_fin]
  let resT : (Fin n → F) →ₗ[F] (T → F) :=
    { toFun := fun v i ↦ v i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_le : C₂ ⊓ LinearMap.ker resT ≤ Submodule.hermitianDual q hq C₁ := by
    intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨hv₂, hv_ker⟩
    rw [LinearMap.mem_ker] at hv_ker
    have hwt_lt : hammingNorm v < d_z := by
      have hsub_sdiff : (Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0)) ⊆ Finset.univ \ T := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ i, fun hiT ↦ hi.2 ?_⟩
        exact congrFun hv_ker ⟨i, hiT⟩
      have hcard_le := Finset.card_le_card hsub_sdiff
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        Fintype.card_fin, hT_card] at hcard_le
      change (Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0)).card < d_z
      omega
    by_contra hv_not
    have hle_sInf : d_z ≤ hammingNorm v := by
      dsimp only [d_z]
      rw [asymDistZ_eq_of_lt q hq hlt]
      exact Nat.sInf_le ⟨v, ⟨hv₂, hv_not⟩, rfl⟩
    omega
  have hrk := LinearMap.finrank_range_add_finrank_ker (resT.domRestrict C₂)
  have hsub_le : Module.finrank F (LinearMap.range (resT.domRestrict C₂)) ≤
      Module.finrank F (↥T → F) :=
    Submodule.finrank_le _
  have hrange_le : Module.finrank F (LinearMap.range (resT.domRestrict C₂)) ≤ n - (d_z - 1) := by
    calc Module.finrank F (LinearMap.range (resT.domRestrict C₂))
        ≤ Module.finrank F (↥T → F) := hsub_le
      _ = Fintype.card T := Module.finrank_pi F
      _ = n - (d_z - 1) := by rw [Fintype.card_coe, hT_card]
  let M₀ : Submodule F (Fin n → F) := C₂ ⊓ LinearMap.ker resT
  have hker_eq : LinearMap.ker (resT.domRestrict C₂) = M₀.comap C₂.subtype := by
    ext ⟨v, hv⟩
    simp [M₀, resT]
  have hcomap_fr : Module.finrank F (M₀.comap C₂.subtype) = Module.finrank F M₀ :=
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : M₀ ≤ C₂)).finrank_eq
  have hker_fr : Module.finrank F (LinearMap.ker (resT.domRestrict C₂)) ≤
      Module.finrank F (Submodule.hermitianDual q hq C₁) := by
    rw [hker_eq, hcomap_fr]
    exact Submodule.finrank_mono hker_le
  have hdual_sum := Submodule.finrank_add_finrank_hermitianDual hq C₁
  rw [Fintype.card_fin] at hdual_sum
  omega

private lemma hermitianCSS_singleton_bound_lt [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2) :
    ∀ {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)},
      Submodule.hermitianDual q hq C₁ < C₂ →
      (Module.finrank F C₂ + Module.finrank F C₁ - n) +
        asymDistZ q hq C₁ C₂ + asymDistX q hq C₁ C₂ ≤ n + 2
  | 0, C₁, C₂, hlt => by
    have hgt := (hermitianDual_lt_iff_finrank q hq (le_of_lt hlt)).mp hlt
    have h1 : Module.finrank F C₁ ≤ 0 := by
      simpa using Submodule.finrank_le C₁
    have h2 : Module.finrank F C₂ ≤ 0 := by
      simpa using Submodule.finrank_le C₂
    omega
  | n + 1, C₁, C₂, hlt => by
    by_cases hdx1 : asymDistX q hq C₁ C₂ = 1
    · have h1 := finrank_add_asymDistZ_le q hq hlt
      omega
    · have hdx_pos : 1 ≤ asymDistX q hq C₁ C₂ := one_le_asymDistX_of_hermitianDual_lt q hq hlt
      have hdx_ge2 : 2 ≤ asymDistX q hq C₁ C₂ := by omega
      let drop0 : (Fin (n + 1) → F) →ₗ[F] (Fin n → F) :=
        { toFun := fun v i ↦ v i.succ
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let cons0 : (Fin n → F) →ₗ[F] (Fin (n + 1) → F) :=
        { toFun := fun w ↦ Fin.cons (0 : F) w
          map_add' := fun u v ↦ by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun c u ↦ by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp }
      let ev0 : (Fin (n + 1) → F) →ₗ[F] F := LinearMap.proj (0 : Fin (n + 1))
      have hdot_cons0 : ∀ (u : Fin (n + 1) → F) (w : Fin n → F),
          CodingTheory.hermitianInner q u (cons0 w) =
            CodingTheory.hermitianInner q (drop0 u) w := by
        intro u w
        rw [CodingTheory.hermitianInner_def, CodingTheory.hermitianInner_def, Fin.sum_univ_succ]
        simp [cons0, drop0]
      have hwt_cons0 : ∀ w : Fin n → F, hammingNorm (cons0 w) = hammingNorm w := by
        intro w
        simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ, cons0, LinearMap.coe_mk,
          AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ, ne_eq, not_true_eq_false, ↓reduceIte,
          zero_add]
      let C₁' : LinearCode F (Fin n) := C₁.map drop0
      let C₂_0 : LinearCode F (Fin (n + 1)) := C₂ ⊓ LinearMap.ker ev0
      let C₂' : LinearCode F (Fin n) := C₂_0.map drop0
      have hsub' : Submodule.hermitianDual q hq C₁' ≤ C₂' := by
        intro w hw
        have hcons_dual : cons0 w ∈ Submodule.hermitianDual q hq C₁ := by
          rw [Submodule.mem_hermitianDual'] at hw ⊢
          intro u hu
          rw [hdot_cons0]
          exact hw (drop0 u) (Submodule.mem_map_of_mem hu)
        have hcons_C₂0 : cons0 w ∈ C₂_0 :=
          Submodule.mem_inf.mpr ⟨(le_of_lt hlt) hcons_dual, by simp [ev0, cons0]⟩
        refine Submodule.mem_map.mpr ⟨cons0 w, hcons_C₂0, ?_⟩
        ext i
        simp [drop0, cons0]
      have hker_drop0 : LinearMap.ker drop0 ≤
          Submodule.span F {(Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F)} := by
        intro v hv
        rw [LinearMap.mem_ker] at hv
        rw [Submodule.mem_span_singleton]
        refine ⟨v 0, ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          have hj : v j.succ = 0 := congrFun hv j
          simp [hj]
      have hfr_ker_drop0 : Module.finrank F (LinearMap.ker drop0) ≤ 1 :=
        (Submodule.finrank_mono hker_drop0).trans
          ((finrank_span_le_card _).trans (by simp))
      have hrng_C₁' : LinearMap.range (drop0.domRestrict C₁) = C₁' := by
        ext x
        simp [C₁', LinearMap.domRestrict]
      have hrng_C₂' : LinearMap.range (drop0.domRestrict C₂_0) = C₂' := by
        ext x
        simp [C₂', LinearMap.domRestrict]
      have hfr_C₂0 : Module.finrank F C₂_0 = Module.finrank F C₂' := by
        have hrk_d := LinearMap.finrank_range_add_finrank_ker (drop0.domRestrict C₂_0)
        have hker_d : LinearMap.ker (drop0.domRestrict C₂_0) = ⊥ := by
          rw [eq_bot_iff]
          rintro ⟨v, hv⟩ h
          rcases Submodule.mem_inf.mp hv with ⟨_, hv0⟩
          rw [LinearMap.mem_ker] at hv0
          rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at h
          rw [Submodule.mem_bot]
          ext i
          refine Fin.cases ?_ ?_ i
          · exact hv0
          · intro j; exact congrFun h j
        rw [hker_d, finrank_bot, add_zero, hrng_C₂'] at hrk_d
        exact hrk_d.symm
      have hfr1 : Module.finrank F C₁ ≤ Module.finrank F C₁' + 1 := by
        have hrk1 := LinearMap.finrank_range_add_finrank_ker (drop0.domRestrict C₁)
        have hker1 : Module.finrank F (LinearMap.ker (drop0.domRestrict C₁)) ≤ 1 := by
          have hle_k : (LinearMap.ker (drop0.domRestrict C₁)).map C₁.subtype ≤
              LinearMap.ker drop0 := by
            rintro _ ⟨⟨v, hv⟩, hker, rfl⟩
            exact hker
          have hmap_eq : Module.finrank F ((LinearMap.ker (drop0.domRestrict C₁)).map C₁.subtype) =
              Module.finrank F (LinearMap.ker (drop0.domRestrict C₁)) :=
            ((Submodule.equivMapOfInjective C₁.subtype (Submodule.injective_subtype C₁))
              (LinearMap.ker (drop0.domRestrict C₁))).finrank_eq.symm
          rw [← hmap_eq]
          exact (Submodule.finrank_mono hle_k).trans hfr_ker_drop0
        rw [hrng_C₁'] at hrk1
        omega
      have hfr2 : Module.finrank F C₂ ≤ Module.finrank F C₂' + 1 := by
        have hrk2 := LinearMap.finrank_range_add_finrank_ker (ev0.domRestrict C₂)
        have hker2 : LinearMap.ker (ev0.domRestrict C₂) = C₂_0.comap C₂.subtype := by
          ext ⟨v, hv⟩; simp [C₂_0]
        have hfr_rng_ev0 : Module.finrank F (LinearMap.range (ev0.domRestrict C₂)) ≤ 1 := by
          calc Module.finrank F (LinearMap.range (ev0.domRestrict C₂))
              ≤ Module.finrank F F := Submodule.finrank_le _
            _ = 1 := Module.finrank_self F
        have hcomap_eq : Module.finrank F (C₂_0.comap C₂.subtype) = Module.finrank F C₂_0 :=
          (Submodule.comapSubtypeEquivOfLe (inf_le_left : C₂_0 ≤ C₂)).finrank_eq
        rw [hker2, hcomap_eq, hfr_C₂0] at hrk2
        omega
      have hfr_sum : Module.finrank F C₁ + Module.finrank F C₂ ≤
          Module.finrank F C₁' + Module.finrank F C₂' + 1 := by
        by_contra hboth
        have h1_eq : Module.finrank F C₁ = Module.finrank F C₁' + 1 := by omega
        have h2_eq : Module.finrank F C₂ = Module.finrank F C₂' + 1 := by omega
        have hsingle_C₁ : (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) ∈ C₁ := by
          have hrk1 := LinearMap.finrank_range_add_finrank_ker (drop0.domRestrict C₁)
          rw [hrng_C₁', h1_eq] at hrk1
          have hpos_k : 0 < Module.finrank F (LinearMap.ker (drop0.domRestrict C₁)) := by omega
          have : Nontrivial (LinearMap.ker (drop0.domRestrict C₁)) :=
            Module.finrank_pos_iff.mp hpos_k
          obtain ⟨⟨⟨w, hwC₁⟩, hw_ker⟩, hw_ne⟩ :=
            exists_ne (0 : LinearMap.ker (drop0.domRestrict C₁))
          have hw_ker' : w ∈ LinearMap.ker drop0 := hw_ker
          rcases Submodule.mem_span_singleton.mp (hker_drop0 hw_ker') with ⟨c, rfl⟩
          have hc0 : c ≠ 0 := by
            intro hc
            apply hw_ne
            ext i
            simp [hc]
          simpa [hc0] using C₁.smul_mem c⁻¹ hwC₁
        have hv0_exists : ∃ v ∈ C₂, v 0 ≠ 0 := by
          by_contra hall0
          push Not at hall0
          have hC₂_eq : C₂_0 = C₂ := by
            refine le_antisymm inf_le_left fun v hv ↦ ?_
            exact Submodule.mem_inf.mpr ⟨hv, LinearMap.mem_ker.mpr (hall0 v hv)⟩
          rw [hC₂_eq] at hfr_C₂0
          omega
        obtain ⟨v, hv₂, hv0⟩ := hv0_exists
        have hsingle_not_dual :
            (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) ∉
              Submodule.hermitianDual q hq C₂ := by
          intro hmem
          have hinner := (Submodule.mem_hermitianDual hq).mp hmem v hv₂
          have hq0 : q ≠ 0 := FiniteField.ne_zero_of_natCard_eq_sq hq
          rw [CodingTheory.hermitianInner_def, Fin.sum_univ_succ] at hinner
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _), one_pow,
            one_mul, zero_pow hq0, zero_mul, Finset.sum_const_zero, add_zero] at hinner
          exact hv0 hinner
        have hle1 : asymDistX q hq C₁ C₂ ≤ 1 := by
          have hsub_s : (Finset.univ.filter (fun i : Fin (n + 1) ↦
              (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) i ≠ 0)) ⊆ {0} := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.single_apply, ne_eq,
              ite_eq_right_iff, Classical.not_imp] at hi
            exact Finset.mem_singleton.mpr hi.1
          have hwt1 :
              hammingNorm (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) ≤ 1 :=
            (Finset.card_le_card hsub_s).trans (by simp)
          have hinf := Nat.sInf_le (s := hammingNorm ''
            ((C₁ : Set (Fin (n + 1) → F)) \
              (Submodule.hermitianDual q hq C₂ : Set (Fin (n + 1) → F))))
            ⟨(Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F),
              ⟨hsingle_C₁, hsingle_not_dual⟩, rfl⟩
          rw [asymDistX_eq_of_lt q hq hlt]
          omega
        omega
      have hgt := (hermitianDual_lt_iff_finrank q hq (le_of_lt hlt)).mp hlt
      have hlt' : Submodule.hermitianDual q hq C₁' < C₂' :=
        (hermitianDual_lt_iff_finrank q hq hsub').mpr (by omega)
      have hdz' : asymDistZ q hq C₁ C₂ ≤ asymDistZ q hq C₁' C₂' := by
        obtain ⟨z₀, hz₂', hz_not'⟩ := Set.not_subset.mp (not_le_of_gt hlt')
        have hne' : (hammingNorm ''
            ((C₂' : Set (Fin n → F)) \
              (Submodule.hermitianDual q hq C₁' : Set (Fin n → F)))).Nonempty :=
          ⟨hammingNorm z₀, z₀, ⟨hz₂', hz_not'⟩, rfl⟩
        obtain ⟨w, ⟨hw₂', hw_not'⟩, hw_eq⟩ := Nat.sInf_mem hne'
        rw [asymDistZ_eq_of_lt q hq hlt, asymDistZ_eq_of_lt q hq hlt', ← hw_eq]
        obtain ⟨v₀, hv₀, rfl⟩ := Submodule.mem_map.mp hw₂'
        rcases Submodule.mem_inf.mp hv₀ with ⟨hv₀_C₂, hv₀_ker⟩
        rw [LinearMap.mem_ker] at hv₀_ker
        have hv₀_eq : cons0 (drop0 v₀) = v₀ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · exact hv₀_ker.symm
          · intro j; rfl
        have hv₀_not : v₀ ∉ Submodule.hermitianDual q hq C₁ := by
          intro hv₀_in
          apply hw_not'
          rw [SetLike.mem_coe, Submodule.mem_hermitianDual']
          rw [Submodule.mem_hermitianDual'] at hv₀_in
          rintro _ ⟨u, hu, rfl⟩
          rw [← hdot_cons0, hv₀_eq]
          exact hv₀_in u hu
        have hwt_eq : hammingNorm (drop0 v₀) = hammingNorm v₀ := by
          calc hammingNorm (drop0 v₀) = hammingNorm (cons0 (drop0 v₀)) :=
                (hwt_cons0 (drop0 v₀)).symm
            _ = hammingNorm v₀ := congrArg hammingNorm hv₀_eq
        rw [hwt_eq]
        exact Nat.sInf_le ⟨v₀, ⟨hv₀_C₂, hv₀_not⟩, rfl⟩
      have hdx' : asymDistX q hq C₁ C₂ - 1 ≤ asymDistX q hq C₁' C₂' := by
        obtain ⟨z₀, hz₁', hz_not'⟩ :=
          Set.not_subset.mp (not_le_of_gt (hermitianDual_swap_lt q hq hlt'))
        have hne' : (hammingNorm ''
            ((C₁' : Set (Fin n → F)) \
              (Submodule.hermitianDual q hq C₂' : Set (Fin n → F)))).Nonempty :=
          ⟨hammingNorm z₀, z₀, ⟨hz₁', hz_not'⟩, rfl⟩
        obtain ⟨u', ⟨hu₁', hu_not'⟩, hu_eq⟩ := Nat.sInf_mem hne'
        rw [asymDistX_eq_of_lt q hq hlt, asymDistX_eq_of_lt q hq hlt', ← hu_eq]
        obtain ⟨u, hu₁, rfl⟩ := Submodule.mem_map.mp hu₁'
        have hu_not : u ∉ Submodule.hermitianDual q hq C₂ := by
          intro hu_in
          apply hu_not'
          rw [SetLike.mem_coe, Submodule.mem_hermitianDual']
          rw [Submodule.mem_hermitianDual'] at hu_in
          rintro _ ⟨v₀, hv₀, rfl⟩
          rcases Submodule.mem_inf.mp hv₀ with ⟨hv₀_C₂, hv₀_ker⟩
          rw [LinearMap.mem_ker] at hv₀_ker
          have hq0 : q ≠ 0 := FiniteField.ne_zero_of_natCard_eq_sq hq
          have hinner_eq : CodingTheory.hermitianInner q v₀ (cons0 (drop0 u)) =
              CodingTheory.hermitianInner q v₀ u := by
            rw [CodingTheory.hermitianInner_def, CodingTheory.hermitianInner_def,
              Fin.sum_univ_succ, Fin.sum_univ_succ]
            have hv0_0 : v₀ 0 = 0 := hv₀_ker
            simp [hv0_0, hq0, cons0, drop0]
          rw [← hdot_cons0 v₀ (drop0 u), hinner_eq]
          exact hu_in v₀ hv₀_C₂
        have hle_u :
            sInf (hammingNorm ''
              ((C₁ : Set (Fin (n + 1) → F)) \
                (Submodule.hermitianDual q hq C₂ : Set (Fin (n + 1) → F)))) ≤
              hammingNorm u :=
          Nat.sInf_le ⟨u, ⟨hu₁, hu_not⟩, rfl⟩
        have hwt_le : hammingNorm u ≤ hammingNorm (drop0 u) + 1 := by
          have hdecomp : u =
              cons0 (drop0 u) + (Pi.single (0 : Fin (n + 1)) (u 0) : Fin (n + 1) → F) := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [cons0]
            · intro j; simp [cons0, drop0]
          have hcons_wt : hammingNorm (cons0 (drop0 u)) = hammingNorm (drop0 u) :=
            hwt_cons0 (drop0 u)
          have hsub_s : (Finset.univ.filter (fun i : Fin (n + 1) ↦
              (Pi.single (0 : Fin (n + 1)) (u 0) : Fin (n + 1) → F) i ≠ 0)) ⊆ {0} := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.single_apply, ne_eq,
              ite_eq_right_iff, Classical.not_imp] at hi
            exact Finset.mem_singleton.mpr hi.1
          have hsingle_wt :
              hammingNorm (Pi.single (0 : Fin (n + 1)) (u 0) : Fin (n + 1) → F) ≤ 1 :=
            (Finset.card_le_card hsub_s).trans (by simp)
          have htri := hammingNorm_add_le
            (cons0 (drop0 u)) (Pi.single (0 : Fin (n + 1)) (u 0) : Fin (n + 1) → F)
          rw [← hdecomp, hcons_wt] at htri
          omega
        omega
      have ih := hermitianCSS_singleton_bound_lt q hq hlt'
      omega

/-- **Theorem 3.3 (`main.tex:168`, Asymmetric quantum Singleton bound for Hermitian CSS codes)**:
for every pair of classical linear codes `C₁, C₂ : LinearCode F (Fin n)` over `𝔽_{q^2}`
(`Nat.card F = q ^ 2`) with `Submodule.hermitianDual q hq C₁ ≤ C₂`, the resulting
`[[n, k, d_z / d_x]]_{q^2}` asymmetric quantum code satisfies `k + d_z + d_x ≤ n + 2`. -/
theorem hermitianCSS_singleton_bound [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hle : Submodule.hermitianDual q hq C₁ ≤ C₂) :
    (Module.finrank F C₂ + Module.finrank F C₁ - n) +
      asymDistZ q hq C₁ C₂ + asymDistX q hq C₁ C₂ ≤ n + 2 := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hsum := Submodule.finrank_add_finrank_hermitianDual hq C₁
    rw [Fintype.card_fin, heq] at hsum
    have hk0 : Module.finrank F C₂ + Module.finrank F C₁ - n = 0 := by omega
    rw [hk0, zero_add, asymDistZ_eq_of_eq q hq heq, asymDistX_eq_of_eq q hq heq]
    by_cases hC₂ : C₂ = ⊥
    · have hC₁ : C₁ = ⊤ := by
        have h := congrArg (Submodule.hermitianDual q hq) heq
        rw [Submodule.hermitianDual_hermitianDual, hC₂, Submodule.hermitianDual_bot] at h
        exact h
      simp only [hC₂, ↓reduceIte]
      by_cases hn : n = 0
      · subst hn
        have hC₁_bot : C₁ = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (by
          simpa using Submodule.finrank_le C₁))
        simp only [hC₁_bot, ↓reduceIte]
        omega
      · have hC₁_ne : C₁ ≠ ⊥ := by
          intro hbot
          have hfr : Module.finrank F C₁ = n := by
            rw [hC₁, finrank_top, Module.finrank_pi, Fintype.card_fin]
          rw [hbot, finrank_bot] at hfr
          exact hn hfr.symm
        simp only [hC₁_ne, ↓reduceIte]
        have hd₁ : Set.hammingMinDist (C₁ : Set (Fin n → F)) ≤ n := by
          simpa using Set.hammingMinDist_le_card (C := (C₁ : Set (Fin n → F)))
        have hfr₁ : Module.finrank F C₁ = n := by
          rw [hC₁, finrank_top, Module.finrank_pi, Fintype.card_fin]
        have hsb₁ := finrank_add_hammingMinDist_le_card_add_one hC₁_ne
        rw [Fintype.card_fin, hfr₁] at hsb₁
        omega
    · by_cases hC₁ : C₁ = ⊥
      · have hC₂_top : C₂ = ⊤ := by
          rw [← heq, hC₁, Submodule.hermitianDual_bot]
        simp only [hC₂, hC₁, ↓reduceIte]
        have hC₂_ne : C₂ ≠ ⊥ := hC₂
        have hfr₂ : Module.finrank F C₂ = n := by
          rw [hC₂_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
        have hsb₂ := finrank_add_hammingMinDist_le_card_add_one hC₂_ne
        rw [Fintype.card_fin, hfr₂] at hsb₂
        omega
      · simp only [hC₂, hC₁, ↓reduceIte]
        have hsb₁ := finrank_add_hammingMinDist_le_card_add_one hC₁
        have hsb₂ := finrank_add_hammingMinDist_le_card_add_one hC₂
        rw [Fintype.card_fin] at hsb₁ hsb₂
        omega
  · exact hermitianCSS_singleton_bound_lt q hq hlt

/-- **Exact asymmetric distances and Singleton optimality for classical MDS pairs**
(`main.tex:164, 168, 190-192`): if `C₁, C₂ : LinearCode F (Fin n)` satisfy
`Submodule.hermitianDual q hq C₁ ≤ C₂` and both `C₁` and `C₂` attain the classical Singleton bound
(`d₁ = n - k₁ + 1`, `d₂ = n - k₂ + 1`), then the resulting Hermitian CSS code achieves exact
asymmetric distances `asymDistZ q hq C₁ C₂ = n - k₂ + 1` and `asymDistX q hq C₁ C₂ = n - k₁ + 1`
and attains the asymmetric quantum Singleton bound (`IsOptimalAsymmetricQuantumCode`). -/
theorem hermitianCSS_mds_exact_parameters [DecidableEq F] (q : ℕ) (hq : Nat.card F = q ^ 2)
    {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} (hle : Submodule.hermitianDual q hq C₁ ≤ C₂)
    (hd₁ : Set.hammingMinDist (C₁ : Set (Fin n → F)) = n - Module.finrank F C₁ + 1)
    (hd₂ : Set.hammingMinDist (C₂ : Set (Fin n → F)) = n - Module.finrank F C₂ + 1) :
    asymDistZ q hq C₁ C₂ = n - Module.finrank F C₂ + 1 ∧
      asymDistX q hq C₁ C₂ = n - Module.finrank F C₁ + 1 ∧
      IsOptimalAsymmetricQuantumCode n
        (Module.finrank F C₂ + Module.finrank F C₁ - n)
        (asymDistZ q hq C₁ C₂) (asymDistX q hq C₁ C₂) := by
  have hsum := Submodule.finrank_add_finrank_hermitianDual hq C₁
  rw [Fintype.card_fin] at hsum
  have hdual_le : Module.finrank F (Submodule.hermitianDual q hq C₁) ≤ Module.finrank F C₂ :=
    Submodule.finrank_mono hle
  have hk₁_le : Module.finrank F C₁ ≤ n := by
    simpa using Submodule.finrank_le C₁
  have hk₂_le : Module.finrank F C₂ ≤ n := by
    simpa using Submodule.finrank_le C₂
  have hdz_ge : n - Module.finrank F C₂ + 1 ≤ asymDistZ q hq C₁ C₂ :=
    hd₂ ▸ hammingMinDist_le_asymDistZ q hq hle
  have hdx_ge : n - Module.finrank F C₁ + 1 ≤ asymDistX q hq C₁ C₂ :=
    hd₁ ▸ hammingMinDist_le_asymDistX q hq hle
  have hsing := hermitianCSS_singleton_bound q hq hle
  rw [isOptimalAsymmetricQuantumCode_def]
  exact ⟨by omega, by omega, by omega⟩

end AsymmetricSingletonBound

end Papers.arxiv_1403_7755
