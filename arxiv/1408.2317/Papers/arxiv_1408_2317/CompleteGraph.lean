module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petros A. Petrosyan and Nerses A. Khachatryan,
   "Interval Total Colorings of Complete Multipartite Graphs and Hypercubes", arXiv:1408.2317 (v1),
   https://arxiv.org/abs/1408.2317. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_2317.CompleteBipartite
import Mathlib.Tactic.Ring

/-!
# Interval Total Colorings of Complete Graphs and Shared Block Multipliers

This module formalizes the complete-graph preliminary theorems (Theorems 1 and 6)
in `arXiv:1408.2317v1` over `(⊤ : SimpleGraph (Fin n))` under standard
Lean axioms, together with reusable modular-arithmetic Latin/round-robin helpers (`rrColor`,
`idempLatin`) and the 8-clause block-multiplier kernel (`evenPartBlockMult`,
`evenPartBlockMultSymm`) shared with the balanced multipartite constructions in Section 2:

- Theorem 1 (Behzad–Chartrand–Cooper 1967):
  $\chi''(K_n) = n$ if $n$ is odd and $n + 1$ if $n$ is even (`chromaticNumber_totalGraph_top`).
- Theorem 6 (Petrosyan 2008):
  for every $n \ge 1$, $K_n \in \mathcal{T}$ (`isIntervalTotalColorable_top`),
  $w_\tau(K_n) = n$ if $n$ is odd and $3n / 2$ if $n$ is even (`minIntervalTotalSpan_top`), and
  $W_\tau(K_n) = 2n - 1$ (`maxIntervalTotalSpan_top`).
- Shared modular and block-multiplier infrastructure (`rrColor`, `idempLatin`,
  `evenPartBlockMult`, `evenPartBlockLo`, `evenPartBlockMultSymm`) used to prove $w_\tau(K_{2m})
  = 3m$ here and reused in `MultipartiteChromatic.lean` and `Multipartite.lean` for Bermond's
  theorem (Theorem 3) and the main balanced-multipartite constructions (Theorems 10 and 11).

## Main declarations

- `Papers.«arxiv-1408.2317».rrColor`, `Papers.«arxiv-1408.2317».idempLatin`
- `Papers.«arxiv-1408.2317».evenPartBlockMult`, `Papers.«arxiv-1408.2317».evenPartBlockLo`,
  `Papers.«arxiv-1408.2317».evenPartBlockMultSymm`
- `Papers.«arxiv-1408.2317».chromaticNumber_totalGraph_top`
- `Papers.«arxiv-1408.2317».hasIntervalTotalColoring_top_two_mul_sub_one`,
  `Papers.«arxiv-1408.2317».isIntervalTotalColorable_top`,
  `Papers.«arxiv-1408.2317».minIntervalTotalSpan_top`,
  `Papers.«arxiv-1408.2317».maxIntervalTotalSpan_top`
- `Papers.«arxiv-1408.2317».completeGraph_six_spans`

## Source correspondence

- Theorem 1 (`main.tex` lines 134–144): `chromaticNumber_totalGraph_top`.
- Theorem 6 (`main.tex` lines 233–247):
  `isIntervalTotalColorable_top`, `minIntervalTotalSpan_top`, `maxIntervalTotalSpan_top`.
- Shared 8-clause block-multiplier construction (`main.tex` lines 481–588, 743–809, 956–1019):
  `evenPartBlockMult`, `evenPartBlockLo`, `evenPartBlockMultSymm`.
-/

@[expose] public section

namespace Papers.arxiv_1408_2317

open Finset SimpleGraph

/-! ### Modular arithmetic helpers for round-robin and idempotent Latin constructions -/

section ModHelpers

/-- For odd $m$ (`m % 2 = 1`), `inv2 = (m + 1) / 2` satisfies `(x * 2 * inv2) % m = x % m`. -/
theorem mul_two_inv2_mod {m : ℕ} (hm : m % 2 = 1) (x : ℕ) :
    (x * 2 * ((m + 1) / 2)) % m = x % m := by
  have h2 : 2 * ((m + 1) / 2) = m + 1 := by omega
  calc
    (x * 2 * ((m + 1) / 2)) % m = (x * (2 * ((m + 1) / 2))) % m := by rw [Nat.mul_assoc]
    _ = (x * m + x) % m := by rw [h2, Nat.mul_add, Nat.mul_one]
    _ = x % m := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]

private lemma mod_add_cancel_lt_mod {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (heq : (a + c) % m = (b + c) % m) : a = b := by
  have hsub : ∀ {x : ℕ}, x < m → ¬(x + c < m) → (x + c) % m = x + c - m := by
    intro x _ hge
    have hrw : x + c = (x + c - m) + m := by omega
    conv_lhs => rw [hrw]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases h1 : a + c < m <;> by_cases h2 : b + c < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [Nat.mod_eq_of_lt h1, hsub hb h2] at heq; omega
  · rw [hsub ha h1, Nat.mod_eq_of_lt h2] at heq; omega
  · rw [hsub ha h1, hsub hb h2] at heq; omega

/-- Injectivity of `a ↦ ((a + c) * ((m + 1) / 2)) % m` on `0 .. m - 1` for odd $m$. -/
theorem add_mul_inv2_inj {m : ℕ} (hm : m % 2 = 1) {a b c : ℕ}
    (ha : a < m) (hb : b < m)
    (heq : ((a + c) * ((m + 1) / 2)) % m = ((b + c) * ((m + 1) / 2)) % m) :
    a = b := by
  have h1 : (((a + c) * ((m + 1) / 2)) * 2) % m = (((b + c) * ((m + 1) / 2)) * 2) % m := by
    rw [Nat.mul_mod, heq, ← Nat.mul_mod]
  have h2 : ∀ x : ℕ, ((x + c) * ((m + 1) / 2) * 2) % m = (x + c) % m := fun x ↦ by
    have hrw : (x + c) * ((m + 1) / 2) * 2 = (x + c) * 2 * ((m + 1) / 2) := by ring
    rw [hrw, mul_two_inv2_mod hm]
  rw [h2 a, h2 b] at h1
  have hc_mod : (a + c % m) % m = (b + c % m) % m := by simpa [Nat.add_mod] using h1
  exact mod_add_cancel_lt_mod ha hb (Nat.mod_lt c (by omega)) hc_mod

/-- Idempotence `((a + a) * ((m + 1) / 2)) % m = a` for odd $m$ and `a < m`. -/
theorem self_add_mul_inv2_eq {m : ℕ} (hm : m % 2 = 1) {a : ℕ} (ha : a < m) :
    ((a + a) * ((m + 1) / 2)) % m = a := by
  have hrw : (a + a) * ((m + 1) / 2) = a * 2 * ((m + 1) / 2) := by ring
  rw [hrw, mul_two_inv2_mod hm, Nat.mod_eq_of_lt ha]

/-- Standard round-robin 1-factorization `rrColor M u v ∈ 0 .. M - 2` of $K_M$ for even $M \ge 2$
and $u \ne v < M$. -/
def rrColor (M u v : ℕ) : ℕ :=
  let m := M - 1
  let inv2 := (m + 1) / 2
  if u = m then v % m
  else if v = m then u % m
  else ((u + v) * inv2) % m

/-- Definitional expansion of `Papers.«arxiv-1408.2317».rrColor`. -/
lemma rrColor_def (M u v : ℕ) :
    rrColor M u v =
      if u = M - 1 then v % (M - 1)
      else if v = M - 1 then u % (M - 1)
      else ((u + v) * ((M - 1 + 1) / 2)) % (M - 1) :=
  rfl

/-- Symmetry of `rrColor` on distinct vertices. -/
theorem rrColor_symm {M u v : ℕ} (hne : u ≠ v) :
    rrColor M u v = rrColor M v u := by
  dsimp [rrColor]
  by_cases hum : u = M - 1
  · have hvm : v ≠ M - 1 := fun h ↦ hne (hum.trans h.symm)
    rw [ite_eq_left hum, ite_eq_right hvm, ite_eq_left hum]
  · by_cases hvm : v = M - 1
    · rw [ite_eq_right hum, ite_eq_left hvm, ite_eq_left hvm]
    · rw [ite_eq_right hum, ite_eq_right hvm, ite_eq_right hvm, ite_eq_right hum, Nat.add_comm u v]

/-- Upper bound `rrColor M u v < M - 1` for $M \ge 2$. -/
theorem rrColor_lt {M u v : ℕ} (hM : 2 ≤ M) : rrColor M u v < M - 1 := by
  dsimp [rrColor]
  split_ifs <;> exact Nat.mod_lt _ (by omega)

/-- Star injectivity of `rrColor` at every vertex $u < M$ for even $M \ge 2$. -/
theorem rrColor_inj {M : ℕ} (hM : 2 ≤ M) (hMeven : M % 2 = 0) {u v₁ v₂ : ℕ}
    (hu : u < M) (hv₁ : v₁ < M) (hv₂ : v₂ < M) (hne₁ : u ≠ v₁) (hne₂ : u ≠ v₂)
    (hcol : rrColor M u v₁ = rrColor M u v₂) :
    v₁ = v₂ := by
  have hm_odd : (M - 1) % 2 = 1 := by omega
  dsimp [rrColor] at hcol
  by_cases hum : u = M - 1
  · rw [ite_eq_left hum, ite_eq_left hum] at hcol
    rwa [Nat.mod_eq_of_lt (by omega : v₁ < M - 1), Nat.mod_eq_of_lt (by omega : v₂ < M - 1)] at hcol
  · have hu_lt : u < M - 1 := by omega
    rw [ite_eq_right hum, ite_eq_right hum] at hcol
    by_cases hv1m : v₁ = M - 1 <;> by_cases hv2m : v₂ = M - 1
    · omega
    · rw [ite_eq_left hv1m, ite_eq_right hv2m, Nat.mod_eq_of_lt hu_lt] at hcol
      conv_lhs at hcol => rw [← self_add_mul_inv2_eq hm_odd hu_lt]
      rw [Nat.add_comm u v₂] at hcol
      exact False.elim (hne₂ (add_mul_inv2_inj hm_odd hu_lt (by omega : v₂ < M - 1) hcol))
    · rw [ite_eq_right hv1m, ite_eq_left hv2m, Nat.mod_eq_of_lt hu_lt] at hcol
      conv_rhs at hcol => rw [← self_add_mul_inv2_eq hm_odd hu_lt]
      rw [Nat.add_comm u v₁] at hcol
      exact False.elim (hne₁ (add_mul_inv2_inj hm_odd (by omega : v₁ < M - 1) hu_lt hcol).symm)
    · rw [ite_eq_right hv1m, ite_eq_right hv2m, Nat.add_comm u v₁, Nat.add_comm u v₂] at hcol
      exact add_mul_inv2_inj hm_odd (by omega) (by omega) hcol

/-- Prolongation idempotent Latin square `idempLatin M a b ∈ 0 .. M - 1` of even order $M \ge 4$,
built by prolonging the off-diagonal transversal `(i, (i + 1) % (M - 1))` of the odd-order
idempotent Latin square `((i + j) * inv2) % (M - 1)`. -/
def idempLatin (M a b : ℕ) : ℕ :=
  let m := M - 1
  let inv2 := (m + 1) / 2
  if a = m ∧ b = m then m
  else if a = m then (((b + m - 1) % m + b) * inv2) % m
  else if b = m then ((a + (a + 1) % m) * inv2) % m
  else if b = (a + 1) % m then m
  else ((a + b) * inv2) % m

/-- Definitional expansion of `Papers.«arxiv-1408.2317».idempLatin`. -/
lemma idempLatin_def (M a b : ℕ) :
    idempLatin M a b =
      let m := M - 1
      let inv2 := (m + 1) / 2
      if a = m ∧ b = m then m
      else if a = m then (((b + m - 1) % m + b) * inv2) % m
      else if b = m then ((a + (a + 1) % m) * inv2) % m
      else if b = (a + 1) % m then m
      else ((a + b) * inv2) % m :=
  rfl

/-- Upper bound `idempLatin M a b < M` for $M \ge 4$. -/
theorem idempLatin_lt {M a b : ℕ} (hM : 4 ≤ M) : idempLatin M a b < M := by
  dsimp [idempLatin]
  split_ifs
  · omega
  · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
  · omega
  · exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)

/-- Diagonal idempotence `idempLatin M a a = a` for even $M \ge 4$ and $a < M$. -/
theorem idempLatin_diag {M a : ℕ} (hM : 4 ≤ M) (hMeven : M % 2 = 0) (ha : a < M) :
    idempLatin M a a = a := by
  have hm_odd : (M - 1) % 2 = 1 := by omega
  dsimp [idempLatin]
  by_cases ham : a = M - 1
  · rw [ite_eq_left ⟨ham, ham⟩]; omega
  · have ha_lt : a < M - 1 := by omega
    have hsucc_ne : a ≠ (a + 1) % (M - 1) := by
      by_cases htop : a + 1 = M - 1
      · rw [htop, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right (by omega), ite_eq_right ham, ite_eq_right ham, ite_eq_right hsucc_ne]
    exact self_add_mul_inv2_eq hm_odd ha_lt

/-- Row injectivity of `idempLatin M` for even $M \ge 4$. -/
theorem idempLatin_row_inj {M : ℕ} (hM : 4 ≤ M) (hMeven : M % 2 = 0) {a b₁ b₂ : ℕ}
    (ha : a < M) (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (hcol : idempLatin M a b₁ = idempLatin M a b₂) :
    b₁ = b₂ := by
  have hm_odd : (M - 1) % 2 = 1 := by omega
  by_cases ham : a = M - 1
  · dsimp [idempLatin] at hcol
    by_cases hb1m : b₁ = M - 1 <;> by_cases hb2m : b₂ = M - 1
    · omega
    · rw [ite_eq_left ⟨ham, hb1m⟩, ite_eq_right (by omega), ite_eq_left ham] at hcol
      exact False.elim ((Nat.mod_lt _ (by omega : 0 < M - 1)).ne' hcol)
    · rw [ite_eq_right (by omega), ite_eq_left ham, ite_eq_left ⟨ham, hb2m⟩] at hcol
      exact False.elim ((Nat.mod_lt _ (by omega : 0 < M - 1)).ne hcol)
    · rw [ite_eq_right (by omega), ite_eq_left ham, ite_eq_right (by omega), ite_eq_left ham]
        at hcol
      have hb1_lt : b₁ < M - 1 := by omega
      have hb2_lt : b₂ < M - 1 := by omega
      have hrew : ∀ b < M - 1,
          (((b + (M - 1) - 1) % (M - 1) + b) * ((M - 1 + 1) / 2)) % (M - 1) =
            (((2 * b + (M - 1 - 1)) % (M - 1) + 0) * ((M - 1 + 1) / 2)) % (M - 1) := by
        intro b _
        rw [Nat.mul_mod]
        symm
        rw [Nat.mul_mod]
        congr 2
        rw [Nat.add_zero, Nat.mod_mod]
        by_cases hb0 : b = 0
        · subst hb0; simp [Nat.mod_eq_of_lt (by omega : M - 1 - 1 < M - 1)]
        · have hbm : (b + (M - 1) - 1) % (M - 1) = b - 1 := by
            have heq : b + (M - 1) - 1 = (b - 1) + (M - 1) := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hbm]
          have heq2 : 2 * b + (M - 1 - 1) = (b - 1 + b) + (M - 1) := by omega
          rw [heq2, Nat.add_mod_right]
      rw [hrew b₁ hb1_lt, hrew b₂ hb2_lt] at hcol
      have hmod2 := add_mul_inv2_inj hm_odd (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) hcol
      have hmul : ((2 * b₁ + (M - 1 - 1)) * ((M - 1 + 1) / 2)) % (M - 1) =
          ((2 * b₂ + (M - 1 - 1)) * ((M - 1 + 1) / 2)) % (M - 1) := by
        rw [Nat.mul_mod, hmod2, ← Nat.mul_mod]
      have hsimp2 : ∀ b < M - 1, ((2 * b + (M - 1 - 1)) * ((M - 1 + 1) / 2)) % (M - 1) =
          (b + ((M - 1 - 1) * ((M - 1 + 1) / 2)) % (M - 1)) % (M - 1) := by
        intro b hb
        rw [Nat.add_mul]
        have h2b : 2 * b * ((M - 1 + 1) / 2) = b * 2 * ((M - 1 + 1) / 2) := by ring
        rw [Nat.add_mod (2 * b * _), h2b, mul_two_inv2_mod hm_odd, Nat.mod_eq_of_lt hb]
      rw [hsimp2 b₁ hb1_lt, hsimp2 b₂ hb2_lt] at hmul
      exact mod_add_cancel_lt_mod hb1_lt hb2_lt (Nat.mod_lt _ (by omega)) hmul
  · -- `a < M - 1`: evaluate `idempLatin M a b` uniformly across the three cases for `b`!
    have ha_lt : a < M - 1 := by omega
    have heval : ∀ b < M, idempLatin M a b =
        if b = (a + 1) % (M - 1) then M - 1
        else if b = M - 1 then ((a + (a + 1) % (M - 1)) * ((M - 1 + 1) / 2)) % (M - 1)
        else ((a + b) * ((M - 1 + 1) / 2)) % (M - 1) := by
      intro b _
      dsimp [idempLatin]
      rw [ite_eq_right (by omega), ite_eq_right ham]
      by_cases hbm : b = M - 1
      · have hbs : b ≠ (a + 1) % (M - 1) := by
          subst hbm; exact (Nat.mod_lt _ (by omega)).ne'
        rw [ite_eq_left hbm, ite_eq_right hbs, ite_eq_left hbm]
      · rw [ite_eq_right hbm]
        by_cases hbs : b = (a + 1) % (M - 1)
        · rw [ite_eq_left hbs, ite_eq_left hbs]
        · rw [ite_eq_right hbs, ite_eq_right hbs, ite_eq_right hbm]
    rw [heval b₁ hb₁, heval b₂ hb₂] at hcol
    by_cases hb1s : b₁ = (a + 1) % (M - 1) <;> by_cases hb2s : b₂ = (a + 1) % (M - 1)
    · omega
    · rw [ite_eq_left hb1s, ite_eq_right hb2s] at hcol
      split_ifs at hcol <;> exact False.elim ((Nat.mod_lt _ (by omega : 0 < M - 1)).ne' hcol)
    · rw [ite_eq_right hb1s, ite_eq_left hb2s] at hcol
      split_ifs at hcol <;> exact False.elim ((Nat.mod_lt _ (by omega : 0 < M - 1)).ne hcol)
    · rw [ite_eq_right hb1s, ite_eq_right hb2s] at hcol
      by_cases hb1m : b₁ = M - 1 <;> by_cases hb2m : b₂ = M - 1
      · omega
      · rw [ite_eq_left hb1m, ite_eq_right hb2m,
          Nat.add_comm a ((a + 1) % (M - 1)), Nat.add_comm a b₂] at hcol
        have heq := add_mul_inv2_inj hm_odd (Nat.mod_lt (a + 1) (by omega))
          (by omega : b₂ < M - 1) hcol
        exact False.elim (hb2s heq.symm)
      · rw [ite_eq_right hb1m, ite_eq_left hb2m,
          Nat.add_comm a b₁, Nat.add_comm a ((a + 1) % (M - 1))] at hcol
        have heq := add_mul_inv2_inj hm_odd (by omega : b₁ < M - 1)
          (Nat.mod_lt (a + 1) (by omega)) hcol
        exact False.elim (hb1s heq)
      · rw [ite_eq_right hb1m, ite_eq_right hb2m, Nat.add_comm a b₁, Nat.add_comm a b₂] at hcol
        exact add_mul_inv2_inj hm_odd (by omega) (by omega) hcol

/-- Column injectivity of `idempLatin M` for even $M \ge 4$. -/
theorem idempLatin_col_inj {M : ℕ} (hM : 4 ≤ M) (hMeven : M % 2 = 0) {a₁ a₂ b : ℕ}
    (ha₁ : a₁ < M) (ha₂ : a₂ < M) (hb : b < M)
    (hcol : idempLatin M a₁ b = idempLatin M a₂ b) :
    a₁ = a₂ := by
  have hm_odd : (M - 1) % 2 = 1 := by omega
  by_cases hbm : b = M - 1
  · dsimp [idempLatin] at hcol
    by_cases ha1m : a₁ = M - 1 <;> by_cases ha2m : a₂ = M - 1
    · omega
    · rw [ite_eq_left ⟨ha1m, hbm⟩, ite_eq_right (by omega), ite_eq_right ha2m, ite_eq_left hbm]
        at hcol
      exact False.elim ((Nat.mod_lt _ (by omega : 0 < M - 1)).ne' hcol)
    · rw [ite_eq_right (by omega), ite_eq_right ha1m, ite_eq_left hbm, ite_eq_left ⟨ha2m, hbm⟩]
        at hcol
      exact False.elim ((Nat.mod_lt _ (by omega : 0 < M - 1)).ne hcol)
    · rw [ite_eq_right (by omega), ite_eq_right ha1m, ite_eq_left hbm,
        ite_eq_right (by omega), ite_eq_right ha2m, ite_eq_left hbm] at hcol
      have ha1_lt : a₁ < M - 1 := by omega
      have ha2_lt : a₂ < M - 1 := by omega
      have hrew : ∀ a < M - 1, ((a + (a + 1) % (M - 1)) * ((M - 1 + 1) / 2)) % (M - 1) =
          (((2 * a + 1) % (M - 1) + 0) * ((M - 1 + 1) / 2)) % (M - 1) := by
        intro a ha
        rw [Nat.mul_mod]
        symm
        rw [Nat.mul_mod]
        congr 2
        rw [Nat.add_zero, Nat.mod_mod]
        by_cases htop : a + 1 = M - 1
        · have h1 : (a + 1) % (M - 1) = 0 := by rw [htop, Nat.mod_self]
          have h2 : 2 * a + 1 = a + (M - 1) := by omega
          rw [h1, h2, Nat.add_mod_right]; simp only [Nat.add_zero]
        · rw [Nat.mod_eq_of_lt (by omega : a + 1 < M - 1)]; congr 1; omega
      rw [hrew a₁ ha1_lt, hrew a₂ ha2_lt] at hcol
      have hmod2 := add_mul_inv2_inj hm_odd (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) hcol
      have hmul : ((2 * a₁ + 1) * ((M - 1 + 1) / 2)) % (M - 1) =
          ((2 * a₂ + 1) * ((M - 1 + 1) / 2)) % (M - 1) := by
        rw [Nat.mul_mod, hmod2, ← Nat.mul_mod]
      have hsimp2 : ∀ a < M - 1, ((2 * a + 1) * ((M - 1 + 1) / 2)) % (M - 1) =
          (a + (M - 1 + 1) / 2) % (M - 1) := by
        intro a ha
        rw [Nat.add_mul, one_mul, Nat.add_mod]
        have h2a : 2 * a * ((M - 1 + 1) / 2) = a * 2 * ((M - 1 + 1) / 2) := by ring
        rw [h2a, mul_two_inv2_mod hm_odd, Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt (by omega : (M - 1 + 1) / 2 < M - 1)]
      rw [hsimp2 a₁ ha1_lt, hsimp2 a₂ ha2_lt] at hmul
      exact mod_add_cancel_lt_mod ha1_lt ha2_lt (by omega) hmul
  · have hb_lt : b < M - 1 := by omega
    let ap := (b + (M - 1) - 1) % (M - 1)
    have hap_lt : ap < M - 1 := Nat.mod_lt _ (by omega)
    have hap_iff : ∀ a < M - 1, b = (a + 1) % (M - 1) ↔ a = ap := by
      intro a ha
      dsimp [ap]
      by_cases hb0 : b = 0
      · subst hb0
        simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : M - 1 - 1 < M - 1)]
        constructor
        · intro h; by_cases htop : a + 1 = M - 1
          · omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        · rintro rfl; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have hap_eq : (b + (M - 1) - 1) % (M - 1) = b - 1 := by
          have hrw : b + (M - 1) - 1 = (b - 1) + (M - 1) := by omega
          rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hap_eq]
        constructor
        · intro h
          by_cases htop : a + 1 = M - 1
          · rw [htop, Nat.mod_self] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        · rintro rfl
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hb_lt]
    have heval : ∀ a < M, idempLatin M a b =
        if a = ap then M - 1
        else if a = M - 1 then ((ap + b) * ((M - 1 + 1) / 2)) % (M - 1)
        else ((a + b) * ((M - 1 + 1) / 2)) % (M - 1) := by
      intro a ha
      dsimp [idempLatin]
      rw [ite_eq_right (by omega)]
      by_cases ham : a = M - 1
      · have hap_ne : a ≠ ap := by subst ham; exact hap_lt.ne'
        rw [ite_eq_left ham, ite_eq_right hap_ne, ite_eq_left ham]
      · rw [ite_eq_right ham, ite_eq_right hbm]
        have ha_lt : a < M - 1 := by omega
        by_cases hap_eq : a = ap
        · rw [ite_eq_left ((hap_iff a ha_lt).mpr hap_eq), ite_eq_left hap_eq]
        · rw [ite_eq_right (fun h ↦ hap_eq ((hap_iff a ha_lt).mp h)),
            ite_eq_right hap_eq, ite_eq_right ham]
    rw [heval a₁ ha₁, heval a₂ ha₂] at hcol
    by_cases ha1p : a₁ = ap <;> by_cases ha2p : a₂ = ap
    · omega
    · rw [ite_eq_left ha1p, ite_eq_right ha2p] at hcol
      split_ifs at hcol <;> exact False.elim ((Nat.mod_lt _ (by omega : 0 < M - 1)).ne' hcol)
    · rw [ite_eq_right ha1p, ite_eq_left ha2p] at hcol
      split_ifs at hcol <;> exact False.elim ((Nat.mod_lt _ (by omega : 0 < M - 1)).ne hcol)
    · rw [ite_eq_right ha1p, ite_eq_right ha2p] at hcol
      by_cases ha1m : a₁ = M - 1 <;> by_cases ha2m : a₂ = M - 1
      · omega
      · rw [ite_eq_left ha1m, ite_eq_right ha2m] at hcol
        have heq := add_mul_inv2_inj hm_odd hap_lt (by omega : a₂ < M - 1) hcol
        exact False.elim (ha2p heq.symm)
      · rw [ite_eq_right ha1m, ite_eq_left ha2m] at hcol
        have heq := add_mul_inv2_inj hm_odd (by omega : a₁ < M - 1) hap_lt hcol
        exact False.elim (ha1p heq)
      · rw [ite_eq_right ha1m, ite_eq_right ha2m] at hcol
        exact add_mul_inv2_inj hm_odd (by omega) (by omega) hcol

end ModHelpers

/-! ### Shared 8-clause block multiplier for even complete and multipartite graphs -/

section EvenPartBlockMult

/-- The 8-clause block multiplier `evenPartBlockMult h i j` for $h \ge 2$ and 1-indexed part
indices $1 \le i < j \le 2h$, taking values in `0 .. 3 * h - 3`. -/
def evenPartBlockMult (h i j : ℕ) : ℕ :=
  if j ≤ h then
    if i + j ≤ h + 1 then i + j - 3 else i + j + h - 4
  else if i ≤ h then
    if j - i ≤ h - 2 then h + j - i - 1
    else if h ≤ j - i then j - i - 1
    else if i ≤ 1 + (2 * h - 2) / 4 then 2 * i - 3 else i + j - 3
  else
    if i + j ≤ 3 * h - 1 then i + j - 2 * h - 1 else i + j - h - 2

/-- Definitional expansion of `Papers.«arxiv-1408.2317».evenPartBlockMult`. -/
lemma evenPartBlockMult_def (h i j : ℕ) :
    evenPartBlockMult h i j =
      if j ≤ h then
        if i + j ≤ h + 1 then i + j - 3 else i + j + h - 4
      else if i ≤ h then
        if j - i ≤ h - 2 then h + j - i - 1
        else if h ≤ j - i then j - i - 1
        else if i ≤ 1 + (2 * h - 2) / 4 then 2 * i - 3 else i + j - 3
      else
        if i + j ≤ 3 * h - 1 then i + j - 2 * h - 1 else i + j - h - 2 :=
  rfl

/-- Lower endpoint `evenPartBlockLo h u` of the block-multiplier spectrum at 0-indexed part
`u : Fin (2 * h)` ($i = u + 1 \in \{1, \ldots, 2h\}$). -/
def evenPartBlockLo (h : ℕ) (u : Fin (2 * h)) : ℕ :=
  let i := u.val + 1
  if i ≤ 2 then 0
  else if i ≤ h then i - 2
  else if i ≤ 2 * h - 2 then i - h
  else h - 1

/-- Definitional expansion of `Papers.«arxiv-1408.2317».evenPartBlockLo`. -/
lemma evenPartBlockLo_def (h : ℕ) (u : Fin (2 * h)) :
    evenPartBlockLo h u =
      let i := u.val + 1
      if i ≤ 2 then 0
      else if i ≤ h then i - 2
      else if i ≤ 2 * h - 2 then i - h
      else h - 1 :=
  rfl

/-- Symmetric 0-indexed wrapper `evenPartBlockMultSymm h u v` around `evenPartBlockMult h` on
`Fin (2 * h)`. -/
def evenPartBlockMultSymm (h : ℕ) (u v : Fin (2 * h)) : ℕ :=
  if u.val < v.val then evenPartBlockMult h (u.val + 1) (v.val + 1)
  else evenPartBlockMult h (v.val + 1) (u.val + 1)

/-- Definitional expansion of `Papers.«arxiv-1408.2317».evenPartBlockMultSymm`. -/
lemma evenPartBlockMultSymm_def (h : ℕ) (u v : Fin (2 * h)) :
    evenPartBlockMultSymm h u v =
      if u.val < v.val then evenPartBlockMult h (u.val + 1) (v.val + 1)
      else evenPartBlockMult h (v.val + 1) (u.val + 1) :=
  rfl

/-- Symmetry of `evenPartBlockMultSymm` on distinct indices. -/
theorem evenPartBlockMultSymm_symm {h : ℕ} {u v : Fin (2 * h)} (hne : u ≠ v) :
    evenPartBlockMultSymm h u v = evenPartBlockMultSymm h v u := by
  dsimp [evenPartBlockMultSymm]
  have hval : u.val ≠ v.val := fun heq ↦ hne (Fin.ext heq)
  split_ifs <;> omega

private lemma evenPartBlockMult_lt_bounds {h i j : ℕ} (hh : 2 ≤ h)
    (hi1 : 1 ≤ i) (hij : i < j) (hj2h : j ≤ 2 * h) :
    (let lo := if i ≤ 2 then 0 else if i ≤ h then i - 2 else if i ≤ 2 * h - 2 then i - h else h - 1
     lo ≤ evenPartBlockMult h i j ∧ evenPartBlockMult h i j ≤ lo + 2 * h - 2) ∧
    (let lo := if j ≤ 2 then 0 else if j ≤ h then j - 2 else if j ≤ 2 * h - 2 then j - h else h - 1
     lo ≤ evenPartBlockMult h i j ∧ evenPartBlockMult h i j ≤ lo + 2 * h - 2) := by
  dsimp [evenPartBlockMult]
  split_ifs <;> omega

/-- Interval bounds on `evenPartBlockMultSymm h u v` at every vertex `u : Fin (2 * h)` ($h \ge 2$).
-/
theorem evenPartBlockMultSymm_bounds {h : ℕ} (hh : 2 ≤ h) {u v : Fin (2 * h)} (hne : u ≠ v) :
    evenPartBlockLo h u ≤ evenPartBlockMultSymm h u v ∧
      evenPartBlockMultSymm h u v ≤ evenPartBlockLo h u + 2 * h - 2 := by
  have hu := u.isLt
  have hv := v.isLt
  have hval : u.val ≠ v.val := fun heq ↦ hne (Fin.ext heq)
  dsimp [evenPartBlockMultSymm, evenPartBlockLo]
  by_cases huv : u.val < v.val
  · rw [ite_eq_left huv]
    exact (evenPartBlockMult_lt_bounds hh (by omega) (by omega) (by omega)).1
  · rw [ite_eq_right huv]
    exact (evenPartBlockMult_lt_bounds hh (by omega) (by omega) (by omega)).2

private lemma evenPartBlockMult_right_inj {h i j₁ j₂ : ℕ} (hh : 2 ≤ h)
    (hi1 : 1 ≤ i) (hij₁ : i < j₁) (hij₂ : i < j₂) (hj₁ : j₁ ≤ 2 * h) (hj₂ : j₂ ≤ 2 * h)
    (heq : evenPartBlockMult h i j₁ = evenPartBlockMult h i j₂) :
    j₁ = j₂ := by
  dsimp [evenPartBlockMult] at heq
  by_cases h1 : j₁ ≤ h <;> by_cases h2 : j₂ ≤ h
  · rw [ite_eq_left h1, ite_eq_left h2] at heq; split_ifs at heq <;> omega
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (by omega : i ≤ h)] at heq
    split_ifs at heq <;> omega
  · rw [ite_eq_right h1, ite_eq_left (by omega : i ≤ h), ite_eq_left h2] at heq
    split_ifs at heq <;> omega
  · rw [ite_eq_right h1, ite_eq_right h2] at heq
    by_cases hi : i ≤ h
    · rw [ite_eq_left hi, ite_eq_left hi] at heq; split_ifs at heq <;> omega
    · rw [ite_eq_right hi, ite_eq_right hi] at heq; split_ifs at heq <;> omega

private lemma evenPartBlockMult_left_inj {h i₁ i₂ j : ℕ} (hh : 2 ≤ h)
    (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂) (hij₁ : i₁ < j) (hij₂ : i₂ < j) (hj : j ≤ 2 * h)
    (heq : evenPartBlockMult h i₁ j = evenPartBlockMult h i₂ j) :
    i₁ = i₂ := by
  dsimp [evenPartBlockMult] at heq
  by_cases hjh : j ≤ h
  · rw [ite_eq_left hjh, ite_eq_left hjh] at heq; split_ifs at heq <;> omega
  · rw [ite_eq_right hjh, ite_eq_right hjh] at heq
    by_cases h1 : i₁ ≤ h <;> by_cases h2 : i₂ ≤ h
    · rw [ite_eq_left h1, ite_eq_left h2] at heq; split_ifs at heq <;> omega
    · rw [ite_eq_left h1, ite_eq_right h2] at heq; split_ifs at heq <;> omega
    · rw [ite_eq_right h1, ite_eq_left h2] at heq; split_ifs at heq <;> omega
    · rw [ite_eq_right h1, ite_eq_right h2] at heq; split_ifs at heq <;> omega

private lemma evenPartBlockMult_mid_ne {h i u j : ℕ} (hh : 2 ≤ h)
    (hi : 1 ≤ i) (hiu : i < u) (huj : u < j) (hj : j ≤ 2 * h) :
    evenPartBlockMult h i u ≠ evenPartBlockMult h u j := by
  intro heq
  dsimp [evenPartBlockMult] at heq
  by_cases huh : u ≤ h
  · rw [ite_eq_left huh] at heq
    by_cases hjh : j ≤ h
    · rw [ite_eq_left hjh] at heq; split_ifs at heq <;> omega
    · rw [ite_eq_right hjh, ite_eq_left huh] at heq; split_ifs at heq <;> omega
  · rw [ite_eq_right huh, ite_eq_right (by omega : ¬ j ≤ h), ite_eq_right huh] at heq
    by_cases hih : i ≤ h
    · rw [ite_eq_left hih] at heq; split_ifs at heq <;> omega
    · rw [ite_eq_right hih] at heq; split_ifs at heq <;> omega

/-- Star injectivity of `evenPartBlockMultSymm h u` on `Fin (2 * h) \ {u}` ($h \ge 2$). -/
theorem evenPartBlockMultSymm_inj {h : ℕ} (hh : 2 ≤ h) {u v₁ v₂ : Fin (2 * h)}
    (hne₁ : u ≠ v₁) (hne₂ : u ≠ v₂)
    (heq : evenPartBlockMultSymm h u v₁ = evenPartBlockMultSymm h u v₂) :
    v₁ = v₂ := by
  apply Fin.ext
  have hu := u.isLt
  have hv₁ := v₁.isLt
  have hv₂ := v₂.isLt
  have hval₁ : u.val ≠ v₁.val := fun hc ↦ hne₁ (Fin.ext hc)
  have hval₂ : u.val ≠ v₂.val := fun hc ↦ hne₂ (Fin.ext hc)
  dsimp [evenPartBlockMultSymm] at heq
  by_cases h1 : u.val < v₁.val <;> by_cases h2 : u.val < v₂.val
  · rw [ite_eq_left h1, ite_eq_left h2] at heq
    have := evenPartBlockMult_right_inj hh (by omega) (by omega) (by omega) (by omega)
      (by omega) heq
    omega
  · rw [ite_eq_left h1, ite_eq_right h2] at heq
    exact False.elim (evenPartBlockMult_mid_ne hh (by omega) (by omega) (by omega) (by omega)
      heq.symm)
  · rw [ite_eq_right h1, ite_eq_left h2] at heq
    exact False.elim (evenPartBlockMult_mid_ne hh (by omega) (by omega) (by omega) (by omega) heq)
  · rw [ite_eq_right h1, ite_eq_right h2] at heq
    have := evenPartBlockMult_left_inj hh (by omega) (by omega) (by omega) (by omega)
      (by omega) heq
    omega

/-- Global upper bound `evenPartBlockMultSymm h u v < 3 * h - 2` ($h \ge 2$, $u \ne v$). -/
theorem evenPartBlockMultSymm_lt {h : ℕ} (hh : 2 ≤ h) {u v : Fin (2 * h)} (hne : u ≠ v) :
    evenPartBlockMultSymm h u v < 3 * h - 2 := by
  have hb := (evenPartBlockMultSymm_bounds hh hne).2
  have hu := u.isLt
  dsimp [evenPartBlockLo] at hb
  split_ifs at hb <;> omega

/-- At every `u : Fin (2 * h)` ($h \ge 2$), `{evenPartBlockMultSymm h u v | v ≠ u}` is the exact
contiguous interval `Icc (evenPartBlockLo h u) (evenPartBlockLo h u + 2 * h - 2)`. -/
theorem image_evenPartBlockMultSymm_erase_eq_Icc {h : ℕ} (hh : 2 ≤ h) (u : Fin (2 * h)) :
    (univ.erase u).image (evenPartBlockMultSymm h u) =
      Icc (evenPartBlockLo h u) (evenPartBlockLo h u + 2 * h - 2) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
    rw [mem_Icc]
    exact evenPartBlockMultSymm_bounds hh (mem_erase.mp hv).1.symm
  · rw [card_image_of_injOn, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin,
      Nat.card_Icc]
    · omega
    · intro v₁ hv₁ v₂ hv₂ heq
      exact evenPartBlockMultSymm_inj hh (mem_erase.mp hv₁).1.symm (mem_erase.mp hv₂).1.symm heq

/-- Value $h - 1$ of `evenPartBlockMultSymm h u v` ($h \ge 2$, $u \ne v$) occurs exclusively on the
perfect matching $|u - v| = h$ (`v.val = u.val + h ∨ u.val = v.val + h`). -/
theorem evenPartBlockMultSymm_eq_sub_one_iff {h : ℕ} (hh : 2 ≤ h) {u v : Fin (2 * h)}
    (hne : u ≠ v) :
    evenPartBlockMultSymm h u v = h - 1 ↔ v.val = u.val + h ∨ u.val = v.val + h := by
  have hu := u.isLt
  have hv := v.isLt
  have hval : u.val ≠ v.val := fun hc ↦ hne (Fin.ext hc)
  have hlt_iff : ∀ {i j : ℕ}, 1 ≤ i → i < j → j ≤ 2 * h →
      (evenPartBlockMult h i j = h - 1 ↔ j = i + h) := by
    intro i j _ _ _
    dsimp [evenPartBlockMult]
    split_ifs <;> omega
  dsimp [evenPartBlockMultSymm]
  by_cases huv : u.val < v.val
  · rw [ite_eq_left huv, hlt_iff (by omega) (by omega) (by omega)]; omega
  · rw [ite_eq_right huv, hlt_iff (by omega) (by omega) (by omega)]; omega

end EvenPartBlockMult

/-! ### Theorems 1 and 6: Complete graphs $K_n$ -/

section CompleteGraphs

private lemma degree_top_fin {n : ℕ} (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  simp

private lemma isRegularOfDegree_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) :=
  fun v ↦ degree_top_fin v

private theorem colorable_totalGraph_top_odd {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    (⊤ : SimpleGraph (Fin n)).totalGraph.Colorable n := by
  have hm : n % 2 = 1 := Nat.odd_iff.mp hodd
  let vc (i : Fin n) : ℕ := i.val
  let ec (i j : Fin n) : ℕ := ((i.val + j.val) * ((n + 1) / 2)) % n
  refine ⟨mkTotalColoringSymm vc ec ?_ (fun i ↦ i.isLt) (fun _ _ _ ↦ Nat.mod_lt _ hn) ?_ ?_ ?_⟩
  · intro i j _; dsimp [ec]; rw [Nat.add_comm i.val j.val]
  · intro i j hadj hcol; exact hadj.ne (Fin.ext hcol)
  · intro i j hadj hcol
    dsimp [vc, ec] at hcol
    have hdiag := self_add_mul_inv2_eq hm i.isLt
    have heq := add_mul_inv2_inj hm i.isLt j.isLt
      (by simpa [Nat.add_comm] using hdiag.trans hcol)
    exact hadj.ne (Fin.ext heq)
  · intro i j₁ j₂ _ _ hne hcol
    exact hne (Fin.ext (add_mul_inv2_inj hm j₁.isLt j₂.isLt
      (by simpa [Nat.add_comm] using hcol)))

private theorem colorable_totalGraph_top_even {n : ℕ} (heven : Even n) :
    (⊤ : SimpleGraph (Fin n)).totalGraph.Colorable (n + 1) := by
  obtain ⟨C⟩ := colorable_totalGraph_top_odd (Nat.succ_pos n) heven.add_one
  let hom : (⊤ : SimpleGraph (Fin n)).totalGraph →g (⊤ : SimpleGraph (Fin (n + 1))).totalGraph :=
    { toFun := fun
        | Sum.inl v => Sum.inl v.castSucc
        | Sum.inr e => Sum.inr ⟨e.1.map Fin.castSucc, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ u w =>
            exact (Fin.castSucc_injective n).ne (by simpa using he)⟩
      map_rel' := by
        rintro (u | ⟨e₁, he₁⟩) (v | ⟨e₂, he₂⟩) hadj
        · rw [totalGraph_adj_inl_inl] at hadj ⊢
          exact (Fin.castSucc_injective n).ne hadj
        · rw [totalGraph_adj_inl_inr] at hadj ⊢
          exact Sym2.mem_map.mpr ⟨u, hadj, rfl⟩
        · rw [totalGraph_adj_inr_inl] at hadj ⊢
          exact Sym2.mem_map.mpr ⟨v, hadj, rfl⟩
        · rw [totalGraph_adj_inr_inr] at hadj ⊢
          obtain ⟨hne, x, hx₁, hx₂⟩ := hadj
          refine ⟨fun heq ↦ hne (Subtype.ext
            (Sym2.map.injective (Fin.castSucc_injective n) (congrArg Subtype.val heq))),
            x.castSucc, Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩, Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩⟩ }
  exact ⟨C.comp hom⟩

/-- For any $n \ge 1$, the total chromatic number of the complete graph $K_n$ is $n$ if $n$ is odd
and $n + 1$ if $n$ is even. -/
theorem chromaticNumber_totalGraph_top {n : ℕ} (hn : 0 < n) :
    (⊤ : SimpleGraph (Fin n)).totalGraph.chromaticNumber =
      if Odd n then (n : ℕ∞) else (n + 1 : ℕ∞) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hreg := isRegularOfDegree_top_fin n
  have hlo : (n : ℕ∞) ≤ (⊤ : SimpleGraph (Fin n)).totalGraph.chromaticNumber := by
    have h := (⊤ : SimpleGraph (Fin n)).maxDegree_add_one_le_chromaticNumber_totalGraph
    rw [hreg.maxDegree_eq] at h
    have hn_eq : ((n - 1 : ℕ) : ℕ∞) + 1 = (n : ℕ∞) := by exact_mod_cast Nat.sub_add_cancel hn
    rwa [hn_eq] at h
  by_cases hodd : Odd n
  · rw [ite_eq_left hodd]
    exact le_antisymm (colorable_totalGraph_top_odd hn hodd).chromaticNumber_le hlo
  · rw [ite_eq_right hodd]
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    apply le_antisymm (colorable_totalGraph_top_even heven).chromaticNumber_le
    by_contra hlt
    push Not at hlt
    have hcol : (⊤ : SimpleGraph (Fin n)).totalGraph.Colorable ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel hn]
      apply (chromaticNumber_le_iff_colorable (G := _)).mp
      cases h : (⊤ : SimpleGraph (Fin n)).totalGraph.chromaticNumber with
      | top => simp [h] at hlt
      | coe k =>
        rw [h] at hlt
        have hk : k < n + 1 := by exact_mod_cast hlt
        exact_mod_cast Nat.le_of_lt_succ hk
    obtain ⟨C⟩ := hcol
    let v₀ : Fin n := ⟨0, hn⟩
    let c₀ := C (Sum.inl v₀)
    have hpar := card_verts_add_two_mul_card_edges_of_isRegularOfDegree hreg C c₀
    rw [Fintype.card_fin] at hpar
    have hverts_eq : (univ.filter fun v : Fin n ↦ C (Sum.inl v) = c₀) = {v₀} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hv ↦ ?_, fun h ↦ by subst h; rfl⟩
      by_contra hne
      exact C.valid (totalGraph_adj_inl_inl.mpr hne) hv
    rw [hverts_eq, card_singleton] at hpar
    obtain ⟨m, rfl⟩ := heven
    omega

/-- Explicit interval total $(2n - 1)$-coloring of $K_n$ ($n \ge 1$): `vc i = 2 * i` and
`ec i j = i + j`, giving $S[i] = [i, i + n - 1]$ and covering $[0, 2n - 2]$. -/
theorem hasIntervalTotalColoring_top_two_mul_sub_one {n : ℕ} (hn : 0 < n) :
    HasIntervalTotalColoring (⊤ : SimpleGraph (Fin n)) (2 * n - 1) := by
  let vc (i : Fin n) : ℕ := 2 * i.val
  let ec (i j : Fin n) : ℕ := i.val + j.val
  let C := mkTotalColoringSymm (G := (⊤ : SimpleGraph (Fin n))) (t := 2 * n - 1) vc ec
    (fun i j _ ↦ Nat.add_comm i.val j.val)
    (fun i ↦ by dsimp [vc]; have := i.isLt; omega)
    (fun i j _ ↦ by dsimp [ec]; have := i.isLt; have := j.isLt; omega)
    (fun i j hadj hcol ↦ hadj.ne (Fin.ext (by dsimp [vc] at hcol; omega)))
    (fun i j hadj hcol ↦ hadj.ne (Fin.ext (by dsimp [vc, ec] at hcol; omega)))
    (fun i j₁ j₂ _ _ hne hcol ↦ hne (Fin.ext (by dsimp [ec] at hcol; omega)))
  have hspec : ∀ i : Fin n,
      closedStarSpectrum (⊤ : SimpleGraph (Fin n)) C i = Icc i.val (i.val + n - 1) := by
    intro i; apply eq_of_subset_of_card_le
    · intro k hk; rw [mem_Icc]
      obtain rfl | ⟨j, hadj, rfl⟩ := mem_closedStarSpectrum.mp hk
      · rw [mkTotalColoringSymm_inl]; dsimp [vc]; have := i.isLt; omega
      · rw [mkTotalColoringSymm_inr]; dsimp [ec]; have := j.isLt; omega
    · rw [card_closedStarSpectrum, degree_top_fin, Nat.card_Icc]; omega
  refine ⟨C, by omega, ?_, fun i ↦ by rw [hspec i]; exact isNatInterval_Icc _ _⟩
  intro c
  have hc_lt := c.isLt
  by_cases hcn : c.val < n
  · have hmem : c.val ∈ closedStarSpectrum (⊤ : SimpleGraph (Fin n)) C ⟨0, hn⟩ := by
      rw [hspec, mem_Icc]; dsimp; omega
    obtain h | ⟨w, hadj, h⟩ := mem_closedStarSpectrum.mp hmem
    · exact ⟨Sum.inl ⟨0, hn⟩, Fin.ext h⟩
    · exact ⟨Sum.inr ⟨s(⟨0, hn⟩, w), hadj⟩, Fin.ext h⟩
  · let imax : Fin n := ⟨n - 1, by omega⟩
    have hmem : c.val ∈ closedStarSpectrum (⊤ : SimpleGraph (Fin n)) C imax := by
      rw [hspec, mem_Icc]; dsimp [imax]; omega
    obtain h | ⟨w, hadj, h⟩ := mem_closedStarSpectrum.mp hmem
    · exact ⟨Sum.inl imax, Fin.ext h⟩
    · exact ⟨Sum.inr ⟨s(imax, w), hadj⟩, Fin.ext h⟩

/-- For every $n \ge 1$, the complete graph $K_n$ is interval total colorable
($K_n \in \mathcal{T}$). -/
theorem isIntervalTotalColorable_top {n : ℕ} (hn : 0 < n) :
    IsIntervalTotalColorable (⊤ : SimpleGraph (Fin n)) :=
  (hasIntervalTotalColoring_top_two_mul_sub_one hn).isIntervalTotalColorable

/-- For every $n \ge 1$, the maximum interval total span of $K_n$ equals $2n - 1$. -/
theorem maxIntervalTotalSpan_top {n : ℕ} (hn : 0 < n) :
    maxIntervalTotalSpan (⊤ : SimpleGraph (Fin n)) = 2 * n - 1 := by
  apply le_antisymm
  · obtain ⟨C₀, hC₀⟩ := hasIntervalTotalColoring_maxIntervalTotalSpan
      (isIntervalTotalColorable_top hn)
    have ht_pos := hC₀.pos
    obtain ⟨z₀, hz₀⟩ := hC₀.surjective ⟨0, ht_pos⟩
    have hex₀ : ∃ u : Fin n, 0 ∈ closedStarSpectrum (⊤ : SimpleGraph (Fin n)) C₀ u := by
      rcases z₀ with u | ⟨e, he⟩
      · exact ⟨u, mem_closedStarSpectrum.mpr (Or.inl (congrArg Fin.val hz₀))⟩
      · induction e using Sym2.ind with | _ u w =>
        exact ⟨u, mem_closedStarSpectrum.mpr (Or.inr ⟨w, he, congrArg Fin.val hz₀⟩)⟩
    obtain ⟨z₁, hz₁⟩ := hC₀.surjective
      ⟨maxIntervalTotalSpan (⊤ : SimpleGraph (Fin n)) - 1, Nat.sub_lt ht_pos Nat.one_pos⟩
    have hex₁ : ∃ v : Fin n, maxIntervalTotalSpan (⊤ : SimpleGraph (Fin n)) - 1 ∈
        closedStarSpectrum (⊤ : SimpleGraph (Fin n)) C₀ v := by
      rcases z₁ with v | ⟨e, he⟩
      · exact ⟨v, mem_closedStarSpectrum.mpr (Or.inl (congrArg Fin.val hz₁))⟩
      · induction e using Sym2.ind with | _ v w =>
        exact ⟨v, mem_closedStarSpectrum.mpr (Or.inr ⟨w, he, congrArg Fin.val hz₁⟩)⟩
    obtain ⟨u, hu₀⟩ := hex₀
    obtain ⟨v, hv₁⟩ := hex₁
    have hsu := hC₀.closedStarSpectrum_eq_Icc u
    have hsv := hC₀.closedStarSpectrum_eq_Icc v
    rw [degree_top_fin] at hsu hsv
    by_cases huv : u = v
    · subst huv; rw [hsu, mem_Icc] at hu₀ hv₁; omega
    · have hadj : (⊤ : SimpleGraph (Fin n)).Adj u v := huv
      have he_u : (C₀ (Sum.inr ⟨s(u, v), hadj⟩)).val ∈
          closedStarSpectrum (⊤ : SimpleGraph (Fin n)) C₀ u :=
        mem_closedStarSpectrum.mpr (Or.inr ⟨v, hadj, rfl⟩)
      have he_v : (C₀ (Sum.inr ⟨s(u, v), hadj⟩)).val ∈
          closedStarSpectrum (⊤ : SimpleGraph (Fin n)) C₀ v :=
        mem_closedStarSpectrum.mpr (Or.inr ⟨u, hadj.symm,
          congrArg Fin.val (congrArg C₀ (congrArg Sum.inr (Subtype.ext Sym2.eq_swap)))⟩)
      rw [hsu, mem_Icc] at hu₀ he_u
      rw [hsv, mem_Icc] at hv₁ he_v
      omega
  · exact le_maxIntervalTotalSpan (hasIntervalTotalColoring_top_two_mul_sub_one hn)

private theorem three_mul_le_of_hasIntervalTotalColoring_top_even {m t : ℕ} (hm : 0 < m)
    (h : HasIntervalTotalColoring (⊤ : SimpleGraph (Fin (2 * m))) t) :
    3 * m ≤ t := by
  let G := (⊤ : SimpleGraph (Fin (2 * m)))
  obtain ⟨C, hC⟩ := h
  by_contra hlt
  push Not at hlt
  have ht_ge : 2 * m ≤ t := by
    have hcard := card_closedStarSpectrum G C ⟨0, by omega⟩
    rw [degree_top_fin] at hcard
    have hle := card_le_card (s := closedStarSpectrum G C ⟨0, by omega⟩) (t := range t)
      fun k hk ↦ by
        rw [mem_range]
        obtain hc | ⟨_, _, hc⟩ := mem_closedStarSpectrum.mp hk <;> (rw [← hc]; exact (C _).isLt)
    rw [hcard, card_range] at hle
    omega
  have hnot_mid : ∀ v : Fin (2 * m), (C (Sum.inl v)).val ∉ Icc (t - 2 * m) (2 * m - 1) := by
    intro v hmem_mid
    let c₀ := C (Sum.inl v)
    have hmem_all : ∀ u : Fin (2 * m), c₀.val ∈ closedStarSpectrum G C u := by
      intro u
      have hsu := hC.closedStarSpectrum_eq_Icc u
      rw [degree_top_fin] at hsu
      set a := (closedStarSpectrum G C u).min' (closedStarSpectrum_nonempty G C u)
      have hmax_mem : a + (2 * m - 1) ∈ closedStarSpectrum G C u := by
        rw [hsu, mem_Icc]; omega
      have hhi_lt : a + (2 * m - 1) < t := by
        obtain hc | ⟨_, _, hc⟩ := mem_closedStarSpectrum.mp hmax_mem <;>
          (rw [← hc]; exact (C _).isLt)
      rw [hsu, mem_Icc]
      rw [mem_Icc] at hmem_mid
      omega
    have hall : ∀ u : Fin (2 * m),
        (if C (Sum.inl u) = c₀ then 1 else 0) +
          #((G.neighborFinset u).attach.filter fun w ↦
            C (Sum.inr ⟨s(u, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset u w.1).mp w.2)⟩) =
              c₀) = 1 := by
      intro u
      have hc_in := hmem_all u
      by_cases hu : C (Sum.inl u) = c₀
      · rw [ite_eq_left hu]
        suffices h0 : #((G.neighborFinset u).attach.filter fun w ↦
            C (Sum.inr ⟨s(u, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset u w.1).mp w.2)⟩) =
              c₀) = 0 by omega
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w _ hcw
        exact C.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left u w.1)) (hu.trans hcw.symm)
      · rw [ite_eq_right hu, Nat.zero_add, card_eq_one]
        obtain hvc | ⟨w₀, hadj₀, hw₀⟩ := mem_closedStarSpectrum.mp hc_in
        · exact False.elim (hu (Fin.ext hvc))
        · refine ⟨⟨w₀, (G.mem_neighborFinset u w₀).mpr hadj₀⟩, ?_⟩
          ext ⟨w, hw⟩
          simp only [mem_filter, mem_attach, true_and, mem_singleton, Subtype.mk.injEq]
          refine ⟨fun hcw ↦ ?_, fun h ↦ by subst h; exact Fin.ext hw₀⟩
          by_contra hne
          have hedge : (⟨s(u, w), G.mem_edgeSet.mpr ((G.mem_neighborFinset u w).mp hw)⟩ :
              G.edgeSet) ≠ ⟨s(u, w₀), G.mem_edgeSet.mpr hadj₀⟩ := by
            intro he
            rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨_, hww⟩ | ⟨huw, _⟩
            · exact hne hww
            · exact hadj₀.ne huw
          exact C.valid (totalGraph_adj_inr_inr.mpr
            ⟨hedge, u, Sym2.mem_mk_left u w, Sym2.mem_mk_left u w₀⟩)
            (hcw.trans (Fin.ext hw₀).symm)
    have hsum := sum_congr (s₁ := (univ : Finset (Fin (2 * m)))) rfl fun u _ ↦ hall u
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, sum_add_distrib,
      ← card_filter] at hsum
    have hverts_eq : (univ.filter fun u : Fin (2 * m) ↦ C (Sum.inl u) = c₀) = {v} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hu ↦ ?_, fun h ↦ by subst h; rfl⟩
      by_contra hne
      exact C.valid (totalGraph_adj_inl_inl.mpr hne) hu
    rw [hverts_eq, card_singleton] at hsum
    let E_c := G.edgeFinset.attach.filter fun e ↦
      C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c₀
    have he_even : (∑ u : Fin (2 * m),
        #((G.neighborFinset u).attach.filter fun w ↦
          C (Sum.inr ⟨s(u, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset u w.1).mp w.2)⟩) =
            c₀)) = 2 * #E_c := by
      have hfiber : ∀ e ∈ E_c, #(univ.filter fun u : Fin (2 * m) ↦ u ∈ (e.1 : Sym2 _)) = 2 := by
        intro ⟨e, he⟩ _
        induction e using Sym2.ind with | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp he
        have hset : (univ.filter fun u : Fin (2 * m) ↦ u ∈ s(a, b)) = {a, b} := by
          ext u; simp [Sym2.mem_iff]
        rw [hset, card_pair hadj.ne]
      have hswap : ∑ e ∈ E_c, #(univ.filter fun u : Fin (2 * m) ↦ u ∈ (e.1 : Sym2 _)) =
          2 * #E_c := by rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
      rw [← hswap]
      simp only [card_filter]
      trans ∑ u : Fin (2 * m), ∑ e ∈ G.edgeFinset.attach,
          if u ∈ (e.1 : Sym2 _) ∧ C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c₀ then 1 else 0
      · refine sum_congr rfl fun u _ ↦ ?_
        let φ : {w // w ∈ G.neighborFinset u} → {e // e ∈ G.edgeFinset} :=
          fun w ↦ ⟨s(u, w.1), G.mem_edgeFinset.mpr ((G.mem_neighborFinset u w.1).mp w.2)⟩
        have hφ_inj : ∀ a b, φ a = φ b → a = b := by
          intro ⟨w₁, hw₁⟩ ⟨w₂, _⟩ h; ext1
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨_, hwu⟩
          · rfl
          · exact False.elim (((G.mem_neighborFinset u w₁).mp hw₁).ne hwu.symm)
        rw [← sum_image (f := fun e : {e // e ∈ G.edgeFinset} ↦
            if C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c₀ then 1 else 0)
          (fun a _ b _ h ↦ hφ_inj a b h)]
        have himg : (G.neighborFinset u).attach.image φ =
            G.edgeFinset.attach.filter (fun e ↦ u ∈ (e.1 : Sym2 _)) := by
          ext ⟨e, he⟩
          simp only [mem_image, mem_attach, true_and, Subtype.exists, mem_neighborFinset,
            Subtype.mk.injEq, mem_filter, φ]
          refine ⟨fun ⟨w, _, h⟩ ↦ h ▸ Sym2.mem_mk_left u w, fun hu ↦ ?_⟩
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
          exact ⟨w, G.mem_edgeFinset.mp he, rfl⟩
        rw [himg, sum_filter]
        refine sum_congr rfl fun e _ ↦ ?_
        by_cases hu : u ∈ (e.1 : Sym2 _) <;> simp [hu]
      · rw [sum_comm]
        dsimp [E_c]
        rw [sum_filter]
        refine sum_congr rfl fun e _ ↦ ?_
        by_cases hc_eq : C (Sum.inr ⟨e.1, G.mem_edgeFinset.mp e.2⟩) = c₀ <;> simp [hc_eq]
    rw [he_even] at hsum
    omega
  let img := univ.image fun v : Fin (2 * m) ↦ (C (Sum.inl v)).val
  have himg_card : #img = 2 * m := by
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro u v hcol
    by_contra hne
    exact C.valid (totalGraph_adj_inl_inl.mpr hne) (Fin.ext hcol)
  have himg_sub : img ⊆ range t \ Icc (t - 2 * m) (2 * m - 1) := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact mem_sdiff.mpr ⟨mem_range.mpr (C (Sum.inl v)).isLt, hnot_mid v⟩
  have hmid_sub : Icc (t - 2 * m) (2 * m - 1) ⊆ range t := by
    intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
  have hcard_le := card_le_card himg_sub
  rw [himg_card, card_sdiff_of_subset hmid_sub, card_range, Nat.card_Icc] at hcard_le
  omega

/-- Explicit interval total $3m$-coloring of $K_{2m}$ ($m \ge 1$), specializing the 8-clause block
multiplier (`evenPartBlockMultSymm m`) at $n = 1$ for $m \ge 2$ and `2 * 2 - 1 = 3` for $m = 1$. -/
private theorem hasIntervalTotalColoring_top_three_mul {m : ℕ} (hm : 0 < m) :
    HasIntervalTotalColoring (⊤ : SimpleGraph (Fin (2 * m))) (3 * m) := by
  by_cases hm1 : m = 1
  · subst hm1
    exact hasIntervalTotalColoring_top_two_mul_sub_one (n := 2) (by decide)
  · have hm2 : 2 ≤ m := by omega
    let vc (u : Fin (2 * m)) : ℕ :=
      let i := u.val + 1
      if i = 1 then 0
      else if i = 2 then 2 * m
      else if i ≤ m then i - 2
      else if i ≤ 2 * m - 2 then m + i
      else if i = 2 * m - 1 then m - 1
      else 3 * m - 1
    let ec (u v : Fin (2 * m)) : ℕ := evenPartBlockMultSymm m u v + 1
    have hvc_lt : ∀ u : Fin (2 * m), vc u < 3 * m := fun u ↦ by
      have := u.isLt; dsimp [vc]; split_ifs <;> omega
    have hec_lt : ∀ ⦃u v : Fin (2 * m)⦄, (⊤ : SimpleGraph (Fin (2 * m))).Adj u v →
        ec u v < 3 * m := fun u v hadj ↦ by
      dsimp [ec]; have := evenPartBlockMultSymm_lt hm2 hadj.ne; omega
    have hvv : ∀ ⦃u v : Fin (2 * m)⦄, (⊤ : SimpleGraph (Fin (2 * m))).Adj u v → vc u ≠ vc v := by
      intro u v hadj hcol
      have hu := u.isLt; have hv := v.isLt
      have hne : u.val ≠ v.val := fun h ↦ hadj.ne (Fin.ext h)
      dsimp [vc] at hcol
      split_ifs at hcol <;> omega
    have hve : ∀ ⦃u v : Fin (2 * m)⦄, (⊤ : SimpleGraph (Fin (2 * m))).Adj u v → vc u ≠ ec u v := by
      intro u v hadj hcol
      have hu := u.isLt
      have hb := evenPartBlockMultSymm_bounds hm2 hadj.ne
      dsimp [vc, ec] at hcol
      dsimp [evenPartBlockLo] at hb
      split_ifs at hcol hb <;> omega
    let C := mkTotalColoringSymm (G := (⊤ : SimpleGraph (Fin (2 * m)))) (t := 3 * m) vc ec
      (fun u v hadj ↦ congrArg (· + 1) (evenPartBlockMultSymm_symm hadj.ne))
      hvc_lt hec_lt hvv hve
      (fun u v₁ v₂ ha₁ ha₂ hne hcol ↦
        hne (evenPartBlockMultSymm_inj hm2 ha₁.ne ha₂.ne (Nat.add_right_cancel hcol)))
    let loStar (u : Fin (2 * m)) : ℕ :=
      let i := u.val + 1
      if i = 1 then 0
      else if i = 2 then 1
      else if i ≤ m then i - 2
      else if i ≤ 2 * m - 2 then i - m + 1
      else if i = 2 * m - 1 then m - 1
      else m
    have hspec : ∀ u : Fin (2 * m),
        closedStarSpectrum (⊤ : SimpleGraph (Fin (2 * m))) C u =
          Icc (loStar u) (loStar u + 2 * m - 1) := by
      intro u; apply eq_of_subset_of_card_le
      · intro k hk; rw [mem_Icc]
        have hu := u.isLt
        obtain rfl | ⟨v, hadj, rfl⟩ := mem_closedStarSpectrum.mp hk
        · rw [mkTotalColoringSymm_inl]; dsimp [vc, loStar]; split_ifs <;> omega
        · rw [mkTotalColoringSymm_inr]; dsimp [ec, loStar]
          have hb := evenPartBlockMultSymm_bounds hm2 hadj.ne
          dsimp [evenPartBlockLo] at hb
          split_ifs at hb ⊢ <;> omega
      · rw [card_closedStarSpectrum, degree_top_fin, Nat.card_Icc]; omega
    refine ⟨C, by omega, ?_, fun u ↦ by rw [hspec u]; exact isNatInterval_Icc _ _⟩
    intro c
    have hc_lt := c.isLt
    by_cases hc_lo : c.val ≤ 2 * m - 1
    · have hmem : c.val ∈ closedStarSpectrum (⊤ : SimpleGraph (Fin (2 * m))) C ⟨0, by omega⟩ := by
        rw [hspec, mem_Icc]; dsimp [loStar]; omega
      obtain h | ⟨w, hadj, h⟩ := mem_closedStarSpectrum.mp hmem
      · exact ⟨Sum.inl ⟨0, by omega⟩, Fin.ext h⟩
      · exact ⟨Sum.inr ⟨s(⟨0, by omega⟩, w), hadj⟩, Fin.ext h⟩
    · let umax : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      have hmem : c.val ∈ closedStarSpectrum (⊤ : SimpleGraph (Fin (2 * m))) C umax := by
        rw [hspec, mem_Icc]
        have hm_val : loStar umax = m := by dsimp [loStar, umax]; split_ifs <;> omega
        rw [hm_val]; omega
      obtain h | ⟨w, hadj, h⟩ := mem_closedStarSpectrum.mp hmem
      · exact ⟨Sum.inl umax, Fin.ext h⟩
      · exact ⟨Sum.inr ⟨s(umax, w), hadj⟩, Fin.ext h⟩

/-- For any $n \ge 1$, the minimum interval total span of $K_n$ is $n$ if $n$ is odd and
$3n / 2$ if $n$ is even. -/
theorem minIntervalTotalSpan_top {n : ℕ} (hn : 0 < n) :
    minIntervalTotalSpan (⊤ : SimpleGraph (Fin n)) =
      if Odd n then n else 3 * n / 2 := by
  by_cases hodd : Odd n
  · rw [ite_eq_left hodd]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hchi := chromaticNumber_totalGraph_top hn
    rw [ite_eq_left hodd] at hchi
    have hchi' : (⊤ : SimpleGraph (Fin n)).totalGraph.chromaticNumber = ((n - 1) + 1 : ℕ∞) := by
      rw [hchi]
      exact_mod_cast (Nat.sub_add_cancel hn).symm
    have hmin := (minIntervalTotalSpan_eq_of_isRegularOfDegree (isRegularOfDegree_top_fin n)
      hchi').2
    omega
  · rw [ite_eq_right hodd]
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, rfl⟩ := heven
    have hm : 0 < m := by omega
    have hrw_n : m + m = 2 * m := by ring
    have hrw_3 : 3 * (2 * m) / 2 = 3 * m := by omega
    rw [hrw_n, hrw_3]
    apply le_antisymm
    · exact minIntervalTotalSpan_le (hasIntervalTotalColoring_top_three_mul hm)
    · exact three_mul_le_of_hasIntervalTotalColoring_top_even hm
        (hasIntervalTotalColoring_minIntervalTotalSpan (isIntervalTotalColorable_top (by omega)))

/-- Concrete intended-domain evaluation on $K_6$ ($n = 6$):
$\chi''(K_6) = 7$, $w_\tau(K_6) = 9$, and $W_\tau(K_6) = 11$. -/
theorem completeGraph_six_spans :
    (⊤ : SimpleGraph (Fin 6)).totalGraph.chromaticNumber = 7 ∧
      minIntervalTotalSpan (⊤ : SimpleGraph (Fin 6)) = 9 ∧
      maxIntervalTotalSpan (⊤ : SimpleGraph (Fin 6)) = 11 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [chromaticNumber_totalGraph_top (by decide)]; decide
  · rw [minIntervalTotalSpan_top (by decide)]; decide
  · rw [maxIntervalTotalSpan_top (by decide)]

end CompleteGraphs

end Papers.arxiv_1408_2317
