/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, Kevin Walker, "The centre
   of the extended Haagerup subfactor has 22 simple objects", arXiv:1404.3955 (v1),
   https://arxiv.org/abs/1404.3955. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_1404_3955.OstrikCriterion13
public import Papers.arxiv_1404_3955.Fusion2Category
public import Papers.arxiv_1404_3955.SearchCert

/-!
# The data of Section 3: fusion rules, dimensions and the matrix `M`

Section 3 of Morrison and Walker (arXiv:1404.3955v1) applies the method of Section 2 to the
extended Haagerup subfactor. This module transcribes the input data printed there and verifies
the relations among them that the paper asserts.

* **Fusion rules.** `eh1Fusion` and `eh2Fusion` are the fusion rings of the two even parts `EH1`
  (6 simple objects) and `EH2` (8 simple objects); `ehLeftMod` and `ehRightMod` are the left and
  right module structures of the bimodule category between them (6 simple objects). As in the
  paper, `eh1Fusion i j k` is the multiplicity of `X_k` in `X_i X_j`. Associativity of all four
  structures and their compatibility are checked by evaluation.
* **The matrix `M`.** `ehM` is the `14 × 14` matrix of dimensions of annular Hom spaces printed
  in the paper, and `ehM_eq_equation_1_1` checks that it is what Equation (1.1) gives for the
  fusion rules above.
* **Rank reduction.** `ehM` has rank 6. `ehMPrime` is the `6 × 6` matrix `M'` of the paper, the
  submatrix of `ehM` on the rows and columns `ehIdx = (1, 7, 13, 8, 6, 4)` (counting from 1), and
  `ehR` is the `14 × 6` matrix `R` with `M = R M' Rᵀ` (`ehM_eq_R_MPrime_RT`), as in Theorem 2.2.
* **Dimensions.** All dimensions lie in the ring `ℤ[η₁, η₂]` of integers of the cubic subfield of
  `ℚ(ζ₁₃)`, represented exactly by `CubicInt`. `eh1DimCubic` and `eh2DimCubic` are the dimensions
  of the simple objects, `ehV` the two padded dimension vectors `v_EH1`, `v_EH2` of the paper,
  `ehDimD` (from `OstrikCriterion13.lean`) the global dimension, and `ehVR` the reduced vector
  `v R`. That the dimensions are characters of the fusion rules, and that their squares sum to
  the global dimension, are identities in `ℤ[η₁, η₂]` checked by evaluation.
* **The algebraic condition, computably.** `isAlgCol_ehVR_iff` turns the algebraic conditions of
  Section 2 on a column `w ∈ ℕ⁶` into the Boolean test `ehIsValidCubic (ehDotVR w)`.

The tables are stored as nested array literals, which the kernel can index quickly.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix BigOperators

section FusionRingsAndBimodule

/-- The fusion rules of `EH1`, as printed in Section 3: six `6 × 6` matrices, the `i`-th of which
is the matrix of left multiplication by `X_i`. -/
@[expose]
def eh1FusionData : Array (Array (Array ℕ)) :=
#[
  #[
    #[1, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 1]
  ],
  #[
    #[0, 1, 0, 0, 0, 0],
    #[1, 1, 1, 0, 0, 0],
    #[0, 1, 1, 1, 0, 0],
    #[0, 0, 1, 1, 1, 1],
    #[0, 0, 0, 1, 2, 1],
    #[0, 0, 0, 1, 1, 0]
  ],
  #[
    #[0, 0, 1, 0, 0, 0],
    #[0, 1, 1, 1, 0, 0],
    #[1, 1, 1, 1, 1, 1],
    #[0, 1, 1, 2, 3, 1],
    #[0, 0, 1, 3, 3, 2],
    #[0, 0, 1, 1, 2, 1]
  ],
  #[
    #[0, 0, 0, 1, 0, 0],
    #[0, 0, 1, 1, 1, 1],
    #[0, 1, 1, 2, 3, 1],
    #[1, 1, 2, 4, 5, 3],
    #[0, 1, 3, 5, 6, 3],
    #[0, 1, 1, 3, 3, 2]
  ],
  #[
    #[0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 1, 2, 1],
    #[0, 0, 1, 3, 3, 2],
    #[0, 1, 3, 5, 6, 3],
    #[1, 2, 3, 6, 7, 4],
    #[0, 1, 2, 3, 4, 2]
  ],
  #[
    #[0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 1, 1, 0],
    #[0, 0, 1, 1, 2, 1],
    #[0, 1, 1, 3, 3, 2],
    #[0, 1, 2, 3, 4, 2],
    #[1, 0, 1, 2, 2, 1]
  ]
]

/-- The fusion rules of the even part `EH1`: `eh1Fusion i j k` is the multiplicity of `X_k` in
`X_i X_j`. -/
@[expose]
def eh1Fusion (i : Fin 6) (j : Fin 6) (k : Fin 6) : ℕ :=
  ((eh1FusionData.getD i.val #[]).getD j.val #[]).getD k.val 0

/-- The fusion rules of `EH2`, as printed in Section 3: eight `8 × 8` matrices. -/
@[expose]
def eh2FusionData : Array (Array (Array ℕ)) :=
#[
  #[
    #[1, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 0, 1]
  ],
  #[
    #[0, 1, 0, 0, 0, 0, 0, 0],
    #[1, 1, 1, 0, 0, 0, 0, 0],
    #[0, 1, 1, 1, 0, 0, 0, 0],
    #[0, 0, 1, 1, 1, 1, 0, 0],
    #[0, 0, 0, 1, 1, 1, 0, 1],
    #[0, 0, 0, 1, 1, 1, 1, 0],
    #[0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0]
  ],
  #[
    #[0, 0, 1, 0, 0, 0, 0, 0],
    #[0, 1, 1, 1, 0, 0, 0, 0],
    #[1, 1, 1, 1, 1, 1, 0, 0],
    #[0, 1, 1, 2, 2, 2, 1, 1],
    #[0, 0, 1, 2, 2, 2, 1, 0],
    #[0, 0, 1, 2, 2, 2, 0, 1],
    #[0, 0, 0, 1, 1, 0, 0, 0],
    #[0, 0, 0, 1, 0, 1, 0, 0]
  ],
  #[
    #[0, 0, 0, 1, 0, 0, 0, 0],
    #[0, 0, 1, 1, 1, 1, 0, 0],
    #[0, 1, 1, 2, 2, 2, 1, 1],
    #[1, 1, 2, 4, 4, 4, 1, 1],
    #[0, 1, 2, 4, 3, 4, 1, 1],
    #[0, 1, 2, 4, 4, 3, 1, 1],
    #[0, 0, 1, 1, 1, 1, 0, 1],
    #[0, 0, 1, 1, 1, 1, 1, 0]
  ],
  #[
    #[0, 0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 1, 1, 1, 1, 0],
    #[0, 0, 1, 2, 2, 2, 0, 1],
    #[0, 1, 2, 4, 3, 4, 1, 1],
    #[1, 1, 2, 3, 4, 3, 1, 1],
    #[0, 1, 2, 4, 3, 3, 1, 1],
    #[0, 1, 0, 1, 1, 1, 1, 0],
    #[0, 0, 1, 1, 1, 1, 0, 0]
  ],
  #[
    #[0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 1, 1, 1, 0, 1],
    #[0, 0, 1, 2, 2, 2, 1, 0],
    #[0, 1, 2, 4, 4, 3, 1, 1],
    #[0, 1, 2, 4, 3, 3, 1, 1],
    #[1, 1, 2, 3, 3, 4, 1, 1],
    #[0, 0, 1, 1, 1, 1, 0, 0],
    #[0, 1, 0, 1, 1, 1, 0, 1]
  ],
  #[
    #[0, 0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 1, 0, 1, 0, 0],
    #[0, 0, 1, 1, 1, 1, 0, 1],
    #[0, 0, 1, 1, 1, 1, 0, 0],
    #[0, 1, 0, 1, 1, 1, 1, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0],
    #[1, 0, 0, 0, 1, 0, 0, 0]
  ],
  #[
    #[0, 0, 0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 1, 1, 0, 0, 0],
    #[0, 0, 1, 1, 1, 1, 1, 0],
    #[0, 1, 0, 1, 1, 1, 0, 1],
    #[0, 0, 1, 1, 1, 1, 0, 0],
    #[1, 0, 0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 1, 0, 0, 0, 0]
  ]
]

/-- The fusion rules of the even part `EH2`: `eh2Fusion i j k` is the multiplicity of `Y_k` in
`Y_i Y_j`. -/
@[expose]
def eh2Fusion (i : Fin 8) (j : Fin 8) (k : Fin 8) : ℕ :=
  ((eh2FusionData.getD i.val #[]).getD j.val #[]).getD k.val 0

/-- Duality on the simple objects of `EH2`: the last two are dual to each other and the others
are self-dual. (Every simple object of `EH1` is self-dual.) -/
@[expose]
def eh2Dual : Fin 8 → Fin 8
  | ⟨6, _⟩ => ⟨7, by omega⟩
  | ⟨7, _⟩ => ⟨6, by omega⟩
  | i => i

lemma eh2Dual_involutive (y : Fin 8) : eh2Dual (eh2Dual y) = y := by
  revert y; decide

/-- The left module structure of the bimodule category, as printed in Section 3. -/
@[expose]
def ehLeftModData : Array (Array (Array ℕ)) :=
#[
  #[
    #[1, 0, 0, 0, 0, 0],
    #[0, 1, 0, 0, 0, 0],
    #[0, 0, 1, 0, 0, 0],
    #[0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 1]
  ],
  #[
    #[1, 1, 0, 0, 0, 0],
    #[1, 1, 1, 0, 0, 0],
    #[0, 1, 1, 1, 0, 0],
    #[0, 0, 1, 2, 1, 1],
    #[0, 0, 0, 1, 1, 0],
    #[0, 0, 0, 1, 0, 1]
  ],
  #[
    #[0, 1, 1, 0, 0, 0],
    #[1, 1, 1, 1, 0, 0],
    #[1, 1, 1, 2, 1, 1],
    #[0, 1, 2, 4, 2, 2],
    #[0, 0, 1, 2, 0, 1],
    #[0, 0, 1, 2, 1, 0]
  ],
  #[
    #[0, 0, 1, 1, 0, 0],
    #[0, 1, 1, 2, 1, 1],
    #[1, 1, 2, 4, 2, 2],
    #[1, 2, 4, 8, 3, 3],
    #[0, 1, 2, 3, 1, 2],
    #[0, 1, 2, 3, 2, 1]
  ],
  #[
    #[0, 0, 0, 1, 1, 1],
    #[0, 0, 1, 3, 1, 1],
    #[0, 1, 3, 5, 2, 2],
    #[1, 3, 5, 9, 4, 4],
    #[1, 1, 2, 4, 2, 1],
    #[1, 1, 2, 4, 1, 2]
  ],
  #[
    #[0, 0, 0, 1, 0, 0],
    #[0, 0, 1, 1, 1, 1],
    #[0, 1, 1, 3, 1, 1],
    #[1, 1, 3, 5, 2, 2],
    #[0, 1, 1, 2, 1, 1],
    #[0, 1, 1, 2, 1, 1]
  ]
]

/-- The left action of `EH1` on the bimodule category: `ehLeftMod i j k` is the multiplicity of
`M_k` in `X_i M_j`. -/
@[expose]
def ehLeftMod (i : Fin 6) (j : Fin 6) (k : Fin 6) : ℕ :=
  ((ehLeftModData.getD i.val #[]).getD j.val #[]).getD k.val 0

/-- The right module structure of the bimodule category, as printed in Section 3. -/
@[expose]
def ehRightModData : Array (Array (Array ℕ)) :=
#[
  #[
    #[1, 0, 0, 0, 0, 0],
    #[1, 1, 0, 0, 0, 0],
    #[0, 1, 1, 0, 0, 0],
    #[0, 0, 1, 1, 0, 0],
    #[0, 0, 0, 1, 1, 0],
    #[0, 0, 0, 1, 0, 1],
    #[0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 0, 1, 0]
  ],
  #[
    #[0, 1, 0, 0, 0, 0],
    #[1, 1, 1, 0, 0, 0],
    #[1, 1, 1, 1, 0, 0],
    #[0, 1, 1, 2, 1, 1],
    #[0, 0, 1, 2, 1, 1],
    #[0, 0, 1, 2, 1, 1],
    #[0, 0, 0, 1, 0, 0],
    #[0, 0, 0, 1, 0, 0]
  ],
  #[
    #[0, 0, 1, 0, 0, 0],
    #[0, 1, 1, 1, 0, 0],
    #[1, 1, 1, 2, 1, 1],
    #[1, 1, 2, 4, 2, 2],
    #[0, 1, 2, 4, 1, 2],
    #[0, 1, 2, 4, 2, 1],
    #[0, 0, 1, 1, 1, 0],
    #[0, 0, 1, 1, 0, 1]
  ],
  #[
    #[0, 0, 0, 1, 0, 0],
    #[0, 0, 1, 2, 1, 1],
    #[0, 1, 2, 4, 2, 2],
    #[1, 2, 4, 8, 3, 3],
    #[1, 2, 4, 7, 3, 3],
    #[1, 2, 4, 7, 3, 3],
    #[0, 1, 1, 2, 1, 1],
    #[0, 1, 1, 2, 1, 1]
  ],
  #[
    #[0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 1, 0, 1],
    #[0, 0, 1, 2, 1, 0],
    #[0, 1, 2, 3, 1, 2],
    #[1, 1, 1, 3, 2, 1],
    #[0, 1, 2, 3, 1, 1],
    #[1, 0, 0, 1, 0, 1],
    #[0, 0, 1, 1, 0, 0]
  ],
  #[
    #[0, 0, 0, 0, 0, 1],
    #[0, 0, 0, 1, 1, 0],
    #[0, 0, 1, 2, 0, 1],
    #[0, 1, 2, 3, 2, 1],
    #[0, 1, 2, 3, 1, 1],
    #[1, 1, 1, 3, 1, 2],
    #[0, 0, 1, 1, 0, 0],
    #[1, 0, 0, 1, 1, 0]
  ]
]

/-- The right action of `EH2` on the bimodule category: `ehRightMod i j k` is the multiplicity of
`M_k` in `M_i Y_j`. -/
@[expose]
def ehRightMod (i : Fin 6) (j : Fin 8) (k : Fin 6) : ℕ :=
  ((ehRightModData.getD i.val #[]).getD j.val #[]).getD k.val 0

/-- The fusion rules of `EH1` are associative. -/
theorem eh1Fusion_assoc :
    ∀ a b c l : Fin 6,
      ∑ m : Fin 6, eh1Fusion a b m * eh1Fusion m c l =
      ∑ m : Fin 6, eh1Fusion b c m * eh1Fusion a m l := by
  decide

/-- The fusion rules of `EH2` are associative. -/
theorem eh2Fusion_assoc :
    ∀ a b c l : Fin 8,
      ∑ m : Fin 8, eh2Fusion a b m * eh2Fusion m c l =
      ∑ m : Fin 8, eh2Fusion b c m * eh2Fusion a m l := by
  decide

/-- The left action is associative: `(X_a X_b) M_j = X_a (X_b M_j)`. -/
theorem ehLeftMod_assoc :
    ∀ a b j l : Fin 6,
      ∑ c : Fin 6, eh1Fusion a b c * ehLeftMod c j l =
      ∑ m : Fin 6, ehLeftMod b j m * ehLeftMod a m l := by
  decide

/-- The right action is associative: `(M_m Y₁) Y₂ = M_m (Y₁ Y₂)`. -/
theorem ehRightMod_assoc :
    ∀ (m k : Fin 6) (y₁ y₂ : Fin 8),
      ∑ n : Fin 6, ehRightMod m y₁ n * ehRightMod n y₂ k =
      ∑ y₃ : Fin 8, eh2Fusion y₁ y₂ y₃ * ehRightMod m y₃ k := by
  decide

/-- The two actions commute: `(X_a M_m) Y_y = X_a (M_m Y_y)`. -/
theorem ehBimod_compat :
    ∀ (a m k : Fin 6) (y : Fin 8),
      ∑ n : Fin 6, ehLeftMod a m n * ehRightMod n y k =
      ∑ n : Fin 6, ehRightMod m y n * ehLeftMod a n k := by
  decide

end FusionRingsAndBimodule

section AnnularAndReducedMatrices

/-- The entries of the matrix `M` printed in Section 3. -/
@[expose]
def ehMData : Array (Array ℕ) :=
#[
  #[6, 5, 8, 13, 15, 9, 6, 5, 8, 13, 12, 12, 3, 3],
  #[5, 19, 26, 45, 52, 28, 7, 17, 28, 43, 41, 41, 11, 11],
  #[8, 26, 56, 93, 110, 60, 6, 28, 54, 95, 84, 84, 26, 26],
  #[13, 45, 93, 181, 211, 115, 13, 45, 93, 181, 163, 163, 48, 48],
  #[15, 52, 110, 211, 259, 138, 16, 51, 111, 210, 199, 199, 60, 60],
  #[9, 28, 60, 115, 138, 79, 8, 29, 59, 116, 108, 108, 30, 30],
  #[6, 7, 6, 13, 16, 8, 8, 5, 8, 11, 13, 13, 3, 3],
  #[5, 17, 28, 45, 51, 29, 5, 17, 28, 45, 40, 40, 11, 11],
  #[8, 28, 54, 93, 111, 59, 8, 28, 54, 93, 85, 85, 26, 26],
  #[13, 43, 95, 181, 210, 116, 11, 45, 93, 183, 162, 162, 48, 48],
  #[12, 41, 84, 163, 199, 108, 13, 40, 85, 162, 154, 154, 45, 45],
  #[12, 41, 84, 163, 199, 108, 13, 40, 85, 162, 154, 154, 45, 45],
  #[3, 11, 26, 48, 60, 30, 3, 11, 26, 48, 45, 45, 15, 15],
  #[3, 11, 26, 48, 60, 30, 3, 11, 26, 48, 45, 45, 15, 15]
]

/-- The `14 × 14` matrix `M` of Section 3. Its rows and columns are indexed by the six simple
objects of `EH1` followed by the eight simple objects of `EH2`, and its entries are the
dimensions of the Hom spaces between their images in the annular category. -/
@[expose]
def ehM : Matrix (Fin 14) (Fin 14) ℕ :=
  fun i j => (ehMData.getD i.val #[]).getD j.val 0

/-- The entries of the matrix `M'` printed in Section 3. -/
@[expose]
def ehMPrimeData : Array (Array ℕ) :=
#[
  #[6, 6, 3, 5, 9, 13],
  #[6, 8, 3, 5, 8, 13],
  #[3, 3, 15, 11, 30, 48],
  #[5, 5, 11, 17, 29, 45],
  #[9, 8, 30, 29, 79, 115],
  #[13, 13, 48, 45, 115, 181]
]

/-- The `6 × 6` matrix `M'` of Section 3: a nonsingular principal submatrix of `M` of full rank
(`ehMPrime_eq_submatrix`). -/
@[expose]
def ehMPrime : Matrix (Fin 6) (Fin 6) ℕ :=
  fun i j => (ehMPrimeData.getD i.val #[]).getD j.val 0

/-- The entries of the matrix `R` printed in Section 3. They are integers. -/
@[expose]
def ehRIntData : Array (Array ℤ) :=
#[
  #[1, 0, 0, 0, 0, 0],
  #[-1, 1, 0, 1, 0, 0],
  #[1, -1, 1, 1, 0, 0],
  #[0, 0, 0, 0, 0, 1],
  #[-1, 1, 2, 0, 1, 0],
  #[0, 0, 0, 0, 1, 0],
  #[0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0],
  #[0, 0, 1, 1, 0, 0],
  #[1, -1, 0, 0, 0, 1],
  #[-1, 1, 1, 0, 1, 0],
  #[-1, 1, 1, 0, 1, 0],
  #[0, 0, 1, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0]
]

/-- The matrix `R` of Section 3, with integer entries. -/
@[expose]
def ehRInt : Matrix (Fin 14) (Fin 6) ℤ :=
  fun i j => (ehRIntData.getD i.val #[]).getD j.val 0

/-- The `14 × 6` matrix `R` of Section 3, as a rational matrix: `M = R M' Rᵀ`
(`ehM_eq_R_MPrime_RT`), and `R` restricts to the identity on the rows `ehIdx`
(`ehR_submatrix_id`). -/
@[expose]
def ehR : Matrix (Fin 14) (Fin 6) ℚ := ehRInt.map (Int.cast : ℤ → ℚ)

/-- The rows and columns of `M` that form `M'`: in the paper's numbering from 1, the rows
`1, 7, 13, 8, 6, 4`. -/
@[expose]
def ehIdx : Fin 6 → Fin 14 := ![0, 6, 12, 7, 5, 3]

/-- The matrix `M'` in the packed form used by the search. -/
@[expose]
def ehMPrimeSym : SymMat6 :=
  ⟨6, 6, 3, 5, 9, 13,
      8, 3, 5, 8, 13,
         15, 11, 30, 48,
             17, 29, 45,
                 79, 115,
                     181⟩

lemma ehMPrimeSym_toIntMat :
    ehMPrimeSym.toIntMat = ehMPrime.map (Nat.cast : ℕ → ℤ) := by
  decide

/-- **Equation (1.1) for the extended Haagerup subfactor.** The printed matrix `ehM` is what
Equation (1.1) of the paper produces from the fusion rules: writing `ehM` in blocks along
`14 = 6 + 8` (simple objects of `EH1`, then of `EH2`), each entry is the dimension
`∑_{W, Z} N_{Y Z}^W N_{Z X}^W` of the corresponding annular Hom space, where the multiplicities
are those of `EH1`, of `EH2`, or of the bimodule actions according to the block. -/
theorem ehM_eq_equation_1_1 :
    (∀ x y : Fin 6,
      ehM (Fin.castAdd 8 x) (Fin.castAdd 8 y) =
        ∑ w : Fin 6, ∑ z : Fin 6, eh1Fusion y z w * eh1Fusion z x w) ∧
    (∀ (x : Fin 6) (y : Fin 8),
      ehM (Fin.castAdd 8 x) (Fin.natAdd 6 y) =
        ∑ w : Fin 6, ∑ z : Fin 6, ehRightMod z (eh2Dual y) w * ehLeftMod x z w) ∧
    (∀ (x : Fin 8) (y : Fin 6),
      ehM (Fin.natAdd 6 x) (Fin.castAdd 8 y) =
        ∑ w : Fin 6, ∑ z : Fin 6, ehLeftMod y z w * ehRightMod z x w) ∧
    (∀ x y : Fin 8,
      ehM (Fin.natAdd 6 x) (Fin.natAdd 6 y) =
        ∑ w : Fin 8, ∑ z : Fin 8, eh2Fusion y z w * eh2Fusion z x w) := by
  decide

lemma ehMPrime_eq_submatrix : ehM.submatrix ehIdx ehIdx = ehMPrime := by
  decide

lemma ehR_submatrix_id :
    ∀ i j : Fin 6, ehR (ehIdx i) j = (1 : Matrix (Fin 6) (Fin 6) ℚ) i j := by
  have hZ : ∀ i j : Fin 6, ehRInt (ehIdx i) j = if i = j then 1 else 0 := by decide
  intro i j
  simp only [ehR, Matrix.map_apply, hZ i j, Matrix.one_apply]
  split_ifs <;> simp

lemma ehM_eq_R_MPrime_RT :
    ehM.map (Nat.cast : ℕ → ℚ) =
      ehR * (ehM.submatrix ehIdx ehIdx).map (Nat.cast : ℕ → ℚ) * ehRᵀ := by
  have hZ : ehM.map (Nat.cast : ℕ → ℤ) =
      ehRInt * (ehM.submatrix ehIdx ehIdx).map (Nat.cast : ℕ → ℤ) * ehRIntᵀ := by decide
  ext i j
  have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hZ i) j)
  simpa [ehR, Matrix.mul_apply, Matrix.transpose_apply] using hij

end AnnularAndReducedMatrices

section QuantumDimensions

/-! ### Dimensions

All dimensions of the extended Haagerup subfactor are algebraic integers in the cubic field
`ℚ(η₁)`, and we record them as elements `a + b η₁ + c η₂` of `CubicInt`. Identities among them
are then identities in the ring `CubicInt`, which the kernel checks by evaluation, and which
transfer to `ℂ` along the ring homomorphism `CubicInt.toComplex`. -/

/-- Closes a goal which is the image under `CubicInt.toComplex` of an identity `h` in
`CubicInt`. -/
local macro "cubic_transfer " h:term : tactic =>
  `(tactic| simpa [CubicInt.toComplex_sum] using congrArg CubicInt.toComplex $h)

/-- The dimensions of the six simple objects of `EH1`, in the basis `1, η₁, η₂`. -/
@[expose]
def eh1DimCubic : Fin 6 → CubicInt
  | ⟨0, _⟩ => ⟨1, 0, 0⟩
  | ⟨1, _⟩ => ⟨2, 1, 0⟩
  | ⟨2, _⟩ => ⟨3, 1, -1⟩
  | ⟨3, _⟩ => ⟨4, 1, -3⟩
  | ⟨4, _⟩ => ⟨4, 1, -4⟩
  | ⟨5, _⟩ => ⟨2, 1, -2⟩

/-- The dimensions of the eight simple objects of `EH2`, in the basis `1, η₁, η₂`. -/
@[expose]
def eh2DimCubic : Fin 8 → CubicInt
  | ⟨0, _⟩ => ⟨1, 0, 0⟩
  | ⟨1, _⟩ => ⟨2, 1, 0⟩
  | ⟨2, _⟩ => ⟨3, 1, -1⟩
  | ⟨3, _⟩ => ⟨4, 1, -3⟩
  | ⟨4, _⟩ => ⟨3, 1, -3⟩
  | ⟨5, _⟩ => ⟨3, 1, -3⟩
  | ⟨6, _⟩ => ⟨1, 0, -1⟩
  | ⟨7, _⟩ => ⟨1, 0, -1⟩

lemma eh2DimCubic_dual (y : Fin 8) : eh2DimCubic (eh2Dual y) = eh2DimCubic y := by
  revert y
  decide

/-- The index `δ² = 3 + η₁` of the subfactor. -/
@[expose]
def ehIndexCubic : CubicInt := ⟨3, 1, 0⟩

lemma ehIndexCubic_ne_zero : ehIndexCubic.toComplex ≠ 0 := by
  rw [Ne, CubicInt.toComplex_eq_zero_iff]
  decide

/-- The dimensions of the six simple bimodules, multiplied by `δ`: the bimodule `M_m` has
dimension `(ehBimodNumCubic m).toComplex / δ`, where `δ² = 3 + η₁`. -/
@[expose]
def ehBimodNumCubic : Fin 6 → CubicInt
  | ⟨0, _⟩ => ⟨3, 1, 0⟩
  | ⟨1, _⟩ => ⟨5, 2, -1⟩
  | ⟨2, _⟩ => ⟨7, 2, -4⟩
  | ⟨3, _⟩ => ⟨10, 3, -9⟩
  | ⟨4, _⟩ => ⟨4, 1, -4⟩
  | ⟨5, _⟩ => ⟨4, 1, -4⟩

/-- The squares of the dimensions of `EH1` sum to the global dimension `ehDimD`. -/
theorem eh1_sum_dim_sq :
    ∑ i : Fin 6, (eh1DimCubic i).toComplex ^ 2 = ehDimD.toComplex := by
  have h : ∑ i : Fin 6, eh1DimCubic i ^ 2 = ehDimD := by decide +kernel
  cubic_transfer h

/-- The squares of the dimensions of `EH2` sum to the global dimension `ehDimD`. -/
theorem eh2_sum_dim_sq :
    ∑ i : Fin 8, (eh2DimCubic i).toComplex ^ 2 = ehDimD.toComplex := by
  have h : ∑ i : Fin 8, eh2DimCubic i ^ 2 = ehDimD := by decide +kernel
  cubic_transfer h

/-- The dimension function is a character of the fusion ring of `EH1`:
`∑_c N_{ab}^c dim X_c = dim X_a dim X_b`. -/
theorem eh1Dim_character :
    ∀ a b : Fin 6,
      ∑ c : Fin 6, (eh1Fusion a b c : ℂ) * (eh1DimCubic c).toComplex =
        (eh1DimCubic a).toComplex * (eh1DimCubic b).toComplex := by
  have h : ∀ a b : Fin 6, ∑ c : Fin 6, (eh1Fusion a b c : CubicInt) * eh1DimCubic c =
      eh1DimCubic a * eh1DimCubic b := by decide +kernel
  intro a b
  cubic_transfer h a b

/-- The dimension function is a character of the fusion ring of `EH2`. -/
theorem eh2Dim_character :
    ∀ a b : Fin 8,
      ∑ c : Fin 8, (eh2Fusion a b c : ℂ) * (eh2DimCubic c).toComplex =
        (eh2DimCubic a).toComplex * (eh2DimCubic b).toComplex := by
  have h : ∀ a b : Fin 8, ∑ c : Fin 8, (eh2Fusion a b c : CubicInt) * eh2DimCubic c =
      eh2DimCubic a * eh2DimCubic b := by decide +kernel
  intro a b
  cubic_transfer h a b

/-- Dimensions are multiplicative for the left action: `dim (X_x M_m) = dim X_x dim M_m`
(both sides multiplied by `δ`). -/
theorem ehLeftMod_dim_character (x m : Fin 6) :
    ∑ n : Fin 6, (ehLeftMod x m n : ℂ) * (ehBimodNumCubic n).toComplex =
      (eh1DimCubic x).toComplex * (ehBimodNumCubic m).toComplex := by
  have h : ∀ x m : Fin 6, ∑ n : Fin 6, (ehLeftMod x m n : CubicInt) * ehBimodNumCubic n =
      eh1DimCubic x * ehBimodNumCubic m := by decide +kernel
  cubic_transfer h x m

/-- Dimensions are multiplicative for the right action: `dim (M_m Y_y) = dim M_m dim Y_y`
(both sides multiplied by `δ`). -/
theorem ehRightMod_dim_character (m : Fin 6) (y : Fin 8) :
    ∑ n : Fin 6, (ehRightMod m y n : ℂ) * (ehBimodNumCubic n).toComplex =
      (ehBimodNumCubic m).toComplex * (eh2DimCubic y).toComplex := by
  have h : ∀ (m : Fin 6) (y : Fin 8),
      ∑ n : Fin 6, (ehRightMod m y n : CubicInt) * ehBimodNumCubic n =
        ehBimodNumCubic m * eh2DimCubic y := by decide +kernel
  cubic_transfer h m y

/-- Dimensions are multiplicative for `M_m ⊗ M_n* ∈ EH1`, whose decomposition is determined by
the left action through Frobenius reciprocity (both sides multiplied by `δ²`). -/
theorem ehBimod_eh1_character (m n : Fin 6) :
    ehIndexCubic.toComplex *
        (∑ x : Fin 6, (ehLeftMod x n m : ℂ) * (eh1DimCubic x).toComplex) =
      (ehBimodNumCubic m).toComplex * (ehBimodNumCubic n).toComplex := by
  have h : ∀ m n : Fin 6,
      ehIndexCubic * ∑ x : Fin 6, (ehLeftMod x n m : CubicInt) * eh1DimCubic x =
        ehBimodNumCubic m * ehBimodNumCubic n := by decide +kernel
  cubic_transfer h m n

/-- Dimensions are multiplicative for `M_m* ⊗ M_n ∈ EH2`, whose decomposition is determined by
the right action through Frobenius reciprocity (both sides multiplied by `δ²`). -/
theorem ehBimod_eh2_character (m n : Fin 6) :
    ehIndexCubic.toComplex *
        (∑ y : Fin 8, (ehRightMod m y n : ℂ) * (eh2DimCubic y).toComplex) =
      (ehBimodNumCubic m).toComplex * (ehBimodNumCubic n).toComplex := by
  have h : ∀ m n : Fin 6,
      ehIndexCubic * ∑ y : Fin 8, (ehRightMod m y n : CubicInt) * eh2DimCubic y =
        ehBimodNumCubic m * ehBimodNumCubic n := by decide +kernel
  cubic_transfer h m n

/-! ### The dimension vectors and their reduction -/

/-- The two dimension vectors of Section 3 with entries in `CubicInt`: `ehVCubic 0` is `v_EH1`,
the dimensions of `EH1` followed by eight zeroes, and `ehVCubic 1` is `v_EH2`, six zeroes
followed by the dimensions of `EH2`. -/
@[expose]
def ehVCubic : Fin 2 → Fin 14 → CubicInt
  | ⟨0, _⟩ => Fin.append eh1DimCubic fun _ : Fin 8 => 0
  | ⟨1, _⟩ => Fin.append (fun _ : Fin 6 => 0) eh2DimCubic

/-- The dimension vectors `{v_EH1, v_EH2}` of Section 3, as complex vectors. -/
noncomputable def ehV (a : Fin 2) (i : Fin 14) : ℂ :=
  (ehVCubic a i).toComplex

@[simp]
lemma ehV_zero_castAdd (x : Fin 6) : ehV 0 (Fin.castAdd 8 x) = (eh1DimCubic x).toComplex :=
  congrArg CubicInt.toComplex (Fin.append_left eh1DimCubic _ x)

@[simp]
lemma ehV_zero_natAdd (y : Fin 8) : ehV 0 (Fin.natAdd 6 y) = 0 :=
  (congrArg CubicInt.toComplex (Fin.append_right eh1DimCubic _ y)).trans
    CubicInt.toComplex_zero'

@[simp]
lemma ehV_one_castAdd (x : Fin 6) : ehV 1 (Fin.castAdd 8 x) = 0 :=
  (congrArg CubicInt.toComplex (Fin.append_left _ eh2DimCubic x)).trans CubicInt.toComplex_zero'

@[simp]
lemma ehV_one_natAdd (y : Fin 8) : ehV 1 (Fin.natAdd 6 y) = (eh2DimCubic y).toComplex :=
  congrArg CubicInt.toComplex (Fin.append_right _ eh2DimCubic y)

/-- The reduced dimension vector `v' = v_EH1 R = v_EH2 R`, in `CubicInt`. -/
@[expose]
def ehVRCubic : Fin 6 → CubicInt
  | ⟨0, _⟩ => ⟨-2, -1, 3⟩
  | ⟨1, _⟩ => ⟨3, 1, -3⟩
  | ⟨2, _⟩ => ⟨11, 3, -9⟩
  | ⟨3, _⟩ => ⟨5, 2, -1⟩
  | ⟨4, _⟩ => ⟨6, 2, -6⟩
  | ⟨5, _⟩ => ⟨4, 1, -3⟩

/-- The reduced dimension vectors `{v_EH1 R, v_EH2 R}`, as complex vectors. The two coincide. -/
noncomputable def ehVR : Fin 2 → Fin 6 → ℂ :=
  fun _ c => (ehVRCubic c).toComplex

/-- `v_EH1 R = v_EH2 R = v'`, entry by entry. -/
theorem ehV_mul_ehR_eq_ehVR (a : Fin 2) (c : Fin 6) :
    ∑ i : Fin 14, ehV a i * ((ehR i c : ℚ) : ℂ) = ehVR a c := by
  have h : ∀ (a : Fin 2) (c : Fin 6),
      ∑ i : Fin 14, ehVCubic a i * (ehRInt i c : CubicInt) = ehVRCubic c := by decide +kernel
  simpa [ehV, ehVR, ehR, CubicInt.toComplex_sum] using congrArg CubicInt.toComplex (h a c)

/-- `v R = v'` for both dimension vectors, as an identity of families of vectors. This is the
family of vectors that Theorem 2.2 attaches to `M'`. -/
lemma ehV_mulVec_ehR :
    (fun (a : Fin 2) (c : Fin 6) => ∑ i : Fin 14, ehV a i * ((ehR i c : ℚ) : ℂ)) = ehVR :=
  funext₂ ehV_mul_ehR_eq_ehVR

/-- The pairing `w · v'` of a column `w ∈ ℕ⁶` with the reduced dimension vector, written out in
coordinates so that the kernel can evaluate it quickly. -/
@[expose]
def ehDotVR (w : Vec6) : CubicInt :=
  ⟨-2 * (w.x0 : ℤ) + 3 * w.x1 + 11 * w.x2 + 5 * w.x3 + 6 * w.x4 + 4 * w.x5,
   -(w.x0 : ℤ) + w.x1 + 3 * w.x2 + 2 * w.x3 + 2 * w.x4 + w.x5,
   3 * (w.x0 : ℤ) - 3 * w.x1 - 9 * w.x2 - w.x3 - 6 * w.x4 - 3 * w.x5⟩

lemma ehDotVR_toComplex (w : Fin 6 → ℕ) (a : Fin 2) :
    (ehDotVR (Vec6.ofFin w)).toComplex = ∑ j : Fin 6, (w j : ℂ) * ehVR a j := by
  rw [Fin.sum_univ_six]
  simp only [ehDotVR, Vec6.ofFin, ehVR, ehVRCubic, CubicInt.toComplex_def]
  push_cast
  ring

/-- **The algebraic conditions, computably.** A column `w ∈ ℕ⁶` satisfies the algebraic
conditions of Section 2 with respect to the reduced dimension vectors and the global dimension
exactly when the Boolean test `ehIsValidCubic` accepts `w · v'`. -/
lemma isAlgCol_ehVR_iff (w : Fin 6 → ℕ) :
    IsAlgCol ehVR ehDimD.toComplex w ↔ ehIsValidCubic (ehDotVR (Vec6.ofFin w)) = true := by
  rw [isAlgCol_iff, ehIsValidCubic_iff]
  constructor
  · intro h
    simpa [ehDotVR_toComplex w 0] using h 0
  · intro h a
    simpa [ehDotVR_toComplex w a] using h

end QuantumDimensions

end Papers.arxiv_1404_3955
