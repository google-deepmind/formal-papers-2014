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

public import Papers.arxiv_1404_3955.ExtendedHaagerupCandidates
public import Papers.arxiv_1404_3955.ExtendedHaagerupInduction

/-!
# The exhaustive search: `M'` has a unique algebraic decomposition

Section 3 of Morrison and Walker (arXiv:1404.3955v1) reports: "In about 2 minutes of computer
time, we find that `M'` has a unique algebraic decomposition." This module is that computation,
carried out inside the Lean kernel.

The search of Section 2 builds a decomposition `M' = A Aᵀ` one column at a time, in reverse
lexicographic order, drawing each column from the 35 candidates of
`ExtendedHaagerupCandidates.lean` and abandoning a partial decomposition as soon as the residual
`M' - B Bᵀ` has a negative entry or fails to be positive semidefinite. The verified search
function `searchColsAux` of `SearchCert.lean` returns every completed decomposition, and
`eh_search_unique` evaluates it: the output is the single matrix `A'` (`ehAPrime`) formed by six
rows of the page 1 induction matrices.

Combined with the completeness theorem `searchCols_complete` for the search, this gives
`ehMPrime_algDecomp_unique_revLex`: the only algebraic decomposition of `M'` with columns in
reverse lexicographic order is `A'`, and it has 22 columns.
-/

public section

namespace Papers.arxiv_1404_3955

open Matrix

/-- **The search certificate.** The exhaustive search over the 35 candidate columns for
decompositions of `M'` with columns in reverse lexicographic order returns exactly one
decomposition, the matrix `A'`. This is a kernel computation: it is the "2 minutes of computer
time" of Section 3 of the paper. -/
theorem eh_search_unique :
    searchColsAux ehMPrimeSym.trace.toNat ehMPrimeSym ehCandidates = [matColsToList ehAPrime] := by
  decide +kernel

/-- **Uniqueness for `M'`, ordered form.** An algebraic decomposition of `(M', v', D)` whose
columns are in reverse lexicographic order has 22 columns and equals `A'`. -/
theorem ehMPrime_algDecomp_unique_revLex {m : ℕ} (A' : Matrix (Fin 6) (Fin m) ℕ)
    (hAlg : IsAlgDecomp ehMPrime ehVR ehDimD.toComplex A') (hOrd : RevLexOrdered A') :
    ∃ hm : m = 22, ∀ (i : Fin 6) (j : Fin 22), A' i (Fin.cast hm.symm j) = ehAPrime i j := by
  have hDecomp : IsDecomposition ehMPrime A' :=
    ((isAlgDecomp_iff ehMPrime ehVR ehDimD.toComplex A').mp hAlg).left
  -- The search is complete, so `A'` is among its outputs; and it has only one output.
  have hmem := searchCols_complete ehMPrimeSym ehMPrime ehMPrimeSym_toIntMat ehCandidates
    ehCandidates_strictRevLex ehCandidates_isNonzero A' hDecomp hOrd (eh_col_mem_candidates hAlg)
  rw [eh_search_unique, List.mem_singleton] at hmem
  exact eq_of_matColsToList_eq hmem

end Papers.arxiv_1404_3955
