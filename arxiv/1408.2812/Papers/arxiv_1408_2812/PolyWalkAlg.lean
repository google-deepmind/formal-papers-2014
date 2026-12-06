module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Wrochna, "Homomorphism
   Reconfiguration via Homotopy", arXiv:1408.2812 (v2), https://arxiv.org/abs/1408.2812, DOI:
   https://doi.org/10.1137/17m1122578. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1408_2812.PolyTightWalks
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Walk Algebra, Core-Stem Splitting, and Primitive Roots

Constructs uniform (runtime-`nH`) polynomial-time (`ComputableInPolyTime`) operations over
`(nH + 1)`-bit `H`-walk encodings (`encodeHWalk`) supporting the Simultaneous Conjugacy Search
(SCS) solver and optimal witness evaluation:

1. **Bit-level walk algebra (`hWalkLenBits`, `hWalkChunk`, `hWalkStartBits`, `hWalkEndBits`,
   `hWalkPrefixBits`, `hWalkMulBits`, `hWalkIsIdBits`, `hWalkPowBits`, `hWalkZPowDiffBits`)**:
   exact correspondence with `LoopGraph.ReducedWalk` multiplication, walk prefixes (`splitAt`),
   identity test, and integer powers, uniformly in `nH`.
2. **Core-stem decomposition & primitive roots (`hWalkCoreStemLen`, `hWalkCoreStemBits`,
   `hWalkCoreBits`, `hWalkPrimRootBits`)**: extracts the unique reduced core decomposition and
   minimal-length `LoopGraph.primitiveRoot` of closed reduced walks in `Pi1 H a`.

## Main declarations

- `Papers.arxiv_1408_2812.hWalkLenBits`, `Papers.arxiv_1408_2812.hWalkChunk`,
  `Papers.arxiv_1408_2812.hWalkStartBits`, `Papers.arxiv_1408_2812.hWalkEndBits`,
  `Papers.arxiv_1408_2812.hWalkPrefixBits`, `Papers.arxiv_1408_2812.hWalkMulBits`,
  `Papers.arxiv_1408_2812.hWalkIsIdBits`, `Papers.arxiv_1408_2812.hWalkPowBits`,
  `Papers.arxiv_1408_2812.hWalkZPowDiffBits`
- `Papers.arxiv_1408_2812.hWalkCoreStemLen`, `Papers.arxiv_1408_2812.hWalkCoreStemBits`,
  `Papers.arxiv_1408_2812.hWalkCoreBits`, `Papers.arxiv_1408_2812.hWalkPrimRootBits`

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 7, lines 679–756 (cyclically reduced core decomposition, primitive roots, and walk
  powers in Fact 7.2, Fact 7.3, and Lemma 7.4).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalAlgCombinators
private abbrev LB : List Bool → List Bool := id
private abbrev UU := unaryUnit
private abbrev EB := encodeBool
private abbrev EP := @encodeProdList
private abbrev CP {α β αΓ βΓ : Type} := @ComputableInPolyTime α β αΓ βΓ
section
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CP (EP ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CP (EP ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma plen {f : α → List Bool} (h : CP ea LB f) : CP ea UU (fun x ↦ (f x).length) :=
  h.comp (computableInPolyTime_length LB)
private lemma padd {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x + g x) := (h₁.prodMk h₂).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x * g x) := (h₁.prodMk h₂).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x - g x) := (h₁.prodMk h₂).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x / g x) := (h₁.prodMk h₂).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x % g x) := (h₁.prodMk h₂).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x ≤ g x)) := (h₁.prodMk h₂).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
private lemma pslice {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool}
    {lo len : α → ℕ} (hL : CP ea LB L) (hlo : CP ea UU lo) (hlen : CP ea UU len) :
    CP ea LB (fun x ↦ listBoolSlice (L x) (lo x) (len x)) :=
  (hL.prodMk (hlo.prodMk hlen)).comp computableInPolyTime_listBoolSlice
end
private lemma getD_eq_getElem {γ : Type*} {L : List γ} {i : ℕ} (d : γ) (h : i < L.length) :
    L.getD i d = L[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
private lemma listBool_ext_getD {L₁ L₂ : List Bool} (hlen : L₁.length = L₂.length)
    (hget : ∀ i < L₁.length, L₁.getD i false = L₂.getD i false) : L₁ = L₂ :=
  List.ext_getElem hlen fun i h₁ h₂ ↦ by
    rw [← getD_eq_getElem false h₁, ← getD_eq_getElem false h₂]; exact hget i h₁
private lemma getD_flatMap_eq {α : Type*} (w : ℕ) (f : α → List Bool)
    (hf : ∀ a, (f a).length = w) : ∀ (L : List α) {i j : ℕ} (hi : i < L.length), j < w →
    (L.flatMap f).getD (i * w + j) false = (f (L[i]'hi)).getD j false
  | [], _, _, hi, _ => (nomatch hi)
  | _ :: _, 0, _, _, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
    exact List.getD_append _ _ false _ (by rw [hf]; exact hj)
  | _ :: as, i + 1, j, hi, hj => by
    rw [List.flatMap_cons, List.getD_append_right _ _ false _
      (by rw [hf, Nat.add_one_mul]; omega), hf, show (i + 1) * w + j - w = i * w + j by
        rw [Nat.add_one_mul]; omega]
    exact getD_flatMap_eq w f hf as (Nat.lt_of_succ_lt_succ hi) hj
private lemma walk_support_len {V : Type*} {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.support.length = p.length + 1 := by induction p with | nil => rfl | cons _ _ ih => simp [ih]
private lemma walk_support_getElem_zero {V : Type*} {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.support[0]'(by rw [walk_support_len]; omega) = u := by cases p <;> rfl
private lemma walk_support_getElem_len {V : Type*} {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.support[p.length]'(by rw [walk_support_len]; omega) = v := by
  induction p with | nil => rfl | cons _ _ ih => simpa using ih
private lemma walk_support_getElem_append_left {V : Type*} {H : LoopGraph V} {u v w : V} :
    ∀ (p : H.Walk u v) (q : H.Walk v w) {i : ℕ} (hi : i ≤ p.length),
      (p.append q).support[i]'(by rw [walk_support_len, LoopGraph.Walk.length_append]; omega) =
        p.support[i]'(by rw [walk_support_len]; omega)
  | .nil, _, 0, _ => by simp [walk_support_getElem_zero]
  | .nil, _, i + 1, hi => by simp at hi
  | .cons _ _, _, 0, _ => rfl
  | .cons _ p', q, i + 1, hi => by
    have hp' := walk_support_getElem_append_left p' q (by simp at hi; omega)
    simpa [LoopGraph.Walk.cons_append] using hp'
private lemma walk_support_getElem_append_right {V : Type*} {H : LoopGraph V} {u v w : V} :
    ∀ (p : H.Walk u v) (q : H.Walk v w) {i : ℕ} (hi : i ≤ q.length),
      (p.append q).support[p.length + i]'(by
          rw [walk_support_len, LoopGraph.Walk.length_append]; omega) =
        q.support[i]'(by rw [walk_support_len]; omega)
  | .nil, q, i, _ => by simp
  | .cons h p', q, i, hi => by
    simpa [LoopGraph.Walk.cons_append, Nat.succ_add] using
      walk_support_getElem_append_right p' q hi
private lemma walk_support_rev_eq {V : Type*} {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    p.reverse.support = p.support.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    rw [LoopGraph.Walk.reverse_cons, LoopGraph.Walk.concat_eq_append]
    have ha : ∀ {a b c : V} (x : H.Walk a b) (y : H.Walk b c),
        (x.append y).support = x.support ++ y.support.tail := fun x y ↦ by
      induction x with | nil => cases y <;> rfl | cons _ _ ihx => simp [ihx]
    rw [ha, ih]; simp
private lemma walk_support_getElem_reverse {V : Type*} {H : LoopGraph V} {u v : V}
    (p : H.Walk u v) {i : ℕ} (hi : i ≤ p.length) :
    p.reverse.support[i]'(by rw [walk_support_len, LoopGraph.Walk.length_reverse]; omega) =
      p.support[p.length - i]'(by rw [walk_support_len]; omega) := by
  have h1 : i < p.support.reverse.length := by rw [List.length_reverse, walk_support_len]; omega
  simp only [walk_support_rev_eq, List.getElem_reverse h1, walk_support_len]; congr 1
private lemma walk_support_getElem_splitAt {V : Type*} {H : LoopGraph V} {u v : V} :
    ∀ (p : H.Walk u v) {k : ℕ} (hk : k ≤ p.length),
      (p.splitAt k).1 = p.support[k]'(by rw [walk_support_len]; omega)
  | .nil, 0, _ => rfl
  | .nil, k + 1, hk => by simp at hk
  | .cons _ _, 0, _ => rfl
  | .cons _ p', k + 1, hk => by
    have hk' := walk_support_getElem_splitAt p' (by simp at hk; omega)
    simpa [LoopGraph.Walk.splitAt_cons_succ] using hk'
private lemma walk_darts_getElem_eq {V : Type*} {H : LoopGraph V} {u v : V} :
    ∀ (p : H.Walk u v) {i : ℕ} (hi : i < p.length),
      p.darts[i]'(by simpa using hi) =
        (p.support[i]'(by rw [walk_support_len]; omega),
         p.support[i + 1]'(by rw [walk_support_len]; omega))
  | .nil, _, hi => by simp at hi
  | .cons _ p', 0, _ => by simp [walk_support_getElem_zero]
  | .cons _ p', i + 1, hi => by
    simpa [LoopGraph.Walk.darts_cons] using walk_darts_getElem_eq p' (by simp at hi; omega)
end LocalAlgCombinators

section HWalkBitAlgebra
/-- Number of walk edges stored in an `(nH + 1)`-bit `H`-walk encoding `L`. -/
def hWalkLenBits (nH : ℕ) (L : List Bool) : ℕ := L.length / (nH + 1) - 1
theorem hWalkLenBits_def (nH : ℕ) (L : List Bool) :
    hWalkLenBits nH L = L.length / (nH + 1) - 1 := by rfl
theorem hWalkLenBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH}
    (p : H.Walk u v) : hWalkLenBits nH (encodeHWalk p) = p.length := by
  rw [hWalkLenBits, length_encodeHWalk, Nat.mul_div_cancel _ (Nat.succ_pos nH), Nat.add_sub_cancel]
theorem computableInPolyTime_hWalkLenBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
      (fun p ↦ hWalkLenBits p.1 p.2) :=
  (psub (pdiv (plen psnd) (padd pfst (pconst 1))) (pconst 1)).of_eq fun _ ↦ rfl

/-- Extract the `k`-th `(nH + 1)`-bit vertex chunk from an `H`-walk encoding `L`. -/
def hWalkChunk (nH : ℕ) (L : List Bool) (k : ℕ) : List Bool :=
  listBoolSlice L (k * (nH + 1)) (nH + 1)
theorem hWalkChunk_def (nH : ℕ) (L : List Bool) (k : ℕ) :
    hWalkChunk nH L k = listBoolSlice L (k * (nH + 1)) (nH + 1) := by rfl
theorem hWalkChunk_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH}
    (p : H.Walk u v) {k : ℕ} (hk : k ≤ p.length) :
    hWalkChunk nH (encodeHWalk p) k =
      encodeHVertex nH (p.support[k]'(by rw [walk_support_len]; omega)) := by
  refine listBool_ext_getD (by simp [hWalkChunk]) fun j hj ↦ ?_
  rw [hWalkChunk, length_listBoolSlice] at hj
  dsimp only [hWalkChunk]
  rw [getD_listBoolSlice _ _ _ _ hj, encodeHWalk_def,
    getD_flatMap_eq (nH + 1) (encodeHVertex nH) (length_encodeHVertex nH) p.support
      (by rw [walk_support_len]; omega) hj]
theorem computableInPolyTime_hWalkChunk :
    ComputableInPolyTime
      (encodeProdList unaryUnit (encodeProdList (id : List Bool → List Bool) unaryUnit)) id
      (fun p ↦ hWalkChunk p.1 p.2.1 p.2.2) :=
  (pslice (psnd.comp pfst) (pmul (psnd.comp psnd) (padd pfst (pconst 1)))
    (padd pfst (pconst 1))).of_eq fun _ ↦ rfl

/-- Initial `(nH + 1)`-bit vertex chunk of an `H`-walk encoding `L`. -/
def hWalkStartBits (nH : ℕ) (L : List Bool) : List Bool := hWalkChunk nH L 0
/-- Terminal `(nH + 1)`-bit vertex chunk of an `H`-walk encoding `L`. -/
def hWalkEndBits (nH : ℕ) (L : List Bool) : List Bool := hWalkChunk nH L (hWalkLenBits nH L)
theorem hWalkStartBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH}
    (p : H.Walk u v) : hWalkStartBits nH (encodeHWalk p) = encodeHVertex nH u := by
  rw [hWalkStartBits, hWalkChunk_encodeHWalk p (Nat.zero_le _), walk_support_getElem_zero]
theorem hWalkEndBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH}
    (p : H.Walk u v) : hWalkEndBits nH (encodeHWalk p) = encodeHVertex nH v := by
  rw [hWalkEndBits, hWalkLenBits_encodeHWalk, hWalkChunk_encodeHWalk p le_rfl,
    walk_support_getElem_len]
theorem computableInPolyTime_hWalkStartBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) id
      (fun p ↦ hWalkStartBits p.1 p.2) :=
  (pfst.prodMk (psnd.prodMk (pconst 0))).comp computableInPolyTime_hWalkChunk
theorem computableInPolyTime_hWalkEndBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) id
      (fun p ↦ hWalkEndBits p.1 p.2) :=
  (pfst.prodMk (psnd.prodMk computableInPolyTime_hWalkLenBits)).comp computableInPolyTime_hWalkChunk

/-- Extract the length-`k` prefix `(nH + 1)`-bit `H`-walk encoding from `L`. -/
def hWalkPrefixBits (nH : ℕ) (L : List Bool) (k : ℕ) : List Bool :=
  listBoolSlice L 0 ((k + 1) * (nH + 1))
theorem hWalkPrefixBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {u v : Fin nH}
    (p : H.Walk u v) {k : ℕ} (hk : k ≤ p.length) :
    hWalkPrefixBits nH (encodeHWalk p) k = encodeHWalk (p.splitAt k).2.1 := by
  have hsp : p = (p.splitAt k).2.1.append (p.splitAt k).2.2 := (p.splitAt_append_eq k).symm
  have hlen : (encodeHWalk (p.splitAt k).2.1).length = (k + 1) * (nH + 1) := by
    rw [length_encodeHWalk, LoopGraph.Walk.length_splitAt_fst, min_eq_left hk]
  conv_lhs => rw [hsp, encodeHWalk_append, hWalkPrefixBits, ← hlen,
    listBoolSlice_eq_take_drop (by simp), List.drop_zero, List.take_left]
theorem computableInPolyTime_hWalkPrefixBits :
    ComputableInPolyTime
      (encodeProdList unaryUnit (encodeProdList (id : List Bool → List Bool) unaryUnit)) id
      (fun p ↦ hWalkPrefixBits p.1 p.2.1 p.2.2) :=
  (pslice (psnd.comp pfst) (pconst 0)
    (pmul (padd (psnd.comp psnd) (pconst 1)) (padd pfst (pconst 1)))).of_eq fun _ ↦ rfl

/-- Reduced concatenation `A · B` on `(nH + 1)`-bit `H`-walk encodings. -/
def hWalkMulBits (nH : ℕ) (L₁ L₂ : List Bool) : List Bool :=
  hWalkReduceBits nH (hWalkConcatBits nH L₁ L₂)
theorem hWalkMulBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {a b c : Fin nH}
    (A : ReducedWalk H a b) (B : ReducedWalk H b c) :
    hWalkMulBits nH (encodeHWalk A.walk) (encodeHWalk B.walk) = encodeHWalk (A.mul B).walk := by
  rw [hWalkMulBits, hWalkConcatBits_encodeHWalk, hWalkReduceBits_encodeHWalk, ReducedWalk.walk_mul]
theorem length_hWalkMulBits_le (nH : ℕ) (L₁ L₂ : List Bool) :
    (hWalkMulBits nH L₁ L₂).length ≤ L₁.length + L₂.length :=
  (length_hWalkReduceBits_le nH _).trans (length_hWalkConcatBits_le nH L₁ L₂)
theorem computableInPolyTime_hWalkMulBits :
    ComputableInPolyTime
      (encodeProdList unaryUnit
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      id (fun p ↦ hWalkMulBits p.1 p.2.1 p.2.2) :=
  ((pfst.prodMk computableInPolyTime_hWalkConcatBits).comp
    computableInPolyTime_hWalkReduceBits).of_eq fun _ ↦ rfl

/-- Boolean identity test (`walk = .nil`) on an `(nH + 1)`-bit `H`-walk encoding. -/
def hWalkIsIdBits (nH : ℕ) (L : List Bool) : Bool := decide (L.length = nH + 1)
theorem hWalkIsIdBits_def (nH : ℕ) (L : List Bool) :
    hWalkIsIdBits nH L = decide (L.length = nH + 1) := by rfl
theorem hWalkIsIdBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {a : Fin nH} (A : Pi1 H a) :
    hWalkIsIdBits nH (encodeHWalk A.walk) = true ↔ A = 1 := by
  rw [hWalkIsIdBits, decide_eq_true_eq, length_encodeHWalk]
  nth_rw 2 [← one_mul (nH + 1)]
  rw [Nat.mul_left_inj (Nat.succ_ne_zero nH), Nat.add_eq_right, LoopGraph.Walk.length_eq_zero_iff]
  exact ⟨fun h ↦ ReducedWalk.ext h, fun h ↦ h ▸ Pi1.walk_one H a⟩
theorem computableInPolyTime_hWalkIsIdBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) encodeBool
      (fun p ↦ hWalkIsIdBits p.1 p.2) :=
  (peq (plen psnd) (padd pfst (pconst 1))).of_eq fun _ ↦ rfl

/-- Natural power `B ^ k` on `(nH + 1)`-bit closed `H`-walk encodings via `iterUnary`. -/
def hWalkPowBits (nH : ℕ) (B : List Bool) (k : ℕ) : List Bool :=
  iterUnary (fun p ↦ hWalkMulBits nH p.2 p.1.1) (fun R ↦ hWalkStartBits nH R) B k
theorem hWalkPowBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {a : Fin nH} (r : Pi1 H a) :
    ∀ k : ℕ, hWalkPowBits nH (encodeHWalk r.walk) k = encodeHWalk (r ^ k : Pi1 H a).walk
  | 0 => by rw [hWalkPowBits, iterUnary_zero, hWalkStartBits_encodeHWalk, pow_zero, Pi1.walk_one,
      encodeHWalk_nil]
  | k + 1 => by
    rw [hWalkPowBits, iterUnary_succ, ← hWalkPowBits, hWalkPowBits_encodeHWalk r k, pow_succ,
      Pi1.mul_eq, hWalkMulBits_encodeHWalk]
theorem length_hWalkPowBits_le (nH : ℕ) (B : List Bool) :
    ∀ k : ℕ, (hWalkPowBits nH B k).length ≤ (nH + 1) + k * B.length
  | 0 => by
    rw [hWalkPowBits, iterUnary_zero, hWalkStartBits, hWalkChunk, length_listBoolSlice]; omega
  | k + 1 => by
    rw [hWalkPowBits, iterUnary_succ]; dsimp only
    have h1 := length_hWalkMulBits_le nH (hWalkPowBits nH B k) B
    have ih := length_hWalkPowBits_le nH B k
    change (hWalkMulBits nH (hWalkPowBits nH B k) B).length ≤ _
    rw [Nat.add_one_mul]; omega
theorem computableInPolyTime_hWalkPowBits :
    ComputableInPolyTime
      (encodeProdList unaryUnit (encodeProdList (id : List Bool → List Bool) unaryUnit)) id
      (fun p ↦ hWalkPowBits p.1 p.2.1 p.2.2) := by
  let enc0 := EP UU (EP LB UU)
  let step : (((ℕ × (List Bool × ℕ)) × ℕ) × List Bool) → List Bool :=
    fun a ↦ hWalkMulBits a.1.1.1 a.2 a.1.1.2.1
  let base : ℕ × (List Bool × ℕ) → List Bool := fun p ↦ hWalkStartBits p.1 p.2.1
  have heq_it : ∀ (nH : ℕ) (B : List Bool) (k m : ℕ),
      iterUnary step base (nH, (B, k)) m = hWalkPowBits nH B m := fun nH B k m ↦ by
    induction m with
    | zero => rw [iterUnary_zero, hWalkPowBits, iterUnary_zero]
    | succ m ih =>
      rw [iterUnary_succ, hWalkPowBits, iterUnary_succ]
      exact congrArg (fun z ↦ hWalkMulBits nH z B) ih
  have hBase : CP enc0 LB base :=
    (pfst.prodMk (psnd.comp pfst)).comp computableInPolyTime_hWalkStartBits
  have hStep : CP (EP (EP enc0 UU) LB) LB step :=
    ((((pfst.comp pfst).comp pfst).prodMk
      (psnd.prodMk (((pfst.comp pfst).comp psnd).comp pfst))).comp
      computableInPolyTime_hWalkMulBits).of_eq fun _ ↦ rfl
  exact ((psnd.comp psnd).iterate_unary hBase hStep
    (Polynomial.X + Polynomial.C 1 + Polynomial.X * Polynomial.X) fun ⟨nH, B, k⟩ j hj ↦ by
      have hlen : (hWalkPowBits nH B j).length ≤ (nH + 1) + j * B.length :=
        length_hWalkPowBits_le nH B j
      simp only [EP, encodeProdList_apply, Function.comp_apply, id_eq, length_unaryUnit,
        List.length_append, List.length_map, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X] at hj ⊢
      change (iterUnary step base (nH, (B, k)) j).length ≤ _
      rw [heq_it nH B k j]
      have hm1 : j ≤ nH + (B.length + k) := hj.trans (by omega)
      have hm2 : B.length ≤ nH + (B.length + k) := by omega
      have := Nat.mul_le_mul hm1 hm2
      omega).of_eq fun ⟨nH, B, k⟩ ↦ heq_it nH B k k

/-- Integer power `B ^ ((i : ℤ) - M)` on `(nH + 1)`-bit closed `H`-walk encodings. -/
def hWalkZPowDiffBits (nH : ℕ) (B : List Bool) (i M : ℕ) : List Bool :=
  if M ≤ i then hWalkPowBits nH B (i - M) else hWalkPowBits nH (hWalkRevBits nH B) (M - i)
theorem hWalkZPowDiffBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {a : Fin nH} (r : Pi1 H a)
    (i M : ℕ) :
    hWalkZPowDiffBits nH (encodeHWalk r.walk) i M =
      encodeHWalk (r ^ ((i : ℤ) - M) : Pi1 H a).walk := by
  dsimp only [hWalkZPowDiffBits]
  split_ifs with hmi
  · rw [show ((i : ℤ) - M) = ((i - M : ℕ) : ℤ) by omega, zpow_natCast, hWalkPowBits_encodeHWalk]
  · rw [show ((i : ℤ) - M) = -((M - i : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
      Pi1.inv_eq, hWalkRevBits_encodeHWalk r.walk, ← ReducedWalk.walk_inv r,
      hWalkPowBits_encodeHWalk r.inv]
theorem computableInPolyTime_hWalkZPowDiffBits : ComputableInPolyTime
    (encodeProdList unaryUnit
      (encodeProdList (id : List Bool → List Bool) (encodeProdList unaryUnit unaryUnit))) id
    (fun p ↦ hWalkZPowDiffBits p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let enc := EP UU (EP LB (EP UU UU))
  have hnH : CP enc UU Prod.fst := pfst
  have hB : CP enc LB (fun p ↦ p.2.1) := psnd.comp pfst
  have hi : CP enc UU (fun p ↦ p.2.2.1) := (psnd.comp psnd).comp pfst
  have hM : CP enc UU (fun p ↦ p.2.2.2) := (psnd.comp psnd).comp psnd
  have hRev : CP enc LB (fun p ↦ hWalkRevBits p.1 p.2.1) :=
    (hnH.prodMk hB).comp computableInPolyTime_hWalkRevBits
  exact ((ple hM hi).ite
    ((hnH.prodMk (hB.prodMk (psub hi hM))).comp computableInPolyTime_hWalkPowBits)
    ((hnH.prodMk (hRev.prodMk (psub hM hi))).comp computableInPolyTime_hWalkPowBits)).of_eq
    fun ⟨_, _, _, _⟩ ↦ by dsimp only [hWalkZPowDiffBits]; simp
end HWalkBitAlgebra

section CoreAndPrimitiveRoot
private def isStemBreakBool (nH : ℕ) (B : List Bool) (k : ℕ) : Bool :=
  let m := hWalkLenBits nH B
  !(decide (2 * k + 2 ≤ m) && listBoolEq (hWalkChunk nH B (k + 1)) (hWalkChunk nH B (m - 1 - k)))

/-- Length `s.length` of the conjugating stem in the unique reduced core decomposition. -/
def hWalkCoreStemLen (nH : ℕ) (L : List Bool) : ℕ :=
  firstTrueIdx (fun B ↦ hWalkLenBits nH B + 1) (fun p ↦ isStemBreakBool nH p.1 p.2) L
/-- `(nH + 1)`-bit encoding of the conjugating stem `s = reducedCoreStem`. -/
def hWalkCoreStemBits (nH : ℕ) (L : List Bool) : List Bool :=
  let k := hWalkCoreStemLen nH L; listBoolSlice L 0 ((k + 1) * (nH + 1))
/-- `(nH + 1)`-bit encoding of the reduced core `c = reducedCore`. -/
def hWalkCoreBits (nH : ℕ) (L : List Bool) : List Bool :=
  let m := hWalkLenBits nH L; let k := hWalkCoreStemLen nH L
  listBoolSlice L (k * (nH + 1)) ((m - 2 * k + 1) * (nH + 1))

private lemma walk_snd_eq_support_one {V : Type*} {H : LoopGraph V} {u v : V} :
    ∀ (p : H.Walk u v) (hp : 1 ≤ p.length),
      p.snd = p.support[1]'(by rw [walk_support_len]; omega)
  | .nil, h => by simp at h
  | .cons _ _, _ => by simp [walk_support_getElem_zero]

private lemma walk_penultimate_eq_support {V : Type*} {H : LoopGraph V} {u v : V}
    (p : H.Walk u v) (hp : 2 ≤ p.length) :
    p.penultimate = p.support[p.length - 1]'(by rw [walk_support_len]; omega) := by
  have h1 : 1 ≤ p.reverse.length := by rw [LoopGraph.Walk.length_reverse]; omega
  rw [← LoopGraph.Walk.snd_reverse, walk_snd_eq_support_one p.reverse h1,
    walk_support_getElem_reverse p (by omega)]

private lemma support_getElem_of_eq {V : Type*} {H : LoopGraph V} {u v : V} {p q : H.Walk u v}
    (h : p = q) {i : ℕ} (hp : i < p.support.length) (hq : i < q.support.length) :
    p.support[i]'hp = q.support[i]'hq := by subst h; rfl

private lemma two_le_length_of_snd_ne_penultimate {V : Type*} {H : LoopGraph V} {v : V}
    {c : H.Walk v v} (hne : c.snd ≠ c.penultimate) : 2 ≤ c.length := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons _ q => cases q with | nil => exact (hne rfl).elim | cons _ _ => simp

theorem hWalkCore_decomp_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {a : Fin nH}
    (r : Pi1 H a) :
    let s := r.walk.reducedCoreStem r.isReduced
    let c := r.walk.reducedCore r.isReduced
    hWalkCoreStemLen nH (encodeHWalk r.walk) = s.length ∧
      hWalkCoreStemBits nH (encodeHWalk r.walk) = encodeHWalk s ∧
      hWalkCoreBits nH (encodeHWalk r.walk) = encodeHWalk c := by
  set s := r.walk.reducedCoreStem r.isReduced
  set c := r.walk.reducedCore r.isReduced
  have hde : r.walk = s.append (c.append s.reverse) :=
    LoopGraph.Walk.eq_reducedCore_decomp r.isReduced
  have hlen : r.walk.length = 2 * s.length + c.length := by
    have := congrArg LoopGraph.Walk.length hde
    simp only [LoopGraph.Walk.length_append, LoopGraph.Walk.length_reverse] at this; omega
  have hcr : c.IsReducedCore := LoopGraph.Walk.reducedCore_isReducedCore r.isReduced
  have hm_lt : s.length < hWalkLenBits nH (encodeHWalk r.walk) + 1 := by
    rw [hWalkLenBits_encodeHWalk]; omega
  have hsup_left : ∀ (i : ℕ) (hi : i ≤ s.length),
      r.walk.support[i]'(by rw [walk_support_len]; omega) =
        s.support[i]'(by rw [walk_support_len]; omega) := fun i hi ↦ by
    rw [support_getElem_of_eq hde (by rw [walk_support_len]; omega)
      (by rw [walk_support_len, LoopGraph.Walk.length_append]; omega)]
    exact walk_support_getElem_append_left s (c.append s.reverse) hi
  have hsup_right : ∀ (i : ℕ) (hi : i ≤ s.length),
      r.walk.support[r.walk.length - i]'(by rw [walk_support_len]; omega) =
        s.support[i]'(by rw [walk_support_len]; omega) := fun i hi ↦ by
    have heq_idx : r.walk.length - i = s.length + (c.length + (s.length - i)) := by omega
    rw [support_getElem_of_eq hde (by rw [walk_support_len]; omega)
      (by rw [walk_support_len, LoopGraph.Walk.length_append, LoopGraph.Walk.length_append,
        LoopGraph.Walk.length_reverse]; omega)]
    simp_rw [heq_idx]
    rw [walk_support_getElem_append_right s (c.append s.reverse) (by simp),
      walk_support_getElem_append_right c s.reverse (by simp),
      walk_support_getElem_reverse s (Nat.sub_le s.length i)]
    congr 1; omega
  have hfalse : ∀ k < s.length, isStemBreakBool nH (encodeHWalk r.walk) k = false := fun k hk ↦ by
    dsimp only [isStemBreakBool]; rw [hWalkLenBits_encodeHWalk]
    have h2k : 2 * k + 2 ≤ r.walk.length := by omega
    have h1 := hWalkChunk_encodeHWalk r.walk (k := k + 1) (by omega)
    have h2 := hWalkChunk_encodeHWalk r.walk (k := r.walk.length - 1 - k) (by omega)
    rw [hsup_left (k + 1) (by omega)] at h1
    have hr_sup_eq : r.walk.support[r.walk.length - 1 - k]'(by rw [walk_support_len]; omega) =
        s.support[k + 1]'(by rw [walk_support_len]; omega) := by
      have hidx_eq : r.walk.length - 1 - k = r.walk.length - (k + 1) := by omega
      calc r.walk.support[r.walk.length - 1 - k]'(by rw [walk_support_len]; omega)
        _ = r.walk.support[r.walk.length - (k + 1)]'(by rw [walk_support_len]; omega) := by
          congr 1
        _ = s.support[k + 1]'(by rw [walk_support_len]; omega) := hsup_right (k + 1) (by omega)
    rw [hr_sup_eq] at h2
    simp [h2k, h1, h2]
  have htrue : isStemBreakBool nH (encodeHWalk r.walk) s.length = true := by
    dsimp only [isStemBreakBool]; rw [hWalkLenBits_encodeHWalk]
    rcases hcr.2 with h1 | hne
    · have hlt : ¬(2 * s.length + 2 ≤ r.walk.length) := by omega
      simp [hlt]
    · have hc2 : 2 ≤ c.length := two_le_length_of_snd_ne_penultimate hne
      have h2k : 2 * s.length + 2 ≤ r.walk.length := by omega
      have h1 := hWalkChunk_encodeHWalk r.walk (k := s.length + 1) (by omega)
      have h2 := hWalkChunk_encodeHWalk r.walk (k := r.walk.length - 1 - s.length) (by omega)
      have hl1 : r.walk.support[s.length + 1]'(by rw [walk_support_len]; omega) = c.snd := by
        rw [support_getElem_of_eq hde (by rw [walk_support_len]; omega)
          (by rw [walk_support_len, LoopGraph.Walk.length_append, LoopGraph.Walk.length_append,
            LoopGraph.Walk.length_reverse]; omega)]
        rw [walk_support_getElem_append_right s (c.append s.reverse) (by simp; omega),
          walk_support_getElem_append_left c s.reverse (by omega),
          walk_snd_eq_support_one c (by omega)]
      have hl2 : r.walk.support[r.walk.length - 1 - s.length]'(by rw [walk_support_len]; omega) =
          c.penultimate := by
        have heq : r.walk.length - 1 - s.length = s.length + (c.length - 1) := by omega
        rw [support_getElem_of_eq hde (by rw [walk_support_len]; omega)
          (by rw [walk_support_len, LoopGraph.Walk.length_append, LoopGraph.Walk.length_append,
            LoopGraph.Walk.length_reverse]; omega)]
        simp_rw [heq]
        rw [walk_support_getElem_append_right s (c.append s.reverse) (by simp; omega),
          walk_support_getElem_append_left c s.reverse (by omega),
          walk_penultimate_eq_support c hc2]
      rw [hl1] at h1; rw [hl2] at h2
      have hneq_chk : listBoolEq (hWalkChunk nH (encodeHWalk r.walk) (s.length + 1))
          (hWalkChunk nH (encodeHWalk r.walk) (r.walk.length - 1 - s.length)) = false :=
        Bool.eq_false_iff.mpr fun heq ↦
          hne (encodeHVertex_injective nH
            (h1.symm.trans (((listBoolEq_eq_true_iff _ _).mp heq).trans h2)))
      simp [h2k, hneq_chk]
  have hsp := firstTrueIdx_spec (bound := fun B ↦ hWalkLenBits nH B + 1)
    (P := fun p ↦ isStemBreakBool nH p.1 p.2) ⟨s.length, hm_lt, htrue⟩
  dsimp only at hsp
  have hk_eq : hWalkCoreStemLen nH (encodeHWalk r.walk) = s.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hsp1 : isStemBreakBool nH (encodeHWalk r.walk)
          (hWalkCoreStemLen nH (encodeHWalk r.walk)) = true := hsp.2.1
      rw [hfalse _ hlt] at hsp1; cases hsp1
    · have := hsp.2.2 s.length hgt; rw [htrue] at this; cases this
  have henc_de : encodeHWalk r.walk = encodeHWalk (s.append (c.append s.reverse)) :=
    congrArg encodeHWalk hde
  refine ⟨hk_eq, ?_, ?_⟩
  · rw [hWalkCoreStemBits, hk_eq]
    have hs_len : (encodeHWalk s).length = (s.length + 1) * (nH + 1) := length_encodeHWalk s
    conv_lhs => rw [henc_de, encodeHWalk_append, ← hs_len, listBoolSlice_eq_take_drop (by simp),
      List.drop_zero, List.take_left]
  · rw [hWalkCoreBits, hk_eq, hWalkLenBits_encodeHWalk,
      show r.walk.length - 2 * s.length = c.length by omega]
    refine listBool_ext_getD (by simp [length_encodeHWalk]) fun idx hidx ↦ ?_
    rw [length_listBoolSlice] at hidx
    rw [getD_listBoolSlice _ _ _ _ hidx]
    have hq := Nat.div_add_mod idx (nH + 1)
    have hmod := Nat.mod_lt idx (Nat.succ_pos nH)
    have hdiv : idx / (nH + 1) < c.length + 1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
    rw [← hq, Nat.mul_comm (nH + 1) (idx / (nH + 1)), show s.length * (nH + 1) +
        (idx / (nH + 1) * (nH + 1) + idx % (nH + 1)) =
        (s.length + idx / (nH + 1)) * (nH + 1) + idx % (nH + 1) by ring,
      encodeHWalk_def, encodeHWalk_def,
      getD_flatMap_eq (nH + 1) (encodeHVertex nH) (length_encodeHVertex nH) r.walk.support
        (by rw [walk_support_len]; omega) hmod,
      getD_flatMap_eq (nH + 1) (encodeHVertex nH) (length_encodeHVertex nH) c.support
        (by rw [walk_support_len]; omega) hmod]
    congr 2
    rw [support_getElem_of_eq hde (by rw [walk_support_len]; omega)
      (by rw [walk_support_len, LoopGraph.Walk.length_append, LoopGraph.Walk.length_append,
        LoopGraph.Walk.length_reverse]; omega),
      walk_support_getElem_append_right s (c.append s.reverse) (by simp; omega),
      walk_support_getElem_append_left c s.reverse (by omega)]

private lemma firstTrueIdx_congr {α β : Type} {b₁ : α → ℕ} {P₁ : α × ℕ → Bool} {x₁ : α}
    {b₂ : β → ℕ} {P₂ : β × ℕ → Bool} {x₂ : β}
    (hb : b₁ x₁ = b₂ x₂) (hP : ∀ i < b₁ x₁, P₁ (x₁, i) = P₂ (x₂, i)) :
    firstTrueIdx b₁ P₁ x₁ = firstTrueIdx b₂ P₂ x₂ := by
  by_cases hex : ∃ i < b₁ x₁, P₁ (x₁, i) = true
  · have hex₂ : ∃ i < b₂ x₂, P₂ (x₂, i) = true := by
      obtain ⟨i, hi, hp⟩ := hex; exact ⟨i, hb ▸ hi, (hP i hi).symm.trans hp⟩
    have h1 := firstTrueIdx_spec hex
    have h2 := firstTrueIdx_spec hex₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hf := h2.2.2 _ hlt
      have ht := (hP _ h1.1).symm.trans h1.2.1
      rw [ht] at hf; cases hf
    · have hf := h1.2.2 _ hgt
      have ht := (hP _ (hb.symm ▸ h2.1)).trans h2.2.1
      rw [ht] at hf; cases hf
  · have h1 := (firstTrueIdx_eq_bound_iff b₁ P₁ x₁).mpr fun i hi ↦
      Bool.eq_false_iff.mpr fun ht ↦ hex ⟨i, hi, ht⟩
    have h2 := (firstTrueIdx_eq_bound_iff b₂ P₂ x₂).mpr fun i hi ↦
      Bool.eq_false_iff.mpr fun ht ↦ hex ⟨i, hb ▸ hi, (hP i (hb ▸ hi)).trans ht⟩
    rw [h1, h2, hb]

theorem computableInPolyTime_hWalkCoreStemLen :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
      (fun p ↦ hWalkCoreStemLen p.1 p.2) := by
  let enc0 := EP UU LB; let enc := EP enc0 UU
  have hnH : CP enc UU (fun p ↦ p.1.1) := pfst.comp pfst
  have hB : CP enc LB (fun p ↦ p.1.2) := pfst.comp psnd
  have hk : CP enc UU (fun p ↦ p.2) := psnd
  have hm : CP enc UU (fun p ↦ hWalkLenBits p.1.1 p.1.2) :=
    pfst.comp computableInPolyTime_hWalkLenBits
  have hchk1 := (hnH.prodMk (hB.prodMk (padd hk (pconst 1)))).comp computableInPolyTime_hWalkChunk
  have hchk2 := (hnH.prodMk (hB.prodMk (psub (psub hm (pconst 1)) hk))).comp
    computableInPolyTime_hWalkChunk
  have hP : CP enc EB (fun p ↦ isStemBreakBool p.1.1 p.1.2 p.2) :=
    ((ple (padd (pmul (pconst 2) hk) (pconst 2)) hm).and
      ((hchk1.prodMk hchk2).comp computableInPolyTime_listBoolEq)).not.of_eq fun _ ↦ rfl
  exact (computableInPolyTime_firstTrueIdx (padd computableInPolyTime_hWalkLenBits (pconst 1)) hP
    ).of_eq fun ⟨nH, L⟩ ↦ firstTrueIdx_congr rfl fun _ _ ↦ rfl

theorem computableInPolyTime_hWalkCoreStemBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) id
      (fun p ↦ hWalkCoreStemBits p.1 p.2) :=
  (pslice psnd (pconst 0)
    (pmul (padd computableInPolyTime_hWalkCoreStemLen (pconst 1))
      (padd pfst (pconst 1)))).of_eq fun _ ↦ rfl

theorem computableInPolyTime_hWalkCoreBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) id
      (fun p ↦ hWalkCoreBits p.1 p.2) :=
  (pslice psnd
    (pmul computableInPolyTime_hWalkCoreStemLen (padd pfst (pconst 1)))
    (pmul (padd (psub computableInPolyTime_hWalkLenBits
      (pmul (pconst 2) computableInPolyTime_hWalkCoreStemLen)) (pconst 1))
      (padd pfst (pconst 1)))).of_eq fun _ ↦ rfl

private def isCorePeriodBool (nH : ℕ) (B : List Bool) (d : ℕ) : Bool :=
  let m := hWalkLenBits nH B
  decide (1 ≤ d) && decide (m % d = 0) &&
    (List.range (m + 1 - d)).all fun i ↦
      listBoolEq (hWalkChunk nH B i) (hWalkChunk nH B (i + d))

/-- Minimal-length `primitiveRoot` on `(nH + 1)`-bit closed reduced `H`-walk encodings. -/
def hWalkPrimRootBits (nH : ℕ) (L : List Bool) : List Bool :=
  let cu := hWalkCoreBits nH L; let cLen := hWalkLenBits nH cu
  if decide (cLen ≤ 1) then L else
    let su := hWalkCoreStemBits nH L
    let p := firstTrueIdx (fun B ↦ hWalkLenBits nH B + 1) (fun r ↦ isCorePeriodBool nH r.1 r.2) cu
    hWalkMulBits nH su (hWalkMulBits nH (hWalkPrefixBits nH cu p) (hWalkRevBits nH su))

private lemma hasPeriod_darts_iff_support {V : Type*} {H : LoopGraph V} {y : V}
    (c : H.Walk y y) {d : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ c.length) (hc2 : 2 ≤ c.length) :
    c.darts.HasPeriod d ↔ ∀ (i : ℕ) (hi : i ≤ c.length - d),
      c.support[i]'(by rw [walk_support_len]; omega) =
        c.support[i + d]'(by
          have := Nat.le_of_dvd (by omega) hdvd; rw [walk_support_len]; omega) := by
  have hdle : d ≤ c.length := Nat.le_of_dvd (by omega) hdvd
  rw [List.hasPeriod_iff_getElem?]
  constructor
  · intro h i hi
    by_cases hlt : i < c.length - d
    · have h1 := h i (by rw [LoopGraph.Walk.length_darts]; omega)
      have hi1 : i < c.length := by omega
      have hi2 : i + d < c.length := by omega
      rw [List.getElem?_eq_getElem (by rw [LoopGraph.Walk.length_darts]; exact hi1),
        List.getElem?_eq_getElem (by rw [LoopGraph.Walk.length_darts]; exact hi2),
        Option.some_inj, walk_darts_getElem_eq c hi1, walk_darts_getElem_eq c hi2] at h1
      exact (Prod.mk.inj h1).1
    · obtain rfl : i = c.length - d := by omega
      rcases eq_or_lt_of_le hdle with rfl | hdl
      · simp [walk_support_getElem_zero, walk_support_getElem_len]
      · have h1 := h (c.length - d - 1) (by rw [LoopGraph.Walk.length_darts]; omega)
        have hi1 : c.length - d - 1 < c.length := by omega
        have hi2 : c.length - d - 1 + d < c.length := by omega
        rw [List.getElem?_eq_getElem (by rw [LoopGraph.Walk.length_darts]; exact hi1),
          List.getElem?_eq_getElem (by rw [LoopGraph.Walk.length_darts]; exact hi2),
          Option.some_inj, walk_darts_getElem_eq c hi1, walk_darts_getElem_eq c hi2] at h1
        have h2 := (Prod.mk.inj h1).2
        have heq1 : c.length - d - 1 + 1 = c.length - d := by omega
        have heq2 : c.length - d - 1 + d + 1 = c.length - d + d := by omega
        simpa [heq1, heq2] using h2
  · intro h i hi
    rw [LoopGraph.Walk.length_darts] at hi
    have hi1 : i < c.length := by omega
    have hi2 : i + d < c.length := by omega
    rw [List.getElem?_eq_getElem (by rw [LoopGraph.Walk.length_darts]; exact hi1),
      List.getElem?_eq_getElem (by rw [LoopGraph.Walk.length_darts]; exact hi2),
      Option.some_inj, walk_darts_getElem_eq c hi1, walk_darts_getElem_eq c hi2]
    have hnext := h (i + 1) (by omega)
    simp only [Nat.add_right_comm i 1 d] at hnext
    exact Prod.ext (h i (by omega)) hnext

private lemma sigma_decomp_darts_eq {V : Type*} {H : LoopGraph V} {x y₁ y₂ : V}
    {s₁ : H.Walk x y₁} {s₂ : H.Walk x y₂} {c₁ : H.Walk y₁ y₁} {c₂ : H.Walk y₂ y₂}
    (h : (⟨y₁, s₁, c₁⟩ : Σ y : V, H.Walk x y × H.Walk y y) = ⟨y₂, s₂, c₂⟩) :
    c₁.darts = c₂.darts ∧ c₁.length = c₂.length ∧ s₁.length = s₂.length := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem hWalkPrimRootBits_encodeHWalk {nH : ℕ} {H : LoopGraph (Fin nH)} {a : Fin nH}
    (r : Pi1 H a) :
    hWalkPrimRootBits nH (encodeHWalk r.walk) = encodeHWalk (primitiveRoot r).walk := by
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨hsl, _, _⟩ := hWalkCore_decomp_encodeHWalk (1 : Pi1 H a)
    have hcl : hWalkLenBits nH (hWalkCoreBits nH (encodeHWalk (1 : Pi1 H a).walk)) = 0 := by
      rw [(hWalkCore_decomp_encodeHWalk (1 : Pi1 H a)).2.2, hWalkLenBits_encodeHWalk]
      have hd := congrArg LoopGraph.Walk.length
        (LoopGraph.Walk.eq_reducedCore_decomp (1 : Pi1 H a).isReduced)
      simp only [Pi1.walk_one, LoopGraph.Walk.length_nil, LoopGraph.Walk.length_append,
        LoopGraph.Walk.length_reverse] at hd; omega
    dsimp only [hWalkPrimRootBits]; rw [hcl]; simp
  · obtain ⟨hsl, hs_eq, hc_eq⟩ := hWalkCore_decomp_encodeHWalk r
    set y := r.walk.reducedCoreVertex r.isReduced
    set s := r.walk.reducedCoreStem r.isReduced
    set c := r.walk.reducedCore r.isReduced
    rcases LoopGraph.Walk.core_length_one_or_two_le hr1 with hc1 | hc2
    · have hcl : hWalkLenBits nH (hWalkCoreBits nH (encodeHWalk r.walk)) = 1 := by
        rw [hc_eq, hWalkLenBits_encodeHWalk, hc1]
      dsimp only [hWalkPrimRootBits]; rw [hcl, primitiveRoot_eq_self_of_core_length_one hr1 hc1]
      simp
    · change 2 ≤ c.length at hc2
      have hcl : hWalkLenBits nH (hWalkCoreBits nH (encodeHWalk r.walk)) = c.length := by
        rw [hc_eq, hWalkLenBits_encodeHWalk]
      have hgt1 : ¬c.length ≤ 1 := by omega
      dsimp only [hWalkPrimRootBits]; rw [hc_eq, hWalkLenBits_encodeHWalk]
      simp only [decide_eq_true_eq, hgt1, ↓reduceIte]
      have his_iff : ∀ d : ℕ, isCorePeriodBool nH (encodeHWalk c) d = true ↔
          1 ≤ d ∧ d ∣ c.length ∧ c.darts.HasPeriod d := fun d ↦ by
        simp only [isCorePeriodBool, hWalkLenBits_encodeHWalk, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_range, listBoolEq_eq_true_iff]
        refine ⟨fun ⟨⟨hd1, hmod⟩, hall⟩ ↦ ?_, fun ⟨hd1, hdvd, hper⟩ ↦ ?_⟩
        · have hdvd : d ∣ c.length := Nat.dvd_iff_mod_eq_zero.mpr hmod
          refine ⟨hd1, hdvd, (hasPeriod_darts_iff_support c hd1 hdvd hc2).mpr fun i hi ↦ ?_⟩
          have hdle : d ≤ c.length := Nat.le_of_dvd (by omega) hdvd
          have hi' : i < c.length + 1 - d := by omega
          have heq := hall i hi'
          rw [hWalkChunk_encodeHWalk c (by omega), hWalkChunk_encodeHWalk c (by omega)] at heq
          exact encodeHVertex_injective nH heq
        · have hdle : d ≤ c.length := Nat.le_of_dvd (by omega) hdvd
          refine ⟨⟨hd1, Nat.dvd_iff_mod_eq_zero.mp hdvd⟩, fun i hi ↦ ?_⟩
          have hi' : i ≤ c.length - d := by omega
          rw [hWalkChunk_encodeHWalk c (by omega), hWalkChunk_encodeHWalk c (by omega)]
          exact congrArg (encodeHVertex nH)
            ((hasPeriod_darts_iff_support c hd1 hdvd hc2).mp hper i hi')
      have hc_self : isCorePeriodBool nH (encodeHWalk c) c.length = true :=
        (his_iff c.length).mpr ⟨by omega, dvd_refl _, by simp⟩
      have hft := firstTrueIdx_spec (bound := fun B ↦ hWalkLenBits nH B + 1)
        (P := fun p ↦ isCorePeriodBool nH p.1 p.2) (x := encodeHWalk c)
        ⟨c.length, by rw [hWalkLenBits_encodeHWalk]; omega, hc_self⟩
      dsimp only at hft
      set p := firstTrueIdx (fun B ↦ hWalkLenBits nH B + 1)
        (fun p ↦ isCorePeriodBool nH p.1 p.2) (encodeHWalk c)
      obtain ⟨hp1, hpdvd, hper⟩ := (his_iff p).mp hft.2.1
      have hmin_p : ∀ d, 1 ≤ d → d ∣ c.length → c.darts.HasPeriod d → p ≤ d :=
        fun d hd1 hdvd hper' ↦ by
          by_contra hlt; push Not at hlt
          have := hft.2.2 d hlt; rw [(his_iff d).mpr ⟨hd1, hdvd, hper'⟩] at this; cases this
      have hc_ne : c ≠ .nil := fun h ↦ by rw [h] at hc2; simp at hc2
      obtain ⟨r₀, hr₀_len, hc_pow⟩ :=
        LoopGraph.Walk.exists_pow_of_hasPeriod_darts hc_ne hp1 hpdvd hper
      set k := c.length / p
      have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp1
      have hcr : (r₀.pow k).IsCyclicallyReduced :=
        hc_pow ▸
          (LoopGraph.Walk.reducedCore_isReducedCore r.isReduced).isCyclicallyReduced_of_two_le hc2
      have hr₀_ne : r₀ ≠ .nil := fun h ↦ by simp [h] at hr₀_len; omega
      have hr₀_cy : r₀.IsCyclicallyReduced :=
        LoopGraph.Walk.isCyclicallyReduced_of_pow hr₀_ne hk1 hcr
      let S : ReducedWalk H a y :=
        ReducedWalk.mk (LoopGraph.Walk.reducedCoreStem_isReduced r.isReduced)
      let R₀ : Pi1 H y := ReducedWalk.mk hr₀_cy.1
      let C₀ : Pi1 H y := ReducedWalk.mk (LoopGraph.Walk.reducedCore_isReducedCore r.isReduced).1
      let R : Pi1 H a := S.mul (R₀.mul S.inv)
      have hc_split : c = r₀.append (r₀.pow (k - 1)) := by
        calc c = r₀.pow k := hc_pow
          _ = r₀.pow (1 + (k - 1)) := by congr 1; omega
          _ = r₀.append (r₀.pow (k - 1)) := by
            rw [LoopGraph.Walk.pow_add, LoopGraph.Walk.pow_succ, LoopGraph.Walk.pow_zero,
              LoopGraph.Walk.append_nil]
      have hpref_len : p ≤ c.length := Nat.le_of_dvd (by omega) hpdvd
      have hpref_eq : hWalkPrefixBits nH (encodeHWalk c) p = encodeHWalk r₀ := by
        have hlen_r₀ : (encodeHWalk r₀).length = (p + 1) * (nH + 1) := by
          rw [length_encodeHWalk, hr₀_len]
        conv_lhs => rw [hc_split, encodeHWalk_append, hWalkPrefixBits, ← hlen_r₀,
          listBoolSlice_eq_take_drop (by simp), List.drop_zero, List.take_left]
      have hC₀_eq : C₀ = R₀ ^ k := ReducedWalk.ext <| by
        have hRw : R₀ = ReducedWalk.ofWalk r₀ := (ReducedWalk.ofWalk_walk R₀).symm
        rw [hRw, LoopGraph.Walk.ReducedWalk.ofWalk_pow_eq_pow hr₀_cy k, ← hc_pow]; rfl
      have hr_eq_conj : r = S.mul (C₀.mul S.inv) := ReducedWalk.ext <| by
        rw [ReducedWalk.walk_mul, ReducedWalk.walk_mul, ReducedWalk.walk_mk, ReducedWalk.walk_mk,
          ReducedWalk.walk_inv, ReducedWalk.walk_mk, LoopGraph.Walk.reduce_append_right,
          ← LoopGraph.Walk.eq_reducedCore_decomp r.isReduced,
          LoopGraph.Walk.reduce_eq_self_of_isReduced r.isReduced]
      have hr_pow : r = R ^ k := by rw [show R = S.mul (R₀.mul S.inv) from rfl, Pi1.conj_pow,
        ← hC₀_eq, ← hr_eq_conj]
      have hprim_eq : R = primitiveRoot r := by
        refine IsPrimitiveRoot.eq hr1 ⟨⟨k, hk1, hr_pow⟩, fun R' hR' ↦ ?_⟩
        obtain ⟨m, hm, hrP⟩ := exists_pow_primitiveRoot hr1
        set P := primitiveRoot r
        have hP2 : 2 ≤ (P.walk.reducedCore P.isReduced).length := core_two_le_primitiveRoot hc2
        have hPw := LoopGraph.Walk.pow_walk_of_two_le_core hP2 hm
        rw [← hrP] at hPw
        have hP_cr : ((P.walk.reducedCore P.isReduced).pow m).IsCyclicallyReduced := by
          have hP_core := LoopGraph.Walk.reducedCore_isReducedCore P.isReduced
          have h0 := hP_core.isCyclicallyReduced_of_two_le hP2
          rw [LoopGraph.Walk.isCyclicallyReduced_iff]
          exact ⟨h0.isReduced_pow m, by
            simpa [← LoopGraph.Walk.pow_add] using h0.isReduced_pow (m + m)⟩
        have huniq := LoopGraph.Walk.reducedCore_decomp_unique r.isReduced hP_cr.isReducedCore hPw
        have hd_uniq := sigma_decomp_darts_eq huniq
        have hPdvd : (P.walk.reducedCore P.isReduced).length ∣ c.length :=
          ⟨m, by rw [← hd_uniq.2.1, LoopGraph.Walk.length_pow, mul_comm]⟩
        have hPper : c.darts.HasPeriod (P.walk.reducedCore P.isReduced).length :=
          hd_uniq.1 ▸ LoopGraph.Walk.darts_pow_hasPeriod _ m
        have hp_le := hmin_p (P.walk.reducedCore P.isReduced).length (by omega) hPdvd hPper
        have hPlen :=
          congrArg LoopGraph.Walk.length (LoopGraph.Walk.eq_reducedCore_decomp P.isReduced)
        simp only [LoopGraph.Walk.length_append, LoopGraph.Walk.length_reverse] at hPlen
        have hR_le : R.walk.length ≤ 2 * s.length + p := by
          have h1 := ReducedWalk.length_mul_le S (R₀.mul S.inv)
          have h2 := ReducedWalk.length_mul_le R₀ S.inv
          have hs_l : S.walk.length = s.length := rfl
          have hr_l : R₀.walk.length = r₀.length := rfl
          rw [hs_l] at h1
          rw [ReducedWalk.walk_inv, LoopGraph.Walk.length_reverse, hs_l, hr_l, hr₀_len] at h2
          change (S.mul (R₀.mul S.inv)).walk.length ≤ _; omega
        have hP_min := (isPrimitiveRoot_primitiveRoot hr1).2 R' hR'
        change P.walk.length ≤ R'.walk.length at hP_min
        have hS_eq : s.length = (P.walk.reducedCoreStem P.isReduced).length := hd_uniq.2.2.symm
        omega
      rw [hs_eq, hpref_eq, ← hprim_eq]
      change hWalkMulBits nH (encodeHWalk S.walk) (hWalkMulBits nH (encodeHWalk R₀.walk)
        (hWalkRevBits nH (encodeHWalk S.walk))) = encodeHWalk (S.mul (R₀.mul S.inv)).walk
      rw [hWalkRevBits_encodeHWalk S.walk, ← ReducedWalk.walk_inv S, hWalkMulBits_encodeHWalk,
        hWalkMulBits_encodeHWalk]

theorem computableInPolyTime_hWalkPrimRootBits :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) id
      (fun p ↦ hWalkPrimRootBits p.1 p.2) := by
  let enc0 := EP UU LB; let enc := EP enc0 UU; let encI := EP enc UU
  have hnH_e : CP enc UU (fun p ↦ p.1.1) := pfst.comp pfst
  have hm : CP enc UU (fun p ↦ hWalkLenBits p.1.1 p.1.2) :=
    pfst.comp computableInPolyTime_hWalkLenBits
  have hnH_i : CP encI UU (fun q ↦ q.1.1.1) := pfst.comp hnH_e
  have hB_i : CP encI LB (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hd_i : CP encI UU (fun q ↦ q.1.2) := pfst.comp psnd
  have hall : CP enc EB (fun p ↦ (List.range (hWalkLenBits p.1.1 p.1.2 + 1 - p.2)).all fun i ↦
      listBoolEq (hWalkChunk p.1.1 p.1.2 i) (hWalkChunk p.1.1 p.1.2 (i + p.2))) :=
    (psub (padd hm (pconst 1)) psnd).forall_lt
      ((((hnH_i.prodMk (hB_i.prodMk psnd)).comp computableInPolyTime_hWalkChunk).prodMk
        ((hnH_i.prodMk (hB_i.prodMk (padd psnd hd_i))).comp computableInPolyTime_hWalkChunk)).comp
        computableInPolyTime_listBoolEq)
  have hper : CP enc EB (fun r ↦ isCorePeriodBool r.1.1 r.1.2 r.2) :=
    (((ple (pconst 1) psnd).and (peq (pmod hm psnd) (pconst 0))).and hall).of_eq fun _ ↦ rfl
  have hcu := computableInPolyTime_hWalkCoreBits
  have hsu := computableInPolyTime_hWalkCoreStemBits
  have hcuPair : CP enc0 enc0 (fun p ↦ (p.1, hWalkCoreBits p.1 p.2)) := pfst.prodMk hcu
  have hp : CP enc0 UU (fun p ↦ firstTrueIdx (fun B ↦ hWalkLenBits p.1 B + 1)
      (fun r ↦ isCorePeriodBool p.1 r.1 r.2) (hWalkCoreBits p.1 p.2)) :=
    (hcuPair.comp (computableInPolyTime_firstTrueIdx
      (padd computableInPolyTime_hWalkLenBits (pconst 1)) hper)).of_eq fun ⟨nH, L⟩ ↦
      firstTrueIdx_congr rfl fun _ _ ↦ rfl
  have hr : CP enc0 LB (fun p ↦ hWalkPrefixBits p.1 (hWalkCoreBits p.1 p.2)
      (firstTrueIdx (fun B ↦ hWalkLenBits p.1 B + 1)
        (fun r ↦ isCorePeriodBool p.1 r.1 r.2) (hWalkCoreBits p.1 p.2))) :=
    (pfst.prodMk (hcu.prodMk hp)).comp computableInPolyTime_hWalkPrefixBits
  have hsuRev : CP enc0 LB (fun p ↦ hWalkRevBits p.1 (hWalkCoreStemBits p.1 p.2)) :=
    (pfst.prodMk hsu).comp computableInPolyTime_hWalkRevBits
  have hbody := (pfst.prodMk (hsu.prodMk
    ((pfst.prodMk (hr.prodMk hsuRev)).comp computableInPolyTime_hWalkMulBits))).comp
    computableInPolyTime_hWalkMulBits
  exact ((ple (hcuPair.comp computableInPolyTime_hWalkLenBits) (pconst 1)).ite psnd hbody).of_eq
    fun _ ↦ rfl
end CoreAndPrimitiveRoot

end Papers.arxiv_1408_2812
end
