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

public import Papers.arxiv_1408_2812.PolyVarWalkOps
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Uniform Polynomial-Time Reconfiguration Sequence Reconstruction (Theorem 6.1)

Formalizes the algorithmic half of Theorem 6.1 (`thm:characterization`, `homoReconf.tex:512–513`):
given uniform `(H, G, α, β, q, Q)` satisfying topological validity, even parity of `Q`, and the
$\alpha$-tight closed-walk uniqueness condition, computes in deterministic polynomial time over
`Turing.FinTM2` an explicit reconfiguration sequence `S` from `α` to `β` such that `S(q) = Q`,
`S(v)` is reduced for every `v`, and `2 * S.length = ∑ v, (S_v).length`.

## Main declarations

- `Papers.arxiv_1408_2812.varPrecBool`, `Papers.arxiv_1408_2812.varPrecReachMat`,
  `Papers.arxiv_1408_2812.varRank`: polynomial-time precedence orientation and topological rank
  matching `TargetPrecedes` and `targetRank`.
- `Papers.arxiv_1408_2812.charReconfAlg`,
  `Papers.arxiv_1408_2812.computableInPolyTime_charReconfAlg`,
  `Papers.arxiv_1408_2812.charReconfAlg_spec`: uniform polynomial-time round-robin
  reconfiguration sequence reconstruction and full correctness theorem.

## Source correspondence

- `homoReconf.tex` (`arXiv:1408.2812` v2, March 2017):
  Section 6, lines 501–636 (Theorem 6.1 `\label{thm:characterization}` and round-robin
  topological-sort interleaving proof).
-/

public section

namespace Papers.arxiv_1408_2812
open PaperLib SimpleGraph LoopGraph Computability

section LocalCharCombinators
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
private lemma papp {f g : α → List Bool} (h₁ : CP ea LB f) (h₂ : CP ea LB g) :
    CP ea LB (fun x ↦ f x ++ g x) := (h₁.prodMk h₂).comp computableInPolyTime_list_append
private lemma padd {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x + g x) := (h₁.prodMk h₂).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x * g x) := (h₁.prodMk h₂).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea UU (fun x ↦ f x / g x) := (h₁.prodMk h₂).comp computableInPolyTime_div_unary
private lemma ple {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x ≤ g x)) := (h₁.prodMk h₂).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (h₁ : CP ea UU f) (h₂ : CP ea UU g) :
    CP ea EB (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary
end

private lemma walk_support_len {W : Type*} {H : LoopGraph W} {a b : W} (p : H.Walk a b) :
    p.support.length = p.length + 1 := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

private lemma walk_snd_eq_support_one {W : Type*} {H : LoopGraph W} {a b : W} :
    ∀ (p : H.Walk a b) (hp : 1 ≤ p.length),
      p.snd = p.support[1]'(by rw [walk_support_len]; omega)
  | .nil, h => by simp at h
  | .cons _ .nil, _ => rfl
  | .cons _ (.cons _ _), _ => rfl

private lemma hWalkIsIdBits_encodeHWalk_walk {nH : ℕ} {H : LoopGraph (Fin nH)} {a b : Fin nH}
    (p : H.Walk a b) : hWalkIsIdBits nH (encodeHWalk p) = true ↔ p.Nil := by
  rw [hWalkIsIdBits_def, decide_eq_true_eq, length_encodeHWalk]
  nth_rw 2 [← one_mul (nH + 1)]
  rw [Nat.mul_left_inj (Nat.succ_ne_zero nH)]
  cases p <;> simp

private lemma not_nil_of_length_pos {W : Type*} {H : LoopGraph W} {a b : W}
    (p : H.Walk a b) (hp : ¬p.Nil) : 1 ≤ p.length := by
  cases p with | nil => exact (hp trivial).elim | cons _ _ => simp

private lemma length_eq_zero_of_nil {W : Type*} {H : LoopGraph W} {a b : W} {p : H.Walk a b}
    (hp : p.Nil) : p.length = 0 := by
  cases p with | nil => rfl | cons _ _ => exact hp.elim

private lemma not_nil_of_two_mul_succ_le {W : Type*} {H : LoopGraph W} {a b : W}
    {p : H.Walk a b} {k : ℕ} (hk : 2 * (k + 1) ≤ p.length) : ¬p.Nil := fun h ↦ by
  have := length_eq_zero_of_nil h; omega
end LocalCharCombinators

section PrecedenceAndRank
/-- Boolean precedence predicate matching `TargetPrecedes` on `x : CharReconfInput`. -/
noncomputable def varPrecBool (x : CharReconfInput) (u v : ℕ) : Bool :=
  let nH := x.inst.target.1; let tu := varVertexTargetBits x u
  adjBool x.inst u v && !(hWalkIsIdBits nH tu) && !(hWalkIsIdBits nH (varVertexTargetBits x v)) &&
    listBoolEq (hWalkChunk nH tu 1) (encodeHVertexAlphaBits x.inst v)

theorem computableInPolyTime_varPrecBool : ComputableInPolyTime
    (encodeProdList encodeCharReconfInput (encodeProdList unaryUnit unaryUnit)) encodeBool
    (fun p ↦ varPrecBool p.1 p.2.1 p.2.2) := by
  let enc := EP encodeCharReconfInput (EP UU UU)
  have hx : CP enc encodeCharReconfInput Prod.fst := pfst
  have hI : CP enc encodeHomReconf (fun p ↦ p.1.inst) := hx.comp computableInPolyTime_varInst
  have h2 : CP enc (EP UU UU) Prod.snd := psnd
  have hu : CP enc UU (fun p ↦ p.2.1) := h2.comp pfst
  have hv : CP enc UU (fun p ↦ p.2.2) := h2.comp psnd
  have hnH := hx.comp computableInPolyTime_varNH
  have htu := (hx.prodMk hu).comp computableInPolyTime_varVertexTargetBits
  have htv := (hx.prodMk hv).comp computableInPolyTime_varVertexTargetBits
  have hadj := (hI.prodMk (hu.prodMk hv)).comp computableInPolyTime_adjBool
  have hiu := (hnH.prodMk htu).comp computableInPolyTime_hWalkIsIdBits
  have hiv := (hnH.prodMk htv).comp computableInPolyTime_hWalkIsIdBits
  have hchk := (hnH.prodMk (htu.prodMk (pconst 1))).comp computableInPolyTime_hWalkChunk
  have hva := (hI.prodMk hv).comp computableInPolyTime_encodeHVertexAlphaBits
  exact (((hadj.and hiu.not).and hiv.not).and
    ((hchk.prodMk hva).comp computableInPolyTime_listBoolEq)).of_eq fun _ ↦ rfl

private lemma varPrecBool_eq_true_iff (x : CharReconfInput) (hq : x.root < x.inst.graph.1)
    (hconn : x.inst.graph.2.Connected)
    (hα : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.alpha)
    (hβ : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.beta)
    (Q : ReducedWalk x.inst.target.2 (hα.toLoopHom ⟨x.root, hq⟩) (hβ.toLoopHom ⟨x.root, hq⟩))
    (hxw : x.walkBits = encodeHWalk Q.walk)
    (hvalid : IsTopologicallyValid x.inst.graph.2 x.inst.target.2 hα.toLoopHom hβ.toLoopHom
      ⟨x.root, hq⟩ Q) (u v : Fin x.inst.graph.1) :
    varPrecBool x u.1 v.1 = true ↔
      TargetPrecedes hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q u v := by
  have htu := (varVertexTargetBits_encodeHWalk x hq hconn hα hβ Q hxw hvalid u).1
  have htv := (varVertexTargetBits_encodeHWalk x hq hconn hα hβ Q hxw hvalid v).1
  dsimp only [varPrecBool]; rw [htu, htv, encodeHVertexAlphaBits_eq x.inst v]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, targetPrecedes_iff]
  rw [adjBool_eq_true_iff x.inst u.2 v.2, Fin.eta u u.2, Fin.eta v v.2,
    hWalkIsIdBits_encodeHWalk_walk, hWalkIsIdBits_encodeHWalk_walk]
  refine ⟨fun ⟨⟨⟨hadj, hu_nnil⟩, hv_nnil⟩, heq⟩ ↦ ⟨hadj, hu_nnil, hv_nnil, ?_⟩,
    fun ⟨hadj, hu_nnil, hv_nnil, hsnd⟩ ↦ ⟨⟨⟨hadj, hu_nnil⟩, hv_nnil⟩, ?_⟩⟩
  · have hu1 := not_nil_of_length_pos _ hu_nnil
    rw [hWalkChunk_encodeHWalk _ hu1, ← walk_snd_eq_support_one _ hu1,
      listBoolEq_eq_true_iff] at heq
    exact (encodeHVertex_injective _ heq).trans (IsHomColoring.toLoopHom_apply hα v).symm
  · have hu1 := not_nil_of_length_pos _ hu_nnil
    rw [hWalkChunk_encodeHWalk _ hu1, ← walk_snd_eq_support_one _ hu1, hsnd,
      listBoolEq_eq_true_iff, IsHomColoring.toLoopHom_apply]

/-- Non-empty transitive closure matrix of `varPrecBool` on `x.inst.graph`. -/
noncomputable def varPrecReachMat (x : CharReconfInput) : List Bool :=
  nonEmptyReachMat (fun p : CharReconfInput × (ℕ × ℕ) ↦ varPrecBool p.1 p.2.1 p.2.2)
    (fun y ↦ y.inst.graph.1) x

theorem computableInPolyTime_varPrecReachMat :
    ComputableInPolyTime encodeCharReconfInput id varPrecReachMat :=
  computableInPolyTime_nonEmptyReachMat computableInPolyTime_varNG computableInPolyTime_varPrecBool

/-- Polynomial-time topological rank matching `targetRank` under Theorem 6.1 hypotheses. -/
noncomputable def varRank (x : CharReconfInput) (v : ℕ) : ℕ :=
  ((List.range x.inst.graph.1).filter fun w ↦
    (varPrecReachMat x).getD (w * x.inst.graph.1 + v) false).length

theorem computableInPolyTime_varRank : ComputableInPolyTime
    (encodeProdList encodeCharReconfInput unaryUnit) unaryUnit (fun p ↦ varRank p.1 p.2) := by
  let enc := EP encodeCharReconfInput UU
  let encI := EP enc UU
  have h1 : CP encI enc Prod.fst := pfst
  have hx : CP encI encodeCharReconfInput (fun s ↦ s.1.1) := h1.comp pfst
  have hv : CP encI UU (fun s ↦ s.1.2) := h1.comp psnd
  have hw : CP encI UU (fun s ↦ s.2) := psnd
  have hnG : CP enc UU (fun p ↦ p.1.inst.graph.1) := pfst.comp computableInPolyTime_varNG
  have hm : CP encI LB (fun s ↦ varPrecReachMat s.1.1) :=
    hx.comp computableInPolyTime_varPrecReachMat
  have hidx : CP encI UU (fun s ↦ s.2 * s.1.1.inst.graph.1 + s.1.2) :=
    padd (pmul hw (hx.comp computableInPolyTime_varNG)) hv
  exact (hnG.count_lt ((hm.prodMk hidx).comp computableInPolyTime_list_getD)).of_eq fun _ ↦ by
    dsimp only [varRank, Function.comp_apply]

private lemma exists_short_chain {n : ℕ} {r : Fin n → Fin n → Prop} :
    ∀ (d : ℕ) (f : ℕ → Fin n), (∀ k < d, r (f k) (f (k + 1))) → 1 ≤ d →
      ∃ (d' : ℕ) (g : ℕ → Fin n), 1 ≤ d' ∧ d' ≤ n ∧ g 0 = f 0 ∧ g d' = f d ∧
        ∀ k < d', r (g k) (g (k + 1)) := by
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro f hf hd1
    by_cases hdn : d ≤ n
    · exact ⟨d, f, hd1, hdn, rfl, rfl, hf⟩
    · have hgt : Fintype.card (Fin n) < Fintype.card (Fin d) := by simp; omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin d ↦ f k.1) hgt
      wlog hij_lt : i.1 < j.1 generalizing i j
      · exact this j i hij.symm heq.symm (by have := Fin.val_ne_of_ne hij; omega)
      let step := j.1 - i.1
      have hj_lt : j.1 < d := j.2
      let d' := d - step
      let g : ℕ → Fin n := fun m ↦ if m < i.1 then f m else f (m + step)
      have hg_step : ∀ k < d', r (g k) (g (k + 1)) := fun k hk ↦ by
        dsimp only [g]
        by_cases hk1 : k + 1 < i.1
        · rw [ite_eq_left (by omega), ite_eq_left hk1]; exact hf k (by omega)
        · by_cases hki : k < i.1
          · rw [ite_eq_left hki, ite_eq_right hk1]
            have hstep_eq : k + 1 + step = j.1 := by omega
            rw [hstep_eq, ← heq, show i.1 = k + 1 by omega]
            exact hf k (by omega)
          · rw [ite_eq_right hki, ite_eq_right (by omega)]
            simpa [Nat.add_right_comm] using hf (k + step) (by omega)
      obtain ⟨d'', g', hd1', hdn', hg0, hgd, hr'⟩ := ih d' (by omega) g hg_step (by omega)
      refine ⟨d'', g', hd1', hdn', ?_, ?_, hr'⟩
      · rw [hg0]; dsimp only [g]
        by_cases hi0 : 0 < i.1
        · rw [ite_eq_left hi0]
        · rw [ite_eq_right hi0, Nat.zero_add, show step = j.1 by omega, ← heq,
            show i.1 = 0 by omega]
      · rw [hgd]; dsimp only [g]
        rw [ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]

private lemma transGen_to_edgeWalk {n : ℕ} {r : ℕ → ℕ → Bool} {u v : Fin n}
    (h : Relation.TransGen (fun a b : Fin n ↦ r a.1 b.1 = true) u v) :
    ∃ d, 1 ≤ d ∧ d ≤ n ∧ EdgeWalk r n u.1 v.1 d := by
  have hex : ∃ (d : ℕ) (f : ℕ → Fin n), 1 ≤ d ∧ f 0 = u ∧ f d = v ∧
      ∀ k < d, r (f k).1 (f (k + 1)).1 = true := by
    induction h with
    | @single x hr =>
      refine ⟨1, fun k ↦ if k = 0 then u else x, le_rfl, rfl, rfl, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      exact hr
    | @tail x y _ hxy ih =>
      obtain ⟨d, f, hd1, hf0, hfd, hstep⟩ := ih
      refine ⟨d + 1, fun k ↦ if k ≤ d then f k else y, by omega,
        by simp [hf0], by simp, fun k hk ↦ ?_⟩
      dsimp only
      by_cases hkd : k < d
      · rw [ite_eq_left hkd.le, ite_eq_left (by omega)]; exact hstep k hkd
      · obtain rfl : k = d := by omega
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), hfd]; exact hxy
  obtain ⟨d, f, hd1, hf0, hfd, hstep⟩ := hex
  obtain ⟨d', g, hd1', hdn', hg0, hgd', hgstep⟩ :=
    exists_short_chain (r := fun a b : Fin n ↦ r a.1 b.1 = true) d f hstep hd1
  have hew : ∀ k ≤ d', EdgeWalk r n (g 0).1 (g k).1 k := fun k hk ↦ by
    induction k with
    | zero => rw [edgeWalk_zero_iff]
    | succ k ih =>
      rw [edgeWalk_succ_iff]
      exact ⟨(g k).1, (g k).2, ih (by omega), hgstep k (by omega)⟩
  refine ⟨d', hd1', hdn', ?_⟩
  simpa [hg0, hgd', hf0, hfd] using hew d' le_rfl

private lemma edgeWalk_to_transGen {n : ℕ} {r : ℕ → ℕ → Bool} :
    ∀ (d : ℕ) {a b : ℕ} (ha : a < n) (hb : b < n), 1 ≤ d → EdgeWalk r n a b d →
      Relation.TransGen (fun x y : Fin n ↦ r x.1 y.1 = true) ⟨a, ha⟩ ⟨b, hb⟩
  | 0, _, _, _, _, hd, _ => by omega
  | 1, a, b, ha, hb, _, hw => by
    rcases (edgeWalk_succ_iff _ _ _ _ _).mp hw with ⟨w, hw_lt, pw, hr⟩
    rw [edgeWalk_zero_iff] at pw; subst pw
    exact Relation.TransGen.single hr
  | d + 2, a, b, ha, hb, _, hw => by
    rcases (edgeWalk_succ_iff _ _ _ _ _).mp hw with ⟨w, hw_lt, pw, hr⟩
    exact (edgeWalk_to_transGen (d + 1) ha hw_lt (by omega) pw).tail hr

private lemma transGen_congr {α : Type*} {r₁ r₂ : α → α → Prop}
    (hr : ∀ a b, r₁ a b ↔ r₂ a b) {x y : α} :
    Relation.TransGen r₁ x y ↔ Relation.TransGen r₂ x y := by
  have go : ∀ {s₁ s₂ : α → α → Prop}, (∀ a b, s₁ a b → s₂ a b) →
      ∀ {u v}, Relation.TransGen s₁ u v → Relation.TransGen s₂ u v := by
    intro s₁ s₂ hs u v h
    induction h with
    | single hab => exact .single (hs _ _ hab)
    | tail _ hbc ih => exact ih.tail (hs _ _ hbc)
  exact ⟨go fun a b ↦ (hr a b).mp, go fun a b ↦ (hr a b).mpr⟩

private lemma varPrecReachMat_getD_eq_true_iff (x : CharReconfInput)
    (hq : x.root < x.inst.graph.1) (hconn : x.inst.graph.2.Connected)
    (hα : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.alpha)
    (hβ : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.beta)
    (Q : ReducedWalk x.inst.target.2 (hα.toLoopHom ⟨x.root, hq⟩) (hβ.toLoopHom ⟨x.root, hq⟩))
    (hxw : x.walkBits = encodeHWalk Q.walk)
    (hvalid : IsTopologicallyValid x.inst.graph.2 x.inst.target.2 hα.toLoopHom hβ.toLoopHom
      ⟨x.root, hq⟩ Q) (u v : Fin x.inst.graph.1) :
    (varPrecReachMat x).getD (u.1 * x.inst.graph.1 + v.1) false = true ↔
      Relation.TransGen (TargetPrecedes hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q) u v := by
  rw [varPrecReachMat, getD_nonEmptyReachMat_eq_true_iff _ (fun y ↦ y.inst.graph.1) x u.2 v.2]
  rw [transGen_congr (r₁ := TargetPrecedes hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q)
    (r₂ := fun a b : Fin x.inst.graph.1 ↦ varPrecBool x a.1 b.1 = true)
    fun a b ↦ (varPrecBool_eq_true_iff x hq hconn hα hβ Q hxw hvalid a b).symm]
  exact ⟨fun ⟨d, hd1, _, hw⟩ ↦ edgeWalk_to_transGen d u.2 v.2 hd1 hw,
    fun h ↦ transGen_to_edgeWalk h⟩

private lemma varRank_eq_targetRank (x : CharReconfInput)
    (hq : x.root < x.inst.graph.1) (hconn : x.inst.graph.2.Connected)
    (hα : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.alpha)
    (hβ : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.beta)
    (Q : ReducedWalk x.inst.target.2 (hα.toLoopHom ⟨x.root, hq⟩) (hβ.toLoopHom ⟨x.root, hq⟩))
    (hxw : x.walkBits = encodeHWalk Q.walk)
    (hvalid : IsTopologicallyValid x.inst.graph.2 x.inst.target.2 hα.toLoopHom hβ.toLoopHom
      ⟨x.root, hq⟩ Q) (v : Fin x.inst.graph.1) :
    varRank x v.1 = targetRank hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q v := by
  classical
  rw [varRank, targetRank_def]
  have hnd : ((List.range x.inst.graph.1).filter fun w ↦
      (varPrecReachMat x).getD (w * x.inst.graph.1 + v.1) false).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun w hw ↦ ⟨w, List.mem_range.mp (List.mem_filter.mp
      (List.mem_toFinset.mp hw)).1⟩) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw_lt, hw_t⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (varPrecReachMat_getD_eq_true_iff x hq hconn hα hβ Q hxw
      hvalid ⟨w, List.mem_range.mp hw_lt⟩ v).mp hw_t⟩
  · intro w₁ _ w₂ _ h; exact congrArg Fin.val h
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨u.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr u.2, ?_⟩),
      Fin.eta u u.2⟩
    exact (varPrecReachMat_getD_eq_true_iff x hq hconn hα hβ Q hxw hvalid u v).mpr hu.2

private lemma targetRank_lt_nG {x : CharReconfInput} (hq : x.root < x.inst.graph.1)
    (hconn : x.inst.graph.2.Connected)
    (hα : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.alpha)
    (hβ : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.beta)
    (Q : ReducedWalk x.inst.target.2 (hα.toLoopHom ⟨x.root, hq⟩) (hβ.toLoopHom ⟨x.root, hq⟩))
    (hvalid : IsTopologicallyValid x.inst.graph.2 x.inst.target.2 hα.toLoopHom hβ.toLoopHom
      ⟨x.root, hq⟩ Q) (heven : Even Q.walk.length)
    (htight : ∀ (u : Fin x.inst.graph.1) (C : x.inst.graph.2.Walk u u),
      IsTightClosedWalk x.inst.graph.2 x.inst.target.2 hα.toLoopHom u C →
      ∀ v ∈ C.support, ∀ (W : x.inst.graph.2.Walk v ⟨x.root, hq⟩),
        ∃ h : hβ.toLoopHom v = hα.toLoopHom v,
          Q = (ReducedWalk.ofWalk (mapWalk hα.toLoopHom W)).inv.mul
            (h ▸ ReducedWalk.ofWalk (mapWalk hβ.toLoopHom W))) (v : Fin x.inst.graph.1) :
    targetRank hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q v < x.inst.graph.1 := by
  classical
  rw [targetRank_def]; dsimp only
  have hsub : (Finset.univ.filter fun u ↦ Relation.TransGen
      (TargetPrecedes hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q) u v) ⊆
      Finset.univ.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ u⟩
    subst heq
    exact not_transGen_targetPrecedes_self hvalid heven htight u hu.2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hle
  have hpos : 0 < x.inst.graph.1 := Nat.zero_lt_of_lt v.2
  omega
end PrecedenceAndRank

section AlgorithmDefinition
/-- Round bound `|Q| + 1 + 2 * nG` dominating every `⌈|S_v| / 2⌉` under Theorem 6.1. -/
def varRoundBound (x : CharReconfInput) : ℕ :=
  x.walkBits.length / (x.inst.target.1 + 1) + 2 * x.inst.graph.1

/-- Single candidate emission in round `k`, topological rank `r`, and vertex `u`. -/
noncomputable def charReconfStepBits (x : CharReconfInput) (k r u : ℕ) : List Bool :=
  if decide (varRank x u = r) &&
      decide (2 * (k + 1) ≤ hWalkLenBits x.inst.target.1 (varVertexTargetBits x u)) then
    encodeOneHotVertex x.inst.graph.1 u ++
      hWalkChunk x.inst.target.1 (varVertexTargetBits x u) (2 * (k + 1))
  else []

/-- Uniform round-robin topological-sort reconfiguration algorithm (Theorem 6.1 Part 2). -/
noncomputable def charReconfAlg (x : CharReconfInput) : List Bool :=
  (List.range (varRoundBound x)).flatMap fun k ↦
    (List.range x.inst.graph.1).flatMap fun r ↦
      (List.range x.inst.graph.1).flatMap fun u ↦
        charReconfStepBits x k r u

theorem computableInPolyTime_charReconfAlg :
    ComputableInPolyTime encodeCharReconfInput id charReconfAlg := by
  let enc₀ := encodeCharReconfInput
  let enc₁ := EP enc₀ UU
  let enc₂ := EP enc₁ UU
  let enc₃ := EP enc₂ UU
  have hx₀ : CP enc₀ encodeCharReconfInput id := computableInPolyTime_id encodeCharReconfInput
  have hbound₀ : CP enc₀ UU varRoundBound :=
    padd (pdiv (plen (hx₀.comp computableInPolyTime_varWalkBits))
      (padd (hx₀.comp computableInPolyTime_varNH) (pconst 1)))
      (pmul (pconst 2) (hx₀.comp computableInPolyTime_varNG))
  have hbound₁ : CP enc₁ UU (fun p ↦ p.1.inst.graph.1) := pfst.comp computableInPolyTime_varNG
  have hbound₂ : CP enc₂ UU (fun q ↦ q.1.1.inst.graph.1) :=
    (pfst.comp pfst).comp computableInPolyTime_varNG
  have h32 : CP enc₃ enc₂ Prod.fst := pfst
  have h21 : CP enc₂ enc₁ Prod.fst := pfst
  have h10 : CP enc₁ enc₀ Prod.fst := pfst
  have hx : CP enc₃ encodeCharReconfInput (fun s ↦ s.1.1.1) := (h32.comp h21).comp h10
  have hk : CP enc₃ UU (fun s ↦ s.1.1.2) := (h32.comp h21).comp psnd
  have hr : CP enc₃ UU (fun s ↦ s.1.2) := h32.comp psnd
  have hu : CP enc₃ UU (fun s ↦ s.2) := psnd
  have h2k : CP enc₃ UU (fun s ↦ 2 * (s.1.1.2 + 1)) := pmul (pconst 2) (padd hk (pconst 1))
  have hnH : CP enc₃ UU (fun s ↦ s.1.1.1.inst.target.1) := hx.comp computableInPolyTime_varNH
  have hnG : CP enc₃ UU (fun s ↦ s.1.1.1.inst.graph.1) := hx.comp computableInPolyTime_varNG
  have hvt : CP enc₃ LB (fun s ↦ varVertexTargetBits s.1.1.1 s.2) :=
    (hx.prodMk hu).comp computableInPolyTime_varVertexTargetBits
  have hcond := (peq ((hx.prodMk hu).comp computableInPolyTime_varRank) hr).and
    (ple h2k ((hnH.prodMk hvt).comp computableInPolyTime_hWalkLenBits))
  have hbody := papp ((hnG.prodMk hu).comp computableInPolyTime_encodeOneHotVertex)
    ((hnH.prodMk (hvt.prodMk h2k)).comp computableInPolyTime_hWalkChunk)
  have hstep : CP enc₃ LB (fun s ↦ charReconfStepBits s.1.1.1 s.1.1.2 s.1.2 s.2) :=
    (hcond.ite hbody (pconst [])).of_eq fun _ ↦ rfl
  exact (hbound₀.build_flatMap_bool
    (hbound₁.build_flatMap_bool (hbound₂.build_flatMap_bool hstep))).of_eq fun _ ↦ rfl
end AlgorithmDefinition

section TailWalkAndEdgeLaws
private def walkTail {W : Type*} {H : LoopGraph W} :
    ℕ → ∀ {a b : W}, H.Walk a b → Σ y : W, H.Walk y b
  | 0, _, _, w => ⟨_, w⟩
  | _ + 1, _, _, .nil => ⟨_, .nil⟩
  | _ + 1, _, _, .cons _ .nil => ⟨_, .nil⟩
  | k + 1, _, _, .cons _ (.cons _ t) => walkTail k t

private abbrev roundColor {W : Type*} {H : LoopGraph W} {a b : W} (w : H.Walk a b) (k : ℕ) : W :=
  (walkTail k w).1

private abbrev tailSnd {W : Type*} {H : LoopGraph W} {a b : W} (w : H.Walk a b) (k : ℕ) : W :=
  (walkTail k w).2.snd

private lemma walkTail_of_even_le {W : Type*} {H : LoopGraph W} :
    ∀ (k : ℕ) {a b : W} (w : H.Walk a b), Even w.length → w.length ≤ 2 * k →
      walkTail k w = ⟨b, .nil⟩
  | 0, _, _, .nil, _, _ => rfl
  | 0, _, _, .cons _ _, _, hle => by simp at hle
  | _ + 1, _, _, .nil, _, _ => rfl
  | _ + 1, _, _, .cons _ .nil, hev, _ => by simp at hev
  | k + 1, _, _, .cons _ (.cons _ t), hev, hle => by
    have hevt : Even t.length := by
      rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons,
        Nat.even_add_one, Nat.even_add_one, not_not] at hev; exact hev
    exact walkTail_of_even_le k t hevt (by simp at hle; omega)

private lemma roundColor_eq_support {W : Type*} {H : LoopGraph W} :
    ∀ (k : ℕ) {a b : W} (w : H.Walk a b) (hk : 2 * k ≤ w.length),
      roundColor w k = w.support[2 * k]'(by rw [walk_support_len]; omega)
  | 0, _, _, .nil, _ => rfl
  | 0, _, _, .cons _ _, _ => rfl
  | _ + 1, _, _, .nil, hk => by simp at hk
  | _ + 1, _, _, .cons _ .nil, hk => by simp at hk; omega
  | k + 1, _, _, .cons _ (.cons _ t), hk => by
    simp only [roundColor, walkTail, LoopGraph.Walk.support_cons, Nat.mul_add, mul_one,
      List.getElem_cons_succ]
    exact roundColor_eq_support k t (by simp at hk; omega)

private lemma walkTail_step_append {W : Type*} {H : LoopGraph W} :
    ∀ (k : ℕ) {a b : W} (w : H.Walk a b), 2 * (k + 1) ≤ w.length →
      ∃ (e₁ : H.Adj (roundColor w k) (tailSnd w k))
        (e₂ : H.Adj (tailSnd w k) (roundColor w (k + 1))),
        (w.IsReduced → roundColor w k ≠ roundColor w (k + 1)) ∧
        (walkTail k w).2 =
          ((.cons e₁ (.cons e₂ .nil) :
            H.Walk (roundColor w k) (roundColor w (k + 1))).append (walkTail (k + 1) w).2)
  | 0, _, _, .nil, h => by simp at h
  | 0, _, _, .cons _ .nil, h => by simp at h
  | 0, _, _, .cons e₁ (.cons e₂ t), _ =>
    ⟨e₁, e₂, fun hr ↦ ((LoopGraph.Walk.isReduced_cons_cons_iff e₁ e₂ t).mp hr).1, rfl⟩
  | k + 1, _, _, .nil, h => by simp at h
  | k + 1, _, _, .cons _ .nil, h => by simp at h; omega
  | k + 1, _, _, .cons e₁ (.cons e₂ t), h => by
    obtain ⟨f₁, f₂, hne, happ⟩ := walkTail_step_append k t (by simp at h; omega)
    exact ⟨f₁, f₂, fun hr ↦ hne
      (((LoopGraph.Walk.isReduced_cons_cons_iff e₁ e₂ t).mp hr).2.of_append_right
        (p := .cons e₂ .nil)), happ⟩

private lemma reduce_cons_cons_append_edge {W : Type*} {H : LoopGraph W} {a m c b y : W}
    (c₁ : H.Adj a m) (c₂ : H.Adj m c) (e₂ : H.Adj b y) (t : H.Walk c b)
    (hp : (LoopGraph.Walk.cons c₁ (.cons c₂ t)).IsReduced) :
    ((LoopGraph.Walk.cons c₁ (.cons c₂ t)).append (.cons e₂ .nil)).reduce =
      .cons c₁ (((LoopGraph.Walk.cons c₂ t).append (.cons e₂ .nil)).reduce) := by
  have hrw : ∀ {x z : W} (h : H.Adj x z) (q : H.Walk z y),
      (LoopGraph.Walk.cons h q).reduce = (LoopGraph.Walk.cons h q.reduce).reduce := fun h q ↦ by
    simpa using (LoopGraph.Walk.reduce_append_right (.cons h .nil) q).symm
  induction t generalizing a m with
  | nil =>
    obtain ⟨hac, _⟩ := (LoopGraph.Walk.isReduced_cons_cons_iff c₁ c₂ .nil).mp hp
    rw [LoopGraph.Walk.cons_append, LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append, hrw]
    by_cases hmy : m = y
    · subst hmy; rw [Subsingleton.elim e₂ (H.adj_symm c₂), LoopGraph.Walk.reduce_cons_cancel,
        LoopGraph.Walk.reduce_nil, LoopGraph.Walk.reduce_cons_nil]
    · have hred₂ := (LoopGraph.Walk.isReduced_cons_cons_iff c₂ e₂ .nil).mpr
        ⟨hmy, LoopGraph.Walk.isReduced_cons_nil e₂⟩
      rw [LoopGraph.Walk.reduce_eq_self_of_isReduced hred₂,
        LoopGraph.Walk.reduce_cons_of_ne c₁ c₂ hred₂ hac]
  | cons t₁ t' ih =>
    obtain ⟨hac, hp₂⟩ := (LoopGraph.Walk.isReduced_cons_cons_iff c₁ c₂ (.cons t₁ t')).mp hp
    have hrec := ih c₂ t₁ e₂ hp₂
    rw [LoopGraph.Walk.cons_append, hrw, hrec,
      LoopGraph.Walk.reduce_cons_of_ne c₁ c₂ (hrec ▸ LoopGraph.Walk.isReduced_reduce _) hac]

private lemma length_le_reduce_append_edge_add_one {W : Type*} {H : LoopGraph W} {a b y : W}
    (p : H.Walk a b) (hp : p.IsReduced) (e : H.Adj b y) :
    p.length ≤ ((p.append (.cons e .nil)).reduce).length + 1 := by
  let q := (p.append (.cons e .nil)).reduce
  have hhom : p.Homotopic (q.append (.cons (H.adj_symm e) .nil)) := by
    have h1 : p.Homotopic ((p.append (.cons e .nil)).append (.cons (H.adj_symm e) .nil)) := by
      rw [LoopGraph.Walk.append_assoc, LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append]
      simpa using (LoopGraph.Walk.Homotopic.cancel_backtrack p e .nil).symm
    have h2 : ((p.append (.cons e .nil)).append (.cons (H.adj_symm e) .nil)).Homotopic
        (q.append (.cons (H.adj_symm e) .nil)) :=
      (LoopGraph.Walk.reduce_homotopic (p.append (.cons e .nil))).symm.append_right _
    exact h1.trans h2
  have hp_eq := LoopGraph.Walk.eq_reduce_of_isReduced_of_homotopic hp hhom
  have hlen := (congrArg LoopGraph.Walk.length hp_eq).trans_le
    (LoopGraph.Walk.length_reduce_le (q.append (.cons (H.adj_symm e) .nil)))
  simpa [q, LoopGraph.Walk.length_append] using hlen

private lemma edge_law_fwd {W : Type*} {H : LoopGraph W} :
    ∀ (k : ℕ) {a m c b y : W} (c₁ : H.Adj a m) (c₂ : H.Adj m c) (t : H.Walk c b)
      (e_β : H.Adj b y), (LoopGraph.Walk.cons c₁ (.cons c₂ t)).IsReduced → Even t.length →
      2 * (k + 1) ≤ (LoopGraph.Walk.cons c₁ (.cons c₂ t)).length →
      roundColor (((LoopGraph.Walk.cons c₂ t).append (.cons e_β .nil)).reduce) k =
        tailSnd (LoopGraph.Walk.cons c₁ (.cons c₂ t)) k
  | 0, a, m, c, b, y, c₁, c₂, t, e_β, _, _, _ => rfl
  | k + 1, a, m, c, b, y, c₁, c₂, t, e_β, hred, hev, hle => by
    cases t with
    | nil => simp at hle
    | cons t₁ t'' =>
      cases t'' with
      | nil => simp at hev
      | cons t₂ t' =>
        have hev' : Even t'.length := by
          rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons,
            Nat.even_add_one, Nat.even_add_one, not_not] at hev; exact hev
        have hred₂ := ((LoopGraph.Walk.isReduced_cons_cons_iff c₁ c₂
          (.cons t₁ (.cons t₂ t'))).mp hred).2
        have hred₁ := ((LoopGraph.Walk.isReduced_cons_cons_iff c₂ t₁ (.cons t₂ t')).mp hred₂).2
        rw [reduce_cons_cons_append_edge c₂ t₁ e_β (.cons t₂ t') hred₂,
          reduce_cons_cons_append_edge t₁ t₂ e_β t' hred₁]
        exact edge_law_fwd k t₁ t₂ t' e_β hred₁ hev' (by simp at hle ⊢; omega)

private lemma edge_law_bwd {W : Type*} {H : LoopGraph W} :
    ∀ (k : ℕ) {a m c b y : W} (d₁ : H.Adj a m) (d₂ : H.Adj m c) (t : H.Walk c b)
      (e_β : H.Adj b y), (LoopGraph.Walk.cons d₁ (.cons d₂ t)).IsReduced → Even t.length →
      2 * (k + 1) ≤ (((LoopGraph.Walk.cons d₂ t).append (.cons e_β .nil)).reduce).length →
      roundColor (LoopGraph.Walk.cons d₁ (.cons d₂ t)) (k + 1) =
        tailSnd (((LoopGraph.Walk.cons d₂ t).append (.cons e_β .nil)).reduce) k
  | 0, a, m, c, b, y, d₁, d₂, t, e_β, hred, hev, hle => by
    cases t with
    | nil =>
      rw [LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append] at hle ⊢
      by_cases hmy : m = y
      · subst hmy; rw [Subsingleton.elim e_β (H.adj_symm d₂), LoopGraph.Walk.reduce_cons_cancel,
          LoopGraph.Walk.reduce_nil, LoopGraph.Walk.length_nil] at hle; omega
      · have hred₂ := (LoopGraph.Walk.isReduced_cons_cons_iff d₂ e_β .nil).mpr
          ⟨hmy, LoopGraph.Walk.isReduced_cons_nil e_β⟩
        rw [LoopGraph.Walk.reduce_eq_self_of_isReduced hred₂]; rfl
    | cons t₁ t'' =>
      cases t'' with
      | nil => simp at hev
      | cons t₂ t' =>
        have hred₂ := ((LoopGraph.Walk.isReduced_cons_cons_iff d₁ d₂
          (.cons t₁ (.cons t₂ t'))).mp hred).2
        rw [reduce_cons_cons_append_edge d₂ t₁ e_β (.cons t₂ t') hred₂]; rfl
  | k + 1, a, m, c, b, y, d₁, d₂, t, e_β, hred, hev, hle => by
    have hlen_le := (LoopGraph.Walk.length_reduce_le
      ((LoopGraph.Walk.cons d₂ t).append (.cons e_β .nil)))
    cases t with
    | nil => simp at hlen_le hle; omega
    | cons t₁ t'' =>
      cases t'' with
      | nil => simp at hev
      | cons t₂ t' =>
        have hev' : Even t'.length := by
          rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons,
            Nat.even_add_one, Nat.even_add_one, not_not] at hev; exact hev
        have hred₂ := ((LoopGraph.Walk.isReduced_cons_cons_iff d₁ d₂
          (.cons t₁ (.cons t₂ t'))).mp hred).2
        have hred₁ := ((LoopGraph.Walk.isReduced_cons_cons_iff d₂ t₁ (.cons t₂ t')).mp hred₂).2
        have hrw := (reduce_cons_cons_append_edge d₂ t₁ e_β (.cons t₂ t') hred₂).trans
          (congrArg (LoopGraph.Walk.cons d₂)
            (reduce_cons_cons_append_edge t₁ t₂ e_β t' hred₁))
        rw [hrw] at hle ⊢
        exact edge_law_bwd k t₁ t₂ t' e_β hred₁ hev'
          (by rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons] at hle; omega)

private lemma even_walk_cases {W : Type*} {H : LoopGraph W} {a b : W} (p : H.Walk a b)
    (heven : Even p.length) :
    p.Nil ∨ ∃ (m c : W) (c₁ : H.Adj a m) (c₂ : H.Adj m c) (t : H.Walk c b),
      p = .cons c₁ (.cons c₂ t) ∧ Even t.length := by
  match p with
  | .nil => exact Or.inl trivial
  | .cons _ .nil =>
    rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_nil] at heven; simp at heven
  | .cons c₁ (.cons c₂ t) =>
    rw [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_cons, Nat.even_add_one,
      Nat.even_add_one, not_not] at heven; exact Or.inr ⟨_, _, c₁, c₂, t, rfl, heven⟩

private lemma walk_targetPrecedes_bounds {nG nH : ℕ} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph (Fin nH)} {hconn : G.Connected} {α β : toLoopHom G H} {q : Fin nG}
    {Q : ReducedWalk H (α q) (β q)} (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length) {u v : Fin nG}
    (hprec : TargetPrecedes hconn α β q Q u v) :
    (canonicalVertexTarget hconn α β q Q u).walk.length ≤
      (canonicalVertexTarget hconn α β q Q v).walk.length + 2 ∧
    (∀ k, 2 * (k + 1) ≤ (canonicalVertexTarget hconn α β q Q u).walk.length →
      roundColor (canonicalVertexTarget hconn α β q Q v).walk k =
        tailSnd (canonicalVertexTarget hconn α β q Q u).walk k) ∧
    (∀ k, 2 * (k + 1) ≤ (canonicalVertexTarget hconn α β q Q v).walk.length →
      (canonicalVertexTarget hconn α β q Q v).walk.length ≤
        (canonicalVertexTarget hconn α β q Q u).walk.length ∧
      roundColor (canonicalVertexTarget hconn α β q Q u).walk (k + 1) =
        tailSnd (canonicalVertexTarget hconn α β q Q v).walk k) := by
  rcases targetPrecedes_iff.mp hprec with ⟨hadj, hu_nnil, _, hsnd⟩
  rcases even_walk_cases (canonicalVertexTarget hconn α β q Q u).walk
      (even_length_canonicalVertexTarget (hconn := hconn) heven u) with
    hunil | ⟨m, a₂, c₁, c₂, t_u, huEq, htev⟩
  · exact (hu_nnil hunil).elim
  · obtain rfl : m = α v := by rw [huEq, LoopGraph.Walk.snd_cons] at hsnd; exact hsnd
    have hred_u : (LoopGraph.Walk.cons c₁ (.cons c₂ t_u)).IsReduced :=
      huEq ▸ (canonicalVertexTarget hconn α β q Q u).isReduced
    have hred_c₂ : (LoopGraph.Walk.cons c₂ t_u).IsReduced :=
      ((LoopGraph.Walk.isReduced_cons_cons_iff _ _ _).mp hred_u).2
    have hwalk : (canonicalVertexTarget hconn α β q Q v).walk =
        ((LoopGraph.Walk.cons c₂ t_u).append (.cons (mapSimpleAdj β hadj) .nil)).reduce := by
      have hw := canonicalVertexTarget_adj (hconn := hconn) hvalid hadj
      rw [hw, ReducedWalk.walk_mul, ReducedWalk.walk_mul, ReducedWalk.walk_mk,
        ReducedWalk.walk_mk, LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append, huEq,
        reduce_cons_cons_append_edge _ _ _ _ hred_u,
        Subsingleton.elim c₁ (H.adj_symm (mapSimpleAdj α hadj.symm)),
        LoopGraph.Walk.reduce_cons_cancel,
        LoopGraph.Walk.reduce_eq_self_of_isReduced (LoopGraph.Walk.isReduced_reduce _)]
    have hle1 := length_le_reduce_append_edge_add_one _ hred_c₂ (mapSimpleAdj β hadj)
    have hle2 := LoopGraph.Walk.length_reduce_le
      ((LoopGraph.Walk.cons c₂ t_u).append (.cons (mapSimpleAdj β hadj) .nil))
    rw [← hwalk] at hle1 hle2
    simp only [LoopGraph.Walk.length_cons, LoopGraph.Walk.length_append,
      LoopGraph.Walk.length_nil] at hle1 hle2
    refine ⟨by rw [huEq]; simp; omega, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [huEq, hwalk]; exact edge_law_fwd k c₁ c₂ t_u _ hred_u htev (huEq ▸ hk)
    · refine ⟨by rw [huEq]; simp; omega, ?_⟩
      rw [huEq, hwalk]; exact edge_law_bwd k c₁ c₂ t_u _ hred_u htev (hwalk ▸ hk)

private lemma nil_left_two_eq {nG nH : ℕ} {G : SimpleGraph (Fin nG)} {H : LoopGraph (Fin nH)}
    {hconn : G.Connected} {α β : toLoopHom G H} {q : Fin nG} {Q : ReducedWalk H (α q) (β q)}
    (hvalid : IsTopologicallyValid G H α β q Q) (heven : Even Q.walk.length) {u v : Fin nG}
    (hadj : G.Adj u v) (hu : (canonicalVertexTarget hconn α β q Q u).walk.Nil)
    (hv : ¬(canonicalVertexTarget hconn α β q Q v).walk.Nil) :
    (canonicalVertexTarget hconn α β q Q v).walk.length = 2 ∧
      tailSnd (canonicalVertexTarget hconn α β q Q v).walk 0 = α u := by
  rcases even_walk_cases (canonicalVertexTarget hconn α β q Q v).walk
      (even_length_canonicalVertexTarget (hconn := hconn) heven v) with
    hvnil | ⟨m, a₃, d₁, d₂, t_v, hvEq, _⟩
  · exact (hv hvnil).elim
  · obtain ⟨hsnd, ht_nil⟩ := canonicalVertexTarget_snd_of_nil_left hvalid hadj hu hvEq
    cases t_v with
    | cons _ _ => exact ht_nil.elim
    | nil =>
      rw [hvEq, LoopGraph.Walk.snd_cons] at hsnd
      exact ⟨by rw [hvEq]; rfl, by rw [hvEq]; exact hsnd⟩
end TailWalkAndEdgeLaws

section ScheduleAndCorrectness
private def lexLt {nG : ℕ} (rk : Fin nG → ℕ) (a b : ℕ × Fin nG) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (rk a.2 < rk b.2 ∨ (rk a.2 = rk b.2 ∧ a.2.1 < b.2.1)))

private lemma lexLt_trans {nG : ℕ} {rk : Fin nG → ℕ} {a b c : ℕ × Fin nG}
    (h₁ : lexLt rk a b) (h₂ : lexLt rk b c) : lexLt rk a c := by
  rcases h₁ with h1 | ⟨e1, h1' | ⟨er1, h1''⟩⟩ <;>
    rcases h₂ with h2 | ⟨e2, h2' | ⟨er2, h2''⟩⟩ <;> simp [lexLt] at * <;> omega

private lemma pairwise_flatMap {α β : Type*} {R : β → β → Prop} :
    ∀ (xs : List α) (f : α → List β), (∀ a ∈ xs, (f a).Pairwise R) →
      (∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length), i < j →
        ∀ b₁ ∈ f (xs[i]'hi), ∀ b₂ ∈ f (xs[j]'hj), R b₁ b₂) →
      (xs.flatMap f).Pairwise R
  | [], _, _, _ => .nil
  | x :: xs, f, hf, hcross => by
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hf x (by simp), pairwise_flatMap xs f (fun a ha ↦ hf a (by simp [ha]))
      (fun i j hi hj hij ↦ hcross (i + 1) (j + 1) (Nat.succ_lt_succ hi)
        (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)), fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    obtain ⟨y, hy, hb₂y⟩ := List.mem_flatMap.mp hb₂
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    exact hcross 0 (j + 1) (by simp) (Nat.succ_lt_succ hj) (Nat.succ_pos j) b₁ hb₁ b₂ hb₂y

private def charSchedEntry {nG : ℕ} (L : Fin nG → ℕ) (rk : Fin nG → ℕ) (k r : ℕ)
    (u : Fin nG) : List (ℕ × Fin nG) :=
  if rk u = r ∧ 2 * (k + 1) ≤ L u then [(k, u)] else []

private def charSched {nG : ℕ} (L : Fin nG → ℕ) (rk : Fin nG → ℕ) (K : ℕ) :
    List (ℕ × Fin nG) :=
  (List.range K).flatMap fun k ↦
    (List.range nG).flatMap fun r ↦
      (List.finRange nG).flatMap fun u ↦ charSchedEntry L rk k r u

private lemma mem_charSchedEntry_iff {nG : ℕ} (L : Fin nG → ℕ) (rk : Fin nG → ℕ)
    (k r : ℕ) (u : Fin nG) (p : ℕ × Fin nG) :
    p ∈ charSchedEntry L rk k r u ↔ p = (k, u) ∧ rk u = r ∧ 2 * (k + 1) ≤ L u := by
  dsimp only [charSchedEntry]; split_ifs with h <;> simp [h]

private lemma pairwise_charSched {nG : ℕ} (L : Fin nG → ℕ) (rk : Fin nG → ℕ) (K : ℕ) :
    (charSched L rk K).Pairwise (lexLt rk) := by
  refine pairwise_flatMap _ _ (fun k _ ↦ pairwise_flatMap _ _
    (fun r _ ↦ pairwise_flatMap _ _ (fun u _ ↦ ?_) fun i j hi hj hij b₁ hb₁ b₂ hb₂ ↦ ?_)
    fun i j hi hj hij b₁ hb₁ b₂ hb₂ ↦ ?_) fun i j hi hj hij b₁ hb₁ b₂ hb₂ ↦ ?_
  · dsimp only [charSchedEntry]; split_ifs <;> simp
  · obtain ⟨rfl, hr₁, _⟩ := (mem_charSchedEntry_iff _ _ _ _ _ _).mp hb₁
    obtain ⟨rfl, hr₂, _⟩ := (mem_charSchedEntry_iff _ _ _ _ _ _).mp hb₂
    dsimp only [lexLt]
    exact Or.inr ⟨rfl, Or.inr ⟨hr₁.trans hr₂.symm, by simpa using hij⟩⟩
  · obtain ⟨u₁, _, hb₁u⟩ := List.mem_flatMap.mp hb₁
    obtain ⟨u₂, _, hb₂u⟩ := List.mem_flatMap.mp hb₂
    obtain ⟨rfl, hr₁, _⟩ := (mem_charSchedEntry_iff _ _ _ _ _ _).mp hb₁u
    obtain ⟨rfl, hr₂, _⟩ := (mem_charSchedEntry_iff _ _ _ _ _ _).mp hb₂u
    rw [List.getElem_range] at hr₁ hr₂
    dsimp only [lexLt]
    exact Or.inr ⟨rfl, Or.inl (by omega)⟩
  · obtain ⟨r₁, _, hb₁r⟩ := List.mem_flatMap.mp hb₁
    obtain ⟨u₁, _, hb₁u⟩ := List.mem_flatMap.mp hb₁r
    obtain ⟨r₂, _, hb₂r⟩ := List.mem_flatMap.mp hb₂
    obtain ⟨u₂, _, hb₂u⟩ := List.mem_flatMap.mp hb₂r
    obtain ⟨rfl, _⟩ := (mem_charSchedEntry_iff _ _ _ _ _ _).mp hb₁u
    obtain ⟨rfl, _⟩ := (mem_charSchedEntry_iff _ _ _ _ _ _).mp hb₂u
    dsimp only [lexLt]; exact Or.inl (by simpa using hij)

private lemma mem_charSched_iff {nG : ℕ} (L : Fin nG → ℕ) (rk : Fin nG → ℕ) (K : ℕ)
    (hrk : ∀ u, rk u < nG) (hL : ∀ u j, 2 * (j + 1) ≤ L u → j < K) (j : ℕ) (w : Fin nG) :
    (j, w) ∈ charSched L rk K ↔ 2 * (j + 1) ≤ L w := by
  simp only [charSched, List.mem_flatMap, List.mem_range, List.mem_finRange, true_and,
    charSchedEntry]
  constructor
  · rintro ⟨k, _, r, _, u, h⟩
    split_ifs at h with hg
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact hg.2
    · cases h
  · intro hjw
    exact ⟨j, hL w j hjw, rk w, hrk w, w, by simp [hjw]⟩

private lemma flatMap_finRange_eq {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun u ↦ f u.1) = (List.range n).flatMap f := by
  have hfl : ∀ {γ : Type} (L : List γ) (g : γ → List α), L.flatMap g = (L.map g).flatten := by
    intro γ L g; induction L with | nil => rfl | cons a as ih => simp [ih]
  rw [hfl (List.finRange n), hfl (List.range n)]; congr 1
  exact List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp

private lemma flatMap_flatMap_eq {α β γ : Type*} (L : List α) (f : α → List β) (g : β → List γ) :
    (L.flatMap f).flatMap g = L.flatMap fun a ↦ (f a).flatMap g := by
  induction L with | nil => rfl | cons a as ih => simp [List.flatMap_cons, ih]

private lemma flatMap_congr_list {α β : Type*} {L : List α} {f g : α → List β}
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [h a (by simp), ih fun x hx ↦ h x (by simp [hx])]

private lemma append_eqRec_nil {W : Type*} {H : LoopGraph W} {a b c d : W} (h₁ : a = b)
    (h₂ : b = c) (w : H.Walk c d) :
    ((h₁ ▸ (.nil : H.Walk a a) : H.Walk a b).append (h₂.symm ▸ w : H.Walk b d)) =
      ((h₁.trans h₂).symm ▸ w : H.Walk a d) := by
  cases h₁; cases h₂; rfl

private lemma walkTail_congr_idx {W : Type*} {H : LoopGraph W} {a b : W} (w : H.Walk a b)
    {i j : ℕ} (hij : i = j) {s : W} (h₁ : s = (walkTail i w).1) (h₂ : s = (walkTail j w).1) :
    (h₁.symm ▸ (walkTail i w).2 : H.Walk s b) = (h₂.symm ▸ (walkTail j w).2 : H.Walk s b) := by
  subst hij; rfl

private lemma vertexWalk_cons_step_eq {V W : Type*} {G : SimpleGraph V} {H : LoopGraph W}
    {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ a b : V, G.Adj a b} {σ σ' : toLoopHom G H}
    (hstep : (homRecoloringGraph G H).Adj σ σ') {u : V} (hu : u = stepVertex hstep)
    {m a₀ c_new b_end : W} (hm : stepNeighborColor hmnp hconn hedge hstep = m)
    (hc : σ' u = c_new) (hσu : σ u = a₀) (e₁ : H.Adj a₀ m) (e₂ : H.Adj m c_new)
    {tl_u : H.Walk c_new b_end} {tl_σ : H.Walk (σ' u) b_end}
    (htl : tl_σ = hc.symm ▸ tl_u) :
    (stepWalk hmnp hconn hedge hstep u).append tl_σ =
      hσu.symm ▸ (.cons e₁ (.cons e₂ tl_u)) := by
  subst hu; subst hm; subst hc; subst hσu
  rw [stepWalk_of_eq, Subsingleton.elim (adj_stepNeighborColor_left hmnp hconn hedge hstep) e₁,
    Subsingleton.elim (adj_stepNeighborColor_right hmnp hconn hedge hstep) e₂]
  subst htl; rfl

private lemma sigma_walk_eqRec_eq_nil {W : Type*} {H : LoopGraph W} {a b : W}
    (h₁ : a = b) (p : Σ y : W, H.Walk y b) (hp : p = ⟨b, .nil⟩) (h₂ : a = p.1) :
    (h₁ ▸ (.nil : H.Walk a a) : H.Walk a b) = h₂.symm ▸ p.2 := by
  rcases p with ⟨y, p'⟩; cases hp; cases h₁; rfl

private lemma buildCharWalk_nil_aux {nG nH : ℕ} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph (Fin nH)} {hmnp : H.HasMonochromaticNeighborhood} {hconn : G.Connected}
    {hedge : ∃ a b : Fin nG, G.Adj a b} {σ β : toLoopHom G H} (hσβ : σ = β)
    (T : ∀ w, Σ y : Fin nH, H.Walk y (β w))
    (hT : ∀ w, T w = ⟨β w, .nil⟩) (hσ : ∀ w, σ w = (T w).1) :
    encodeReconfWalk (hσβ ▸ (.nil : (homRecoloringGraph G H).Walk σ σ) :
      (homRecoloringGraph G H).Walk σ β) = [] ∧
    ∀ w, vertexWalk hmnp hconn hedge (hσβ ▸ (.nil : (homRecoloringGraph G H).Walk σ σ) :
      (homRecoloringGraph G H).Walk σ β) w = (hσ w).symm ▸ (T w).2 := by
  refine ⟨by subst hσβ; exact encodeReconfWalk_nil _, fun w ↦ ?_⟩
  have hvw : vertexWalk hmnp hconn hedge (hσβ ▸ (.nil : (homRecoloringGraph G H).Walk σ σ) :
      (homRecoloringGraph G H).Walk σ β) w =
      (congrArg (fun f : toLoopHom G H ↦ f w) hσβ ▸ (.nil : H.Walk (σ w) (σ w)) :
        H.Walk (σ w) (β w)) := by
    subst hσβ; exact vertexWalk_nil σ w
  exact hvw.trans (sigma_walk_eqRec_eq_nil _ (T w) (hT w) (hσ w))

private noncomputable def buildCharWalk {nG nH : ℕ} {G : SimpleGraph (Fin nG)}
    {H : LoopGraph (Fin nH)} (hmnp : H.HasMonochromaticNeighborhood) (hconn : G.Connected)
    (hedge : ∃ a b : Fin nG, G.Adj a b) {α β : toLoopHom G H} {q : Fin nG}
    {Q : ReducedWalk H (α q) (β q)} (hvalid : IsTopologicallyValid G H α β q Q)
    (heven : Even Q.walk.length)
    (htight : ∀ (u : Fin nG) (C : G.Walk u u), IsTightClosedWalk G H α u C →
      ∀ v ∈ C.support, ∀ (W : G.Walk v q), ∃ h : β v = α v,
        Q = (ReducedWalk.ofWalk (mapWalk α W)).inv.mul (h ▸ ReducedWalk.ofWalk (mapWalk β W))) :
    ∀ (tl : List (ℕ × Fin nG)),
      tl.Pairwise (lexLt (targetRank hconn α β q Q)) →
      ∀ (σ : toLoopHom G H) (idx : Fin nG → ℕ),
      (hσ : ∀ w, σ w = roundColor (canonicalVertexTarget hconn α β q Q w).walk (idx w)) →
      (∀ w, 2 * idx w ≤ (canonicalVertexTarget hconn α β q Q w).walk.length) →
      (∀ j w, (j, w) ∈ tl ↔
        idx w ≤ j ∧ 2 * (j + 1) ≤ (canonicalVertexTarget hconn α β q Q w).walk.length) →
      (∀ p ∈ tl, ∀ j w, j < idx w →
        2 * (j + 1) ≤ (canonicalVertexTarget hconn α β q Q w).walk.length →
        lexLt (targetRank hconn α β q Q) (j, w) p) →
      { S : (homRecoloringGraph G H).Walk σ β //
        encodeReconfWalk S = tl.flatMap (fun p ↦ encodeReconfStepBits nG nH p.2.1
          (roundColor (canonicalVertexTarget hconn α β q Q p.2).walk (p.1 + 1)).1) ∧
        ∀ w, vertexWalk hmnp hconn hedge S w =
          (hσ w).symm ▸ (walkTail (idx w) (canonicalVertexTarget hconn α β q Q w).walk).2 }
  | [], _, σ, idx, hσ, hle, hmem, _ =>
    have hwt_all : ∀ w, walkTail (idx w) (canonicalVertexTarget hconn α β q Q w).walk =
        ⟨β w, .nil⟩ := fun w ↦ by
      have hnot : ¬2 * (idx w + 1) ≤ (canonicalVertexTarget hconn α β q Q w).walk.length :=
        fun h ↦ nomatch ((hmem (idx w) w).mpr ⟨le_rfl, h⟩)
      have hevw := even_length_canonicalVertexTarget (hconn := hconn) heven w
      have := Nat.even_iff.mp hevw
      exact walkTail_of_even_le (idx w) (canonicalVertexTarget hconn α β q Q w).walk hevw
        (by have := hle w; omega)
    have hσβ : σ = β := LoopGraph.Hom.ext fun w ↦ by
      rw [hσ w]; exact congrArg Sigma.fst (hwt_all w)
    ⟨hσβ ▸ (.nil : (homRecoloringGraph G H).Walk σ σ),
      buildCharWalk_nil_aux hσβ
        (fun w ↦ walkTail (idx w) (canonicalVertexTarget hconn α β q Q w).walk)
        hwt_all hσ⟩
  | (k, u) :: rest, hpw, σ, idx, hσ, hle, hmem, hlt_hd =>
    have hmem_ku := (hmem k u).mp (by simp)
    have hidx_u : idx u = k := by
      refine le_antisymm hmem_ku.1 (by_contra fun hlt ↦ ?_)
      push Not at hlt
      have hin := (hmem (idx u) u).mpr ⟨le_rfl, by omega⟩
      rcases List.mem_cons.mp hin with heq | hrest
      · exact (Nat.ne_of_lt hlt) (Prod.mk.inj heq).1
      · have hbad := (List.pairwise_cons.mp hpw).1 (idx u, u) hrest
        dsimp only [lexLt] at hbad; rcases hbad with h1 | ⟨_, _⟩ <;> omega
    have h2k : 2 * (k + 1) ≤ (canonicalVertexTarget hconn α β q Q u).walk.length := hmem_ku.2
    have hStepData := walkTail_step_append k (canonicalVertexTarget hconn α β q Q u).walk h2k
    let e₁ := Classical.choose hStepData
    let e₂ := Classical.choose (Classical.choose_spec hStepData)
    have hspec_st := Classical.choose_spec (Classical.choose_spec hStepData)
    let m : Fin nH := tailSnd (canonicalVertexTarget hconn α β q Q u).walk k
    let c_new : Fin nH := roundColor (canonicalVertexTarget hconn α β q Q u).walk (k + 1)
    have hσ_u_eq : σ u = roundColor (canonicalVertexTarget hconn α β q Q u).walk k :=
      (hσ u).trans (by rw [hidx_u])
    have hσ_nb : ∀ v : Fin nG, G.Adj u v → σ v = m := fun v hadj ↦ by
      rw [hσ v]
      by_cases hv_nil : (canonicalVertexTarget hconn α β q Q v).walk.Nil
      · have hv_len : (canonicalVertexTarget hconn α β q Q v).walk.length = 0 :=
          length_eq_zero_of_nil hv_nil
        have hidx_v0 : idx v = 0 := by have := hle v; omega
        have hu_nnil : ¬(canonicalVertexTarget hconn α β q Q u).walk.Nil :=
          not_nil_of_two_mul_succ_le h2k
        obtain ⟨hlu2, hsnd⟩ := nil_left_two_eq hvalid heven hadj.symm hv_nil hu_nnil
        have hk0 : k = 0 := by omega
        subst hk0; rw [hidx_v0]; exact hsnd.symm
      · have hu_nnil : ¬(canonicalVertexTarget hconn α β q Q u).walk.Nil :=
          not_nil_of_two_mul_succ_le h2k
        by_cases hprec : TargetPrecedes hconn α β q Q u v
        · obtain ⟨hl_uv, hfwd, _⟩ := walk_targetPrecedes_bounds hvalid heven hprec
          have h2kv : 2 * k ≤ (canonicalVertexTarget hconn α β q Q v).walk.length := by omega
          have hlt_rk : targetRank hconn α β q Q u < targetRank hconn α β q Q v :=
            targetRank_lt_of_targetPrecedes hvalid heven htight hprec
          have hidx_v : idx v = k := by
            refine le_antisymm ?_ ?_
            · by_contra hgt; push Not at hgt
              have hbad := hlt_hd (k, u) (by simp) k v hgt (by have := hle v; omega)
              dsimp only [lexLt] at hbad
              rcases hbad with h1 | ⟨_, h2 | ⟨h3, _⟩⟩ <;> omega
            · by_contra hlt; push Not at hlt
              have hin := (hmem (idx v) v).mpr ⟨le_rfl, by omega⟩
              rcases List.mem_cons.mp hin with heq | hrest
              · exact (Nat.ne_of_lt hlt) (Prod.mk.inj heq).1
              · have hbad := (List.pairwise_cons.mp hpw).1 (idx v, v) hrest
                dsimp only [lexLt] at hbad; rcases hbad with h1 | ⟨_, _⟩ <;> omega
          rw [hidx_v]; exact hfwd k h2k
        · have hprec_vu : TargetPrecedes hconn α β q Q v u :=
            (targetPrecedes_iff_not_symm hvalid heven hadj.symm hv_nil hu_nnil).mpr hprec
          obtain ⟨_, _, hbwd⟩ := walk_targetPrecedes_bounds hvalid heven hprec_vu
          obtain ⟨hlu_le_v, hbwd_k⟩ := hbwd k h2k
          have h2kv1 : 2 * (k + 1) ≤ (canonicalVertexTarget hconn α β q Q v).walk.length :=
            h2k.trans hlu_le_v
          have hlt_rk : targetRank hconn α β q Q v < targetRank hconn α β q Q u :=
            targetRank_lt_of_targetPrecedes hvalid heven htight hprec_vu
          have hidx_v : idx v = k + 1 := by
            refine le_antisymm ?_ ?_
            · by_contra hgt; push Not at hgt
              have hbad := hlt_hd (k, u) (by simp) (k + 1) v hgt (by have := hle v; omega)
              dsimp only [lexLt] at hbad; rcases hbad with h1 | ⟨_, _⟩ <;> omega
            · by_contra hlt; push Not at hlt
              have hin := (hmem (idx v) v).mpr ⟨le_rfl, by omega⟩
              rcases List.mem_cons.mp hin with heq | hrest
              · exact G.ne_of_adj hadj (Prod.mk.inj heq).2.symm
              · have hbad := (List.pairwise_cons.mp hpw).1 (idx v, v) hrest
                dsimp only [lexLt] at hbad
                rcases hbad with h1 | ⟨_, h2 | ⟨h3, _⟩⟩ <;> omega
          rw [hidx_v]; dsimp only [m]; exact hbwd_k
    have hadj_rec : ∀ v : Fin nG, G.Adj u v → H.Adj c_new (σ v) := fun v hadj ↦
      hσ_nb v hadj ▸ H.adj_symm e₂
    let σ' : toLoopHom G H := recolorAt σ u c_new hadj_rec
    have hne : σ u ≠ c_new :=
      hσ_u_eq.symm ▸ hspec_st.1 (canonicalVertexTarget hconn α β q Q u).isReduced
    have hstep : (homRecoloringGraph G H).Adj σ σ' :=
      homRecoloringGraph_adj_recolorAt σ u c_new hadj_rec hne
    let idx' : Fin nG → ℕ := Function.update idx u (k + 1)
    have hσ' : ∀ w, σ' w = roundColor (canonicalVertexTarget hconn α β q Q w).walk (idx' w) :=
      fun w ↦ by
        by_cases hw : w = u
        · subst hw; simp [σ', idx', c_new]
        · rw [recolorAt_apply_ne _ _ _ hw]; dsimp only [idx']; rw [Function.update_of_ne hw]
          exact hσ w
    have hle' : ∀ w, 2 * idx' w ≤ (canonicalVertexTarget hconn α β q Q w).walk.length := fun w ↦ by
      by_cases hw : w = u
      · subst hw; simp [idx', h2k]
      · dsimp only [idx']; rw [Function.update_of_ne hw]; exact hle w
    have hmem' : ∀ j w, (j, w) ∈ rest ↔
        idx' w ≤ j ∧ 2 * (j + 1) ≤ (canonicalVertexTarget hconn α β q Q w).walk.length :=
      fun j w ↦ by
        constructor
        · intro hjw
          have hm0 := (hmem j w).mp (by simp [hjw])
          refine ⟨?_, hm0.2⟩
          have hlex := (List.pairwise_cons.mp hpw).1 (j, w) hjw
          dsimp only [lexLt] at hlex
          by_cases hw : w = u
          · subst hw; simp only [idx', Function.update_self]
            rcases hlex with h1 | ⟨_, h2 | ⟨_, h3⟩⟩ <;> omega
          · dsimp only [idx']; rw [Function.update_of_ne hw]; exact hm0.1
        · rintro ⟨hj_idx, hj_len⟩
          have hne_ku : (j, w) ≠ (k, u) := fun heq ↦ by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            simp [idx'] at hj_idx
          have hm0 :
              idx w ≤ j ∧ 2 * (j + 1) ≤ (canonicalVertexTarget hconn α β q Q w).walk.length := by
            refine ⟨le_trans ?_ hj_idx, hj_len⟩
            by_cases hw : w = u
            · subst hw; simp [idx', hidx_u]
            · dsimp only [idx']; rw [Function.update_of_ne hw]
          exact ((List.mem_cons).mp ((hmem j w).mpr hm0)).resolve_left hne_ku
    have hlt_hd' : ∀ p ∈ rest, ∀ j w, j < idx' w →
        2 * (j + 1) ≤ (canonicalVertexTarget hconn α β q Q w).walk.length →
        lexLt (targetRank hconn α β q Q) (j, w) p := fun p hp j w hj_lt hj_len ↦ by
      have hkp : lexLt (targetRank hconn α β q Q) (k, u) p := (List.pairwise_cons.mp hpw).1 p hp
      by_cases hju : j = k ∧ w = u
      · rcases hju with ⟨rfl, rfl⟩; exact hkp
      · have hj_idx : j < idx w := by
          by_cases hw : w = u
          · subst hw; simp [idx'] at hj_lt; rw [hidx_u]; omega
          · dsimp only [idx'] at hj_lt; rw [Function.update_of_ne hw] at hj_lt; exact hj_lt
        exact lexLt_trans (hlt_hd (k, u) (by simp) j w hj_idx hj_len) hkp
    let recWalk := buildCharWalk hmnp hconn hedge hvalid heven htight rest
      (List.pairwise_cons.mp hpw).2 σ' idx' hσ' hle' hmem' hlt_hd'
    have hu_step : u = stepVertex hstep :=
      (stepVertex_eq hstep (by simpa [σ', recolorAt_apply_self] using hne)).symm
    have hm_step : stepNeighborColor hmnp hconn hedge hstep = m := by
      obtain ⟨w₀, _, hw₀_adj⟩ := SimpleGraph.Connected.exists_adj_ne hconn hedge u
      exact (stepNeighborColor_eq hmnp hconn hedge hstep (hu_step ▸ hw₀_adj)).symm.trans
        (hσ_nb w₀ hw₀_adj)
    have hσ'u : σ' u = c_new := recolorAt_apply_self σ u c_new hadj_rec
    ⟨.cons hstep recWalk.1,
      by rw [encodeReconfWalk_cons, ← hu_step, hσ'u, List.flatMap_cons, recWalk.2.1],
      fun w ↦ by
        rw [vertexWalk_cons, recWalk.2.2 w]
        by_cases hw : w = u
        · subst hw
          have hstep_w := vertexWalk_cons_step_eq hstep hu_step hm_step hσ'u hσ_u_eq e₁ e₂
            (walkTail_congr_idx (canonicalVertexTarget hconn α β q Q w).walk
              (by simp [idx'] : idx' w = k + 1) (hσ' w) hσ'u)
          have hwt_step := hspec_st.2
          simp only [LoopGraph.Walk.cons_append, LoopGraph.Walk.nil_append] at hwt_step
          rw [hstep_w, ← hwt_step]
          exact walkTail_congr_idx (canonicalVertexTarget hconn α β q Q w).walk
            hidx_u.symm hσ_u_eq (hσ w)
        · have hw_col : σ w = σ' w := (recolorAt_apply_ne σ c_new hadj_rec hw).symm
          have hidx_eq : idx' w = idx w := by simp [idx', hw]
          have h_rhs : σ w =
              (walkTail (idx' w) (canonicalVertexTarget hconn α β q Q w).walk).1 :=
            hw_col.trans (hσ' w)
          rw [stepWalk_of_ne hmnp hconn hedge hstep hw_col, append_eqRec_nil hw_col (hσ' w)]
          exact walkTail_congr_idx (canonicalVertexTarget hconn α β q Q w).walk
            hidx_eq h_rhs (hσ w)⟩

/-- **Full correctness of `charReconfAlg` (Theorem 6.1 Part 2)**: given valid uniform
`(H, G, α, β, q, Q)`, `charReconfAlg x` outputs `encodeReconfWalk S` for a reconfiguration walk `S`
from `α` to `β` realizing `Q` with every vertex walk `vertexWalk ... S v` reduced and total length
`2 * S.length = ∑ v, (S_v).length`. -/
theorem charReconfAlg_spec (x : CharReconfInput)
    (hq : x.root < x.inst.graph.1) (hconn : x.inst.graph.2.Connected)
    (hedge : ∃ a b : Fin x.inst.graph.1, x.inst.graph.2.Adj a b)
    (hmnp : x.inst.target.2.HasMonochromaticNeighborhood)
    (hα : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.alpha)
    (hβ : IsHomColoring x.inst.graph.2 x.inst.target.2 x.inst.beta)
    (Q : ReducedWalk x.inst.target.2 (hα.toLoopHom ⟨x.root, hq⟩) (hβ.toLoopHom ⟨x.root, hq⟩))
    (hxw : x.walkBits = encodeHWalk Q.walk)
    (hvalid : IsTopologicallyValid x.inst.graph.2 x.inst.target.2 hα.toLoopHom hβ.toLoopHom
      ⟨x.root, hq⟩ Q)
    (heven : Even Q.walk.length)
    (htight : ∀ (u : Fin x.inst.graph.1) (C : x.inst.graph.2.Walk u u),
      IsTightClosedWalk x.inst.graph.2 x.inst.target.2 hα.toLoopHom u C →
      ∀ v ∈ C.support, ∀ (W : x.inst.graph.2.Walk v ⟨x.root, hq⟩),
        ∃ h : hβ.toLoopHom v = hα.toLoopHom v,
          Q = (ReducedWalk.ofWalk (mapWalk hα.toLoopHom W)).inv.mul
            (h ▸ ReducedWalk.ofWalk (mapWalk hβ.toLoopHom W))) :
    ∃ S : (homRecoloringGraph x.inst.graph.2 x.inst.target.2).Walk hα.toLoopHom hβ.toLoopHom,
      charReconfAlg x = encodeReconfWalk S ∧
      vertexWalk hmnp hconn hedge S ⟨x.root, hq⟩ = Q.walk ∧
      (∀ v : Fin x.inst.graph.1, (vertexWalk hmnp hconn hedge S v).IsReduced) ∧
      2 * S.length = ∑ v : Fin x.inst.graph.1,
        (canonicalVertexTarget hconn hα.toLoopHom hβ.toLoopHom ⟨x.root, hq⟩ Q v).walk.length := by
  let q : Fin x.inst.graph.1 := ⟨x.root, hq⟩
  let S_tar := canonicalVertexTarget hconn hα.toLoopHom hβ.toLoopHom q Q
  let L : Fin x.inst.graph.1 → ℕ := fun u ↦ (S_tar u).walk.length
  let rk : Fin x.inst.graph.1 → ℕ := targetRank hconn hα.toLoopHom hβ.toLoopHom q Q
  let K : ℕ := varRoundBound x
  have hK_eq : K = Q.walk.length + 1 + 2 * x.inst.graph.1 := by
    dsimp only [K, varRoundBound]
    rw [hxw, length_encodeHWalk, Nat.mul_div_cancel _ (Nat.succ_pos x.inst.target.1)]
  have hrk_lt : ∀ u, rk u < x.inst.graph.1 :=
    targetRank_lt_nG hq hconn hα hβ Q hvalid heven htight
  have hL_lt : ∀ u j, 2 * (j + 1) ≤ L u → j < K := fun u j hj ↦ by
    have hlt := (varVertexTargetBits_encodeHWalk x hq hconn hα hβ Q hxw hvalid u).2
    dsimp only [L, S_tar, q] at hj
    omega
  let sched := charSched L rk K
  have hres := buildCharWalk hmnp hconn hedge hvalid heven htight sched (pairwise_charSched L rk K)
    hα.toLoopHom (fun _ ↦ 0) (fun _ ↦ rfl)
    (fun _ ↦ Nat.zero_le _)
    (fun j w ↦ (mem_charSched_iff L rk K hrk_lt hL_lt j w).trans (by
      dsimp only [L, S_tar, q]; simp))
    (fun _ _ _ _ h ↦ by omega)
  let S := hres.1
  have halg : charReconfAlg x = encodeReconfWalk S := by
    rw [hres.2.1]; dsimp only [charReconfAlg, sched, charSched, K]
    simp only [flatMap_flatMap_eq]
    refine flatMap_congr_list fun k _ ↦ flatMap_congr_list fun r _ ↦ ?_
    rw [← flatMap_finRange_eq]
    refine flatMap_congr_list fun u _ ↦ ?_
    have hrk_u : varRank x u.1 = rk u := varRank_eq_targetRank x hq hconn hα hβ Q hxw hvalid u
    have hvt := (varVertexTargetBits_encodeHWalk x hq hconn hα hβ Q hxw hvalid u).1
    have hlen_u : hWalkLenBits x.inst.target.1 (varVertexTargetBits x u.1) = L u := by
      dsimp only [L, S_tar, q]; rw [hvt, hWalkLenBits_encodeHWalk]
    dsimp only [charReconfStepBits, charSchedEntry]
    rw [hrk_u, hlen_u]
    by_cases hcond : rk u = r ∧ 2 * (k + 1) ≤ L u
    · have hbt : (decide (rk u = r) && decide (2 * (k + 1) ≤ L u)) = true := by
        simp [hcond.1, hcond.2]
      rw [ite_eq_left hbt, ite_eq_left hcond, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hk_len : 2 * (k + 1) ≤ (canonicalVertexTarget hconn hα.toLoopHom hβ.toLoopHom
          ⟨x.root, hq⟩ Q u).walk.length := by
        dsimp only [L, S_tar, q] at hcond; exact hcond.2
      rw [encodeReconfStepBits_def, hvt, hWalkChunk_encodeHWalk _ hk_len,
        ← roundColor_eq_support (k + 1) _ hk_len, ← encodeOneHotVertex_eq]
    · have hbf : (decide (rk u = r) && decide (2 * (k + 1) ≤ L u)) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hcond ht
      simp [hbf, hcond]
  have hvw_eq : ∀ v, vertexWalk hmnp hconn hedge S v = (S_tar v).walk := hres.2.2
  refine ⟨S, halg, ?_, fun v ↦ ?_, ?_⟩
  · rw [hvw_eq q]; exact congrArg ReducedWalk.walk (canonicalVertexTarget_self hconn _ _ q Q)
  · rw [hvw_eq v]; exact (S_tar v).isReduced
  · rw [two_mul_length_eq_sum_length_vertexWalk (hmnp := hmnp) (hconn := hconn) (hedge := hedge)]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hvw_eq v]
end ScheduleAndCorrectness

end Papers.arxiv_1408_2812
end
