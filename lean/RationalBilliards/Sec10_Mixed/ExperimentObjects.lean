/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.Assembly
import RationalBilliards.Sec10_Mixed.PythagorasAndDisplacement
import RationalBilliards.Sec10_Mixed.ForecastTests
import RationalBilliards.Sec09_Counting.CountsMixedRelative
import RationalBilliards.Sec08_Matching.ExperimentCore

/-!
# The objects of the mixed experiment

The objects proper to the mixed experiment besides those of the discrete one (Section 10.2, "The
matching rule"; `MixedObjects`), and two facts on analytic sets: inner approximation by compact
sets (`Analytic.exists_compact_ge`) and universal measurability
(`Analytic.nullMeasurableSet_of_analyticSet`).
-/

open MeasureTheory ProbabilityTheory Set Filter Metric Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace StratumMixed

open ExperimentCore DiscreteAssembly DiscreteLoss MixedAssembly MixedRelCounts

/-! ## The constants and the objects -/

/-- the constants of the discrete skeleton underlying a mixed experiment: only the dimension `d`
of the second-row space is used by `Skeleton` (the bin side `ρ_b = 1` here is a placeholder;
the bin side of the mixed experiment is `MixedObjects.ρb`) -/
@[reducible] noncomputable def _root_.RationalBilliards.MixedAssembly.MixedConstants.dc
    (K : MixedConstants) : DiscreteConstants where
  d := K.d
  m := K.m
  B := K.B
  q := K.q
  ρb := 1
  a₀ := K.a₀
  C := K.C
  C₀ := K.C₀
  KJ := K.KJ
  Crest := K.Crest
  Cinc := K.Cinc
  Cgap := K.Cgap
  hB := K.hB
  hρb := one_pos
  ha₀ := K.ha₀
  ha₀' := K.ha₀'
  hC := K.hC
  hC₀ := K.hC₀
  hKJ := K.hKJ
  hCrest := mul_nonneg K.hCcell (by positivity)
  hCinc := K.hCinc

/-- **The objects proper to the mixed experiment** (Section 10.2, "The matching rule"), on top of
the objects of the discrete experiment (`Skeleton`, Definition 9.1).  All fields are (D):
* `alpha` — "write the flat transport of `v̂_Y` as `α p̂` modulo `Ê_ℓ`" (Section 10.1);
* `msgBin`, `hmsgBin` — "Record the sign and unit logarithmic bin of `α`";
* `ρb`, `hρb` — "For `ℓ > 0` take `ρ_b = ε_h`"; "For `ℓ = 0` use `ρ_b = 1`" (Section 10.5);
* `binned`, `rowBin`, `hrowBin`, `hcurBin` — "For `ℓ > 0` include a full second-row bin of side
  `ε_h` in the kernel and in the count.  For `ℓ = 0` use no such bin in the kernel": the message
  of a retained visit records the bin of its second row (`hcurBin`), and the outcome records the
  bin of the next row `e^h A y` ("Their next rows lie in the ball of radius `a₀ ρ_b` about
  `e^h A z`", proof of Lemma 9.4). -/
structure MixedObjects {K : MixedConstants} {p₀ : ℝ} (S : Skeleton K.dc p₀) (h : ℕ) where
  alpha : ℕ → S.X → ℝ
  msgBin : S.Msg → ℤ × Bool
  hmsgBin : ∀ N j, ∀ ω ∈ S.Ret N j, msgBin (S.msg N j ω) = sgnBin (alpha j ω)
  ρb : ℝ
  hρb : 0 < ρb
  binned : Bool
  rowBin : S.Msg → (Fin K.d → ℤ)
  hrowBin : ∀ N j, ∀ ω ∈ S.Ret N j ∩ S.Ret N (j + h), rowBin (S.msgOf (S.out N j (j + h) ω)) =
    rowBinOf binned ρb ((Real.exp h • S.A (S.out N j (j + h) ω)) *ᵥ S.y N j ω)
  hcurBin : binned = true → ∀ N j, ∀ ω ∈ S.Ret N j, rowBin (S.msg N j ω) = bin ρb (S.y N j ω)

/-! ## The chart grid of the mixed case -/

/-- **The chart grid of the mixed case**: the flat geometry of the counting argument of Section
10.5 (with Section 9.3).  Every field is a fact of flat geometry on the fixed compact patches (G),
a part of the coding of the messages (D, Definition 9.1 and "The matching rule"), or a step of the
paper. The conclusions of numbered statements enter the derived fields as separate, labelled
hypotheses. -/
structure MixedGrid {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}
    (Mo : MixedObjects S h) where
  /-- (G) "Matrix composition fixes the last return matrix" (tex 4012) -/
  hret_out : ∀ N j j', ∀ ω ∈ S.Ret N j ∩ S.Ret N j',
    S.retMat j' ω = S.retMat j ω * S.mat (S.out N j j' ω)
  /-- (tex 4452–4459, derived in the paper from the pairing with `F/G`) "Since `A` fixes `z₀` and
  carries the actual mixed vector to its next representative modulo `Ê_{ℓ,1}`, we have
  `A p̂ ≡ (α₁/α) p̂₁`, `e^{-h} ≪ |α₁/α| ≪ e^h`.  For the inequalities, take the absolute quotient
  by `E_ℓ` at the two ends, and use bounded frames and both compact norm bounds" (tex 4452–4459);
  `α` is finite and nonzero on the retained visits -/
  hratio : ∀ N j, ∀ ω ∈ S.Ret N j ∩ S.Ret N (j + h), Mo.alpha j ω ≠ 0 ∧
    |Mo.alpha (j + h) ω| ≤ K.Cα * Real.exp h * |Mo.alpha j ω| ∧
    |Mo.alpha j ω| ≤ K.Cα * Real.exp h * |Mo.alpha (j + h) ω|
  /-- (D) keys of a message: coarse patches, sign and bin of `α`, second-row bin -/
  α : Type
  [dα : DecidableEq α]
  key : S.Msg → α
  /-- (D) the two meshes of the matching rule: "the plane `D̄` at mesh comparable to `cd|α|`
  fixed by this bin, and the `Q'` graph at mesh `c_r d`" (tex 4174–4175); smooth coordinates
  `z₁` of `D̄`, `z₂` of the `Q'` graph, mesh sides `r`, `t` fixed by the key -/
  n₁ : ℕ
  n₂ : ℕ
  z₁ : S.Msg → Fin n₁ → ℝ
  z₂ : S.Msg → Fin n₂ → ℝ
  r : α → ℝ
  t : α → ℝ
  hr : ∀ k, 0 < r k
  ht : ∀ k, 0 < t k
  /-- (D) Definition 9.1(e): an outcome is "the ordered pair of the exact intervening flat
  matrix and the next message" -/
  hout_code : ∀ o o', S.A o = S.A o' → S.msgOf o = S.msgOf o' → o = o'
  /-- (D) a message is its key and the two cells of its coordinates -/
  hmsg_code : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z₁ μ) = bin (r (key μ')) (z₁ μ') →
    bin (t (key μ)) (z₂ μ) = bin (t (key μ')) (z₂ μ') → μ = μ'
  /-- (tex 4168, 4474) at a fixed matrix, next row bin and next sign and bin of `α`, the keys range
  over the coarse patches only ("Compactness gives a finite family", tex 4168) -/
  Cp : ℝ
  hkey_cell : ∀ N j (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + h)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, (S.A (S.out N j (j + h) ω), Mo.rowBin (S.msgOf (S.out N j (j + h) ω))) =
      (S.A (S.out N j (j + h) ω'), Mo.rowBin (S.msgOf (S.out N j (j + h) ω')))) →
    (∀ ω ∈ T, ∀ ω' ∈ T, Mo.msgBin (S.msgOf (S.out N j (j + h) ω)) =
      Mo.msgBin (S.msgOf (S.out N j (j + h) ω'))) →
    ((T.image fun ω => key (S.msgOf (S.out N j (j + h) ω))).card : ℝ) ≤ Cp
  /-- (D) the cell coding of the messages used for gaps ("Gaps and parameters", Section 9.3):
  smooth coordinates `zG` of the next planes and the mesh `rG` fixed by the key -/
  n : ℕ
  zG : S.Msg → Fin n → ℝ
  rG : α → ℝ
  hrG : ∀ k, 0 < rG k
  hmsg_codeG : ∀ μ μ', key μ = key μ' → bin (rG (key μ)) (zG μ) = bin (rG (key μ')) (zG μ') →
    μ = μ'
  /-- (G) chart norms: "On the compact patches `‖e^{-h}A_i‖ + ‖L_i^{-1}‖ ≤ C`" (tex 3721–3723),
  with `l ≥ h` in place of `h` for gaps -/
  hinv : ∀ N j l ω, h ≤ l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) → ∀ v : Fin K.d → ℝ,
    nsq v ≤ K.C ^ 2 * nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ v)
  /-- (G) "`‖L_i‖ ≤ Ce^{2h}`" (tex 3723) -/
  hup : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ v : Fin K.d → ℝ,
    nsq ((Real.exp h • S.A (S.out N j (j + h) ω)) *ᵥ v) ≤ (K.C * Real.exp (2 * h)) ^ 2 * nsq v
  /-- (G) "`J ≤ (Ce^l)^{dim V}`" (tex 3925) -/
  Cj : ℝ
  hCj : 0 < Cj
  hjac : ∀ N j l ω, h < l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    Real.sqrt (gramDet (Real.exp l • S.A (S.out N j (j + l) ω))) ≤ (Cj * Real.exp (2 * l)) ^ K.d
  /-- (G) "All current rows are in this ball, up to a compact factor" (tex 3922): candidates with
  one message have second rows within `C₀ ρ_b` -/
  hrad : ∀ N j ω ω', ω ∈ S.Ret N j → ω' ∈ S.Ret N j → S.msg N j ω = S.msg N j ω' →
    nsq (S.y N j ω - S.y N j ω') ≤ (K.C₀ * Mo.ρb) ^ 2
  /-- (G) Convention 7.1, as used in Lemma 9.4 (tex 3767–3769) -/
  hcont : ∀ N j l ω ω', h ≤ l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    ω' ∈ S.Ret N j ∩ S.Ret N (j + l) → S.msg N j ω = S.msg N j ω' → ∀ x : Fin K.d → ℝ,
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ (x - S.y N j ω)) ≤ (K.a₀ * Mo.ρb) ^ 2 →
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ (x - S.y N j ω')) ≤ (K.a₀ * Mo.ρb) ^ 2 →
    Real.exp l • S.A (S.out N j (j + l) ω) = Real.exp l • S.A (S.out N j (j + l) ω')
  /-- (tex 4452–4459, 4474) "There are `O(1+h)` choices of sign and logarithmic bin" (tex 4474),
  with `l` in place of `h`, **for one current message** and one pair of matrix and next row bin
  ("Fix the two patches, the current message and one partner label", tex 4419; Section 9.3: "For
  each matrix and next patch there are `O(1+l)` scale indices").  The common current message fixes
  the current sign and bin of `α`; the next bin then differs from it by `log|α₁/α| = O(l)`
  (`hratio` with `l` in place of `h`).  Without it the sources of one matrix range over all current
  bins, whose number is not bounded in `j`. -/
  Ckl : ℝ
  hkey_gap : ∀ N j l (T : Finset S.X), h < l → (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω') ∧
      bin Mo.ρb ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ S.y N j ω) =
        bin Mo.ρb ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ S.y N j ω')) →
    ((T.image fun ω => key (S.msgOf (S.out N j (j + l) ω))).card : ℝ) ≤ Ckl * (1 + l)
  /-- (tex 3933–3937, 4452–4475) "the projected planes have diameter at most `O(e^{4l})` in units
  of their new mesh", for one current message and one pair of matrix and next row bin.  The sources
  of `T` can have different ergodic labels: the coordinates `zG` must be label-free (the plane `D̃`
  in a chart of `V`, or of `V/Q'` in frames fixed by the coarse patches of the message) -/
  Rg : ℝ
  hRg : 0 ≤ Rg
  hnear_gap : ∀ N j l (T : Finset S.X), h < l → (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω') ∧
      bin Mo.ρb ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ S.y N j ω) =
        bin Mo.ρb ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ S.y N j ω')) →
    ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ T, key (S.msgOf (S.out N j (j + l) ω)) = k →
      ∀ i, |zG (S.msgOf (S.out N j (j + l) ω)) i - ctr i| ≤ Rg * Real.exp (4 * l) * rG k
  /-- (D) keys and terminal-row coordinates of an initialization ("send the initial cells
  outright", tex 3943) -/
  β : Type
  [dβ : DecidableEq β]
  nI : ℕ
  keyI : S.O → β
  zt : S.O → Fin nI → ℝ
  cr : ℝ
  hcr : 0 < cr
  /-- (D + G, Convention 7.1) "subdivide the two terminal rows at scale `O(e^{-2l})` to specify the
first matrix by continuation" (tex 3943–3945), **for the initial outcomes of the visit `l`**. -/
  hinit_code : ∀ (N l : ℕ) (ω ω' : S.X), ω ∈ S.Ret N l → ω' ∈ S.Ret N l →
    keyI (S.init N l ω) = keyI (S.init N l ω') →
    bin (cr * Real.exp (-(2 * l))) (zt (S.init N l ω)) =
      bin (cr * Real.exp (-(2 * l))) (zt (S.init N l ω')) → S.init N l ω = S.init N l ω'
  /-- (tex 3943–3947) "This costs the same linear rate, plus a fixed parameter cost once.  The
  plane depths are `O(l+1)` on the compact bounds" (tex 3943–3947) -/
  Cst : ℝ
  Bk : ℝ
  hkeyI : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
    ((T.image fun ω => keyI (S.init N l ω)).card : ℝ) ≤ Cst * (1 + l) * Real.exp (Bk * l)
  /-- (G) the terminal rows lie in a fixed compact box (tex 2848) -/
  ctrI : Fin nI → ℝ
  Rt : ℝ
  hRt : 0 ≤ Rt
  hbox : ∀ N l, ∀ ω ∈ S.Ret N l, ∀ i, |zt (S.init N l ω) i - ctrI i| ≤ Rt

attribute [instance] MixedGrid.dα MixedGrid.dβ

namespace MixedGrid

variable {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ} {Mo : MixedObjects S h}
  (G : MixedGrid Mo)

/-- **The field `hgapc`** (Section 10.5: "use the gap estimate of Section 9.3"):
`gap_count_pairs` fed by the grid.  `hB`, `hq`, `hCgap` (D, order of choices). -/
theorem hgapc (hB : 4 * G.n + 2 * K.d ≤ K.B) (hq : 1 ≤ K.q)
    (hCgap : G.Ckl * (2 * G.Rg + 2) ^ G.n *
      (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * G.Cj ^ K.d) ≤ K.Cgap) :
    ∀ N ζ j l m, h < l →
    {o | ∃ ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + l), S.msg N j ω = m ∧
      S.out N j (j + l) ω = o}.encard ≤
      ENNReal.ofReal (K.Cgap * (1 + l) ^ K.q * Real.exp (K.B * l)) := by
  classical
  intro N ζ j l m hl
  have hW : ∀ ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + l), ω ∈ S.Ret N j ∩ S.Ret N (j + l) :=
    fun ω hω => ⟨hω.1.2, hω.2⟩
  have hset : {o | ∃ ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + l), S.msg N j ω = m ∧
      S.out N j (j + l) ω = o} = {o | ∃ ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + l),
      S.msg N j ω = m ∧ S.out N j (j + l) ω = o} := rfl
  refine (gap_count_pairs (S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + l)) (S.msg N j) m
    (S.out N j (j + l)) S.A (S.y N j) S.msgOf G.key G.zG G.rG G.hrG l Mo.hρb K.ha₀ K.ha₀' K.hC
    K.hC₀ G.hCj G.hRg hB hq G.hout_code G.hmsg_codeG
    (fun T hT hA => G.hkey_gap N j l T hl (fun ω hω => hW ω (hT ω hω).1)
      (fun ω hω ω' hω' => by rw [(hT ω hω).2, (hT ω' hω').2]) hA)
    (fun T hT hA => G.hnear_gap N j l T hl (fun ω hω => hW ω (hT ω hω).1)
      (fun ω hω ω' hω' => by rw [(hT ω hω).2, (hT ω' hω').2]) hA)
    (fun T hT => ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
  · rcases T.eq_empty_or_nonempty with h0 | ⟨ω₀, hω₀⟩
    · exact ⟨0, by simp [h0]⟩
    refine ⟨S.y N j ω₀, fun ω hω v => G.hinv N j l ω hl.le (hW ω (hT ω hω).1) v,
      fun ω hω => G.hrad N j ω ω₀ (hW ω (hT ω hω).1).1 (hW ω₀ (hT ω₀ hω₀).1).1
        (by rw [(hT ω hω).2, (hT ω₀ hω₀).2]),
      fun ω hω => G.hjac N j l ω hl (hW ω (hT ω hω).1), ?_⟩
    intro ω hω ω' hω' w h1 h2
    exact G.hcont N j l ω ω' hl.le (hW ω (hT ω hω).1) (hW ω' (hT ω' hω').1)
      (by rw [(hT ω hω).2, (hT ω' hω').2]) (S.y N j ω₀ + w) h1 h2
  · have : 0 ≤ (1 + (l : ℝ)) ^ K.q * Real.exp (K.B * l) := by positivity
    nlinarith

/-- **The field `hinitc`** (tex 3943–3947): `init_count` fed by the grid. -/
theorem hinitc (hB : G.Bk + 2 * G.nI ≤ K.B) (hq : 1 ≤ K.q) :
    ∀ N ζ l, {o | ∃ ω ∈ S.Lab ζ ∩ S.Ret N l, S.init N l ω = o}.encard ≤
      ENNReal.ofReal (G.Cst * (2 * G.Rt / G.cr + 2) ^ G.nI * (1 + l) ^ K.q *
        Real.exp (K.B * l)) := by
  classical
  intro N ζ l
  -- the outcomes that are not initial outcomes of the visit `l` get their own key
  set Im : Set S.O := S.init N l '' S.Ret N l with hIm
  set key' : S.O → G.β ⊕ S.O := fun o => if o ∈ Im then Sum.inl (G.keyI o) else Sum.inr o with hk
  refine init_count (S.Lab ζ ∩ S.Ret N l) (S.init N l) key' G.zt l G.hcr G.hRt hB hq
    (fun o o' h1 h2 => ?_) (fun T hT => ?_) G.ctrI (fun ω hω => G.hbox N l ω hω.2)
  · by_cases ho : o ∈ Im <;> by_cases ho' : o' ∈ Im <;>
      simp only [hk, ho, ho', ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1
    · obtain ⟨ω, hω, rfl⟩ := ho
      obtain ⟨ω', hω', rfl⟩ := ho'
      exact G.hinit_code N l ω ω' hω hω' h1 h2
    · exact h1
  · have e : (T.image fun ω => key' (S.init N l ω)) =
        (T.image fun ω => G.keyI (S.init N l ω)).image Sum.inl := by
      rw [Finset.image_image]
      refine Finset.image_congr fun ω hω => ?_
      have : S.init N l ω ∈ Im := ⟨ω, (hT ω hω).2, rfl⟩
      simp only [hk, this, ↓reduceIte, Function.comp_apply]
    rw [e, Finset.card_image_of_injective _ Sum.inl_injective]
    exact G.hkeyI N l T fun ω hω => (hT ω hω).2

/-- **The field `hcell`** (Section 10.5, "Two simultaneous successor estimates"):
`mixed_cell_count` fed by the grid. `hnear` (Lemma 9.6 through the two successor gap estimates, +
G: smooth coordinates; from Lemma 9.6); `hCcell` (D, order of choices). -/
theorem hcell {R : ℝ} (hR : 0 ≤ R)
    (hCcell : G.Cp * ((2 * R + 2) ^ G.n₁ * (2 * R + 2) ^ G.n₂) ≤ K.Ccell)
    (hnear : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ (c₁ : Fin G.n₁ → ℝ) (c₂ : Fin G.n₂ → ℝ), ∀ ω,
        (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        (∀ i, |G.z₁ (S.msgOf (S.out N j (j + h) ω)) i - c₁ i| ≤ R * G.r k) ∧
          ∀ i, |G.z₂ (S.msgOf (S.out N j (j + h) ω)) i - c₂ i| ≤ R * G.t k) :
    ∀ N ζ j m (T : Finset S.X),
      (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
      Set.InjOn (S.out N j (j + h)) T →
      (∀ ω ∈ T, ∀ ω' ∈ T, (S.A (S.out N j (j + h) ω), Mo.rowBin (S.msgOf (S.out N j (j + h) ω)))
        = (S.A (S.out N j (j + h) ω'), Mo.rowBin (S.msgOf (S.out N j (j + h) ω')))) →
      (∀ ω ∈ T, ∀ ω' ∈ T,
        Mo.msgBin (S.msgOf (S.out N j (j + h) ω)) = Mo.msgBin (S.msgOf (S.out N j (j + h) ω'))) →
      ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) → (T.card : ℝ) ≤ K.Ccell := by
  classical
  intro N ζ j m T hT hinj hA hbin
  have h1 := mixed_cell_count (S.κ N ζ j m)
    (fun ω => ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) (S.out N j (j + h))
    (S.Suc N j) S.A S.msgOf Mo.rowBin Mo.msgBin G.key G.z₁ G.z₂ G.r G.t G.hr G.ht hR
    G.hout_code G.hmsg_code
    (fun T' hT' hA' hb' => G.hkey_cell N j T' (fun ω hω => ⟨(hT' ω hω).1.1.2, (hT' ω hω).1.2⟩)
      hA' hb') (hnear N ζ j m) T hT hinj hA hbin
  filter_upwards [h1] with a ha hsuc
  exact (ha hsuc).trans hCcell

end MixedGrid

/-! ## Lemma 9.6 through the two successor estimates: the coordinates of the next planes -/

/-- **The data of the two successor estimates of Section 10.5 at one candidate** (with Lemma 9.6
in the projected space `V̄` and in `V`), for the induced matrix `Ab` on `V̄ = ℝ^{d₁}` and the
matrix `A` on `V = ℝ^d`, the candidate planes `Db ⊆ V̄`, `Dt ⊆ V`, the partner planes `Db'`,
`Dt'`, the coordinate maps `zc₁`, `zc₂` at the next key, the Lipschitz constant `Lz` and the
number of meshes `R`, with the next meshes `rk`, `tk`:
* the hypotheses of `MixedCase.mixed_successor_gap_proj` (G chart norms, symplectic transport,
  bounded next row, "`A` … carries the actual mixed vector to its next representative modulo
  `Ê_{ℓ,1}`", `e^{-h} ≪ |α₁/α|`; E Lemma 10.2 first test with `|u| ≤ C_u r_j`; D
  `r_{j+h} = e^{-h}|α₁/α| r_j`), the graph representation of the partner plane `Db'` over `Db`
  (G, the matching rule: "Two labels in the same cells give a graph from the first enlarged plane
  to the second"), the Lipschitz dependence of the coordinates (G: "The graph into `Q'` depends
  Lipschitz continuously on the full plane on these patches"), and the scale relation (G: the
  gap is a bounded number of next meshes `r_{j+h}`);
* if `Q' ≠ 0` (`n₂ ≠ 0`), the same for `MixedCase.mixed_successor_gap_full` ("`A w = w`"; E Lemma
  10.2 second test `‖w‖ ≤ C_w t_j`; D "require `r_j/t_j ≤ e^{-10h}` on late visits",
  `t_{j+h} = e^{-h} t_j`): "The second comparison is needed only for `Q' ≠ 0`". -/
def NearAt {d d₁ n₁ n₂ : ℕ} (h : ℕ) (Ab : Matrix (Fin d₁) (Fin d₁) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (Db Db' : Submodule ℝ (Fin d₁ → ℝ))
    (Dt Dt' : Submodule ℝ (Fin d → ℝ)) (zc₁ : Submodule ℝ (Fin d₁ → ℝ) → Fin n₁ → ℝ)
    (zc₂ : Submodule ℝ (Fin d → ℝ) → Fin n₂ → ℝ) (Lz R rk tk : ℝ) : Prop :=
  (∃ (Hm J : Matrix (Fin d₁) (Fin d₁) ℝ) (y ph ph₁ : Fin d₁ → ℝ)
      (a b c₁ u κ r r₁ Cu Cp Ca Cb Cκ : ℝ), 0 ≤ c₁ ∧ 0 ≤ r ∧ 0 ≤ Ca ∧ 0 ≤ Cb ∧ 0 ≤ a ∧ 0 ≤ b ∧
    a ≤ Ca * Real.exp h ∧ b ≤ Cb * Real.exp h ∧
    (∀ v : Fin d₁ → ℝ, eucl (Ab *ᵥ v) ≤ a * eucl v) ∧
    (∀ v : Fin d₁ → ℝ, eucl v ≤ b * eucl (Ab *ᵥ v)) ∧ Ab.transpose * J * Ab = J ∧
    (∀ v₁ : Fin d₁ → ℝ, |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (Ab *ᵥ y))| ≤ c₁ * eucl v₁) ∧
    (∀ v ∈ Db, distTo Db (Hm *ᵥ v - (v ⬝ᵥ J *ᵥ y) • (u • ph)) ≤
      (Real.exp (-(12 * (h : ℝ))) * r) * eucl v) ∧
    (∀ v ∈ Db, eucl (Ab *ᵥ (Hm *ᵥ v)) ≤ eucl (Ab *ᵥ v) / 2) ∧
    Ab *ᵥ ph - κ • ph₁ ∈ Db.map Ab.mulVecLin ∧ eucl ph₁ ≤ Cp ∧ |u| ≤ Cu * r ∧
    Real.exp (-(h : ℝ)) ≤ Cκ * |κ| ∧ r₁ = Real.exp (-(h : ℝ)) * |κ| * r ∧
    (∀ x ∈ Db', ∃ v ∈ Db, x = v + Hm *ᵥ v) ∧
    (∀ δ' : ℝ, (∀ x ∈ Db'.map Ab.mulVecLin, distTo (Db.map Ab.mulVecLin) x ≤ δ' * eucl x) →
      ∀ i, |zc₁ (Db.map Ab.mulVecLin) i - zc₁ (Db'.map Ab.mulVecLin) i| ≤ Lz * δ') ∧
    Lz * (2 * (c₁ * Cu * Cp + Ca * Cb * Cκ * Real.exp (-(8 * (h : ℝ)))) * r₁) ≤ R * rk) ∧
  (n₂ = 0 ∨ ∃ (Hm J : Matrix (Fin d) (Fin d) ℝ) (y w : Fin d → ℝ)
      (a b c₁ r t t₁ Cw Cr Ca Cb : ℝ), 0 ≤ c₁ ∧ 0 ≤ r ∧ 0 ≤ t ∧ 0 ≤ Ca ∧ 0 ≤ Cb ∧ 0 ≤ Cr ∧
    0 ≤ a ∧ 0 ≤ b ∧ a ≤ Ca * Real.exp h ∧ b ≤ Cb * Real.exp h ∧
    (∀ v : Fin d → ℝ, eucl (A *ᵥ v) ≤ a * eucl v) ∧
    (∀ v : Fin d → ℝ, eucl v ≤ b * eucl (A *ᵥ v)) ∧ A.transpose * J * A = J ∧
    (∀ v₁ : Fin d → ℝ, |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (A *ᵥ y))| ≤ c₁ * eucl v₁) ∧
    (∀ v ∈ Dt, distTo Dt (Hm *ᵥ v - (v ⬝ᵥ J *ᵥ y) • w) ≤
      (Real.exp (-(12 * (h : ℝ))) * t + Cr * r) * eucl v) ∧
    (∀ v ∈ Dt, eucl (A *ᵥ (Hm *ᵥ v)) ≤ eucl (A *ᵥ v) / 2) ∧
    A *ᵥ w = w ∧ eucl w ≤ Cw * t ∧ r ≤ Real.exp (-(10 * (h : ℝ))) * t ∧
    t₁ = Real.exp (-(h : ℝ)) * t ∧
    (∀ x ∈ Dt', ∃ v ∈ Dt, x = v + Hm *ᵥ v) ∧
    (∀ δ' : ℝ, (∀ x ∈ Dt'.map A.mulVecLin, distTo (Dt.map A.mulVecLin) x ≤ δ' * eucl x) →
      ∀ i, |zc₂ (Dt.map A.mulVecLin) i - zc₂ (Dt'.map A.mulVecLin) i| ≤ Lz * δ') ∧
    Lz * (2 * (c₁ * Cw + Ca * Cb * (Real.exp (-(9 * (h : ℝ))) +
      Cr * Real.exp (-(7 * (h : ℝ))))) * t₁) ≤ R * tk)

/-- **From the two successor estimates to the coordinates of the next planes**: at one
candidate, the coordinates of the next planes `Ab Db`, `A Dt` are within `R` next meshes of those
of the transported partner planes `Ab Db'`, `A Dt'`. -/
theorem NearAt.coord_le {d d₁ n₁ n₂ : ℕ} {h : ℕ} {Ab : Matrix (Fin d₁) (Fin d₁) ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} {Db Db' : Submodule ℝ (Fin d₁ → ℝ)}
    {Dt Dt' : Submodule ℝ (Fin d → ℝ)} {zc₁ : Submodule ℝ (Fin d₁ → ℝ) → Fin n₁ → ℝ}
    {zc₂ : Submodule ℝ (Fin d → ℝ) → Fin n₂ → ℝ} {Lz R rk tk : ℝ}
    (H : NearAt h Ab A Db Db' Dt Dt' zc₁ zc₂ Lz R rk tk) :
    (∀ i, |zc₁ (Db.map Ab.mulVecLin) i - zc₁ (Db'.map Ab.mulVecLin) i| ≤ R * rk) ∧
      ∀ i, |zc₂ (Dt.map A.mulVecLin) i - zc₂ (Dt'.map A.mulVecLin) i| ≤ R * tk := by
  obtain ⟨⟨Hm, J, y, ph, ph₁, a, b, c₁, u, κ, r, r₁, Cu, Cp, Ca, Cb, Cκ, hc₁, hr, hCa, hCb, ha0,
    hb0, ha, hb, hA, hAinv, hJ, hy₁, hH, hsmall, hAp, hp₁, hu, hκ, hr₁, hgraph, hlip, hscale⟩,
    hfull⟩ := H
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hclose : ∀ x ∈ Db'.map Ab.mulVecLin, distTo (Db.map Ab.mulVecLin) x ≤
        2 * (c₁ * Cu * Cp + Ca * Cb * Cκ * Real.exp (-(8 * (h : ℝ)))) * r₁ * eucl x := by
      intro x hx
      obtain ⟨x0, hx0, rfl⟩ := Submodule.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := hgraph x0 hx0
      have := MixedCase.mixed_successor_gap_proj Ab J Db Hm y ph ph₁ hc₁ hr hCa hCb ha0 hb0 ha hb
        hA hAinv hJ hy₁ hH hsmall hAp hp₁ hu hκ hr₁ v hv
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_add] using this
    exact (hlip _ hclose i).trans hscale
  · rcases hfull with h0 | ⟨Hm, J, y, w, a, b, c₁, r, t, t₁, Cw, Cr, Ca, Cb, hc₁, hr, ht, hCa,
      hCb, hCr, ha0, hb0, ha, hb, hA, hAinv, hJ, hy₁, hH, hsmall, hAw, hw, hrt, ht₁, hgraph, hlip,
      hscale⟩
    · exact absurd i.isLt (by omega)
    · have hclose : ∀ x ∈ Dt'.map A.mulVecLin, distTo (Dt.map A.mulVecLin) x ≤
          2 * (c₁ * Cw + Ca * Cb * (Real.exp (-(9 * (h : ℝ))) +
            Cr * Real.exp (-(7 * (h : ℝ))))) * t₁ * eucl x := by
        intro x hx
        obtain ⟨x0, hx0, rfl⟩ := Submodule.mem_map.1 hx
        obtain ⟨v, hv, rfl⟩ := hgraph x0 hx0
        have := MixedCase.mixed_successor_gap_full A J Dt Hm y w hc₁ hr ht hCa hCb hCr ha0 hb0
          ha hb hA hAinv hJ hy₁ hH hsmall hAw hw hrt ht₁ v hv
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_add] using this
      exact (hlip _ hclose i).trans hscale

/-! ## Lemma 9.4 in the mixed case: the row-packing inputs -/

/-- **The plane data of Lemma 9.4 in the mixed case** ("Matrices and rows", tex 4418–4436), for a
finite list of candidates with distinct pairs of matrix and next row bin successful with one
partner: a reference frame `Q` (`Qᵀ Q = 1`) and point `b`, and at each candidate the Jacobian data
of Remark 9.5 ("The same frame determinant as above at a backward block … gives
`Jac(A_i|_{D̃_i}) ≪ e^{(-Λ_ℓ+ε)h}` on good blocks … Changing the reference plane as in Remark 9.5
costs a bounded factor"; `J = 1` for `ℓ = 0`), and
* for `ℓ > 0` (`binned`): `b = y₀` for one candidate (D: "one successful source as reference,
  with `b = y_0` and `R = D̃_0`"), `b ∈ R = range Q`, the candidate row in its plane `D̃ᵢ` (D:
  "`y_i ∈ D̃_i`"), the gap of `D̃ᵢ` to `R` (G: "The two meshes give a gap `O(r_j + t_j)` to `R`,
  using the largest widths in the common logarithmic bin"), bounded rows (G), and the restriction
  `r_j + t_j ≤ ρ_b e^{-4h}` (D: "restrict to visits with `r_j+t_j ≤ ε_h e^{-4h}`"); the radius and
  distance assumptions are then **derived** (`mixed_packRow`: "The distance and radius
  assumptions of Lemma 9.4 follow, since `y_i ∈ D̃_i` and all the rows are in one bin");
* for `ℓ = 0` (not `binned`): the radius and distance assumptions with `b = y'`, `R = S + ℝ z₀`
  (compactness; E Lemma 10.2 through success: "Use the row prediction (10.5) at tolerance
  `e^{-12h}`"), which after removing the geometry is pure input. -/
def MixedPlaneData {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}
    (Mo : MixedObjects S h) (lamJ γ : ℝ) : Prop :=
  ∀ N ζ j m (T : Finset S.X),
    (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    Set.InjOn (fun ω => (S.A (S.out N j (j + h) ω), Mo.rowBin (S.msgOf (S.out N j (j + h) ω)))) T →
    ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (Mo.binned = true → T.Nonempty → ∃ ω₀ ∈ T, b = S.y N j ω₀) ∧
        ∀ ω ∈ T,
          (Mo.binned = true → b ∈ LinearMap.range Q.mulVecLin ∧
            ∃ (Dt : Submodule ℝ (Fin K.d → ℝ)) (g Cg Cy r t : ℝ), 0 ≤ Cg ∧ 0 ≤ Cy ∧
              Cg * Cy < K.C₀ ∧ S.y N j ω ∈ Dt ∧
              (∀ v ∈ Dt, distTo (LinearMap.range Q.mulVecLin) v ≤ g * eucl v) ∧
              g ≤ Cg * (r + t) ∧ eucl (S.y N j ω) ≤ Cy ∧ 0 ≤ r + t ∧
              r + t ≤ Mo.ρb * Real.exp (-(4 * (h : ℝ)))) ∧
          (Mo.binned = false → nsq (S.y N j ω - b) ≤ (K.C₀ * Mo.ρb) ^ 2 ∧
            ∃ w : Fin K.m → ℝ, nsq (b + Q *ᵥ w - S.y N j ω) ≤
              (K.C₀ * Mo.ρb * Real.exp (-(4 * (h : ℝ)))) ^ 2) ∧
          ∃ (Pi Ni : Matrix (Fin K.d) (Fin K.m) ℝ) (Gm : Matrix (Fin K.m) (Fin K.m) ℝ)
            (an bn η : ℝ), Pi.transpose * Pi = 1 ∧ Pi.transpose * Ni = 0 ∧ 0 ≤ an ∧ 0 ≤ bn ∧
            0 ≤ η ∧
            (∀ v : Fin K.d → ℝ, nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ an ^ 2 * nsq v) ∧
            (∀ v : Fin K.d → ℝ, nsq v ≤ bn ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)) ∧
            (∀ w : Fin K.m → ℝ, nsq (Ni *ᵥ w) ≤ η ^ 2 * nsq w) ∧
            an * bn * η ≤ 1 ∧ Pi + Ni = Q * Gm ∧
            Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Pi)) ≤
              K.KJ * Real.exp ((-lamJ + γ) * h)

namespace MixedGrid

variable {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ} {Mo : MixedObjects S h}
  (G : MixedGrid Mo)

include G in
/-- **The field `hpack`** ("Matrices and rows"): `PackRow` and `PackCont` of Lemma 9.4 for a
list with distinct pairs of matrix and next row bin.  Chart norms and Convention 7.1 from the
grid (G); for `ℓ > 0` the radius and distance from the bins and the packing plane `D̃₀`
(`mixed_packRow`); for `ℓ = 0` from the plane data.  `hd` (D, order of choices): `C₀ ≥ √d`. -/
theorem hpack {lamJ γ : ℝ} (hd : (K.d : ℝ) ≤ K.C₀ ^ 2) (hplane : MixedPlaneData Mo lamJ γ) :
    ∀ N ζ j m (T : Finset S.X),
    (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    Set.InjOn (fun ω => (S.A (S.out N j (j + h) ω), Mo.rowBin (S.msgOf (S.out N j (j + h) ω)))) T →
    ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (∀ ω ∈ T, PackRow Mo.ρb K.C K.C₀ K.KJ lamJ γ h Q b (S.A (S.out N j (j + h) ω))
          (S.y N j ω)) ∧
        ∀ ω ∈ T, ∀ ω' ∈ T, PackCont Mo.ρb K.a₀ h Q b (S.A (S.out N j (j + h) ω))
          (S.A (S.out N j (j + h) ω')) (S.y N j ω) (S.y N j ω') := by
  intro N ζ j m T hT hinj
  filter_upwards [hplane N ζ j m T hT hinj] with a ha hsuc
  obtain ⟨Q, b, hQ, hb, hω⟩ := ha hsuc
  have hRet : ∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + h) := fun ω hω =>
    ⟨(hT ω hω).1.1.2, (hT ω hω).1.2⟩
  refine ⟨Q, b, hQ, fun ω hωT => ?_, ?_⟩
  · obtain ⟨hbin, hunb, hjac'⟩ := hω ω hωT
    cases hB : Mo.binned
    · obtain ⟨hrad, hdist⟩ := hunb hB
      refine ⟨G.hinv N j h ω le_rfl (hRet ω hωT), ?_, G.hup N j ω (hRet ω hωT), hdist, hjac'⟩
      have : nsq (S.y N j ω - b) = (S.y N j ω - b) ⬝ᵥ (S.y N j ω - b) := rfl
      rw [← this]
      exact hrad
    · obtain ⟨hbR, Dt, g, Cg, Cy, r, t, hCg, hCy, hC₀, hy, hgap, hg, hyC, hrt0, hrt⟩ := hbin hB
      obtain ⟨ω₀, hω₀, rfl⟩ := hb hB ⟨ω, hωT⟩
      have hsame : bin Mo.ρb (S.y N j ω) = bin Mo.ρb (S.y N j ω₀) := by
        rw [← Mo.hcurBin hB N j ω (hRet ω hωT).1, ← Mo.hcurBin hB N j ω₀ (hRet ω₀ hω₀).1,
          (hT ω hωT).2, (hT ω₀ hω₀).2]
      exact mixed_packRow Q (S.A (S.out N j (j + h) ω)) Dt Mo.hρb hCg hCy hC₀ hd hsame hbR hy
        hgap hg hyC hrt0 hrt (G.hinv N j h ω le_rfl (hRet ω hωT)) (G.hup N j ω (hRet ω hωT)) hjac'
  · intro ω hω ω' hω' w h1 h2
    exact G.hcont N j h ω ω' le_rfl (hRet ω hω) (hRet ω' hω')
      (by rw [(hT ω hω).2, (hT ω' hω').2]) (b + Q *ᵥ w) h1 h2

end MixedGrid

/-! ## Lemmas 10.1 and 10.2 at a fixed pair of labels -/

section Labels

open MixedForecast MixedCase

/-- the Euclidean norm of `EuclideanSpace ℝ (Fin d)` is `eucl` of the coordinates -/
theorem norm_eq_eucl {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ = eucl (WithLp.ofLp v) := by
  rw [EuclideanSpace.norm_eq, eucl]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, sq]
  exact Finset.sum_congr rfl fun k _ => abs_mul_abs_self _

/-- **Lemma 10.1 in operator form on the Euclidean model**: `MixedCase.mixed_PYT_rate` (Lemma 10.1
with the rates, proved in coordinates), transported to continuous linear maps `T'`, `P'` and the
form `Ω'` on `V = EuclideanSpace ℝ (Fin d)` that are given in coordinates by the matrices `T`, `P`
and the form `u ⬝ J v` (D: `hT'`, `hP'`, `hΩ'`, `hq'`, `hz'`). All other hypotheses are those of
`mixed_PYT_rate`, with their classification there. Conclusion:
`‖α P_Y T w + Ω(w, q_j) z₀‖ ≤ ε₁ ‖w‖` with `ε₁ = C_α (C_P + C_f‖z₀‖) C_N C_s / c_J · e^{-(λ_i - μ -
3ε) j}` ("at most `C_ε e^{-(δ_i-ε)j}` on the retained growth bounds"). -/
theorem pyt_of_mixed_PYT_rate {d i : ℕ} (T Jm P : Matrix (Fin d) (Fin d) ℝ)
    (hT : T.transpose * Jm * T = Jm)
    (Dt Eh W : Submodule ℝ (Fin d → ℝ)) (x y z₀ q ph : Fin d → ℝ) {α : ℝ} (hα : α ≠ 0)
    (hEh : Eh ≤ Dt) (hx : x ∈ Dt) (hy : y ∈ Dt) (hm : α • ph + z₀ ∈ Dt)
    (hPker : ∀ v ∈ Dt, P *ᵥ (T *ᵥ v) = 0) (hPz : P *ᵥ z₀ = z₀) (hTz : T *ᵥ z₀ = z₀)
    (hqp : form Jm ph q = 1) (hqE : ∀ v ∈ Eh, form Jm v q = 0) (hqx : form Jm x q = 0)
    (hqy : form Jm y q = 0)
    (F : Matrix (Fin d) (Fin i) ℝ) (hF : F.transpose * F = 1)
    (hFE : ∀ a, ∃ e ∈ Eh, ∃ t : ℝ, F *ᵥ a = e + t • ph) (hFW : ∀ a, F *ᵥ a ∈ W)
    {CP Cf Cs Cα CN cJ lam Lam μ ε j : ℝ} (hCP : 0 ≤ CP) (hCf : 0 ≤ Cf) (hCs : 0 ≤ Cs)
    (hCN : 0 ≤ CN) (hcJ : 0 < cJ)
    (hP : ∀ v, eucl (P *ᵥ v) ≤ CP * eucl v)
    (hTq : ∀ v, |form Jm v (T *ᵥ q)| ≤ Cf * |α| * eucl v)
    (hsplit : ∀ w, ∃ s t : ℝ, ∃ b ∈ W, w = s • x + t • y + b ∧ eucl b ≤ Cs * eucl w)
    (hwedge : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, (∀ a, G *ᵥ a ∈ W) →
      gramDet (T * G) ≤ (CN * Real.exp ((Lam + μ + ε) * j)) ^ 2 * gramDet G)
    (hjac : (cJ * Real.exp ((Lam - ε) * j)) ^ 2 ≤ gramDet (T * F))
    (hαrate : |α| ≤ Cα * Real.exp ((-lam + ε) * j))
    (T' P' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (q' z₀' : EuclideanSpace ℝ (Fin d))
    (hT' : ∀ v, WithLp.ofLp (T' v) = T *ᵥ WithLp.ofLp v)
    (hP' : ∀ v, WithLp.ofLp (P' v) = P *ᵥ WithLp.ofLp v)
    (hΩ' : ∀ u v, Ω' u v = form Jm (WithLp.ofLp u) (WithLp.ofLp v))
    (hq' : WithLp.ofLp q' = q) (hz' : WithLp.ofLp z₀' = z₀) :
    ∀ w, ‖α • P' (T' w) + Ω' w q' • z₀'‖ ≤
      (Cα * (CP + Cf * eucl z₀) * CN * Cs / cJ * Real.exp (-((lam - μ - 3 * ε) * j))) * ‖w‖ := by
  intro w
  have h := MixedCase.mixed_PYT_rate T Jm P hT Dt Eh W x y z₀ q ph hα hEh hx hy hm hPker hPz
    hTz hqp hqE hqx hqy F hF hFE hFW hCP hCf hCs hCN hcJ hP hTq hsplit hwedge hjac hαrate
    (WithLp.ofLp w)
  rw [norm_eq_eucl, norm_eq_eucl]
  have e : WithLp.ofLp (α • P' (T' w) + Ω' w q' • z₀') =
      α • (P *ᵥ (T *ᵥ WithLp.ofLp w)) + form Jm (WithLp.ofLp w) q • z₀ := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, hP', hT', hΩ', hq', hz']
  rw [e]
  exact h

/-- **The row test (10.5) of Lemma 10.2 (`ℓ = 0`) at a fixed pair of labels where it fails**:
the hypotheses of `MixedForecast.mixed_row_label_le` (with their classification there: `hΩ`,
`hS`, `hxy` D; `hmx`, `hmy` G "the mixed vector is perpendicular to both rows"; the section
cube `w`, `cy`, `hy`, `hCy` G; `hy'` D the decomposition of `y' - y` along `D̃`; `hfail` D;
`hsmall` G, late visits; `hRet` E, Lemma 7.6 with a vanishing limiting time), for the retained
rows `Ret` in the cube `[0,1]^{p+1}`, and `hbound` (D, order of choices: the resulting bound
`O_τ(ζ)` is at most `s`). -/
structure RowLabel (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (s : ℝ≥0∞) where
  V : Type
  [nV : NormedAddCommGroup V]
  [sV : NormedSpace ℝ V]
  Ω : V →L[ℝ] V →L[ℝ] ℝ
  hΩ : ∀ v, Ω v v = 0
  S : Submodule ℝ V
  hS : ∀ s ∈ S, ∀ v, Ω s v = 0
  x₀ : V
  y : V
  z₀ : V
  ph : V
  α : ℝ
  hxy : Ω x₀ y = 1
  hmx : Ω (α • ph + z₀) x₀ = 0
  hmy : Ω (α • ph + z₀) y = 0
  w : Fin (p + 1) → V
  cy : Fin (p + 1) → ℝ
  Cy : ℝ
  hy : y = ∑ k, cy k • w k
  hCy : ∑ k, |cy k| ≤ Cy
  a : ℝ
  b : ℝ
  c : ℝ
  τ : ℝ
  ζ : ℝ
  sv : V
  e : V
  y' : V
  hsv : sv ∈ S
  hτ : 0 < τ
  hζ : 0 ≤ ζ
  hζ1 : ζ ≤ 1
  hy' : y' - y = a • x₀ + b • y + sv + c • (α • ph + z₀) + e
  hfail : τ ≤ Metric.infDist (y' - y) ((S ⊔ Submodule.span ℝ {z₀} : Submodule ℝ V) : Set V)
  hsmall : |c| * |α| * ‖ph‖ + (1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖y‖) * ‖e‖ ≤ τ / 2
  hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧ Ω (MixedForecast.cubeRow x₀ w t) y = 1 ∧
    0 < Ω (MixedForecast.cubeRow x₀ w t) y' ∧
    |-Real.log (Ω (MixedForecast.cubeRow x₀ w t) y') - 0| ≤ ζ
  hbound : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((τ / 2) / (‖x₀‖ * Cy + ‖y‖ + 1))) ≤ s

attribute [instance] RowLabel.nV RowLabel.sV

/-- **Lemma 10.2 (row test, `ℓ = 0`) at a failing pair of labels** (`mixed_row_label_le`) -/
theorem RowLabel.volume_le {p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {s : ℝ≥0∞}
    (L : RowLabel p Ret s) : volume Ret ≤ s :=
  (mixed_row_label_le L.Ω L.hΩ L.S L.hS L.hxy L.hmx L.hmy L.w L.cy L.hy L.hCy L.hsv L.hτ L.hζ
    L.hζ1 L.hy' L.hfail L.hsmall Ret L.hRet).trans L.hbound

end Labels

/-! ## Analytic sets are universally measurable (Lusin), and the hypothesis `hnm`

The support step of Lemma 8.7 ("For almost every `v` the conditional probability measure is
supported on the actual fiber, by countable separation of the data space", tex 3316–3318) needs
that the set of data values with a witness is measurable for the completed law of the data. That
set is the image of a Borel set under a Borel map, hence analytic; this Mathlib proves the Lusin
separation and Lusin–Souslin theorems but not the universal measurability of analytic sets. It is
proved here (`nullMeasurableSet_of_analyticSet`, by inner approximation with the compact sets
`f(∏ [0, n_i])`); it gives null measurability when the source space is standard Borel. -/

namespace Analytic

open MeasureTheory Set Filter Topology

/-- the sequences bounded by `n` in the first `k` coordinates -/
private def Bx (n : ℕ → ℕ) (k : ℕ) : Set (ℕ → ℕ) := {x | ∀ i < k, x i ≤ n i}

/-- the sequences bounded by `n` -/
private def Cx (n : ℕ → ℕ) : Set (ℕ → ℕ) := {x | ∀ i, x i ≤ n i}

private lemma isCompact_Cx (n : ℕ → ℕ) : IsCompact (Cx n) := by
  have : Cx n = Set.pi univ (fun i => Iic (n i)) := by
    ext x; simp [Cx, Pi.le_def]
  rw [this]
  exact isCompact_univ_pi fun i => (Set.finite_Iic (n i)).isCompact

/-- a compact set of sequences inside an open set contains a uniform cylinder neighbourhood -/
private lemma exists_cylinder_subset {C W : Set (ℕ → ℕ)} (hC : IsCompact C) (hW : IsOpen W)
    (hCW : C ⊆ W) : ∃ k, ∀ z ∈ C, PiNat.cylinder z k ⊆ W := by
  have hk : ∀ z, ∃ k, z ∈ C → PiNat.cylinder z k ⊆ W := by
    intro z
    by_cases hz : z ∈ C
    · obtain ⟨v, ⟨y, k, rfl⟩, hzv, hvW⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
          (hCW hz) hW
      refine ⟨k, fun _ => ?_⟩
      rwa [← PiNat.mem_cylinder_iff_eq.1 hzv] at hvW
    · exact ⟨0, fun h => absurd h hz⟩
  choose k hk using hk
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover (fun z => PiNat.cylinder z (k z))
    (fun z _ => (PiNat.isOpen_cylinder _ z (k z)).mem_nhds (PiNat.self_mem_cylinder z (k z)))
  refine ⟨t.sup k, fun z hz x hx => ?_⟩
  obtain ⟨z', hz't, hzz'⟩ := mem_iUnion₂.1 (hcov hz)
  refine hk z' (htC z' hz't) fun i hi => ?_
  have hle : k z' ≤ t.sup k := Finset.le_sup hz't
  rw [PiNat.mem_cylinder_iff.1 hx i (lt_of_lt_of_le hi hle)]
  exact PiNat.mem_cylinder_iff.1 hzz' i hi

variable {α : Type*} [TopologicalSpace α]

/-- the intersection of the closures of the images of the `Bx n k` is in the image of `Cx n` -/
private lemma mem_image_Cx_of_mem_closure [T2Space α] {f : (ℕ → ℕ) → α} (hf : Continuous f)
    (n : ℕ → ℕ) {y : α} (hy : ∀ k, y ∈ closure (f '' Bx n k)) : y ∈ f '' Cx n := by
  by_contra hyK
  have hK : IsCompact (f '' Cx n) := (isCompact_Cx n).image hf
  obtain ⟨U, V, hU, hV, hyU, hKV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    isCompact_singleton hK (disjoint_singleton_left.2 hyK)
  have hW : Cx n ⊆ f ⁻¹' V := fun x hx => hKV ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := exists_cylinder_subset (isCompact_Cx n) (hV.preimage hf) hW
  have hsub : f '' Bx n k ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    set c : ℕ → ℕ := fun i => min (x i) (n i) with hc
    have hcC : c ∈ Cx n := fun i => min_le_right _ _
    refine hk c hcC fun i hi => ?_
    simp only [hc]
    exact (min_eq_left (hx i hi)).symm
  have h1 := (hUV.closure_right hU).mono_right (closure_mono hsub)
  exact h1.ne_of_mem (hyU rfl) (hy k) rfl

omit [TopologicalSpace α] in
/-- one step of the choice of the bounds -/
private lemma exists_step [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : (ℕ → ℕ) → α) (n : ℕ → ℕ) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, (μ (f '' Bx n k)).toReal - δ ≤
      (μ (f '' Bx (Function.update n k m) (k + 1))).toReal := by
  set T : ℕ → Set α := fun m => f '' Bx (Function.update n k m) (k + 1) with hT
  have hBx : ∀ m, Bx (Function.update n k m) (k + 1) = Bx n k ∩ {x | x k ≤ m} := by
    intro m
    ext x
    simp only [Bx, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (Nat.lt_succ_of_lt hi)
        rwa [Function.update_of_ne hi.ne] at this
      · have := h k (Nat.lt_succ_self k)
        rwa [Function.update_self] at this
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne hi.ne]; exact h1 i hi
      · rw [Function.update_self]; exact h2
  have hmono : Monotone T := by
    intro m m' hmm'
    simp only [hT, hBx]
    exact image_mono (inter_subset_inter_right _ fun x hx => le_trans hx hmm')
  have hU : (⋃ m, T m) = f '' Bx n k := by
    simp only [hT, hBx, ← image_iUnion, ← inter_iUnion]
    congr 1
    have : (⋃ m, {x : ℕ → ℕ | x k ≤ m}) = univ :=
      eq_univ_of_forall fun x => mem_iUnion.2 ⟨x k, show x k ≤ x k from le_rfl⟩
    rw [this, inter_univ]
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  have hev := ht'.eventually (Ioi_mem_nhds (show (μ (f '' Bx n k)).toReal - δ <
    (μ (f '' Bx n k)).toReal by linarith))
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨m, le_of_lt hm⟩

/-- **Inner approximation of an analytic set by compact sets.** -/
private lemma exists_compact_ge [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : (ℕ → ℕ) → α} (hf : Continuous f) {ε : ℝ}
    (hε : 0 < ε) : ∃ K ⊆ range f, IsCompact K ∧ (μ (range f)).toReal - ε ≤ (μ K).toReal := by
  have hstep : ∀ (n : ℕ → ℕ) (k : ℕ), ∃ m : ℕ, (μ (f '' Bx n k)).toReal - ε * (1 / 2) ^ (k + 1)
      ≤ (μ (f '' Bx (Function.update n k m) (k + 1))).toReal :=
    fun n k => exists_step μ f n k (by positivity)
  choose next hnext using hstep
  let g : ℕ → (ℕ → ℕ) := fun k => Nat.rec (fun _ => 0) (fun k gk => Function.update gk k
    (next gk k)) k
  have hg0 : g 0 = fun _ => 0 := rfl
  have hgs : ∀ k, g (k + 1) = Function.update (g k) k (next (g k) k) := fun k => rfl
  set n : ℕ → ℕ := fun i => g (i + 1) i with hn
  have hgn : ∀ k, ∀ i < k, g k i = n i := by
    intro k
    induction k with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hgs, Function.update_of_ne hi.ne]; exact ih i hi
      · rfl
  have hB : ∀ k, Bx (g k) k = Bx n k := by
    intro k
    ext x
    simp only [Bx, mem_ofPred_eq]
    exact forall₂_congr fun i hi => by rw [hgn k i hi]
  -- the measures of the images stay above `μ(range f) - ε`
  set a : ℕ → ℝ := fun k => (μ (f '' Bx n k)).toReal with ha
  have ha0 : a 0 = (μ (range f)).toReal := by
    simp only [ha, Bx, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ofPred_true,
      image_univ]
  have hak : ∀ k, a 0 - ε * (1 - (1 / 2) ^ k) ≤ a k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hnext (g k) k
      rw [← hgs, hB k, hB (k + 1)] at h1
      have : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
      simp only [ha] at ih ⊢
      rw [this] at h1 ⊢
      nlinarith
  have hak' : ∀ k, (μ (range f)).toReal - ε ≤ a k := by
    intro k
    have h1 := hak k
    have h2 : 0 ≤ ε * (1 / 2) ^ k := by positivity
    rw [ha0] at h1
    linarith
  -- the closures
  set L : ℕ → Set α := fun k => closure (f '' Bx n k) with hL
  have hLanti : Antitone L := by
    intro k k' hkk'
    refine closure_mono (image_mono fun x hx i hi => hx i (lt_of_lt_of_le hi hkk'))
  have hLm : ∀ k, NullMeasurableSet (L k) μ := fun k =>
    isClosed_closure.measurableSet.nullMeasurableSet
  have htend := tendsto_measure_iInter_atTop hLm hLanti ⟨0, measure_ne_top μ _⟩
  have htend' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend
  have hlow : (μ (range f)).toReal - ε ≤ (μ (⋂ k, L k)).toReal := by
    refine ge_of_tendsto htend' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply]
    exact (hak' k).trans (ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono subset_closure))
  refine ⟨f '' Cx n, image_subset_range _ _, (isCompact_Cx n).image hf, hlow.trans ?_⟩
  exact ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono fun y hy => mem_image_Cx_of_mem_closure hf n (mem_iInter.1 hy))

/-- **Analytic sets are universally measurable**: an analytic set in a Hausdorff space with a
Borel-containing σ-algebra is null measurable for every finite measure. -/
theorem nullMeasurableSet_of_analyticSet [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {s : Set α} (hs : MeasureTheory.AnalyticSet s) (μ : Measure α) [IsFiniteMeasure μ] :
    NullMeasurableSet s μ := by
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact nullMeasurableSet_empty
  have hK : ∀ m : ℕ, ∃ K ⊆ range f, IsCompact K ∧
      (μ (range f)).toReal - 1 / (m + 1) ≤ (μ K).toReal :=
    fun m => exists_compact_ge μ hf (by positivity)
  choose K hKs hKc hKμ using hK
  set S := ⋃ m, K m with hS
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun m => (hKc m).isClosed.measurableSet
  have hSs : S ⊆ range f := iUnion_subset hKs
  have hμS : μ (range f) ≤ μ S := by
    have hle : ∀ m : ℕ, (μ (range f)).toReal - 1 / (m + 1) ≤ (μ S).toReal := fun m =>
      (hKμ m).trans (ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (subset_iUnion K m)))
    have h2 : (μ (range f)).toReal ≤ (μ S).toReal := by
      refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
      have := hle m
      linarith
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).1 h2
  have hdiff : μ (range f \ S) = 0 := by
    have h := measure_inter_add_sdiff (μ := μ) (range f) hSm
    rw [inter_eq_right.2 hSs] at h
    have h3 : μ S + μ (range f \ S) ≤ μ S + 0 := by
      rw [add_zero, h]; exact hμS
    exact le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top μ _)).1 h3) zero_le
  have : range f = S ∪ (range f \ S) := by
    rw [union_sdiff_cancel hSs]
  rw [this]
  exact hSm.nullMeasurableSet.union (NullMeasurableSet.of_null hdiff)

end Analytic

end StratumMixed

end RationalBilliards
