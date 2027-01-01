/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteLoss
import RationalBilliards.Sec07_Leaves.LocalSymmetries
import RationalBilliards.MarkedCover.CoverStructure
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# The matching experiment: skeleton, retained sets and local symmetries

`Skeleton`: the objects of the experiment of Definition 9.1 and Section 8. For Lemma 7.17: "The
algebra is measurable in the ray" and is constant along the flow (`ae_eq_projAlg`); "giving a
measurable basis by nested balls and linear algebra" (`exists_measurable_lift`). Paper: tex
2735–2745.
-/

open MeasureTheory Filter Topology Set Matrix Metric
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace ExperimentCore

/-! ## 1. The chart grid and the discrete experiment -/

section Grid

open DiscreteAssembly DiscreteLoss

/-- **The objects of the discrete experiment** (Definition 9.1 and Section 8.1, tex 2845–2924,
3589–3622): exactly the (D) fields of `DiscreteAssembly.DiscreteExperiment` — sources, labels,
terminal event, success indicators, retained visits, messages, outcomes, matrices, partner kernels
and success sets — with the same docstrings there.  No field is geometric or a conclusion of a
numbered statement of the paper. -/
structure Skeleton (K : DiscreteConstants) (p₀ : ℝ) where
  X : Type
  [mX : MeasurableSpace X]
  ρ : Measure X
  [fin : IsFiniteMeasure ρ]
  Ξ : Type
  [mΞ : MeasurableSpace Ξ]
  P : Measure Ξ
  hP : P Set.univ ≤ 1
  ρc : Ξ → Measure X
  hρc : AEMeasurable ρc P
  hρ : ρ = P.bind ρc
  Lab : Ξ → Set X
  hLab : ∀ ζ, ∀ᵐ ω ∂(ρc ζ), ω ∈ Lab ζ
  E : Set X
  hE : MeasurableSet E
  hpE : (ρ E).toReal = p₀
  s : ℕ → ℕ → X → ℝ
  hs : ∀ N j, Measurable (s N j)
  hs01 : ∀ N j ω, s N j ω ∈ Set.Icc (0 : ℝ) 1
  Ret : ℕ → ℕ → Set X
  hRet : ∀ N j, MeasurableSet (Ret N j)
  hsRet : ∀ N j ω, 0 < s N j ω → ω ∈ Ret N j
  Msg : Type
  O : Type
  [cO : Countable O]
  [mO : MeasurableSpace O]
  [sO : MeasurableSingletonClass O]
  𝒯 : Type
  [cT : Countable 𝒯]
  [mT : MeasurableSpace 𝒯]
  [sT : MeasurableSingletonClass 𝒯]
  [mulT : Mul 𝒯]
  msg : ℕ → ℕ → X → Msg
  out : ℕ → ℕ → ℕ → X → O
  init : ℕ → ℕ → X → O
  msgOf : O → Msg
  mat : O → 𝒯
  retMat : ℕ → X → 𝒯
  hout : ∀ N j j', Measurable (out N j j')
  hinit : ∀ N j, Measurable (init N j)
  hretm : ∀ j, Measurable (retMat j)
  hmsg_out : ∀ N j j', ∀ ω ∈ Ret N j ∩ Ret N j', msg N j' ω = msgOf (out N j j' ω)
  hmsg_init : ∀ N j, ∀ ω ∈ Ret N j, msg N j ω = msgOf (init N j ω)
  hret_init : ∀ N j, ∀ ω ∈ Ret N j, retMat j ω = mat (init N j ω)
  Pt : Type
  [mPt : MeasurableSpace Pt]
  κ : ℕ → Ξ → ℕ → Msg → Measure Pt
  [κfin : ∀ N ζ j m, IsFiniteMeasure (κ N ζ j m)]
  hκ : ∀ N ζ j m, κ N ζ j m Set.univ ≤ 1
  Suc : ℕ → ℕ → X → Set Pt
  hSuc : ∀ N j ω, MeasurableSet (Suc N j ω)
  hs_le : ∀ N ζ j, ∀ ω ∈ Lab ζ, ENNReal.ofReal (s N j ω) ≤ κ N ζ j (msg N j ω) (Suc N j ω)
  A : O → Matrix (Fin K.d) (Fin K.d) ℝ
  y : ℕ → ℕ → X → Fin K.d → ℝ

attribute [instance] Skeleton.mX Skeleton.fin Skeleton.mΞ Skeleton.cO Skeleton.mO Skeleton.sO
  Skeleton.cT Skeleton.mT Skeleton.sT Skeleton.mulT Skeleton.mPt Skeleton.κfin

/-- the squared Euclidean norm `v ⬝ᵥ v` -/
def nsq {d : ℕ} (v : Fin d → ℝ) : ℝ := v ⬝ᵥ v

/-- **The chart grid: the flat geometry of the counting argument of Sections 8–9** (group H of the
bridge design). Every field is a fact of flat geometry on the fixed compact patches of the stratum
(charts, continuation, smooth graph coordinates, cells) or a part of the coding of the messages
(Definition 9.1). None is a conclusion of Lemmas 8.x, 9.x, 10.x or 11.x; the conclusions of those
lemmas enter as separate, labelled hypotheses. -/
structure ChartGrid {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) (h : ℕ) where
  /-- (G) "Matrix composition fixes the last return matrix" (tex 4012): the transport from `-j'`
  to `0` is the transport from `-j` to `0` composed with the intervening flat matrix (deck
  composition in the fixed charts). -/
  hret_out : ∀ N j j', ∀ ω ∈ S.Ret N j ∩ S.Ret N j',
    S.retMat j' ω = S.retMat j ω * S.mat (S.out N j j' ω)
  /-- (D) the dimension of the smooth coordinates of the next planes and graphs -/
  n : ℕ
  /-- (D) keys of a message: next patch and scale index (Definition 9.1(c), tex 3603) -/
  α : Type
  [dα : DecidableEq α]
  /-- (D) -/
  key : S.Msg → α
  /-- (D) the smooth graph coordinates of the planes recorded in a message -/
  z : S.Msg → Fin n → ℝ
  /-- (D) the mesh fixed by the key: "Use dyadic plane cells by rounding the depths"
  (tex 2877) -/
  r : α → ℝ
  /-- (D) -/
  hr : ∀ k, 0 < r k
  /-- (D) Definition 9.1(e): an outcome is "the ordered pair of the exact intervening flat
  matrix and the next message" -/
  hout_code : ∀ o o', S.A o = S.A o' → S.msgOf o = S.msgOf o' → o = o'
  /-- (D) Definition 9.1(c): a message is its key and the cell of side `r(key)` of its
  coordinates -/
  hmsg_code : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z μ) = bin (r (key μ')) (z μ') → μ = μ'
  /-- (G) chart norms, lower bound: "On the compact patches `‖e^{-h}A_i‖ + ‖L_i^{-1}‖ ≤ C`"
  (tex 3721–3723), `L_i = e^h A_i`, and the same with `l ≥ h` in place of `h` for gaps ("with
  `l` in place of `h`", tex 3924) -/
  hinv : ∀ N j l ω, h ≤ l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) → ∀ v : Fin K.d → ℝ,
    nsq v ≤ K.C ^ 2 * nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ v)
  /-- (G) chart norms, upper bound: "`‖L_i‖ ≤ Ce^{2h}`" (tex 3723) -/
  hup : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ v : Fin K.d → ℝ,
    nsq ((Real.exp h • S.A (S.out N j (j + h) ω)) *ᵥ v) ≤ (K.C * Real.exp (2 * h)) ^ 2 * nsq v
  /-- (G) the Jacobian constant across gaps -/
  Cj : ℝ
  /-- (G) -/
  hCj : 0 < Cj
  /-- (G) "`J ≤ (Ce^l)^{dim V}`" (tex 3925), for `L = e^l A` (as in `gap_count`) -/
  hjac : ∀ N j l ω, h < l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    Real.sqrt (gramDet (Real.exp l • S.A (S.out N j (j + l) ω))) ≤ (Cj * Real.exp (2 * l)) ^ K.d
  /-- (G) "Current row membership gives the radius bound in the whole patch" (tex 3795);
  "All current rows are in this ball, up to a compact factor" (tex 3922): candidates with the
  same message have second rows within `C₀ ρ_b` -/
  hrad : ∀ N j ω ω', ω ∈ S.Ret N j → ω' ∈ S.Ret N j → S.msg N j ω = S.msg N j ω' →
    nsq (S.y N j ω - S.y N j ω') ≤ (K.C₀ * K.ρb) ^ 2
  /-- (G) Convention 7.1, as used in Lemma 9.4: "By Convention 7.1 the actual transport at
  `(x_c, z)` in these fixed frames is `A_i`.  Thus all indices at `z` have the same matrix `A`"
  (tex 3767–3769) -/
  hcont : ∀ N j l ω ω', h ≤ l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    ω' ∈ S.Ret N j ∩ S.Ret N (j + l) → S.msg N j ω = S.msg N j ω' → ∀ x : Fin K.d → ℝ,
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ (x - S.y N j ω)) ≤ (K.a₀ * K.ρb) ^ 2 →
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ (x - S.y N j ω')) ≤ (K.a₀ * K.ρb) ^ 2 →
    Real.exp l • S.A (S.out N j (j + l) ω) = Real.exp l • S.A (S.out N j (j + l) ω')
  /-- (G) -/
  Cks : ℝ
  /-- (G) "For each matrix allowed by the row estimate there are `O(1+h)` next scale
  indices" (tex 3910); finitely many patches.  For one current message (the count is inside
  Lemma 9.3, tex 3693–3696; without it the bound fails, since `W_j` is unbounded on `Ret N j`). -/
  hkey_rest : ∀ N j (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + h)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + h) ω) = S.A (S.out N j (j + h) ω')) →
    ((T.image fun ω => key (S.msgOf (S.out N j (j + h) ω))).card : ℝ) ≤ Cks * (1 + h)
  /-- (G) -/
  Ckl : ℝ
  /-- (G) "For each matrix and next patch there are `O(1+l)` scale indices, by the quotient
  norm bounds" (tex 3929); for one current message, as `hkey_rest` -/
  hkey_gap : ∀ N j l (T : Finset S.X), h < l →
    (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω')) →
    ((T.image fun ω => key (S.msgOf (S.out N j (j + l) ω))).card : ℝ) ≤ Ckl * (1 + l)
  /-- (G) -/
  Rg : ℝ
  /-- (G) -/
  hRg : 0 ≤ Rg
  /-- (G) "the projected planes have diameter at most `O(e^{4l})` in units of their new mesh
  ... Smooth graph coordinates on the fixed patches give the corresponding bounds on occupied
  cells" (tex 3933–3937) -/
  hnear_gap : ∀ N j l (T : Finset S.X), h < l →
    (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω')) →
    ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ T, key (S.msgOf (S.out N j (j + l) ω)) = k →
      ∀ i, |z (S.msgOf (S.out N j (j + l) ω)) i - ctr i| ≤ Rg * Real.exp (4 * l) * r k
  /-- (D) keys of an initialization: the initial cells "sent outright" (tex 3943) -/
  β : Type
  [dβ : DecidableEq β]
  /-- (D) -/
  nI : ℕ
  /-- (D) -/
  keyI : S.O → β
  /-- (D) the coordinates of the two terminal rows -/
  zt : S.O → Fin nI → ℝ
  /-- (D) -/
  cr : ℝ
  /-- (D) -/
  hcr : 0 < cr
  /-- (D + G, Convention 7.1) "subdivide the two terminal rows at scale `O(e^{-2l})` to
  specify the first matrix by continuation" (tex 3943–3945) -/
  hinit_code : ∀ l : ℕ, ∀ o o', keyI o = keyI o' →
    bin (cr * Real.exp (-(2 * l))) (zt o) = bin (cr * Real.exp (-(2 * l))) (zt o') → o = o'
  /-- (G) -/
  Cst : ℝ
  /-- (G) -/
  Bk : ℝ
  /-- (G) "send the initial cells outright ... This costs the same linear rate, plus a fixed
  parameter cost once.  The plane depths are `O(l+1)` on the compact bounds" (tex 3943–3947) -/
  hkeyI : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
    ((T.image fun ω => keyI (S.init N l ω)).card : ℝ) ≤ Cst * (1 + l) * Real.exp (Bk * l)
  /-- (G) -/
  ctrI : Fin nI → ℝ
  /-- (G) -/
  Rt : ℝ
  /-- (G) -/
  hRt : 0 ≤ Rt
  /-- (G) the terminal rows lie in a fixed compact box ("compact inner boxes strictly inside
  enlarged conical charts", tex 2848) -/
  hbox : ∀ N l, ∀ ω ∈ S.Ret N l, ∀ i, |zt (S.init N l ω) i - ctrI i| ≤ Rt

attribute [instance] ChartGrid.dα ChartGrid.dβ

namespace ChartGrid

variable {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {h : ℕ} (G : ChartGrid S h)

/-- **The field `hgapc`** ("Gaps and parameters", tex 3920–3941): `gap_count` (Lemma 9.4 with
`R = V` and the cell count) fed by the chart grid.  Hypotheses `hB`, `hq`, `hCgap` (D, order of
choices): the constants of the experiment are fixed after those of the grid ("One can increase
`B, q` using dimension alone"). -/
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
  refine (gap_count (S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + l)) (S.msg N j) m (S.out N j (j + l))
    S.A (S.y N j) S.msgOf G.key G.z G.r G.hr l K.hρb K.ha₀ K.ha₀' K.hC K.hC₀ G.hCj G.hRg hB hq
    G.hout_code G.hmsg_code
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

/-- **The field `hinitc`** (tex 3943–3947): `init_count` fed by the chart grid, with
`C_* = C_st (2R_t/c_r + 2)^{n_I}`. -/
theorem hinitc (hB : G.Bk + 2 * G.nI ≤ K.B) (hq : 1 ≤ K.q) :
    ∀ N ζ l, {o | ∃ ω ∈ S.Lab ζ ∩ S.Ret N l, S.init N l ω = o}.encard ≤
      ENNReal.ofReal (G.Cst * (2 * G.Rt / G.cr + 2) ^ G.nI * (1 + l) ^ K.q *
        Real.exp (K.B * l)) := by
  classical
  intro N ζ l
  exact init_count (S.Lab ζ ∩ S.Ret N l) (S.init N l) G.keyI G.zt l G.hcr G.hRt hB hq
    (G.hinit_code l) (fun T hT => G.hkeyI N l T fun ω hω => (hT ω hω).2) G.ctrI
    (fun ω hω => G.hbox N l ω hω.2)

/-- **The field `hrest`** ("Ordinary successor count", tex 3905–3916): `rest_count` fed by the
chart grid.  Hypothesis `hnear` (Lemma 9.6, `dist_transport_le`, with G: smooth graph coordinates):
"For a fixed partner label and a fixed block matrix, `AE'` is a single linear image ... all
occupied successor planes are within twice that bound of one another, for a given next patch and
scale bin" (tex 3862–3864); `hCrest` (D, order of choices). -/
theorem hrest {R : ℝ} (hR : 0 ≤ R) (hCrest : G.Cks * (2 * R + 2) ^ G.n ≤ K.Crest)
    (hnear : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin G.n → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) i - ctr i| ≤ R * G.r k) :
    ∀ N ζ j m (T : Finset S.X),
      (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
      Set.InjOn (S.out N j (j + h)) T →
      (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + h) ω) = S.A (S.out N j (j + h) ω')) →
      ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) → (T.card : ℝ) ≤ K.Crest * (1 + h) := by
  classical
  intro N ζ j m T hT hinj hA
  have h1 := rest_count (S.κ N ζ j m)
    (fun ω => ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) (S.out N j (j + h))
    (S.Suc N j) S.A S.msgOf G.key G.z G.r G.hr hR G.hout_code G.hmsg_code
    (fun T' hT' hA' => G.hkey_rest N j T' (fun ω hω => ⟨(hT' ω hω).1.1.2, (hT' ω hω).1.2⟩)
      (fun ω hω ω' hω' => by rw [(hT' ω hω).2, (hT' ω' hω').2]) hA')
    (hnear N ζ j m) T hT hinj hA
  filter_upwards [h1] with a ha hsuc
  have := ha hsuc
  have h2 : 0 ≤ 1 + (h : ℝ) := by positivity
  nlinarith

/-- **The plane inputs of Lemma 9.4 at the ordinary steps**, for a finite list of candidates with
distinct matrices successful with one partner: a reference point `b = y_0` and plane `R = D_0`
("choose one source as reference, with `b = y_0` and `R = D_0`", tex 3794–3795), the row forecast
of Lemma 8.8 through success ("The two graph cells give `gap(D_i,R) ≪ cD_j + c_r d` ... restrict to
late visits where this bound is at most `ρ_b e^{-4h}`", tex 3796–3800), and the data of Remark 9.5
with the Jacobian at good blocks ("Require `Jac(A_i|_{D_i}) ≪ e^{(-Λ+ε)h}` at good blocks, using
the backward estimates", tex 3793). -/
def PlaneInput (lamJ γ : ℝ) : Prop :=
  ∀ N ζ j m (T : Finset S.X),
    (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    Set.InjOn (fun ω => S.A (S.out N j (j + h) ω)) T →
    ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (T.Nonempty → ∃ ω₀ ∈ T, b = S.y N j ω₀) ∧
        ∀ ω ∈ T,
          (∃ w : Fin K.m → ℝ, nsq (b + Q *ᵥ w - S.y N j ω) ≤
            (K.C₀ * K.ρb * Real.exp (-(4 * h))) ^ 2) ∧
          ∃ (Pi Ni : Matrix (Fin K.d) (Fin K.m) ℝ) (G : Matrix (Fin K.m) (Fin K.m) ℝ)
            (an bn η : ℝ), Pi.transpose * Pi = 1 ∧ Pi.transpose * Ni = 0 ∧ 0 ≤ an ∧ 0 ≤ bn ∧
            0 ≤ η ∧
            (∀ v : Fin K.d → ℝ, nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ an ^ 2 * nsq v) ∧
            (∀ v : Fin K.d → ℝ, nsq v ≤ bn ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)) ∧
            (∀ w : Fin K.m → ℝ, nsq (Ni *ᵥ w) ≤ η ^ 2 * nsq w) ∧
            an * bn * η ≤ 1 ∧ Pi + Ni = Q * G ∧
            Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Pi)) ≤
              K.KJ * Real.exp ((-lamJ + γ) * h)

include G in
/-- **The field `hpack`**: `PackRow` and `PackCont` (Lemma 9.4 at the ordinary steps).  The chart
norms, the radius bound and Convention 7.1 come from the chart grid (G); the plane distance and
Remark 9.5 from `PlaneInput`. -/
theorem hpack {lamJ γ : ℝ} (hplane : PlaneInput (S := S) (h := h) lamJ γ) :
    ∀ N ζ j m (T : Finset S.X),
    (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    Set.InjOn (fun ω => S.A (S.out N j (j + h) ω)) T →
    ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (∀ ω ∈ T, PackRow K.ρb K.C K.C₀ K.KJ lamJ γ h Q b (S.A (S.out N j (j + h) ω))
          (S.y N j ω)) ∧
        ∀ ω ∈ T, ∀ ω' ∈ T, PackCont K.ρb K.a₀ h Q b (S.A (S.out N j (j + h) ω))
          (S.A (S.out N j (j + h) ω')) (S.y N j ω) (S.y N j ω') := by
  intro N ζ j m T hT hinj
  filter_upwards [hplane N ζ j m T hT hinj] with a ha hsuc
  obtain ⟨Q, b, hQ, hb, hcl⟩ := ha hsuc
  have hRet : ∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + h) := fun ω hω =>
    ⟨(hT ω hω).1.1.2, (hT ω hω).1.2⟩
  refine ⟨Q, b, hQ, fun ω hω => ⟨G.hinv N j h ω le_rfl (hRet ω hω), ?_,
    G.hup N j ω (hRet ω hω), (hcl ω hω).1, (hcl ω hω).2⟩, ?_⟩
  · obtain ⟨ω₀, hω₀, rfl⟩ := hb ⟨ω, hω⟩
    exact G.hrad N j ω ω₀ (hRet ω hω).1 (hRet ω₀ hω₀).1 (by rw [(hT ω hω).2, (hT ω₀ hω₀).2])
  · intro ω hω ω' hω' w h1 h2
    exact G.hcont N j h ω ω' le_rfl (hRet ω hω) (hRet ω' hω')
      (by rw [(hT ω hω).2, (hT ω' hω').2]) (b + Q *ᵥ w) h1 h2

end ChartGrid

end Grid

/-! ## 2. Retained compact sets -/

section Retained

variable {X Y : Type*} [MeasurableSpace X]

/-- a uniform bound summed over `1 ≤ j ≤ N` -/
theorem sum_le_of_le {f : ℕ → ℝ≥0∞} {ε : ℝ≥0∞} (hf : ∀ j, f j ≤ ε) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, f j ≤ N * ε := by
  calc ∑ j ∈ Finset.Icc 1 N, f j ≤ ∑ _j ∈ Finset.Icc 1 N, ε := Finset.sum_le_sum fun j _ => hf j
    _ = N * ε := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

variable [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

end Retained

/-! ## 3. Lemma 7.17: Lusin's theorem and the case `r = 1`, `α < 0` -/

section Lusin

/-- **Lusin's theorem** (not in this Mathlib): a measurable map from a Polish space with a finite
Borel measure to a second countable space is continuous on a compact set of almost full mass.
Proof: closed (compact) inner approximations of `f⁻¹ U` and of its complement for each basic
open `U`, with summable errors, then tightness. -/
theorem exists_isCompact_continuousOn {Z X : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure Z) [IsFiniteMeasure ν]
    {f : Z → X} (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, IsCompact K ∧ ν Kᶜ < ε ∧ ContinuousOn f K := by
  set b := TopologicalSpace.countableBasis X with hbdef
  have hb : TopologicalSpace.IsTopologicalBasis b := TopologicalSpace.isBasis_countableBasis X
  have hbc : Countable b := (TopologicalSpace.countable_countableBasis X).to_subtype
  have hε4 : ε / 4 ≠ 0 := by simp [hε]
  obtain ⟨δ, hδ0, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε4 b
  have hA : ∀ U : b, MeasurableSet (f ⁻¹' (U : Set X)) := fun U =>
    hf (hb.isOpen U.2).measurableSet
  -- compact (hence closed) inner approximations of `f⁻¹ U` and of its complement
  have hF : ∀ U : b, ∃ F, F ⊆ f ⁻¹' (U : Set X) ∧ IsCompact F ∧
      ν (f ⁻¹' (U : Set X) \ F) < δ U := by
    intro U
    obtain ⟨F, hFA, hFc, hlt⟩ := (hA U).exists_isCompact_lt_add (measure_ne_top ν _)
      (hδ0 U).ne'
    refine ⟨F, hFA, hFc, ?_⟩
    rw [measure_sdiff hFA hFc.measurableSet.nullMeasurableSet (measure_ne_top ν _)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hFA) (by rw [add_comm]; exact hlt)
  have hG : ∀ U : b, ∃ G, G ⊆ (f ⁻¹' (U : Set X))ᶜ ∧ IsCompact G ∧
      ν ((f ⁻¹' (U : Set X))ᶜ \ G) < δ U := by
    intro U
    obtain ⟨G, hGA, hGc, hlt⟩ := (hA U).compl.exists_isCompact_lt_add (measure_ne_top ν _)
      (hδ0 U).ne'
    refine ⟨G, hGA, hGc, ?_⟩
    rw [measure_sdiff hGA hGc.measurableSet.nullMeasurableSet (measure_ne_top ν _)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hGA) (by rw [add_comm]; exact hlt)
  choose F hFA hFc hFl using hF
  choose G hGA hGc hGl using hG
  set C : Set Z := ⋂ U : b, (F U ∪ G U) with hC
  have hCc : IsClosed C := isClosed_iInter fun U => (hFc U).isClosed.union (hGc U).isClosed
  have hCcompl : ν Cᶜ ≤ ε / 2 := by
    have hsub : Cᶜ ⊆ ⋃ U : b, ((f ⁻¹' (U : Set X) \ F U) ∪ ((f ⁻¹' (U : Set X))ᶜ \ G U)) := by
      intro x hx
      simp only [hC, compl_iInter, mem_iUnion, mem_compl_iff, mem_union, not_or] at hx
      obtain ⟨U, hxF, hxG⟩ := hx
      refine mem_iUnion.2 ⟨U, ?_⟩
      by_cases hxU : x ∈ f ⁻¹' (U : Set X)
      · exact Or.inl ⟨hxU, hxF⟩
      · exact Or.inr ⟨hxU, hxG⟩
    calc ν Cᶜ ≤ ∑' U : b, ν ((f ⁻¹' (U : Set X) \ F U) ∪ ((f ⁻¹' (U : Set X))ᶜ \ G U)) :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' U : b, (δ U + δ U) := by
          gcongr with U
          exact (measure_union_le _ _).trans (add_le_add (hFl U).le (hGl U).le)
      _ = 2 * ∑' U : b, δ U := by rw [tsum_add, two_mul]
      _ ≤ 2 * (ε / 4) := by gcongr
      _ = ε / 2 := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  -- a compact set of almost full mass
  have hε2 : ε / 2 ≠ 0 := by simp [hε]
  obtain ⟨K₀, -, hK₀c, hK₀⟩ := MeasurableSet.univ.exists_isCompact_lt_add (μ := ν)
    (measure_ne_top ν _) hε2
  have hK₀compl : ν K₀ᶜ < ε / 2 := by
    have e : K₀ᶜ = univ \ K₀ := by ext; simp
    rw [e, measure_sdiff (subset_univ _) hK₀c.measurableSet.nullMeasurableSet
      (measure_ne_top ν _)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono (subset_univ _)) (by rw [add_comm]; exact hK₀)
  refine ⟨K₀ ∩ C, hK₀c.inter_right hCc, ?_, ?_⟩
  · rw [compl_inter]
    calc ν (K₀ᶜ ∪ Cᶜ) ≤ ν K₀ᶜ + ν Cᶜ := measure_union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_of_lt_of_le (by simp) hK₀compl hCcompl
      _ = ε := ENNReal.add_halves ε
  · rw [continuousOn_iff_continuous_domRestrict, hb.continuous_iff]
    intro U hU
    have he : (K₀ ∩ C).domRestrict f ⁻¹' U = Subtype.val ⁻¹' (G ⟨U, hU⟩)ᶜ := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, domRestrict_apply, mem_compl_iff]
      constructor
      · intro hxU hxG
        exact hGA ⟨U, hU⟩ hxG hxU
      · intro hxG
        have hxC : x ∈ F ⟨U, hU⟩ ∪ G ⟨U, hU⟩ := mem_iInter.1 hx.2 ⟨U, hU⟩
        rcases hxC with h1 | h1
        · exact hFA ⟨U, hU⟩ h1
        · exact absurd h1 hxG
    rw [he]
    exact continuous_subtypeVal.isOpen_preimage _ (hGc _).isClosed.isOpen_compl

/-- Lusin's theorem inside a measurable set of finite mass. -/
theorem exists_isCompact_subset_continuousOn {Z X : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure Z) {s : Set Z}
    (hs : MeasurableSet s) (hνs : ν s ≠ ∞) {f : Z → X} (hf : Measurable f) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ K ⊆ s, IsCompact K ∧ ν (s \ K) < ε ∧ ContinuousOn f K := by
  have : IsFiniteMeasure (ν.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hνs.lt_top⟩
  have hε2 : ε / 2 ≠ 0 := by simp [hε]
  obtain ⟨K₁, hK₁c, hK₁, hcont⟩ := exists_isCompact_continuousOn (ν.restrict s) hf hε2
  obtain ⟨K₂, hK₂s, hK₂c, hK₂⟩ := hs.exists_isCompact_lt_add hνs hε2
  refine ⟨K₁ ∩ K₂, inter_subset_right.trans hK₂s, hK₁c.inter hK₂c, ?_,
    hcont.mono inter_subset_left⟩
  have h1 : ν (s \ K₁) < ε / 2 := by
    rwa [Measure.restrict_apply hK₁c.measurableSet.compl, inter_comm, ← sdiff_eq] at hK₁
  have h2 : ν (s \ K₂) < ε / 2 := by
    rw [measure_sdiff hK₂s hK₂c.measurableSet.nullMeasurableSet
      (ne_top_of_le_ne_top hνs (measure_mono hK₂s))]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hK₂s) (by rw [add_comm]; exact hK₂)
  calc ν (s \ (K₁ ∩ K₂)) = ν ((s \ K₁) ∪ (s \ K₂)) := by rw [sdiff_inter]
    _ ≤ ν (s \ K₁) + ν (s \ K₂) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h1 h2
    _ = ε := ENNReal.add_halves ε

/-- **Lemma 7.17, the field with `r = 1`, `α < 0`** (tex 2813–2830), with the step "Choose a
compact subset of positive mass on which this limit map is continuous" (Lusin) **proved**.
Compared with `LocalSymmetries.false_of_field_one_neg`, the compact set `E` and the compact
image `N` are not hypotheses: `E₀` is the "positive inner mass where `|ξ_j|/|α| + ‖ζ_j‖` is
smaller than the margin" (a measurable set of positive finite mass), `qinf` is measurable (D),
and the geometric input is only that the image of `E₀` lies in a `μ`-null set `Snull` (G: "Its
image is null for the affine measure ... The compact image remains null on projection").  All
other hypotheses are those of `false_of_field_one_neg`, with the same classification. -/
theorem false_of_field_one_neg_lusin {Z X : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ρ : ℕ → Measure Z) (μ : Measure X) [IsFiniteMeasure μ] [μ.OuterRegular]
    (ηX : ℕ → Measure X) [∀ k, IsFiniteMeasure (ηX k)]
    (π : Z → X) (hπ : Measurable π) {α : ℝ} (hα : α < 0)
    (P : ℕ → Z → Z) (hP : ∀ L, Measurable (P L)) (qinf : Z → X) (hq : Measurable qinf)
    (ξ ζn : Z → ℝ) (I O E₀ : Set Z) (j : ℕ) (Snull : Set X) {δ : ℝ}
    (hζ : ∀ x, 0 ≤ ζn x)
    (hE : MeasurableSet E₀) (hEI : E₀ ⊆ I) (hE0 : ρ j E₀ ≠ 0) (hEtop : ρ j E₀ ≠ ∞)
    (hEδ : ∀ x ∈ E₀, |ξ x| / |α| + ζn x < δ)
    (hmargin : ∀ L : ℕ, 1 ≤ L → ∀ x ∈ I,
      |fInt α L| * |ξ x| + |fInt (-1) L| * ζn x < δ → P L x ∈ O)
    (hPL : ∀ L : ℕ, 1 ≤ L → ∀ F : Set Z, MeasurableSet F → F ⊆ I →
      ρ (j + L) (P L '' F) = ρ j F)
    (hproj : ∀ k, ∀ B : Set X, MeasurableSet B → ρ k (O ∩ π ⁻¹' B) ≤ ηX k B)
    (havg : ∀ φ : CompactlySupportedContinuousMap X ℝ, (∀ x, 0 ≤ φ x) → Tendsto (fun n : ℕ =>
      (n : ℝ)⁻¹ * ∑ L ∈ Finset.range n, ∫ x, φ x ∂(ηX (j + (L + 1)))) atTop (𝓝 (∫ x, φ x ∂μ)))
    (hlim : ∀ x ∈ E₀, Tendsto (fun L : ℕ => π (P L x)) atTop (𝓝 (qinf x)))
    (hnull : μ Snull = 0) (hqS : ∀ x ∈ E₀, qinf x ∈ Snull) : False := by
  obtain ⟨K, hKE, hKc, hKlt, hcont⟩ :=
    exists_isCompact_subset_continuousOn (ρ j) hE hEtop hq hE0
  have hK0 : ρ j K ≠ 0 := by
    intro h0
    have : ρ j E₀ ≤ ρ j (E₀ \ K) := by
      calc ρ j E₀ ≤ ρ j (E₀ \ K) + ρ j K := by
            calc ρ j E₀ ≤ ρ j ((E₀ \ K) ∪ K) := measure_mono (by
                  intro x hx; by_cases hxK : x ∈ K <;> simp [hx, hxK])
              _ ≤ _ := measure_union_le _ _
        _ = ρ j (E₀ \ K) := by rw [h0, add_zero]
    exact absurd hKlt (not_lt.2 this)
  exact false_of_field_one_neg ρ μ ηX π hπ hα P hP qinf ξ ζn I O K j (qinf '' K)
    hζ hKc.measurableSet (hKE.trans hEI) hK0 (ne_top_of_le_ne_top hEtop (measure_mono hKE))
    (fun x hx => hEδ x (hKE hx)) hmargin hPL hproj havg (fun x hx => hlim x (hKE hx))
    (hKc.image_of_continuousOn hcont)
    (measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hqS x (hKE hx)) hnull)
    (fun x hx => mem_image_of_mem _ hx)

end Lusin

/-! ## 4. Lemma 7.17: the algebra is a.e. constant, measurable basis -/

section Algebra

/-- **Minimizing a series of violations over a compact set is measurable** (tex 2735–2740:
"Minimizing a summable series of bounded violations on closed rational balls detects intersection
with these balls"): if `G x F ≥ 0` is measurable in `x` and continuous in `F`, then
`{x | ∃ F ∈ K, G x F = 0}` is measurable for compact `K` (countable dense subset of `K` and
sequential compactness). -/
theorem measurableSet_exists_zero {Ω P : Type*} [MeasurableSpace Ω] [PseudoMetricSpace P]
    [SecondCountableTopology P] (G : Ω → P → ℝ) (hGm : ∀ F, Measurable fun x => G x F)
    (hGc : ∀ x, Continuous (G x)) (hG0 : ∀ x F, 0 ≤ G x F) {K : Set P} (hK : IsCompact K) :
    MeasurableSet {x | ∃ F ∈ K, G x F = 0} := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
  have he : {x | ∃ F ∈ K, G x F = 0} =
      ⋂ n : ℕ, ⋃ d ∈ D, {x | G x (d : P) < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨F, hFK, hF0⟩ n
      have hopen : IsOpen ((fun F' : K => G x F') ⁻¹' Iio (1 / ((n : ℝ) + 1))) :=
        isOpen_Iio.preimage ((hGc x).comp continuous_subtypeVal)
      obtain ⟨d, hdD, hdU⟩ := hDd.exists_mem_open hopen ⟨⟨F, hFK⟩, by
        show G x F < 1 / ((n : ℝ) + 1); rw [hF0]; exact Nat.one_div_pos_of_nat⟩
      exact ⟨d, hdD, hdU⟩
    · intro h
      choose d hdD hd using h
      obtain ⟨F, hFK, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => ((d n : K) : P))
        (fun n => (d n).2)
      refine ⟨F, hFK, ?_⟩
      have h1 : Tendsto (fun n => G x (d (φ n))) atTop (𝓝 (G x F)) := ((hGc x).tendsto F).comp hlim
      have h2 : Tendsto (fun n => G x (d (φ n))) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (fun n => hG0 x _)
          (fun n => (hd (φ n)).le)
      exact tendsto_nhds_unique h1 h2
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hDc fun d _ =>
    measurableSet_lt (hGm _) measurable_const

/-- closed sets are determined by which closed balls with centers in a dense set and rational
radii they meet ("detects intersection with these balls") -/
theorem subset_of_ball_tests {P : Type*} [PseudoMetricSpace P] {D : Set P} (hD : Dense D)
    {S S' : Set P} (hS' : IsClosed S')
    (h : ∀ q ∈ D, ∀ r : ℚ, (S ∩ closedBall q r).Nonempty → (S' ∩ closedBall q r).Nonempty) :
    S ⊆ S' := by
  intro x hx
  by_contra hx'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS'.isOpen_compl x hx'
  obtain ⟨q, hqD, hq⟩ := hD.exists_dist_lt x (show 0 < ε / 3 by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 3 < 2 * ε / 3 by linarith)
  obtain ⟨y, hyS', hy⟩ := h q hqD r ⟨x, hx, by
    rw [mem_closedBall]; linarith⟩
  have : y ∈ ball x ε := by
    rw [mem_ball]
    rw [mem_closedBall] at hy
    calc dist y x ≤ dist y q + dist q x := dist_triangle _ _ _
      _ < ε := by rw [dist_comm q x]; linarith
  exact hball this hyS'

/-- **A closed-set-valued invariant map with measurable ball tests is a.e. constant.**  `h01`
is the zero–one law of an ergodic measure for the invariant sets (`Inv`); each ball test is an
invariant measurable set, hence a.e. constant, and countably many tests determine the set. -/
theorem ae_eq_of_ball_tests {Ω P : Type*} [MeasurableSpace Ω] [PseudoMetricSpace P]
    [SecondCountableTopology P] (ν : Measure Ω) (Inv : Set Ω → Prop)
    (h01 : ∀ T, MeasurableSet T → Inv T → (∀ᵐ x ∂ν, x ∈ T) ∨ (∀ᵐ x ∂ν, x ∉ T))
    (S : Ω → Set P) (hS : ∀ x, IsClosed (S x))
    (hm : ∀ (q : P) (r : ℝ), MeasurableSet {x | (S x ∩ closedBall q r).Nonempty})
    (hinv : ∀ (q : P) (r : ℝ), Inv {x | (S x ∩ closedBall q r).Nonempty}) (hν : ν ≠ 0) :
    ∃ x₀, ∀ᵐ x ∂ν, S x = S x₀ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense P
  have : Countable D := hDc.to_subtype
  set T : D × ℚ → Set Ω := fun i => {x | (S x ∩ closedBall (i.1 : P) (i.2 : ℝ)).Nonempty}
    with hT
  have hall : ∀ᵐ x ∂ν, ∀ i, (x ∈ T i ↔ ∀ᵐ x' ∂ν, x' ∈ T i) := by
    rw [ae_all_iff]
    intro i
    rcases h01 (T i) (hm _ _) (hinv _ _) with h | h
    · exact h.mono fun x hx => iff_of_true hx h
    · by_cases hc : ∀ᵐ x' ∂ν, x' ∈ T i
      · filter_upwards [h, hc] with x h1 h2 using absurd h2 h1
      · exact h.mono fun x hx => iff_of_false hx hc
  have : (ae ν).NeBot := ae_neBot.2 hν
  obtain ⟨x₀, hx₀⟩ := hall.exists
  refine ⟨x₀, hall.mono fun x hx => ?_⟩
  have key : ∀ q ∈ D, ∀ r : ℚ, ((S x ∩ closedBall q r).Nonempty ↔
      (S x₀ ∩ closedBall q r).Nonempty) := fun q hq r =>
    (hx (⟨q, hq⟩, r)).trans (hx₀ (⟨q, hq⟩, r)).symm
  exact (subset_of_ball_tests hDd (hS x₀) fun q hq r => (key q hq r).1).antisymm
    (subset_of_ball_tests hDd (hS x) fun q hq r => (key q hq r).2)

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- the projection `(r, α, B, D) ↦ (r, α)` of the coefficients of a field
`(r, αt + B, -rz + D)` (tex 2722) -/
def prRA : (ℝ × ℝ × ℝ × Q) →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ _).prod ((LinearMap.fst ℝ ℝ _).comp (LinearMap.snd ℝ ℝ _))

@[simp] lemma prRA_apply (F : ℝ × ℝ × ℝ × Q) : prRA F = (F.1, F.2.1) := rfl

lemma continuous_prRA : Continuous (prRA : (ℝ × ℝ × ℝ × Q) → ℝ × ℝ) :=
  continuous_fst.prodMk (continuous_fst.comp continuous_snd)

variable [FiniteDimensional ℝ Q]

/-- zero sets over closed sets are measurable (σ-compactness) -/
theorem measurableSet_exists_zero_of_isClosed {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → (ℝ × ℝ × ℝ × Q) → ℝ) (hGm : ∀ F, Measurable fun x => G x F)
    (hGc : ∀ x, Continuous (G x)) (hG0 : ∀ x F, 0 ≤ G x F) {C : Set (ℝ × ℝ × ℝ × Q)}
    (hC : IsClosed C) : MeasurableSet {x | ∃ F ∈ C, G x F = 0} := by
  have he : {x | ∃ F ∈ C, G x F = 0} =
      ⋃ n : ℕ, {x | ∃ F ∈ C ∩ closedBall 0 n, G x F = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨F, hF, h0⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖F‖
      exact ⟨n, F, ⟨hF, hn⟩, h0⟩
    · rintro ⟨n, F, ⟨hF, -⟩, h0⟩
      exact ⟨F, hF, h0⟩
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_exists_zero G hGm hGc hG0 ((isCompact_closedBall 0 _).inter_left hC)

/-- the ball tests of the projected algebra are measurable -/
theorem measurableSet_projAlg_meets {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → (ℝ × ℝ × ℝ × Q) → ℝ) (hGm : ∀ F, Measurable fun x => G x F)
    (hGc : ∀ x, Continuous (G x)) (hG0 : ∀ x F, 0 ≤ G x F)
    (alg : Ω → Submodule ℝ (ℝ × ℝ × ℝ × Q)) (halg : ∀ x, (alg x : Set _) = {F | G x F = 0})
    (q : ℝ × ℝ) (r : ℝ) :
    MeasurableSet {x | (((alg x).map prRA : Set (ℝ × ℝ)) ∩ closedBall q r).Nonempty} := by
  have he : {x | (((alg x).map prRA : Set (ℝ × ℝ)) ∩ closedBall q r).Nonempty} =
      {x | ∃ F ∈ prRA ⁻¹' closedBall q r, G x F = 0} := by
    ext x
    simp only [mem_ofPred_eq, Submodule.map_coe, mem_preimage]
    constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, hb⟩
      have : F ∈ (alg x : Set _) := hF
      rw [halg] at this
      exact ⟨F, hb, this⟩
    · rintro ⟨F, hb, h0⟩
      have : F ∈ (alg x : Set _) := by rw [halg]; exact h0
      exact ⟨_, ⟨F, this, rfl⟩, hb⟩
  rw [he]
  exact measurableSet_exists_zero_of_isClosed G hGm hGc hG0
    (isClosed_closedBall.preimage continuous_prRA)

/-- **Lemma 7.17, "The algebra is measurable in the ray ... Since `U` acts within the free
directions, it is constant almost surely, by ergodicity of `η`"** (tex 2735–2742).  The algebra at
a center `x` is the zero set of a series of violations `G x` (D: "Test invariance of the flows at
rational parameters by cross multiplication on a countable determining family of compactly
supported test functions.  The resulting equations are continuous in the coefficients"), a subspace
(D: Lie algebra of the closed ray stabilizer).  Hypotheses: `h01` (ergodicity of the label,
`Cover.lift_ae_or_of_invariant`); `hinv` (G: "The projected space is unchanged by (7.8) and by deck
changes", and `U` acts within the free directions).  Conclusion: the projection of the algebra to
the `(r, α)`-plane is a.e. one fixed subspace `W₀`. -/
theorem ae_eq_projAlg {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (Inv : Set Ω → Prop)
    (h01 : ∀ T, MeasurableSet T → Inv T → (∀ᵐ x ∂ν, x ∈ T) ∨ (∀ᵐ x ∂ν, x ∉ T))
    (G : Ω → (ℝ × ℝ × ℝ × Q) → ℝ) (hGm : ∀ F, Measurable fun x => G x F)
    (hGc : ∀ x, Continuous (G x)) (hG0 : ∀ x F, 0 ≤ G x F)
    (alg : Ω → Submodule ℝ (ℝ × ℝ × ℝ × Q)) (halg : ∀ x, (alg x : Set _) = {F | G x F = 0})
    (hinv : ∀ Pr : Submodule ℝ (ℝ × ℝ) → Prop, Inv {x | Pr ((alg x).map prRA)}) :
    ∃ W₀ : Submodule ℝ (ℝ × ℝ), ∀ᵐ x ∂ν, (alg x).map prRA = W₀ := by
  by_cases hν : ν = 0
  · exact ⟨⊥, by simp [hν]⟩
  obtain ⟨x₀, hx₀⟩ := ae_eq_of_ball_tests ν Inv h01 (fun x => ((alg x).map prRA : Set (ℝ × ℝ)))
    (fun x => Submodule.isClosed_of_finiteDimensional _)
    (measurableSet_projAlg_meets G hGm hGc hG0 alg halg)
    (fun q r => hinv fun W => ((W : Set (ℝ × ℝ)) ∩ closedBall q r).Nonempty) hν
  exact ⟨(alg x₀).map prRA, hx₀.mono fun x hx => SetLike.coe_injective hx⟩

/-- **"giving a measurable basis by nested balls and linear algebra ... Each vector has a unique
lift"** (tex 2739–2745): given the injectivity of the projection on the algebra (S: step "Structure
of the algebra"), the unique lift of a vector `v` of the projected algebra is a measurable function
of the center. With `ae_eq_projAlg`, a fixed basis of `W₀` thus lifts to a measurable basis of the
algebra at a.e. center. -/
theorem exists_measurable_lift [MeasurableSpace Q] [BorelSpace Q] {Ω : Type*} [MeasurableSpace Ω]
    (G : Ω → (ℝ × ℝ × ℝ × Q) → ℝ) (hGm : ∀ F, Measurable fun x => G x F)
    (hGc : ∀ x, Continuous (G x)) (hG0 : ∀ x F, 0 ≤ G x F)
    (alg : Ω → Submodule ℝ (ℝ × ℝ × ℝ × Q)) (halg : ∀ x, (alg x : Set _) = {F | G x F = 0})
    (hinj : ∀ x, Set.InjOn prRA (alg x : Set (ℝ × ℝ × ℝ × Q))) (v : ℝ × ℝ) :
    ∃ Fv : Ω → ℝ × ℝ × ℝ × Q, Measurable Fv ∧
      ∀ x, v ∈ (alg x).map prRA → Fv x ∈ alg x ∧ prRA (Fv x) = v := by
  classical
  have hmem : ∀ x F, F ∈ alg x ↔ G x F = 0 := fun x F => by
    rw [← SetLike.mem_coe, halg]; rfl
  set Fv : Ω → ℝ × ℝ × ℝ × Q := fun x =>
    if h : ∃ F ∈ alg x, prRA F = v then h.choose else 0 with hFv
  refine ⟨Fv, measurable_of_isClosed fun C hC => ?_, fun x hx => ?_⟩
  · have he : Fv ⁻¹' C = {x | ∃ F ∈ C ∩ prRA ⁻¹' {v}, G x F = 0} ∪
        ({x | ∃ F ∈ prRA ⁻¹' {v}, G x F = 0}ᶜ ∩ {_x | (0 : ℝ × ℝ × ℝ × Q) ∈ C}) := by
      ext x
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff,
        mem_singleton_iff, hFv]
      by_cases h : ∃ F ∈ alg x, prRA F = v
      · rw [dite_eq_left h]
        have h' : ∃ F, prRA F = v ∧ G x F = 0 :=
          ⟨h.choose, h.choose_spec.2, (hmem x _).1 h.choose_spec.1⟩
        constructor
        · intro hC'
          exact Or.inl ⟨h.choose, ⟨hC', h.choose_spec.2⟩, (hmem x _).1 h.choose_spec.1⟩
        · rintro (⟨F, ⟨hFC, hFv'⟩, h0⟩ | ⟨hno, -⟩)
          · have : F = h.choose := hinj x ((hmem x F).2 h0) h.choose_spec.1
              (hFv'.trans h.choose_spec.2.symm)
            rwa [← this]
          · exact absurd (by obtain ⟨F, h1, h2⟩ := h'; exact ⟨F, h1, h2⟩) hno
      · rw [dite_eq_right h]
        have h' : ¬ ∃ F, prRA F = v ∧ G x F = 0 := by
          rintro ⟨F, h1, h2⟩; exact h ⟨F, (hmem x F).2 h2, h1⟩
        constructor
        · intro hC'; exact Or.inr ⟨fun ⟨F, h1, h2⟩ => h' ⟨F, h1, h2⟩, hC'⟩
        · rintro (⟨F, ⟨-, h1⟩, h2⟩ | ⟨-, hC'⟩)
          · exact absurd ⟨F, h1, h2⟩ h'
          · exact hC'
    rw [he]
    refine (measurableSet_exists_zero_of_isClosed G hGm hGc hG0
      (hC.inter (isClosed_singleton.preimage continuous_prRA))).union
      ((measurableSet_exists_zero_of_isClosed G hGm hGc hG0
        (isClosed_singleton.preimage continuous_prRA)).compl.inter (MeasurableSet.const _))
  · have h : ∃ F ∈ alg x, prRA F = v := by
      obtain ⟨F, hF, hFv'⟩ := Submodule.mem_map.1 hx
      exact ⟨F, hF, hFv'⟩
    simp only [hFv, dite_eq_left h]
    exact h.choose_spec

end Algebra

end ExperimentCore

end RationalBilliards
