/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ForecastPatch

/-!
# Lemma 10.2 on the experiment of one patch

"every cube coordinate determines the point" (tex 2905–2906), so the rows of the comparison are
constructed from the section of the patch. `FlagRow`: what Lemma 5.7 and Corollary 5.9 give at the
source of a row; `GeoNum`: the bounds of the objects of a pair of labels in one cell (tex
4136–4168).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric Topology
open scoped ENNReal NNReal MatrixGroups InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open StageChartsV2 StageForecastV3 StageMixRelV9 ForecastWire DiscreteLoss
open MixedForecast MixedCase StratumMixed StageMixedV6 MixRel22 RelLists76 Sat9Mix Sat14Mix
open Sat8Mix

/-! ## 1. One row -/

/-- **What Lemma 5.7 and Corollary 5.9 give at the source of a row** (tex 4198–4213, 4237–4241; a
**theorem** at the retained sources, not an input).  `cJf C` is the slope constant of the plane
`Ê_ℓ + ℝ p̂` when `Ê_ℓ` has lifts bounded by `C`; `Bq` the bound of `q_j`. -/
structure FlagRow {Zs : Type} {n r p : ℕ} (RS : RowSpec Zs n r p)
    (IsJ0 : ℕ → Zs → (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop) (cJf : ℝ → ℝ) (Bq : ℝ)
    (jv : ℕ) (ω : Zs) (G : PairGeo n r) : Prop where
  nq : ∃ q, RS.IsN jv ω G q ∧ G.Ω G.pv q = 1 ∧ ‖q‖ ≤ Bq
  fl : ∀ Eh ≤ G.Dp, RS.IsE jv ω Eh → ∀ C : ℝ, 0 ≤ C → (∀ e ∈ Eh, ∀ k ∈ G.rad, ‖e‖ ≤ C * ‖e + k‖) →
    ∀ F : Matrix (Fin n)
      (Fin (Module.finrank ℝ (Eh ⊔ Submodule.span ℝ {G.pv} : Submodule ℝ (En n)))) ℝ,
    F.transpose * F = 1 →
    (∀ v : En n, v ∈ Eh ⊔ Submodule.span ℝ {G.pv} ↔ ∃ a, v = WithLp.toLp 2 (F *ᵥ a)) →
      IsJ0 jv ω _ F (cJf C)

/-- Classes: `hε₁`, `hsmall`, `hε` (C), `he₁` (C), `hcont`. **data for the correction at one
row**: `hε₁` needs the bound of `‖P_Y T‖` on the terminal truncations (tex 4196–4199), `hsmall`
with it the smallness of the correction, `hcont` the existence of the corrected partner (tex
3126–3155, 4269–4273; the equality of the matrices is proved); `Sat14Mix.RowCorr0` without the
normalization `Ω(p̂, q_j) = 1` and without the flag plane of the row (`FlagRow`) -/
structure RowCorr1 {n r : ℕ} (cJ : ℝ) (N : GrowNum) (jv : ℕ)
    (Cn : (En n ≃L[ℝ] En n) → En n → ℝ → Prop)
    (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n)
    (α d : ℝ) (xr q : En n) (e₁ : ℝ) (T : En n ≃L[ℝ] En n) where
  ε₁ : ℝ
  hε₁ : pytRate (N.Cd * N.Cv) ‖G.PY T‖ (‖G.Ω‖ * N.Cf) ‖G.z₀‖ N.CN
    (1 + 2 * ‖G.Ω‖ * ‖xr‖ * ‖G.y‖) cJ N.lam N.μr N.εr jv ≤ ε₁
  ε : ℝ
  hsmall : N.β jv * dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ * ‖projAlong G.Dp G.Npl‖ ≤ ε
  hε : ε < 1
  he₁ : (ε₁ * ‖G.H₀‖ + dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ * ‖projAlong G.Dp G.Npl‖ * (ε / (1 - ε))) *
    ‖xr‖ ≤ e₁
  hcont : ∀ v₀ : En n,
    v₀ = T.symm (G.PY T (T (graphMap G.H₀ Δ₀ α d (projAlong G.Dp G.Npl (xr + v₀))))) →
      Cn T v₀ (ε / (1 - ε) * ‖xr‖)

/-- Classes: `hιQ` (D), `corr`, `hσ` (C), `hτc` (C), `hτcr` (C), `hCu` (C), `hCw` (C), `hκ` (C),
`hακ` (C), `hlen` (G), `hs` (C). **The data for the graph tests.** The inequalities between numbers
(`hτc` to `hακ`, `hs`) are choices since every norm in them is bounded by a theorem, handed over in
`GeoNum`: `Sat14Mix.GraphRows0` (classes there) without the representatives `q_j` of the rows and
their bound; `cJf`, `Bq` are the constants of `FlagRow`, known before the rows. `Eh, CE` are
parameters: the plane `Ê_ℓ` of the rows, its inclusion in `D̃` and its slope bound are a theorem,
`Sat16Mix.exists_Eh`; `g₀` the lower bound of the generator `[p̂]_{D̄}`, a theorem,
`Sat16Mix.gen_src`. That the rows are in the unit cube (`hRc`) and the coordinates of `D̃` in the
cube (the parameter `Cb`; `Sat16Mix.basis_abs`) are proved too, and that the first direction of the
cube is `y` (`cy, hw0`; `Sat16Mix.first_dir`) -/
structure GraphRows1 (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (s : ℝ≥0∞) {n r : ℕ} {Zs : Type}
    (RS : RowSpec Zs n r p) (cJf : ℝ → ℝ) (Bq : ℝ) (Eh : Submodule ℝ (En n)) (CE g₀ Cb : ℝ)
    (N : GrowNum) (Ln0 : LnT Zs n r p) (jv : ℕ) (src : (Fin (p + 1) → ℝ) → Zs)
    (IsPar : Zs → Zs → Prop)
    (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (φ : En n →L[ℝ] ℝ) (x : En n) (g : En r)
    (x₀ : En n) (w : Fin (p + 1) → En n)
    (d α c cr τ Cu Cw : ℝ) {k M₀ : ℕ} {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin k → ℝ)}
    (CL : CoverList Ret dsp M₀ ζ) where
  ιQ : (Fin k → ℝ) →L[ℝ] En n
  hιQ : ∀ ξ, ιQ ξ ∈ Submodule.span ℝ {G.z₀} ⊔ G.Qp
  e₁ : ℝ
  ζ₀ : ℝ
  corr : ∀ t ∈ Ret, ∀ T, RS.IsT jv (src t) T → ∀ q, RS.IsN jv (src t) G q → G.Ω G.pv q = 1 →
    ‖q‖ ≤ Bq → Nonempty (RowCorr1 (cJf CE) N jv
      (fun T v₀ B₀ => Nonempty (ContRow RS jv IsPar G (src t) d (cubeRow x₀ w t) (ιQ (dsp t).2.2)
        (dsp t).1 e₁ ζ₀ (dispF G Δ₀ (cubeRow x₀ w t) q) T v₀ B₀)) G Δ₀ α d (cubeRow x₀ w t) q e₁ T)
  σ : ℝ
  hσ : 0 < σ
  hτc : σ * (1 + ‖φ‖ * ‖x‖) ≤ τ * c
  hτcr : σ * (1 + ‖φ‖ * ‖x‖) ≤ τ * cr
  hCu : σ * ‖x‖ / g₀ + (‖G.Ω‖ * (‖G.H₀‖ * rowB x₀ w) * Bq + (e₁ + ζ₀)) ≤ Cu * c
  hCw : σ * ‖x‖ + (‖Δ₀‖ * rowB x₀ w + (e₁ + ζ₀)) ≤ Cw * cr
  κ : ℝ
  hκ : 0 < κ
  hακ : 2 * (|α| * (‖G.Br G.pv‖ * (angC G CE (rowB x₀ w) * (‖G.H₀‖ * rowB x₀ w +
    (‖G.Ω‖ * (‖G.H₀‖ * rowB x₀ w) * Bq + (e₁ + ζ₀)) * ‖G.pv‖)))) ≤ κ
  δ : ℝ
  hlen : ∀ i ∈ CL.alts, Ln0 G Eh x₀ w (CL.As i) src ⟪G.z₀, ιQ (CL.ctr i).2.2⟫_ℝ κ δ
    (e₁ + (ζ₀ + ‖ιQ‖ * (2 * ζ)))
  hs : (M₀ : ℝ≥0∞) * max (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) *
      (e₁ + (ζ₀ + ‖ιQ‖ * (2 * ζ))) / (σ / Cb)))
      (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * κ / (σ / Cb)) + ENNReal.ofReal δ) ≤ s

/-- **The data of the graph tests with the representatives of the rows** (tex 4198–4213) -/
theorem GraphRows1.to0 {p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {s : ℝ≥0∞} {n r : ℕ} {Zs : Type}
    {RS : RowSpec Zs n r p} {IsJ0 : ℕ → Zs → (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop}
    {cJf : ℝ → ℝ} {Bq : ℝ} {Eh : Submodule ℝ (En n)} {CE g₀ Cb : ℝ}
    {N : GrowNum} {Ln0 : LnT Zs n r p} {jv : ℕ} {src : (Fin (p + 1) → ℝ) → Zs}
    {IsPar : Zs → Zs → Prop} {G : PairGeo n r} {Δ₀ : En n →L[ℝ] En n} {φ : En n →L[ℝ] ℝ}
    {x : En n} {g : En r} {x₀ : En n} {w : Fin (p + 1) → En n}
    {d α c cr τ Cu Cw : ℝ} {k M₀ : ℕ} {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin k → ℝ)}
    {CL : CoverList Ret dsp M₀ ζ}
    (R : GraphRows1 p Ret s RS cJf Bq Eh CE g₀ Cb N Ln0 jv src IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu
      Cw CL)
    (hw0 : ∃ c : ℝ, w 0 = c • G.y)
    (hbasis : ∀ v ∈ G.Dp, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
    (hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1) (hg₀ : 0 < g₀) (hg₀g : g₀ ≤ ‖g‖)
    (hEh : Eh ≤ G.Dp) (hCE0 : 0 ≤ CE) (hCE : ∀ e ∈ Eh, ∀ k ∈ G.rad, ‖e‖ ≤ CE * ‖e + k‖)
    (hEs : ∀ t ∈ Ret, RS.IsE jv (src t) Eh)
    (hcJ : ∀ C, 0 ≤ C → 0 < cJf C) (hF : ∀ t ∈ Ret, FlagRow RS IsJ0 cJf Bq jv (src t) G) :
    Nonempty (GraphRows0 p Ret s RS IsJ0 N Ln0 jv src IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL) :=
        by
  classical
  choose! q hq1 hq2 hq3 using fun t ht => (hF t ht).nq
  exact ⟨{ R with
    cy := hw0.choose
    hw0 := hw0.choose_spec
    hRc := hRc
    Cb := Cb
    hbasis := hbasis
    g₀ := g₀
    hg₀ := hg₀
    hg₀g := hg₀g
    Eh := Eh
    hEh := hEh
    CE := CE
    hCE0 := hCE0
    hCE := hCE
    hEs := hEs
    qr := q
    hqr := hq1
    Bq := Bq
    hqB := hq3
    corr := fun t ht T hT => by
      obtain ⟨C⟩ := R.corr t ht T hT _ (hq1 t ht) (hq2 t ht) (hq3 t ht)
      exact ⟨{ C with
        pyt :=
        { hqp := hq2 t ht
          cJ := cJf CE
          hcJ := hcJ _ hCE0
          hfl := (hF t ht).fl Eh hEh (hEs t ht) CE hCE0 hCE
          hε₁ := C.hε₁ } }⟩ }⟩

/-- Classes: `hy'` (D), `hζ1` (C), `htime` (D), `hm` (C), `hη` (C), `hsmall` (C), `hbound` (C).
**data for the row test** (tex 4343–4354): `Sat14Mix.RowRows0` without `hRc` and `Cb, hbasis`,
which are proved -/
structure RowRows1 (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (s : ℝ≥0∞) {d₀ : ℕ} (Cb : ℝ)
    (y y' : Fin d₀ → ℝ) (τ : ℝ) (x₀ : En d₀)
    (w : Fin (p + 1) → En d₀) (tm : (Fin (p + 1) → ℝ) → ℝ) (ζ : ℝ)
    (Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ) (z₀ m : En d₀) (η : ℝ) (PY : Prop) : Prop where
  hy' : PY
  hζ1 : ζ ≤ 1
  htime : ∀ t ∈ Ret, Ω (cubeRow x₀ w t) (WithLp.toLp 2 y') = Real.exp (-(tm t))
  hm : ‖m - z₀‖ ≤ 1 / 2
  hη : η ≤ 1 / 2
  hsmall : 2 * rowC Ω x₀ y * (‖(WithLp.toLp 2 y' : En d₀) - WithLp.toLp 2 y‖ +
    2 * η * ‖(WithLp.toLp 2 y' : En d₀)‖) * ‖m - z₀‖ +
      rowC Ω x₀ y * (2 * η * ‖(WithLp.toLp 2 y' : En d₀)‖) ≤ τ / 2
  hbound : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((τ / 2) / (‖x₀‖ * (Cb * ‖(WithLp.toLp 2 y : En d₀)‖) + ‖(WithLp.toLp 2 y : En d₀)‖ + 1))) ≤ s

/-! ## 2. The rows of a patch -/

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {k : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p] {Y : Type}
  [MeasurableSpace Y] {pc : ℕ}

/-- **The rows of the comparison** (D, tex 2905–2906, 3353, 3359–3361, 4291–4293): the pairs of an
enlarged label pair `l` and a cube coordinate `t` such that the point `iv(l, t)` is a good hit with
this label and this coordinate, its earlier point is retained, and both ends are outside the
exceptional set. `Pr N j` is a set of pairs (source, partner label) that contains almost every pair
of the kernel (the facts of Lemma 8.5 at the pair: "distinct branches", tex 3224–3246). -/
def rowsQ (iv : ℕ → 𝒜p → (Fin (pc + 1) → ℝ) → Z) (H : ℕ → Set Z) (G₀ : Set Z)
    (labp : ℕ → ℕ → Z → ℤ × 𝒜p) (cube : ℕ → Z → Fin (pc + 1) → ℝ)
    (τ : ℕ → Z → Y) (Φ : ℕ → ℕ → Z × D.𝒜 → Y) (Pr : ℕ → ℕ → Set (Z × D.𝒜)) (Bad Rs : Set Y) (Eg : ℕ
        → Set Y)
    (Exc : ℕ → ℕ → Set Y) (N j : ℕ) : Set (((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ)) :=
  {x | iv j x.1.1.2 x.2 ∈ H j ∧ iv j x.1.1.2 x.2 ∈ G₀ ∧ labp N j (iv j x.1.1.2 x.2) = x.1.1 ∧
    cube j (iv j x.1.1.2 x.2) = x.2 ∧ τ j (iv j x.1.1.2 x.2) ∉ Bad ∧ τ j (iv j x.1.1.2 x.2) ∈ Rs ∧
    τ j (iv j x.1.1.2 x.2) ∉ Eg j ∧ τ j (iv j x.1.1.2 x.2) ∉ Exc N j ∧
    Φ N j (iv j x.1.1.2 x.2, x.1.2) ∉ Bad ∧ Φ N j (iv j x.1.1.2 x.2, x.1.2) ∉ Exc N j ∧
    (iv j x.1.1.2 x.2, x.1.2) ∈ Pr N j}

variable {iv : ℕ → 𝒜p → (Fin (pc + 1) → ℝ) → Z} {H : ℕ → Set Z} {G₀ : Set Z}
  {labp : ℕ → ℕ → Z → ℤ × 𝒜p} {cube : ℕ → Z → Fin (pc + 1) → ℝ}
  {τ : ℕ → Z → Y} {Φ : ℕ → ℕ → Z × D.𝒜 → Y} {Pr : ℕ → ℕ → Set (Z × D.𝒜)} {Bad Rs : Set Y} {Eg : ℕ →
      Set Y}
  {Exc : ℕ → ℕ → Set Y}
/-- the rows of the comparison form a Borel set -/
theorem measurableSet_rowsQ [StandardBorelSpace 𝒜p]
    (hiv : ∀ j, Measurable fun q : 𝒜p × (Fin (pc + 1) → ℝ) => iv j q.1 q.2)
    (hH : ∀ j, MeasurableSet (H j)) (hG₀ : MeasurableSet G₀) (hlab : ∀ N j, Measurable (labp N j))
    (hcube : ∀ j, Measurable (cube j)) (hτ : ∀ j, Measurable (τ j))
    (hΦ : ∀ N j, Measurable (Φ N j)) (hBad : MeasurableSet Bad) (hRs : MeasurableSet Rs)
    (hEg : ∀ j, MeasurableSet (Eg j)) (hExc : ∀ N j, MeasurableSet (Exc N j))
    (hPr : ∀ N j, MeasurableSet (Pr N j)) (N j : ℕ) :
    MeasurableSet (rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j) := by
  have hi : Measurable fun x : ((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ) => iv j x.1.1.2 x.2 :=
    (hiv j).comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have h1 := (hτ j).comp hi
  have h3 : Measurable fun x : ((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ) =>
      (iv j x.1.1.2 x.2, x.1.2) := hi.prodMk (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun x : ((ℤ × 𝒜p) × D.𝒜) × (Fin (pc + 1) → ℝ) =>
      Φ N j (iv j x.1.1.2 x.2, x.1.2) := (hΦ N j).comp h3
  exact (hi (hH j)).inter ((hi hG₀).inter ((measurableSet_eq_fun ((hlab N j).comp hi)
    (measurable_fst.comp measurable_fst)).inter ((measurableSet_eq_fun ((hcube j).comp hi)
      measurable_snd).inter ((h1 hBad.compl).inter ((h1 hRs).inter ((h1 (hEg j).compl).inter
        ((h1 (hExc N j).compl).inter ((h2 hBad.compl).inter ((h2 (hExc N j).compl).inter
          (h3 (hPr N j)))))))))))

/-- the numbers of the bounds handed over at a pair of labels (`GeoNum`) -/
structure RowNums where
  aB : ℝ
  sz : ℝ
  st : ℝ
  rB : ℝ
  pB : ℝ
  yB : ℝ
  fB : ℝ
  xB : ℝ
  nB : ℝ

/-- **The bounds of the objects of a pair of labels in one cell** (tex 4136–4150, 4166–4184, 4230),
**handed over**, all proved at the stage (`StageMixPre.size_row`): `|α|` is small, (10.2) in the
scales of `H₀, Δ₀`, the rows of the cube, `p̂`, `y`, `φ`, the
bracket, the vector `x` of the tests and the projection onto `D̃` along `𝒩_a ⊕ Q'` are bounded -/
structure GeoNum {n r p : ℕ} (B : RowNums) (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n)
    (φ : En n →L[ℝ] ℝ) (x x₀ : En n) (w : Fin (p + 1) → En n) (α : ℝ) : Prop where
  al : |α| ≤ B.aB
  hH : ‖G.H₀‖ ≤ B.sz
  hΔ : ‖Δ₀‖ ≤ B.st
  row : rowB x₀ w ≤ B.rB
  pv : ‖G.pv‖ ≤ B.pB
  y : ‖G.y‖ ≤ B.yB
  phi : ‖φ‖ ≤ B.fB
  br : ‖G.Br‖ ≤ 2
  x : ‖x‖ ≤ B.xB
  pr : ‖projAlong G.Dp G.Npl‖ ≤ B.nB

/-- Classes: `hExcm` (D), `hExc`, `hGp`. **The data of Lemma 10.2 on the experiment of one patch,
at one choice of parameters**: `Sat8Mix.MixFcAtR` (classes there) with the constructed rows `rowsQ`
and their sources `iv`. Fields: `Exc, hExcm` (D), `hExc` (Convention 8.1 and tex 4291–4293,
4343–4345); `hGp` (tex 4339–4345): at a failing pair a row has a label of the compact graph and a
possible parameter at the level `ee`; `hGd` (`GraphRows1`), `hRd` (`RowRows1`) -/
structure MixFcAtQ {d₀ : ℕ} (O : MixTestObj D d₀)
    (Ge : ℕ → (ℤ × D.𝒜) × D.𝒜 → PairGeo O.n O.r) (Ro : D.𝒜 → RowSet d₀) (T : MixPar) (pc j₀ : ℕ)
    (RS : RowSpec Z O.n O.r pc) (cJf : ℝ → ℝ) (Bq CE g₀ Cb : ℝ) (Gn : GrowNum)
    (Ln0 : ℕ → LnT Z O.n O.r pc)
    (H : ℕ → Set Z) (G₀ : Set Z) (labp : ℕ → ℕ → Z → ℤ × 𝒜p)
    (cube : ℕ → Z → Fin (pc + 1) → ℝ) (iv : ℕ → 𝒜p → (Fin (pc + 1) → ℝ) → Z) (gl : 𝒜p → D.𝒜)
    (X₀ : ℕ → 𝒜p → En O.n) (Wr : ℕ → 𝒜p → Fin (pc + 1) → En O.n)
    (Y₀ : ℕ → 𝒜p → En d₀) (Vr : ℕ → 𝒜p → Fin (pc + 1) → En d₀)
    (τ : ℕ → Z → Y) (Φ : ℕ → ℕ → Z × D.𝒜 → Y) (Pr : ℕ → ℕ → Set (Z × D.𝒜)) (Bad Rs : Set Y)
    (Cel : (ℤ × 𝒜p) × D.𝒜 → Prop) (Cs : ℝ) (Nb : RowNums) (Eg : ℕ → Set Y)
    (Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k) (ζ : ℝ) (ee : Md.E) (sG sR m : ℝ≥0∞) where
  N₀ : ℕ
  Exc : ℕ → ℕ → Set Y
  hExcm : ∀ N j, MeasurableSet (Exc N j)
  hExc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ.map (τ j) (Exc N j) ≤ N * m
  hGp : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j →
    ¬ O.OK T j (lwP gl l) → Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W ee (Md.lbl l)
  hGd : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, Cel l →
    (∃ t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j) → ¬ O.GOK T j (lwP gl l) →
    GeoNum Nb (Ge j (lwP gl l)) (O.Δ₀ j (lwP gl l)) (O.φ j (lwP gl l)) (O.x j (lwP gl l))
      (X₀ j l.1.2) (Wr j l.1.2) (O.α j (lwP gl l).1.2) →
    ∀ Eh ≤ (Ge j (lwP gl l)).Dp,
    (∀ t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j → RS.IsE j (iv j l.1.2 t) Eh) →
    (∀ e ∈ Eh, ∀ k ∈ (Ge j (lwP gl l)).rad, ‖e‖ ≤ CE * ‖e + k‖) →
    ∀ CL : CoverList {t | (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j} (Md.dsp l)
        Md.M₀
        ζ,
      Nonempty (GraphRows1 pc {t | (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j} sG RS
        cJf Bq Eh CE g₀ Cb Gn (Ln0 j) j (iv j l.1.2)
        (fun ω ω' => τ j ω' = Φ N j (ω, l.2)) (Ge j (lwP gl l))
        (O.Δ₀ j (lwP gl l)) (O.φ j (lwP gl l)) (O.x j (lwP gl l)) (O.g j (lwP gl l))
        (X₀ j l.1.2) (Wr j l.1.2) (dj j) (O.α j (lwP gl l).1.2)
        T.c T.cr T.τ T.Cu T.Cw CL)
  hRd : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l, Cel l →
    (∃ t, (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j) → O.GOK T j (lwP gl l) →
    ¬ O.ROK T (lwP gl l) →
    (RowRows1 pc {t | (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs Eg Exc N j} sR
      Cb (O.yr (lwP gl l).1.2)
      (O.yr (lwP gl l).2) T.τr (Y₀ j l.1.2) (Vr j l.1.2) (fun t => (Md.dsp l t).1) ζ
      (Ro (lwP gl l).1.2).Ω (Ro (lwP gl l).1.2).z₀
      ((Ro (lwP gl l).1.2).mx (O.yr (lwP gl l).1.2) (Y₀ j l.1.2))
      (rowEta ‖O.φ j (lwP gl l)‖ ‖O.g j (lwP gl l)‖ (dj j) (O.α j (lwP gl l).1.2) T Cs)
      (WithLp.toLp 2 (O.yr (lwP gl l).2) ∈ (Ro (lwP gl l).2).Dp))

/-- **The data of Lemma 10.2 on the experiment of one patch for every choice of parameters** (tex
4402–4404), as `Sat8Mix.MixFcChoiceR` with `MixFcAtQ` -/
structure MixFcChoiceQ {d₀ : ℕ} (O : MixTestObj D d₀)
    (Ge : ℕ → (ℤ × D.𝒜) × D.𝒜 → PairGeo O.n O.r) (Ro : D.𝒜 → RowSet d₀) (T : MixPar) (pc j₀ : ℕ)
    (RS : ℕ → RowSpec Z O.n O.r pc) (cJf : ℝ → ℝ) (Bq CE g₀ Cb : ℝ) (Gn : GrowNum)
    (Ln0 : ℕ → ℕ → LnT Z O.n O.r pc)
    (H : ℕ → Set Z) (G₀ : Set Z) (labp : ℕ → ℕ → Z → ℤ × 𝒜p)
    (cube : ℕ → Z → Fin (pc + 1) → ℝ) (iv : ℕ → 𝒜p → (Fin (pc + 1) → ℝ) → Z) (gl : 𝒜p → D.𝒜)
    (X₀ : ℕ → 𝒜p → En O.n) (Wr : ℕ → 𝒜p → Fin (pc + 1) → En O.n)
    (Y₀ : ℕ → 𝒜p → En d₀) (Vr : ℕ → 𝒜p → Fin (pc + 1) → En d₀)
    (τ : ℕ → Z → Y) (Φ : ℕ → ℕ → Z × D.𝒜 → Y) (Pr : ℕ → ℕ → Set (Z × D.𝒜)) (Bad Rs : Set Y)
    (Cel : (ℤ × 𝒜p) × D.𝒜 → Prop) (Cs : ℝ) (Nb : RowNums) (Eg : ℕ → ℕ → Set Y)
    (Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k) where
  Kg : ℝ
  Kl : ℝ
  Kr : ℝ
  Ke : ℝ
  cl : ℝ
  u₀ : ℝ
  /-- (C) a number -/
  hKg : 0 ≤ Kg
  /-- (C) a number -/
  hKl : 0 ≤ Kl
  /-- (C) a number -/
  hKr : 0 ≤ Kr
  /-- (C) a number -/
  hKe : 0 ≤ Ke
  /-- (C) a number -/
  hcl : 0 < cl
  /-- Lemma 10.2 at one choice of parameters (`MixFcAtQ`), in the order of the paper -/
  hdat : ∀ (u : ℕ) (e m : ℝ), u₀ ≤ u → 0 < u → 0 < e → 0 < m → ∃ ζ : ℝ, 0 < ζ ∧
    ∃ᶠ ee in Md.l, Nonempty (MixFcAtQ O Ge Ro T pc j₀
      (RS u) cJf Bq CE g₀ Cb Gn (Ln0 u) H G₀ labp cube iv gl X₀ Wr Y₀ Vr τ Φ Pr
      Bad Rs Cel Cs Nb (Eg u) Md ζ ee
        ((Md.M₀ : ℝ≥0∞) * ENNReal.ofReal (Kg * e + Kl * Real.exp (-(cl * u))))
      (ENNReal.ofReal (Kr * e)) (ENNReal.ofReal (m + Ke * Real.exp (-(cl * u)))))

/-- **The rows, their sources and the covering are constructed** (tex 2905–2906, 4291–4293): `hiv'`
the map `iv` inverts the reading at the hits; `hG₀` a conull Borel set of good sources; `hF` the
facts `FlagRow` at the retained hits -/
theorem MixFcChoiceQ.toR [StandardBorelSpace 𝒜p] {d₀ : ℕ} {O : MixTestObj D d₀}
    {Ge : ℕ → (ℤ × D.𝒜) × D.𝒜 → PairGeo O.n O.r} {Ro : D.𝒜 → RowSet d₀} {T : MixPar} {j₀ : ℕ}
    {RS : ℕ → RowSpec Z O.n O.r pc}
    {IsJ0 : ℕ → Z → (k : ℕ) → Matrix (Fin O.n) (Fin k) ℝ → ℝ → Prop} {cJf : ℝ → ℝ} {Bq CE g₀ Cb : ℝ}
    {Gn : GrowNum} {Ln0 : ℕ → ℕ → LnT Z O.n O.r pc} {Gd : ℕ → Set Z}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜} [hκ : ∀ N j, IsMarkovKernel (κ N j)]
    {gl : 𝒜p → D.𝒜} {X₀ : ℕ → 𝒜p → En O.n} {Wr : ℕ → 𝒜p → Fin (pc + 1) → En O.n}
    {Y₀ : ℕ → 𝒜p → En d₀} {Vr : ℕ → 𝒜p → Fin (pc + 1) → En d₀}
    {Cel : (ℤ × 𝒜p) × D.𝒜 → Prop} {Cs : ℝ} {Nb : RowNums} {Egu : ℕ → ℕ → Set Y}
    {Md : RelDisp76 ((ℤ × 𝒜p) × D.𝒜) pc k}
    (C : MixFcChoiceQ O Ge Ro T pc j₀ RS cJf Bq CE g₀ Cb Gn Ln0 H G₀ labp cube iv gl X₀ Wr Y₀ Vr τ
        Φ Pr Bad Rs
      Cel Cs Nb Egu Md)
    (hiv : ∀ j, Measurable fun q : 𝒜p × (Fin (pc + 1) → ℝ) => iv j q.1 q.2)
    (hiv' : ∀ N j, ∀ ω ∈ H j, iv j (labp N j ω).2 (cube j ω) = ω)
    (hH : ∀ j, MeasurableSet (H j)) (hG₀ : MeasurableSet G₀) (hG₀d : ∀ ω ∈ G₀, ∀ j, ω ∈ Gd j)
    (hG₀a : ∀ᵐ ω ∂ρ, ω ∈ G₀) (hcube : ∀ j, Measurable (cube j)) (hτ : ∀ j, Measurable (τ j))
    (hΦ : ∀ N j, Measurable (Φ N j)) (hBad : MeasurableSet Bad) (hRs : MeasurableSet Rs)
    (hEg : ∀ u j, MeasurableSet (Egu u j))
    (hPrm : ∀ N j, MeasurableSet (Pr N j))
    (hPra : ∀ N j, j₀ ≤ j → ∀ᵐ x ∂((ρ.restrict (H j)) ⊗ₘ (κ N j).comap (labp N j) (hlab N j)),
      τ j x.1 ∉ Bad → τ j x.1 ∈ Rs → x ∈ Pr N j) (hcJ : ∀ C, 0 ≤ C → 0 < cJf C)
    (hF : ∀ u N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ Gd j → labp N j ω = l.1 →
      τ j ω ∉ Bad → τ j ω ∈ Rs → FlagRow (RS u) IsJ0 cJf Bq j ω (Ge j (lwP gl l)))
    (hE : ∀ u N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) (Q : Set Z), Q.Nonempty →
      (∀ ω ∈ Q, ω ∈ H j ∧ ω ∈ Gd j ∧ labp N j ω = l.1 ∧ τ j ω ∉ Bad ∧ τ j ω ∈ Rs) →
      0 ≤ CE ∧ ∃ Eh ≤ (Ge j (lwP gl l)).Dp, (∀ ω ∈ Q, (RS u).IsE j ω Eh) ∧
        ∀ e ∈ Eh, ∀ k ∈ (Ge j (lwP gl l)).rad, ‖e‖ ≤ CE * ‖e + k‖)
    (hcu : ∀ j, ∀ ω ∈ H j, cube j ω ∈ Icc (0 : Fin (pc + 1) → ℝ) 1)
    (hgn : ∀ N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ Gd j → labp N j ω = l.1 →
      τ j ω ∉ Bad → τ j ω ∈ Rs → 0 < g₀ ∧ g₀ ≤ ‖O.g j (lwP gl l)‖)
    (hbs : ∀ N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ Gd j → labp N j ω = l.1 →
      τ j ω ∉ Bad → τ j ω ∈ Rs →
      (∀ v ∈ (Ge j (lwP gl l)).Dp, ∃ (a₀ : ℝ) (a : Fin (pc + 1) → ℝ),
        v = a₀ • X₀ j l.1.2 + ∑ i, a i • Wr j l.1.2 i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖) ∧
      ∀ v ∈ (Ro (lwP gl l).1.2).Dp, ∃ (a₀ : ℝ) (a : Fin (pc + 1) → ℝ),
        v = a₀ • Y₀ j l.1.2 + ∑ i, a i • Vr j l.1.2 i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
    (hfy : ∀ N j, ∀ (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ Gd j → labp N j ω = l.1 →
      ∃ c : ℝ, Wr j l.1.2 0 = c • (Ge j (lwP gl l)).y)
    (hSz : ∀ N j, j₀ ≤ j → ∀ (l : (ℤ × 𝒜p) × D.𝒜) ω, ω ∈ H j → ω ∈ Gd j → labp N j ω = l.1 →
      τ j ω ∉ Bad → τ j ω ∈ Rs → Cel l →
      GeoNum Nb (Ge j (lwP gl l)) (O.Δ₀ j (lwP gl l)) (O.φ j (lwP gl l)) (O.x j (lwP gl l))
        (X₀ j l.1.2) (Wr j l.1.2) (O.α j (lwP gl l).1.2)) :
    Nonempty (MixFcChoiceR O Ge Ro T pc j₀ RS IsJ0 Gn Ln0 H Gd labp hlab κ cube gl X₀ Wr Y₀ Vr τ Φ
      Bad Rs Cel Cs Egu Md) := by
  refine ⟨{ C with
    hdat := fun u e m h1 h2 h3 h4 => ?_ }⟩
  obtain ⟨ζ, hζ, hfr⟩ := C.hdat u e m h1 h2 h3 h4
  refine ⟨ζ, hζ, hfr.mono ?_⟩
  rintro ee ⟨F⟩
  have hsrc : ∀ N j, ∀ (l : (ℤ × 𝒜p) × D.𝒜) (t : Fin (pc + 1) → ℝ),
      (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs (Egu u) F.Exc N j →
      iv j l.1.2 t ∈ H j ∧ iv j l.1.2 t ∈ Gd j ∧ labp N j (iv j l.1.2 t) = l.1 ∧
        cube j (iv j l.1.2 t) = t ∧ τ j (iv j l.1.2 t) ∉ Bad ∧ τ j (iv j l.1.2 t) ∈ Rs ∧
        τ j (iv j l.1.2 t) ∉ Egu u j := fun N j l t h =>
    ⟨h.1, hG₀d _ h.2.1 j, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  exact ⟨{
    N₀ := F.N₀
    Exc := F.Exc
    hExcm := F.hExcm
    hExc := F.hExc
    Rt := rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs (Egu u) F.Exc
    hRt := measurableSet_rowsQ hiv hH hG₀ hlab hcube hτ hΦ hBad hRs (hEg u) F.hExcm
      hPrm
    hcov := fun N j _ hj => by
      have h1 : ∀ᵐ x ∂((ρ.restrict (H j)) ⊗ₘ (κ N j).comap (labp N j) (hlab N j)),
          x.1 ∈ H j ∩ G₀ :=
        Measure.ae_compProd_of_ae_ae (measurable_fst ((hH j).inter hG₀))
          ((ae_restrict_mem (hH j)).mp ((ae_restrict_of_ae hG₀a).mono fun ω h h' =>
            Eventually.of_forall fun _ => ⟨h', h⟩))
      filter_upwards [h1, hPra N j hj] with x hx hpx a1 a2 a3 _ a5 a6 a7
      have e := hiv' N j x.1 hx.1
      show (_ ∧ _)
      simp only [e]
      exact ⟨hx.1, hx.2, trivial, trivial, a1, a2, a5, a6, a3, a7, hpx a1 a2⟩
    hGp := F.hGp
    src := fun N j l t => iv j l.1.2 t
    hsrc := fun N j _ _ l t h => hsrc N j l t h
    hGd := fun N j hN hj l hc ht hg CL => by
      obtain ⟨t₀, ht₀⟩ := ht
      obtain ⟨hCE0, Eh, hEh, hEs, hCE⟩ := hE u N j hj l ((fun t => iv j l.1.2 t) ''
        {t | (l, t) ∈ rowsQ iv H G₀ labp cube τ Φ Pr Bad Rs (Egu u) F.Exc N j}) ⟨_, t₀, ht₀, rfl⟩
            (by
          rintro _ ⟨t, ht, rfl⟩
          have h := hsrc N j l t ht
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      have h₀ := hsrc N j l t₀ ht₀
      have hz := hSz N j hj l _ h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2.2.1 h₀.2.2.2.2.2.1 hc
      obtain ⟨R⟩ := F.hGd N j hN hj l hc ⟨t₀, ht₀⟩ hg hz Eh hEh
        (fun t ht => hEs _ ⟨t, ht, rfl⟩) hCE CL
      obtain ⟨hg1, hg2⟩ := hgn N j hj l _ h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2.2.1 h₀.2.2.2.2.2.1
      have hb := (hbs N j hj l _ h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2.2.1 h₀.2.2.2.2.2.1).1
      exact R.to0 (hfy N j l _ h₀.1 h₀.2.1 h₀.2.2.1) hb (fun t ht => by
        have h := hsrc N j l t ht
        rw [← h.2.2.2.1]; exact hcu j _ h.1) hg1 hg2 hEh hCE0 hCE (fun t ht => hEs _ ⟨t, ht, rfl⟩)
            hcJ fun t ht => by
        have h := hsrc N j l t ht
        exact hF u N j hj l _ h.1 h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    hRd := fun N j hN hj l hc ht hg hr => by
      obtain ⟨t₀, ht₀⟩ := ht
      have h₀ := hsrc N j l t₀ ht₀
      exact ⟨{ F.hRd N j hN hj l hc ⟨t₀, ht₀⟩ hg hr with
        hRc := fun t ht => by
          have h := hsrc N j l t ht
          rw [← h.2.2.2.1]; exact hcu j _ h.1
        Cb := Cb
        hbasis := (hbs N j hj l _ h₀.1 h₀.2.1 h₀.2.2.1 h₀.2.2.2.2.1 h₀.2.2.2.2.2.1).2 }⟩ }⟩

end Sat16Mix
end RationalBilliards
