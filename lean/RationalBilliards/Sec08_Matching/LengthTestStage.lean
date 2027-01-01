/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LengthTestMap

/-!
# Lemma 8.8, the length test on a patch, III: the test at a stage

The estimates imposed at the source (tex 3495–3505, `GoodRowsAt`) and the objects of the joint
tests (tex 3063–3080, `objD`). The length test for `k = 1` (`lenAt_one`, "For `k = 1` take
`ζ = e^{-u}`") and for `k ≥ 2` (`lenAt_succ`, tex 3495–3562), and the forecast from it in the
paper's order "Choose the compact sets first, then `u`, then `N`" (`pkgAt_of_lenAt`, tex
3566–3577).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Len

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle Meas77
open Sat8Depth Thm18.Sat9Len Sat9Orth StageTestsV4 Sat8HH Disc38Repair DiscreteBuilder21
  DiscreteBuilder23

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The estimates imposed at the source** (tex 3495–3505): for `k = r + 1 ≥ 2` there are `D₁`,
`L`, `ε`
with the margin of tex 3496–3500, and for every `u` and every visit `j ≥ R = L u` the rows are good
off
a set of `ρ`-mass `C' e^{-cu}`, with length `C e^{-cu}` (`Sat9Len.GoodRow`: Proposition 6.1 for all
pencils, the prefix bound for `q_j`, the exterior upper bounds of degrees `k-1`, `k-2`) -/
def GoodRowsAt (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1))
    (ρ : Measure (unitAreaLocus A)) : Prop :=
  0 < r → r + 1 ≤ I.G.V.N - 2 ∧ ∃ (D₁ ε : ℝ) (L : ℕ) (C C' c : ℝ), 0 < D₁ ∧
    D₁ + 2 < L * ((I.Λ r - I.Λ (r - 1)) - (I.Λ (r + 1) - I.Λ r)) ∧ 2 * ε * L < 1 / 2 ∧ 0 < c ∧
    ∀ u j : ℕ, L * u ≤ j → ∃ Bad : Set (unitAreaLocus A),
      ρ Bad ≤ ENNReal.ofReal (C' * Real.exp (-c * u)) ∧
      ∀ x, x ∉ Bad → GoodRow I FI Fg Fk (I.wCan FI Fg Fk) j ((L * u : ℕ) : ℝ) (D₁ * u) ε
        (C * Real.exp (-c * u)) (τB FI x)

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
  {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
  {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
  {hρM : ρ (μ.support)ᶜ = 0}
  {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {R : ChartRestV2 P ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **The objects of the joint tests at a discrete stage** (tex 3063–3080, 3318–3325): the
increment along `𝒩_a ⊕ Q'` (`stratumTestObjN`) and the allowed maps with image in `G^⊥/P`, spanned
by `J l` (`CgL`), `l` the unit vector of `F ∩ G^⊥` of the plaque label -/
noncomputable abbrev objD (DL : FlagLabelIn I FI Fg Fk P Kr) (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (R : ChartRestV2 P ρ W Bst) : TestObj (chartsROfAtlas P ρ hρM hρC R) :=
  stratumTestObjN I.G P hρM hρC R (fun a => CgL I.G.V (DL.ln a)) (measurable_CgL I.G.V DL.hln)

local notation "𝒟" => chartsROfAtlas P ρ hρM hρC R
local notation "𝒪[" DL "]" => objD DL hρM hρC R

variable {rT : ℝ} {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {T : TestPar}
  {H : ℕ → Set (unitAreaLocus A)} {v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
  {Φ : ℕ → ℕ → unitAreaLocus A × (ℕ × P.𝒜) → (ℕ × P.𝒜) × (Fin p → ℝ)}
  {Mc M : Type} [MeasurableSpace M]
  {w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞} {lc : Mc → Measure M} {Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
  {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {hv : ∀ N j, Measurable (v N j)}
  {κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) (ℕ × P.𝒜)}

/-- **The geometric bounds of Lemma 8.8 at one failing pair** `q = (ω, a')` at the visit `j` with
integer `m = (v N j ω).1` ("on the retained bounds", tex 3411–3413); `a = (v N j ω).2` the label in
the patch, `x = F_a c`. -/
structure PairOK (P : PlaqueAtlas I.G Wf p) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p) (gl : 𝒜p → ℕ × P.𝒜) {dP : ℕ}
    (c₀ : 𝒜p → Fin (p + 1) → ℝ) (cw : 𝒜p → Fin (dP + 1) → Fin (p + 1) → ℝ)
    (Cb CΔ Cdw CH : ℝ) (N j : ℕ) (q : unitAreaLocus A × (ℕ × P.𝒜)) : Prop where
  /-- (G) "the section origin and the direction frame form a basis with bounded inverse"
  (tex 3471–3473) -/
  hbasis : ∀ c, eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j q.1).1 *ᵥ c) ≤ 1 →
    ∃ (a₀ : ℝ) (al : Fin (dP + 1) → ℝ),
      c = a₀ • c₀ (v N j q.1).2 + ∑ i, al i • cw (v N j q.1).2 i ∧ |a₀| + ∑ i, |al i| ≤ Cb
  /-- (G) `D'` is a graph over `D` into `𝒩_a ⊕ Q` (tex 3063–3067: "Use a common small second-row
  patch"): the partner lies in the matching cell of the plane, of side `c e^{-m}` -/
  htr : IsUnit (annL I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j q.1).1)
    (labFrame I.G P q.2)).det
  /-- (G) `‖Δ‖ ≪ c_r d + c D_j` (tex 3067), so `Δ₀ x = Δ x / d`, `d = e^{-j}`, is bounded; `Δ` the
  part of the increment in `Q` -/
  hCΔ : ‖Real.exp (j : ℝ) • ((1 - absProj I.G) * gIncL I.G P
      (PlaqueAtlasT.earlyPt P j q.1).1 q.2) *ᵥ srcCone I.G P j q.1‖ ≤ CΔ
  /-- (G) the same along the directions of the cube -/
  hDw : ∀ i, eucl (Real.exp (j : ℝ) • ((1 - absProj I.G) * gIncL I.G P
      (PlaqueAtlasT.earlyPt P j q.1).1 q.2) *ᵥ cw (v N j q.1).2 i) ≤ Cdw
  /-- (G) `κ = Ω(x, y')`, "uniformly close to one" (tex 3399), is positive; the bound of `log κ` is
  not asked (`PairWit.hκ`) -/
  hκ : 0 < I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j q.1).1 *ᵥ srcCone I.G P j q.1)
      (labRow I.G P q.2)
  /-- (G) `‖H‖ ≪ c D_j` (tex 3067): `H₀ = e^m H` is bounded at the origin of the cube -/
  hHc : eucl (Real.exp (v N j q.1).1 • I.G.V.absP ((absProj I.G * gIncL I.G P
    (gl (v N j q.1).2) q.2) *ᵥ c₀ (v N j q.1).2)) ≤ CH
  /-- (G) the same along the directions of the cube -/
  hHw : ∀ i, eucl (Real.exp (v N j q.1).1 • I.G.V.absP ((absProj I.G * gIncL I.G P
    (gl (v N j q.1).2) q.2) *ᵥ cw (v N j q.1).2 i)) ≤ CH

/-- **What the terminal pairs of the patch give at one failing pair** off the exceptional set (a
conclusion, not an input: the pair of witnesses): `Bx` bounds the parameter box -/
structure PairWit (DL : FlagLabelIn I FI Fg Fk P Kr) (T : TestPar)
    (v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p) (ξ₂ : ℕ → ℕ → unitAreaLocus A × (ℕ × P.𝒜) → ℝ) (Bx : ℝ)
    (N j : ℕ) (q : unitAreaLocus A × (ℕ × P.𝒜)) : Prop where
  /-- the source is in the compact restriction -/
  hK : PlaqueAtlasT.earlyPt P j q.1 ∈ Kr
  /-- `log κ` is a coordinate of the displacement -/
  hκ : |Real.log (I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j q.1).1 *ᵥ srcCone I.G P j q.1)
      (labRow I.G P q.2))| ≤ Bx
  /-- the second coordinate of the displacement is `Ω(H₀πx, q_j)` (tex 3401–3403) -/
  hξ₂ : ξ₂ N j q = xi2 I FI Fg Fk P DL.ln (v N j q.1).1 j q.1 q.2
  hCξ : |ξ₂ N j q| ≤ Bx
  /-- the visit is late: the allowed map `e^{-m} a₀ J l` obeys the bound `T.B` -/
  hlate : Real.exp (-((v N j q.1).1 : ℝ)) * (Bx + 1) ≤ T.B

/-- **Data for the tests of Lemma 8.8 on one patch** (tex 3468–3577; replaces the packages
`Disc38Repair.PkgAt`), for a displacement model `Md`.  All constants are fixed here, before `ζ`,
`u`, `N` ("Choose the compact sets first, then `u`, then `N`", tex 3576–3577).  The bounds of the
pairs are asked **for every small threshold of the errors** (`∀ᶠ e in Md.l`): the smaller the
errors, the fewer pairs are off `Md.Exc e`.  Not asked: the length test, the strip numbers, the
list of alternatives, the removed sources.

The parameter `Bx` is the bound of the displacement parameters of the model.  Not asked any more:
the frame `Cg` of the allowed maps (`objD`), the lower bound `hlow` and the allowed direction
`hCgS` (theorems `hlow_CgL`, `CgL_pairing`), the compact restriction, the bounds of `ξ₂` and
`log κ`, the identification of `ξ₂`, the lateness of the visit (`PairWit`, from the terminal
pairs). -/
structure PatchTests (DL : FlagLabelIn I FI Fg Fk P Kr) (dP : ℕ)
    (cell : (N : ℕ) → ℕ → unitAreaLocus A → (Fin (dP + 1) → Fin (N + 1)))
    (Md : AltModelSE rT Bad 𝒪[DL] T (srcCone I.G P) H v Φ φ lc Ψ Ret hv κ')
    (gl : 𝒜p → ℕ × P.𝒜) (Bx : ℝ) (cD cA cB : ℝ → ℝ) (Rb : ℝ) where
  /-- (D) the affine frame of the cube of a label, in the cone coordinates `(1, z)` (tex 2963–2972)
  -/
  c₀ : 𝒜p → Fin (p + 1) → ℝ
  cw : 𝒜p → Fin (dP + 1) → Fin (p + 1) → ℝ
  /-- (D) the origin of the cube is a point of the section `Ω(x, y) = 1` -/
  hc0 : ∀ a, c₀ a 0 = 1
  /-- (D) the directions of the cube are tangent to the section -/
  hcw : ∀ a i, cw a i 0 = 0
  /-- (D) "the cell of a hit is the cube cell of its section coordinate" (tex 2963–2972) -/
  hcube : ∀ N j ω, ω ∈ H j → ω ∈ (𝒟).Hs j → ∃ t ∈ gridCell (N + 1) (cell N j ω),
    srcCone I.G P j ω = c₀ (v N j ω).2 + ∑ i, t i • cw (v N j ω).2 i
  lam : 𝒜p → ℝ
  lmin : ℝ
  lmax : ℝ
  /-- (D) -/
  hlmin : 0 < lmin
  /-- (D) **the first direction of the cube is `y`**: `F_a cw₀ = λ_a y_a` ("Slice the remaining
  occupied
  cells by chords parallel to `y`", tex 3551), `λ_a` between two constants of the patch; it may
  vary with
  the label, as `|y_a|` does for an isometric frame (tex 2941–2943) -/
  hlam : ∀ N j ω, ω ∈ H j → ω ∈ (𝒟).Hs j →
    lmin ≤ lam (v N j ω).2 ∧ lam (v N j ω).2 ≤ lmax ∧
      labFrame I.G P (gl (v N j ω).2) *ᵥ cw (v N j ω).2 0 =
        lam (v N j ω).2 • labRow I.G P (gl (v N j ω).2)
  𝒴 : Type
  [m𝒴 : PseudoMetricSpace 𝒴]
  K : Set 𝒴
  /-- (D) the compact chart data of the patch (tex 3543–3546) -/
  hKc : IsCompact K
  Ch : 𝒴 → I.G.Mt
  /-- (G) the chart is continuous ("continuous in the row and the input, on compact local bundles",
  tex 3534–3536) -/
  hCh : ContinuousOn Ch K
  yc : 𝒜p → (Fin (dP + 1) → ℝ) → 𝒴
  /-- (G) the points of the cube of a label with a hit are points of the chart -/
  hyc : ∀ N j ω, ω ∈ H j → ω ∈ (𝒟).Hs j → ∀ t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1,
    yc (v N j ω).2 t ∈ K ∧ Ch (yc (v N j ω).2 t) =
      P.plaqueEv ((gl (v N j ω).2).2, Fin.tail (affineCube (c₀ (v N j ω).2) (cw (v N j ω).2) t))
  /-- (G) they are equicontinuous in the cube coordinate -/
  hequi : ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ N j ω, ω ∈ H j → ω ∈ (𝒟).Hs j →
    ∀ t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1, ∀ t' ∈ Icc (0 : Fin (dP + 1) → ℝ) 1, dist t t' < δ →
      dist (yc (v N j ω).2 t) (yc (v N j ω).2 t') < e
  Cb : ℝ
  Mc : ℝ
  /-- (D) -/
  hCb : 0 < Cb
  /-- (D) "a tolerance `τ > 0`" (tex 3319) -/
  hτ : 0 < T.τ
  /-- (D) "For `c, c_r > 0`" (tex 3319) -/
  hc : 0 < T.c
  /-- (D) -/
  hcr : 0 < T.cr
  /-- (D) the bound of the allowed relative maps is above the bound `cD Rb` of `Δ₀` on the patch -/
  hB : cD Rb < T.B
  /-- (G) the cubes of the patch are bounded ("using frame patches of compact closure", tex 2955) -/
  hMc : ∀ N j ω, ω ∈ H j → ω ∈ (𝒟).Hs j →
    eucl (labFrame I.G P (gl (v N j ω).2) *ᵥ c₀ (v N j ω).2) ≤ Mc ∧
      ∀ i, eucl (labFrame I.G P (gl (v N j ω).2) *ᵥ cw (v N j ω).2 i) ≤ Mc
  /-- (G) "the section origin and the direction frame form a basis with bounded inverse" (tex
3471–3473): a statement on the cube of the label alone. the other bounds of `PairOK` (tex
3063–3067, 3399) are theorems at the pairs in the matching cell (`Sat15Disc.std_pairOK`), and the
pairs off it are null. -/
  hbas : ∀ N j ω, ω ∈ H j → ω ∈ (𝒟).Hs j →
    ∀ c, eucl (labFrame I.G P (gl (v N j ω).2) *ᵥ c) ≤ 1 → ∃ (a₀ : ℝ) (al : Fin (dP + 1) → ℝ),
      c = a₀ • c₀ (v N j ω).2 + ∑ i, al i • cw (v N j ω).2 i ∧ |a₀| + ∑ i, |al i| ≤ Cb
  /-- (C) a bound of the coefficients of the cube frame (tex 3471) -/
  Mf : ℝ
  /-- (C) -/
  hMf0 : 0 ≤ Mf
  /-- (D) -/
  hMf : ∀ N j ω, ω ∈ H j → ω ∈ (𝒟).Hs j →
    ‖c₀ (v N j ω).2‖ ≤ Mf ∧ ∀ i, ‖cw (v N j ω).2 i‖ ≤ Mf
  /-- (C) the bound `B_r` of the approximants in the row test is taken after the patches (tex
3814–3815: "the coefficient of `y_i` in an approximation of `y'` by `ℝy_i + S` is bounded"). The
geometry of the row test (`RowGeom`, tex 3480–3490) is a theorem (`Sat16Disc.std_rowCore`, the
premise `hRO` of `Sat10Geom.DiscFcInputsS.toW`) -/
  hBrow : T.top = true → cB (Cb * Mf) ≤ T.Brow

attribute [instance] PatchTests.m𝒴

namespace PatchTests

variable {DL : FlagLabelIn I FI Fg Fk P Kr} {dP : ℕ} {Bx : ℝ}
  {cell : (N : ℕ) → ℕ → unitAreaLocus A → (Fin (dP + 1) → Fin (N + 1))}
  {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1} {hr : 0 < rT}
  {Md : AltModelSE rT Bad (objD DL hρM hρC R) T
    (srcCone I.G P) H v Φ φ lc Ψ Ret hv κ'} {gl : 𝒜p → ℕ × P.𝒜}
  {cD cA cB : ℝ → ℝ} {Rb : ℝ} (Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb)

/-- the bound of `Δ₀ x` -/
abbrev CΔ (_Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb) : ℝ := cD Rb

/-- the bound of `Δ₀` along the cube -/
abbrev Cdw (Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb) : ℝ := cD Tt.Mc

/-- the bound of `H₀` along the cube -/
abbrev CH (Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb) : ℝ := cA Tt.Mc

/-- **The cells of an alternative of the model** satisfy `AltCells`: from the witnesses
(`AltModelSE.mem_altE`), the pair bounds and the mesh -/
theorem altCells (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (PlaqueAtlasT.earlyPt P j ω).1)
    (hHL : ∀ j, H j ⊆ DL.H j) {ζ : ℝ} (hζ1 : ζ ≤ 1) {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL)
    (hpair : ∀ N j q, failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc t.e N j →
      PairOK P Kr v gl Tt.c₀ Tt.cw Tt.Cb Tt.CΔ Tt.Cdw Tt.CH N j q ∧ PairWit DL T v Md.ξ₂ Bx N j q)
    {Gd : ℕ → unitAreaLocus A → Prop} (hGd : ∀ j ω, (𝒟).j₀ ≤ j → ω ∉ t.SL j → Gd j ω) {ρm δm : ℝ}
    (hδ : ∀ N j ω, ω ∈ H j → ω ∈ (𝒟).Hs j →
      ∀ t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1, ∀ t' ∈ Icc (0 : Fin (dP + 1) → ℝ) 1, dist t t' < δm →
        dist (Tt.yc (v N j ω).2 t) (Tt.yc (v N j ω).2 t') < ρm) {N j : ℕ} (hj : (𝒟).j₀ ≤ j)
    (hN1 : 1 / ((N + 1 : ℕ) : ℝ) < δm)
    (hN2 : ((dP + 1 : ℕ) : ℝ) * Tt.CH / ((N + 1 : ℕ) : ℝ) < ρm)
    (i : Fin (Md.M₀ hφ hφ1 hr + 1)) (w : (ℤ × 𝒜p) × (ℕ × P.𝒜))
    (hne : (Md.altE hφ hφ1 hr t cell N j i w).Nonempty) :
    AltCells DL Tt.K Tt.Ch j w.1.1 (gl w.1.2) w.2 (Md.ctrE hφ hφ1 hr t cell N j i w).2.1 ζ Tt.CH
      (Bx + 1) ρm (Tt.lam w.1.2) (Tt.c₀ w.1.2) (Tt.cw w.1.2) (Tt.yc w.1.2)
      (Md.altE hφ hφ1 hr t cell N j i w) (Gd j) := by
  have hwit : ∀ c ∈ Md.altE hφ hφ1 hr t cell N j i w, ∃ q, failQ 𝒪[DL] T H Φ Bad N j q ∧
      q ∉ Md.excOf hφ hφ1 hr t N j ∧ v N j q.1 = w.1 ∧ q.2 = w.2 ∧ cell N j q.1 = c ∧
      |Md.ξ₂ N j q - (Md.ctrE hφ hφ1 hr t cell N j i w).2.1| < ζ := by
    intro c hc
    obtain ⟨q, h1, h2, h3, h4, h5⟩ := Md.mem_altE hφ hφ1 hr t cell N j i w c hc
    refine ⟨q, h1, h2, congrArg Prod.fst h3, congrArg Prod.snd h3, h4, ?_⟩
    have h6 : dist (Md.ξ₂ N j q) (Md.ctrE hφ hφ1 hr t cell N j i w).2.1 ≤
        dist (xiOf 𝒪[DL] (srcCone I.G P) Md.ξ₂ N j q) (Md.ctrE hφ hφ1 hr t cell N j i w) := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    rw [← Real.dist_eq]
    exact h6.trans_lt h5
  obtain ⟨c, hc⟩ := hne
  obtain ⟨q, hf, hq, hv1, hq2, -, hξ⟩ := hwit c hc
  have hqe : q ∉ Md.Exc t.e N j := fun h => hq (Or.inl h)
  have hpq := hpair N j q hf hqe
  have hgq := hgl N j q.1 hf.1
  have hcq : P.cmp (PlaqueAtlasT.earlyPt P j q.1).1.2 ∈ I.G.completeC := hf.2.1.2
  have hlamq := Tt.hlam N j q.1 hf.1 hf.2.1
  have hycq := Tt.hyc N j q.1 hf.1 hf.2.1
  have hδq := hδ N j q.1 hf.1 hf.2.1
  have hHcq := hpq.1.hHc
  have hHwq := hpq.1.hHw
  have hl1 := DL.hln1 j q.1 (hHL j hf.1)
  rw [← hgq] at hcq hl1
  rw [hv1] at hcq hl1 hlamq hycq hδq hHcq hHwq
  rw [hq2] at hHcq hHwq
  refine
    { hb := hcq
      hln := hl1
      h0 := Tt.hc0 _
      hw0 := Tt.hcw _
      hlam := Tt.hlmin.trans_le hlamq.1
      hy1 := hlamq.2.2
      hyK := hycq
      hmesh := fun c t ht t' ht' => hδq t (AltCells.mem_cube ht) t' (AltCells.mem_cube ht') ?_
      hHc := hHcq
      hHw := hHwq
      ha₀ := ?_
      hN := hN2
      hwit := fun c hc => ?_ }
  · refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun k => ?_) hN1
    rw [Real.dist_eq]
    exact abs_sub_lt_of_mem_gridCell ht ht' k
  · have h1 := hpq.2.hCξ
    have h2 := abs_sub_abs_le_abs_sub (Md.ctrE hφ hφ1 hr t cell N j i w).2.1 (Md.ξ₂ N j q)
    rw [abs_sub_comm] at h2
    linarith
  · obtain ⟨q, hf, hq, hv1, hq2, hcell, hξ⟩ := hwit c hc
    have hqe : q ∉ Md.Exc t.e N j := fun h => hq (Or.inl h)
    have hpq := hpair N j q hf hqe
    refine ⟨q.1, hHL j hf.1, (P.earlyPt_mem_iff j q.1).1
      ((PlaqueAtlasT.earlyPt_mem_iff P j q.1).1 hf.2.1), hpq.2.hK, ?_, hGd j q.1 hj fun h =>
        hq (Or.inr ⟨h, mem_univ _⟩), ?_, ?_⟩
    · rw [← hgl N j q.1 hf.1, hv1]
    · rw [← hv1, ← hq2, ← hpq.2.hξ₂]; exact hξ.le
    · obtain ⟨t, ht, he⟩ := Tt.hcube N j q.1 hf.1 hf.2.1
      rw [hcell] at ht
      rw [hv1] at he
      exact ⟨t, ht, he⟩

/-- **The map of an alternative and its allowed map** (tex 3510–3517): the orthonormal frame `E` of
the
plane `F` of the label, and `a = e^{-m} a₀ b₀` -/
theorem exists_map (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (PlaqueAtlasT.earlyPt P j ω).1)
    (hHL : ∀ j, H j ⊆ DL.H j) {ζ : ℝ} {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL)
    (hpair : ∀ N j q, failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc t.e N j →
      PairOK P Kr v gl Tt.c₀ Tt.cw Tt.Cb Tt.CΔ Tt.Cdw Tt.CH N j q ∧ PairWit DL T v Md.ξ₂ Bx N j q)
    {N j : ℕ} (i : Fin (Md.M₀ hφ hφ1 hr + 1)) (w : (ℤ × 𝒜p) × (ℕ × P.𝒜))
    (hne : (Md.altE hφ hφ1 hr t cell N j i w).Nonempty) {a₀ : ℝ} (ha₀ : |a₀| ≤ Bx + 1) :
    ∃ E ∈ orthFrames I.G.V.N (r + 1), LinearMap.range (Matrix.of E).mulVecLin =
        DL.Gp (gl w.1.2) ⊔ Submodule.span ℝ {DL.ln (gl w.1.2)} ∧
      ∃ a : Fin 1 → ℝ, ‖a‖ ≤ T.B ∧ ∀ c : Fin (p + 1) → ℝ,
        cPV I.G.V (p + 1) * Real.exp (w.1.1 : ℝ) *
        eucl ((absProj I.G * gIncL I.G P (gl w.1.2) w.2) *ᵥ c -
          I.G.V.Ωf (labFrame I.G P (gl w.1.2) *ᵥ c) (labRow I.G P (gl w.1.2)) •
            (CgL I.G.V (DL.ln (gl w.1.2)) *ᵥ a)) ≤
        ‖BlL I.G P w.1.1 (gl w.1.2) w.2 a₀ (DL.ln (gl w.1.2)) (Matrix.of E) c‖ := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨q, hf, hq, h3, -, -⟩ := Md.mem_altE hφ hφ1 hr t cell N j i w c hc
  have hv1 : v N j q.1 = w.1 := congrArg Prod.fst h3
  have hq2 : q.2 = w.2 := congrArg Prod.snd h3
  have hpq := hpair N j q hf fun h => hq (Or.inl h)
  have hFq := DL.hFp j q.1 (hHL j hf.1)
  have hlate := hpq.2.hlate
  have htr := hpq.1.htr
  have hPF := DL.hPF j q.1 (hHL j hf.1)
  rw [← hgl N j q.1 hf.1, hv1] at hFq htr hPF
  rw [hv1] at hlate
  rw [hq2] at htr
  obtain ⟨E, hE, hEF⟩ := exists_orthFrame hFq
  have hlowq : ∀ (c : Fin (p + 1) → ℝ) (a₁ : Fin 1 → ℝ),
      ∃ u ∈ DL.Gp (gl w.1.2) ⊔ Submodule.span ℝ {DL.ln (gl w.1.2)}, eucl u ≤ 1 ∧
        cPV I.G.V (p + 1) * eucl ((absProj I.G * gIncL I.G P (gl w.1.2) w.2) *ᵥ c -
          CgL I.G.V (DL.ln (gl w.1.2)) *ᵥ a₁) ≤
        I.G.V.absP ((absProj I.G * gIncL I.G P (gl w.1.2) w.2) *ᵥ c -
          CgL I.G.V (DL.ln (gl w.1.2)) *ᵥ a₁) ⬝ᵥ (I.G.V.J *ᵥ u) := fun c a₁ => by
    have e : (absProj I.G * gIncL I.G P (gl w.1.2) w.2) *ᵥ c =
        I.G.V.incl (I.G.V.absP (gIncL I.G P (gl w.1.2) w.2 *ᵥ c)) := by
      rw [← mulVec_mulVec, absProj, LinearMap.toMatrix'_mulVec]; rfl
    rw [e]
    exact hlow_CgL I.G.V htr hPF
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) c a₁
  refine ⟨E, hE, hEF, (Real.exp (-(w.1.1 : ℝ)) * a₀) • fun _ => 1, ?_, fun c =>
    BlL_lower I.G P hE hEF hlowq (fun u _ => CgL_pairing I.G.V _ u) c⟩
  have hb₀ : ‖(fun _ => 1 : Fin 1 → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by
    simp
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hb₀).trans ?_
  exact (mul_le_mul_of_nonneg_left ha₀ (Real.exp_pos _).le).trans hlate

/-- the lower bound of the strips (tex 3514: `σ_τ`) -/
noncomputable def sig : ℝ :=
  min (cPV I.G.V (p + 1) * Real.exp (-2) * (T.τ * T.c) / Tt.Cb) (T.τ * T.cr / Tt.Cb)

omit [FiniteDimensional ℝ Q] in
lemma sig_pos : 0 < Tt.sig := by
  have h1 := cPV_pos I.G.V (q := p + 1)
  have h2 := Tt.hτ
  have h3 := Tt.hc
  have h4 := Tt.hcr
  have h5 := Tt.hCb
  exact lt_min (by positivity) (by positivity)

/-- **The test inputs of the builder** (`Disc38Repair.TestsInRE`) for strip numbers `V` with
`σ = σ_τ`,
from the bounds of the pairs and the clause on the map `𝖡` -/
noncomputable def toTests {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hζB : Tt.CΔ + ζ ≤ T.B)
    {εL : ℝ≥0∞} (t : Md.Thr hφ hφ1 hr ζ εL)
    (hpair : ∀ N j q, failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc t.e N j →
      PairOK P Kr v gl Tt.c₀ Tt.cw Tt.Cb Tt.CΔ Tt.Cdw Tt.CH N j q ∧ PairWit DL T v Md.ξ₂ Bx N j q)
    (V : VolPar) (hσ : V.σ = Tt.sig)
    (hrow : ∀ N j q, V.N₀ ≤ N → (𝒟).j₀ ≤ j → failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc t.e N j →
      T.top = true → ¬ (𝒪[DL]).ROK T (((v N j q.1).1, gl (v N j q.1).2), q.2) →
      RowGeom 𝒪[DL] V.sR T.Brow T.τr ζ Bx (N + 1) (dP + 1)
        (Tt.c₀ (v N j q.1).2) (Tt.cw (v N j q.1).2) (gl (v N j q.1).2) q.2)
    (hκΔ : Real.sqrt I.G.V.dV * ζ + ((dP + 1 : ℕ) : ℝ) * (Tt.Cdw + 0 *
      (Real.sqrt I.G.V.dV * (Tt.CΔ + ζ))) / ((V.N₀ + 1 : ℕ) : ℝ) ≤ V.κg)
    (hH : ∀ N j, V.N₀ ≤ N → (𝒟).j₀ ≤ j → ∀ i (w : (ℤ × 𝒜p) × (ℕ × P.𝒜)),
      (Md.altE hφ hφ1 hr t cell N j i w).Nonempty →
      ∃ (Bl : (Fin (p + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin V.k')) (a : Fin 1 → ℝ), ‖a‖ ≤ T.B ∧
        (∀ c, cPV I.G.V (p + 1) * Real.exp (w.1.1 : ℝ) *
          eucl ((absProj I.G * gIncL I.G P (gl w.1.2) w.2) *ᵥ c -
            I.G.V.Ωf (labFrame I.G P (gl w.1.2) *ᵥ c) (labRow I.G P (gl w.1.2)) •
              (CgL I.G.V (DL.ln (gl w.1.2)) *ᵥ a)) ≤ ‖Bl c‖) ∧
        ∀ x ∈ remSet (Md.altE hφ hφ1 hr t cell N j i w) (Bl (Tt.c₀ w.1.2))
          (fun i => Bl (Tt.cw w.1.2 i)) V.κg, VolTest V (Bl (Tt.c₀ w.1.2))
            (fun i => Bl (Tt.cw w.1.2 i)) (remSet (Md.altE hφ hφ1 hr t cell N j i w)
              (Bl (Tt.c₀ w.1.2)) (fun i => Bl (Tt.cw w.1.2 i)) V.κg) x) :
    TestsInRE H v dP cell Φ Bad (Md.excOf hφ hφ1 hr t) 𝒪[DL] T (srcCone I.G P) Md.ξ₂ ζ
      (Md.M₀ hφ hφ1 hr) (Md.altE hφ hφ1 hr t cell) V gl where
  c₀ := Tt.c₀
  cw := Tt.cw
  hcube := Tt.hcube
  Cb := Tt.Cb
  hCb := Tt.hCb
  hbasis := fun N j q hf hq => (hpair N j q hf fun h => hq (Or.inl h)).1.hbasis
  CΔ := Tt.CΔ
  Cdw := Tt.Cdw
  Cyw := 0
  hCΔ := fun N j q hf hq => (hpair N j q hf fun h => hq (Or.inl h)).1.hCΔ
  hDw := fun N j q hf hq i => ⟨(hpair N j q hf fun h => hq (Or.inl h)).1.hDw i,
    (by
      show |I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j q.1).1 *ᵥ Tt.cw (v N j q.1).2 i)
        (labRow I.G P (PlaqueAtlasT.earlyPt P j q.1).1)| ≤ 0
      have h2 : P.cmp (PlaqueAtlasT.earlyPt P j q.1).1.2 ∈ I.G.completeC := hf.2.1.2
      rw [labFrame_pair I.G P h2, Tt.hcw, abs_zero])⟩
  Lκ := Bx
  hκ := fun N j q hf hq => ⟨(hpair N j q hf fun h => hq (Or.inl h)).1.hκ,
    (hpair N j q hf fun h => hq (Or.inl h)).2.hκ⟩
  cΨ := cPV I.G.V (p + 1)
  hcΨ := cPV_pos I.G.V
  hH := fun N j hN hj i w _ hne => hH N j hN hj i w hne
  hR := fun N j hN hj i w htop hrok hne => by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨q, hf, hq, h3, -, -⟩ := Md.mem_altE hφ hφ1 hr t cell N j i w c hc
    have hv1 : v N j q.1 = w.1 := congrArg Prod.fst h3
    have hq2 : q.2 = w.2 := congrArg Prod.snd h3
    have h := hrow N j q hN hj hf (fun h => hq (Or.inl h)) htop
    rw [hv1, hq2] at h
    exact h hrok
  hτ := Tt.hτ
  hc := Tt.hc
  hcr := Tt.hcr
  hζ0 := hζ0
  hζ1 := hζ1
  hB := hζB
  hσH := hσ.le.trans (min_le_left _ _)
  hσΔ := hσ.le.trans (min_le_right _ _)
  hκΔ := hκΔ

/-- the threshold `t` of the errors together with the removed sources `SL` -/
def mkThr {ζ : ℝ} {e : Md.E}
    (h1 : ∀ N j q, failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc e N j →
      ∃ x ∈ Md.Wt e (Md.vOf (wq v N j q)),
        ((Md.π x).1, (Md.π x).2.1, Md.ιQ (Md.vOf (wq v N j q)) (Md.π x).2.2) = xiOf 𝒪[DL]
          (srcCone I.G P) Md.ξ₂ N j q)
    (h2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => (𝒟).j₀ ≤ j),
        hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j (Md.Exc e N j) ≤ ENNReal.ofReal (ε * N))
    (h3 : ∀ d : Md.V, ∃ S : Finset (ℝ × ℝ × Q), S.card ≤ Md.M₀ hφ hφ1 hr ∧
      ∀ x ∈ Md.Wt e d, ∃ ξ ∈ S, dist (Md.π x) ξ < ζ / Md.Cι)
    (SL : ℕ → Set (unitAreaLocus A)) (hSL : ∀ j, MeasurableSet (SL j)) {εL : ℝ≥0∞}
    (hSLm : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => (𝒟).j₀ ≤ j), ρ (SL j) ≤
      N * εL) : Md.Thr hφ hφ1 hr ζ εL where
  e := e
  hwit := h1
  hmass := h2
  hcov := h3
  SL := SL
  hSL := hSL
  hSLm := hSLm

end PatchTests

/-- **The averaged mass of the removed sources** (tex 3503–3505, 3573–3576: "the last term covers
early
indices"): sets of mass at most `C' e^{-cu}` at the visits `j ≥ L u` and arbitrary ones before have
averaged mass at most `(C' + 1) e^{-cu}` for large `N` -/
theorem sum_removed_le {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasure ρ]
    {R j₀ : ℕ}
    {e C' : ℝ} (he : 0 < e) (hC' : 0 ≤ C') {SL : ℕ → Set Z}
    (h : ∀ j, R ≤ j → ρ (SL j) ≤ ENNReal.ofReal (C' * e)) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), ρ (SL j) ≤
      N * ENNReal.ofReal ((C' + 1) * e) := by
  have hT : Tendsto (fun N : ℕ => (N : ℝ) * e) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const he
  filter_upwards [hT.eventually_ge_atTop ((R : ℝ) * (ρ univ).toReal)] with N hN
  have h1 : ∀ j, ρ (SL j) ≤ ENNReal.ofReal (C' * e) + if j < R then ρ univ else 0 := fun j => by
    by_cases hj : j < R
    · rw [ite_eq_left hj]; exact (measure_mono (subset_univ _)).trans le_add_self
    · rw [ite_eq_right hj, add_zero]; exact h j (not_lt.1 hj)
  have h2 : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j), ρ (SL j) ≤
      ∑ j ∈ Finset.Icc 1 N, (ENNReal.ofReal (C' * e) + if j < R then ρ univ else 0) :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
      (Finset.sum_le_sum fun j _ => h1 j)
  refine h2.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    add_mul, one_mul, ENNReal.ofReal_add (by positivity) he.le, mul_add]
  refine add_le_add le_rfl ?_
  have h3 : ∑ j ∈ Finset.Icc 1 N, (if j < R then ρ univ else 0) ≤ (R : ℝ≥0∞) * ρ univ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    rw [Nat.cast_le]
    refine (Finset.card_le_card (t := Finset.range R) fun j hj => ?_).trans_eq (Finset.card_range R)
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  refine h3.trans ?_
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_toReal (measure_ne_top ρ univ), ← ENNReal.ofReal_natCast R,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hN

section Final

variable {DL : FlagLabelIn I FI Fg Fk P Kr} {dP : ℕ} {Bx : ℝ}
  {cell : (N : ℕ) → ℕ → unitAreaLocus A → (Fin (dP + 1) → Fin (N + 1))}
  {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1} {hr : 0 < rT}
  {Md : AltModelSE rT Bad (objD DL hρM hρC R) T
    (srcCone I.G P) H v Φ φ lc Ψ Ret hv κ'} {gl : 𝒜p → ℕ × P.𝒜}

/-- **What the length test gives at one `u`** (a statement of the proof; proved in rank one and in
rank
`≥ 2` below): removed sources `SL`, a property `Gd` of the other late sources, and for every small
`ζ` a
mesh `ρ_m` such that for all `s_R, N₀` there are strip numbers `V` with the clause of the builder
for
all sets of cells with `AltCells` -/
def LenAt {cD cA cB : ℝ → ℝ} {Rb : ℝ}
    (Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb) (Ml cl : ℝ) (u : ℕ) : Prop :=
  ∃ (Gd : ℕ → unitAreaLocus A → Prop) (SL : ℕ → Set (unitAreaLocus A)),
    (∀ j, MeasurableSet (SL j)) ∧
    (∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => (𝒟).j₀ ≤ j), ρ (SL j) ≤
      N * ENNReal.ofReal (Ml * Real.exp (-(cl * u)))) ∧ (∀ j ω, ω ∉ SL j → Gd j ω) ∧
    ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ ζ, 0 < ζ → ζ ≤ ζ₀ → ∃ ρm : ℝ, 0 < ρm ∧ ∀ (sR : ℝ) (N₀ : ℕ),
      ∃ V : VolPar, V.σ = Tt.sig ∧ V.κg = Real.exp (-(u : ℝ)) ∧ V.sR = sR ∧ V.N₀ = N₀ ∧
        (V.mg : ℝ) * V.hg * (V.δv + 32 * V.θg) ≤ Ml * Real.exp (-(cl * u)) ∧
        ∀ {N j : ℕ} {mm : ℤ} {b b' : ℕ × P.𝒜} {a₀ lam : ℝ} {c₀ : Fin (p + 1) → ℝ}
          {cw : Fin (dP + 1) → Fin (p + 1) → ℝ} {y : (Fin (dP + 1) → ℝ) → Tt.𝒴}
          {Al : Finset (Fin (dP + 1) → Fin (N + 1))}, Tt.lmin ≤ lam → lam ≤ Tt.lmax →
          AltCells DL Tt.K Tt.Ch j mm b b' a₀ ζ Tt.CH (Bx + 1) ρm lam c₀ cw y Al (Gd j) →
          ∀ E ∈ orthFrames I.G.V.N (r + 1), LinearMap.range (Matrix.of E).mulVecLin =
            DL.Gp b ⊔ Submodule.span ℝ {DL.ln b} →
          ∃ Bl : (Fin (p + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin V.k'),
            (∀ c, ‖Bl c‖ = ‖BlL I.G P mm b b' a₀ (DL.ln b) (Matrix.of E) c‖) ∧
            ∀ x ∈ remSet Al (Bl c₀) (fun i => Bl (cw i)) V.κg,
              VolTest V (Bl c₀) (fun i => Bl (cw i))
                (remSet Al (Bl c₀) (fun i => Bl (cw i)) V.κg) x

/-- **The packages from the length test** (tex 3566–3577), in the paper's order of choices -/
theorem pkgAt_of_lenAt {cD cA cB : ℝ → ℝ} {Rb : ℝ}
    (Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb)
    (hM : ∀ᶠ e in Md.l, ∀ N j q, failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc e N j →
      PairOK P Kr v gl Tt.c₀ Tt.cw Tt.Cb Tt.CΔ Tt.Cdw Tt.CH N j q ∧ PairWit DL T v Md.ξ₂ Bx N j q)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (PlaqueAtlasT.earlyPt P j ω).1)
    (hHL : ∀ j, H j ⊆ DL.H j)
    {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hrow : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ e in Md.l, ∀ᶠ N₀ : ℕ in atTop, ∀ N j q, N₀ ≤ N → (𝒟).j₀ ≤ j →
      failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc e N j → T.top = true →
      ¬ (𝒪[DL]).ROK T (((v N j q.1).1, gl (v N j q.1).2), q.2) →
        RowGeom 𝒪[DL] (Cs * (ζ + 1 / ((N₀ : ℝ) + 1))) T.Brow T.τr ζ Bx (N + 1) (dP + 1)
          (Tt.c₀ (v N j q.1).2) (Tt.cw (v N j q.1).2) (gl (v N j q.1).2) q.2)
    {Ml cl : ℝ} (hcl : 0 < cl)
    (hu : ∀ᶠ u : ℕ in atTop, LenAt Tt Ml cl u) :
    PkgAt H v dP cell Φ Bad rT 𝒪[DL] T (srcCone I.G P) φ lc Ψ hφ hφ1 hr Ret hv κ' Md gl := by
  refine ⟨Tt.sig, Ml, cl, Cs, Tt.sig_pos, hcl, ?_⟩
  filter_upwards [hu] with u ⟨Gd, SL, hSL, hSLm, hGd, ζ₀, hζ₀, hV⟩
  set κg := Real.exp (-(u : ℝ)) with hκg
  have hκ0 : 0 < κg := Real.exp_pos _
  have hsq : 0 ≤ Real.sqrt I.G.V.dV := Real.sqrt_nonneg _
  have hev : ∀ x : ℝ, 0 < x → ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ ≤ x := fun x hx =>
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hx))
  filter_upwards [hrow, self_mem_nhdsWithin, hev _ hζ₀, hev 1 one_pos,
    hev _ (sub_pos.2 Tt.hB), hev (κg / (2 * (Real.sqrt I.G.V.dV + 1))) (by positivity)]
    with ζ hrow hζ0 hζζ hζ1 hζB hζκ
  obtain ⟨e, ⟨h1, h2⟩, h3, hpair, hrow⟩ := (Md.hemb.and_eventually
    (((Md.exists_M₀ hφ hφ1 hr).choose_spec _ (div_pos hζ0 (one_pos.trans_le Md.hCι))).and
      (hM.and hrow))).exists
  have hζ0' : 0 < ζ := hζ0
  obtain ⟨ρm, hρm, hVN⟩ := hV ζ hζ0' hζζ
  obtain ⟨δm, hδm, hδ⟩ := Tt.hequi ρm hρm
  refine ⟨PatchTests.mkThr h1 h2 h3 SL hSL hSLm, ?_⟩
  -- the mesh
  have hto : ∀ Ct : ℝ, Tendsto (fun N : ℕ => Ct / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := fun Ct =>
    (tendsto_const_nhds (x := Ct)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hm1 : ∀ᶠ N₀ : ℕ in atTop, ∀ N, N₀ ≤ N → 1 / ((N + 1 : ℕ) : ℝ) < δm :=
    eventually_forall_ge_atTop.2 ((hto 1).eventually_lt_const hδm)
  have hm2 : ∀ᶠ N₀ : ℕ in atTop, ∀ N, N₀ ≤ N →
      ((dP + 1 : ℕ) : ℝ) * Tt.CH / ((N + 1 : ℕ) : ℝ) < ρm :=
    eventually_forall_ge_atTop.2 ((hto _).eventually_lt_const hρm)
  have hm3 := (hto (((dP + 1 : ℕ) : ℝ) * (Tt.Cdw + 0 *
      (Real.sqrt I.G.V.dV * (Tt.CΔ + ζ))))).eventually_lt_const (half_pos hκ0)
  filter_upwards [hrow, hm1, hm2, hm3] with N₀ hrow hm1 hm2 hm3
  obtain ⟨V, hσ, hκ, hsR, hVN₀, hδ', hcl'⟩ := hVN (Cs * (ζ + 1 / ((N₀ : ℝ) + 1))) N₀
  have hsR0 : 0 ≤ Cs * (ζ + 1 / ((N₀ : ℝ) + 1)) := by
    positivity
  refine ⟨⟨V, Tt.toTests hζ0'.le hζ1 (by linarith) _ hpair V hσ ?_ ?_ ?_⟩, hσ.ge, hκ.le, ?_, hδ',
    ?_, ?_⟩
  · rw [hsR, hVN₀]; exact fun N j q hN hj hf hq ht hR => hrow N j q hN hj hf hq ht hR
  · rw [hVN₀, hκ]
    have h5 : Real.sqrt I.G.V.dV * ζ ≤ κg / 2 := by
      calc Real.sqrt I.G.V.dV * ζ ≤
          (Real.sqrt I.G.V.dV + 1) * (κg / (2 * (Real.sqrt I.G.V.dV + 1))) :=
            mul_le_mul (by linarith) hζκ hζ0'.le (by positivity)
        _ = κg / 2 := by field_simp
    linarith [hm3.le]
  · intro N j hN hj i w hne
    rw [hVN₀] at hN
    have hAC := Tt.altCells hgl hHL hζ1 (PatchTests.mkThr h1 h2 h3 SL hSL hSLm) hpair
      (Gd := Gd) (fun j ω _ h => hGd j ω h) (ρm := ρm) (δm := δm) hδ hj (hm1 N hN) (hm2 N hN)
        i w hne
    obtain ⟨E, hE, hEF, a, ha, hle⟩ := Tt.exists_map hgl hHL
      (PatchTests.mkThr h1 h2 h3 SL hSL hSLm) hpair i w hne hAC.ha₀
    obtain ⟨hl1, hl2⟩ : Tt.lmin ≤ Tt.lam w.1.2 ∧ Tt.lam w.1.2 ≤ Tt.lmax := by
      obtain ⟨c, hc⟩ := hne
      obtain ⟨q, hf, -, h3', -, -⟩ := Md.mem_altE hφ hφ1 hr _ cell N j i w c hc
      have hv1 : v N j q.1 = w.1 := congrArg Prod.fst h3'
      have h := Tt.hlam N j q.1 hf.1 hf.2.1
      rw [hv1] at h
      exact ⟨h.1, h.2.1⟩
    obtain ⟨Bl, hBl, hx⟩ := hcl' hl1 hl2 hAC E hE hEF
    exact ⟨Bl, a, ha, fun c => (hle c).trans_eq (hBl c).symm, hx⟩
  · have h6 := V.hθ
    have h7 := V.hδv
    show 0 ≤ V.δv + 32 * V.θg
    positivity
  · show 0 ≤ V.sR
    rw [hsR]; exact hsR0
  · show V.sR ≤ _
    rw [hsR]

/-- the frames of `orthFrames` are independent -/
lemma injective_of_mem_orthFrames {n k : ℕ} {E : Fin n → Fin k → ℝ} (hE : E ∈ orthFrames n k) :
    Function.Injective (Matrix.of E).mulVec := injective_orth hE

end Final

section Cases

variable {T : TestPar} {dP : ℕ} {Bx : ℝ}
  {cell : (N : ℕ) → ℕ → unitAreaLocus A → (Fin (dP + 1) → Fin (N + 1))}
  {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1} {hr : 0 < rT} {gl : 𝒜p → ℕ × P.𝒜}

/-- **`k = 1`** (tex 3492–3494, 3569–3570): "For `k = 1` take `ζ = e^{-u}` and use the strip
estimate
directly on `𝖡, 𝖡'`": no source is removed, no point remains -/
theorem lenAt_one {Fg : FlatBundle FI 0 → bSub FI 0} {Fk : FlatBundle FI 0 → bSub FI (0 + 1)}
    {DL : FlagLabelIn I FI Fg Fk P Kr}
    {Md : AltModelSE rT Bad (objD DL hρM hρC R) T (srcCone I.G P) H v Φ φ lc Ψ Ret hv κ'}
    (hbg : ∀ ω, piB FI 0 (Fg ω).1 = ω)
    (hbk : ∀ ω, piB FI (0 + 1) (Fk ω).1 = ω) {cD cA cB : ℝ → ℝ} {Rb : ℝ}
    (Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb) (u : ℕ) :
    LenAt Tt 8 1 u := by
  have hκ0 : 0 < Real.exp (-(u : ℝ)) := Real.exp_pos _
  have hκ1 : Real.exp (-(u : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  refine ⟨fun _ _ => True, fun _ => ∅, fun _ => MeasurableSet.empty,
    Eventually.of_forall fun N => by simp, fun _ _ _ => trivial, Real.exp (-(u : ℝ)) / 2,
    half_pos hκ0, fun ζ hζ hζ' => ⟨Real.exp (-(u : ℝ)) / 2, half_pos hκ0, fun sR N₀ => ?_⟩⟩
  refine ⟨{ k' := 1, hk' := one_pos, σ := Tt.sig, κg := Real.exp (-(u : ℝ)),
            θg := Real.exp (-(u : ℝ)) / 4, δv := 0, ηg := 0, hg := 1, mg := 1, hσ := Tt.sig_pos,
            hκg := hκ0, hhg := one_pos, hmg := by norm_num, hηg := by positivity, hη0 := le_rfl,
            hθ1 := by linarith, hδv := le_rfl, sR := sR, N₀ := N₀ },
    rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul, zero_add]
    linarith
  · intro N j mm b b' a₀ lam c₀ cw y Al _ _ hAC E hE hEF
    refine ⟨BlL I.G P mm b b' a₀ (DL.ln b) (Matrix.of E), fun _ => rfl, fun x hx => ?_⟩
    exfalso
    have h := hAC.rem_empty hbg hbk hE hEF (κg := Real.exp (-(u : ℝ))) (by linarith)
    exact (h ▸ hx : x ∈ (∅ : Set _))

/-- **`k ≥ 2`** (tex 3495–3562): the sources removed at the visits `j ≥ R = L u` are the rows that
are not
good, all sources at the visits `j < R` -/
theorem lenAt_succ {l : ℕ} {Fg : FlatBundle FI 0 → bSub FI (l + 1)}
    {Fk : FlatBundle FI 0 → bSub FI (l + 1 + 1)} {DL : FlagLabelIn I FI Fg Fk P Kr}
    {Md : AltModelSE rT Bad (objD DL hρM hρC R) T (srcCone I.G P) H v Φ φ lc Ψ Ret hv κ'}
    (hbg : ∀ ω, piB FI (l + 1) (Fg ω).1 = ω) (hbk : ∀ ω, piB FI (l + 1 + 1) (Fk ω).1 = ω)
    {cD cA cB : ℝ → ℝ} {Rb : ℝ}
    (Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb) (hG : GoodRowsAt I FI Fg Fk ρ) :
    ∃ Ml cl : ℝ, 0 < cl ∧ ∀ᶠ u : ℕ in atTop, LenAt Tt Ml cl u := by
  obtain ⟨hl, D₁, ε, L, C, C', c, hD, hLg, hεL, hc, hgood⟩ := hG (Nat.succ_pos l)
  set Cc : ℝ := max (Tt.CH + (Bx + 1) + ((dP + 1 : ℕ) : ℝ) * Tt.CH) 0 with hCc
  obtain ⟨cθ, hcθ, hdv⟩ := discrete_volTest I FI hl Tt.hKc Tt.hCh (isCompact_orthFrames _ _)
    (fun E hE => injective_of_mem_orthFrames hE) (Cc := Cc) (le_max_right _ _) hD hLg hεL
  set hgv : ℝ := (max Tt.lmax 1)⁻¹ with hhgv
  have hmx : 0 < max Tt.lmax 1 := lt_max_of_lt_right one_pos
  have hgv0 : 0 < hgv := inv_pos.2 hmx
  set mgv : ℕ := ⌈max Tt.lmax 1⌉₊ with hmgv
  have hmgv1 : 1 ≤ (mgv : ℝ) * hgv := by
    rw [hhgv, ← div_eq_mul_inv, one_le_div hmx]
    exact Nat.le_ceil _
  set Cδ : ℝ := |C| / (Tt.lmin * hgv) with hCδ
  have hlg : 0 < Tt.lmin * hgv := mul_pos Tt.hlmin hgv0
  have hCδ0 : 0 ≤ Cδ := by positivity
  set cl : ℝ := min c D₁ with hcl
  have hcl0 : 0 < cl := lt_min hc hD
  set Ml : ℝ := max (|C'| + 1) (mgv * hgv * (Cδ + 32 * cθ)) with hMl
  refine ⟨Ml, cl, hcl0, ?_⟩
  filter_upwards [hdv] with u ⟨hθ, hCT⟩
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have he1 : Real.exp (-c * u) ≤ Real.exp (-(cl * u)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (min_le_left c D₁) hu0
    rw [← hcl] at this
    linarith
  have he2 : Real.exp (-(D₁ * u)) ≤ Real.exp (-(cl * u)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right (min_le_right c D₁) hu0
    rw [← hcl] at this
    linarith
  classical
  let Bd : ℕ → Set (unitAreaLocus A) := fun j => {x | ¬ GoodRow I FI Fg Fk (I.wCan FI Fg Fk) j
    ((L * u : ℕ) : ℝ) (D₁ * u) ε (C * Real.exp (-c * u)) (τB FI x)}
  let SL : ℕ → Set (unitAreaLocus A) := fun j =>
    if j < L * u then univ else toMeasurable ρ (Bd j)
  refine ⟨fun j ω => GoodRow I FI Fg Fk (I.wCan FI Fg Fk) j ((L * u : ℕ) : ℝ) (D₁ * u) ε
    (C * Real.exp (-c * u)) (τB FI ω), SL, fun j => ?_, ?_, fun j ω hω => ?_, ?_⟩
  · by_cases hj : j < L * u
    · simp only [SL, hj, ↓reduceIte, MeasurableSet.univ]
    · simp only [SL, hj, ↓reduceIte]; exact measurableSet_toMeasurable _ _
  · have h1 := sum_removed_le ρ (R := L * u) (j₀ := (𝒟).j₀) (SL := SL) (Real.exp_pos (-c * u))
      (abs_nonneg C') fun j hj => by
        simp only [SL, not_lt.2 hj, ↓reduceIte]
        rw [measure_toMeasurable]
        obtain ⟨B, hB, hBg⟩ := hgood u j hj
        refine (measure_mono fun x hx => ?_).trans (hB.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le)))
        by_contra hxB
        exact hx (hBg x hxB)
    refine h1.mono fun N hN => hN.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul (le_max_left _ _) he1 (Real.exp_pos _).le
      ((by positivity : (0 : ℝ) ≤ |C'| + 1).trans (le_max_left _ _))
  · by_contra h
    refine hω ?_
    by_cases hj : j < L * u
    · simp only [SL, hj, ↓reduceIte, mem_univ]
    · simp only [SL, hj, ↓reduceIte]
      exact subset_toMeasurable ρ (Bd j) h
  · refine ⟨Real.exp (-DL.Ce) * Real.exp (-((D₁ + 2) * u)), by positivity, fun ζ hζ hζ' => ?_⟩
    have hz : Real.exp DL.Ce * ζ ≤ Real.exp (-((D₁ + 2) * u)) := by
      calc _ ≤ Real.exp DL.Ce * (Real.exp (-DL.Ce) * Real.exp (-((D₁ + 2) * u))) :=
            mul_le_mul_of_nonneg_left hζ' (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    obtain ⟨ρm, hρm, hct⟩ := hCT _ (by positivity) hz
    refine ⟨ρm, hρm, fun sR N₀ => ?_⟩
    have hδv0 : 0 ≤ Cδ * Real.exp (-c * u) := by positivity
    refine ⟨lenPar (l + 2) (Nat.succ_pos _) cθ D₁ u hcθ hθ Tt.sig (Cδ * Real.exp (-c * u)) hgv sR
      mgv N₀ Tt.sig_pos hδv0 hgv0 hmgv1, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show (mgv : ℝ) * hgv * (Cδ * Real.exp (-c * u) + 32 * (cθ * Real.exp (-(D₁ * u)))) ≤ _
      have h2 : Cδ * Real.exp (-c * u) + 32 * (cθ * Real.exp (-(D₁ * u))) ≤
          (Cδ + 32 * cθ) * Real.exp (-(cl * u)) := by
        have h3 := mul_le_mul_of_nonneg_left he1 hCδ0
        have h4 := mul_le_mul_of_nonneg_left he2 hcθ.le
        nlinarith
      calc _ ≤ (mgv : ℝ) * hgv * ((Cδ + 32 * cθ) * Real.exp (-(cl * u))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (mgv * hgv * (Cδ + 32 * cθ)) * Real.exp (-(cl * u)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · intro N j mm b b' a₀ lam c₀ cw y Al hl1 hl2 hAC E hE hEF
      refine ⟨BlL I.G P mm b b' a₀ (DL.ln b) (Matrix.of E), fun _ => rfl, ?_⟩
      have hlam : 0 < lam := hAC.hlam
      refine hAC.volTest hbg hbk le_rfl (le_max_left _ _) hct hE hEF Tt.sig
        (Cδ * Real.exp (-c * u)) hgv sR mgv N₀ Tt.sig_pos hδv0 hgv0 hmgv1 ?_ ?_
      · rw [hhgv, ← div_eq_mul_inv, div_le_one hmx]
        exact hl2.trans (le_max_left _ _)
      · rw [hCδ, div_mul_eq_mul_div]
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.exp_pos _).le) (by positivity)).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) hlg
          (mul_le_mul_of_nonneg_right hl1 hgv0.le)

/-- **The packages of Lemma 8.8 on a patch** (`Disc38Repair.PkgAt`) from the remaining tests
`PatchTests` and the estimates at the source `GoodRowsAt`, every rank `k = r + 1 ≥ 1` -/
theorem PatchTests.pkgAt {DL : FlagLabelIn I FI Fg Fk P Kr}
    {Md : AltModelSE rT Bad (objD DL hρM hρC R) T (srcCone I.G P) H v Φ φ lc Ψ Ret hv κ'}
    (hbg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω) (hG : GoodRowsAt I FI Fg Fk ρ)
    {cD cA cB : ℝ → ℝ} {Rb : ℝ}
    (Tt : PatchTests DL dP cell Md gl Bx cD cA cB Rb)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (PlaqueAtlasT.earlyPt P j ω).1)
    (hHL : ∀ j, H j ⊆ DL.H j)
    (hM : ∀ᶠ e in Md.l, ∀ N j q, failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc e N j →
      PairOK P Kr v gl Tt.c₀ Tt.cw Tt.Cb Tt.CΔ Tt.Cdw Tt.CH N j q ∧ PairWit DL T v Md.ξ₂ Bx N j q)
    {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hrow : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ e in Md.l, ∀ᶠ N₀ : ℕ in atTop, ∀ N j q, N₀ ≤ N → (𝒟).j₀ ≤ j →
      failQ 𝒪[DL] T H Φ Bad N j q → q ∉ Md.Exc e N j → T.top = true →
      ¬ (𝒪[DL]).ROK T (((v N j q.1).1, gl (v N j q.1).2), q.2) →
        RowGeom 𝒪[DL] (Cs * (ζ + 1 / ((N₀ : ℝ) + 1))) T.Brow T.τr ζ Bx (N + 1) (dP + 1)
          (Tt.c₀ (v N j q.1).2) (Tt.cw (v N j q.1).2) (gl (v N j q.1).2) q.2) :
    PkgAt H v dP cell Φ Bad rT 𝒪[DL] T (srcCone I.G P) φ lc Ψ hφ hφ1 hr Ret hv κ' Md gl := by
  cases r with
  | zero =>
    exact pkgAt_of_lenAt Tt hM hgl hHL hCs hrow one_pos
      (Eventually.of_forall fun u => lenAt_one hbg hbk Tt u)
  | succ l =>
    obtain ⟨Ml, cl, hcl, hu⟩ := lenAt_succ hbg hbk Tt hG
    exact pkgAt_of_lenAt Tt hM hgl hHL hCs hrow hcl hu

end Cases

end Sat10Len
end RationalBilliards
