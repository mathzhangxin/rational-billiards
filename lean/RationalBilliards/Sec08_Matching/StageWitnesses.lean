/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LimitGeometry
import RationalBilliards.Sec08_Matching.LengthTestStage
import RationalBilliards.Sec08_Matching.StripStage

/-!
# The witnesses of a stage, with named errors

Lemma 8.8 (tex 3353–3442): a witness of a pair of source and partner is its pair of terminal
centres; the scales hold with the two prescaled rays of the datum `V_j` (tex 3368–3396), and the
displacement is that of the pair (tex 3398–3401). `posErr` is the distance from the limiting
position; a pair off the exceptional set has a retained source and small errors
(`TermPairs.off_exc`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal MatrixGroups CompactlySupported Topology Matrix

namespace RationalBilliards
namespace Sat10Geom

open Dynamics Moduli StageChartsV2 StageTestsV4 StageForecastV3 DiscreteBuilder21 DiscreteBuilder23
  WitnessLimits Meas77 Sat8Limit Sat8OrigLimit
open Thm18 Thm18.StratumInputs Thm18.GeomCoords Thm18.Stage717 SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Emb

/-- **The place of the relative coordinates `z ∈ ℝ^{d_Q}` in the flat coordinates** (tex
2466–2470, 2538–2541): `ι` a frame of a complement of `S = D ∩ K` in `K`; the vector `ι z`,
corrected by a vector of `S` to the complement `Q' = K ⊖ S` of the increment (`Sat10Len.gIncN`),
`F` the frame of the plaque plane `D` (for a frame `ι` of `K ⊖ S` nothing is corrected) -/
noncomputable def qEmb (V : VModel) {q : ℕ} (F : Matrix (Fin V.dV) (Fin q) ℝ)
    (ι : Matrix (Fin V.dV) (Fin dq) ℝ) : (Fin dq → ℝ) →L[ℝ] (Fin V.dV → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => V.adapt.symm (0, Sat10Len.relP V (ι.mulVec z) -
        Sat10Len.prS V F (Sat10Len.relP V (ι.mulVec z)))
      map_add' := fun z z' => by
        rw [← map_add, Matrix.mulVec_add, map_add, Sat10Len.prS_add, Prod.mk_add_mk, add_zero,
          add_sub_add_comm]
      map_smul' := fun t z => by
        rw [RingHom.id_apply, ← map_smul, Matrix.mulVec_smul, map_smul, Sat10Len.prS_smul,
          Prod.smul_mk, smul_zero, smul_sub] }

lemma qEmb_apply (V : VModel) {q : ℕ} (F : Matrix (Fin V.dV) (Fin q) ℝ)
    (ι : Matrix (Fin V.dV) (Fin dq) ℝ) (z : Fin dq → ℝ) :
    qEmb V F ι z = V.adapt.symm (0, Sat10Len.relP V (ι.mulVec z) -
      Sat10Len.prS V F (Sat10Len.relP V (ι.mulVec z))) := rfl

open Classical in
/-- a map cut off where its norm exceeds `C` -/
noncomputable def cutL {n : ℕ} (C : ℝ) (L : (Fin dq → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (Fin dq → ℝ) →L[ℝ] (Fin n → ℝ) := if ‖L‖ ≤ C then L else 0

lemma cutL_le {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (L : (Fin dq → ℝ) →L[ℝ] (Fin n → ℝ))
    (z : Fin dq → ℝ) : ‖cutL C L z‖ ≤ C * ‖z‖ := by
  classical
  unfold cutL
  split_ifs with h
  · exact L.le_of_opNorm_le h z
  · simpa using mul_nonneg hC (norm_nonneg z)

end Emb

section Err

variable {Tc : Type} {B g₀ c₀ : ℝ} {Λ : Type} [PseudoMetricSpace Λ]

/-- **the error of a witness**: the distance from the limiting position (tex 3419–3438) of two
terminal centres with codes `cd` (label and enlarged coset) and coordinates `cr` -/
noncomputable def posErr (cd : Tc → Λ) (cr : Tc → ℝ × ℝ × (Fin dq → ℝ)) (x : WX Tc dq B g₀ c₀) :
    ℝ :=
  dist (cd x.1) (cd x.2.1) + dist (relC (cr x.1) (cr x.2.1)) (dScale x.2.2.g₁ 1 x.2.2.ξ) +
    |x.2.2.cS - 1|

lemma continuous_posErr [TopologicalSpace Tc] {cd : Tc → Λ} (hcd : Continuous cd)
    {cr : Tc → ℝ × ℝ × (Fin dq → ℝ)} (hcr : Continuous cr) :
    Continuous (posErr (B := B) (g₀ := g₀) (c₀ := c₀) cd cr) := by
  have h1 : Continuous fun x : WX Tc dq B g₀ c₀ => cr x.1 := hcr.comp continuous_fst
  have h2 : Continuous fun x : WX Tc dq B g₀ c₀ => cr x.2.1 :=
    hcr.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun x : WX Tc dq B g₀ c₀ => x.2.2 := continuous_snd.comp continuous_snd
  have hξ := ParX.continuous_ξ.comp h3
  have hg := ParX.continuous_g₁.comp h3
  have hc := ParX.continuous_cS.comp h3
  refine (((hcd.comp continuous_fst).dist (hcd.comp (continuous_fst.comp continuous_snd))).add
    (Continuous.dist ?_ ?_)).add ((hc.sub continuous_const).abs)
  · unfold relC
    fun_prop
  · unfold dScale
    exact (continuous_fst.comp hξ).prodMk ((hg.mul (continuous_fst.comp
      (continuous_snd.comp hξ))).prodMk ((continuous_snd.comp (continuous_snd.comp hξ)).const_smul
        (1 : ℝ)))

end Err

section Pairs

variable {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p]

/-- **The terminal pairs of one patch** (tex 3353–3442). (D) `Tc, c`: the compact family of
terminal centres (tex 3359–3364), all genuine (`hok`), with rays nonzero and continuous (`hne`,
`hcont`), and with continuous codes `cd` of the ergodic label and the enlarged coset, and
coordinates (`hcr`): inner regularity, "Include the terminal points, ergodic labels, enlarged
centered rays …, flags, kernel frames and quotient representatives"; `Gd, hgood`: the part allowed
for partners, with the common identity neighbourhood. (D) `B, g₀, c₀`: the box of the parameters
(tex 3395–3396). (D/G) `θ₁, θ₂`: the prescaled rays, functions of `V_j` (tex 3366–3382). (D,
parameters) `ιQ d`: the place of the relative coordinates for the datum `d = (m, a, a')`
("orthonormal frames of `Q` selected from the label", tex 2538–2541; on the stage `qEmb` with the
frame of the ergodic label of `a`), `ξ₂`: the second coordinate of the displacement (tex 3401–3403;
on the stage `Sat10Len.xi2`). one map `ιQ` for all data of the stage would not do; (C) `Cι`: the
bound of the frames; frames beyond it count as zero (`cutL`), so their pairs are among those of
`hmass`. `hmass`: see the module docstring. -/
structure TermPairs (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    (Cok Gok : Set I.G.Mt)
    (tz : ℕ → D.𝒜 × D.Xs → unitAreaLocus A) (rT : ℝ) (Bad : Set (D.𝒜 × D.Xs))
    (O : TestObj D) (srcC : ℕ → unitAreaLocus A → Fin O.k → ℝ)
    (H : ℕ → Set (unitAreaLocus A)) (v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p)
    (Φ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → D.𝒜 × D.Xs)
    (Ret : ℕ → ℕ → Set (unitAreaLocus A)) (hv : ∀ N j, Measurable (v N j))
    (κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜)
    (ιQ : (ℤ × 𝒜p) × D.𝒜 → (Fin dq → ℝ) →L[ℝ] (Fin O.n → ℝ))
    (ξ₂ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → ℝ) where
  Tc : Type
  [mT : PseudoMetricSpace Tc]
  [cT : CompactSpace Tc]
  c : Tc → I.G.Mt
  /-- (C) the family lies in the conull set `Cok` of genuine centres handed to the prover (inner
regularity, tex 3359–3364). That its points are genuine (`CenterOK`: the frame conditions (7.3) and
formula (7.7)) is proved (`Sat10Geom.ae_centerOK`) -/
  hok : ∀ t, c t ∈ Cok
  Λ : Type
  [mΛ : MetricSpace Λ]
  cd : Tc → Λ
  /-- (D) inner regularity (tex 3359–3364) -/
  hcd : Continuous cd
  /-- (D) the code determines the ergodic label and the enlarged coset -/
  hcdl : ∀ t t', cd t = cd t' →
    lab (I.G.pr (c t')) = lab (I.G.pr (c t)) ∧ qcP Pf (c t') = qcP Pf (c t)
  /-- (D) the coordinates of a centre in the chart (7.7) of its coset, by inner regularity -/
  hcr : Continuous fun t => (coordsN (Dl (lab (I.G.pr (c t)))) (c t)).1
  Gd : Set Tc
  /-- (D) -/
  hGd : IsClosed Gd
  /-- (C) the centres allowed for partners are taken in the set `Gok` handed to the prover, which
contains the centres of all points outside the given bad set: "We may require a common identity
neighborhood in which each ray symmetry fixes the origin" (tex 3354–3355). that the rays at the
points of `Gok` have the common identity neighbourhood `rT` is the conclusion of Lemma 7.17 (tex
3361–3364), which is proved and given. -/
  hgood : ∀ t ∈ Gd, c t ∈ Gok
  /-- (D) "enlarged centered rays with zero in their supports" (tex 3361–3362) -/
  hne : ∀ t, theta77 φ (PsiCL Dl lab (c t)) (lc (lab (I.G.pr (c t))) (qcP Pf (c t))) ≠ 0
  /-- (D) inner regularity -/
  hcont : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Continuous fun t =>
    ∫ x, f x ∂(theta77 φ (PsiCL Dl lab (c t)) (lc (lab (I.G.pr (c t))) (qcP Pf (c t))))
  B : ℝ
  g₀ : ℝ
  c₀ : ℝ
  /-- (D) a number -/
  hg₀ : 0 < g₀
  /-- (D) a number -/
  hg₀1 : g₀ ≤ 1
  /-- (D) a number -/
  hc₀ : 0 < c₀
  /-- some configuration (used at data without a witness) -/
  x₀ : WX Tc dq B g₀ c₀
  /-- (D) -/
  hx₀ : x₀.2.1 ∈ Gd
  θ₁ : (ℤ × 𝒜p) × D.𝒜 → RayQ (Fin dq → ℝ)
  θ₂ : (ℤ × 𝒜p) × D.𝒜 → RayQ (Fin dq → ℝ)
  Cι : ℝ
  /-- (C) a number -/
  hCι : 1 ≤ Cι
  /-- (D) pairs that the experiment does not draw (partners off the matching cell of the source,
  sources and partners in null sets): the pointwise bounds of the tests are not asked there -/
  Nl : ℕ → ℕ → Set (unitAreaLocus A × D.𝒜)
  /-- (D) they are null in the experiment -/
  hNl : ∀ N j, hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j (Nl N j) = 0
  /-- "these requirements cost vanishing averaged mass on the retained bounds" (tex 3411–3413), for
  all retained pairs; see the module docstring -/
  hmass : ∀ e : ℝ, 0 < e → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
      hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j {q | Φ N j q ∉ Bad ∧
        ¬ (q.1 ∈ Ret N j ∧ Real.exp (-(j : ℝ)) ≤ e ∧ Real.exp (-((v N j q.1).1 : ℝ)) ≤ e ∧
          ∃ x : WX Tc dq B g₀ c₀, I.G.pr (c x.1) = q.1 ∧ I.G.pr (c x.2.1) = tz j (Φ N j q) ∧
          x.2.1 ∈ Gd ∧
          ray (theta77 φ (PsiCL Dl lab (c x.1)) (lc (lab (I.G.pr (c x.1))) (qcP Pf (c x.1)))) =
            (dG x.2.2.g₁ (x.2.2.g₁_ne hg₀) : GPar (Fin dq → ℝ)) • θ₁ (wq v N j q) ∧
          ray (theta77 φ (PsiCL Dl lab (c x.2.1))
              (lc (lab (I.G.pr (c x.2.1))) (qcP Pf (c x.2.1)))) =
            (dG x.2.2.g₂ (x.2.2.g₂_ne hg₀) : GPar (Fin dq → ℝ)) • θ₂ (wq v N j q) ∧
          (x.2.2.ξ.1, x.2.2.ξ.2.1, cutL Cι (ιQ (wq v N j q)) x.2.2.ξ.2.2) =
            xiOf O srcC ξ₂ N j q ∧
          posErr cd (fun t => (coordsN (Dl (lab (I.G.pr (c t)))) (c t)).1) x ≤ e)} ≤
        ENNReal.ofReal (ε * N)

attribute [instance] TermPairs.mT TermPairs.cT TermPairs.mΛ

namespace TermPairs

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
  {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
  {Cok Gok : Set I.G.Mt}
  {tz : ℕ → D.𝒜 × D.Xs → unitAreaLocus A} {rT : ℝ} {Bad : Set (D.𝒜 × D.Xs)}
  {O : TestObj D} {srcC : ℕ → unitAreaLocus A → Fin O.k → ℝ}
  {H : ℕ → Set (unitAreaLocus A)} {v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
  {Φ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → D.𝒜 × D.Xs}
  {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {hv : ∀ N j, Measurable (v N j)}
  {κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜}
  {ιQ : (ℤ × 𝒜p) × D.𝒜 → (Fin dq → ℝ) →L[ℝ] (Fin O.n → ℝ)}
  {ξ₂ : ℕ → ℕ → unitAreaLocus A × D.𝒜 → ℝ}

/-- **the limiting position** (tex 3419–3438): a limit of configurations with errors tending to zero
is a `LimPair` -/
theorem limPair (E : TermPairs Pf Dl lab φ lc Cok Gok tz rT Bad O srcC H v Φ Ret hv κ' ιQ ξ₂)
    (hCok : ∀ q ∈ Cok, CenterOK Pf Dl lab φ lc q)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {x : ℕ → WX E.Tc dq E.B E.g₀ E.c₀}
    {y : WX E.Tc dq E.B E.g₀ E.c₀} (hx : Tendsto x atTop (𝓝 y))
    (h : ∀ n, posErr E.cd (fun t => (coordsN (Dl (lab (I.G.pr (E.c t)))) (E.c t)).1) (x n) ≤
      e n) : LimPair Pf Dl lab φ lc (E.c y.1) (E.c y.2.1) y.2.2.g₁ y.2.2.cS y.2.2.ξ := by
  have h1 := le_of_tendsto_of_tendsto' (((continuous_posErr E.hcd E.hcr).tendsto y).comp hx) he h
  unfold posErr at h1
  have a1 := dist_nonneg (x := E.cd y.1) (y := E.cd y.2.1)
  have a2 := dist_nonneg (x := relC (coordsN (Dl (lab (I.G.pr (E.c y.1)))) (E.c y.1)).1
    (coordsN (Dl (lab (I.G.pr (E.c y.2.1)))) (E.c y.2.1)).1) (y := dScale y.2.2.g₁ 1 y.2.2.ξ)
  have a3 := abs_nonneg (y.2.2.cS - 1)
  have b1 : E.cd y.1 = E.cd y.2.1 := dist_eq_zero.1 (by linarith)
  have b2 := dist_eq_zero.1 (le_antisymm (by linarith) a2)
  have b3 : y.2.2.cS - 1 = 0 := abs_eq_zero.1 (by linarith)
  obtain ⟨c1, c2⟩ := E.hcdl _ _ b1
  exact ⟨hCok _ (E.hok _), hCok _ (E.hok _), c1, c2, by rw [← b2, c1], by linarith⟩

open Classical in
/-- **the displacement data of the patch from its terminal pairs** -/
noncomputable def toWitness
    (E : TermPairs Pf Dl lab φ lc Cok Gok tz rT Bad O srcC H v Φ Ret hv κ' ιQ ξ₂)
    (hCok : ∀ q ∈ Cok, CenterOK Pf Dl lab φ lc q)
    (hGok : ∀ q ∈ Gok, LocSymBall (theta77 φ (PsiCL Dl lab q)
      (lc (lab (I.G.pr q)) (qcP Pf q))) rT)
    (Nlg : ℕ → ℕ → Set (unitAreaLocus A × D.𝒜))
    (hNlg : ∀ N j, hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j (Nlg N j) = 0)
    (T : TestPar) :
    WitnessIn rT Bad O T srcC H v Φ φ (fun q => lc (lab (I.G.pr q)) (qcP Pf q)) (PsiCL Dl lab)
      Ret hv κ' (LimPair Pf Dl lab φ lc) where
  Tc := E.Tc
  c := E.c
  Gd := E.Gd
  hGd := E.hGd
  hgood := fun t ht => hGok _ (E.hgood t ht)
  hne := E.hne
  hcont := E.hcont
  B := E.B
  g₀ := E.g₀
  c₀ := E.c₀
  hg₀ := E.hg₀
  hg₀1 := E.hg₀1
  hc₀ := E.hc₀
  x₀ := E.x₀
  hx₀ := E.hx₀
  E := ℝ
  V := (ℤ × 𝒜p) × D.𝒜
  l := 𝓝[>] 0
  Wt := fun e d => {x | x.2.1 ∈ E.Gd ∧
    ray (theta77 φ (PsiCL Dl lab (E.c x.1))
        (lc (lab (I.G.pr (E.c x.1))) (qcP Pf (E.c x.1)))) =
      (dG x.2.2.g₁ (x.2.2.g₁_ne E.hg₀) : GPar (Fin dq → ℝ)) • E.θ₁ d ∧
    ray (theta77 φ (PsiCL Dl lab (E.c x.2.1))
        (lc (lab (I.G.pr (E.c x.2.1))) (qcP Pf (E.c x.2.1)))) =
      (dG x.2.2.g₂ (x.2.2.g₂_ne E.hg₀) : GPar (Fin dq → ℝ)) • E.θ₂ d ∧
    posErr E.cd (fun t => (coordsN (Dl (lab (I.G.pr (E.c t)))) (E.c t)).1) x ≤ e}
  hWG := fun _ _ _ hx => hx.1
  θ₁ := E.θ₁
  θ₂ := E.θ₂
  hpin₁ := fun _ _ _ hx => hx.2.1
  hpin₂ := fun _ _ _ hx => hx.2.2.1
  hgeom := fun e d x y he hx hy =>
    E.limPair hCok (he.mono_right nhdsWithin_le_nhds) hy fun n => (hx n).2.2.2
  ξ₂ := ξ₂
  ιQ := fun d => cutL E.Cι (ιQ d)
  Cι := E.Cι
  hCι := E.hCι
  hιQ := fun d q => cutL_le (zero_le_one.trans E.hCι) _ q
  vOf := id
  Exc := fun e N j => toMeasurable (hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j)
    ({q | Φ N j q ∉ Bad ∧
        ¬ (q.1 ∈ Ret N j ∧ Real.exp (-(j : ℝ)) ≤ e ∧ Real.exp (-((v N j q.1).1 : ℝ)) ≤ e ∧
          ∃ x : WX E.Tc dq E.B E.g₀ E.c₀, I.G.pr (E.c x.1) = q.1 ∧
          I.G.pr (E.c x.2.1) = tz j (Φ N j q) ∧ x.2.1 ∈ E.Gd ∧
          ray (theta77 φ (PsiCL Dl lab (E.c x.1))
              (lc (lab (I.G.pr (E.c x.1))) (qcP Pf (E.c x.1)))) =
            (dG x.2.2.g₁ (x.2.2.g₁_ne E.hg₀) : GPar (Fin dq → ℝ)) • E.θ₁ (wq v N j q) ∧
          ray (theta77 φ (PsiCL Dl lab (E.c x.2.1))
              (lc (lab (I.G.pr (E.c x.2.1))) (qcP Pf (E.c x.2.1)))) =
            (dG x.2.2.g₂ (x.2.2.g₂_ne E.hg₀) : GPar (Fin dq → ℝ)) • E.θ₂ (wq v N j q) ∧
          (x.2.2.ξ.1, x.2.2.ξ.2.1, cutL E.Cι (ιQ (wq v N j q)) x.2.2.ξ.2.2) =
            xiOf O srcC ξ₂ N j q ∧
          posErr E.cd (fun t => (coordsN (Dl (lab (I.G.pr (E.c t)))) (E.c t)).1) x ≤ e)} ∪ E.Nl N j
            ∪
      Nlg N j)
  hExc := fun _ _ _ => measurableSet_toMeasurable _ _
  hemb := by
    refine (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => ⟨fun N j q hq hn => ?_,
      fun ε hε => ?_⟩).frequently
    · by_contra hcon
      refine hn (subset_toMeasurable _ _ (Or.inl (Or.inl ⟨hq.2.2.2, ?_⟩)))
      rintro ⟨-, -, -, x, -, -, h1, h2, h3, h4, h5⟩
      exact hcon ⟨x, ⟨h1, h2, h3, h5⟩, h4⟩
    · filter_upwards [E.hmass e he ε hε] with N hN
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) hN
      rw [measure_toMeasurable]
      refine (measure_union_le _ _).trans ?_
      rw [hNlg N j, add_zero]
      refine (measure_union_le _ _).trans ?_
      rw [E.hNl N j, add_zero]

/-- **What a pair off the exceptional set carries**: its source is retained, its integer is late,
and
its displacement is that of a configuration of the box -/
theorem off_exc (E : TermPairs Pf Dl lab φ lc Cok Gok tz rT Bad O srcC H v Φ Ret hv κ' ιQ ξ₂)
    {hCok : ∀ q ∈ Cok, CenterOK Pf Dl lab φ lc q}
    {hGok : ∀ q ∈ Gok, LocSymBall (theta77 φ (PsiCL Dl lab q)
      (lc (lab (I.G.pr q)) (qcP Pf q))) rT}
    {Nlg : ℕ → ℕ → Set (unitAreaLocus A × D.𝒜)}
    {hNlg : ∀ N j, hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j (Nlg N j) = 0} (T : TestPar)
    {e : ℝ} {N j : ℕ} {q : unitAreaLocus A × D.𝒜} (hB : Φ N j q ∉ Bad)
    (hq : q ∉ (E.toWitness hCok hGok Nlg hNlg T).Exc e N j) :
    q ∉ Nlg N j ∧ q.1 ∈ Ret N j ∧ Real.exp (-((v N j q.1).1 : ℝ)) ≤ e ∧
      |(xiOf O srcC ξ₂ N j q).1| ≤ E.B ∧ |(xiOf O srcC ξ₂ N j q).2.1| ≤ E.B ∧
      Real.exp (-(j : ℝ)) ≤ e := by
  refine ⟨fun h => hq (subset_toMeasurable _ _ (Or.inr h)), ?_⟩
  by_contra hcon
  refine hq (subset_toMeasurable _ _ (Or.inl (Or.inl ⟨hB, ?_⟩)))
  rintro ⟨h1, h2', h2, x, -, -, -, -, -, h3, -⟩
  refine hcon ⟨h1, h2, ?_⟩
  have h4 : ‖x.2.2.ξ‖ ≤ E.B := by simpa [ParX.ξ] using x.2.2.2.1
  rw [← h3]
  exact ⟨(norm_fst_le _).trans h4, ((norm_fst_le _).trans (norm_snd_le _)).trans h4, h2'⟩

lemma B_nonneg (E : TermPairs Pf Dl lab φ lc Cok Gok tz rT Bad O srcC H v Φ Ret hv κ' ιQ ξ₂) :
    0 ≤ E.B := by
  have h4 : ‖E.x₀.2.2.ξ‖ ≤ E.B := by simpa [ParX.ξ] using E.x₀.2.2.2.1
  exact (norm_nonneg _).trans h4

end TermPairs

end Pairs

section Inputs

open StratumDisc2 StratumCharts FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle
open Sat8Depth Sat10Len ChartRestStage

variable {FI : FlatInputs I.G} {r : ℕ}
  {Fg : Cover.FlatBundle FI 0 → bSub FI r} {Fk : Cover.FlatBundle FI 0 → bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- **The inputs of Lemma 8.8 on one patch, at the coordinates of the stage** (asked by
`StageRestGB24F.pkP`): the terminal pairs with named errors (`TermPairs`, tex 3353–3442) and data
for the estimates at the source (`Sat10Len.PatchTests`).  The test objects
are those of the paper (`Sat10Len.objD`); the relative coordinates are placed by the frame of `Q`
of the ergodic label `lb a` carried by the plaque label `a` (`qEmb`, tex 2538–2541), the second
coordinate of the displacement is `Ω(H₀πx, q_j)` (`Sat10Len.xi2`, tex 3401–3403) -/
def DiscFcInputsS (DL : FlagLabelIn I FI Fg Fk P Kr)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (R : ChartRestV2 P ρ W Bst) {𝒜p : Type} [MeasurableSpace 𝒜p]
    (H : ℕ → Set (unitAreaLocus A)) (v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p) (dP : ℕ)
    (cell : (N : ℕ) → ℕ → unitAreaLocus A → (Fin (dP + 1) → Fin (N + 1)))
    (Φ : ℕ → ℕ → unitAreaLocus A × (ℕ × P.𝒜) → (ℕ × P.𝒜) × (Fin p → ℝ))
    (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (rT : ℝ) (T : TestPar)
    (I7 : Sec7Inputs I.G) {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    {Cok Gok : Set I.G.Mt} (hCok : ∀ q ∈ Cok, CenterOK Pf Dl lab φ lc q)
    (hGok : ∀ q ∈ Gok, LocSymBall (theta77 φ (PsiCL Dl lab q)
      (lc (lab (I.G.pr q)) (qcP Pf q))) rT)
    (Ret : ℕ → ℕ → Set (unitAreaLocus A)) (hv : ∀ N j, Measurable (v N j))
    (κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) (ℕ × P.𝒜)) (gl : 𝒜p → ℕ × P.𝒜)
    (lb : ℕ × P.𝒜 → Measure (unitAreaLocus A)) (cD cA cB : ℝ → ℝ) (Rb : ℝ)
    (Nlg : ℕ → ℕ → Set (unitAreaLocus A × (ℕ × P.𝒜)))
    (hNlg : ∀ N j, hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j (Nlg N j) = 0) :
    Prop :=
  ∃ E : TermPairs Pf Dl lab φ lc Cok Gok (PlaqueAtlasT.toZero P) rT Bad
      (objD DL hρM hρC R) (srcCone I.G P) H v Φ Ret hv κ'
      (fun d => qEmb I.G.V (labFrame I.G P (gl d.1.2)) (Dl (lb (gl d.1.2))).ιQ)
      (fun N j q => xi2 I FI Fg Fk P DL.ln (v N j q.1).1 j q.1 q.2),
    Nonempty (PatchTests DL dP cell
      ((E.toWitness hCok hGok Nlg hNlg T).toModel fun _ _ _ _ hc _ h => h.termGeom I7 hPc hc) gl E.B
      cD cA cB Rb)

/-- **The inputs of the builder** (`Sat8Limit.DiscFcInputsW`) from those of one patch and the
estimates at the source.  `hRK`: the retained sources are in the compact restriction -/
theorem DiscFcInputsS.toW {DL : FlagLabelIn I FI Fg Fk P Kr}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)} {v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p} {dP : ℕ}
    {cell : (N : ℕ) → ℕ → unitAreaLocus A → (Fin (dP + 1) → Fin (N + 1))}
    {Φ : ℕ → ℕ → unitAreaLocus A × (ℕ × P.𝒜) → (ℕ × P.𝒜) × (Fin p → ℝ)}
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {rT : ℝ} {T : TestPar}
    {I7 : Sec7Inputs I.G} {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    {hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q'}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
    {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    {Cok Gok : Set I.G.Mt} {hCok : ∀ q ∈ Cok, CenterOK Pf Dl lab φ lc q}
    {hGok : ∀ q ∈ Gok, LocSymBall (theta77 φ (PsiCL Dl lab q)
      (lc (lab (I.G.pr q)) (qcP Pf q))) rT}
    {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {hv : ∀ N j, Measurable (v N j)}
    {κ' : ℕ → ℕ → Kernel (ℤ × 𝒜p) (ℕ × P.𝒜)} {gl : 𝒜p → ℕ × P.𝒜}
    {lb : ℕ × P.𝒜 → Measure (unitAreaLocus A)} {cD cA cB : ℝ → ℝ} {Rb : ℝ}
    {Nlg : ℕ → ℕ → Set (unitAreaLocus A × (ℕ × P.𝒜))}
    {hNlg : ∀ N j, hitE ρ (fun N j => H j ∩ Ret N j) v hv κ' N j (Nlg N j) = 0}
    (h : DiscFcInputsS DL hρM hρC R H v dP cell Φ Bad rT T I7 hPc Dl lab φ lc hCok hGok Ret hv κ' gl
      lb cD cA cB Rb Nlg hNlg)
    {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1} {hr : 0 < rT}
    (hbg : ∀ ω, piB FI r (Fg ω).1 = ω) (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hG : GoodRowsAt I FI Fg Fk ρ)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (PlaqueAtlasT.earlyPt P j ω).1)
    (hHL : ∀ j, H j ⊆ DL.H j) (hRK : ∀ N j ω, ω ∈ Ret N j → PlaqueAtlasT.earlyPt P j ω ∈ Kr)
    (hPO : ∀ (c₀ : 𝒜p → Fin (p + 1) → ℝ) (cw : 𝒜p → Fin (dP + 1) → Fin (p + 1) → ℝ) (Cb Mc : ℝ)
      (N j : ℕ) (q : unitAreaLocus A × (ℕ × P.𝒜)), q.1 ∈ H j →
      q.1 ∈ (chartsROfAtlas P ρ hρM hρC R).Hs j → q.1 ∈ Ret N j → q ∉ Nlg N j →
      eucl (labFrame I.G P (gl (v N j q.1).2) *ᵥ c₀ (v N j q.1).2) ≤ Mc →
      (∀ i, eucl (labFrame I.G P (gl (v N j q.1).2) *ᵥ cw (v N j q.1).2 i) ≤ Mc) →
      (∀ c, eucl (labFrame I.G P (gl (v N j q.1).2) *ᵥ c) ≤ 1 →
        ∃ (a₀ : ℝ) (al : Fin (dP + 1) → ℝ), c = a₀ • c₀ (v N j q.1).2 +
          ∑ i, al i • cw (v N j q.1).2 i ∧ |a₀| + ∑ i, |al i| ≤ Cb) →
      PairOK P Kr v gl c₀ cw Cb (cD Rb) (cD Mc) (cA Mc) N j q)
    -- the row core at the matched pairs of late visits (tex 3480–3490; proved:
    -- `Sat16Disc.std_rowCore`), with constants uniform in the pairs
    (hRO : ∀ (c₀ : 𝒜p → Fin (p + 1) → ℝ) (cw : 𝒜p → Fin (dP + 1) → Fin (p + 1) → ℝ)
      (Cb Mc Mf L : ℝ), 0 < Cb → 0 ≤ Mf → T.top = true → cB (Cb * Mf) ≤ T.Brow →
      ∃ CR d₀ Cw : ℝ, 0 < d₀ ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ),
        ∀ (N j : ℕ) (q : unitAreaLocus A × (ℕ × P.𝒜)), q.1 ∈ H j →
        q.1 ∈ (chartsROfAtlas P ρ hρM hρC R).Hs j → q.1 ∈ Ret N j → q ∉ Nlg N j →
        Real.exp (-((v N j q.1).1 : ℝ)) ≤ e → Real.exp (-(j : ℝ)) ≤ e →
        (∀ i, eucl (labFrame I.G P (gl (v N j q.1).2) *ᵥ cw (v N j q.1).2 i) ≤ Mc) →
        (‖c₀ (v N j q.1).2‖ ≤ Mf ∧ ∀ i, ‖cw (v N j q.1).2 i‖ ≤ Mf) →
        (∀ c, eucl (labFrame I.G P (gl (v N j q.1).2) *ᵥ c) ≤ 1 →
          ∃ (a₀ : ℝ) (al : Fin (dP + 1) → ℝ), c = a₀ • c₀ (v N j q.1).2 +
            ∑ i, al i • cw (v N j q.1).2 i ∧ |a₀| + ∑ i, |al i| ≤ Cb) →
        StripStage.RowCore (objD DL hρM hρC R) T.Brow T.τr L CR d₀ Cw (dP + 1)
          (c₀ (v N j q.1).2) (cw (v N j q.1).2) (gl (v N j q.1).2) q.2) :
    Sat8Limit.DiscFcInputsW H v dP cell Φ Bad rT (objD DL hρM hρC R) T (srcCone I.G P) φ
      (fun q => lc (lab (I.G.pr q)) (qcP Pf q)) (PsiCL Dl lab) hφ hφ1 hr Ret hv κ' gl
      (TG := LimPair Pf Dl lab φ lc) (fun _ _ _ _ hc _ h => h.termGeom I7 hPc hc) := by
  obtain ⟨E, ⟨Tt⟩⟩ := h
  have hB0 := E.B_nonneg
  -- the row test
  obtain ⟨Cs, hCs, hrow⟩ : ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᶠ N₀ : ℕ in atTop, ∀ N j q, N₀ ≤ N → (chartsROfAtlas P ρ hρM hρC R).j₀ ≤ j →
      failQ (objD DL hρM hρC R) T H Φ Bad N j q →
        q ∉ (E.toWitness hCok hGok Nlg hNlg T).Exc e N j → T.top = true →
      ¬ (objD DL hρM hρC R).ROK T (((v N j q.1).1, gl (v N j q.1).2), q.2) →
        RowGeom (objD DL hρM hρC R) (Cs * (ζ + 1 / ((N₀ : ℝ) + 1))) T.Brow T.τr ζ E.B (N + 1)
          (dP + 1) (Tt.c₀ (v N j q.1).2) (Tt.cw (v N j q.1).2) (gl (v N j q.1).2) q.2 := by
    by_cases ht : T.top = true
    swap
    · exact ⟨0, le_rfl, Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ _ _ _ _ _ _ _ h => absurd h ht⟩
    obtain ⟨CR, d₀, Cw, hd₀, he⟩ := hRO Tt.c₀ Tt.cw Tt.Cb Tt.Mc Tt.Mf E.B Tt.hCb Tt.hMf0 ht
      (Tt.hBrow ht)
    refine ⟨StripStage.rowShare (dP + 1) E.B CR d₀ Cw, StripStage.rowShare_nonneg _ _ _ _ hd₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds one_pos)] with ζ hζ0 hζ1
    filter_upwards [he] with e he
    refine Eventually.of_forall fun N₀ N j q hN _ hf hq _ _ => ?_
    obtain ⟨h0, h2, h3, -, -, h3'⟩ := E.off_exc (hCok := hCok) (hGok := hGok) (hNlg := hNlg) T
      hf.2.2.2 hq
    exact StripStage.rowGeom_of_core (he N j q hf.1 hf.2.1 h2 h0 h3 h3'
      (Tt.hMc N j q.1 hf.1 hf.2.1).2 (Tt.hMf N j q.1 hf.1 hf.2.1) (Tt.hbas N j q.1 hf.1 hf.2.1))
      hd₀ (le_of_lt hζ0) hζ1 (Nat.succ_le_succ hN)
  refine ⟨E.toWitness hCok hGok Nlg hNlg T, Tt.pkgAt hbg hbk hG hgl hHL ?_ hCs hrow⟩
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < T.B → e ≤ T.B / (E.B + 1) := by
    by_cases hT : 0 < T.B
    · exact (eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds (div_pos hT (by linarith)))).mono fun e he _ => he
    · exact Eventually.of_forall fun e h => absurd h hT
  filter_upwards [h1] with e he N j q hf hq
  obtain ⟨h0, h2, h3, h4, h5, -⟩ := E.off_exc (hCok := hCok) (hGok := hGok) (hNlg := hNlg) T
    hf.2.2.2 hq
  have hp := hPO Tt.c₀ Tt.cw Tt.Cb Tt.Mc N j q hf.1 hf.2.1 h2 h0 (Tt.hMc N j q.1 hf.1 hf.2.1).1
    (Tt.hMc N j q.1 hf.1 hf.2.1).2 (Tt.hbas N j q.1 hf.1 hf.2.1)
  have hT : 0 < T.B := ((norm_nonneg _).trans hp.hCΔ).trans_lt Tt.hB
  refine ⟨hp, hRK N j q.1 h2, ?_, rfl, h5, ?_⟩
  · have h6 : |-Real.log (I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j q.1).1 *ᵥ
        srcCone I.G P j q.1) (labRow I.G P q.2))| ≤ E.B := h4
    rwa [abs_neg] at h6
  · have h7 := h3.trans (he hT)
    calc _ ≤ T.B / (E.B + 1) * (E.B + 1) := mul_le_mul_of_nonneg_right h7 (by linarith)
      _ = T.B := div_mul_cancel₀ _ (by linarith)

end Inputs

end Sat10Geom
end RationalBilliards
