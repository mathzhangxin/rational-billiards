/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ParameterMaps
import RationalBilliards.Sec10_Mixed.RetainedSource

/-!
# The corrected partner at a row of the mixed case

`contRow_mk` (tex 4247–4273, 4333–4344): at a pair drawn by the kernel, when the first row of the
corrected partner is `(x + v₀)/Ω(x + v₀, y')` (the definition of the partner, tex 4247–4258) and
the error is small, the partner has the return matrix of its source, and its terminal point, time
and displacement are those of the paper with the parameter `mixPr` of the row.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat17Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  StageIncV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel Centered
  MixedCoset StageTestsV4 StageGoodBlocks StageDiscV7 StageGraphObjs Sat9Mix DiscreteAssembly
  StageMixedV6 StageMixRelV9 MixedForecast StageMixedV7 StageMixedV8 Sat14Mix Sat15Mix Sat16Mix
  StratumDisc2 Sat15Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section Cont

variable {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {GD : GeomData I} {hlab : Measurable lab}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {UseFr : Prop} {ρb cz ct : ℝ} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  (Q : MixPatchIn D Wf GD hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀) (Fm : I.RelModelIn)

variable {Q} {Fm} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {l : ℕ}
  {hl : l + 2 ≤ I.G.V.N - 2} {Ch : LenChart I l}

/-- the partner does not depend on the averaging length -/
lemma prP_congr {i : Fin Q.Kp} {N N' j : ℕ} (h : Q.Φg i N j = Q.Φg i N' j) :
    prP Q i N j = prP Q i N' j := by
  funext z; simp only [prP, prQ, h]

/-- **the data of the corrected partner at a row** (E → proved; tex 4247–4273, 4333–4344) -/
theorem contRow_mk (Λ : LenConst I FI Fl hl hd ν Ch) (u : ℕ) {G : PairGeo K.d K.d}
    (hΩ : G.Ω = omCLM (omK I.G hd)) {a : ℕ × ELab I p} {b : ℕ × (atl D Wf).𝒜}
    {t : Fin (p + 1) → ℝ} {mz : ℤ}
    (hQf : G.Qf = QL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a))
    (hQK : G.Qf ≤ StageGraphObjs.Kc I.G hd) {i : Fin Q.Kp} {N j : ℕ} (hj : a.1 = j)
    (hN : Q.Φg i N j = Q.Φg i 0 j) {ω : unitAreaLocus A} (hω : rowSrc Q a t = ω)
    (hz : (ω, b) ∈ prSet Q i N j)
    (hx : cubeRow (Q.X₀p a) (Q.Wrp a) t = toEn I.G hd (rows I.G j ω).1)
    (hg : ω ∈ I.G.good) (hg' : prP Q i N j (ω, b) ∈ I.G.good) {T : En K.d ≃L[ℝ] En K.d}
    (hT : (mixSpec I FI Fl hl hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) p u).IsT j ω T) {v₀ f : En K.d}
    {B₀ e₁ ζ₀ : ℝ} (hR : toEn I.G hd (rows I.G j (prP Q i N j (ω, b))).1 =
      (G.Ω (cubeRow (Q.X₀p a) (Q.Wrp a) t + v₀) (toEn I.G hd (labRow I.G (atl D Wf) b)))⁻¹ •
        (cubeRow (Q.X₀p a) (Q.Wrp a) t + v₀))
    (hζ : e₁ + 2 * (‖G.Ω‖ * B₀ * ‖toEn I.G hd (labRow I.G (atl D Wf) b) - G.y‖ *
      ‖toEn I.G hd (rows I.G 0 (prP Q i N j (ω, b))).1‖) ≤ ζ₀) :
    Nonempty (ContRow (mixSpec I FI Fl hl hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) p u) j
      (fun ω ω' => StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω' = Q.Φp i N j (ω, b)) G ω (dj j)
      (cubeRow (Q.X₀p a) (Q.Wrp a) t)
      (qInc D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a)
        (qCrd D Wf Pc.D (DmL Pc.D lq hlq Bq) hd Fm (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a)
          (mixPr Q Fm i ((mz, a), b) t).2))
      (mixPr Q Fm i ((mz, a), b) t).1 e₁ ζ₀ f T v₀ B₀) := by
  subst hj hω
  set ω := rowSrc Q a t with hω
  set j := a.1 with hj
  have hs : secAtJ I.G j (prP Q i N j (ω, b)) = prQ Q i N j (ω, b) := secAtJ_prP hz
  have hy : (rows I.G j (prP Q i N j (ω, b))).2 = labRow I.G (atl D Wf) b := by
    show (I.G.dev (secAtJ I.G j _)).2 = _
    rw [hs, labRow_eq_prQ hz]
  have hpos : 0 < omCLM (omK I.G hd) (cubeRow (Q.X₀p a) (Q.Wrp a) t)
      (toEn I.G hd (labRow I.G (atl D Wf) b)) := by
    rw [hx, form_toEn, labRow_eq_prQ hz]; exact hz.2.2.2.1
  have hbe : Real.exp (-rowB Q a b t) = omCLM (omK I.G hd) (cubeRow (Q.X₀p a) (Q.Wrp a) t)
      (toEn I.G hd (labRow I.G (atl D Wf) b)) := by
    rw [rowB, neg_neg, Real.exp_log hpos]
  have hzQ : rowZq Q i a b t ∈ QL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a) := by
    rw [rowZq_eq]; exact Submodule.starProjection_apply_mem _ _
  refine ⟨{
    ωp := prP Q i N j (ω, b)
    hpar := earlyPt_prP hz
    hT := fun v => ?_
    y' := toEn I.G hd (labRow I.G (atl D Wf) b)
    hR := ⟨hR.symm, congrArg (toEn I.G hd) hy.symm⟩
    X := toEn I.G hd (rows I.G 0 ω).1
    X' := toEn I.G hd (rows I.G 0 (prP Q i N j (ω, b))).1
    hX := ⟨hg, rfl, rfl⟩
    hX' := ⟨hg', rfl, rfl⟩
    hq := by rw [hΩ]; exact hbe.symm
    hδt := ?_
    hζ₀ := hζ }⟩
  · rw [hT v, γint_to_zero, γint_to_zero, ← trMat_eq_γret hg, ← trMat_eq_γret hg', hs, hz.2.2.1]
  · show qInc D Wf Pc.D (DmL Pc.D lq hlq Bq) hd _ (qCrd D Wf Pc.D (DmL Pc.D lq hlq Bq) hd Fm _
      (prL Fm hd (rowZq Q i a b t))) = _
    rw [qInc_qCrd D Wf Pc.D (DmL Pc.D lq hlq Bq) hd Fm hzQ (hQK (by rw [hQf]; exact hzQ)), rowZq_eq]
    have e : ∀ W : Submodule ℝ (En K.d), W = QL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
        (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a) → ∀ v v' : En K.d, v = v' →
        (QL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a)).starProjection
          v = W.starProjection v' := by
      rintro _ rfl v _ rfl; rfl
    refine e _ hQf _ _ ?_
    rw [prP_congr hN]
    rfl

end Cont

end Sat17Mix
end RationalBilliards
