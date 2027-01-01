/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.GraphData
import RationalBilliards.Sec11_Relative.GraphDataRankOne

/-!
# The graph data of `RelFcInL` in rank at least two at one pair of labels of a stage

Paper, tex 4745–4896. `graphDataUPS_of_stage` is `Sat6RelGraph.graphDataUPS_of_ties` with the
objects of `CocyclePinS.RelFcInL.hGdU`: the test objects `relObj` of the stage, the exceptional set
of Lemma 11.5 at the visit (`Exc115InPenB`), its transports, splitting and lifted frames. Proved
here for these objects: `Q = K ⊖ (D ∩ K) ⊂ K`, `K = (D ∩ K) + Q`, `φ = Ω(·, y) = 1` on the rows,
and that the lifted frame is a frame that meets `K` in `0`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat6RelGraph

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- `K = (D ∩ K) + Q` and `Q ⊂ K` for `Q = K ⊖ (D ∩ K)` (tex 4497) -/
theorem kernel_split (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    {K : DiscreteConstants} (hd : K.d = G.V.dV) {s : ℕ} {a : ℕ × P.𝒜}
    (hs : Module.finrank ℝ (relQnat G P hd a) = Module.finrank ℝ G.V.K - s) :
    Kc G hd ≤ (colSp (coneMatK G P hd a) ⊓ Kc G hd) ⊔ relQ G P hd s a := by
  rw [relQ_of_eq G P hd hs]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (inf_le_right : colSp (coneMatK G P hd a) ⊓ Kc G hd ≤ Kc G hd)).ge

theorem graphDataUPS_of_stage {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ} (P : PlaqueAtlas G Wf p₁)
    {K : DiscreteConstants} (hd : K.d = G.V.dV) (hr : 1 ≤ G.V.r)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (R : ChartRestV2 P ρ W Bst) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) {c Cz : ℝ}
    (j : ℕ) (l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)) (ha : P.cmp l.1.2.2 ∈ G.completeC)
    (hs : Module.finrank ℝ (relQnat G P hd l.1.2) = Module.finrank ℝ G.V.K - s)
    {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L mm M₀ : ℕ} {ζ τ δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi) (HL : L114 RW Λn)
    {Ret : Set (Fin (p + 1) → ℝ)} (hRet : Ret ⊆ Icc 0 1) {sG : ℝ≥0∞}
    {Pd : Submodule ℝ (En K.d)} (hPD : Pd ≤ colSp (coneMatK G P hd l.1.2))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2))
    (PrQ : En K.d →L[ℝ] En K.d) (hPrD : ∀ v ∈ colSp (coneMatK G P hd l.1.2), PrQ v = 0)
    (hPrQ : ∀ v ∈ relQ G P hd s l.1.2, PrQ v = v) (hPrm : ∀ v, PrQ v ∈ relQ G P hd s l.1.2)
    {Cπ : ℝ} (hPrn : ‖PrQ‖ ≤ Cπ)
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    (CL : CoverList Ret dsp M₀ ζ)
    (ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z)
    (x₀ : En K.d) (w : Fin (p + 1) → En K.d) {Cb : ℝ} (hCb : 0 < Cb)
    (hbasis : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
    (hrow : ∀ t ∈ Ret, x₀ + ∑ k, t k • w k ∈ colSp (coneMatK G P hd l.1.2) ∧
      WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P l.1.2) = 1)
    {CH : ℝ} (hH : ∀ t ∈ Ret,
      ‖(relObj G P hd hρM hρC R s Rf c Cz).Hd j l (x₀ + ∑ k, t k • w k)‖ ≤ CH)
    (Γ : (Fin (p + 1) → ℝ) → En K.d →L[ℝ] En K.d) {CΓ : ℝ} (hΓn : ∀ t ∈ Ret, ‖Γ t‖ ≤ CΓ)
    (hΓD : ∀ t ∈ Ret, ∀ v ∈ colSp (coneMatK G P hd l.1.2), Γ t v = 0)
    (hΓQ : ∀ t ∈ Ret, ∀ v ∈ relQ G P hd s l.1.2, Γ t v = v)
    (hΓm : ∀ t ∈ Ret, ∀ v, Γ t v ∈ relQ G P hd s l.1.2)
    (hz : ∀ t ∈ Ret, ∀ i, (dsp t).2.2 i = ⟪(b i : En K.d),
      Γ t ((relObj G P hd hρM hρC R s Rf c Cz).Hd j l (x₀ + ∑ k, t k • w k))⟫_ℝ)
    (hzc : ∀ t ∈ Ret, ((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) * ‖(dsp t).2.2‖ ≤ Cz * c)
    (Xc : (Fin (p + 1) → ℝ) → (Fin K.d → ℝ) ≃ₗ[ℝ] En K.d) {CX : ℝ} (hCX : 1 ≤ CX)
    (hXn : ∀ t ∈ Ret, ∀ v, ‖Xc t v‖ ≤ CX * eucl v)
    (hXi : ∀ t ∈ Ret, ∀ v, eucl ((Xc t).symm v) ≤ CX * ‖v‖)
    (hXK : ∀ t ∈ Ret, (Kspace (G.V.N - 2) G.V.r).map
      ((Xc t).toLinearMap ∘ₗ augL EX.toA.toInS.eV) = Kc G hd)
    (hXP : ∀ t ∈ Ret, ∀ u ∈ colSpan (hatFrame G.relCocycle (EX.toA.toInS.pz (ctr t))
      (PS (EX.toA.toInS.pz (ctr t)))), ∀ s, Xc t (aug EX.toA.toInS.eV u s) ∈ Pd)
    (hXP' : ∀ t ∈ Ret, ∀ v ∈ Pd, ∃ u ∈ colSpan (hatFrame G.relCocycle
      (EX.toA.toInS.pz (ctr t)) (PS (EX.toA.toInS.pz (ctr t)))), ∃ s,
        v = Xc t (aug EX.toA.toInS.eV u s))
    (hΓS : ∀ t ∈ Ret, ∀ θ, Γ t (Xc t (EX.toA.toInS.C.Sc (ctr t) *ᵥ θ)) = 0)
    (hsplit : ∀ t ∈ Ret, ∀ v : En K.d, ‖v‖ ≤ CH + Cz * c → ∃ θ, eucl θ ≤ EX.toA.toInS.C.Cθ ∧
      v - Xc t (EX.toA.toInS.C.Sc (ctr t) *ᵥ θ) ∈ Pd ⊔ Kc G hd)
    {hl : ℝ} (hhl : 0 < hl) {M : ℕ} (hM : 1 ≤ M * hl)
    (hctrU : ∀ t ∈ Ret, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ Ret →
      ctr (t + s • Pi.single 0 1) = EX.toA.toInS.C.act (SL2.uSL (s / hl)) (ctr t))
    (hflat : ∀ t ∈ Ret, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ Ret → ∀ v,
      Xc (t + s • Pi.single 0 1) (EX.toA.toInS.C.Tr (SL2.uSL (s / hl)) (ctr t) *ᵥ v) = Xc t v)
    (hTK : ∀ t ∈ Ret, ∀ σ, ∀ u ∈ Kspace (G.V.N - 2) G.V.r,
      (EX.toA.toInS.C.B.toIn.toExc HL).T (ctr t) σ *ᵥ aug EX.toA.toInS.eV u 0 =
        aug EX.toA.toInS.eV u 0)
    (hτc : 0 < τ * c) (hCk : (((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) + 1) * (1 + Cπ) ≤ Ck)
    (hc₂ : 0 ≤ c₂) (hc₂X : c₂ * CX ≤ 1)
    (hsmall : CX * (1 * (CΓ * (((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) * (2 * ζ)))) ≤
      Real.exp (-(Dl + 2) * mm)) (hC₁ : 0 ≤ C₁)
    (hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(mm : ℝ)) /
      (τ * c / Cb)) + (Module.finrank ℝ G.V.K - s : ℕ) * (M * ENNReal.ofReal (hl * δ))) ≤ sG) :
    Nonempty (RelGraphDataUPS K.d (G.V.N - 2) G.V.r Λn lam ε Dl C₁ c₂ Ck L mm p Ret sG
      ((relObj G P hd hρM hρC R s Rf c Cz).Dsub j l) ((relObj G P hd hρM hρC R s Rf c Cz).πD j l)
      ((relObj G P hd hρM hρC R s Rf c Cz).Hd j l) ((relObj G P hd hρM hρC R s Rf c Cz).φ j l)
      ((relObj G P hd hρM hρC R s Rf c Cz).Q j l) τ c Cz
      (relObj G P hd hρM hρC R s Rf c Cz).Qd CL δ (EX.toA.toInS.C.B.toIn.toExc HL)
      (fun _ _ x => ctr x) EX.toA.toInS.C.act EX.toA.toInS.C.Tr EX.toA.toInS.C.Sc
      EX.toA.toInS.C.Cθ EX.toA.toInS.eV
      (fun z => hatFrame G.relCocycle (EX.toA.toInS.pz z) (PS (EX.toA.toInS.pz z))) (Kc G hd)) := by
  have hDs : (relObj G P hd hρM hρC R s Rf c Cz).Dsub j l = colSp (coneMatK G P hd l.1.2) :=
    (colSp_coneMatK G P hd l.1.2).symm
  rw [hDs]
  exact graphDataUPS_of_ties hRet hnP hPD (relQ_le G P hd s l.1.2) (kernel_split G P hd hs) b PrQ
    hPrD hPrQ hPrm hPrn _ ((relObj G P hd hρM hρC R s Rf c Cz).Hd j l)
    (dotCLM (relFv G P hd l.1.2)) CL _ ctr _ _ _ _ _ _ x₀ w hCb hbasis
    (fun t ht => by
      rw [Sat6RelRankOne.phi_eq G P hd ha (hrow t ht).1]; exact (hrow t ht).2) hH Γ hΓn hΓD hΓQ hΓm
    hz hzc Xc hCX hXn hXi hXK hXP hXP' (fun t _ => hatFrame_injective _ _ (hPSi _))
    (fun t _ => hatFrame_inf_Kspace _ _ (hPSi _)) hΓS hsplit hhl hM hctrU hflat hTK hτc hCk hc₂ hc₂X
    hsmall hC₁ hsG

end Sat6RelGraph
end RationalBilliards
