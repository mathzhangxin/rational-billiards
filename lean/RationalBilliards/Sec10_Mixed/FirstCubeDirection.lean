/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.FirstCubeDirection
import RationalBilliards.Sec10_Mixed.FlatSplitting

/-!
# The first direction of the cubes of the mixed stage is `y`

Paper, tex 4865 ("Slice this set by chords parallel to `y`"), 4377–4394 (the chords of the
length test of the mixed case), 2936–2956.

* `FirstAt`: the frame of the atlas starts with the direction of `y` at every label whose plane
  contains `y`; the constructed atlas has it (`firstAt_atlas`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas
  Sat8Rel Centered StratumDisc2 CD2 Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
  DiscreteAssembly Sat13Disc Sat14Mix Thm18.Sat9Len MixedForecast StageMixedV6 Sat9Mix Sat15Mix
  StageGraphObjs StageTestsV4 StageDiscV7 StageIncV3 StageGoodBlocks StageChartsV2 Sat14Rel CanonFr
  CanonPlanes CanonData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Dl : Lbl I → I.CoordData dw dq} {j : ℕ} {ω : unitAreaLocus A}

section First
variable {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {p : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop} {K : DiscreteConstants}

/-- **the frame of the atlas starts with the direction of `y`** at every label and component whose
plane contains it (D: the choice of the frame, tex 2936–2945, 4865) -/
def FirstAt (D : AtlasData I.G lab Wst p) : Prop :=
  ∀ (η : Measure (unitAreaLocus A)) (b : I.G.Cmp), b ∈ I.G.completeC → ∀ k₀ : Fin p, (k₀ : ℕ) = 0 →
    Module.finrank ℝ (Wst η b) = p → I.G.vy b ∈ Wst η b →
    D.F.fr η b k₀ = (lenY (I := I) b)⁻¹ • I.G.vy b

/-- the constructed atlas of a stage has a frame turned toward `y` -/
theorem firstAt_atlas (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hFl : ∀ k hk, Measurable (Fl k hk)) (hlab : Measurable lab)
    {s ℓ : ℕ} (hp : 1 + s + ℓ ≤ I.G.V.dV - 1)
    (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L)
    {D : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ)}
    (hD : D = stageAtlas I7 GD FI ν s ℓ hFl hlab hp b₀ hb₀ L hL) : FirstAt D := by
  subst hD
  intro η b hb k₀ hk hd hy
  have h0 : 0 < 1 + s + ℓ := by omega
  have hk₀ : k₀ = ⟨0, h0⟩ := Fin.ext hk
  rw [hk₀]
  have h6 : vyB (I := I) b = I.G.vy b := (vy_eq_secInv hb).symm
  have h8 := toward_first (stageFrameSec GD (1 + s + ℓ) hp _
    (measurable_stgProj I7 GD FI ν (lab := lab) s ℓ hFl)) ⟨0, h0⟩ (measurable_vyB GD)
    (η := η) (b := b) hd (by rw [h6]; exact hy) (by rw [h6]; exact vy_ne_zero hb)
  rw [h6] at h8
  exact h8

/-- **the first direction of the enlarged cube of a good source is `y`** (tex 4377–4394, 4865) -/
theorem first_dir {D : AtlasData I.G lab Wst p} (hFA : FirstAt D) (hd : K.d = I.G.V.dV) {k : ℕ}
    (h : ω ∈ srcV I FI Fl lab Wst Dl Dq top k j) (hp : p = dw + 1)
    {hme : Measurable (eMix lab Dl Dq)} {L : ℝ} {hL : 0 < L} :
    ∃ c : ℝ, toEn I.G hd ((enlMix D Dl Dq hme hL).Wr
      ((enlMix D Dl Dq hme hL).rd (secAtJ I.G j ω)).1 0) = c • toEn I.G hd (rows I.G j ω).2 := by
  set E := enlMix D Dl Dq hme hL with hE
  set q := secAtJ I.G j ω with hq
  have hc : I.G.comp q ∈ I.G.completeC := h.1.1.2
  have hfr := h.1.2.2.2.1.fr
  have hcL : EnlIn.cmpL (D := D) (E.rd q).1 = I.G.comp q := cmpDec_cmpCode I.G D.hstd D.b₀ _
  have hy : (I.G.dev q).2 = I.G.secY (I.G.comp q) := by
    have h1 := (winv_spec I.G D.b₀ hc).2
    conv_lhs => rw [← h1]
    exact congrArg Prod.snd ((I.G.sec_spec hc).2.2.2 _)
  have hyW : (I.G.dev q).2 ∈ LinearMap.range (Mw (Dl (lab (I.G.pr q))) q).mulVecLin := by
    rw [h.2.2.eqW]
    refine Submodule.mem_sup_right ⟨Fin.snoc (α := fun _ => ℝ) 0 1, ?_⟩
    rw [mulVecLin_apply, relPl, CD2.snocCol_mulVec]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
    rw [show (fun i : Fin (k - 1) => (0 : Fin (k - 1) → ℝ) i) = 0 from rfl, mulVec_zero, zero_add]
  have hv : I.G.vy (I.G.comp q) ∈ Wst (lab (I.G.pr q)) (I.G.comp q) := by
    rw [hfr.2.2, Submodule.mem_comap, I.G.secι_vy hc, ← hy]
    exact hyW
  have h1 := hFA (lab (I.G.pr q)) (I.G.comp q) hc ⟨0, by omega⟩ rfl
    ((hfr.finrank hc).trans hp.symm) hv
  refine ⟨L * (lenY (I := I) (I.G.comp q))⁻¹, ?_⟩
  have h2 : E.Wr (E.rd q).1 0 = L • I.G.secι (I.G.comp q) (frPlus (D.frq q) (E.e q) 0) := by
    rw [EnlIn.Wr, hcL]; rfl
  have h3 : frPlus (D.frq q) (E.e q) 0 = D.frq q ⟨0, by omega⟩ := by
    have h4 : (0 : Fin (p + 1)) = Fin.castSucc ⟨0, by omega⟩ := rfl
    rw [h4, frPlus_castSucc]
  rw [h2, h3]
  have h5 : D.frq q ⟨0, by omega⟩ = _ := h1
  rw [h5, map_smul, map_smul (I.G.secι _), I.G.secι_vy hc, ← hy, map_smul, smul_smul]
  rfl

end First

end Sat16Mix
end RationalBilliards
