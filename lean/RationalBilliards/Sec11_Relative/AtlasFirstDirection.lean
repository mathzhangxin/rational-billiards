/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.FirstCubeDirection

/-!
# The first direction of the cubes of the relative plaque atlas

`Sat14Rel.firstY_atlas`: the first direction of the cubes is `y` (tex 4865–4871).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts GeomAtlas StratumDisc StratumDisc2 StageChartsV2
  CanonData CanonFr FlatGr GeomCoords CanonPlanes StratumInputs Sat8Rel Sat13Rel StageTestsV4
  Sat10Inc StageIncV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- the cube columns of a plaque are the columns of its cone matrix -/
lemma wd_eq_coneV {Wst : Measure (unitAreaLocus A) → I.G.Cmp →
      Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {a : (atl D Wf).𝒜}
    (ha : (atl D Wf).cmp a ∈ I.G.completeC) (k : Fin p) :
    (cubeReadD D).wd a k = coneV I.G (atl D Wf) a (EuclideanSpace.single (Fin.succ k) 1) := by
  have h := fun z : Fin p → ℝ => ((dev_plaqueEv_fst I.G (atl D Wf) ha z).symm.trans
    ((cubeReadD D).row a ha z))
  have h1 : coneV I.G (atl D Wf) a (cone1 (Pi.single k 1) - cone1 0) = (cubeReadD D).wd a k := by
    rw [map_sub, h, h]
    have e : ∑ i, (Pi.single k 1 : Fin p → ℝ) i • (cubeReadD D).wd a i = (cubeReadD D).wd a k := by
      refine (Finset.sum_eq_single k (fun i _ hi => ?_) fun h =>
        absurd (Finset.mem_univ k) h).trans ?_
      · rw [Pi.single_eq_of_ne hi, zero_smul]
      · rw [Pi.single_eq_same, one_smul]
    rw [e]
    simp
  rw [← h1]
  congr 1
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [cone1]
  · by_cases hi : i = k <;> simp [cone1, hi, Pi.single_apply]

/-- **the first direction of the cubes of the constructed atlas is `y`** (tex 4865–4871) -/
theorem firstY_atlas (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hlab : IsLabelling ν lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (hp : 1 + s + ℓ ≤ I.G.V.dV - 1)
    (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {D : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ)}
    (hD : D = stageAtlas I7 GD FI ν s ℓ hFl hlab.1 hp b₀ hb₀ L hL) :
    Rel24.FirstY D Wf ν S := by
  subst hD
  have h := ae_first_col I7 GD FI ν hFl hU hlabE hlab Kc Γm Γp hRd hgap hRν hνC (s := s) hℓ hp b₀
      hb₀
    L hL Wf
  filter_upwards [ae_stageMeas_of_ae ν (S := S) (lab := lab) h,
    ae_stageMeas_lab_mem ν hlab.1 hSm] with ω h1 h2 j hi
  have h3 := h1 (hSs _ h2) j hi
  refine ⟨_, div_pos hL (lenY_pos hi.2), fun k hk => ?_⟩
  have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
  refine (wd_eq_coneV _ Wf hi.2 _).trans ((congrArg (fun k' =>
    coneV I.G _ _ (EuclideanSpace.single (Fin.succ k') 1)) hk0).trans (h3.trans ?_))
  exact congrArg _ (stratum_rows I.G _ (((atl _ Wf).earlyPt_mem_iff j ω).1 hi.2) hi.2).2.symm

end Sat14Rel
end RationalBilliards
