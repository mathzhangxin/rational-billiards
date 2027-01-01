/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.RetainedOverCompacts
import RationalBilliards.Sec05_Flags.TransportBetweenCompacts
import RationalBilliards.Sec11_Relative.NearTests

/-!
# The norms of the return matrices at retained visits

"On the compact patches `‖e^{-h}A_i‖ + ‖L_i^{-1}‖ ≤ C`, `‖L_i‖ ≤ C e^{2h}`" (tex 3721–3723), "with
`l` in place of `h`" (tex 3924): `TransBd` is the bound over a compact set of marked points, with a
constant that depends only on this set; it is applied to the skeletons of the relative and the
mixed stage.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 Sat9Box StageCodingV3 StratumCharts StageChartsV2 ExperimentCore
  DiscreteAssembly StratumDisc StageIncV3 GridAtStage Sat10Inc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Norm

lemma norm_sq_le_nsq {d : ℕ} (v : Fin d → ℝ) : ‖v‖ ^ 2 ≤ nsq v := by
  have h0 : 0 ≤ nsq v := by
    unfold nsq dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have : ‖v‖ ≤ Real.sqrt (nsq v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq, nsq, dotProduct]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (nsq v) ^ 2 := by gcongr
    _ = nsq v := Real.sq_sqrt h0

lemma nsq_le_norm_sq {d : ℕ} (v : Fin d → ℝ) : nsq v ≤ d * ‖v‖ ^ 2 := by
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have := norm_le_pi_norm v i
    rw [← abs_mul_abs_self, ← sq]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc nsq v ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := by
        unfold nsq dotProduct
        exact Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

end Norm

/-- **transport bound over a set `L` of marked points**: the conclusion of `exists_transport` for
the direction used by the grid -/
def TransBd (G : Cover (g := g) (κ := κ) μ) (L : Set G.Mt) (C : ℝ) : Prop :=
  0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z ∈ L, ∀ γ : G.Γ, γ • SL2.aSL t • z ∈ L → ∀ v : Fin G.V.dV → ℝ,
    ‖G.ρ γ v‖ ^ 2 ≤ C * Real.exp (2 * t) * ‖v‖ ^ 2 ∧
    ‖v‖ ^ 2 ≤ C * Real.exp (2 * t) * ‖G.ρ γ v‖ ^ 2

section Core

variable {G : Cover (g := g) (κ := κ) μ} {K : DiscreteConstants} (hd : K.d = G.V.dV)

lemma flatCast_mulVec (γ : G.Γ) (v : Fin G.V.dV → ℝ) :
    flatCast G hd (flatOf G γ⁻¹) *ᵥ rowCast G hd v = rowCast G hd (G.ρ γ v) := by
  rw [flatCast, flatOf_inv_mat_inv, ← flatHom_mulVec]
  ext i
  simp only [Matrix.mulVec, dotProduct, rowCast, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (finCongr hd) _ _ fun j => rfl

lemma nsq_rowCast (v : Fin G.V.dV → ℝ) : nsq (rowCast G hd v) = nsq v :=
  Fintype.sum_equiv (finCongr hd) _ _ fun _ => rfl

lemma rowCast_surj (v : Fin K.d → ℝ) : ∃ w, rowCast G hd w = v :=
  ⟨fun i => v (finCongr hd.symm i), by ext i; simp [rowCast]⟩

/-- **the two norm bounds of a block** (tex 3721–3723): the points at the times `-j` and
`-(j+l)` have their marked lifts in `L` -/
theorem flatCast_bound {L : Set G.Mt} {C c : ℝ} (hT : TransBd G L C)
    (hc1 : 1 ≤ c) (hc : Real.sqrt (G.V.dV * C) ≤ c) {j l : ℕ} {ω : unitAreaLocus A}
    (h1 : G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ L)
    (h2 : G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) ∈ L) (v : Fin K.d → ℝ) :
    nsq v ≤ c ^ 2 *
      nsq ((Real.exp l • flatCast G hd (flatOf G (γint G j (j + l) ω)⁻¹)) *ᵥ v) ∧
    nsq ((Real.exp l • flatCast G hd (flatOf G (γint G j (j + l) ω)⁻¹)) *ᵥ v) ≤
      (c * Real.exp (2 * l)) ^ 2 * nsq v := by
  obtain ⟨w, rfl⟩ := rowCast_surj hd v
  have hE : Real.exp (2 * l) = Real.exp l ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hel : 1 ≤ Real.exp (l : ℝ) := Real.one_le_exp (Nat.cast_nonneg l)
  have hn : ∀ {d : ℕ} (u : Fin d → ℝ), 0 ≤ nsq u := fun u =>
    (sq_nonneg _).trans (norm_sq_le_nsq u)
  by_cases hω : ω ∈ G.good
  swap
  · -- off the good locus the transport is the identity
    have h0 : SL2.aSL (-((j + l : ℕ) : ℝ)) • ω ∉ G.good := fun h =>
      hω ((G.smul_mem_good_iff _ _).1 h)
    have hγ : γint G j (j + l) ω = 1 := deckElt_of_not_good G h0
    have h5 : G.ρ (1 : G.Γ) w = w := by rw [map_one]; rfl
    rw [Matrix.smul_mulVec, nsq_smul', flatCast_mulVec, nsq_rowCast, nsq_rowCast, hγ, h5]
    have h6 : 1 ≤ c * Real.exp l := one_le_mul_of_one_le_of_one_le hc1 hel
    constructor
    · calc nsq w = 1 ^ 2 * nsq w := by ring
        _ ≤ (c * Real.exp l) ^ 2 * nsq w := by have := hn w; gcongr
        _ = _ := by ring
    · have := hn w
      rw [hE]
      gcongr
      calc Real.exp (l : ℝ) = 1 * (1 * Real.exp l) := by ring
        _ ≤ c * (Real.exp l * Real.exp l) := by gcongr
        _ = _ := by ring
  set γ := γint G j (j + l) ω with hγ
  have hg : SL2.aSL (-((j + l : ℕ) : ℝ)) • ω ∈ G.good := (G.smul_mem_good_iff _ _).2 hω
  have hx : SL2.aSL (((j + l : ℕ) : ℝ) - j) • SL2.aSL (-((j + l : ℕ) : ℝ)) • ω =
      SL2.aSL (-(j : ℝ)) • ω := by
    rw [smul_aSL_aSL]; congr 2; ring
  have e := G.deckElt_spec (SL2.aSL (((j + l : ℕ) : ℝ) - j)) hg
  rw [hx] at e
  have hl : ((j + l : ℕ) : ℝ) - j = l := by push_cast; ring
  have e2 : γ⁻¹ • SL2.aSL (l : ℝ) • G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) =
      G.sec (SL2.aSL (-(j : ℝ)) • ω) := by
    rw [← hl, ← e, hγ, γint, smul_smul, inv_mul_cancel, one_smul]
  have h3 := hT.2 l (Nat.cast_nonneg l) _ h2 γ⁻¹ (by rw [e2]; exact h1) (G.ρ γ w)
  have h4 : G.ρ γ⁻¹ (G.ρ γ w) = w := by
    show (G.ρ γ⁻¹ * G.ρ γ) w = w
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  rw [h4] at h3
  rw [Matrix.smul_mulVec, nsq_smul', flatCast_mulVec, nsq_rowCast, nsq_rowCast]
  have hc2 : (G.V.dV : ℝ) * C ≤ c ^ 2 := by
    have h0 : (0 : ℝ) ≤ G.V.dV * C := mul_nonneg (Nat.cast_nonneg _) hT.1.le
    calc _ = Real.sqrt (G.V.dV * C) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := by gcongr
  have hC := hT.1.le
  have e1 := Real.exp_pos (l : ℝ)
  constructor
  · calc nsq w ≤ G.V.dV * ‖w‖ ^ 2 := nsq_le_norm_sq w
      _ ≤ G.V.dV * (C * Real.exp (2 * l) * nsq (G.ρ γ w)) := by
          gcongr
          exact h3.1.trans (by gcongr; exact norm_sq_le_nsq _)
      _ = (G.V.dV * C) * (Real.exp l ^ 2 * nsq (G.ρ γ w)) := by rw [hE]; ring
      _ ≤ _ := by
          have := hn (G.ρ γ w)
          gcongr
  · calc _ ≤ Real.exp l ^ 2 * (G.V.dV * (C * Real.exp (2 * l) * nsq w)) := by
          gcongr
          refine (nsq_le_norm_sq _).trans ?_
          gcongr
          exact h3.2.trans (by gcongr; exact norm_sq_le_nsq _)
      _ = (G.V.dV * C) * (Real.exp (2 * l) ^ 2 * nsq w) := by rw [hE]; ring
      _ ≤ c ^ 2 * (Real.exp (2 * l) ^ 2 * nsq w) := by
          have := hn w
          gcongr
      _ = _ := by ring

end Core

/-- the two norm bounds of the chart grid at all pairs of retained visits -/
def GridNorm {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) (c : ℝ) : Prop :=
  ∀ (N j l : ℕ) (ω : S.X), ω ∈ S.Ret N j → ω ∈ S.Ret N (j + l) → ∀ v : Fin K.d → ℝ,
    nsq v ≤ c ^ 2 * nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ v) ∧
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ v) ≤ (c * Real.exp (2 * l)) ^ 2 * nsq v

namespace GridNorm

variable {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀}

/-- the field `hinv` of `ChartGridPin` -/
theorem hinv (h : GridNorm S K.C) (h₀ : ℕ) : ∀ N j l ω, h₀ ≤ l →
    ω ∈ S.Ret N j ∩ S.Ret N (j + l) → ∀ v : Fin K.d → ℝ,
      nsq v ≤ K.C ^ 2 * nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ v) :=
  fun N j l ω _ hω v => (h N j l ω hω.1 hω.2 v).1

/-- the field `hup` of `ChartGridPin` -/
theorem hup (h : GridNorm S K.C) (h₀ : ℕ) : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h₀) →
    ∀ v : Fin K.d → ℝ, nsq ((Real.exp h₀ • S.A (S.out N j (j + h₀) ω)) *ᵥ v) ≤
      (K.C * Real.exp (2 * h₀)) ^ 2 * nsq v :=
  fun N j ω hω v => (h N j h₀ ω hω.1 hω.2 v).2

/-- the field `hjac` of `ChartGridPin`, with `Cj = K.C + 1` (tex 3925) -/
theorem hjac (h : GridNorm S K.C) (h₀ : ℕ) : ∀ N j l ω, h₀ < l →
    ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
      Real.sqrt (gramDet (Real.exp l • S.A (S.out N j (j + l) ω))) ≤
        ((K.C + 1) * Real.exp (2 * l)) ^ K.d := fun N j l ω _ hω => by
  have hc : 0 ≤ K.C * Real.exp (2 * l) := mul_nonneg K.hC (Real.exp_pos _).le
  refine (GridAtStage.sqrt_gramDet_le_of_nsq _ hc fun v => (h N j l ω hω.1 hω.2 v).2).trans ?_
  gcongr
  linarith

end GridNorm

/-- **the compact set of marked lifts and the transport constant** for an admissible retained set
`Kr` (tex 2943–2955, 3721): the constant is chosen from `Kr` only -/
theorem exists_gridNorm {I : StratumInputs 𝔐 μ} (GD : GeomData I) (hlb : SysLB 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : RetBase P Kr) :
    ∃ (L₀ : Set (unitAreaLocus A)) (L : Set I.G.Mt) (C : ℝ),
      I.G.sec '' L₀ ⊆ L ∧ TransBd I.G L C ∧ ∀ (j : ℕ) (ω : unitAreaLocus A),
        PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → PlaqueAtlasT.earlyPt P j ω ∈ Kr →
          SL2.aSL (-(j : ℝ)) • ω ∈ L₀ := by
  obtain ⟨C₀, hC₀, h⟩ := hKr.base
  obtain ⟨L, hL, hsec⟩ := GD.sec_bdd C₀ hC₀
  obtain ⟨C, hC, hT⟩ := exists_transport hlb I.G I.shear hL
  refine ⟨C₀ ∩ μ.support, L, C, ?_, ⟨hC, fun t ht z hz γ hγ v => hT t ht z hz γ (Or.inl hγ) v⟩,
    fun j ω hh hω => ⟨h j ω hh hω, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hsec x hx.1 hx.2
  · exact (I.G.smul_mem_support_iff _ _).2 ((P.earlyPt_mem_iff j ω).1 hh.2).1

section DiscRel

open GeomCharts GeomAtlas Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3
open StageIncV3 StratumDisc StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77
  StageLossV4 StageForecastV3 StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits
  DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly PatchCharts

open MixRel21 StratumRel RelForecastTests StratumSkel StageRelV6 StageRelV7 StageMixedV6
  LabelMeas StageGraphObjs

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {L₀ : Set (unitAreaLocus A)}

/-- **the norm fields of the chart grid of the discrete builder** (tex 3721–3723, 3924) -/
theorem gridNorm_skel24
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Cd : CodeIn (atl D Wf)}
    {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst Cd}
    {sel : ℕ → ℕ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ}
    {hsel : ∀ N j, Measurable (sel N j)}
    {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      Cd.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E} {gq : ℕ}
    {Cg : ℕ × (atl D Wf).𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ}
    {hCg : Measurable Cg} {Tp : TestPar}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {hKc : MeasurableSet Kc} {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {hBad : MeasurableSet Bad}
    {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) W Bst
      (fun j => (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs j ∩
        lblG0 ν (atl D Wf) Cd lab)
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2) (cellX Cd sel)) lab p
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {L : Set I.G.Mt} (hsec : I.G.sec '' L₀ ⊆ L) {C c : ℝ} (hT : TransBd I.G L C)
    (hc1 : 1 ≤ c)
    (hc : Real.sqrt (I.G.V.dV * C) ≤ c)
    (hcpt : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
        SL2.aSL (-(j : ℝ)) • ω ∈ L₀) :
    GridNorm (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M) c := by
  intro N j l ω h1 h2
  have h3 := ret_skel24 h1
  have h4 := ret_skel24 h2
  exact flatCast_bound hd hT hc1 hc (hsec ⟨_, hcpt _ _ h3.1 h3.2.1, rfl⟩)
    (hsec ⟨_, hcpt _ _ h4.1 h4.2.1, rfl⟩)

/-- **the norm fields of the chart grid of the relative builder** -/
theorem gridNorm_relSkel21
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (W0 A) Bst}
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    {cell : ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → 𝒞}
    {hcell : ∀ N j m, Measurable (cell N j m)}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E} {O : RelTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) K.d K.m} {h : ℕ}
    {hOK : ∀ j, MeasurableSet {w | O.OK h j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (W0 A) Bst (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell) lab p ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    {L : Set I.G.Mt} (hsec : I.G.sec '' L₀ ⊆ L) {C c : ℝ} (hT : TransBd I.G L C)
    (hc1 : 1 ≤ c)
    (hc : Real.sqrt (I.G.V.dV * C) ≤ c)
    (hcpt : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
        SL2.aSL (-(j : ℝ)) • ω ∈ L₀) :
    GridNorm (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp) c := by
  intro N j l ω h1 h2
  have h3 := ret_relSkel21 h1
  have h4 := ret_relSkel21 h2
  exact flatCast_bound hd hT hc1 hc (hsec ⟨_, hcpt _ _ h3.1 h3.2.1, rfl⟩)
    (hsec ⟨_, hcpt _ _ h4.1 h4.2.1, rfl⟩)

end DiscRel

section Mix

open StageChartsV2 StageForecastV3
open StageMixedV7 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21
open GeomCharts GeomAtlas

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {L₀ : Set (unitAreaLocus A)}

/-- **the norm fields of the chart grid of the mixed builder** -/
theorem gridNorm_mixSkel21
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst}
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    {cell : ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → 𝒞}
    {hcell : ∀ N j m, Measurable (cell N j m)}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {K : MixedConstants} {hd : K.dc.d = I.G.V.dV} {Es : Set (unitAreaLocus A)}
    {hE : MeasurableSet Es} {d₀ : ℕ} {O : MixTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) d₀}
    {Tp : MixPar} {hOK : ∀ j, MeasurableSet {w | O.OK Tp j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {pm : ℕ} {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (StageMixedV6.W0 A) Bst
      (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell) lab pm
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    {L : Set I.G.Mt} (hsec : I.G.sec '' L₀ ⊆ L) {C c : ℝ} (hT : TransBd I.G L C)
    (hc1 : 1 ≤ c)
    (hc : Real.sqrt (I.G.V.dV * C) ≤ c)
    (hcpt : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
        SL2.aSL (-(j : ℝ)) • ω ∈ L₀) :
    GridNorm (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp) c := by
  intro N j l ω h1 h2
  have h3 := ret_mixSkel21 h1
  have h4 := ret_mixSkel21 h2
  exact flatCast_bound hd hT hc1 hc (hsec ⟨_, hcpt _ _ h3.1 h3.2.1, rfl⟩)
    (hsec ⟨_, hcpt _ _ h4.1 h4.2.1, rfl⟩)

end Mix

end Sat11Com
end RationalBilliards
