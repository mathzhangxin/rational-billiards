/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.StageMeasureWalk
import RationalBilliards.Sec09_Counting.StagePlanesTransport
import RationalBilliards.Sec11_Relative.StagePlanesTransport
import RationalBilliards.Sec11_Relative.PencilTailsStratum

/-!
# The bridge of Lemma 4.2 on the measure of a relative stage

The volume of the plane `D = span(x, S(η) + ℝy + Ê_ℓ)` under the return matrices grows as the plane
`F_k` of the canonical flag (`VolId`, tex 3634–3642); so Lemma 4.2 applies along the visits
(`exists_goodBridge_stg`, tex 3634–3655, 4760–4775).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Com

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  FlatGr RelPrefix58 Sat10Inc Thm18.Cover Thm18.Cover.FlatBundle StageIncV3 StageGoodBlocks
  StratumDisc2 StageTestsV4 Sat13Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- a loss under the stage measure, from a loss under `ν` -/
lemma stage_share {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {lab : Z → Measure Z} {S : Set (Measure Z)}
    (h0 : ν (lab ⁻¹' S) ≠ 0) (E : Set Z) {ε : ℝ≥0∞}
    (h : ν E ≤ ν (lab ⁻¹' S) * ε) : stageMeas ν lab S E ≤ ε := by
  refine (stageMeas_le ν (lab := lab) (S := S) _).trans ?_
  rw [smul_apply, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h zero_le).trans ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

section Jac

variable (G : Cover (g := g) (κ := κ) μ)
  {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- on a complete component the frame of the cone is the frame of the label -/
lemma coneMat_eq_labFrame {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) :
    coneMat G P a.2 = labFrame G P a := by
  refine Matrix.mulVec_injective (funext fun v => ?_)
  show coneMat G P a.2 *ᵥ v = _
  rw [coneMat_mulVec, ← labFrame_mulVec G P ha]

/-- the block Jacobian as a quotient of volumes in the coordinates of `V` -/
lemma blockJac_eq {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = G.V.dV) (h j : ℕ)
    (ω : unitAreaLocus A) : blockJac G P hd h j ω =
      Real.sqrt (gd (flatHom G (γint G j (j + h) ω) *
        coneMat G P (PlaqueAtlasT.earlyPt P j ω).1.2)) /
          Real.sqrt (gd (coneMat G P (PlaqueAtlasT.earlyPt P j ω).1.2)) := by
  set a := (PlaqueAtlasT.earlyPt P j ω).1
  have h1 : gramDet (blockMat G hd h j ω * coneMatK G P hd a) =
      gramDet (flatHom G (γint G j (j + h) ω) * coneMat G P a.2) := by
    have h2 : blockMat G hd h j ω * coneMatK G P hd a =
        (flatHom G (γint G j (j + h) ω) * coneMat G P a.2).submatrix (finCongr hd) id := by
      rw [blockMat, flatCast, flatOf_inv_mat_inv]
      ext r k
      simp only [coneMatK, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, id]
      exact Fintype.sum_equiv (finCongr hd) _ _ fun x => rfl
    rw [h2, gramDet, gramDet]
    congr 1
    ext r k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    exact Fintype.sum_equiv (finCongr hd) _ _ fun x => rfl
  rw [blockJac, planeJac, h1, gramDet_coneMatK]
  rfl

lemma γret_eq_γint (j : ℕ) (ω : unitAreaLocus A) : γret G j ω = γint G 0 (0 + j) ω := by
  rw [γret, γint, zero_add, Nat.cast_zero, sub_zero]

/-- the return Jacobian at a hit as a volume in the coordinates of `V` -/
lemma retJac_eq {j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ hitAt G P j) : retJac G P j ω =
    Real.sqrt (gd ((flatOf G (γret G j ω)⁻¹).mat *
      coneMat G P (PlaqueAtlasT.earlyPt P j ω).1.2)) := by
  have hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC := hω.2
  rw [retJac, secJac_Fstr, ite_eq_left hc]; rfl

end Jac

section Bridge

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the plane of the plaque of a visit -/
noncomputable def visPl (P : PlaqueAtlas I.G Wf p) (j : ℕ) (ω : unitAreaLocus A) :
    Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin

/-- **The volume identity at a source** (tex 3634–3642): for every frame `M` of the plane of the
visit `j`, `vol(TM)² Φ_j = vol(M)² Φ_{j+l} e^{2 c(a_{-l}, F_k(a_{-j} ω))}` -/
def VolId (P : PlaqueAtlas I.G Wf p) {k : ℕ} (F : FlatBundle FI 0 → bSub FI k)
    (Φ : ℕ → unitAreaLocus A → ℝ) (ω : unitAreaLocus A) : Prop :=
  ∀ (j l : ℕ) (M : Matrix (Fin I.G.V.dV) (Fin (p + 1)) ℝ), 0 < gd M →
    (∀ u, M *ᵥ u ∈ visPl P j ω) →
    gd (flatHom I.G (γint I.G j (j + l) ω) * M) * Φ j ω = gd M * Φ (j + l) ω *
      Real.exp (2 * c FI k (SL2.aSL (-(l : ℝ))) (F (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1)

/-- the constants of a visit are bounded -/
def VolBd (P : PlaqueAtlas I.G Wf p) (Φ : ℕ → unitAreaLocus A → ℝ) (c₁ U₁ : ℝ) (j : ℕ) :
    Set (unitAreaLocus A) :=
  {ω | c₁ ≤ Φ j ω ∧ Φ j ω ≤ U₁ ∧ c₁ ≤ gd (coneMat I.G P (PlaqueAtlasT.earlyPt P j ω).1.2)}

/-- the block estimate at a source (tex 3793–3794) -/
theorem block_le {P : PlaqueAtlas I.G Wf p} {k : ℕ} {F : FlatBundle FI 0 → bSub FI k}
    {Φ : ℕ → unitAreaLocus A → ℝ} {ω : unitAreaLocus A} (hv : VolId P F Φ ω) {c₁ U₁ : ℝ}
    (hc : 0 < c₁) {h j : ℕ} (hj : ω ∈ VolBd P Φ c₁ U₁ j) (hjh : ω ∈ VolBd P Φ c₁ U₁ (j + h))
    (hhit : ω ∈ hitAt I.G P j) {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = I.G.V.dV) :
    blockJac I.G P hd h j ω ≤ Real.exp (Real.log (U₁ / c₁) / 2 +
      c FI k (SL2.aSL (-(h : ℝ))) (F (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1) := by
  have hcm : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC := hhit.2
  set M := coneMat I.G P (PlaqueAtlasT.earlyPt P j ω).1.2 with hM
  have hM0 : 0 < gd M := gramDet_coneMat_pos I.G P hcm
  have h1 := hv j h M hM0 fun u => by
    rw [hM, coneMat_eq_labFrame I.G P hcm]; exact ⟨u, rfl⟩
  set e := c FI k (SL2.aSL (-(h : ℝ))) (F (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1
  obtain ⟨a1, a2, -⟩ := hj
  obtain ⟨b1, b2, -⟩ := hjh
  have hΦ : 0 < Φ j ω := hc.trans_le a1
  have hU : 0 < U₁ := hΦ.trans_le a2
  have h2 : gd (flatHom I.G (γint I.G j (j + h) ω) * M) / gd M ≤ U₁ / c₁ * Real.exp (2 * e) := by
    rw [div_le_iff₀ hM0]
    refine le_of_mul_le_mul_right (h1.trans_le ?_) hΦ
    have h3 : Φ (j + h) ω ≤ U₁ / c₁ * Φ j ω := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul b2 a1 hc.le hU.le
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hM0.le (Real.exp_pos (2 * e)).le)
    linarith [h4]
  rw [blockJac_eq, ← Real.sqrt_div' _ hM0.le]
  refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (Real.exp_pos _).le, ← Real.exp_add]
  rw [show Real.log (U₁ / c₁) / 2 + e + (Real.log (U₁ / c₁) / 2 + e) =
    Real.log (U₁ / c₁) + 2 * e by ring, Real.exp_add, Real.exp_log (by positivity)]

/-- the return estimate at a source (tex 3634–3655) -/
theorem ret_ge {P : PlaqueAtlas I.G Wf p} {k : ℕ} {F : FlatBundle FI 0 → bSub FI k}
    {Φ : ℕ → unitAreaLocus A → ℝ} {ω : unitAreaLocus A} (hv : VolId P F Φ ω)
    (hpl : ω ∈ PlaneMoves I.G P) {c₁ U₁ : ℝ} (hc : 0 < c₁) {j : ℕ} (h0 : ω ∈ VolBd P Φ c₁ U₁ 0)
    (hj : ω ∈ VolBd P Φ c₁ U₁ j) (hhit : ω ∈ hitAt I.G P j) :
    Real.exp (-c FI k (SL2.aSL (-(j : ℝ))) (F (τB FI ω)).1 - Real.log (U₁ / c₁ ^ 2) / 2) ≤
      retJac I.G P j ω := by
  have hcm : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC := hhit.2
  set Mc := coneMat I.G P (PlaqueAtlasT.earlyPt P j ω).1.2 with hMc
  have hM0 : 0 < gd Mc := gramDet_coneMat_pos I.G P hcm
  set γ := γret I.G j ω with hγ
  have hT : (flatOf I.G γ⁻¹).mat = flatHom I.G γ⁻¹ := rfl
  have hinv : flatHom I.G γ * flatHom I.G γ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hinv' : flatHom I.G γ⁻¹ * flatHom I.G γ = 1 := mul_eq_one_comm.1 hinv
  set M := flatHom I.G γ⁻¹ * Mc with hM
  have hTM : flatHom I.G γ * M = Mc := by rw [hM, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hMpos : 0 < gd M := gramDet_mul_left_pos
    (Matrix.isUnit_det_of_left_inverse hinv) ((gramDet_pos_iff _).1 hM0)
  have hp0 := hpl 0 j
  rw [← γret_eq_γint, ← hγ] at hp0
  have h1 := hv 0 j M hMpos fun u => by
    have h2 : Mc *ᵥ u ∈ visPl P (0 + j) ω := by
      rw [zero_add, hMc, coneMat_eq_labFrame I.G P hcm]; exact ⟨u, rfl⟩
    rw [visPl, hp0] at h2
    obtain ⟨w, hw, hwu⟩ := h2
    have h3 : M *ᵥ u = w := by
      rw [hM, ← mulVec_mulVec, ← hwu]
      show flatHom I.G γ⁻¹ *ᵥ (I.G.ρ γ w) = w
      rw [← flatHom_mulVec, mulVec_mulVec, hinv', one_mulVec]
    rw [h3]; exact hw
  rw [← γret_eq_γint, ← hγ, hTM, zero_add, Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul] at h1
  set e := c FI k (SL2.aSL (-(j : ℝ))) (F (τB FI ω)).1
  obtain ⟨a1, a2, -⟩ := h0
  obtain ⟨b1, b2, b3⟩ := hj
  have hU : 0 < U₁ := (hc.trans_le b1).trans_le b2
  rw [retJac_eq I.G P hhit, hT]
  refine Real.le_sqrt_of_sq_le ?_
  have h5 : Real.exp (-e - Real.log (U₁ / c₁ ^ 2) / 2) ^ 2 = c₁ ^ 2 / U₁ * Real.exp (-(2 * e)) := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-e - Real.log (U₁ / c₁ ^ 2) / 2) =
      -Real.log (U₁ / c₁ ^ 2) + -(2 * e) by push_cast; ring, Real.exp_add, Real.exp_neg,
      Real.exp_log (by positivity), inv_div]
  rw [h5]
  have h6 : c₁ ^ 2 ≤ gd M * U₁ * Real.exp (2 * e) := by
    calc c₁ ^ 2 = c₁ * c₁ := sq _
      _ ≤ gd Mc * Φ 0 ω := mul_le_mul b3 a1 hc.le hM0.le
      _ = gd M * Φ j ω * Real.exp (2 * e) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b2 hMpos.le)
          (Real.exp_pos _).le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity), ← mul_assoc]
  exact h6

/-- **`GoodBridge` from the volume identity** (Lemma 4.2, tex 1391–1397, with the stage measure as
in tex 1312–1313): the planes are those of the canonical flag, their laws under `ν` are
`U`-invariant lifts of the earlier laws, and the comparison constants come from the bounds
`VolBd` off mass
`δ / 2` at every visit. -/
theorem bridge_of_vol (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts] (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hνM : ν (μ.support)ᶜ = 0)
    (hFl : I.IsCanonFlag FI ν Fl)
    (hFlE : ∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl)
    {k : ℕ} (hk : k ≤ I.G.V.N - 2) (P : PlaqueAtlas I.G Wf p)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) (h0 : ν (lab ⁻¹' S) ≠ 0)
    {Φ : ℕ → unitAreaLocus A → ℝ}
    (hvol : ∀ᵐ ω ∂ν, lab ω ∈ S → VolId P (Fl k hk) Φ ω ∧ ω ∈ PlaneMoves I.G P) {c₁ U₁ : ℝ}
    (hc : 0 < c₁) {δ : ℝ≥0∞} (hbd : ∀ j, stageMeas ν lab S (VolBd P Φ c₁ U₁ j)ᶜ ≤ δ / 2)
    (K : DiscreteAssembly.DiscreteConstants) (hd : K.d = I.G.V.dV) :
    ∃ Bg : GoodBridge (Top10.rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq
        I FI O) P hd (stageMeas ν lab S),
      Bg.kb = k ∧ Bg.kr = k ∧ Bg.Cr = Real.log (U₁ / c₁ ^ 2) / 2 ∧
        Bg.Cg = Real.log (U₁ / c₁) / 2 ∧ Bg.δK = δ := by
  have hsm : ∀ j : ℕ, Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y := fun j =>
    measurable_aSL j
  have hsup : ∀ᵐ x ∂ν, x ∈ μ.support := (ae_iff.2 hνM)
  -- the planes
  set Z : ℕ → unitAreaLocus A → bSub FI k := fun j ω =>
    Fl k hk (τB FI (SL2.aSL (-(j : ℝ)) • ω)) with hZ
  have hZm : ∀ j, Measurable (Z j) := fun j =>
    (hFl.1 k hk).comp ((measurable_τB FI).comp (hsm j))
  have hZπ : ∀ j, ∀ ω ∈ μ.support, proj FI k (Z j ω).1 = SL2.aSL (-(j : ℝ)) • ω := fun j ω hω => by
    rw [← proj_piB, hFl.2.1 k hk]
    exact I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hω)
  have hlaw : ∀ j, ν.map (Z j) =
      ((ν.map fun y => SL2.aSL (-(j : ℝ)) • y).map (τB FI)).map (Fl k hk) := fun j => by
    rw [Measure.map_map (measurable_τB FI) (hsm j),
      Measure.map_map (hFl.1 k hk) ((measurable_τB FI).comp (hsm j))]
    rfl
  have hZU : ∀ j (t : ℝ), (ν.map (Z j)).map (fun z => SL2.uSL t • z) = ν.map (Z j) := fun j t => by
    rw [hlaw j]; exact (hFlE j).2.2.1 k hk t
  have hZp : ∀ j, IsProbabilityMeasure (ν.map (Z j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hZm j).aemeasurable).2 inferInstance
  have hprm : Measurable fun z : bSub FI k => proj FI k z.1 :=
    (continuous_proj FI k).measurable.comp measurable_subtypeVal
  have hZH : ∀ j, (Top10.rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq
      I FI O).LiftHeights (ν.map (Z j)) := fun j =>
    BridgeData717.liftHeights_of_base hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq I FI O _ j
      (by
        rw [Measure.map_map hprm (hZm j)]
        exact Measure.map_congr (hsup.mono fun ω hω => hZπ j ω hω))
  have hc' : (ν (lab ⁻¹' S))⁻¹ ≠ ∞ := inv_mass_ne_top ν h0
  have hdom : ∀ j (B : Set (bSub FI k)), MeasurableSet B →
      stageMeas ν lab S (Z j ⁻¹' B) ≤ (ν (lab ⁻¹' S))⁻¹ * ν.map (Z j) B := fun j B hB => by
    refine (stageMeas_le ν (lab := lab) (S := S) _).trans ?_
    rw [smul_apply, smul_eq_mul, Measure.map_apply (hZm j) hB]
  have h00 : ∀ ω : unitAreaLocus A, SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := fun ω => by
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  -- the good sources
  set Gs : Set (unitAreaLocus A) := {ω | VolId P (Fl k hk) Φ ω ∧ ω ∈ PlaneMoves I.G P}
  have hGs : stageMeas ν lab S Gsᶜ = 0 := by
    have h1 : ∀ᵐ ω ∂(ν.restrict (lab ⁻¹' S)), ω ∈ Gs := (ae_restrict_iff' (hlab hSm)).2 hvol
    have h2 : (ν.restrict (lab ⁻¹' S)) Gsᶜ = 0 := ae_iff.1 h1
    rw [stageMeas, smul_apply, smul_eq_mul, h2, mul_zero]
  have hKc : ∀ i j, stageMeas ν lab S (Gs ∩ (VolBd P Φ c₁ U₁ i ∩ VolBd P Φ c₁ U₁ j))ᶜ ≤ δ :=
    fun i j => by
      rw [compl_inter, compl_inter]
      refine (measure_union_le _ _).trans ?_
      rw [hGs, zero_add]
      refine (measure_union_le _ _).trans ((add_le_add (hbd i) (hbd j)).trans ?_)
      rw [ENNReal.add_halves]
  refine ⟨{ kb := k, kr := k, hkb := hk, hkr := hk, Cz := (ν (lab ⁻¹' S))⁻¹, hCz := hc', δK := δ
            Zb := Z, hZb := hZπ, νb := fun j => ν.map (Z j), hνb := hZp, hνbU := hZU, hνbH := hZH
            hdomb := hdom, Cg := Real.log (U₁ / c₁) / 2
            hcmpb := fun h j => ⟨_, hKc j (j + h), fun ω hω hhit => ?_⟩
            Zr := fun _ => Z 0, hZr := fun _ ω hω => (hZπ 0 ω hω).trans (h00 ω)
            νr := fun _ => ν.map (Z 0), hνr := fun _ => hZp 0, hνrU := fun _ => hZU 0
            hνrH := fun _ => hZH 0, hdomr := fun _ => hdom 0, Cr := Real.log (U₁ / c₁ ^ 2) / 2
            hcmpr := fun j => ⟨_, hKc 0 j, fun ω hω hhit => ?_⟩ }, rfl, rfl, rfl, rfl, rfl⟩
  · exact block_le hω.1.1 hc hω.2.1 hω.2.2 hhit hd
  · have e : Z 0 ω = Fl k hk (τB FI ω) := by simp only [hZ, h00]
    show Real.exp (-c FI k (SL2.aSL (-(j : ℝ))) (Z 0 ω).1 - _) ≤ _
    rw [e]
    exact ret_ge hω.1.1 hω.1.2 hc hω.2.1 hω.2.2 hhit

/-- the marked earlier points of the visits stay in a compact set, off small stage mass at every
visit (tex 1308–1311, 3634: "retained hits") -/
theorem exists_compact_visits (GD : GeomData I) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hνM : ν (μ.support)ᶜ = 0) {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))} (h0 : ν (lab ⁻¹' S) ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Lc : Set I.G.Mt, IsCompact Lc ∧
      ∀ j : ℕ, stageMeas ν lab S {ω | secAtJ I.G j ω ∉ Lc} ≤ ε := by
  have hreg := 𝔐.isRegularHeight_height hg hκ
    (Or.inl rfl : (∅ : Set (unitAreaLocus A)) = ∅ ∨ _)
  obtain ⟨C₀, hC₀, h1⟩ := exists_compact_ret h0 _ hreg.lsc.measurable
    (fun ℓ hℓ => (hreg.compact_sublevel ℓ hℓ).1) (hheight ∅ (Or.inl rfl)) hε
  obtain ⟨Lc, hLc, h2⟩ := GD.sec_bdd C₀ hC₀
  refine ⟨Lc, hLc, fun j => ?_⟩
  have h3 : stageMeas ν lab S (μ.support)ᶜ = 0 := by
    refine le_antisymm ((stageMeas_le ν (lab := lab) (S := S) _).trans ?_) zero_le
    rw [smul_apply, hνM, smul_zero]
  refine (measure_mono (t := {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C₀} ∪ (μ.support)ᶜ)
    fun ω hω => ?_).trans ((measure_union_le _ _).trans ?_)
  · by_contra hno
    rw [mem_union, not_or] at hno
    exact hω (h2 _ (not_not.1 hno.1) ((I.G.smul_mem_support_iff _ _).2 (not_not.1 hno.2)))
  · rw [h3, add_zero]; exact h1 j

/-- the code of the plaque of a visit -/
lemma earlyPt_code {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : GeomAtlas.AtlasData I.G lab Wst p) {j : ℕ} {ω : unitAreaLocus A}
    (hgd : ω ∈ goodAt I.G j) :
    (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 = D.codeOf (secAtJ I.G j ω) := by
  classical
  show ((atl D Wf).earlyPt j ω).1 = _
  rw [PlaqueAtlas.earlyPt, ite_eq_left hgd]
  exact congrArg Prod.fst (D.rd_of_complete hgd.2)

open Classical in
/-- an orthonormal frame of the relative stabilizer `S(η)` of dimension `s` -/
noncomputable def stabFr (I : StratumInputs 𝔐 μ) (s : ℕ) (η : Measure (unitAreaLocus A)) :
    Matrix (Fin I.G.V.dV) (Fin s) ℝ :=
  if h : Module.finrank ℝ (I.relStab η) = s then (Sat11Row.exists_frame_of_finrank h).choose else 0

lemma stabFr_spec {s : ℕ} {η : Measure (unitAreaLocus A)}
    (h : Module.finrank ℝ (I.relStab η) = s) : (stabFr I s η).transpose * stabFr I s η = 1 ∧
      LinearMap.range (stabFr I s η).mulVecLin = I.relStab η := by
  rw [stabFr, dite_eq_left_of_eq_true (eq_true h)]
  exact (Sat11Row.exists_frame_of_finrank h).choose_spec

lemma stabFr_mem {s : ℕ} {η : Measure (unitAreaLocus A)}
    (h : Module.finrank ℝ (I.relStab η) = s) (u : Fin s → ℝ) : stabFr I s η *ᵥ u ∈ I.G.V.K := by
  refine I.relStab_le_K η ?_
  rw [← (stabFr_spec h).2]
  exact ⟨u, rfl⟩

end Bridge

section Stage

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} (I7 : Sec7Inputs I.G) (GD : GeomData I)
  {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

omit [IsProbabilityMeasure ν] in
/-- the planes `span(x, S + ℝy + Ê_ℓ)` of the visits of a source are transported by the deck
matrices (tex 3719–3720, Lemma 5.7) -/
lemma ae_planeMoves_frames (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {ℓ p : ℕ}
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas I.G Wf p} {S : Set (Measure (unitAreaLocus A))}
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hRG : ∀ᵐ ω ∂ν, ∀ j : ℕ,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (SL2.aSL (-(j : ℝ)) • ω))
    (hfr : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, ω ∈ goodAt I.G j ∧ LinearMap.range (labFrame I.G P
        (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin =
      Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
        LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin)) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ PlaneMoves I.G P := by
  filter_upwards [hgood, hRG, hfr] with ω a1 a2 a3 hω j l
  rw [(a3 hω j).2, (a3 hω (j + l)).2, range_relPl_visit hRd hgap hℓ a1.2 (a2 j) (a2 (j + l)),
    Submodule.map_sup, Submodule.map_sup]
  congr 1
  · rw [(rows_transport I.G j (j + l) a1).2, Submodule.span_singleton_smul_eq
      (IsUnit.mk0 _ (Real.exp_pos _).ne'), Submodule.map_span, image_singleton]
    rfl
  · congr 1
    refine le_antisymm (fun v hv => ⟨v, hv, I.G.ρ_K _ v (I.relStab_le_K _ hv)⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    show I.G.ρ _ v ∈ _
    rw [I.G.ρ_K _ v (I.relStab_le_K _ hv)]; exact hv

include GD in
set_option maxHeartbeats 800000 in
/-- **The bridge of Lemma 4.2 for planes `D = span(x, S(η) + ℝy + Ê_ℓ)`** (tex 2465, 3634–3655,
3793–3794), in every plaque atlas whose planes at the visits are these (`hfr`, (D)).  `Cr` is chosen
before the constants `K`; the compact loss `δ` is arbitrary. -/
theorem goodBridge_of_frames (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hιs : Sat11Mix.SecIso I.G)
    (hlabm : Measurable lab) (hνM : ν (μ.support)ᶜ = 0)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2)
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : GeomAtlas.AtlasData I.G lab Wst (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) (h0 : ν (lab ⁻¹' S) ≠ 0)
    (hfr : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, ω ∈ goodAt I.G j ∧ LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
      Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
        LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin))
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ Cr : ℝ, ∀ (K : DiscreteAssembly.DiscreteConstants) (hd : K.d = I.G.V.dV),
      ∃ Bg : GoodBridge (Top10.rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq
          I FI O) (atl D Wf) hd (stageMeas ν lab S),
        Bg.kb = ℓ ∧ Bg.kr = ℓ ∧ Bg.Cr = Cr ∧ Bg.δK = δ := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hℓN : ℓ ≤ I.G.V.N - 2 := hℓ.trans hNB
  have hgood : ∀ᵐ x ∂ν, x ∈ I.G.good := by
    have h1 := ae_of_ae_map (measurable_aSL 0).aemeasurable (hFl.2.2 0)
    filter_upwards [h1] with x hx using (I.G.smul_mem_good_iff _ _).1 hx.1.1
  have hRG : ∀ᵐ ω ∂ν, ∀ j : ℕ,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (SL2.aSL (-(j : ℝ)) • ω) :=
    ae_all_iff.2 fun j => ae_of_ae_map (measurable_aSL j).aemeasurable (hFl.2.2 j)
  have hmov := ae_planeMoves_frames hRd hgap hℓ hgood hRG hfr
  -- the volume identity
  set Φ : ℕ → unitAreaLocus A → ℝ := fun j ω =>
    gd (posFr I FI Fl (stabFr I s (lab ω)) ℓ (secAtJ I.G j ω)) with hΦ
  have hvol : ∀ᵐ ω ∂ν, lab ω ∈ S →
      VolId (atl D Wf) (Fl ℓ hℓN) Φ ω ∧ ω ∈ PlaneMoves I.G (atl D Wf) := by
    filter_upwards [hgood, hRG, hfr, hmov] with ω a1 a2 a3 a4 hω
    refine ⟨fun j l M _ hM => ?_, a4 hω⟩
    obtain ⟨-, s2⟩ := stabFr_spec (I := I) (hSs _ hω)
    refine vol_pos hℓN a1 (hFl.1.2.1 ℓ hℓN) (range_relPl_visit hRd hgap hℓ a1.2 (a2 j) (a2 (j + l)))
      _ (stabFr_mem (hSs _ hω)) s2.symm (by omega) M fun u => ?_
    have h1 := hM u
    rw [visPl, (a3 hω j).2] at h1
    exact h1
  -- the constants
  have hδ4 : δ / 2 / 2 ≠ 0 := (ENNReal.half_pos (ENNReal.half_pos hδ).ne').ne'
  obtain ⟨Lc, hLc, hloss1⟩ := exists_compact_visits GD hg hκ x₀ ν hheight hνM h0 hδ4
  obtain ⟨B, hB⟩ := exists_cptB I.G hLc
  obtain ⟨CL, hCL, hloss2⟩ := Sat11Com.exists_liftBd I.G (I.canonFrames FI Fl ℓ)
    (Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight hgood
      Fl hFl.2.1 ℓ hℓ) (ε := ν (lab ⁻¹' S) * (δ / 2 / 2)) (mul_ne_zero h0 hδ4)
  obtain ⟨c₂, U₁, hc₂, hb2⟩ := posFr_bounds (FI := FI) (Fl := Fl) hB hℓN hCL s
  obtain ⟨c₃, hc₃, hb3⟩ := coneMat_bound hιs hB D Wf
  have hbd : ∀ j, stageMeas ν lab S (VolBd (atl D Wf) Φ (min c₂ c₃) U₁ j)ᶜ ≤ δ / 2 := fun j => by
    set Bd : Set (unitAreaLocus A) := {ω | secAtJ I.G j ω ∉ Lc} ∪
      (fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) ⁻¹'
        (Sat11Com.LiftBd I.G (I.canonFrames FI Fl ℓ) CL)ᶜ with hBd
    have h1 : stageMeas ν lab S Bd ≤ δ / 2 := by
      refine (measure_union_le _ _).trans ((add_le_add (hloss1 j)
        (stage_share h0 _ (hloss2 j))).trans ?_)
      rw [ENNReal.add_halves]
    have h2 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Bd ∨ ω ∈ VolBd (atl D Wf) Φ (min c₂ c₃) U₁ j := by
      have h3 : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Bd ∨ ω ∈ VolBd (atl D Wf) Φ (min c₂ c₃) U₁ j := by
        filter_upwards [hgood, hfr] with ω a1 a3 hω
        by_cases hb : ω ∈ Bd
        · exact Or.inl hb
        rw [hBd, mem_union, not_or] at hb
        obtain ⟨b1, b2⟩ := hb
        have hx : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 a1
        obtain ⟨s1, -⟩ := stabFr_spec (I := I) (hSs _ hω)
        obtain ⟨e1, e2⟩ := hb2 _ hx (not_not.1 b1) (not_not.1 b2) _ s1
          (stabFr_mem (hSs _ hω))
        have e3 := hb3 _ (not_not.1 b1) (a3 hω j).1.2 _ (earlyPt_code (Wf := Wf) D (a3 hω j).1)
        exact Or.inr ⟨(min_le_left _ _).trans e1, e2, (min_le_right _ _).trans e3⟩
      have h4 := (ae_restrict_iff' (hlabm hSm)).2 h3
      exact Measure.ae_smul_measure h4 _
    refine (measure_mono_ae (h2.mono fun ω h hω => ?_)).trans h1
    exact h.resolve_right hω
  exact ⟨_, fun K hd => by
    obtain ⟨Bg, e1, e2, e3, -, e5⟩ := bridge_of_vol hg hκ x₀ hμ herg hsupp ν hheight hdich huniq O
      hνM hFl.1 hFl.2.1 hℓN (atl D Wf) hlabm hSm h0 hvol (lt_min hc₂ hc₃) hbd K hd
    exact ⟨Bg, e1, e2, e3, e5⟩⟩

set_option maxHeartbeats 800000 in
/-- **The bridge of Lemma 4.2 at the relative stage** (tex 3634–3655, 4760–4780): the planes
`Sat8Rel.stgPlane` (tex 2457–2482). Hypotheses: -/
theorem exists_goodBridge_stg (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hιs : Sat11Mix.SecIso I.G)
    (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl) {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2)
    (hp : 1 + s + ℓ ≤ I.G.V.dV - 1)
    (D : GeomAtlas.AtlasData I.G lab (Sat8Rel.stgPlane I7 GD FI Fl ν lab s ℓ)
      (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) (h0 : ν (lab ⁻¹' S) ≠ 0)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ Cr : ℝ, ∀ (K : DiscreteAssembly.DiscreteConstants) (hd : K.d = I.G.V.dV),
      ∃ Bg : GoodBridge (Top10.rateSetting hg hκ 𝔐 x₀ μ hμ herg hsupp ν hheight hdich huniq
          I FI O) (atl D Wf) hd (stageMeas ν lab S),
        Bg.kb = ℓ ∧ Bg.kr = ℓ ∧ Bg.Cr = Cr ∧ Bg.δK = δ := by
  have hm : ∀ j : ℕ, Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y := fun j =>
    measurable_aSL j
  have h1 := ae_all_iff.2 fun j => ae_of_ae_map (hm j).aemeasurable
    (Sat13Rel.ae_stgProj_point I7 GD FI ν hFl.1.1 hU hE Kc Γm Γp hRd hgap hFl.2.2 hνC (s := s) hℓ j)
  have h2 : ∀ᵐ ω ∂ν, ∀ j : ℕ, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j := ae_all_iff.2 fun j => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (PlaqueAtlasT.earlyPt_mem_ae (atl D Wf) ν hνM hνC j)] with ω h using not_not.1 h
  have hfr : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, ω ∈ goodAt I.G j ∧
      LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
      Submodule.span ℝ {(rows I.G j ω).1} ⊔ (I.relStab (lab ω) ⊔
        LinearMap.range (I.relPl FI Fl ℓ (secAtJ I.G j ω)).mulVecLin) := by
    filter_upwards [h1, h2,
      Sat10Inc.label_at_visit h₀ hE] with ω k1 k2 k3 hω j
    have hgd : ω ∈ goodAt I.G j :=
      ((atl D Wf).earlyPt_mem_iff j ω).1 (k2 j).2
    refine ⟨hgd, ?_⟩
    have hst : I.relStab (lab (SL2.aSL (-(j : ℝ)) • ω)) = I.relStab (lab ω) := by
      rw [k3 j, Sat10Inc.bwd, FlagFlow.relStab_map_aSL]
    have hpr : I.G.pr (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) = SL2.aSL (-(j : ℝ)) • ω :=
      I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hgd.1)
    have h4 := k1 j (by rw [hst]; exact hSs _ hω) _ hpr hgd.2
    have h5 := Sat13Rel.range_coneV_codeOf D Wf hgd.2
      (Sat8Rel.finrank_stgPlane I7 GD FI ν s ℓ hp _ _) (earlyPt_code (Wf := Wf) D hgd)
    rw [hpr, h4, hst] at h5
    have hcm : (atl D Wf).cmp (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ I.G.completeC :=
      (k2 j).2
    refine Eq.trans ?_ h5
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨WithLp.toLp 2 u, (labFrame_mulVec I.G (atl D Wf) hcm u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨WithLp.ofLp u, labFrame_mulVec I.G (atl D Wf) hcm (WithLp.ofLp u)⟩
  exact goodBridge_of_frames GD hg hκ x₀ hμ herg hsupp hU hsys hheight hdich huniq hlen O hιs h₀.1
    hνM hRd hgap hFl hℓ D Wf hSm hSs h0 hfr hδ

/-- a share for the compact loss of the bridge -/
lemma exists_share {εb : ℝ≥0∞} (h : 0 < εb) : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ 2 * δ < εb := by
  obtain ⟨δ, h1, h2⟩ := ENNReal.exists_pos_mul_lt (a := 2) (b := εb) ENNReal.ofNat_ne_top h.ne'
  exact ⟨δ, h1.ne', by rwa [mul_comm]⟩

end Stage

end Sat14Com
end RationalBilliards
