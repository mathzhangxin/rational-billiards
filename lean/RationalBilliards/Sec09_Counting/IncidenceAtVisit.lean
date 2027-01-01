/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec07_Lemmas78_713_714_716
import RationalBilliards.Sec09_Counting.DiscreteIncidence
import RationalBilliards.Sec10_Mixed.InitialCells

/-!
# Lemma 9.2 at one visit, without a record of the stage

* `mass_matrix_le`: the integration over the plaque labels (tex 3651–3674) at one visit and one
  matrix, from the disintegration of the law of the plaque data;
* `exists_mass_const`: the same for the plaque atlas of a stage; the constant depends on the compact
  sets of the terminal and of the earlier points and on the bound of the Jacobian only;
* `exists_growth_bad`: the exceptional sets of the lower bound (9.1) of the Jacobian.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat22

open Sat6Dens StageIncV3

/-- **The mass of the hits with one matrix** (tex 3651–3674): `R` is a set of sources at one visit
with one transport matrix, `pl` their plaque data, `F a` the transport on the plane of the plaque
`a`. -/
theorem mass_matrix_le {Ω 𝒜 : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜] {p d : ℕ} (m : Measure Ω) {R : Set Ω}
    (hR : MeasurableSet R) {pl : Ω → 𝒜 × (Fin p → ℝ)} (hpl : Measurable pl) (hinj : InjOn pl R)
    (F : 𝒜 → (Ep p →ₗ[ℝ] Vd d)) (hF : ∀ ω ∈ R, Function.Injective (F (pl ω).1)) {C₁ Λ B : ℝ}
    (j : ℕ) (hJac : ∀ ω ∈ R, Real.exp (Λ * j) ≤ C₁ * secJac (F (pl ω).1))
    (hterm : ∀ ω ∈ R, ‖(Real.exp (-(j : ℝ)))⁻¹ • F (pl ω).1 (cone1 (pl ω).2)‖ ≤ B)
    {L : Measure 𝒜} (hL : L univ ≤ 1) {c₀ : ℝ≥0∞} (hlaw : (m.restrict R).map pl ≤ c₀ • L.prod volume) :
    m R ≤ c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) B) *
      ENNReal.ofReal (C₁ * Real.exp (-((((p + 1 : ℕ) : ℝ) + Λ) * j))) := by
  have hLf : IsFiniteMeasure L := ⟨hL.trans_lt ENNReal.one_lt_top⟩
  set E := pl '' R with hE
  have hEm : MeasurableSet E := hR.image_of_measurable_injOn hpl hinj
  have h1 : m R ≤ (m.restrict R).map pl E := by
    rw [Measure.map_apply hpl hEm, Measure.restrict_apply (hpl hEm)]
    exact measure_mono fun ω hω => ⟨mem_image_of_mem _ hω, hω⟩
  set V := volume (closedBall (0 : Ep p) B) with hV
  set b := ENNReal.ofReal (C₁ * Real.exp (-((((p + 1 : ℕ) : ℝ) + Λ) * j))) with hb
  have hpt : ∀ a, (volume : Measure (Fin p → ℝ)) (Prod.mk a ⁻¹' E) ≤
      ((p + 1 : ℕ) : ℝ≥0∞) * (V * b) := by
    intro a
    rcases (Prod.mk a ⁻¹' E).eq_empty_or_nonempty with h0 | ⟨z₀, ω₀, hω₀, he₀⟩
    · rw [h0, measure_empty]; exact zero_le
    refine (volume_le_sectionMeasure (measurable_prodMk_left hEm)).trans ?_
    refine mul_le_mul_right ?_ _
    have ha₀ : (pl ω₀).1 = a := by rw [he₀]
    have hFa : Function.Injective (F a) := ha₀ ▸ hF ω₀ hω₀
    have hpos := secJac_pos (F a)
    have h2 := section_hits_le (volume : Measure (Ep p)) (volume : Measure (Ep p)) (secMap (F a))
      (κ := ENNReal.ofReal (secJac (F a))⁻¹) (map_secMap (F a)) (lsec p)
      (Real.exp (-(j : ℝ)) • (lsec p).comp ((secMap (F a)).symm : Ep p →L[ℝ] Ep p))
      (Real.exp_pos (-(j : ℝ))) (fun x => by
        change Real.exp (-(j : ℝ)) • lsec p ((secMap (F a)).symm (secMap (F a) x)) = _
        rw [ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul])
      (Sec := SecE p) measurableSet_SecE (fun _ h => h) 1
      (U := closedBall (0 : Ep p) B) isClosed_closedBall.measurableSet
      (H := SecE p ∩ tailE ⁻¹' (Prod.mk a ⁻¹' E)) (by
        rintro e ⟨hs, ω, hω, he⟩
        refine ⟨hs, ?_⟩
        have hc : cone1 (pl ω).2 = e := by rw [he]; exact cone1_tailE hs
        have ha : (pl ω).1 = a := by rw [he]
        have h := hterm ω hω
        rw [ha, hc, norm_smul] at h
        rw [mem_ofPred_eq, mem_closedBall, dist_zero_right, norm_smul, norm_secMap hFa]
        exact h)
    rw [one_smul, Measure.restrict_eq_self _ inter_subset_left, one_mul] at h2
    refine h2.trans ?_
    have h3 : ENNReal.ofReal (secJac (F a))⁻¹ ≤ ENNReal.ofReal (C₁ * Real.exp (-(Λ * j))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h := hJac ω₀ hω₀
      rw [ha₀] at h
      rw [inv_le_iff_one_le_mul₀ hpos]
      calc (1 : ℝ) = Real.exp (-(Λ * j)) * Real.exp (Λ * j) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp (-(Λ * j)) * (C₁ * secJac (F a)) := by gcongr
        _ = C₁ * Real.exp (-(Λ * j)) * secJac (F a) := by ring
    have h4 : ENNReal.ofReal (Real.exp (-(j : ℝ)) ^ Module.finrank ℝ (Ep p)) =
        ENNReal.ofReal (Real.exp (-(((p + 1 : ℕ) : ℝ) * j))) := by
      rw [← Real.exp_natCast_mul, finrank_euclideanSpace_fin]
      congr 2; ring
    calc _ ≤ ENNReal.ofReal (C₁ * Real.exp (-(Λ * j))) *
          ENNReal.ofReal (Real.exp (-(((p + 1 : ℕ) : ℝ) * j))) * V := by
          rw [h4]
          gcongr
          exact sectionMeasure_closedBall_le _ _
      _ = V * b := by
          rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_comm, hb, mul_assoc C₁, ← Real.exp_add]
          congr 4
          ring
  calc m R ≤ (c₀ • L.prod volume) E := h1.trans (hlaw E)
    _ = c₀ * ∫⁻ a, volume (Prod.mk a ⁻¹' E) ∂L := by
        rw [smul_apply, smul_eq_mul, Measure.prod_apply hEm]
    _ ≤ c₀ * ∫⁻ _a, ((p + 1 : ℕ) : ℝ≥0∞) * (V * b) ∂L := by gcongr; exact hpt _
    _ ≤ c₀ * (((p + 1 : ℕ) : ℝ≥0∞) * (V * b) * 1) := by rw [lintegral_const]; gcongr
    _ = _ := by ring

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  Sat10Inc StageGoodBlocks StratumDisc2 GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) the sources of the visit `j` whose terminal point lies in `C₀`, whose earlier point lies in
`C` and in a complete component, whose transport on the plane of the plaque has volume factor at
least `C₁⁻¹ e^{Λ j}`, and whose transport matrix is `T` -/
def matSet (At : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (C C₀ : Set (unitAreaLocus A)) (C₁ Λ : ℝ) (j : ℕ) (T : FlatT I.G) : Set (unitAreaLocus A) :=
  {ω | ω ∈ C₀ ∧ SL2.aSL (-(j : ℝ)) • ω ∈ C ∧ ω ∈ goodAt I.G j ∧
    Real.exp (Λ * j) ≤ C₁ * retJac I.G (atl At Wf) j ω ∧ flatOf I.G (γret I.G j ω)⁻¹ = T}

lemma measurableSet_matSet (At : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {C C₀ : Set (unitAreaLocus A)}
    (hC : MeasurableSet C) (hC₀ : MeasurableSet C₀) (C₁ Λ : ℝ) (j : ℕ) (T : FlatT I.G) :
    MeasurableSet (matSet At Wf C C₀ C₁ Λ j T) := by
  have ht : Measurable fun ω : unitAreaLocus A => flatOf I.G (γret I.G j ω)⁻¹ :=
    measurable_flat_deck I.G _ _ fun γ => flatOf I.G γ⁻¹
  exact hC₀.inter ((measurable_aSL j hC).inter ((measurableSet_goodAt I.G j).inter
    ((measurableSet_le measurable_const ((measurable_retJac I.G _ j).const_mul C₁)).inter
      (ht (measurableSet_singleton T)))))

/-- **The incidence bound at every label and every visit, for the atlas of a stage** (tex
3651–3674): the constant depends on the two compact sets and on `C₁`, `Λ` only -/
theorem exists_mass_const (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : SecIotaBdd I.G)
    (At : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {C C₀ : Set (unitAreaLocus A)} (hC : IsCompact C) (hC₀ : IsCompact C₀) (hg : C₀ ⊆ I.G.good)
    (C₁ Λ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (η : Measure (unitAreaLocus A)) (j : ℕ),
      LabFacts I lab Wst p (bwd j η) → ∀ T : FlatT I.G, η (matSet At Wf C C₀ C₁ Λ j T) ≤
        ENNReal.ofReal (K * Real.exp (-((((p + 1 : ℕ) : ℝ) + Λ) * j))) := by
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  obtain ⟨B, N, c, hB, hc0, hct, hN, hbig⟩ := exists_const I7 GD hι At Wf hC
  obtain ⟨R, hR0, hR⟩ := exists_termBound GD hC₀
  set c₀ : ℝ≥0∞ := (N + 1 : ℕ) / c with hc₀
  have hc₀t : c₀ ≠ ∞ := (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) hc0).ne
  set c₂ := c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) R) with hc₂
  have hc₂t : c₂ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hc₀t
    (ENNReal.natCast_ne_top _)) measure_closedBall_lt_top.ne
  refine ⟨c₂.toReal * max C₁ 0, mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _),
    fun η j hη T => ?_⟩
  set Rt := matSet At Wf C C₀ C₁ Λ j T with hRt
  have hRm : MeasurableSet Rt := measurableSet_matSet At Wf hC.isClosed.measurableSet
    hC₀.isClosed.measurableSet C₁ Λ j T
  have hhit : ∀ ω ∈ Rt, PlaqueAtlasT.earlyPt (atl At Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl At Wf) j := fun ω hω =>
    (PlaqueAtlasT.earlyPt_mem_iff _ j ω).2 (((atl At Wf).earlyPt_mem_iff j ω).2 hω.2.2.1)
  obtain ⟨L, hL, hle⟩ := exists_outerLaw_one I7 At Wf j hη hB hN hc0 hct hRm hhit
    (fun ω hω => hbig j ω (hhit ω hω) hω.2.1)
  have h := mass_matrix_le η hRm (PlaqueAtlasT.measurable_earlyPt (atl At Wf) j)
    ((Sat6Dens.injOn_earlyPt (atl At Wf) j).mono fun ω hω => hhit ω hω)
    (fun a => Fstr I.G (atl At Wf) a T) (fun ω hω => Fstr_injective I.G _ (hhit ω hω).2 _)
    (C₁ := C₁) (Λ := Λ) (B := R) j (fun ω hω => by
      have h1 := hω.2.2.2.1
      rwa [retJac, hω.2.2.2.2] at h1) (fun ω hω => by
      have h1 := hterm_of_bound (atl At Wf) hR j (hg hω.1) hω.1 (hhit ω hω)
      rwa [hω.2.2.2.2] at h1) hL hle
  refine h.trans ?_
  rw [mul_assoc c₂.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc₂t]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) c₂
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- **the exceptional sets of the growth of the Jacobian** (tex 3634–3655, by Lemma 4.2): from the
bridge of Lemma 4.2 on the labels in `S`; the loss is as small as one likes at all late visits -/
theorem exists_growth_bad [𝔐.CoverFacts] {FI : FlatInputs I.G} (Rs : RateSetting I FI)
    (At : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
    {S : Set (Measure (unitAreaLocus A))} {ℓ : ℕ}
    (hBr : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ Cr : ℝ, ∀ (K : DiscreteAssembly.DiscreteConstants)
      (hd : K.d = I.G.V.dV), ∃ Bg : GoodBridge Rs (atl At Wf) hd (stageMeas ν lab S),
        Bg.kb = ℓ ∧ Bg.kr = ℓ ∧ Bg.Cr = Cr ∧ Bg.δK = δ) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) :
    ∃ (C₁ : ℝ) (j₀ : ℕ), ∀ j ≥ j₀, ν (lab ⁻¹' S ∩ {ω | ω ∈ goodAt I.G j ∧
      C₁ * retJac I.G (atl At Wf) j ω < Real.exp ((I.Λ ℓ - ε) * j)}) ≤ δ := by
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
  obtain ⟨Cr, hCr⟩ := hBr _ hδ2
  obtain ⟨Bg, -, e2, -, e4⟩ := hCr (Sat13Mix.dumK I.G.V.dV) rfl
  obtain ⟨C, c, hc, hb⟩ := Bg.ret_bad_le hε
  have ht := (StageGoodBlocks.tendsto_mul_ofReal_exp Bg.hCz (C := C) hc).eventually
    (gt_mem_nhds (pos_iff_ne_zero.2 hδ2))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ht
  refine ⟨Real.exp Bg.Cr, j₀, fun j hj => ?_⟩
  set E : Set (unitAreaLocus A) := {ω | ω ∈ goodAt I.G j ∧
      Real.exp Bg.Cr * retJac I.G (atl At Wf) j ω < Real.exp ((I.Λ ℓ - ε) * j)} with hE
  have hEm : MeasurableSet E := (measurableSet_goodAt I.G j).inter
    (measurableSet_lt ((measurable_retJac I.G _ j).const_mul _) measurable_const)
  have h1 : ν (lab ⁻¹' S ∩ E) ≤ stageMeas ν lab S E := by
    rw [stageMeas, smul_apply, smul_eq_mul, Measure.restrict_apply hEm, inter_comm]
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_inv]
    exact prob_le_one
  refine h1.trans ((measure_mono fun ω hω => ?_).trans ((hb j).trans ?_))
  · refine ⟨?_, ?_⟩
    · exact (PlaqueAtlasT.earlyPt_mem_iff _ j ω).2 (((atl At Wf).earlyPt_mem_iff j ω).2 hω.1)
    · rw [e2]; exact hω.2
  · rw [e4]
    exact (add_le_add_right (hj₀ j hj).le _).trans (ENNReal.add_halves δ).le

/-- (D) the sources of the visit `j` with terminal point in `C₀`, earlier point in `C` and in a
complete component, outside the exceptional set `Bad j`, and with transport matrix `T` -/
def retSet (I : StratumInputs 𝔐 μ) (C C₀ : Set (unitAreaLocus A)) (Bad : ℕ → Set (unitAreaLocus A))
    (j : ℕ) (T : FlatT I.G) : Set (unitAreaLocus A) :=
  {ω | ω ∈ C₀ ∧ SL2.aSL (-(j : ℝ)) • ω ∈ C ∧ ω ∈ goodAt I.G j ∧ ω ∉ Bad j ∧
    flatOf I.G (γret I.G j ω)⁻¹ = T}

/-- **Lemma 9.2 for the atlas of one stage** (tex 3624–3674) -/
theorem exists_stage_const [𝔐.CoverFacts] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hι : SecIotaBdd I.G) {FI : FlatInputs I.G} (Rs : RateSetting I FI)
    (At : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν] (hlab : Measurable lab)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))) {ℓ : ℕ}
    (hBr : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ Cr : ℝ, ∀ (K : DiscreteAssembly.DiscreteConstants)
      (hd : K.d = I.G.V.dV), ∃ Bg : GoodBridge Rs (atl At Wf) hd (stageMeas ν lab S),
        Bg.kb = ℓ ∧ Bg.kr = ℓ ∧ Bg.Cr = Cr ∧ Bg.δK = δ) {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) {C C₀ : Set (unitAreaLocus A)} (hC : IsCompact C) (hC₀ : IsCompact C₀)
    (hg : C₀ ⊆ I.G.good) :
    ∃ Bad : ℕ → Set (unitAreaLocus A), (∀ j, MeasurableSet (Bad j)) ∧ (∀ j, ν (Bad j) ≤ δ) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ (j : ℕ) (T : FlatT I.G),
        lab ζ (retSet I C C₀ Bad j T) ≤
          ENNReal.ofReal (K * Real.exp (-((((p + 1 : ℕ) : ℝ) + I.Λ ℓ - ε) * j))) := by
  obtain ⟨C₁, j₀, hj₀⟩ := exists_growth_bad Rs At Wf (ν := ν) (S := S) hBr hε hδ
  obtain ⟨K, hK0, hK⟩ := exists_mass_const I7 GD hι At Wf hC hC₀ hg C₁ (I.Λ ℓ - ε)
  set r : ℝ := ((p + 1 : ℕ) : ℝ) + I.Λ ℓ - ε with hr
  have hr' : ((p + 1 : ℕ) : ℝ) + (I.Λ ℓ - ε) = r := by rw [hr]; ring
  set E : ℕ → Set (unitAreaLocus A) := fun j => {ω | ω ∈ goodAt I.G j ∧
      C₁ * retJac I.G (atl At Wf) j ω < Real.exp ((I.Λ ℓ - ε) * j)} with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j => (measurableSet_goodAt I.G j).inter
    (measurableSet_lt ((measurable_retJac I.G _ j).const_mul _) measurable_const)
  classical
  refine ⟨fun j => if j₀ ≤ j then lab ⁻¹' S ∩ E j else ∅, fun j => ?_, fun j => ?_,
    K + Real.exp (|r| * j₀), by positivity, ?_⟩
  · beta_reduce
    split_ifs
    · exact (hlab hSm).inter (hEm j)
    · exact MeasurableSet.empty
  · beta_reduce
    split_ifs with h
    · exact hj₀ j h
    · rw [measure_empty]; exact zero_le
  filter_upwards [hfacts] with ζ hf hζ j T
  have hP : IsProbabilityMeasure (lab ζ) := by
    have h0 := (hf hζ 0).1
    refine ⟨?_⟩
    have h1 := h0.measure_univ
    rwa [bwd, Measure.map_apply (measurable_aSL 0) MeasurableSet.univ, preimage_univ] at h1
  by_cases hj : j₀ ≤ j
  · have h1 := hK (lab ζ) j (hf hζ j) T
    rw [hr'] at h1
    refine le_trans (measure_mono_ae ?_) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · have h2 : ∀ᵐ x ∂(lab ζ), lab x = lab ζ := by
        have h3 := ae_of_ae_map (measurable_aSL 0).aemeasurable (hf hζ 0).2.1
        have e : bwd 0 (lab ζ) = lab ζ := by
          rw [bwd]; simp [SL2.aSL_zero, Measure.map_id']
        filter_upwards [h3] with x hx
        rw [e] at hx
        simpa [SL2.aSL_zero] using hx
      filter_upwards [h2] with x hx hxR
      obtain ⟨a1, a2, a3, a4, a5⟩ := hxR
      refine ⟨a1, a2, a3, ?_, a5⟩
      by_contra hno
      refine a4 ?_
      show x ∈ if j₀ ≤ j then lab ⁻¹' S ∩ E j else ∅
      rw [ite_eq_left hj]
      exact ⟨by rw [mem_preimage, hx]; exact hζ, a3, not_le.1 hno⟩
    · gcongr
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ Real.exp (|r| * j₀) * Real.exp (-(r * j)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h2 : r * j ≤ |r| * j₀ := (mul_le_mul_of_nonneg_right (le_abs_self r)
        (Nat.cast_nonneg j)).trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (not_le.1 hj).le) (abs_nonneg r))
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact le_add_of_nonneg_left hK0

end Sat22
end RationalBilliards
