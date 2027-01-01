/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec04_Walks.FrameDensity
import RationalBilliards.Sec11_Relative.WalkBasePoint
import RationalBilliards.Sec11_Relative.LowerSetMeasurable
import RationalBilliards.Sec11_Relative.LateErrors
import RationalBilliards.Sec11_Relative.RelativeProjection

/-!
# Lemma 11.5 at a visit, from Lemma 11.4

The volume of a measurable family of `(n+r)`-planes over an earlier law grows at the rate `Λ - ε`
(Lemma 11.4 for frames), and the constants of the visit exist (`nonempty_visC`); `visitOf` puts
them in the form in which Lemma 11.5 is proved. Paper: tex 4645–4960.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Rel

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat RelFlat.RelBundle RelCocyclePin CocyclePinS RelPins
  Pencils115

section Point

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ## 1. The point of the walk space with a given plane -/

/-- the frame of the first `k` coordinate vectors -/
def stdFr (n k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

lemma gramDet_stdFr {n k : ℕ} (hk : k ≤ n) : 0 < gramDet (stdFr n k) := by
  refine (gramDet_pos_iff _).2 fun w w' hw => funext fun j => ?_
  have h : ∀ w : Fin k → ℝ, (stdFr n k *ᵥ w) (Fin.castLE hk j) = w j := fun w => by
    simp only [stdFr, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.val_castLE]
    rw [Finset.sum_eq_single j (fun j' _ hj => by
      rw [ite_eq_right (fun h => hj (Fin.ext h.symm)), zero_mul]) (by simp), ite_eq_left rfl,
      one_mul]
  rw [← h w, ← h w', hw]

open Classical in
/-- a frame, replaced by the standard one if its columns are dependent -/
noncomputable def goodFr {n k : ℕ} (F : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  if 0 < gramDet F then F else stdFr n k

lemma gramDet_goodFr {n k : ℕ} (hk : k ≤ n) (F : Matrix (Fin n) (Fin k) ℝ) :
    0 < gramDet (goodFr F) := by
  unfold goodFr
  split_ifs with h
  · exact h
  · exact gramDet_stdFr hk

lemma measurable_goodFr {n k : ℕ} : Measurable (goodFr (n := n) (k := k)) := by
  classical
  exact Measurable.ite (measurableSet_lt measurable_const continuous_gramDet.measurable)
    measurable_id measurable_const

variable (G : Cover (g := g) (κ := κ) μ)

lemma gramDet_Psi_mul {k : ℕ} (q : G.Mt) {F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ}
    (hF : 0 < gramDet F) : 0 < gramDet (Psi G q * F) := by
  refine (gramDet_pos_iff _).2 fun u w huw => (gramDet_pos_iff F).1 hF ?_
  refine psiL_injective G q ?_
  rw [← Psi_mulVec, ← Psi_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact huw

variable {k : ℕ} (hk : k ≤ G.V.N - 2 + G.V.r)

/-- **the marked point over `x` with the plane spanned by the frame `F`** in the coordinates of
the relative cocycle: the fundamental lift of `x` and the projection onto `Ψ F` -/
noncomputable def ptOf (x : unitAreaLocus A) (F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ) :
    G.Mt × GrV G k :=
  (G.sec x, ⟨projOf (Psi G (G.sec x) * goodFr F),
    projOf_mem (gramDet_Psi_mul G _ (gramDet_goodFr hk F))⟩)

lemma planeInBR_ptOf (x : unitAreaLocus A) (F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ) :
    planeInBR G (ptOf G hk x F) := by
  intro v
  rw [← mem_range_psiL]
  have h : projOf (Psi G (G.sec x) * goodFr F) *ᵥ v ∈
      LinearMap.range (projOf (Psi G (G.sec x) * goodFr F)).mulVecLin := ⟨v, rfl⟩
  rw [range_projOf (gramDet_Psi_mul G _ (gramDet_goodFr hk F))] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨goodFr F *ᵥ u, ?_⟩
  rw [← Psi_mulVec, Matrix.mulVec_mulVec]
  exact hu

lemma readR_ptOf {x : unitAreaLocus A} (hx : x ∈ G.good)
    {F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ} (hF : 0 < gramDet F) :
    colSpan F = readR G (ptOf G hk x F) := by
  have hpr : G.pr (G.sec x) = x := G.pr_sec x hx.2
  have hx' : G.pr (ptOf G hk x F).1 ∈ G.good := by
    change G.pr (G.sec x) ∈ G.good; rw [hpr]; exact hx
  have hdk : dk G (G.sec x) = 1 := by
    refine deck_unique G (p := G.sec x) ?_
    have h1 := dk_spec G (p := G.sec x) hx'
    rw [h1, one_smul, hpr]
  rw [readR_good G hx']
  have hg : goodFr F = F := by simp only [goodFr, hF, ↓reduceIte]
  have e : (dk G (ptOf G hk x F).1 • (ptOf G hk x F).2).1 = projOf (Psi G (G.sec x) * F) := by
    change (dk G (G.sec x) • (ptOf G hk x F).2).1 = _
    rw [hdk, one_smul]
    simp only [ptOf, hg]
  rw [e, range_projOf (gramDet_Psi_mul G _ hF)]
  change colSpan F = Submodule.comap (psiL G (G.sec (G.pr (G.sec x)))) _
  rw [hpr, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hPsi : (Psi G (G.sec x)).mulVecLin = psiL G (G.sec x) :=
    LinearMap.ext fun w => Psi_mulVec G _ w
  rw [hPsi, Submodule.comap_map_eq_of_injective (psiL_injective G _), range_mulVecLin_eq_colSpan]

/-- the point of the walk space of Lemma 11.4 over `x` with the plane spanned by `F` -/
noncomputable def wkOf (I : FlatInputs G) (x : unitAreaLocus A)
    (F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ) : Wk I k :=
  ⟨RelBundle.mk I k (ptOf G hk x F), ⟨_, planeInBR_ptOf G hk x F, rfl⟩⟩

lemma measurable_wkOf (I : FlatInputs G) :
    Measurable fun q : unitAreaLocus A × Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ =>
      wkOf G hk I q.1 q.2 := by
  refine Measurable.subtype_mk ?_
  refine (continuous_mk I k).measurable.comp ?_
  have h1 : Measurable fun q : unitAreaLocus A × Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ =>
      G.sec q.1 := G.sec_meas.comp measurable_fst
  refine h1.prodMk (Measurable.subtype_mk ?_)
  exact measurable_projOf (measurable_matrix_mul ((Sat6.measurable_Psi G).comp h1)
    (measurable_goodFr.comp measurable_snd))

end Point

section Volume

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-! ## 2. Lower volume growth of planes, from Lemma 11.4 -/

/-- the law `ρ_J` moved by `a_R u_s`, `R ≤ J`, is `ρ_{J-R}` (`ρ` is `U`-invariant) -/
theorem map_aSL_uSL_back {ρ : Measure (unitAreaLocus A)}
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) {R J : ℕ} (hR : R ≤ J) (s : ℝ) :
    ((ρ.map fun x => SL2.aSL (-(J : ℝ)) • x).map
      fun x => (SL2.aSL (R : ℝ) * SL2.uSL s) • x) =
      ρ.map fun x => SL2.aSL (-((J - R : ℕ) : ℝ)) • x := by
  have hm : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  rw [Measure.map_map (hm _) (hm _)]
  have e : ((fun x : unitAreaLocus A => (SL2.aSL (R : ℝ) * SL2.uSL s) • x) ∘
      fun x => SL2.aSL (-(J : ℝ)) • x) = (fun x => SL2.aSL (-((J - R : ℕ) : ℝ)) • x) ∘
        fun x => SL2.uSL (Real.exp (-2 * -(J : ℝ)) * s) • x := by
    funext x
    simp only [Function.comp_apply, smul_smul]
    rw [mul_assoc, rb_uSL_mul_aSL, ← mul_assoc, rb_aSL_mul_aSL]
    congr 3
    rw [Nat.cast_sub hR]; ring
  rw [e, ← Measure.map_map (hm _) (hm _), hU]

/-- **(the systole moment (2.2) with the comparison of the star norm, Lemma 4.2)**: the constant
`C_Z` of the star norm of the walk is at most a power of the inverse systole, whose moments are
bounded along the backward laws `ρ_M = (a_{-M})_* ρ` (tex 4662-4668, 4676-4690).  A premise of
`hgeomRel`, proved at the top. -/
def CzMom (RW : RelWalk G) (ρ : Measure (unitAreaLocus A)) : Prop :=
  ∃ (ℓ : unitAreaLocus A → ℝ) (C₀ q p : ℝ) (Mm : ℝ≥0∞), Measurable ℓ ∧ 0 < C₀ ∧ 0 < q ∧ 0 < p ∧
    Mm ≠ ⊤ ∧ (∀ x, RW.SI.Cz x ≤ C₀ * Real.exp (q * ℓ x)) ∧
    ∀ M : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓ x))
      ∂(ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ Mm

/-- `d₀ = n + r` is at most `dim 𝓑` -/
lemma d0_le (G : Cover (g := g) (κ := κ) μ) :
    (G.V.N - 2) / 2 + G.V.r ≤ G.V.N - 2 + G.V.r :=
  Nat.add_le_add_right (Nat.div_le_self _ _) _

/-- the `J`-volume ratio at the walk point is the Gram ratio of the cocycle -/
lemma jB_wkOf {k : ℕ} (hk : k ≤ G.V.N - 2 + G.V.r) (I : FlatInputs G) (h : SL(2, ℝ))
    {x : unitAreaLocus A} (hx : x ∈ G.good) {F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ}
    (hF : 0 < gramDet F) :
    jB I h (wkOf G hk I x F).1 ^ 2 * gramDet F = gramDet (G.relCocycle.M h x * F) := by
  have hpr : G.pr (ptOf G hk x F).1 = x := G.pr_sec x hx.2
  have h1 := hlinkJ_of_read (w := ptOf G hk x F) (planeInBR_ptOf G hk x F) (by rw [hpr]; exact hx) h
    hF (readR_ptOf G hk hx hF)
  rw [hpr] at h1
  exact h1

/-- the base point of the walk point -/
lemma projW_wkOf {k : ℕ} (hk : k ≤ G.V.N - 2 + G.V.r) (I : FlatInputs G)
    {x : unitAreaLocus A} (hx : x ∈ G.good) (F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin k) ℝ) :
    projW I k (wkOf G hk I x F) = x := G.pr_sec x hx.2

/-- the star increment is at most the `J`-volume growth plus the logarithm of `C_Z` -/
lemma c_le_log_jB (RW : RelWalk G) (h : SL(2, ℝ)) (z : RW.Z) :
    RW.Gw.c h z ≤ Real.log (jB RW.FI h z.1) + Real.log (RW.SI.Cz (h • projW RW.FI _ z)) := by
  have h1 : RW.Gw.c h z = c RW.SI h z.1 := rfl
  rw [h1, c_eq_log]
  have h2 := Real.log_nonneg (one_le_ratB RW.SI 1 z.1)
  have h3 := Real.log_le_log (lt_of_lt_of_le one_pos (one_le_ratB RW.SI h z.1))
    (ratB_le RW.SI h z.1)
  rw [proj_smul] at h3
  change _ ≤ _ + Real.log (RW.SI.Cz (h • proj RW.FI _ z.1))
  linarith

lemma Cz_pos (RW : RelWalk G) (h : SL(2, ℝ)) (z : RW.Z) :
    0 < RW.SI.Cz (h • projW RW.FI _ z) := by
  have h1 := (one_le_ratB RW.SI h z.1).trans (ratB_le RW.SI h z.1)
  rw [proj_smul] at h1
  exact lt_of_lt_of_le one_pos h1

/-- frames of `d₀`-planes of `𝓑` -/
abbrev Fr0 (G : Cover (g := g) (κ := κ) μ) :=
  Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin ((G.V.N - 2) / 2 + G.V.r)) ℝ

/-- Lemma 11.4 pulled back to a family of frames -/
lemma l114_pull (RW : RelWalk G) (BL : BaseLaw RW) {Λ ε C₁ c₁ : ℝ}
    (h114 : ∀ (N : ℕ) (ν : Measure RW.Z), IsProbabilityMeasure ν →
      RW.Gw.toWalkSetup.Admissible RW.Cb N ν →
      (unifShear.prod ν).real {p : ℝ × RW.Z | ε * N <
        |RW.Gw.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤ C₁ * Real.exp (-c₁ * N))
    {N J : ℕ} (hNJ : N ≤ J) {Y : Type} [MeasurableSpace Y] (νY : Measure Y)
    [IsProbabilityMeasure νY] {x : Y → unitAreaLocus A} (hx : Measurable x)
    (hxg : ∀ y, x y ∈ G.good)
    (hlaw : νY.map x = (BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x))
    {F : Y → Fr0 G} (hF : Measurable F) :
    (unifShear.prod νY) {q : ℝ × Y | ε * N < |RW.Gw.c (SL2.aSL N * SL2.uSL q.1)
      (wkOf G (d0_le G) RW.FI (x q.2) (F q.2)) - N * Λ|} ≤
        ENNReal.ofReal (max C₁ 0 * Real.exp (-c₁ * N)) := by
  have hΦm : Measurable fun y => wkOf G (d0_le G) RW.FI (x y) (F y) :=
    (measurable_wkOf G (d0_le G) RW.FI).comp (hx.prodMk hF)
  have hprob : IsProbabilityMeasure (νY.map fun y => wkOf G (d0_le G) RW.FI (x y) (F y)) :=
    ⟨by rw [Measure.map_apply hΦm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hbase : (νY.map fun y => wkOf G (d0_le G) RW.FI (x y) (F y)).map (projW RW.FI _) =
      BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x := by
    rw [Measure.map_map (continuous_projW RW.FI _).measurable hΦm, ← hlaw]
    congr 1
    funext y
    exact projW_wkOf (d0_le G) RW.FI (hxg y) (F y)
  have hadm := admissible_of_base RW BL.ρ BL.hU BL.hH _ hNJ hbase
  have hA := h114 N _ hprob hadm
  have hΨ : Measurable fun q : ℝ × Y =>
      ((q.1, wkOf G (d0_le G) RW.FI (x q.2) (F q.2)) : ℝ × RW.Z) :=
    measurable_fst.prodMk (hΦm.comp measurable_snd)
  have hmap : (unifShear.prod νY).map
      (fun q : ℝ × Y => (q.1, wkOf G (d0_le G) RW.FI (x q.2) (F q.2))) =
      unifShear.prod (νY.map fun y => wkOf G (d0_le G) RW.FI (x y) (F y)) := by
    have h := Measure.map_prod_map unifShear νY (f := id) measurable_id hΦm
    rw [Measure.map_id] at h
    exact h.symm
  have h1 : (unifShear.prod νY) {q : ℝ × Y | ε * N < |RW.Gw.c (SL2.aSL N * SL2.uSL q.1)
      (wkOf G (d0_le G) RW.FI (x q.2) (F q.2)) - N * Λ|} ≤
      (unifShear.prod (νY.map fun y => wkOf G (d0_le G) RW.FI (x y) (F y)))
        {p : ℝ × RW.Z | ε * N < |RW.Gw.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} := by
    rw [← hmap]
    have h := Measure.le_map_apply (μ := unifShear.prod νY) hΨ.aemeasurable
      {p : ℝ × RW.Z | ε * N < |RW.Gw.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|}
    exact h
  refine h1.trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal (hA.trans ?_)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- the action of `a_R u_s` is jointly measurable in `(s, x)` -/
lemma measurable_au (R : ℝ) :
    Measurable fun q : ℝ × unitAreaLocus A => (SL2.aSL R * SL2.uSL q.1) • q.2 := by
  have h0 : Continuous fun q : ℝ × unitAreaLocus A => SL2.uSL q.1 • q.2 :=
    (SL2.continuous_uSL.comp continuous_fst).smul continuous_snd
  have h : Continuous fun q : ℝ × unitAreaLocus A => SL2.aSL R • SL2.uSL q.1 • q.2 :=
    (continuous_const_smul (SL2.aSL R)).comp h0
  simp only [smul_smul] at h
  exact h.measurable

/-- Markov's inequality for the systole moment at the end point of a walk of length `N ≤ J` -/
lemma mom_tail {ρ : Measure (unitAreaLocus A)}
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) {ℓ : unitAreaLocus A → ℝ} {p : ℝ}
    {Mm : ℝ≥0∞} (hℓ : Measurable ℓ) (hp : 0 < p) (hMm : Mm ≠ ⊤)
    (hmom : ∀ M : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓ x))
      ∂(ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ Mm)
    {N J : ℕ} (hNJ : N ≤ J) {Y : Type} [MeasurableSpace Y] (νY : Measure Y)
    [IsProbabilityMeasure νY] {x : Y → unitAreaLocus A} (hx : Measurable x)
    (hlaw : νY.map x = (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)) {S : Type} [MeasurableSpace S]
    (σ : Measure S) [IsProbabilityMeasure σ] {sh : S → ℝ} (hsh : Measurable sh) (a : ℝ) :
    (σ.prod νY) {r : S × Y | a < ℓ ((SL2.aSL N * SL2.uSL (sh r.1)) • x r.2)} ≤
      ENNReal.ofReal (Mm.toReal * Real.exp (-(p * a))) := by
  have hpr : Measurable fun r : S × Y => (sh r.1, x r.2) :=
    (hsh.comp measurable_fst).prodMk (hx.comp measurable_snd)
  have hact : Measurable fun r : S × Y => (SL2.aSL (N : ℝ) * SL2.uSL (sh r.1)) • x r.2 := by
    have h := (measurable_au (g := g) (κ := κ) (A := A) (N : ℝ)).comp hpr
    simp only [Function.comp_def] at h
    exact h
  have hf : Measurable fun r : S × Y =>
      ENNReal.ofReal (Real.exp (p * ℓ ((SL2.aSL N * SL2.uSL (sh r.1)) • x r.2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hℓ.comp hact).const_mul p))
  have hm : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  have hg : Measurable fun x : unitAreaLocus A => ENNReal.ofReal (Real.exp (p * ℓ x)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hℓ.const_mul p))
  have hint : ∫⁻ r, ENNReal.ofReal (Real.exp (p * ℓ ((SL2.aSL N * SL2.uSL (sh r.1)) • x r.2)))
      ∂(σ.prod νY) ≤ Mm := by
    rw [lintegral_prod _ hf.aemeasurable]
    calc _ ≤ ∫⁻ _s : S, Mm ∂σ := by
          refine lintegral_mono fun s => ?_
          have e1 : ∫⁻ y, ENNReal.ofReal (Real.exp
              (p * ℓ ((SL2.aSL N * SL2.uSL (sh s)) • x y))) ∂νY =
              ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓ x))
                ∂((νY.map x).map fun x => (SL2.aSL (N : ℝ) * SL2.uSL (sh s)) • x) := by
            rw [lintegral_map hg (hm _), lintegral_map (f := fun a => ENNReal.ofReal (Real.exp
              (p * ℓ ((SL2.aSL (N : ℝ) * SL2.uSL (sh s)) • a)))) (hg.comp (hm _)) hx]
          change ∫⁻ y, _ ∂νY ≤ Mm
          rw [e1, hlaw, map_aSL_uSL_back hU hNJ]
          exact hmom _
      _ = Mm := by rw [lintegral_const, measure_univ, mul_one]
  have h1 := mul_meas_ge_le_lintegral₀ (μ := σ.prod νY) hf.aemeasurable
    (ENNReal.ofReal (Real.exp (p * a)))
  have hsub : {r : S × Y | a < ℓ ((SL2.aSL N * SL2.uSL (sh r.1)) • x r.2)} ⊆
      {r : S × Y | ENNReal.ofReal (Real.exp (p * a)) ≤
        ENNReal.ofReal (Real.exp (p * ℓ ((SL2.aSL N * SL2.uSL (sh r.1)) • x r.2)))} := by
    intro r hr
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (le_of_lt hr) hp.le
  have h2 := (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (Real.exp (p * a)))).trans
    (h1.trans hint)
  have hne : ENNReal.ofReal (Real.exp (p * a)) ≠ 0 := by
    simpa using Real.exp_pos _
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)] at h2
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMm, Real.exp_neg,
    ENNReal.ofReal_inv_of_pos (Real.exp_pos _), div_eq_mul_inv]

/-- **Lemma 11.4 for frames** (tex 4662-4668): the volume of any measurable family of
`d₀`-frames over a base point of law `ρ_J` grows at least like `e^{(Λ - ε) N}` under `a_N u_t`,
`t` uniform on `[-1, 1]`, off a set of exponentially small mass, uniformly in the family, `J ≥ N`
and the probability space. -/
theorem vol_lower (RW : RelWalk G) (BL : BaseLaw RW) {Λ : ℝ} (HL : L114 RW Λ)
    (CM : CzMom RW BL.ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (N J : ℕ), N ≤ J → ∀ (Y : Type) [MeasurableSpace Y]
      (νY : Measure Y) [IsProbabilityMeasure νY] (x : Y → unitAreaLocus A),
      Measurable x → (∀ y, x y ∈ G.good) →
      νY.map x = (BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∀ F : Y → Fr0 G, Measurable F → (∀ y, 0 < gramDet (F y)) →
      (unifShear.prod νY) {q : ℝ × Y | gramDet (G.relCocycle.M (SL2.aSL N * SL2.uSL q.1) (x q.2) *
        F q.2) < Real.exp (2 * ((Λ - ε) * N)) * gramDet (F q.2)} ≤
        ENNReal.ofReal (C * Real.exp (-c * N)) := by
  obtain ⟨C₁, c₁, hc₁, h114⟩ := HL (ε / 2) (by positivity)
  obtain ⟨ℓ, C₀, q, p, Mm, hℓ, hC₀, hq, hp, hMm, hCz, hmom⟩ := CM
  have hr : 0 < p * (ε / 2) / q := by positivity
  refine ⟨max C₁ 0 + Mm.toReal * Real.exp (p * Real.log C₀ / q), min c₁ (p * (ε / 2) / q),
    by positivity, lt_min hc₁ hr, ?_⟩
  intro N J hNJ Y _ νY _ x hx hxg hlaw F hF hFp
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 := l114_pull RW BL h114 hNJ νY hx hxg hlaw hF
  have h2 := mom_tail BL.hU hℓ hp hMm hmom hNJ νY hx hlaw unifShear (sh := id) measurable_id
    ((ε / 2 * N - Real.log C₀) / q)
  have hsub : {q : ℝ × Y | gramDet (G.relCocycle.M (SL2.aSL N * SL2.uSL q.1) (x q.2) * F q.2) <
      Real.exp (2 * ((Λ - ε) * N)) * gramDet (F q.2)} ⊆
      {q : ℝ × Y | ε / 2 * N < |RW.Gw.c (SL2.aSL N * SL2.uSL q.1)
        (wkOf G (d0_le G) RW.FI (x q.2) (F q.2)) - N * Λ|} ∪
      {r : ℝ × Y | (ε / 2 * N - Real.log C₀) / q <
        ℓ ((SL2.aSL N * SL2.uSL (id r.1)) • x r.2)} := by
    intro r hr
    by_contra hno
    rw [mem_union, not_or] at hno
    obtain ⟨n1, n2⟩ := hno
    simp only [mem_ofPred_eq, not_lt, id] at n1 n2
    have hr' : gramDet (G.relCocycle.M (SL2.aSL N * SL2.uSL r.1) (x r.2) * F r.2) <
      Real.exp (2 * ((Λ - ε) * N)) * gramDet (F r.2) := hr
    refine absurd hr' (not_lt.2 ?_)
    have h3 := c_le_log_jB RW (SL2.aSL N * SL2.uSL r.1)
      (wkOf G (d0_le G) RW.FI (x r.2) (F r.2))
    have h4 := Cz_pos RW (SL2.aSL N * SL2.uSL r.1) (wkOf G (d0_le G) RW.FI (x r.2) (F r.2))
    rw [projW_wkOf (d0_le G) RW.FI (hxg r.2) (F r.2)] at h3 h4
    have h5 := Real.log_le_log h4 (hCz _)
    rw [Real.log_mul hC₀.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
    rw [le_div_iff₀ hq] at n2
    have h6 := (abs_le.1 n1).1
    have hj := jB_pos (FI := RW.FI) (SL2.aSL N * SL2.uSL r.1)
      (wkOf G (d0_le G) RW.FI (x r.2) (F r.2)).1
    have h7 : (Λ - ε) * N ≤ Real.log (jB RW.FI (SL2.aSL N * SL2.uSL r.1)
        (wkOf G (d0_le G) RW.FI (x r.2) (F r.2)).1) := by nlinarith
    rw [← jB_wkOf (d0_le G) RW.FI _ (hxg r.2) (hFp r.2)]
    refine mul_le_mul_of_nonneg_right ?_ (hFp r.2).le
    rw [two_mul, Real.exp_add, sq]
    have h8 := (Real.le_log_iff_exp_le hj).1 h7
    exact mul_le_mul h8 h8 (Real.exp_pos _).le hj.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _)) ?_
  · have := mul_le_mul_of_nonneg_right (min_le_left c₁ (p * (ε / 2) / q)) hN0
    linarith
  · rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
    have h9 := mul_le_mul_of_nonneg_right (min_le_right c₁ (p * (ε / 2) / q)) hN0
    have e : -(p * ((ε / 2 * N - Real.log C₀) / q)) =
        p * Real.log C₀ / q - p * (ε / 2) / q * N := by field_simp; ring
    rw [e]
    linarith

end Volume

section Joint

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-! ## 3. Joint measurability of the relative cocycle -/

/-- the relative cocycle through the coordinates `Ψ` and the deck element of the moved lift -/
lemma M_eq_Psi (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    G.relCocycle.M h x = (Psi G (G.sec (h • x)))ᵀ * HJ G (G.sec (h • x)) *
      (ρV G (dk G (h • G.sec x)) * Psi G (G.sec x)) := by
  have hpr : G.pr (h • G.sec x) = h • x := by rw [G.pr_smul, G.pr_sec x hx.2]
  have hg : G.pr (h • G.sec x) ∈ G.good := by rw [hpr]; exact (G.smul_mem_good_iff h x).2 hx
  have hd : dk G (h • G.sec x) = (G.deckElt h x)⁻¹ := by
    refine deck_unique G (p := h • G.sec x) ?_
    rw [dk_spec G hg, hpr, ← G.deckElt_spec h hx, inv_smul_smul]
  rw [hd, transport_Psi G h hx, ← Matrix.mul_assoc, Psi_isom, Matrix.one_mul]

lemma M_of_not_good (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∉ G.good) :
    G.relCocycle.M h x = 1 := by
  refine FlatGr.mat_ext_mulVec fun w => ?_
  have h1 := LinearMap.congr_fun (relArel_of_not_good G h hx) w
  rw [Matrix.one_mulVec]
  exact h1

/-- **the transports `M(a_R u_s, x)` are jointly measurable in `(s, x)`** -/
theorem measurable_M_joint (R : ℝ) : Measurable fun q : ℝ × unitAreaLocus A =>
    G.relCocycle.M (SL2.aSL R * SL2.uSL q.1) q.2 := by
  classical
  let _ : MeasurableSpace G.Γ := ⊤
  have hs : Measurable fun q : ℝ × unitAreaLocus A => G.sec q.2 := G.sec_meas.comp measurable_snd
  have hau : Continuous fun s : ℝ => SL2.aSL R * SL2.uSL s := by
    have := SL2.continuous_uSL
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.matrix_mul (continuous_subtypeVal.comp this)
  have hp : Measurable fun q : ℝ × unitAreaLocus A => (SL2.aSL R * SL2.uSL q.1) • G.sec q.2 :=
    G.act_cont.measurable.comp ((hau.measurable.comp measurable_fst).prodMk hs)
  have hx' : Measurable fun q : ℝ × unitAreaLocus A => G.sec ((SL2.aSL R * SL2.uSL q.1) • q.2) :=
    G.sec_meas.comp (measurable_au (g := g) (κ := κ) R)
  have h1 : Measurable fun q : ℝ × unitAreaLocus A =>
      (Psi G (G.sec ((SL2.aSL R * SL2.uSL q.1) • q.2)))ᵀ *
        HJ G (G.sec ((SL2.aSL R * SL2.uSL q.1) • q.2)) *
      (ρV G (dk G ((SL2.aSL R * SL2.uSL q.1) • G.sec q.2)) * Psi G (G.sec q.2)) := by
    refine measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_transpose
      ((Sat6.measurable_Psi G).comp hx')) ((continuous_HJ G).measurable.comp hx'))
      (measurable_matrix_mul ?_ ((Sat6.measurable_Psi G).comp hs))
    exact (measurable_from_top (f := fun γ : G.Γ => ρV G γ)).comp ((Sat6.measurable_dk G).comp hp)
  have hg : MeasurableSet {q : ℝ × unitAreaLocus A | q.2 ∈ G.good} :=
    measurable_snd G.measurableSet_good
  have he : (fun q : ℝ × unitAreaLocus A => G.relCocycle.M (SL2.aSL R * SL2.uSL q.1) q.2) =
      fun q => if q.2 ∈ G.good then (Psi G (G.sec ((SL2.aSL R * SL2.uSL q.1) • q.2)))ᵀ *
        HJ G (G.sec ((SL2.aSL R * SL2.uSL q.1) • q.2)) *
      (ρV G (dk G ((SL2.aSL R * SL2.uSL q.1) • G.sec q.2)) * Psi G (G.sec q.2)) else 1 := by
    funext q
    split_ifs with h
    · exact M_eq_Psi G _ h
    · exact M_of_not_good G _ h
  rw [he]
  exact Measurable.ite hg h1 measurable_const

end Joint

section Fischer

/-! ## 4. The first interval: the volume of `P₊ + K₀` from that of `P₊ + K` -/

variable {nB r nP q : ℕ}

/-- in the subspace `K` there is a unit vector orthogonal to its intersection with a subspace not
containing `K` -/
lemma exists_unit_orth {n : ℕ} (Kv U : Submodule ℝ (Fin n → ℝ)) (h : ¬ Kv ≤ U) :
    ∃ k ∈ Kv, k ⬝ᵥ k = 1 ∧ ∀ u ∈ Kv, u ∈ U → u ⬝ᵥ k = 0 := by
  set K₀ : Submodule ℝ (Fin n → ℝ) := Kv ⊓ U
  let L : Kv →ₗ[ℝ] Module.Dual ℝ K₀ :=
    { toFun := fun k =>
        { toFun := fun u => (u : Fin n → ℝ) ⬝ᵥ (k : Fin n → ℝ)
          map_add' := fun a b => by simp [add_dotProduct]
          map_smul' := fun a b => by simp [smul_dotProduct] }
      map_add' := fun a b => by ext u; simp [dotProduct_add]
      map_smul' := fun a b => by ext u; simp [dotProduct_smul] }
  have hlt : Module.finrank ℝ (Module.Dual ℝ K₀) < Module.finrank ℝ Kv := by
    rw [Subspace.dual_finrank_eq]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun he => h ?_)
    exact he ▸ inf_le_right
  obtain ⟨k, hk, hk0⟩ :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hlt)
  have hk0' : (k : Fin n → ℝ) ≠ 0 := fun h => hk0 (Subtype.ext h)
  have hpos : 0 < (k : Fin n → ℝ) ⬝ᵥ (k : Fin n → ℝ) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Ne.symm (dotProduct_self_eq_zero.not.2 hk0'))
  have hs := Real.sqrt_pos.2 hpos
  refine ⟨(Real.sqrt ((k : Fin n → ℝ) ⬝ᵥ (k : Fin n → ℝ)))⁻¹ • (k : Fin n → ℝ),
    Kv.smul_mem _ k.2, ?_, fun u hu hU => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · have h1 := LinearMap.congr_fun (LinearMap.mem_ker.1 hk) ⟨u, hu, hU⟩
    have h2 : u ⬝ᵥ (k : Fin n → ℝ) = 0 := h1
    rw [dotProduct_smul, h2, smul_zero]

/-- the frame `[P; Lf]` of a lifted plane -/
def stackFr (P : Matrix (Fin nB) (Fin nP) ℝ) (Lf : Matrix (Fin r) (Fin nP) ℝ) :
    Matrix (Fin (nB + r)) (Fin nP) ℝ :=
  Matrix.of fun a b => Fin.addCases (fun a' => P a' b) (fun c => Lf c b) a

lemma stackFr_mulVec_castAdd (P : Matrix (Fin nB) (Fin nP) ℝ) (Lf : Matrix (Fin r) (Fin nP) ℝ)
    (a : Fin nP → ℝ) (i : Fin nB) : (stackFr P Lf *ᵥ a) (Fin.castAdd r i) = (P *ᵥ a) i := by
  simp [stackFr, Matrix.mulVec, dotProduct]

lemma stackFr_mulVec_natAdd (P : Matrix (Fin nB) (Fin nP) ℝ) (Lf : Matrix (Fin r) (Fin nP) ℝ)
    (a : Fin nP → ℝ) (i : Fin r) : (stackFr P Lf *ᵥ a) (Fin.natAdd nB i) = (Lf *ᵥ a) i := by
  simp [stackFr, Matrix.mulVec, dotProduct]

/-- the squared distance from a unit vector `k ∈ K` to `Ê a + k₀`, `k₀ ∈ K` orthogonal to `k`, is at
least `1 / (1 + κ²)` when the lift has slope at most `κ` -/
lemma dist_lift_ge (P : Matrix (Fin nB) (Fin nP) ℝ) (Lf : Matrix (Fin r) (Fin nP) ℝ) {s : ℝ}
    (_ : 0 ≤ s) (hL : ∀ v, eucl (Lf *ᵥ v) ≤ s * eucl (P *ᵥ v)) {k k₀ : Fin (nB + r) → ℝ}
    (hk : k ∈ Kspace nB r) (hk₀ : k₀ ∈ Kspace nB r) (h1 : k ⬝ᵥ k = 1) (ho : k₀ ⬝ᵥ k = 0)
    (a : Fin nP → ℝ) :
    1 ≤ (1 + s ^ 2) * ((k - (stackFr P Lf *ᵥ a + k₀)) ⬝ᵥ (k - (stackFr P Lf *ᵥ a + k₀))) := by
  rw [mem_Kspace_iff] at hk hk₀
  set w := k - (stackFr P Lf *ᵥ a + k₀) with hw
  set kr : Fin r → ℝ := fun i => k (Fin.natAdd nB i) with hkr
  set k0r : Fin r → ℝ := fun i => k₀ (Fin.natAdd nB i) with hk0r
  have e1 : w ⬝ᵥ w = (P *ᵥ a) ⬝ᵥ (P *ᵥ a) +
      (kr - k0r - Lf *ᵥ a) ⬝ᵥ (kr - k0r - Lf *ᵥ a) := by
    simp only [dotProduct, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have : w (Fin.castAdd r i) = -(P *ᵥ a) i := by
        simp [hw, hk i, hk₀ i, stackFr_mulVec_castAdd]
      rw [this]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      have : w (Fin.natAdd nB i) = (kr - k0r - Lf *ᵥ a) i := by
        simp only [hw, hkr, hk0r, Pi.sub_apply, Pi.add_apply, stackFr_mulVec_natAdd]; ring
      rw [this]
  have e2 : (kr - k0r) ⬝ᵥ (kr - k0r) = 1 + k₀ ⬝ᵥ k₀ := by
    have f1 : kr ⬝ᵥ kr = 1 := by
      rw [← h1]; simp only [dotProduct, Fin.sum_univ_add]
      rw [Finset.sum_eq_zero (f := fun i => k (Fin.castAdd r i) * k (Fin.castAdd r i))
        fun i _ => by rw [hk i, mul_zero], zero_add]
    have f2 : k0r ⬝ᵥ kr = 0 := by
      rw [← ho]; simp only [dotProduct, Fin.sum_univ_add]
      rw [Finset.sum_eq_zero (f := fun i => k₀ (Fin.castAdd r i) * k (Fin.castAdd r i))
        fun i _ => by rw [hk i, mul_zero], zero_add]
    have f3 : k0r ⬝ᵥ k0r = k₀ ⬝ᵥ k₀ := by
      simp only [dotProduct, Fin.sum_univ_add]
      rw [Finset.sum_eq_zero (f := fun i => k₀ (Fin.castAdd r i) * k₀ (Fin.castAdd r i))
        fun i _ => by rw [hk₀ i, mul_zero], zero_add]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm kr k0r, f1, f2, f3]
    ring
  have h2 : 1 ≤ eucl (kr - k0r) := by
    rw [eucl, e2, Real.one_le_sqrt]
    have : 0 ≤ k₀ ⬝ᵥ k₀ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  have h3 : eucl (kr - k0r) ≤ eucl (kr - k0r - Lf *ᵥ a) + eucl (Lf *ᵥ a) := by
    have := eucl_add_le (kr - k0r - Lf *ᵥ a) (Lf *ᵥ a)
    rwa [sub_add_cancel] at this
  have h4 := hL a
  have g1 : eucl (P *ᵥ a) ^ 2 = (P *ᵥ a) ⬝ᵥ (P *ᵥ a) :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have g2 : eucl (kr - k0r - Lf *ᵥ a) ^ 2 = (kr - k0r - Lf *ᵥ a) ⬝ᵥ (kr - k0r - Lf *ᵥ a) :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  rw [e1, ← g1, ← g2]
  have p0 : 0 ≤ eucl (P *ᵥ a) := Real.sqrt_nonneg _
  have q0 : 0 ≤ eucl (kr - k0r - Lf *ᵥ a) := Real.sqrt_nonneg _
  generalize eucl (P *ᵥ a) = x at *
  generalize eucl (kr - k0r - Lf *ᵥ a) = y at *
  have h5 : 1 ≤ y + s * x := by linarith
  have h6 : 1 ≤ (y + s * x) ^ 2 := by nlinarith [h5]
  nlinarith [sq_nonneg (x - s * y)]

/-- **The volume of the image of `P₊ + K₀` from the volume of the image of `P₊ + K`** (proof of
Lemma 11.5, tex 4706-4722): for an admissible frame `F₀ = t.1`, `Ê ⊆ span F₀ ⊆ Ê + K`, of `n + r -
1` vectors, a lift of slope at most `s` and a transport `A` that is the identity on `K`: if `A`
expands the squared volume of `P₊ + K` by `λ`, it expands that of `F₀` by `λ / (1 + s²)`. -/
theorem fischer_lower {P : Matrix (Fin nB) (Fin nP) ℝ} {Lf : Matrix (Fin r) (Fin nP) ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hL : ∀ v, eucl (Lf *ᵥ v) ≤ s * eucl (P *ᵥ v)) {t : Trip (nB + r) q}
    (ht : Adm (stackFr P Lf) t) (hKt : ¬ Kspace nB r ≤ colSpan t.1)
    {W : Matrix (Fin (nB + r)) (Fin (q + 1)) ℝ} (hEW : colSpan (stackFr P Lf) ≤ colSpan W)
    (hKW : Kspace nB r ≤ colSpan W) {M : Matrix (Fin (nB + r)) (Fin (nB + r)) ℝ}
    (hM : ∀ u ∈ Kspace nB r, M *ᵥ u = u) {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : lam * gramDet W ≤ gramDet (M * W)) :
    lam ≤ (1 + s ^ 2) * gramDet (M * t.1) := by
  obtain ⟨⟨hg1, -, -, -, -⟩, hEt, htE⟩ := ht
  obtain ⟨k, hkK, hk1, hko⟩ := exists_unit_orth (Kspace nB r) (colSpan t.1) hKt
  -- the frame `[F₀ | k]` and its volume
  have hg0 : 0 < gramDet t.1 := by rw [hg1]; exact one_pos
  have hp := prj_perp hg0 k
  have hvol : gramDet (snocCol t.1 k) = prj t.1 k ⬝ᵥ prj t.1 k := by
    have h1 := gramDet_snocCol_of_orth t.1 (prj t.1 k) hp
    rw [hg1, one_mul] at h1
    rw [← h1, prj, gramDet_snocCol_sub]
  have hdist : 1 ≤ (1 + s ^ 2) * gramDet (snocCol t.1 k) := by
    rw [hvol]
    have hmem : t.1 *ᵥ ((t.1ᵀ * t.1)⁻¹ *ᵥ (t.1ᵀ *ᵥ k)) ∈ colSpan t.1 := mem_colSpan_iff.2 ⟨_, rfl⟩
    obtain ⟨y, hy, k₀, hk₀, hyk⟩ := Submodule.mem_sup.1 (htE hmem)
    obtain ⟨a, rfl⟩ := mem_colSpan_iff.1 hy
    have hk₀t : k₀ ∈ colSpan t.1 := by
      have h2 := Submodule.sub_mem _ hmem (hEt hy)
      rwa [← hyk, add_sub_cancel_left] at h2
    have h3 := dist_lift_ge P Lf hs hL hkK hk₀ hk1 (hko k₀ hk₀ hk₀t) a
    rw [hyk] at h3
    exact h3
  -- `[F₀ | k] = W c`
  have hcols : ∀ j, (snocCol t.1 k)ᵀ j ∈ colSpan W := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have : (snocCol t.1 k)ᵀ (Fin.last q) = k := by funext i; simp
      rw [this]; exact hKW hkK
    · have : (snocCol t.1 k)ᵀ j.castSucc = t.1ᵀ j := by funext i; simp
      rw [this]
      have h2 : t.1ᵀ j ∈ colSpan t.1 := Submodule.subset_span ⟨j, rfl⟩
      exact (sup_le hEW hKW) (htE h2)
  choose cc hcc using fun j => mem_colSpan_iff.1 (hcols j)
  have hWc : snocCol t.1 k = W * (Matrix.of fun i j => cc j i) := by
    ext i j
    have := congrFun (hcc j) i
    rw [Matrix.transpose_apply] at this
    rw [← this]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h4 : lam * gramDet (snocCol t.1 k) ≤ gramDet (M * snocCol t.1 k) := by
    rw [hWc, ← Matrix.mul_assoc, gramDet_mul_right, gramDet_mul_right, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hW (sq_nonneg _)
  have h5 : gramDet (M * snocCol t.1 k) ≤ gramDet (M * t.1) := by
    rw [mul_snocCol]
    refine (gramDet_snocCol_le _ _).trans ?_
    rw [hM k hkK, hk1, mul_one]
  have h6 : 0 ≤ 1 + s ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hdist hlam, mul_le_mul_of_nonneg_left (h4.trans h5) h6]

/-- `fischer_lower` with the number of columns of `W` given up to an equation -/
theorem fischer_lower' {P : Matrix (Fin nB) (Fin nP) ℝ} {Lf : Matrix (Fin r) (Fin nP) ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hL : ∀ v, eucl (Lf *ᵥ v) ≤ s * eucl (P *ᵥ v)) {t : Trip (nB + r) q}
    (ht : Adm (stackFr P Lf) t) (hKt : ¬ Kspace nB r ≤ colSpan t.1) {q' : ℕ} (hq : q' = q + 1)
    {W : Matrix (Fin (nB + r)) (Fin q') ℝ} (hEW : colSpan (stackFr P Lf) ≤ colSpan W)
    (hKW : Kspace nB r ≤ colSpan W) {M : Matrix (Fin (nB + r)) (Fin (nB + r)) ℝ}
    (hM : ∀ u ∈ Kspace nB r, M *ᵥ u = u) {lam : ℝ} (hlam : 0 ≤ lam)
    (hW : lam * gramDet W ≤ gramDet (M * W)) :
    lam ≤ (1 + s ^ 2) * gramDet (M * t.1) := by
  subst hq
  exact fischer_lower hs hL ht hKt hEW hKW hM hlam hW

lemma colSpan_le_Mrel (E : Matrix (Fin (nB + r)) (Fin nP) ℝ) : colSpan E ≤ colSpan (Mrel E) := by
  intro v hv
  obtain ⟨a, rfl⟩ := mem_colSpan_iff.1 hv
  refine mem_colSpan_iff.2 ⟨Fin.addCases a (fun _ => 0), ?_⟩
  rw [Mrel_mulVec]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have : (fun _ : Fin r => (0 : ℝ)) = 0 := rfl
  rw [this, Matrix.mulVec_zero, add_zero]

lemma Kspace_le_Mrel (E : Matrix (Fin (nB + r)) (Fin nP) ℝ) : Kspace nB r ≤ colSpan (Mrel E) := by
  rw [← colSpan_Kfr]
  intro v hv
  obtain ⟨a, rfl⟩ := mem_colSpan_iff.1 hv
  refine mem_colSpan_iff.2 ⟨Fin.addCases (fun _ => 0) a, ?_⟩
  rw [Mrel_mulVec]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have : (fun _ : Fin nP => (0 : ℝ)) = 0 := rfl
  rw [this, Matrix.mulVec_zero, zero_add]

lemma colSpan_Mrel_le (E : Matrix (Fin (nB + r)) (Fin nP) ℝ) :
    colSpan (Mrel E) ≤ colSpan E ⊔ Kspace nB r := by
  intro v hv
  obtain ⟨a, rfl⟩ := mem_colSpan_iff.1 hv
  rw [Mrel_mulVec, ← colSpan_Kfr]
  exact Submodule.add_mem_sup (mem_colSpan_iff.2 ⟨_, rfl⟩) (mem_colSpan_iff.2 ⟨_, rfl⟩)

lemma gramDet_Mrel_pos {E : Matrix (Fin (nB + r)) (Fin nP) ℝ}
    (hE : ∀ a : Fin nP → ℝ, (∀ i : Fin nB, (E *ᵥ a) (Fin.castAdd r i) = 0) → a = 0) :
    0 < gramDet (Mrel E) := by
  refine (gramDet_pos_iff _).2 (Matrix.mulVec_injective_iff.2 ?_)
  exact Mrel_linearIndependent hE

/-- an admissible frame of `q < nP + r` vectors does not contain `K` (its span is the hyperplane
`P₊ + K₀` of `P₊ + K`, tex 4706) -/
lemma Kspace_not_le {E : Matrix (Fin (nB + r)) (Fin nP) ℝ}
    (hE : ∀ a : Fin nP → ℝ, (∀ i : Fin nB, (E *ᵥ a) (Fin.castAdd r i) = 0) → a = 0)
    {t : Trip (nB + r) q} (ht : Adm E t) (hq : q < nP + r) :
    ¬ Kspace nB r ≤ colSpan t.1 := by
  intro h
  have h1 : colSpan (Mrel E) ≤ colSpan t.1 := (colSpan_Mrel_le E).trans (sup_le ht.2.1 h)
  have h2 := Submodule.finrank_mono h1
  have h3 : Module.finrank ℝ (colSpan (Mrel E)) = nP + r := by
    have := finrank_span_eq_card (Mrel_linearIndependent hE)
    rwa [Fintype.card_fin] at this
  have h4 : Module.finrank ℝ (colSpan t.1) ≤ q := by
    have := finrank_range_le_card (R := ℝ) (b := fun j i => t.1 i j)
    rwa [Fintype.card_fin] at this
  omega

end Fischer

section Shears

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-! ## 5. Bounded shears and events in the pair (center, shear) -/

/-- the points where some entry of `M(u_σ)` exceeds `K` -/
def shBad (G : Cover (g := g) (κ := κ) μ) (σ K : ℝ) : Set (unitAreaLocus A) :=
  {x | ∃ p q, K < |G.relCocycle.M (SL2.uSL σ) x p q|}

/-- the law of `u_s x` for `x` of law `ρ_J` is `ρ_J` -/
theorem map_uSL_back {ρ : Measure (unitAreaLocus A)}
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (J : ℕ) (s : ℝ) :
    ((ρ.map fun x => SL2.aSL (-(J : ℝ)) • x).map fun x => SL2.uSL s • x) =
      ρ.map fun x => SL2.aSL (-(J : ℝ)) • x := by
  have h := map_aSL_uSL_back hU (Nat.zero_le J) s
  simpa [SL2.aSL_zero] using h

/-- **shears of any bounded size** from the shears `|σ| ≤ 1` of Lemma 5.2, `n` factors -/
theorem shBad_le {ρ : Measure (unitAreaLocus A)} [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (HU : ShearTailU G ρ) (J : ℕ) {τ T : ℝ}
    (hτ : |τ| ≤ 1) (hT : 1 ≤ T) (n : ℕ) :
    (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)
      (shBad G (n * τ) ((((G.V.N - 2 + G.V.r : ℕ) + 1 : ℝ) * T) ^ n)) ≤
        n * ENNReal.ofReal (HU.bd T) := by
  have hpr : IsProbabilityMeasure (ρ.map fun x : unitAreaLocus A => SL2.aSL (-(J : ℝ)) • x) :=
    ⟨by rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  set D : ℝ := ((G.V.N - 2 + G.V.r : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  induction n with
  | zero =>
    have : shBad G ((0 : ℕ) * τ) (((D + 1) * T) ^ 0) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x ⟨p, q, h⟩ => ?_
      rw [Nat.cast_zero, zero_mul, SL2.uSL_zero, RelCocycle.M_one, pow_zero, Matrix.one_apply] at h
      split_ifs at h <;> norm_num at h
    rw [this, measure_empty]; exact zero_le
  | succ n ih =>
    have hK : 0 < (D + 1) * T := by positivity
    have hsub : shBad G ((n + 1 : ℕ) * τ) (((D + 1) * T) ^ (n + 1)) ⊆
        shBad G (n * τ) (((D + 1) * T) ^ n) ∪
          (fun x => SL2.uSL (n * τ) • x) ⁻¹' (shBad G τ T) := by
      rintro x ⟨p, q, h⟩
      by_contra hno
      rw [mem_union, not_or] at hno
      obtain ⟨h1, h2⟩ := hno
      simp only [shBad, mem_ofPred_eq, not_exists, not_lt, mem_preimage] at h1 h2
      have e : SL2.uSL ((n + 1 : ℕ) * τ) = SL2.uSL τ * SL2.uSL (n * τ) := by
        rw [SL2.uSL_mul]; congr 1; push_cast; ring
      rw [e, RelCocycle.M_mul, Matrix.mul_apply] at h
      refine absurd h (not_lt.2 ?_)
      calc |∑ i, G.relCocycle.M (SL2.uSL τ) (SL2.uSL (n * τ) • x) p i *
            G.relCocycle.M (SL2.uSL (n * τ)) x i q|
          ≤ ∑ i, |G.relCocycle.M (SL2.uSL τ) (SL2.uSL (n * τ) • x) p i *
            G.relCocycle.M (SL2.uSL (n * τ)) x i q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (G.V.N - 2 + G.V.r), T * ((D + 1) * T) ^ n := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (h2 p i) (h1 i q) (abs_nonneg _) (by linarith)
        _ = D * (T * ((D + 1) * T) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((D + 1) * T) ^ (n + 1) := by
            rw [pow_succ]
            have : 0 ≤ T * ((D + 1) * T) ^ n := by positivity
            nlinarith
    have hm : Measurable fun x : unitAreaLocus A => SL2.uSL (n * τ) • x :=
      (continuous_const_smul _).measurable
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have h3 : (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)
        ((fun x => SL2.uSL (n * τ) • x) ⁻¹' (shBad G τ T)) ≤ ENNReal.ofReal (HU.bd T) := by
      refine (Measure.le_map_apply hm.aemeasurable _).trans ?_
      rw [map_uSL_back hU]
      refine (measure_mono (t := {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q,
        T < |G.relCocycle.M (SL2.uSL σ) x p q|}) ?_).trans ?_
      · rintro x ⟨p, q, h⟩
        exact ⟨τ, abs_le.1 hτ, p, q, h⟩
      · rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (HU.le_bd J hT)
    refine (add_le_add ih h3).trans (le_of_eq ?_)
    push_cast; ring

/-- the shears `|σ| ≤ 4` with the level `T' = ((D + 1) T)⁴` -/
theorem shBad4_le {ρ : Measure (unitAreaLocus A)} [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (HU : ShearTailU G ρ) (J : ℕ) {σ T : ℝ}
    (hσ : |σ| ≤ 4) (hT : 1 ≤ T) :
    (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)
      (shBad G σ ((((G.V.N - 2 + G.V.r : ℕ) + 1 : ℝ) * T) ^ 4)) ≤
        4 * ENNReal.ofReal (HU.bd T) := by
  have h := shBad_le hU HU J (τ := σ / 4) (T := T)
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith) hT 4
  have e : ((4 : ℕ) : ℝ) * (σ / 4) = σ := by push_cast; ring
  rw [e] at h
  exact_mod_cast h

/-- the measure of an event in (center, shear) from the bounds of its slices -/
theorem prod_slice_le {Z S : Type} [MeasurableSpace Z] [MeasurableSpace S] (ν : Measure Z)
    [IsFiniteMeasure ν] (σ : Measure S) [IsProbabilityMeasure σ] {E : Set (Z × S)}
    (hE : MeasurableSet E) {B : ℝ≥0∞} {Q : S → Prop} (hQ : ∀ᵐ b ∂σ, Q b)
    (h : ∀ b, Q b → ν {z | (z, b) ∈ E} ≤ B) : (ν.prod σ) E ≤ B := by
  rw [Measure.prod_apply_symm hE]
  calc _ ≤ ∫⁻ _b, B ∂σ := lintegral_mono_ae (hQ.mono fun b hb => h b hb)
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

/-- an event that does not read the second shear -/
theorem prod_ignore_le {Z : Type} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (E : Set (Z × ℝ)) :
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) | p.2 ∈ E} ≤ (ν.prod unifStep) E := by
  have h : (unifShear.prod (ν.prod unifStep)).map Prod.snd = ν.prod unifStep := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  calc _ ≤ ((unifShear.prod (ν.prod unifStep)).map Prod.snd) E :=
        Measure.le_map_apply measurable_snd.aemeasurable E
    _ = _ := by rw [h]

/-- the uniform law on `[-2, 2]` is dominated by the two translates by `±1` of the uniform law on
`[-1, 1]` -/
theorem unifStep_le_shift {Z : Type} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] {E : Set (Z × ℝ)} (hE : MeasurableSet E) :
    (ν.prod unifStep) E ≤ (unifShear.prod ν) {q : ℝ × Z | (q.2, q.1 + 1) ∈ E} +
      (unifShear.prod ν) {q : ℝ × Z | (q.2, q.1 + -1) ∈ E} := by
  have hs : ∀ s : ℝ, MeasurableSet {q : ℝ × Z | (q.2, q.1 + s) ∈ E} := fun s =>
    (measurable_snd.prodMk (measurable_fst.add_const s)) hE
  rw [Measure.prod_apply hE, Measure.prod_apply_symm (hs 1), Measure.prod_apply_symm (hs (-1)),
    ← lintegral_add_left (measurable_measure_prodMk_right (hs 1))]
  refine lintegral_mono fun z => ?_
  set F : Set ℝ := Prod.mk z ⁻¹' E
  have hF : MeasurableSet F := measurable_prodMk_left hE
  change unifStep F ≤ unifShear ((fun t => t + 1) ⁻¹' F) + unifShear ((fun t => t + -1) ⁻¹' F)
  have h1 : ∀ s : ℝ, unifShear ((fun t => t + s) ⁻¹' F) =
      (2 : ℝ≥0∞)⁻¹ * volume (F ∩ Icc (-1 + s) (1 + s)) := by
    intro s
    rw [unifShear, smul_apply, smul_eq_mul, Measure.restrict_apply ((measurable_add_const s) hF)]
    congr 1
    rw [← measure_preimage_add_right volume s (F ∩ Icc (-1 + s) (1 + s))]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  rw [h1, h1, ← mul_add, unifStep, smul_apply, smul_eq_mul, Measure.restrict_apply hF]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 (by norm_num)) ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro t ⟨ht, h1, h2⟩
  rcases le_total 0 t with h0 | h0
  · exact Or.inl ⟨ht, by linarith, by linarith⟩
  · exact Or.inr ⟨ht, by linarith, by linarith⟩

/-- the constant and the growth of the exterior norms at the shear level `e^{θ m}` -/
lemma shLevel_pow (n : ℕ) (θ m : ℝ) :
    (2 : ℝ) ^ n * ((n.factorial : ℝ) * (((((n : ℕ) : ℝ) + 1) * Real.exp (θ * m)) ^ 4) ^ n) =
      (2 : ℝ) ^ n * ((n.factorial : ℝ) * (((n : ℕ) : ℝ) + 1) ^ (4 * n)) *
        Real.exp (4 * n * θ * m) := by
  rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← pow_mul]
  have : ((n : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * (θ * m)) = 4 * n * θ * m := by push_cast; ring
  rw [this]; ring

/-- the exterior norms of a shear off the bad set -/
lemma extNormSq_shear_le {σ θ m : ℝ} (hθm : 0 ≤ θ * m) {x : unitAreaLocus A}
    (hx : x ∉ shBad G σ ((((G.V.N - 2 + G.V.r : ℕ) + 1 : ℝ) * Real.exp (θ * m)) ^ 4)) (l : ℕ) :
    extNormSq l (G.relCocycle.M (SL2.uSL σ) x) ≤
      ((2 : ℝ) ^ (G.V.N - 2 + G.V.r) * (((G.V.N - 2 + G.V.r).factorial : ℝ) *
        (((G.V.N - 2 + G.V.r : ℕ) : ℝ) + 1) ^ (4 * (G.V.N - 2 + G.V.r))) *
        Real.exp (4 * (G.V.N - 2 + G.V.r : ℕ) * θ * m)) ^ 2 := by
  simp only [shBad, mem_ofPred_eq, not_exists, not_lt] at hx
  rw [← shLevel_pow]
  refine extNormSq_le_uniform _ ?_ hx
  refine one_le_pow₀ ?_
  have h1 := Real.one_le_exp hθm
  have h2 : (0 : ℝ) ≤ ((G.V.N - 2 + G.V.r : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- an exponential tail plus a polynomial tail at an exponential level -/
lemma tail_add_le {C₁ c₁ Cu cu θ m k : ℝ} (hC₁ : 0 ≤ C₁) (hm : 0 ≤ m) (hk : 0 ≤ k := by norm_num) :
    ENNReal.ofReal (C₁ * Real.exp (-c₁ * m)) +
      ENNReal.ofReal k * ENNReal.ofReal (Cu * Real.exp (θ * m) ^ (-cu)) ≤
    ENNReal.ofReal ((C₁ + k * max Cu 0) * Real.exp (-(min c₁ (cu * θ)) * m)) := by
  have h7 : (0 : ℝ) ≤ max Cu 0 := le_max_right _ _
  have h8 : Cu * Real.exp (θ * m) ^ (-cu) ≤ max Cu 0 * Real.exp (-(min c₁ (cu * θ)) * m) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left Cu 0)
      (Real.rpow_nonneg (Real.exp_pos _).le _)).trans ?_
    rw [← Real.exp_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h7
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right c₁ (cu * θ)) hm]
  have h9 : C₁ * Real.exp (-c₁ * m) ≤ C₁ * Real.exp (-(min c₁ (cu * θ)) * m) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left c₁ (cu * θ)) hm]
  refine (add_le_add (ENNReal.ofReal_le_ofReal h9) (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal h8) _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- the constant of the exterior norms of `extNormSq_shear_le` -/
def volK (G : Cover (g := g) (κ := κ) μ) : ℝ :=
  (2 : ℝ) ^ (G.V.N - 2 + G.V.r) * (((G.V.N - 2 + G.V.r).factorial : ℝ) *
    (((G.V.N - 2 + G.V.r : ℕ) : ℝ) + 1) ^ (4 * (G.V.N - 2 + G.V.r)))

lemma volK_pos (G : Cover (g := g) (κ := κ) μ) : 0 < volK G := by unfold volK; positivity

/-- measurability of a volume event, for any measurable matrices -/
lemma measurableSet_gram_lt {W : Type*} [MeasurableSpace W] {n d : ℕ}
    {T : W → Matrix (Fin n) (Fin n) ℝ} {F : W → Matrix (Fin n) (Fin d) ℝ} (hT : Measurable T)
    (hF : Measurable F) (k : ℝ) :
    MeasurableSet {w | gramDet (T w * F w) < k * gramDet (F w)} :=
  measurableSet_lt (continuous_gramDet.measurable.comp (measurable_matrix_mul hT hF))
    ((continuous_gramDet.measurable.comp hF).const_mul k)

/-- the event `gramDet (M(a_m u_b, x) F) < k · gramDet F` is measurable in (center, shear) -/
lemma measurableSet_volEvent {Y : Type} [MeasurableSpace Y] {x : Y → unitAreaLocus A}
    (hx : Measurable x) {F : Y → Fr0 G} (hF : Measurable F) (m k : ℝ) :
    MeasurableSet {q : Y × ℝ | gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL q.2) (x q.1) *
      F q.1) < k * gramDet (F q.1)} := by
  have h0 : Measurable fun q : Y × ℝ => (q.2, x q.1) :=
    measurable_snd.prodMk (hx.comp measurable_fst)
  exact measurableSet_gram_lt ((measurable_M_joint G m).comp h0) (hF.comp measurable_fst) k

set_option maxHeartbeats 1000000 in
/-- one translate of the interval: the volume bound at the shears `t + s`, `t` uniform in
`[-1, 1]`, from the bound at the center `u_s x` and the tail of the shear `M(u_{-s})` -/
lemma vol_translate {ρ : Measure (unitAreaLocus A)} [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (HU : ShearTailU G ρ) {Λ ε C₁ c₁ θ : ℝ}
    (hθ0 : 0 < θ) (hθε : 4 * ((G.V.N - 2 + G.V.r : ℕ) : ℝ) * θ ≤ ε / 2)
    (hV : ∀ (N J : ℕ), N ≤ J → ∀ (Y : Type) [MeasurableSpace Y] (νY : Measure Y)
      [IsProbabilityMeasure νY] (x : Y → unitAreaLocus A), Measurable x → (∀ y, x y ∈ G.good) →
      νY.map x = (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∀ F : Y → Fr0 G, Measurable F → (∀ y, 0 < gramDet (F y)) →
      (unifShear.prod νY) {q : ℝ × Y | gramDet (G.relCocycle.M (SL2.aSL N * SL2.uSL q.1) (x q.2) *
        F q.2) < Real.exp (2 * ((Λ - ε / 2) * N)) * gramDet (F q.2)} ≤
        ENNReal.ofReal (C₁ * Real.exp (-c₁ * N)))
    (m J : ℕ) (hmJ : m ≤ J) (Y : Type) [MeasurableSpace Y] (νY : Measure Y)
    [IsProbabilityMeasure νY] (x : Y → unitAreaLocus A) (hx : Measurable x)
    (hxg : ∀ y, x y ∈ G.good) (hlaw : νY.map x = (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x))
    (F : Y → Fr0 G) (hF : Measurable F) (hFp : ∀ y, 0 < gramDet (F y)) (s : ℝ) (hs : |s| ≤ 1) :
    (unifShear.prod νY) {q : ℝ × Y |
      gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL (q.1 + s)) (x q.2) * F q.2) <
        (volK G ^ 2)⁻¹ * Real.exp (2 * ((Λ - ε) * m)) * gramDet (F q.2)} ≤
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * m)) +
        ENNReal.ofReal 4 * ENNReal.ofReal (HU.bd (Real.exp (θ * m))) := by
  set K₀ : ℝ := volK G with hK₀
  have hK₀0 : 0 < K₀ := volK_pos G
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hθm : 0 ≤ θ * m := by positivity
  set lev : ℝ := ((((G.V.N - 2 + G.V.r : ℕ) : ℕ) + 1 : ℝ) * Real.exp (θ * m)) ^ 4 with hlev
  have hus : Measurable fun y => SL2.uSL s • x y := (measurable_const_smul (SL2.uSL s)).comp hx
  have hMs : Measurable fun y => G.relCocycle.M (SL2.uSL s) (x y) * F y :=
    measurable_matrix_mul ((measurable_relM G.relCocycle (SL2.uSL s)).comp hx) hF
  have hlaw' : νY.map (fun y => SL2.uSL s • x y) =
      (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) := by
    have h1 := map_uSL_back hU J s
    rw [← hlaw, Measure.map_map (measurable_const_smul (SL2.uSL s)) hx] at h1
    exact h1.trans hlaw
  have h1 := hV m J hmJ Y νY (fun y => SL2.uSL s • x y) hus
    (fun y => (G.smul_mem_good_iff _ _).2 (hxg y)) hlaw'
    (fun y => G.relCocycle.M (SL2.uSL s) (x y) * F y) hMs
    (fun y => gramDet_mul_left_pos (isUnit_det_relM G _ _) ((gramDet_pos_iff _).1 (hFp y)))
  have h2 : (unifShear.prod νY) {q : ℝ × Y | SL2.uSL s • x q.2 ∈ shBad G (-s) lev} ≤
      ENNReal.ofReal 4 * ENNReal.ofReal (HU.bd (Real.exp (θ * m))) := by
    have e1 : (unifShear.prod νY).map (fun q : ℝ × Y => SL2.uSL s • x q.2) =
        (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) := by
      have e2 : (fun q : ℝ × Y => SL2.uSL s • x q.2) =
        (fun y => SL2.uSL s • x y) ∘ Prod.snd := rfl
      rw [e2, ← Measure.map_map hus measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, hlaw']
    have e3 := Measure.le_map_apply (μ := unifShear.prod νY)
      (hus.comp (measurable_snd (α := ℝ))).aemeasurable (shBad G (-s) lev)
    rw [ENNReal.ofReal_ofNat]
    refine (e3.trans (le_of_eq ?_)).trans (shBad4_le hU HU J (σ := -s) (by
      rw [abs_neg]; linarith) (Real.one_le_exp hθm))
    exact congrArg (fun M : Measure (unitAreaLocus A) => M (shBad G (-s) lev)) e1
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · intro q hq
    by_contra hno
    rw [mem_union, not_or] at hno
    obtain ⟨n1, n2⟩ := hno
    have n1' : Real.exp (2 * ((Λ - ε / 2) * m)) *
        gramDet (G.relCocycle.M (SL2.uSL s) (x q.2) * F q.2) ≤
        gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL q.1) (SL2.uSL s • x q.2) *
          (G.relCocycle.M (SL2.uSL s) (x q.2) * F q.2)) := not_lt.1 n1
    have hq' : gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL (q.1 + s)) (x q.2) * F q.2) <
      (K₀ ^ 2)⁻¹ * Real.exp (2 * ((Λ - ε) * m)) * gramDet (F q.2) := hq
    refine absurd hq' (not_lt.2 ?_)
    have e : SL2.aSL (m : ℝ) * SL2.uSL (q.1 + s) =
        SL2.aSL (m : ℝ) * SL2.uSL q.1 * SL2.uSL s := by rw [mul_assoc, SL2.uSL_mul]
    rw [← Matrix.mul_assoc, ← RelCocycle.M_mul, ← e] at n1'
    refine le_trans ?_ n1'
    -- the volume of the sheared frame
    have h3 := extNormSq_shear_le hθm n2 ((G.V.N - 2) / 2 + G.V.r)
    have h4 := gramDet_mul_le_extNormSq (G.relCocycle.M (SL2.uSL (-s)) (SL2.uSL s • x q.2))
      (G.relCocycle.M (SL2.uSL s) (x q.2) * F q.2)
    rw [← Matrix.mul_assoc, ← RelCocycle.M_mul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero,
      RelCocycle.M_one, Matrix.one_mul] at h4
    have h5 : gramDet (F q.2) ≤ K₀ ^ 2 * Real.exp (ε * m) *
        gramDet (G.relCocycle.M (SL2.uSL s) (x q.2) * F q.2) := by
      refine h4.trans (mul_le_mul_of_nonneg_right (h3.trans ?_) (gramDet_nonneg _))
      rw [mul_pow, ← Real.exp_natCast_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h9 := mul_le_mul_of_nonneg_right hθε hm0
      rw [Nat.cast_ofNat]
      linarith
    calc (K₀ ^ 2)⁻¹ * Real.exp (2 * ((Λ - ε) * m)) * gramDet (F q.2)
        ≤ (K₀ ^ 2)⁻¹ * Real.exp (2 * ((Λ - ε) * m)) * (K₀ ^ 2 * Real.exp (ε * m) *
          gramDet (G.relCocycle.M (SL2.uSL s) (x q.2) * F q.2)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = Real.exp (2 * ((Λ - ε / 2) * m)) *
          gramDet (G.relCocycle.M (SL2.uSL s) (x q.2) * F q.2) := by
          have e6 : Real.exp (2 * ((Λ - ε / 2) * m)) =
              Real.exp (2 * ((Λ - ε) * m)) * Real.exp (ε * m) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [e6]; field_simp
  · exact le_rfl

/-- **Lemma 11.4 for frames and the first interval** (tex 4706-4717): the squared volume of any
measurable family of `d₀`-frames over `ρ_J` is multiplied by at least `c₀ e^{2(Λ - ε) m}` under
`a_m u_b`, `b` uniform in `[-2, 2]`, off a set of exponentially small mass. -/
theorem vol_lower_step (RW : RelWalk G) (BL : BaseLaw RW) [IsProbabilityMeasure BL.ρ] {Λ : ℝ}
    (HL : L114 RW Λ) (CM : CzMom RW BL.ρ) (HU : ShearTailU G BL.ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ C c : ℝ, 0 < c₀ ∧ 0 ≤ C ∧ 0 < c ∧ ∀ (m J : ℕ), m ≤ J → ∀ (Y : Type) [MeasurableSpace Y]
      (νY : Measure Y) [IsProbabilityMeasure νY] (x : Y → unitAreaLocus A), Measurable x →
      (∀ y, x y ∈ G.good) → νY.map x = (BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∀ F : Y → Fr0 G, Measurable F → (∀ y, 0 < gramDet (F y)) →
      (νY.prod unifStep) {q : Y × ℝ | gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL q.2) (x q.1) *
        F q.1) < c₀ * Real.exp (2 * ((Λ - ε) * m)) * gramDet (F q.1)} ≤
        ENNReal.ofReal (C * Real.exp (-c * m)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hV⟩ := vol_lower RW BL HL CM (ε := ε / 2) (by positivity)
  obtain ⟨θ, hθ0, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ 4 * ((G.V.N - 2 + G.V.r : ℕ) : ℝ) * θ ≤ ε / 2 := by
    have hn0 : (0 : ℝ) ≤ ((G.V.N - 2 + G.V.r : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨ε / 2 / (4 * ((G.V.N - 2 + G.V.r : ℕ) : ℝ) + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Cu, cu, hcu, hUb⟩ : ∃ Cu cu : ℝ, 0 < cu ∧ ∀ T, HU.bd T = Cu * T ^ (-cu) :=
    ⟨_, _, HU.choose_spec.choose_spec.1, fun T => rfl⟩
  have hK := volK_pos G
  refine ⟨(volK G ^ 2)⁻¹, 2 * (C₁ + 4 * max Cu 0), min c₁ (cu * θ), by positivity, by positivity,
    lt_min hc₁ (by positivity), ?_⟩
  intro m J hmJ Y _ νY _ x hx hxg hlaw F hF hFp
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h5 := tail_add_le (c₁ := c₁) (Cu := Cu) (cu := cu) (θ := θ) (k := 4) hC₁ hm0
  have key : ∀ s : ℝ, |s| ≤ 1 → _ := fun s hs => vol_translate BL.hU HU hθ0 hθε hV m J hmJ Y νY x
    hx hxg hlaw F hF hFp s hs
  rw [hUb] at key
  have hE := measurableSet_volEvent hx hF (m : ℝ)
    ((volK G ^ 2)⁻¹ * Real.exp (2 * ((Λ - ε) * m)))
  refine (unifStep_le_shift νY hE).trans ((add_le_add ((key 1 (by simp)).trans h5)
    ((key (-1) (by simp)).trans h5)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- the constants of `vol_hyper_step` -/
lemma vol_num {c₀ Λ ε m κ₀ g : ℝ} (hε : 0 ≤ ε) (hm : 0 ≤ m) (hg : 0 ≤ g)
    (h : c₀ * Real.exp (2 * ((Λ - ε) * m)) ≤ (1 + (κ₀ * Real.exp (ε * m)) ^ 2) * g) :
    c₀ / (1 + κ₀ ^ 2) * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤ g := by
  have h1 : 1 ≤ Real.exp (ε * m) ^ 2 := one_le_pow₀ (Real.one_le_exp (by positivity))
  have h2 : 1 + (κ₀ * Real.exp (ε * m)) ^ 2 ≤ (1 + κ₀ ^ 2) * Real.exp (ε * m) ^ 2 := by
    rw [mul_pow]; nlinarith
  have h3 : Real.exp (2 * ((Λ - ε) * m)) =
      Real.exp (2 * ((Λ - 2 * ε) * m)) * Real.exp (ε * m) ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h4 := h.trans (mul_le_mul_of_nonneg_right h2 hg)
  rw [h3] at h4
  have h5 : 0 < Real.exp (ε * m) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right (a := Real.exp (ε * m) ^ 2) ?_ h5
  linarith

/-- the sum of two exponential tails -/
lemma exp_add_le {C₁ c₁ C₂ c₂ m : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hm : 0 ≤ m) :
    C₁ * Real.exp (-c₁ * m) + C₂ * Real.exp (-c₂ * m) ≤
      (C₁ + C₂) * Real.exp (-(min c₁ c₂) * m) := by
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂)
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hm]
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hm]

/-- **the lift of the canonical frame is at most `C e^{ξ L}` off mass `C e^{-c L}`** (Proposition
5.3 (iii), tex 1738-1751; in abstract form), for all earlier laws -/
def LiftTail (G : Cover (g := g) (κ := κ) μ) (ρ : Measure (unitAreaLocus A)) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ C c : ℝ, 0 < c ∧ ∀ L J : ℕ,
    (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) {x | ∃ v : Fin nP → ℝ,
      C * Real.exp (ξ * L) * eucl (PS x *ᵥ v) < eucl (G.relCocycle.lift x (PS x) *ᵥ v)} ≤
      ENNReal.ofReal (C * Real.exp (-c * L))

/-- the relative cocycle fixes the vectors of `K` -/
lemma relM_mulVec_K (h : SL(2, ℝ)) (x : unitAreaLocus A) {u : Fin (G.V.N - 2 + G.V.r) → ℝ}
    (hu : u ∈ Kspace (G.V.N - 2) G.V.r) : G.relCocycle.M h x *ᵥ u = u := by
  refine FrameDensity.relArel_of_pi0_eq_zero G _ _ ?_
  funext i
  rw [FrameDensity.pi0_apply]
  exact (mem_Kspace_iff u).1 hu i

/-- **the first volume bound of Lemma 11.5** (tex 4706-4722): the squared volume of the image of
the hyperplane `P₊ + K₀` under `a_m u_b`, `|b| ≤ 2`, is at least `c₀ e^{2(Λ - 2ε)m}` off a set of
exponentially small mass, for every measurable choice of admissible triples. -/
theorem vol_hyper_step (RW : RelWalk G) (BL : BaseLaw RW) [IsProbabilityMeasure BL.ρ] {Λ : ℝ}
    (HL : L114 RW Λ) (CM : CzMom RW BL.ρ) (HU : ShearTailU G BL.ρ) {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} (hr : 1 ≤ G.V.r)
    (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (LT : LiftTail G BL.ρ PS) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c₀ C c : ℝ, 0 < c₀ ∧ 0 ≤ C ∧ 0 < c ∧ ∀ (m J : ℕ), m ≤ J → ∀ (Y : Type) [MeasurableSpace Y]
      (νY : Measure Y) [IsProbabilityMeasure νY] (x : Y → unitAreaLocus A), Measurable x →
      (∀ y, x y ∈ G.good) → νY.map x = (BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∀ σ : Y → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r),
      (∀ y, Adm (hatFrame G.relCocycle (x y) (PS (x y))) (σ y)) →
      (νY.prod unifStep) {q : Y × ℝ | gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL q.2) (x q.1) *
        (σ q.1).1) < c₀ * Real.exp (2 * ((Λ - 2 * ε) * m))} ≤
        ENNReal.ofReal (C * Real.exp (-c * m)) := by
  subst hnP
  obtain ⟨c₀, C₁, c₁, hc₀, hC₁, hc₁, hV⟩ := vol_lower_step RW BL HL CM HU hε
  obtain ⟨C₂, c₂, hc₂, hLT⟩ := LT ε hε
  have hq : (G.V.N - 2) / 2 + G.V.r = qP (G.V.N - 2) G.V.r + 1 := by unfold qP; omega
  refine ⟨c₀ / (1 + max C₂ 0 ^ 2), C₁ + max C₂ 0, min c₁ c₂, by positivity, by positivity,
    lt_min hc₁ hc₂, ?_⟩
  intro m J hmJ Y _ νY _ x hx hxg hlaw σ hσ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : ∀ y, ∀ a : Fin ((G.V.N - 2) / 2) → ℝ, (∀ i : Fin (G.V.N - 2),
      (hatFrame G.relCocycle (x y) (PS (x y)) *ᵥ a) (Fin.castAdd G.V.r i) = 0) → a = 0 :=
    fun y => hatFrame_transv G.relCocycle (x y) (hPSi (x y))
  have hF : Measurable fun y => Mrel (hatFrame G.relCocycle (x y) (PS (x y))) :=
    measurable_Mrel (measurable_hatFrame G hx hPSm)
  have h1 := hV m J hmJ Y νY x hx hxg hlaw
    (fun y => Mrel (hatFrame G.relCocycle (x y) (PS (x y)))) hF
    (fun y => gramDet_Mrel_pos (hE y))
  set B : Set (unitAreaLocus A) := {x | ∃ v : Fin ((G.V.N - 2) / 2) → ℝ,
      C₂ * Real.exp (ε * m) * eucl (PS x *ᵥ v) < eucl (G.relCocycle.lift x (PS x) *ᵥ v)} with hB
  have h2 : (νY.prod unifStep) {q : Y × ℝ | x q.1 ∈ B} ≤
      ENNReal.ofReal (C₂ * Real.exp (-c₂ * m)) := by
    refine le_trans ?_ (hLT m J)
    rw [← hlaw]
    have e1 : (νY.prod unifStep).map (fun q : Y × ℝ => x q.1) = νY.map x := by
      have e2 : (fun q : Y × ℝ => x q.1) = x ∘ Prod.fst := rfl
      rw [e2, ← Measure.map_map hx measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    have e3 := Measure.le_map_apply (μ := νY.prod unifStep)
      (hx.comp (measurable_fst (β := ℝ))).aemeasurable B
    refine e3.trans (le_of_eq ?_)
    exact congrArg (fun M : Measure (unitAreaLocus A) => M B) e1
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  · rintro ⟨y, b⟩ hq'
    by_contra hno
    rw [mem_union, not_or] at hno
    obtain ⟨n1, n2⟩ := hno
    have n1' : c₀ * Real.exp (2 * ((Λ - ε) * m)) *
        gramDet (Mrel (hatFrame G.relCocycle (x y) (PS (x y)))) ≤
        gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL b) (x y) *
          Mrel (hatFrame G.relCocycle (x y) (PS (x y)))) := not_lt.1 n1
    have n2' : ∀ v : Fin ((G.V.N - 2) / 2) → ℝ, eucl (G.relCocycle.lift (x y) (PS (x y)) *ᵥ v) ≤
        max C₂ 0 * Real.exp (ε * m) * eucl (PS (x y) *ᵥ v) := by
      intro v
      have h3 : ¬ ∃ v : Fin ((G.V.N - 2) / 2) → ℝ, C₂ * Real.exp (ε * m) *
        eucl (PS (x y) *ᵥ v) < eucl (G.relCocycle.lift (x y) (PS (x y)) *ᵥ v) := n2
      rw [not_exists] at h3
      refine (not_lt.1 (h3 v)).trans ?_
      have h4 : 0 ≤ eucl (PS (x y) *ᵥ v) := Real.sqrt_nonneg _
      gcongr
      exact le_max_left _ _
    have hK := Kspace_not_le (hE y) (hσ y) (by omega)
    have h5 := fischer_lower' (by positivity) n2' (hσ y) hK hq
      (colSpan_le_Mrel (hatFrame G.relCocycle (x y) (PS (x y))))
      (Kspace_le_Mrel (hatFrame G.relCocycle (x y) (PS (x y))))
      (fun u hu => relM_mulVec_K (SL2.aSL m * SL2.uSL b) (x y) hu) (by positivity) n1'
    have h6 : gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL b) (x y) * (σ y).1) <
      c₀ / (1 + max C₂ 0 ^ 2) * Real.exp (2 * ((Λ - 2 * ε) * m)) := hq'
    exact absurd h6 (not_lt.2 (vol_num hε.le hm0 (gramDet_nonneg _) h5))
  · refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (Real.exp_pos _).le))) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (exp_add_le hC₁ (le_max_right _ _) hm0)

/-- `∀ᵐ b, b ∈ [-1, 1]` for the uniform law on `[-1, 1]` -/
lemma ae_unifShear_mem : ∀ᵐ a ∂unifShear, a ∈ Icc (-1 : ℝ) 1 := by
  unfold unifShear
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- `∀ᵐ b, b ∈ [-2, 2]` for the uniform law on `[-2, 2]` -/
lemma ae_unifStep_mem' : ∀ᵐ a ∂unifStep, a ∈ Icc (-2 : ℝ) 2 := by
  unfold unifStep
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- the measure of an event in (second shear, (center, first shear)) from its slices -/
theorem prod3_slice_le {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {E : Set (ℝ × (Z × ℝ))} (hE : MeasurableSet E) {B : ℝ≥0∞}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-2 : ℝ) 2, ν {z | (t, (z, b)) ∈ E} ≤ B) :
    (unifShear.prod (ν.prod unifStep)) E ≤ B := by
  rw [Measure.prod_apply hE]
  calc _ ≤ ∫⁻ _t, B ∂unifShear := by
        refine lintegral_mono_ae (ae_unifShear_mem.mono fun t ht => ?_)
        exact prod_slice_le ν unifStep (measurable_prodMk_left hE) ae_unifStep_mem'
          fun b hb => h t ht b hb
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

/-- the forward tail of Lemma 5.5 under the laws `ρ_J`, `R ≤ J` -/
lemma extNormSq_a_tail {ρ : Measure (unitAreaLocus A)} {Λ ε : ℝ}
    (hρ : IsProbabilityMeasure ρ)
    (HA : RelTailsUp G.relCocycle (backwardClass ρ) Λ) {i : ℕ} (hi : i ≤ G.V.N - 2 + G.V.r)
    (hε : 0 < ε) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ R J : ℕ, R ≤ J →
      (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)
        {x | Real.exp (2 * ((Λ + ε) * R)) < extNormSq i (G.relCocycle.M (SL2.aSL R) x)} ≤
        ENNReal.ofReal (C * Real.exp (-c * R)) := by
  obtain ⟨C, c, hc, h⟩ := HA i hi ε hε
  refine ⟨max C 0, c, le_max_right _ _, hc, fun R J hRJ => ?_⟩
  have hsm : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  set ρ' := ρ.map fun x => SL2.aSL (-((J - R : ℕ) : ℝ)) • x with hρ'
  have hpr : IsProbabilityMeasure ρ' :=
    ⟨by rw [hρ', Measure.map_apply (hsm _) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have h1 := h R ρ' ⟨((J - R : ℕ) : ℝ), Nat.cast_nonneg _, rfl⟩
  have e1 : (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) = ρ'.map fun x => SL2.aSL (-(R : ℝ)) • x := by
    rw [hρ', Measure.map_map (hsm _) (hsm _)]
    congr 1; funext x
    change _ = SL2.aSL (-(R : ℝ)) • SL2.aSL (-((J - R : ℕ) : ℝ)) • x
    rw [smul_smul, SL2.aSL_mul, Nat.cast_sub hRJ]
    congr 2; ring
  have hE : MeasurableSet {x : unitAreaLocus A | Real.exp (2 * ((Λ + ε) * R)) <
      extNormSq i (G.relCocycle.M (SL2.aSL R) x)} :=
    measurableSet_lt measurable_const
      ((measurable_extNormSq _ i).comp (measurable_relM G.relCocycle _))
  rw [e1, Measure.map_apply (hsm _) hE]
  refine (measure_mono ?_).trans ((ofReal_measureReal (measure_ne_top ρ' _)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.exp_pos _).le))))
  intro x hx
  have hx' : Real.exp (2 * ((Λ + ε) * R)) <
    extNormSq i (G.relCocycle.M (SL2.aSL R) (SL2.aSL (-(R : ℝ)) • x)) := hx
  have h2 := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hx')).2 hx'
  change (R : ℝ) * (Λ + ε) <
    Real.log (extNormSq i (G.relCocycle.M (SL2.aSL R) (SL2.aSL (-(R : ℝ)) • x))) / 2
  linarith

/-- **the exterior norms of `M(a_R u_s, ·)`, `|s| ≤ 4`, under `ρ_J`**: at most `C e^{2(Λ+ε)R}` off
a set of mass `C e^{-c R}` (Lemma 5.5 and Lemma 5.2, as in the last step of the proof of Lemma
11.5, tex 4724-4730) -/
theorem extNormSq_au_tail {ρ : Measure (unitAreaLocus A)} (hρ : IsProbabilityMeasure ρ)
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) {Λ ε : ℝ}
    (HA : RelTailsUp G.relCocycle (backwardClass ρ) Λ) (HU : ShearTailU G ρ) {i : ℕ}
    (hi : i ≤ G.V.N - 2 + G.V.r) (hε : 0 < ε) :
    ∃ C₅ C c : ℝ, 0 < C₅ ∧ 0 ≤ C ∧ 0 < c ∧ ∀ R J : ℕ, R ≤ J → ∀ s : ℝ, |s| ≤ 4 →
      (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)
        {x | C₅ ^ 2 * Real.exp (2 * ((Λ + ε) * R)) <
          extNormSq i (G.relCocycle.M (SL2.aSL R * SL2.uSL s) x)} ≤
        ENNReal.ofReal (C * Real.exp (-c * R)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := extNormSq_a_tail hρ HA hi (ε := ε / 2) (by positivity)
  obtain ⟨θ, hθ0, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ 4 * ((G.V.N - 2 + G.V.r : ℕ) : ℝ) * θ ≤ ε / 2 := by
    have hn0 : (0 : ℝ) ≤ ((G.V.N - 2 + G.V.r : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨ε / 2 / (4 * ((G.V.N - 2 + G.V.r : ℕ) : ℝ) + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Cu, cu, hcu, hUb⟩ : ∃ Cu cu : ℝ, 0 < cu ∧ ∀ T, HU.bd T = Cu * T ^ (-cu) :=
    ⟨_, _, HU.choose_spec.choose_spec.1, fun T => rfl⟩
  refine ⟨volK G, C₁ + 4 * max Cu 0, min c₁ (cu * θ), volK_pos G, by positivity,
    lt_min hc₁ (by positivity), fun R J hRJ s hs => ?_⟩
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hθR : 0 ≤ θ * R := by positivity
  have hus : Measurable fun x : unitAreaLocus A => SL2.uSL s • x :=
    (continuous_const_smul _).measurable
  have h2 : (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) ((fun x => SL2.uSL s • x) ⁻¹'
      {x | Real.exp (2 * ((Λ + ε / 2) * R)) < extNormSq i (G.relCocycle.M (SL2.aSL R) x)}) ≤
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * R)) := by
    refine (Measure.le_map_apply hus.aemeasurable _).trans ?_
    rw [map_uSL_back hU]
    exact h1 R J hRJ
  have h3 := shBad4_le hU HU J hs (Real.one_le_exp hθR)
  have h5 := tail_add_le (c₁ := c₁) (Cu := Cu) (cu := cu) (θ := θ) (k := 4) hC₁ hR0
  rw [hUb] at h3
  rw [ENNReal.ofReal_ofNat] at h5
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h2 h3).trans h5))
  intro x hx
  by_contra hno
  rw [mem_union, not_or] at hno
  obtain ⟨n1, n2⟩ := hno
  have n1' : extNormSq i (G.relCocycle.M (SL2.aSL R) (SL2.uSL s • x)) ≤
    Real.exp (2 * ((Λ + ε / 2) * R)) := not_lt.1 n1
  have n2' := extNormSq_shear_le hθR n2 i
  have hx' : volK G ^ 2 * Real.exp (2 * ((Λ + ε) * R)) <
    extNormSq i (G.relCocycle.M (SL2.aSL R * SL2.uSL s) x) := hx
  refine absurd hx' (not_lt.2 ?_)
  rw [RelCocycle.M_mul]
  refine (extNormSq_mul_le _ _).trans ((mul_le_mul n1' n2' (extNormSq_nonneg _)
    (Real.exp_pos _).le).trans ?_)
  rw [← volK, mul_pow, ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  have h9 := mul_le_mul_of_nonneg_right hθε hR0
  rw [Nat.cast_ofNat]
  linarith

lemma dot_self_nonneg'' {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- the frame `[p₀ | y]` of an admissible triple has squared volume at most `1` -/
lemma gramDet_struct_le {n q : ℕ} {t : Trip n q} (ht : Struct t) :
    gramDet (snocCol t.1 t.2.2) ≤ 1 := by
  obtain ⟨h1, -, -, h2, -⟩ := ht
  refine (gramDet_snocCol_le _ _).trans ?_
  rw [h1, one_mul]
  have h3 : eucl t.2.2 ≤ 1 := by
    have : 0 ≤ eucl t.2.1 := Real.sqrt_nonneg _
    linarith
  have h4 := (eucl_le_iff _ zero_le_one).1 h3
  rwa [one_pow] at h4

/-- the transport of the visit after the time `N` and the second shear -/
lemma relM_two_steps (x : unitAreaLocus A) (N m : ℕ) (t b : ℝ) :
    G.relCocycle.M (SL2.aSL N * SL2.uSL t) ((SL2.aSL (m : ℝ) * SL2.uSL b) • x) *
      G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) x =
    G.relCocycle.M (SL2.aSL ((N + m : ℕ) : ℝ) * SL2.uSL (Real.exp (-2 * (m : ℝ)) * t + b)) x := by
  rw [← RelCocycle.M_mul]
  congr 1
  rw [mul_assoc, ← mul_assoc (SL2.uSL t), rb_uSL_mul_aSL, mul_assoc, SL2.uSL_mul, ← mul_assoc,
    rb_aSL_mul_aSL, Nat.cast_add]

/-- measurability of an event on the exterior norms, for any measurable matrices -/
lemma measurableSet_extNormSq_gt {W : Type*} [MeasurableSpace W] {n : ℕ} (i : ℕ)
    {T : W → Matrix (Fin n) (Fin n) ℝ} (hT : Measurable T) (k : ℝ) :
    MeasurableSet {w | k < extNormSq i (T w)} :=
  measurableSet_lt measurable_const ((measurable_extNormSq _ i).comp hT)

/-- the tested volume of the visit from the exterior norm of the transport -/
lemma upper_pointwise {x : unitAreaLocus A} {N m : ℕ} {t b C₅ v : ℝ} (hC₅ : 0 < C₅)
    (hno : extNormSq (qP (G.V.N - 2) G.V.r + 1) (G.relCocycle.M (SL2.aSL ((N + m : ℕ) : ℝ) *
      SL2.uSL (Real.exp (-2 * (m : ℝ)) * t + b)) x) ≤ C₅ ^ 2 * Real.exp (2 * v))
    {d : ℕ} (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2))
    {σ : Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)} (hσ : Struct σ) :
    Real.sqrt (gramDet (blk eV (G.relCocycle.M (SL2.aSL N * SL2.uSL t)
        ((SL2.aSL (m : ℝ) * SL2.uSL b) • x)) *
      blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) x) *
      snocCol (augM eV σ.1) (embV eV σ.2.2))) ≤ C₅ * Real.exp v := by
  rw [← blk_mul, relM_two_steps, gramDet_blk_snoc]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  refine (gramDet_mul_le_extNormSq _ _).trans ?_
  refine (mul_le_mul hno (gramDet_struct_le hσ) (gramDet_nonneg _) (by positivity)).trans ?_
  rw [mul_one, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]

lemma shear_le_four {m : ℕ} {t b : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-2 : ℝ) 2) :
    |Real.exp (-2 * (m : ℝ)) * t + b| ≤ 4 := by
  have h1 : Real.exp (-2 * (m : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have h2 := Real.exp_pos (-2 * (m : ℝ))
  have h3 : |Real.exp (-2 * (m : ℝ)) * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos h2]
    exact (mul_le_mul h1 (abs_le.2 ht) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have h4 : |b| ≤ 2 := abs_le.2 hb
  exact (abs_add_le _ _).trans (by linarith)

/-- the transports at a measurable center and a measurable shear -/
lemma measurable_M_at {W : Type*} [MeasurableSpace W] {s : W → ℝ} {x : W → unitAreaLocus A}
    (hs : Measurable s) (hx : Measurable x) (R : ℝ) :
    Measurable fun w => G.relCocycle.M (SL2.aSL R * SL2.uSL (s w)) (x w) := by
  have h := (measurable_M_joint G R).comp (hs.prodMk hx)
  exact h

set_option maxHeartbeats 1000000 in
/-- **the upper volume bound of Lemma 11.5 (`H4`)** (tex 4724-4730): off a set of exponentially
small mass, `|∧ M(a_{Lm} u_s)(p₀ ∧ y)| ≤ C₅ e^{(Λ+ε)Lm}` for all admissible triples. -/
theorem vol_upper_visit {ρ : Measure (unitAreaLocus A)} (hρ : IsProbabilityMeasure ρ)
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) {Λ ε : ℝ} (hr : 1 ≤ G.V.r)
    (HA : RelTailsUp G.relCocycle (backwardClass ρ) Λ) (HU : ShearTailU G ρ) (hε : 0 < ε) :
    ∃ C₅ C c : ℝ, 0 < C₅ ∧ 0 ≤ C ∧ 0 < c ∧ ∀ (N m J : ℕ), N + m ≤ J →
      ∀ (Y : Type) [MeasurableSpace Y] (νY : Measure Y) [IsProbabilityMeasure νY]
      (x : Y → unitAreaLocus A), Measurable x →
      νY.map x = (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∀ {d : ℕ} (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2))
      (σ : Y → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)), (∀ y, Struct (σ y)) →
      (unifShear.prod (νY.prod unifStep)) {p : ℝ × (Y × ℝ) |
        ¬ (Real.sqrt (gramDet (blk eV (G.relCocycle.M (SL2.aSL N * SL2.uSL p.1)
            ((SL2.aSL (m : ℝ) * SL2.uSL p.2.2) • x p.2.1)) *
          blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL p.2.2) (x p.2.1)) *
          snocCol (augM eV (σ p.2.1).1) (embV eV (σ p.2.1).2.2)))
        ≤ C₅ * Real.exp ((Λ + ε) * (N + m : ℕ)))} ≤
        ENNReal.ofReal (C * Real.exp (-c * (N + m : ℕ))) := by
  have hq : qP (G.V.N - 2) G.V.r + 1 ≤ G.V.N - 2 + G.V.r := by unfold qP; omega
  obtain ⟨C₅, C, c, hC₅, hC, hc, h⟩ := extNormSq_au_tail hρ hU HA HU hq hε
  refine ⟨C₅, C, c, hC₅, hC, hc, ?_⟩
  intro N m J hJ Y _ νY _ x hx hlaw d eV σ hσ
  have hE := measurableSet_extNormSq_gt (qP (G.V.N - 2) G.V.r + 1)
    (measurable_M_at (G := G) (W := ℝ × (Y × ℝ))
      (s := fun p => Real.exp (-2 * (m : ℝ)) * p.1 + p.2.2) (x := fun p => x p.2.1)
      ((measurable_fst.const_mul _).add (measurable_snd.comp measurable_snd))
      (hx.comp (measurable_fst.comp measurable_snd)) ((N + m : ℕ) : ℝ))
    (C₅ ^ 2 * Real.exp (2 * ((Λ + ε) * (N + m : ℕ))))
  refine (measure_mono ?_).trans (prod3_slice_le νY hE fun t ht b hb => ?_)
  · rintro ⟨t, y, b⟩ hp
    by_contra hno
    exact hp (upper_pointwise hC₅ (not_lt.1 hno) eV (hσ y))
  · have h2 := h (N + m) J hJ _ (shear_le_four (m := m) ht hb)
    rw [← hlaw] at h2
    exact (Measure.le_map_apply hx.aemeasurable _).trans h2

/-- **the backward norms of the relative cocycle grow at most at the rate `1 + ε`** (Lemma 5.5 in
degree one, abstract form `RelCocycle.ext_norm_bound`), for all earlier laws -/
def InvTail (G : Cover (g := g) (κ := κ) μ) (ρ : Measure (unitAreaLocus A)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ l J : ℕ,
    (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)
      {x | Real.exp (2 * ((1 + ε) * l)) < extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)} ≤
      ENNReal.ofReal (C * Real.exp (-c * l))

lemma one_le_volK (G : Cover (g := g) (κ := κ) μ) : 1 ≤ volK G := by
  unfold volK
  have h1 : (1 : ℝ) ≤ 2 ^ (G.V.N - 2 + G.V.r) := one_le_pow₀ one_le_two
  have h2 : (1 : ℝ) ≤ ((G.V.N - 2 + G.V.r).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  have h3 : (1 : ℝ) ≤ (((G.V.N - 2 + G.V.r : ℕ) : ℝ) + 1) ^ (4 * (G.V.N - 2 + G.V.r)) :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ ((G.V.N - 2 + G.V.r : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  exact one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 h3)

/-- the inverse transport of the first interval through the backward transport and a shear -/
lemma relM_inv_step (x : unitAreaLocus A) (m : ℕ) (b : ℝ) :
    (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) x)⁻¹ =
      G.relCocycle.M (SL2.uSL (-b)) (SL2.uSL b • x) *
        G.relCocycle.M (SL2.aSL (-(m : ℝ))) ((SL2.aSL (m : ℝ) * SL2.uSL b) • x) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.mul_assoc, ← RelCocycle.M_mul, ← mul_assoc, SL2.aSL_mul, neg_add_cancel,
    SL2.aSL_zero, one_mul, ← RelCocycle.M_mul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero,
    RelCocycle.M_one]

lemma eucl_mulVec_le_ext {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    eucl (X *ᵥ w) ≤ Real.sqrt (extNormSq 1 X) * eucl w := by
  have hg : ∀ u : Fin n → ℝ, gramDet (Matrix.of fun i (_ : Fin 1) => u i) = u ⬝ᵥ u := fun u => by
    rw [gramDet, Matrix.det_fin_one]
    simp [Matrix.mul_apply, dotProduct]
  have hm : X * (Matrix.of fun i (_ : Fin 1) => w i) =
      Matrix.of fun i (_ : Fin 1) => (X *ᵥ w) i := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h := gramDet_mul_le_extNormSq (l := 1) X (Matrix.of fun i (_ : Fin 1) => w i)
  rw [hm, hg, hg] at h
  rw [eucl, eucl, ← Real.sqrt_mul (extNormSq_nonneg _)]
  exact Real.sqrt_le_sqrt h

lemma blk_one {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) : blk e (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  have h : extMat (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin 2) (Fin k) ℝ) = 1 := by
    ext i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => rw [extMat_castAdd_castAdd]; simp [Matrix.one_apply]
      | right j => rw [extMat_castAdd_natAdd]; simp [Matrix.one_apply, Fin.ext_iff]; omega
    | right i =>
      induction j using Fin.addCases with
      | left j => rw [extMat_natAdd_castAdd]; simp [Matrix.one_apply, Fin.ext_iff]; omega
      | right j => rw [extMat_natAdd_natAdd]; simp [Matrix.one_apply]
  rw [blk, h, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- from the inverse on `𝓑` to the lower bound of `M ⊕ 1₂` -/
lemma eucl_le_blk {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsUnit M.det) {B : ℝ} (hB : 1 ≤ B) (h : extNormSq 1 M⁻¹ ≤ B ^ 2) (v : Fin d → ℝ) :
    eucl v ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * B * eucl (blk e M *ᵥ v) := by
  have h0 : ∀ X : Matrix (Fin k) (Fin k) ℝ, extNormSq 0 X ≤ 1 := fun X =>
    extNormSq_le_of_forall zero_le_one fun P => by simp [gramDet]
  have h1 : Real.sqrt (extNormSq 1 (blk e M⁻¹)) ≤ (((k + 2).choose 1 : ℕ) : ℝ) ^ 2 * B := by
    refine sqrt_extNormSq_blk_le e M⁻¹ (by linarith) fun b _ hb _ => ?_
    interval_cases b
    · exact (Real.sqrt_le_sqrt (h0 _)).trans (by rwa [Real.sqrt_one])
    · exact Real.sqrt_le_iff.2 ⟨by linarith, h⟩
  have h2 : blk e M⁻¹ *ᵥ (blk e M *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← blk_mul, Matrix.nonsing_inv_mul _ hM, blk_one, Matrix.one_mulVec]
  have h3 := eucl_mulVec_le_ext (blk e M⁻¹) (blk e M *ᵥ v)
  rw [h2] at h3
  rw [Nat.choose_one_right] at h1
  exact h3.trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))

set_option maxHeartbeats 1000000 in
/-- one slice of the inverse bound -/
lemma inv_slice {ρ : Measure (unitAreaLocus A)} [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (HU : ShearTailU G ρ)
    (HI : InvTail G ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ m J : ℕ, m ≤ J → ∀ b : ℝ, |b| ≤ 4 →
      (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)
        {x | (volK G * Real.exp ((1 + ε) * m)) ^ 2 <
          extNormSq 1 (G.relCocycle.M (SL2.aSL m * SL2.uSL b) x)⁻¹} ≤
        ENNReal.ofReal (C * Real.exp (-c * m)) := by
  obtain ⟨C₁, c₁, hc₁, h1⟩ := HI (ε / 2) (by positivity)
  obtain ⟨θ, hθ0, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ 4 * ((G.V.N - 2 + G.V.r : ℕ) : ℝ) * θ ≤ ε / 2 := by
    have hn0 : (0 : ℝ) ≤ ((G.V.N - 2 + G.V.r : ℕ) : ℝ) := Nat.cast_nonneg _
    refine ⟨ε / 2 / (4 * ((G.V.N - 2 + G.V.r : ℕ) : ℝ) + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Cu, cu, hcu, hUb⟩ : ∃ Cu cu : ℝ, 0 < cu ∧ ∀ T, HU.bd T = Cu * T ^ (-cu) :=
    ⟨_, _, HU.choose_spec.choose_spec.1, fun T => rfl⟩
  refine ⟨max C₁ 0 + 4 * max Cu 0, min c₁ (cu * θ), by positivity,
    lt_min hc₁ (by positivity), fun m J hmJ b hb => ?_⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hθm : 0 ≤ θ * m := by positivity
  have hsm : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  have h2 : (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x)
      ((fun x => (SL2.aSL (m : ℝ) * SL2.uSL b) • x) ⁻¹'
      {x | Real.exp (2 * ((1 + ε / 2) * m)) <
        extNormSq 1 (G.relCocycle.M (SL2.aSL (-(m : ℝ))) x)}) ≤
      ENNReal.ofReal (max C₁ 0 * Real.exp (-c₁ * m)) := by
    refine (Measure.le_map_apply (hsm _).aemeasurable _).trans ?_
    rw [map_aSL_uSL_back hU hmJ]
    exact (h1 m (J - m)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have h3 : (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) ((fun x => SL2.uSL b • x) ⁻¹'
      shBad G (-b) ((((G.V.N - 2 + G.V.r : ℕ) + 1 : ℝ) * Real.exp (θ * m)) ^ 4)) ≤
      4 * ENNReal.ofReal (HU.bd (Real.exp (θ * m))) := by
    refine (Measure.le_map_apply (hsm _).aemeasurable _).trans ?_
    rw [map_uSL_back hU]
    exact shBad4_le hU HU J (by rwa [abs_neg]) (Real.one_le_exp hθm)
  have h5 := tail_add_le (c₁ := c₁) (Cu := Cu) (cu := cu) (θ := θ) (k := 4)
    (le_max_right C₁ 0) hm0
  rw [hUb] at h3
  rw [ENNReal.ofReal_ofNat] at h5
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h2 h3).trans h5))
  intro x hx
  by_contra hno
  rw [mem_union, not_or] at hno
  obtain ⟨n1, n2⟩ := hno
  have n1' : extNormSq 1 (G.relCocycle.M (SL2.aSL (-(m : ℝ)))
    ((SL2.aSL (m : ℝ) * SL2.uSL b) • x)) ≤ Real.exp (2 * ((1 + ε / 2) * m)) := not_lt.1 n1
  have n2' := extNormSq_shear_le hθm n2 1
  have hx' : (volK G * Real.exp ((1 + ε) * m)) ^ 2 <
    extNormSq 1 (G.relCocycle.M (SL2.aSL m * SL2.uSL b) x)⁻¹ := hx
  refine absurd hx' (not_lt.2 ?_)
  rw [relM_inv_step]
  refine (extNormSq_mul_le _ _).trans ((mul_le_mul n2' n1' (extNormSq_nonneg _)
    (sq_nonneg _)).trans ?_)
  rw [← volK, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_assoc,
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  have h9 := mul_le_mul_of_nonneg_right hθε hm0
  rw [Nat.cast_ofNat]
  linarith

/-- **the second bound of `H1` (the inverse of the transport of the first interval)**, tex 4712:
`|x| ≤ K e^{(1+ε)m} |T₁ x|` for all `x`, off a set of exponentially small mass -/
theorem inv_visit {ρ : Measure (unitAreaLocus A)} [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (HU : ShearTailU G ρ)
    (HI : InvTail G ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K C c : ℝ, 0 < K ∧ 0 ≤ C ∧ 0 < c ∧ ∀ (m J : ℕ), m ≤ J →
      ∀ (Y : Type) [MeasurableSpace Y] (νY : Measure Y) [IsProbabilityMeasure νY]
      (x : Y → unitAreaLocus A), Measurable x →
      νY.map x = (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∀ {d : ℕ} (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)),
      (νY.prod unifStep) {q : Y × ℝ | ¬ ∀ v, eucl v ≤ K * Real.exp ((1 + ε) * m) *
        eucl (blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL q.2) (x q.1)) *ᵥ v)} ≤
        ENNReal.ofReal (C * Real.exp (-c * m)) := by
  obtain ⟨C, c, hC, hc, h⟩ := inv_slice hU HU HI hε
  have hK := one_le_volK G
  refine ⟨((G.V.N - 2 + G.V.r + 2 : ℕ) : ℝ) ^ 2 * volK G, C, c, by positivity, hC, hc, ?_⟩
  intro m J hmJ Y _ νY _ x hx hlaw d eV
  have hT : Measurable fun q : Y × ℝ =>
      (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL q.2) (x q.1))⁻¹ :=
    StageGraphObjs.measurable_inv_gen.comp (measurable_M_at (G := G) (W := Y × ℝ)
      (s := fun q => q.2) (x := fun q => x q.1) measurable_snd (hx.comp measurable_fst) (m : ℝ))
  have hE := measurableSet_extNormSq_gt 1 hT ((volK G * Real.exp ((1 + ε) * m)) ^ 2)
  refine (measure_mono ?_).trans (prod_slice_le νY unifStep hE ae_unifStep_mem' fun b hb => ?_)
  · rintro ⟨y, b⟩ hq
    by_contra hno
    refine hq fun v => ?_
    have h1 : 1 ≤ volK G * Real.exp ((1 + ε) * m) :=
      one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by positivity))
    have h2 := eucl_le_blk eV (isUnit_det_relM G _ _) h1 (not_lt.1 hno) v
    rwa [← mul_assoc] at h2
  · have h2 := h m J hmJ b (by have : |b| ≤ 2 := abs_le.2 hb; linarith)
    rw [← hlaw] at h2
    exact (Measure.le_map_apply hx.aemeasurable _).trans h2

/-- the points `a_R u_s x` at a measurable shear and a measurable center -/
lemma measurable_au_at {W : Type*} [MeasurableSpace W] {s : W → ℝ} {x : W → unitAreaLocus A}
    (hs : Measurable s) (hx : Measurable x) (R : ℝ) :
    Measurable fun w => (SL2.aSL R * SL2.uSL (s w)) • x w := by
  have h := (measurable_au (g := g) (κ := κ) (A := A) R).comp (hs.prodMk hx)
  exact h

/-! ## 6. The walk space, the reading map and the moments of one visit -/

/-- the walk space of a visit: the good (single-branch) points -/
abbrev Zg (G : Cover (g := g) (κ := κ) μ) : Type := {x : unitAreaLocus A // x ∈ G.good}

/-- the law of the walk: `ρ_J` read on the good points -/
noncomputable def nuG (G : Cover (g := g) (κ := κ) μ) (ρ : Measure (unitAreaLocus A)) (J : ℕ) :
    Measure (Zg G) :=
  (ρ.map fun x => SL2.aSL (-(J : ℝ)) • x).comap Subtype.val

lemma map_nuG {ρ : Measure (unitAreaLocus A)} (hgood : ∀ᵐ x ∂ρ, x ∈ G.good) (J : ℕ) :
    (nuG G ρ J).map Subtype.val = ρ.map fun x => SL2.aSL (-(J : ℝ)) • x := by
  have hm := Sheets717.measurableSet_good (G := G)
  rw [nuG, map_comap_subtypeVal hm, Measure.restrict_eq_self_of_ae_mem]
  refine (ae_map_iff (continuous_const_smul _).measurable.aemeasurable hm).2 ?_
  exact hgood.mono fun x hx => (G.smul_mem_good_iff _ _).2 hx

lemma prob_nuG {ρ : Measure (unitAreaLocus A)} [IsProbabilityMeasure ρ]
    (hgood : ∀ᵐ x ∂ρ, x ∈ G.good) (J : ℕ) : IsProbabilityMeasure (nuG G ρ J) := by
  refine ⟨?_⟩
  have h : (nuG G ρ J).map Subtype.val univ = 1 := by
    rw [map_nuG hgood, Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]
  rwa [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ] at h

/-- `SL(2,ℝ)` acts on the good points -/
def actG (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (z : Zg G) : Zg G :=
  ⟨h • z.1, (G.smul_mem_good_iff h z.1).2 z.2⟩

lemma qP_succ (hr : 1 ≤ G.V.r) :
    (G.V.N - 2) / 2 + G.V.r = qP (G.V.N - 2) G.V.r + 1 := by unfold qP; omega

/-- the frame of the plane `a_m u_b · (p₀ ∧ (x + b y))` read by the second interval -/
noncomputable def frG (hr : 1 ≤ G.V.r) (m : ℕ) (t : Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r))
    (z : unitAreaLocus A) (b : ℝ) : Fr0 G :=
  (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) z *
    snocCol t.1 (t.2.1 + b • t.2.2)).submatrix id (finCongr (qP_succ hr))

lemma colSpan_submatrix_finCongr {n a c : ℕ} (F : Matrix (Fin n) (Fin c) ℝ) (h : a = c) :
    colSpan (F.submatrix id (finCongr h)) = colSpan F := by
  subst h; rfl

lemma gramDet_frG_pos (hr : 1 ≤ G.V.r) (m : ℕ)
    {t : Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)} (ht : Struct t)
    (z : unitAreaLocus A) (b : ℝ) : 0 < gramDet (frG hr m t z b) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := ht
  rw [frG, gramDet_submatrix_finCongr]
  refine gramDet_mul_left_pos (isUnit_det_relM G _ _) ((gramDet_pos_iff _).1 ?_)
  have ho : t.1ᵀ *ᵥ (t.2.1 + b • t.2.2) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, h2, h3, smul_zero, add_zero]
  rw [gramDet_snocCol_of_orth _ _ ho, h1, one_mul]
  exact lt_of_le_of_ne (dot_self_nonneg'' _) (Ne.symm (dotProduct_self_eq_zero.not.2 (h5 b)))

/-- the reading map of a visit -/
noncomputable def phiG (I : FlatInputs G) (hr : 1 ≤ G.V.r) (m : ℕ)
    (σ : Zg G → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) (q : Zg G × ℝ) :
    Wk I ((G.V.N - 2) / 2 + G.V.r) :=
  wkOf G (d0_le G) I ((SL2.aSL (m : ℝ) * SL2.uSL q.2) • q.1.1) (frG hr m (σ q.1) q.1.1 q.2)

lemma measurable_phiG (I : FlatInputs G) (hr : 1 ≤ G.V.r) (m : ℕ)
    {σ : Zg G → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)} (hσ : Measurable σ) :
    Measurable (phiG I hr m σ) := by
  have hz : Measurable fun q : Zg G × ℝ => q.1.1 := measurable_subtypeVal.comp measurable_fst
  have h1 : Measurable fun q : Zg G × ℝ => (SL2.aSL (m : ℝ) * SL2.uSL q.2) • q.1.1 := by
    exact measurable_au_at (W := Zg G × ℝ) (s := fun q => q.2) (x := fun q => q.1.1)
      measurable_snd hz m
  have hs : Measurable fun q : Zg G × ℝ => σ q.1 := hσ.comp measurable_fst
  have hv : Measurable fun q : Zg G × ℝ => (σ q.1).2.1 + q.2 • (σ q.1).2.2 :=
    (measurable_fst.comp (measurable_snd.comp hs)).add
      (measurable_snd.smul (measurable_snd.comp (measurable_snd.comp hs)))
  have h2 : Measurable fun q : Zg G × ℝ => frG hr m (σ q.1) q.1.1 q.2 := by
    have hsn : Measurable fun p : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin (qP (G.V.N - 2) G.V.r)) ℝ ×
        (Fin (G.V.N - 2 + G.V.r) → ℝ) => snocCol p.1 p.2 :=
      (continuous_snocCol' continuous_fst continuous_snd).measurable
    have h3 := measurable_matrix_mul (measurable_M_at (G := G) (W := Zg G × ℝ) (s := fun q => q.2)
      (x := fun q => q.1.1) measurable_snd hz (m : ℝ))
      (hsn.comp ((measurable_fst.comp hs).prodMk hv))
    refine Measurable.of_eval_matrix _ fun i j => ?_
    exact h3.eval_matrix (i := i) (j := finCongr (qP_succ hr) j)
  exact (measurable_wkOf G (d0_le G) I).comp (h1.prodMk h2)

/-- **`hread`**: the plane of the walk point is the plane of the pencil after the first interval -/
lemma read_phiG (I : FlatInputs G) (hr : 1 ≤ G.V.r) (m : ℕ)
    (σ : Zg G → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) (z : Zg G) (b : ℝ)
    (ht : Struct (σ z)) : ∃ w : G.Mt × GrV G ((G.V.N - 2) / 2 + G.V.r),
      RelBundle.mk I _ w = (phiG I hr m σ (z, b)).1 ∧ planeInBR G w ∧
      G.pr w.1 = (SL2.aSL (m : ℝ) * SL2.uSL b) • z.1 ∧
      colSpan (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) z.1 *
        snocCol (σ z).1 ((σ z).2.1 + b • (σ z).2.2)) = readR G w := by
  have hg : (SL2.aSL (m : ℝ) * SL2.uSL b) • z.1 ∈ G.good := (G.smul_mem_good_iff _ _).2 z.2
  refine ⟨ptOf G (d0_le G) ((SL2.aSL (m : ℝ) * SL2.uSL b) • z.1) (frG hr m (σ z) z.1 b), rfl,
    planeInBR_ptOf G _ _ _, G.pr_sec _ hg.2, ?_⟩
  rw [← readR_ptOf G (d0_le G) hg (gramDet_frG_pos hr m ht z.1 b), frG,
    colSpan_submatrix_finCongr]

/-- the integral over (second shear, (center, first shear)) from its slices -/
theorem lintegral3_le {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {f : ℝ × (Z × ℝ) → ℝ≥0∞} (hf : Measurable f) {B : ℝ≥0∞}
    (h : ∀ t b : ℝ, ∫⁻ z, f (t, (z, b)) ∂ν ≤ B) :
    ∫⁻ ω, f ω ∂(unifShear.prod (ν.prod unifStep)) ≤ B := by
  rw [lintegral_prod _ hf.aemeasurable]
  calc _ ≤ ∫⁻ _t : ℝ, B ∂unifShear := by
        refine lintegral_mono fun t => ?_
        have hft : Measurable fun q : Z × ℝ => f (t, q) := hf.comp measurable_prodMk_left
        change ∫⁻ q, f (t, q) ∂(ν.prod unifStep) ≤ B
        rw [lintegral_prod_symm' _ hft]
        calc _ ≤ ∫⁻ _b : ℝ, B ∂unifStep := lintegral_mono fun b => h t b
          _ = B := by rw [lintegral_const, measure_univ, mul_one]
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

/-- the integral of a function of the end point of the second interval -/
lemma mom_phiG' {ρ : Measure (unitAreaLocus A)} [IsProbabilityMeasure ρ]
    (hgood : ∀ᵐ x ∂ρ, x ∈ G.good)
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) {f : unitAreaLocus A → ℝ≥0∞}
    {Mm : ℝ≥0∞} (hf : Measurable f)
    (hmom : ∀ M : ℕ, ∫⁻ x, f x ∂(ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ Mm)
    {N m J : ℕ} (hJ : N + m ≤ J) :
    ∫⁻ ω : ℝ × (Zg G × ℝ), f ((SL2.aSL N * SL2.uSL ω.1) •
      (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1)
      ∂(unifShear.prod ((nuG G ρ J).prod unifStep)) ≤ Mm := by
  have := prob_nuG hgood J
  have h1 : Measurable fun ω : ℝ × (Zg G × ℝ) => (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1 :=
    measurable_au_at (W := ℝ × (Zg G × ℝ)) (s := fun ω => ω.2.2) (x := fun ω => ω.2.1.1)
      (measurable_snd.comp measurable_snd)
      (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)) m
  have h2 : Measurable fun ω : ℝ × (Zg G × ℝ) => (SL2.aSL (N : ℝ) * SL2.uSL ω.1) •
      (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1 :=
    measurable_au_at (W := ℝ × (Zg G × ℝ)) (s := fun ω => ω.1)
      (x := fun ω => (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1) measurable_fst h1 N
  have hsm : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  refine lintegral3_le (nuG G ρ J) (hf.comp h2) fun t b => ?_
  have e1 := lintegral_map (μ := nuG G ρ J) (hf.comp (hsm (SL2.aSL (N : ℝ) * SL2.uSL t)
    |>.comp (hsm (SL2.aSL (m : ℝ) * SL2.uSL b)))) measurable_subtypeVal
  have e2 := lintegral_map (μ := (nuG G ρ J).map Subtype.val)
    (hf.comp (hsm (SL2.aSL (N : ℝ) * SL2.uSL t))) (hsm (SL2.aSL (m : ℝ) * SL2.uSL b))
  have e3 := lintegral_map (μ := ((nuG G ρ J).map Subtype.val).map
    fun x => (SL2.aSL (m : ℝ) * SL2.uSL b) • x) hf (hsm (SL2.aSL (N : ℝ) * SL2.uSL t))
  have e4 := e3.trans (e2.trans e1)
  rw [map_nuG hgood, map_aSL_uSL_back hU (by omega : m ≤ J),
    map_aSL_uSL_back hU (by omega : N ≤ J - m)] at e4
  exact e4.symm.le.trans (hmom _)

/-- **`hmom`**: the systole moment at the end of the second interval -/
lemma mom_phiG {ρ : Measure (unitAreaLocus A)} [IsProbabilityMeasure ρ]
    (hgood : ∀ᵐ x ∂ρ, x ∈ G.good)
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) {ℓ : unitAreaLocus A → ℝ} {p : ℝ}
    {Mm : ℝ≥0∞} (hℓ : Measurable ℓ)
    (hmom : ∀ M : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓ x))
      ∂(ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ Mm) {N m J : ℕ} (hJ : N + m ≤ J) :
    ∫⁻ ω : ℝ × (Zg G × ℝ), ENNReal.ofReal (Real.exp (p * ℓ ((SL2.aSL N * SL2.uSL ω.1) •
      (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1)))
      ∂(unifShear.prod ((nuG G ρ J).prod unifStep)) ≤ Mm :=
  mom_phiG' (f := fun x => ENNReal.ofReal (Real.exp (p * ℓ x))) hgood hU
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hℓ.const_mul p))) hmom hJ

/-- **`hCz`**: the constant of the star norm at the end point of the second interval -/
lemma cz_phiG (RW : RelWalk G) (hr : 1 ≤ G.V.r) {ℓ : unitAreaLocus A → ℝ} {C₀ q : ℝ}
    (hC₀ : 0 < C₀) (hCz : ∀ x, RW.SI.Cz x ≤ C₀ * Real.exp (q * ℓ x)) (N m : ℕ)
    (σ : Zg G → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) (ω : ℝ × (Zg G × ℝ)) :
    Real.log (RW.SI.Cz (proj RW.FI _ ((SL2.aSL (N : ℝ) * SL2.uSL ω.1) •
      (phiG RW.FI hr m σ ω.2).1))) ≤ Real.log C₀ + q * ℓ ((SL2.aSL N * SL2.uSL ω.1) •
      (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1) := by
  have hg : (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1 ∈ G.good :=
    (G.smul_mem_good_iff _ _).2 ω.2.1.2
  have h1 : proj RW.FI _ (phiG RW.FI hr m σ ω.2).1 =
      (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1 :=
    projW_wkOf (d0_le G) RW.FI hg _
  have h2 : 0 < RW.SI.Cz ((SL2.aSL (N : ℝ) * SL2.uSL ω.1) •
      projW RW.FI _ (phiG RW.FI hr m σ ω.2)) := Cz_pos RW _ _
  have h2' : 0 < RW.SI.Cz ((SL2.aSL (N : ℝ) * SL2.uSL ω.1) •
      proj RW.FI _ (phiG RW.FI hr m σ ω.2).1) := h2
  rw [proj_smul]
  rw [h1] at h2' ⊢
  refine (Real.log_le_log h2' (hCz _)).trans (le_of_eq ?_)
  rw [Real.log_mul hC₀.ne' (Real.exp_pos _).ne', Real.log_exp]

/-! ## 7. Assembly of the inputs of Lemma 11.5 at a visit -/

/-- the transports `M ⊕ 1₂` of the visit on the good points -/
noncomputable def trG {d : ℕ} (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (h : SL(2, ℝ))
    (z : Zg G) : Matrix (Fin d) (Fin d) ℝ := blk eV (G.relCocycle.M h z.1)

lemma trG_mul {d : ℕ} (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (h k : SL(2, ℝ)) (z : Zg G) :
    trG eV (h * k) z = trG eV h (actG G k z) * trG eV k z := by
  rw [trG, trG, trG, ← blk_mul]
  exact congrArg _ (G.relCocycle.M_mul h k z.1)

lemma measurable_blk {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) :
    Measurable (blk e : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have h : Measurable fun M : Matrix (Fin k) (Fin k) ℝ =>
      extMat M (0 : Matrix (Fin 2) (Fin k) ℝ) := by
    refine Measurable.of_eval_matrix _ fun i j => ?_
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simp only [extMat_castAdd_castAdd]; exact measurable_id.eval_matrix
      | right j => simp only [extMat_castAdd_natAdd]; exact measurable_const
    | right i =>
      induction j using Fin.addCases with
      | left j => simp only [extMat_natAdd_castAdd]; exact measurable_const
      | right j => simp only [extMat_natAdd_natAdd]; exact measurable_const
  exact Measurable.of_eval_matrix _ fun i j => h.eval_matrix (i := e i) (j := e j)

lemma measurable_trG {d : ℕ} (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (R : ℝ) :
    Measurable fun q : Zg G × ℝ => trG eV (SL2.aSL R * SL2.uSL q.2) q.1 :=
  (measurable_blk eV).comp (measurable_M_at (G := G) (W := Zg G × ℝ) (s := fun q => q.2)
    (x := fun q => q.1.1) measurable_snd (measurable_subtypeVal.comp measurable_fst) R)

/-- the two halves of `H1` together, for the law with the unused second shear -/
lemma h1_of_halves {ν : Measure (Zg G)} [IsProbabilityMeasure ν] {d m : ℕ}
    (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) {B K Ea Eb : ℝ} (hEa : 0 ≤ Ea) (hEb : 0 ≤ Eb)
    (σ : Zg G → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r))
    (h1 : (ν.prod unifStep) {q : Zg G × ℝ | gramDet (G.relCocycle.M
      (SL2.aSL (m : ℝ) * SL2.uSL q.2) q.1.1 * (σ q.1).1) < B} ≤ ENNReal.ofReal Ea)
    (h2 : (ν.prod unifStep) {q : Zg G × ℝ | ¬ ∀ v, eucl v ≤ K *
      eucl (blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL q.2) q.1.1) *ᵥ v)} ≤
        ENNReal.ofReal Eb) :
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Zg G × ℝ) |
      ¬ (B ≤ gramDet (blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL p.2.2) p.2.1.1) *
          augM eV (σ p.2.1).1) ∧
        ∀ x, eucl x ≤ K * eucl (blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL p.2.2)
          p.2.1.1) *ᵥ x))} ≤ ENNReal.ofReal (Ea + Eb) := by
  rw [ENNReal.ofReal_add hEa hEb]
  refine le_trans ?_ (add_le_add h1 h2)
  refine le_trans ?_ (measure_union_le _ _)
  refine le_trans (measure_mono ?_) (prod_ignore_le ν _)
  rintro ⟨t, z, b⟩ hp
  by_contra hno
  have n1 : ¬ gramDet (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) z.1 * (σ z).1) < B :=
    fun h => hno (Or.inl h)
  have n2 : ∀ v, eucl v ≤ K * eucl (blk eV (G.relCocycle.M
      (SL2.aSL (m : ℝ) * SL2.uSL b) z.1) *ᵥ v) := not_not.1 fun h => hno (Or.inr h)
  refine hp ⟨?_, n2⟩
  change B ≤ gramDet (blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) z.1) *
    augM eV (σ z).1)
  rw [blk_mul_augM, gramDet_augM]
  exact not_lt.1 n1

/-- **The inputs of Lemma 11.5 at a visit, constructed**.  What is read: constants with the four
probability bounds `hV` (`vol_hyper_step`), `hI` (`inv_visit`), `hW` (`vol_upper_visit`) and the
systole moment; the rest (walk space, transports, measurability, reading map, moments) is proved.
Free data of the visit: the coordinates `eV`, the splitting `Sc₀`, the thresholds `Cθ, thrA, thrU`.
-/
noncomputable def visitE (RW : RelWalk G) (BL : BaseLaw RW) [IsProbabilityMeasure BL.ρ]
    (hgood : ∀ᵐ x ∂BL.ρ, x ∈ G.good) {Λ Dl η' : ℝ} {L m d nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} (hr : 1 ≤ G.V.r)
    (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) {ε c₀ K C₅ Ea Eb Ed : ℝ} (hc₀ : 0 < c₀)
    (hK : 0 < K) (hC₅ : 0 < C₅) (hEa : 0 ≤ Ea) (hEb : 0 ≤ Eb) (hEd : 0 ≤ Ed) (hε : 0 < ε)
    (hε1 : ε * (L + 3) < (Dl - 1) / 2) (hε2 : ε * L < (2 - Dl) / 2)
    (hm : m0_115 (Λ := Λ) hc₀ hK one_pos hC₅.le hε hε1 hε2 ≤ m) (hL : 1 ≤ L) (hη' : 0 < η')
    {Jv : ℕ} (hJv : L * m ≤ Jv) (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) {qS : ℕ}
    (Sc₀ : Zg G → Matrix (Fin d) (Fin qS) ℝ) (Cθ : ℝ) {thrA thrU : ℝ} (hthrA : 0 ≤ thrA)
    (hthrU : 0 ≤ thrU)
    (hV : ∀ σ : Zg G → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r),
      (∀ z, Adm (hatFrame G.relCocycle z.1 (PS z.1)) (σ z)) →
      ((nuG G BL.ρ Jv).prod unifStep) {q : Zg G × ℝ | gramDet (G.relCocycle.M
        (SL2.aSL (m : ℝ) * SL2.uSL q.2) q.1.1 * (σ q.1).1) <
          c₀ * Real.exp (2 * ((Λ - 2 * ε) * m))} ≤ ENNReal.ofReal Ea)
    (hI : ((nuG G BL.ρ Jv).prod unifStep) {q : Zg G × ℝ | ¬ ∀ v, eucl v ≤
      K * Real.exp ((1 + ε) * m) * eucl (blk eV (G.relCocycle.M
        (SL2.aSL (m : ℝ) * SL2.uSL q.2) q.1.1) *ᵥ v)} ≤ ENNReal.ofReal Eb)
    (hW : ∀ σ : Zg G → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r),
      (∀ z, Struct (σ z)) →
      (unifShear.prod ((nuG G BL.ρ Jv).prod unifStep)) {p : ℝ × (Zg G × ℝ) |
        ¬ (Real.sqrt (gramDet (blk eV (G.relCocycle.M (SL2.aSL ((L - 1) * m : ℕ) * SL2.uSL p.1)
            ((SL2.aSL (m : ℝ) * SL2.uSL p.2.2) • p.2.1.1)) *
          blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL p.2.2) p.2.1.1) *
          snocCol (augM eV (σ p.2.1).1) (embV eV (σ p.2.1).2.2)))
        ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} ≤ ENNReal.ofReal Ed)
    {ℓ₀ : unitAreaLocus A → ℝ} (hℓ₀ : Measurable ℓ₀) {C₀ q pm : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q)
    (hpm : 0 < pm) {Mm : ℝ≥0∞} (hMm : Mm ≠ ⊤)
    (hCz : ∀ x, RW.SI.Cz x ≤ C₀ * Real.exp (q * ℓ₀ x))
    (hmom : ∀ M : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (pm * ℓ₀ x))
      ∂(BL.ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ Mm) :
    Exc115InPenB RW BL Λ Dl η' L m d PS hr hnP hPSm hPSi :=
  have hLm : (L - 1) * m + m = L * m := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul]
  { ε := ε, c₁ := c₀, C := K, c₄ := 1, C₅ := C₅, hc₁ := hc₀, hC := hK, hc₄ := one_pos
    hC₅ := hC₅.le, hε := hε, hε1 := hε1, hε2 := hε2, hm := hm
    Z := Zg G
    ν := nuG G BL.ρ Jv
    hν := prob_nuG hgood Jv
    T := fun z s => trG eV (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) z
    T₁ := fun z b => trG eV (SL2.aSL (m : ℝ) * SL2.uSL b) z
    T₂ := fun z b t => trG eV (SL2.aSL ((L - 1) * m : ℕ) * SL2.uSL t)
      (actG G (SL2.aSL (m : ℝ) * SL2.uSL b) z)
    act := actG G
    hact := fun h k z => Subtype.ext (mul_smul h k z.1)
    Tr := trG eV
    hTr := trG_mul eV
    hT := fun _ _ => rfl
    qS := qS, Sc := Sc₀, Cθ := Cθ, thrA := thrA, thrU := thrU, hthrA := hthrA, hthrU := hthrU
    pz := Subtype.val
    hpz := measurable_subtypeVal
    hpzact := fun _ _ => rfl
    hZg := fun z => z.2
    Jv := Jv, hJv := hJv
    hνpin := map_nuG hgood Jv
    eV := eV
    hTrpin := fun _ _ => rfl
    hTm := measurable_trG eV _
    hT₁ := fun _ _ => rfl
    e₁ := Ea + Eb, e₄ := Ed, he₁ := add_nonneg hEa hEb, he₄ := hEd
    H1 := fun σ _ hσ => by
      have := prob_nuG hgood Jv
      exact h1_of_halves eV hEa hEb σ (hV σ hσ) hI
    N := (L - 1) * m
    hN := by rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_one]
    hT₂ := fun _ _ _ => rfl
    εg := ε / 2, hεg := by positivity
    ε' := ε / 2
    Φ := phiG RW.FI hr m
    hΦ := fun _ hσ => measurable_phiG RW.FI hr m hσ
    hread := fun σ z b hσ => read_phiG RW.FI hr m σ z b hσ.1
    ℓ := fun _ ω => ℓ₀ ((SL2.aSL ((L - 1) * m : ℕ) * SL2.uSL ω.1) •
      (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1)
    hℓ := fun _ _ => hℓ₀.comp (measurable_au_at (W := ℝ × (Zg G × ℝ)) (s := fun ω => ω.1)
      (x := fun ω => (SL2.aSL (m : ℝ) * SL2.uSL ω.2.2) • ω.2.1.1) measurable_fst
      (measurable_au_at (W := ℝ × (Zg G × ℝ)) (s := fun ω => ω.2.2) (x := fun ω => ω.2.1.1)
        (measurable_snd.comp measurable_snd)
        (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)) m) _)
    C₀ := C₀, q := q, pm := pm, hq := hq, hpm := hpm, Mm := Mm
    hmom := fun _ _ _ => mom_phiG hgood BL.hU hℓ₀ hmom (by rw [hLm]; exact hJv)
    hCz := fun σ _ ω => cz_phiG RW hr hC₀ hCz _ m σ ω
    ee := (Mm / ENNReal.ofReal (Real.exp (pm * (ε / 2 * ((L - 1) * m : ℕ) - Real.log C₀) /
      q))).toReal
    hee := by
      rw [ENNReal.ofReal_toReal]
      exact ENNReal.div_ne_top hMm (ne_of_gt (ENNReal.ofReal_pos.2 (Real.exp_pos _)))
    hee0 := ENNReal.toReal_nonneg
    hslack := by rw [Real.log_one]; linarith
    H4 := fun σ _ hσ => hW σ fun z => (hσ z).1
    hη' := hη' }

/-- **The premises of the visits** besides Lemma 11.4 and the tails `HA, HU`: the base law is a
probability on the good locus, the systole moment, the lift tail of the canonical frames, the
backward tail in degree one, and `flag`: at almost every earlier point the frame of `E_n` is
Lagrangian and is the transport of the terminal frame (tex 4533), and `grow`: the forward growth on
`𝓑` is subunit (tex 4807). All are proved on the stratum. -/
structure VisitPrem (RW : RelWalk G) (BL : BaseLaw RW) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ) : Prop where
  prob : IsProbabilityMeasure BL.ρ
  good : ∀ᵐ x ∂BL.ρ, x ∈ G.good
  CM : CzMom RW BL.ρ
  LT : LiftTail G BL.ρ PS
  HI : InvTail G BL.ρ
  grow : Sat9Rel.GrowTail G BL.ρ
  flag : ∀ J : ℕ, ∀ᵐ Y ∂BL.ρ, Sat9Rel.FlagAt G PS J (SL2.aSL (-(J : ℝ)) • Y)

/-- the constants of a visit with slack `ε` and what they satisfy -/
structure VisC (RW : RelWalk G) (BL : BaseLaw RW) (Λ ε : ℝ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ) : Type where
  c₀ : ℝ
  K : ℝ
  C₅ : ℝ
  Ca : ℝ
  ca : ℝ
  Cb : ℝ
  cb : ℝ
  Cd : ℝ
  cd : ℝ
  hc₀ : 0 < c₀
  hK : 0 < K
  hC₅ : 0 < C₅
  hCa : 0 ≤ Ca
  hCb : 0 ≤ Cb
  hCd : 0 ≤ Cd
  hca : 0 < ca
  hcb : 0 < cb
  hcd : 0 < cd
  hV : ∀ (m J : ℕ), m ≤ J → ∀ (Y : Type) [MeasurableSpace Y]
    (νY : Measure Y) [IsProbabilityMeasure νY] (x : Y → unitAreaLocus A), Measurable x →
    (∀ y, x y ∈ G.good) → νY.map x = (BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
    ∀ σ : Y → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r),
    (∀ y, Adm (hatFrame G.relCocycle (x y) (PS (x y))) (σ y)) →
    (νY.prod unifStep) {q : Y × ℝ | gramDet (G.relCocycle.M (SL2.aSL m * SL2.uSL q.2) (x q.1) *
      (σ q.1).1) < c₀ * Real.exp (2 * ((Λ - 2 * ε) * m))} ≤
      ENNReal.ofReal (Ca * Real.exp (-ca * m))
  hI : ∀ (m J : ℕ), m ≤ J →
    ∀ (Y : Type) [MeasurableSpace Y] (νY : Measure Y) [IsProbabilityMeasure νY]
    (x : Y → unitAreaLocus A), Measurable x →
    νY.map x = (BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
    ∀ {d : ℕ} (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)),
    (νY.prod unifStep) {q : Y × ℝ | ¬ ∀ v, eucl v ≤ K * Real.exp ((1 + ε) * m) *
      eucl (blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL q.2) (x q.1)) *ᵥ v)} ≤
      ENNReal.ofReal (Cb * Real.exp (-cb * m))
  hW : ∀ (N m J : ℕ), N + m ≤ J →
    ∀ (Y : Type) [MeasurableSpace Y] (νY : Measure Y) [IsProbabilityMeasure νY]
    (x : Y → unitAreaLocus A), Measurable x →
    νY.map x = (BL.ρ.map fun x => SL2.aSL (-(J : ℝ)) • x) →
    ∀ {d : ℕ} (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2))
    (σ : Y → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)), (∀ y, Struct (σ y)) →
    (unifShear.prod (νY.prod unifStep)) {p : ℝ × (Y × ℝ) |
      ¬ (Real.sqrt (gramDet (blk eV (G.relCocycle.M (SL2.aSL N * SL2.uSL p.1)
          ((SL2.aSL (m : ℝ) * SL2.uSL p.2.2) • x p.2.1)) *
        blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL p.2.2) (x p.2.1)) *
        snocCol (augM eV (σ p.2.1).1) (embV eV (σ p.2.1).2.2)))
      ≤ C₅ * Real.exp ((Λ + ε) * (N + m : ℕ)))} ≤
      ENNReal.ofReal (Cd * Real.exp (-cd * (N + m : ℕ)))
  ℓ₀ : unitAreaLocus A → ℝ
  C₀ : ℝ
  q : ℝ
  pm : ℝ
  Mm : ℝ≥0∞
  hℓ₀ : Measurable ℓ₀
  hC₀ : 0 < C₀
  hq : 0 < q
  hpm : 0 < pm
  hMm : Mm ≠ ⊤
  hCz : ∀ x, RW.SI.Cz x ≤ C₀ * Real.exp (q * ℓ₀ x)
  hmom : ∀ M : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (pm * ℓ₀ x))
      ∂(BL.ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ Mm

/-- **the constants exist** (`vol_hyper_step`, `inv_visit`, `vol_upper_visit`, `CzMom`) -/
theorem nonempty_visC {RW : RelWalk G} {BL : BaseLaw RW} {Λ ε : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} (VP : VisitPrem RW BL PS)
    (hr : 1 ≤ G.V.r) (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (HL : L114 RW Λ)
    (HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λ) (HU : ShearTailU G BL.ρ)
    (hε : 0 < ε) : Nonempty (VisC RW BL Λ ε PS) := by
  have := VP.prob
  obtain ⟨c₀, Ca, ca, hc₀, hCa, hca, hV⟩ :=
    vol_hyper_step RW BL HL VP.CM HU hr hnP hPSm hPSi VP.LT hε
  obtain ⟨K, Cb, cb, hK, hCb, hcb, hI⟩ := inv_visit BL.hU HU VP.HI hε
  obtain ⟨C₅, Cd, cd, hC₅, hCd, hcd, hW⟩ := vol_upper_visit inferInstance BL.hU hr HA HU hε
  obtain ⟨ℓ₀, C₀, q, pm, Mm, hℓ₀, hC₀, hq, hpm, hMm, hCz, hmom⟩ := VP.CM
  exact ⟨⟨c₀, K, C₅, Ca, ca, Cb, cb, Cd, cd, hc₀, hK, hC₅, hCa, hCb, hCd, hca, hcb, hcd, hV, hI, hW,
    ℓ₀, C₀, q, pm, Mm, hℓ₀, hC₀, hq, hpm, hMm, hCz, hmom⟩⟩

/-- the chosen constants (they depend on `ε` and the laws only: not on `L, m`, the visit) -/
noncomputable def visC {RW : RelWalk G} {BL : BaseLaw RW} {Λ ε : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} (VP : VisitPrem RW BL PS)
    (hr : 1 ≤ G.V.r) (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (HL : L114 RW Λ)
    (HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λ) (HU : ShearTailU G BL.ρ)
    (hε : 0 < ε) : VisC RW BL Λ ε PS :=
  Classical.choice (nonempty_visC VP hr hnP hPSm hPSi HL HA HU hε)

/-- **The inputs of Lemma 11.5 at a visit** from the chosen constants and the free data -/
noncomputable def visitOf {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ} {L m d nP : ℕ} {ε : ℝ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} (VP : VisitPrem RW BL PS)
    (hr : 1 ≤ G.V.r) (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (C : VisC RW BL Λ ε PS)
    (hε : 0 < ε) (hε1 : ε * (L + 3) < (Dl - 1) / 2) (hε2 : ε * L < (2 - Dl) / 2)
    (hm : m0_115 (Λ := Λ) C.hc₀ C.hK one_pos C.hC₅.le hε hε1 hε2 ≤ m) (hL : 1 ≤ L)
    (hη' : 0 < η') {Jv : ℕ} (hJv : L * m ≤ Jv) (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) {qS : ℕ}
    (Sc₀ : Zg G → Matrix (Fin d) (Fin qS) ℝ) (Cθ : ℝ) {thrA thrU : ℝ} (hthrA : 0 ≤ thrA)
    (hthrU : 0 ≤ thrU) : Exc115InPenB RW BL Λ Dl η' L m d PS hr hnP hPSm hPSi :=
  haveI := VP.prob
  haveI := prob_nuG VP.good Jv
  have hLm : (L - 1) * m + m = L * m := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul]
  have hLmR : (((L - 1) * m + m : ℕ) : ℝ) = L * m := by rw [hLm, Nat.cast_mul]
  visitE RW BL VP.good hr hnP hPSm hPSi (Ea := C.Ca * Real.exp (-C.ca * m))
    (Eb := C.Cb * Real.exp (-C.cb * m)) (Ed := C.Cd * Real.exp (-C.cd * (L * m))) C.hc₀ C.hK C.hC₅
    (mul_nonneg C.hCa (Real.exp_pos _).le) (mul_nonneg C.hCb (Real.exp_pos _).le)
    (mul_nonneg C.hCd (Real.exp_pos _).le) hε hε1 hε2 hm hL hη' hJv eV Sc₀ Cθ hthrA hthrU
    (C.hV m Jv (by omega) (Zg G) (nuG G BL.ρ Jv) Subtype.val measurable_subtypeVal
      (fun z => z.2) (map_nuG VP.good Jv))
    (C.hI m Jv (by omega) (Zg G) (nuG G BL.ρ Jv) Subtype.val measurable_subtypeVal
      (map_nuG VP.good Jv) eV)
    (fun σ hσ => by
      have h := C.hW ((L - 1) * m) m Jv (by rw [hLm]; exact hJv) (Zg G) (nuG G BL.ρ Jv)
        Subtype.val measurable_subtypeVal (map_nuG VP.good Jv) eV σ hσ
      rw [hLmR] at h
      exact h)
    C.hℓ₀ C.hC₀ C.hq C.hpm C.hMm C.hCz C.hmom

/-- an exponential bound at a larger constant and a smaller rate -/
lemma exp_weaken {C₁ c₁ C c m : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) (hc : c ≤ c₁) (hm : 0 ≤ m) :
    C₁ * Real.exp (-c₁ * m) ≤ C * Real.exp (-c * m) := by
  refine mul_le_mul hC (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hC₁.trans hC)
  nlinarith

/-- the moment error at `N ≥ m` is exponentially small in `m` -/
lemma ee_le {Mm : ℝ≥0∞} {q pm ε C₀ m N : ℝ} (hq : 0 < q) (hpm : 0 < pm) (hε : 0 < ε)
    (hN : m ≤ N) :
    (Mm / ENNReal.ofReal (Real.exp (pm * (ε / 2 * N - Real.log C₀) / q))).toReal ≤
      Mm.toReal * Real.exp (pm * Real.log C₀ / q) * Real.exp (-(pm * ε / (2 * q)) * m) := by
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_pos _).le, div_eq_mul_inv,
    ← Real.exp_neg, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
  have h1 : -(pm * (ε / 2 * N - Real.log C₀) / q) =
      pm * Real.log C₀ / q + -(pm * ε / (2 * q)) * N := by field_simp; ring
  rw [h1]
  have h2 : 0 ≤ pm * ε / (2 * q) := by positivity
  nlinarith

end Shears

end Sat8Rel
end RationalBilliards
