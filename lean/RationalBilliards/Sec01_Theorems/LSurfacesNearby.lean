/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SurfacesInStrata
import RationalBilliards.Sec15_LShape.LSurfaceDeformation
import RationalBilliards.Sec15_LShape.LSurfacePeriods

/-!
# The L-shaped surfaces near a given one, in the period coordinates of `H(2)`

* `flatArea_iso`: isomorphic translation structures, on two smooth surfaces, have the same area;
* `lCover D`: the level cover of the component of `H(2)` that contains the L-shaped surface `D`,
  with a chosen point;
* **`exists_nearby`**: near the L with the sides `D` the L-shaped surfaces of area one with other
  sides are points of the same level cover, and in one period chart the coordinates of such a
  surface are its sides: the widths `a₀, a₁` of the columns in the first row, the heights `b₀, b₁`
  of the rows, downwards, in the second row (tex 756–772, 5656–5658).

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Metric Dynamics Function
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards

namespace Sat13

open TauCeti.RiemannSurface Cx

/-- **isomorphic translation structures have the same flat area** -/
theorem flatArea_iso {S T : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S]
    [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T] {m m' : ℕ}
    {p₀ : Fin m → S} {q₀ : Fin m' → T} {κ : Fin m → ℕ} {κ' : Fin m' → ℕ}
    {α : TranslationStructure S p₀ κ} {β : TranslationStructure T q₀ κ'} (f : S ≃ₜ T)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (range p₀)ᶜ)
    (hf : ∀ x, x ∉ range p₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      β.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α.complexCovector x v) :
    flatArea β = flatArea α := by
  have h1 : IsEnergy (X := Cx α) (om α) (energyMeas (S₀ := S) α α.ω) := energyMeas_spec α α.ω
  have h2 : IsEnergy (X := Cx β) (om β) (energyMeas (S₀ := T) β β.ω) :=
    energyMeas_spec β β.ω
  have key := energy_homeo (X := Cx α) (Y := Cx β) h1 h2 f (finite_range p₀) zero_le_one ?_
  · rw [ENNReal.ofReal_one, one_mul] at key; exact key
  intro z hz w hw u hu hp hfu
  change Zs α z u ∉ range p₀ at hp
  have hd1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd2 := ((contMDiffAt_Z hw (y := f (Zs α z u)) hfu).mdifferentiableAt
    one_ne_zero).hasMFDerivAt
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs α z u) :=
    (hs.contMDiffAt ((finite_range p₀).isClosed.isOpen_compl.mem_nhds hp)).mdifferentiableAt
      one_ne_zero
  have hd3 := HasMFDerivAt.comp u (HasMFDerivAt.comp (Zs α z u) hd2 hmd.hasMFDerivAt) hd1
  let D : ℂ →L[ℝ] ℂ := ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z β w) (f (Zs α z u))).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs α z u))).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u)
  refine ⟨D, hd3.hasFDerivAt, ?_⟩
  set b : ℂ := (om β).coeff w (Z β w (f (Zs α z u))) with hb
  set a : ℂ := (om α).coeff z u with ha
  have key : ∀ v : ℂ, b * D v = a * v := by
    intro v
    let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u) v
    have e2 := hf (Zs α z u) hp v'
    rw [cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu] at e2
    rw [ha, ← e2]
    exact (cov_coeff hw hfu _).symm
  have hdet : ‖b‖ ^ 2 * D.det = ‖a‖ ^ 2 := by
    have e3 : ((ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ : ℂ →L[ℝ] ℂ).comp D =
        ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) :=
      ContinuousLinearMap.ext fun v => by
        have := key v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [mul_comm, this, mul_comm v a]
    have e4 := congrArg ContinuousLinearMap.det e3
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at e4
    have e5 := det_mul_complex b
    have e6 := det_mul_complex a
    simp only [ContinuousLinearMap.det] at e5 e6
    rw [e5, e6] at e4
    exact e4
  have h3 := congrArg abs hdet
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖b‖), abs_of_nonneg (sq_nonneg ‖a‖)] at h3
  rw [mul_comm, one_mul]
  exact h3

end Sat13

namespace PolySystem.Dims

open Sec13 Sat12Com Sat13 Sat18 Sat19 PolySystem.Three Moduli

attribute [local instance] Dims.isAbelianStratum

variable (D : Dims)

/-- (D) **the level cover of the component of `H(2)` that contains the L-shaped surface `D`**, with
the point `y` -/
noncomputable def lCover (y : unitAreaLocus D.arH) : StratumPt 2 k2 :=
  { X := D.H2
    A := D.arH
    𝔐 := D.model
    x := y
    cover₁ := coverGeom_cp isAdmissibleAbelianStratum_genusTwo D.coord_gam _ D.e0_spec.1
      D.e0_spec.2 D.rb_e0 }

/-- (D) the sides of an L as a point of the period space: the widths of the columns, and the heights
of the rows, downwards -/
def sideRows : PeriodSpace (abelianPeriodDim 2 1) :=
  ((![D.a₀, D.a₁, 0, 0] : Fin 4 → ℝ), (![0, 0, -D.b₀, -D.b₁] : Fin 4 → ℝ))

/-- the periods of the L with the changed sides -/
lemma period_add (D' : Dims) (j : Fin (abelianPeriodDim 2 1)) :
    D.trans.pathPeriod (D.gam j) + D.dv D' j =
      ((D'.sideRows.1 j : ℝ) : ℂ) + ((D'.sideRows.2 j : ℝ) : ℂ) * Complex.I := by
  rw [D.period_gam j]
  change Fin 4 at j
  fin_cases j <;> refine Complex.ext ?_ ?_ <;>
    simp [Is, Ks, Dims.s, dv, sideRows, Dims.wd, Dims.hg] <;> ring

/-- **the L-shaped surfaces near `D` in a period chart** -/
theorem exists_nearby : ∃ ρ > 0, ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim 2 1)) D.H2,
    ∀ D' : Dims, D.NearSides D' → ‖D.dv D'‖ < ρ → LSurf.ar D' = 1 →
      ∃ y : unitAreaLocus D.arH, (y : D.H2) ∈ e.source ∧ e (y : D.H2) = D'.sideRows ∧
        (D.lCover y).IsPt (LSurf.lSurf D') := by
  obtain ⟨e, ε, ρ, B, hB, hρ, hρε, hs, h0, he⟩ := exists_chart D.coord_gam D.trans
  have hbε : ∀ v ∈ ball (0 : Fin (abelianPeriodDim 2 1) → ℂ) ρ, ‖v‖ < ε := fun v hv =>
    (mem_ball_zero_iff.1 hv).trans_le hρε
  have hpc : IsPC D.gam D.the e := ⟨D.trans, ε, ρ, B, hB, hρ, hρε, hs, he⟩
  have hcomp : ∀ v ∈ ball (0 : Fin (abelianPeriodDim 2 1) → ℂ) ρ,
      (mkS (B v) : Sp D.zero k2) ∈ connectedComponent (mkS D.trans : Sp D.zero k2) := fun v hv => by
    have h1 : IsPreconnected ((fun v => (mkS (B v) : Sp D.zero k2)) '' ball 0 ρ) := by
      refine (convex_ball _ _).isPreconnected.image _ ?_
      exact continuousOn_iff_continuous_domRestrict.2
        (continuous_family (T := ball (0 : Fin (abelianPeriodDim 2 1) → ℂ) ρ)
          (hB.family continuous_subtypeVal fun t => hbε _ t.2))
    rw [← hs] at h1
    exact h1.subset_connectedComponent h0 (hs ▸ mem_image_of_mem _ hv)
  refine ⟨ρ, hρ, cch D.coord_gam _ e, ⟨e, hpc, rfl⟩, fun D' hN hv ha => ?_⟩
  set v := D.dv D' with hvd
  have hvb : v ∈ ball (0 : Fin (abelianPeriodDim 2 1) → ℂ) ρ := mem_ball_zero_iff.2 hv
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_iso hN (hB.cv_eq v (hbε v hvb))
  have harea : flatArea (B v) = 1 := by
    rw [← flatArea_iso f f2 f4]
    have h2 : flatArea D'.trans = ENNReal.ofReal (LSurf.ar D') := D'.flatArea_trans
    rw [h2, ha, ENNReal.ofReal_one]
  let y₀ : D.H2 := ⟨mkS (B v), hcomp v hvb⟩
  have hy : D.arH y₀ = 1 := by
    change ar (mkS (B v)) = 1
    rw [ar_mk, harea, ENNReal.toReal_one]
  refine ⟨⟨y₀, hy⟩, (cch_source _ _ e y₀).2 (hs ▸ mem_image_of_mem _ hvb), ?_, ?_⟩
  · change cch D.coord_gam _ e y₀ = _
    rw [cch_apply, rch_apply]
    have h1 : ∀ j, e (mkS (B v)) j =
        ((D'.sideRows.1 j : ℝ) : ℂ) + ((D'.sideRows.2 j : ℝ) : ℂ) * Complex.I := fun j => by
      rw [he v hvb, ← D.period_add D' j]
      exact D.coord_gam.dual.period D.coord_gam.gens hB (hbε v hvb) j
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · change (e (mkS (B v)) j).re = _
      rw [h1]; simp
    · change (e (mkS (B v)) j).im = _
      rw [h1]; simp
  · obtain ⟨k, hk, -⟩ := mkS_eq.1 (cpRep_spec D.coord_gam _ y₀)
    have hkn : ∀ x, x ∉ range D.zero → k x ∉ range D.zero := fun x hx => hk.notMem hx
    have hfn : ∀ x, x ∉ range D'.zero → f.symm x ∉ range D.zero := by
      rintro x hx ⟨i, hi⟩
      exact hx ⟨i, by rw [← f1, hi, f.apply_symm_apply]⟩
    refine ⟨k.trans f, fun i => (congrArg f (hk.map_marked i)).trans (f1 i),
      f2.comp hk.smooth fun x hx => hkn x hx, hk.smooth_symm.comp f3 fun x hx => hfn x hx,
      fun (x : D.Sf) (hx : x ∉ range D.zero) (w : TangentSpace 𝓘(ℝ, ℂ) x) => ?_⟩
    have d1 := (hk.smooth.contMDiffAt
      ((isOpen_unmarked D.zero).mem_nhds hx)).mdifferentiableAt one_ne_zero
    have d2 := (f2.contMDiffAt
      ((isOpen_unmarked D.zero).mem_nhds (hkn x hx))).mdifferentiableAt one_ne_zero
    have e1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (k.trans f) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (k x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k x) := mfderiv_comp x d2 d1
    have e2 : ∀ (x : D'.Sf) (w : TangentSpace 𝓘(ℝ, ℂ) x),
        (LSurf.norm D').complexCovector x w = D'.trans.complexCovector x w := fun x w => by
      have := (exists_scaled D'.trans
        (inv_pos.2 (Real.sqrt_pos.2 (LSurf.ar_pos D')))).choose_spec.1 x w
      have r1 : (√(LSurf.ar D'))⁻¹ = 1 := by rw [ha, Real.sqrt_one, inv_one]
      refine this.trans ?_
      rw [r1, Complex.ofReal_one, one_mul]
    have e3 := hk.form x hx w
    rw [Matrix.one_mulVec] at e3
    refine Eq.trans ?_ e3
    change (LSurf.norm D').realCovector (f (k x)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (k.trans f) x w) = _
    have e5 : ∀ (x : D'.Sf) (w : TangentSpace 𝓘(ℝ, ℂ) x),
        (LSurf.norm D').realCovector x w = D'.trans.realCovector x w := fun x w => by
      rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e2]
    have e6 : ∀ x, x ∉ range D.zero → ∀ w : TangentSpace 𝓘(ℝ, ℂ) x,
        D'.trans.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x w) = (B v).realCovector x w :=
      fun x hx w => by
        rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, f4 x hx]
    rw [e1]
    exact (e5 _ _).trans (e6 (k x) (hkn x hx) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k x w))

end PolySystem.Dims
end RationalBilliards
