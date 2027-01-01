/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.SmallRepresentative

/-!
# Lemma 5.2 from the natural charts of the flat structure

Paper, proof of Lemma 5.2 (tex 1661–1685).  `Sat12ComJoin` bounds the distance of
two zeros from embedded flat disks (`FlatDisks`), `Sat12ComCone` proves the bound `harm_le` of
`Sat11Top.HarmPeriods` from the natural charts (`NatCharts`).  Here the disks are derived from
the charts:

* `flatDist_chart_le`: in a chart with `ω = (k+1) w^k dw` on a disk, the point with coordinate `w`
  is at flat distance at most `|w|^{k+1}` from the centre (a radial path);
* `flatDisks_of_natCharts`: `NatCharts` and `FlatArea` (the flat area is Lebesgue measure in the
  natural coordinates, total mass at most one) give `FlatDisks` with `c = π`;
* `joins_of_natCharts`: two zeros are joined by a `C¹` path of length `O(r_Z^{-1})`.
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold ContDiff MatrixGroups Real

namespace RationalBilliards
namespace Sat12Com

open Sat11Top TauCeti.RiemannSurface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- the inverse of a complex chart is `C¹` over the reals -/
lemma contMDiffAt_symm_real [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℂ) 1 S₀]
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S₀) {z : ℂ}
    (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z := by
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 c.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hz)
  rw [contMDiffAt_iff] at h1 ⊢
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  simp only [extChartAt, mfld_simps, contDiffWithinAt_univ] at h2 ⊢
  exact h2.restrict_scalars ℝ

/-- **radial paths** (tex 1661–1664): the point with coordinate `w` in a natural chart of order `k`
is at flat distance at most `|w|^{k+1}` from the centre -/
theorem flatDist_chart_le (α : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts) {R : ℝ} {k : ℕ}
    (hb : ball 0 R ⊆ c.target) (hω : ∀ w ∈ ball (0 : ℂ) R,
      @OneForm.coeff S₀ _ α.complexCharts α.ω c w = (k + 1 : ℂ) * w ^ k) {w : ℂ} (hw : ‖w‖ < R) :
    flatDist α (c.symm 0) (c.symm w) ≤ ENNReal.ofReal (‖w‖ ^ (k + 1)) := by
  set σ := Real.smoothTransition with hσ
  have hσc : ContDiff ℝ 1 σ := Real.smoothTransition.contDiff
  let ζ : ℝ → ℂ := fun t => ((σ t : ℝ) : ℂ) * w
  have hζc : ContDiff ℝ 1 ζ := (Complex.ofRealCLM.contDiff.comp hσc).mul contDiff_const
  have hζn : ∀ t, ‖ζ t‖ = σ t * ‖w‖ := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Real.smoothTransition.nonneg t)]
  have hζb : ∀ t, ζ t ∈ ball (0 : ℂ) R := fun t => by
    rw [mem_ball_zero_iff, hζn]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt hw
  have hsm : ∀ z ∈ c.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z := fun z hz => by
    have h1 := @contMDiffAt_symm_real S₀ _ α.complexCharts α.isRiemannSurface c hc z hz
    exact @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _
      ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S₀ _ _ α.complexCharts bc c.symm 1 id z
      (α.contMDiff_id_fromComplex (c.symm z)) h1
  have hγ : IsC1Path (c.symm 0) (c.symm w) (c.symm ∘ ζ) := by
    refine ⟨fun t => (hsm _ (hb (hζb t))).comp t hζc.contMDiff.contMDiffAt, ?_, ?_⟩
    · simp [ζ, hσ]
    · simp [ζ, hσ]
  refine (flatDist_le α hγ).trans ?_
  have hd : ∀ t, HasDerivAt σ (deriv σ t) t := fun t =>
    (hσc.differentiable one_ne_zero t).hasDerivAt
  have hpow : ∀ t, HasDerivAt (fun s => σ s ^ (k + 1)) ((k + 1 : ℝ) * σ t ^ k * deriv σ t) t :=
    fun t => ((hd t).fun_pow (k + 1)).congr_deriv (by push_cast; simp)
  have hσ' : ∀ t, 0 ≤ deriv σ t := fun t => Real.smoothTransition.monotone.deriv_nonneg
  -- the velocity
  have hv : ∀ t, ‖pathVelocity α (c.symm ∘ ζ) t‖ₑ =
      ENNReal.ofReal ((k + 1 : ℝ) * σ t ^ k * deriv σ t) * ENNReal.ofReal (‖w‖ ^ (k + 1)) := by
    intro t
    have hs : (c.symm ∘ ζ) t ∈ c.source := c.map_target (hb (hζb t))
    obtain ⟨w', hw', hη⟩ := exists_vel_chart α hc (hγ.smooth.mdifferentiable one_ne_zero t) hs
    have h1 : HasDerivAt ζ (((deriv σ t : ℝ) : ℂ) * w) t := ((hd t).ofReal_comp).mul_const w
    have h2 : (fun s => c ((c.symm ∘ ζ) s)) = ζ := funext fun s => c.right_inv (hb (hζb s))
    rw [h2] at hw'
    have h3 := hη α.ω
    rw [formVel_ω, hw'.unique h1, show c ((c.symm ∘ ζ) t) = ζ t from congrFun h2 t,
      hω _ (hζb t)] at h3
    have hσ0 : 0 ≤ σ t := Real.smoothTransition.nonneg t
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    rw [h3, ← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hk (pow_nonneg hσ0 k))
      (hσ' t))]
    congr 1
    have hk' : ‖(k + 1 : ℂ)‖ = k + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast]; push_cast; ring
    rw [norm_mul, norm_mul, norm_pow, hζn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hσ' t), hk']
    ring
  unfold pathLen
  simp_rw [hv]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hmono : MonotoneOn (fun s => σ s ^ (k + 1)) (Icc 0 1) := fun a _ b _ h =>
    pow_le_pow_left₀ (Real.smoothTransition.nonneg a) (Real.smoothTransition.monotone h) _
  rw [lintegral_deriv_eq_volume_image_of_monotoneOn measurableSet_Icc
    (fun t _ => (hpow t).hasDerivWithinAt) hmono]
  refine mul_le_of_le_one_left (zero_le) ((measure_mono (t := Icc (0 : ℝ) 1) ?_).trans
    (by simp))
  rintro _ ⟨t, -, rfl⟩
  exact ⟨pow_nonneg (Real.smoothTransition.nonneg t) _,
    pow_le_one₀ (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)⟩

/-- (D) **the flat area**: a measure of total mass at most one (the surface has area one, tex
1661–1671) which in every natural coordinate `ω = dw` is at least Lebesgue measure on disks -/
def FlatArea (α : TranslationStructure S₀ p₀ κ) (r : ℝ) : Prop :=
  ∃ (ms : MeasurableSpace S₀) (_ : @BorelSpace S₀ _ ms) (vol : @Measure S₀ ms), vol univ ≤ 1 ∧
    ∀ c ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ α.complexCharts,
      ball 0 r ⊆ c.target →
      (∀ w ∈ ball (0 : ℂ) r, @OneForm.coeff S₀ _ α.complexCharts α.ω c w = 1) →
        ENNReal.ofReal (π * r ^ 2) ≤ vol (c.symm '' ball 0 r)

section Stratum

open Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **embedded flat disks from the natural charts** (tex 1661–1664) -/
theorem flatDisks_of_natCharts (𝔐 : SurfaceModel g κ A) {x : unitAreaLocus A} (hr : 0 < rsys 𝔐 x)
    (N : NatCharts (𝔐.α x) (rsys 𝔐 x)) (hA : FlatArea (𝔐.α x) (rsys 𝔐 x)) : FlatDisks 𝔐 π x := by
  obtain ⟨ms, hB, vol, hv, harea⟩ := hA
  refine ⟨ms, vol, hv, fun y hy => ?_⟩
  obtain ⟨c', hc', hs, h0, hb, hω⟩ := N.flat y fun i hi hiR => by
    by_contra hcon
    have hlt := not_le.1 hcon
    have h1 := flatDist_chart_le (𝔐.α x) (N.hc i) (ball_subset_closedBall.trans (N.hball i))
      (N.hω i) hiR
    have h2 : (N.c i).symm 0 = 𝔐.p₀ i := by rw [← N.hp0 i, (N.c i).left_inv (N.hp i)]
    rw [h2, (N.c i).left_inv hi] at h1
    have h3 := (hy i).trans h1
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    linarith
  refine ⟨c'.symm '' ball 0 (rsys 𝔐 x), ?_, ?_, harea c' hc' hb hω⟩
  · exact (c'.symm.isOpen_image_of_subset_source isOpen_ball hb).measurableSet
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := flatDist_chart_le (𝔐.α x) (k := 0) hc' hb (fun z hz => by rw [hω z hz]; simp)
      (mem_ball_zero_iff.1 hw)
    have h2 : c'.symm 0 = y := by rw [← h0, c'.left_inv hs]
    rw [h2, zero_add, pow_one] at h1
    exact h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 (mem_ball_zero_iff.1 hw))

/-- **Two zeros are joined by a `C¹` path of length `O(r_Z^{-1})`** (tex 1661–1671), from the
natural charts and the flat area, where the systole is positive (`Sat10Top.rsys_lb`) -/
theorem joins_of_natCharts (𝔐 : SurfaceModel g κ A) (μ : Measure (unitAreaLocus A))
    (hN : ∀ x ∈ μ.support, 0 < rsys 𝔐 x → Nonempty (NatCharts (𝔐.α x) (rsys 𝔐 x)))
    (hA : ∀ x ∈ μ.support, 0 < rsys 𝔐 x → FlatArea (𝔐.α x) (rsys 𝔐 x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ μ.support, ∀ i j, ∃ γ, IsC1Path (𝔐.p₀ i) (𝔐.p₀ j) γ ∧
      ∃ L : ℝ, 0 ≤ L ∧ pathLen (𝔐.α x) γ ≤ ENNReal.ofReal L ∧ L * rsys 𝔐 x ≤ C :=
  joins_of_disks 𝔐 μ Real.pi_pos fun x hx hpos =>
    flatDisks_of_natCharts 𝔐 hpos (hN x hx hpos).some (hA x hx hpos)

end Stratum

end Sat12Com
end RationalBilliards
