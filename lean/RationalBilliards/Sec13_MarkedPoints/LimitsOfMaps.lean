/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.ScalingMaps

/-!
# Section 13: limits of maps that multiply the form by a constant

"In a convergent sequence in the upstairs stratum the actions persist" (tex 5138–5139).  Let the
structures `a n` converge to `a₀` on a surface `T₀` and `b n` to `b₀` on `S₀` (`Conv`), and let `F
n` carry the form of `a n` to `r` times that of `b n` (`IsScale`): a translation automorphism, or a
cyclic triple cover.

* `exists_limit`: along an ultrafilter the `F n` converge to a continuous map, continuously (they
  multiply flat distances by at most `r`, and flat distances are uniformly comparable with the
  topology of the surfaces, `Conv.near`, `Conv.far`, so the `F n` are equicontinuous);
* `limit_affine`: where the limit takes a regular value it is `C¹` and carries the form of `b₀` to
  `r` times that of `a₀` (in developed coordinates the `F n` are `z ↦ r z + const`).

The paper argues with mapping classes: proper discontinuity leaves finitely many classes, so the
subgroup is constant on a subsequence, and "a nonidentity finite-order automorphism of a surface of
genus at least two cannot be isotopic to the identity" (tex 5138–5150).  The argument here needs
neither.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx

set_option linter.unusedSectionVars false

/-- (D) continuous convergence of maps along the filter `l`: `F n x → f x₀` as `n → l` and
`x → x₀` -/
def CConv {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (l : Filter ℕ) (F : ℕ → Y → Z)
    (f : Y → Z) : Prop := ∀ x₀, Tendsto (fun q : ℕ × Y => F q.1 q.2) (l ×ˢ 𝓝 x₀) (𝓝 (f x₀))

section CConv

variable {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {l : Filter ℕ}

lemma CConv.comp {F : ℕ → Z → W} {f : Z → W} {G : ℕ → Y → Z} {g : Y → Z} (hF : CConv l F f)
    (hG : CConv l G g) : CConv l (fun n x => F n (G n x)) (fun x => f (g x)) := fun x₀ =>
  (hF (g x₀)).comp (tendsto_fst.prodMk (hG x₀))

lemma CConv.pointwise {F : ℕ → Y → Z} {f : Y → Z} (hF : CConv l F f) (x : Y) :
    Tendsto (fun n => F n x) l (𝓝 (f x)) :=
  (hF x).comp (tendsto_id.prodMk (tendsto_const_nhds.mono_right le_rfl))

lemma CConv.near {F : ℕ → Y → Z} {f : Y → Z} (hF : CConv l F f) (x : Y) {O : Set Z}
    (hO : O ∈ 𝓝 (f x)) : ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, F n y ∈ O := by
  obtain ⟨u, hu, V, hV, h⟩ := Filter.eventually_prod_iff.1 ((hF x).eventually hO)
  exact ⟨_, hV, hu.mono fun n hn y hy => h hn hy⟩

lemma CConv.continuous [RegularSpace Z] [l.NeBot] {F : ℕ → Y → Z} {f : Y → Z}
    (hF : CConv l F f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (closed_nhds_basis (f x)).tendsto_right_iff.2 fun C hC => ?_
  obtain ⟨V, hV, h⟩ := hF.near x hC.1
  filter_upwards [hV] with y hy
  exact hC.2.mem_of_tendsto (hF.pointwise y) (h.mono fun n hn => hn y hy)

end CConv

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m m' : ℕ}
  {q₀ : Fin m' → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {κ' : Fin m' → ℕ}
  {a : ℕ → TranslationStructure T₀ q₀ κ'} {a₀ : TranslationStructure T₀ q₀ κ'}
  {b : ℕ → TranslationStructure S₀ p₀ κ} {b₀ : TranslationStructure S₀ p₀ κ} {r : ℝ}
  {F : ℕ → T₀ → S₀}

/-- **the maps converge along every ultrafilter** -/
theorem exists_limit (h : Conv a a₀) (h' : Conv b b₀) (hF : ∀ n, IsScale r (a n) (b n) (F n))
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ f : T₀ → S₀, Continuous f ∧ CConv (l : Filter ℕ) F f := by
  classical
  have : SecondCountableTopology S₀ := ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀
  let _ : MetricSpace S₀ := TopologicalSpace.metrizableSpaceMetric S₀
  -- small flat distance, small distance
  have hEQ : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x y,
      flatDist (b n) x y < ENNReal.ofReal δ → dist x y < ε := by
    intro ε hε
    choose O' hO' δ hδ hfar using fun x : S₀ => h'.far x (ball_mem_nhds x (half_pos hε))
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover O' fun x _ => hO' x
    rcases t.eq_empty_or_nonempty with rfl | htn
    · refine ⟨1, one_pos, Eventually.of_forall fun n x => ?_⟩
      have := ht (mem_univ x); simp at this
    refine ⟨t.inf' htn δ, (Finset.lt_inf'_iff _).2 fun i _ => hδ i, ?_⟩
    filter_upwards [(Filter.eventually_all_finset t).2 fun i _ => hfar i] with n hn x y hxy
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    by_contra hcon
    have hyO : y ∉ ball i (ε / 2) := by
      intro hy
      have hx : x ∈ ball i (ε / 2) := by
        by_contra hx
        have h1 := hn i hi x hxi x hx
        rw [flatDist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
        exact absurd h1 (not_le.2 (hδ i))
      have := dist_triangle_right x y i
      rw [mem_ball] at hx hy
      linarith
    have h1 := hn i hi x hxi y hyO
    exact absurd (hxy.trans_le (ENNReal.ofReal_le_ofReal (Finset.inf'_le δ hi))) (not_lt.2 h1)
  have hlim : ∀ x, ∃ y, Tendsto (fun n => F n x) l (𝓝 y) := fun x => by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (l.map fun n => F n x) (by simp)
    exact ⟨y, hy⟩
  choose f hf using hlim
  have hc : CConv (l : Filter ℕ) F f := by
    intro x₀
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := hEQ (ε / 2) (half_pos hε)
    have hr1 : (0 : ℝ) < ‖(r : ℂ)‖ + 1 := by positivity
    obtain ⟨O, hO, h2⟩ := h.near x₀ (div_pos hδ hr1)
    have h3 := (hf x₀).eventually (ball_mem_nhds _ (half_pos hε))
    refine (((h1.filter_mono hl).and ((h2.filter_mono hl).and h3)).prod_mk hO).mono ?_
    rintro ⟨n, x⟩ ⟨⟨q1, q2, q3⟩, q4⟩
    have q5 : dist (F n x₀) (F n x) < ε / 2 := by
      refine q1 _ _ (((hF n).flatDist_le x₀ x).trans_lt ?_)
      have e1 : ENNReal.ofReal δ = ENNReal.ofReal (‖(r : ℂ)‖ + 1) *
          ENNReal.ofReal (δ / (‖(r : ℂ)‖ + 1)) := by
        rw [← ENNReal.ofReal_mul hr1.le, mul_div_cancel₀ _ hr1.ne']
      rw [e1, ← ofReal_norm]
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right zero_le_one)) le_rfl).trans_lt ?_
      exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hr1).ne'
        ENNReal.ofReal_ne_top).2 (q2 x q4)
    have q6 : dist (F n x₀) (f x₀) < ε / 2 := q3
    have := dist_triangle_left (F n x) (f x₀) (F n x₀)
    change dist (F n x) (f x₀) < ε
    linarith
  exact ⟨f, hc.continuous, hc⟩

/-! ## Developed coordinates -/

/-- a primitive of the form in a disk of a smooth chart, zero at the centre -/
lemma exists_dev (a : TranslationStructure T₀ q₀ κ') {c : OpenPartialHomeomorph T₀ ℂ}
    (hc : c ∈ atlas ℂ T₀) {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (hb : closedBall z₀ R ⊆ c.target) :
    ∃ Φ : ℂ → ℂ, Φ z₀ = 0 ∧ ∀ z ∈ ball z₀ R, HasFDerivAt Φ (cvL a c z) z := by
  obtain ⟨F, hF⟩ := Sat10Top.exists_prim_ball (η := cvL a c) hR fun z hz => by
    obtain ⟨F, -, hF⟩ := exists_prim_cvL a hc (hb hz)
    exact ⟨F, hF⟩
  exact ⟨fun z => F z - F z₀, sub_self _, fun z hz => (hF z hz).sub_const _⟩

/-- **the developed coordinates converge** -/
lemma dev_conv (h : Conv a a₀) {c : OpenPartialHomeomorph T₀ ℂ} (hc : c ∈ atlas ℂ T₀) {z₀ : ℂ}
    {R : ℝ} (hR : 0 < R) (hb : closedBall z₀ R ⊆ c.target) {Φ : ℕ → ℂ → ℂ} {Φ₀ : ℂ → ℂ}
    (h0 : ∀ n, Φ n z₀ = 0) (hd : ∀ n, ∀ z ∈ ball z₀ R, HasFDerivAt (Φ n) (cvL (a n) c z) z)
    (h0' : Φ₀ z₀ = 0) (hd' : ∀ z ∈ ball z₀ R, HasFDerivAt Φ₀ (cvL a₀ c z) z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ ball z₀ R, ‖Φ n z - Φ₀ z‖ ≤ ε := by
  filter_upwards [h c hc _ hb (isCompact_closedBall _ _) (ε / R) (div_pos hε hR)] with n hn z hz
  have h1 := (convex_ball z₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => Φ n z - Φ₀ z) (f' := fun z => cvL (a n) c z - cvL a₀ c z) (C := ε / R)
    (fun z hz => ((hd n z hz).sub (hd' z hz)).hasFDerivWithinAt)
    (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (div_pos hε hR).le fun v =>
      hn z (ball_subset_closedBall hz) v) (mem_ball_self hR) hz
  simp only [h0, h0', sub_self, sub_zero] at h1
  refine h1.trans ?_
  have h2 : ‖z - z₀‖ ≤ R := by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le
  calc _ ≤ ε / R * R := mul_le_mul_of_nonneg_left h2 (div_pos hε hR).le
    _ = ε := div_mul_cancel₀ _ hR.ne'

omit [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀] [ChartedSpace ℂ T₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
lemma hasFDerivAt_rmul {Φ : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt Φ L z) (r : ℝ) :
    HasFDerivAt (fun z => (r : ℂ) * Φ z) (r • L) z :=
  (h.const_smul r).congr_of_eventuallyEq (Eventually.of_forall fun _ => Complex.real_smul.symm)

/-- a map that multiplies the form, in smooth charts -/
lemma hasFDerivAt_chart {a : TranslationStructure T₀ q₀ κ'} {b : TranslationStructure S₀ p₀ κ}
    {F : T₀ → S₀} (h : IsScale r a b F) {c : OpenPartialHomeomorph T₀ ℂ}
    {c' : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ T₀) (hc' : c' ∈ atlas ℂ S₀) {z : ℂ}
    (hz : z ∈ c.target) (hFz : F (c.symm z) ∈ c'.source) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => c' (F (c.symm z))) D z ∧
      (cvL b c' (c' (F (c.symm z)))).comp D = r • cvL a c z := by
  obtain ⟨h1, h2⟩ := h.contMDiff
  have d1 := ((contMDiffAt_cs hc hz).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have d2 := (h1.mdifferentiable one_ne_zero (c.symm z)).hasMFDerivAt
  have d3 := ((contMDiffAt_c hc' hFz).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have d21 := HasMFDerivAt.comp z d2 d1
  have d321 := HasMFDerivAt.comp z d3 d21
  refine ⟨_, d321.hasFDerivAt, ContinuousLinearMap.ext fun v => ?_⟩
  -- the inverse coordinate of the image
  have hev : (fun z => F (c.symm z)) =ᶠ[𝓝 z] fun z => c'.symm (c' (F (c.symm z))) := by
    have : ContinuousAt (fun z => F (c.symm z)) z :=
      h.continuous.continuousAt.comp (c.continuousAt_symm hz)
    filter_upwards [this.eventually (c'.open_source.mem_nhds hFz)] with w hw
      using (c'.left_inv hw).symm
  have d4 := ((contMDiffAt_cs hc' (c'.map_source hFz)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have e1 := (HasMFDerivAt.comp z d4 d321).mfderiv
  have e2 := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
  have e3 := d21.mfderiv
  let C : S₀ → ℂ → ℂ := fun x v => b.complexCovector x v
  let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z) v
  have h5 : C (F (c.symm z)) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (c.symm z)) v') =
      r * a.complexCovector (c.symm z) v' := h2 (c.symm z) v'
  have h6 : (r • cvL a c z) v = r * a.complexCovector (c.symm z) v' := Complex.real_smul
  rw [h6, ← h5]
  change C (c'.symm (c' (F (c.symm z)))) _ = _
  rw [c'.left_inv hFz]
  refine congrArg (C (F (c.symm z))) ?_
  have e4 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => F (c.symm z)) z) v =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => c'.symm (c' (F (c.symm z)))) z) v :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e2
  have e5 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => F (c.symm z)) z) v =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (c.symm z)) v' :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e3
  have e6 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e1
  exact (e6.symm.trans e4.symm).trans e5

/-- **in developed coordinates the map is `z ↦ r z + const`** -/
lemma dev_translation {a : TranslationStructure T₀ q₀ κ'} {b : TranslationStructure S₀ p₀ κ}
    {F : T₀ → S₀} (h : IsScale r a b F) {c : OpenPartialHomeomorph T₀ ℂ}
    {c' : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ T₀) (hc' : c' ∈ atlas ℂ S₀) {z₀ w₀ : ℂ}
    {ρ R : ℝ} (hb : ball z₀ ρ ⊆ c.target)
    {Φ Ψ : ℂ → ℂ} (hΦ : ∀ z ∈ ball z₀ ρ, HasFDerivAt Φ (cvL a c z) z)
    (hΨ : ∀ w ∈ ball w₀ R, HasFDerivAt Ψ (cvL b c' w) w)
    (hmap : ∀ z ∈ ball z₀ ρ, F (c.symm z) ∈ c'.source ∧ c' (F (c.symm z)) ∈ ball w₀ R) {z z' : ℂ}
    (hz : z ∈ ball z₀ ρ) (hz' : z' ∈ ball z₀ ρ) :
    Ψ (c' (F (c.symm z))) - r * Φ z = Ψ (c' (F (c.symm z'))) - r * Φ z' := by
  have hd : ∀ z ∈ ball z₀ ρ, HasFDerivAt (fun z => Ψ (c' (F (c.symm z))) - r * Φ z)
      (0 : ℂ →L[ℝ] ℂ) z := fun z hz => by
    obtain ⟨D, hD, e⟩ := hasFDerivAt_chart h hc hc' (hb hz) (hmap z hz).1
    have h1 : HasFDerivAt (fun z => (r : ℂ) * Φ z) (r • cvL a c z) z :=
      hasFDerivAt_rmul (hΦ z hz) r
    refine (((hΨ _ (hmap z hz).2).comp z hD).sub h1).congr_fderiv ?_
    rw [e, sub_self]
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z₀ ρ).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hz hz'

/-- **the limit multiplies the form by `r` at a point with a regular image** -/
theorem limit_affine (h : Conv a a₀) (h' : Conv b b₀)
    (hF : ∀ n, IsScale r (a n) (b n) (F n)) {f : T₀ → S₀} {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (hf : Continuous f)
    (hc : CConv l F f) {x : T₀} (hfx : f x ∉ range p₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧ ∀ v : ℂ, b₀.complexCovector (f x)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) v) = r * a₀.complexCovector x v := by
  set c := chartAt ℂ x with hcd
  set c' := chartAt ℂ (f x) with hcd'
  have hca : c ∈ atlas ℂ T₀ := chart_mem_atlas ℂ x
  have hca' : c' ∈ atlas ℂ S₀ := chart_mem_atlas ℂ (f x)
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have hx' : f x ∈ c'.source := mem_chart_source ℂ (f x)
  set z₀ := c x
  set w₀ := c' (f x) with hw₀
  have hz₀ : z₀ ∈ c.target := c.map_source hx
  have hw₀t : w₀ ∈ c'.target := c'.map_source hx'
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (c.open_target.mem_nhds hz₀)
  obtain ⟨R', hR', hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (c'.open_target.mem_nhds hw₀t)
  choose Φ hΦ0 hΦ using fun n => exists_dev (a n) hca hR hb
  choose Ψ hΨ0 hΨ using fun n => exists_dev (b n) hca' hR' hb'
  obtain ⟨Φ₀, hΦ00, hΦ₀⟩ := exists_dev a₀ hca hR hb
  obtain ⟨Ψ₀, hΨ00, hΨ₀⟩ := exists_dev b₀ hca' hR' hb'
  -- the disk where all is defined
  have hO : c'.source ∩ c' ⁻¹' ball w₀ (R' / 2) ∈ 𝓝 (f x) :=
    inter_mem (c'.open_source.mem_nhds hx')
      ((c'.continuousAt hx').preimage_mem_nhds (ball_mem_nhds _ (half_pos hR')))
  obtain ⟨V, hV, hVn⟩ := hc.near x hO
  have hsymm : Tendsto c.symm (𝓝 z₀) (𝓝 x) := by
    have := (c.continuousAt_symm hz₀).tendsto
    rwa [c.left_inv hx] at this
  obtain ⟨ρ, hρ, hrb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hsymm.eventually hV).and (ball_mem_nhds z₀ hR))
  have hbt : ball z₀ ρ ⊆ c.target := fun z hz => hb (ball_subset_closedBall (hrb z hz).2)
  -- the limit relation
  have hmapf : ∀ z ∈ ball z₀ ρ, f (c.symm z) ∈ c'.source ∩ c' ⁻¹' ball w₀ R' := by
    intro z hz
    have h1 : ∀ᶠ n in l, F n (c.symm z) ∈ c'.symm '' closedBall w₀ (R' / 2) :=
      hVn.mono fun n hn => by
        have := hn _ (hrb z hz).1
        exact ⟨_, ball_subset_closedBall this.2, c'.left_inv this.1⟩
    have hsub : closedBall w₀ (R' / 2) ⊆ c'.target := fun w hw =>
      hb' (closedBall_subset_closedBall (by linarith) hw)
    have h2 : IsClosed (c'.symm '' closedBall w₀ (R' / 2)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (c'.continuousOn_symm.mono hsub)).isClosed
    obtain ⟨w, hw, hwe⟩ := h2.mem_of_tendsto (hc.pointwise (c.symm z)) h1
    rw [← hwe]
    refine ⟨c'.map_target (hsub hw), ?_⟩
    rw [mem_preimage, c'.right_inv (hsub hw)]
    exact (mem_closedBall.1 hw).trans_lt (by linarith)
  have hΨcont : ∀ w ∈ ball w₀ R', ContinuousAt Ψ₀ w := fun w hw => (hΨ₀ w hw).continuousAt
  have hlimΨ : ∀ z ∈ ball z₀ ρ, Tendsto (fun n => Ψ n (c' (F n (c.symm z)))) l
      (𝓝 (Ψ₀ (c' (f (c.symm z))))) := by
    intro z hz
    have h1 : Tendsto (fun n => c' (F n (c.symm z))) l (𝓝 (c' (f (c.symm z)))) :=
      ((c'.continuousAt (hmapf z hz).1).tendsto).comp (hc.pointwise (c.symm z))
    have h2 := ((hΨcont _ (hmapf z hz).2).tendsto).comp h1
    refine h2.congr_dist ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hl (dev_conv h' hca' hR' hb' hΨ0 hΨ hΨ00 hΨ₀ (half_pos hε)), hVn] with n q1 q2
    have h3 := q1 _ (ball_subset_ball (half_le_self hR'.le) (q2 _ (hrb z hz).1).2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Function.comp_apply, dist_comm,
      dist_eq_norm]
    exact h3.trans_lt (half_lt_self hε)
  have hlimΦ : ∀ z ∈ ball z₀ ρ, Tendsto (fun n => Φ n z) l (𝓝 (Φ₀ z)) := by
    intro z hz
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hl (dev_conv h hca hR hb hΦ0 hΦ hΦ00 hΦ₀ (half_pos hε))] with n hn
    rw [dist_eq_norm]
    exact (hn z (hrb z hz).2).trans_lt (half_lt_self hε)
  have hz₀r : z₀ ∈ ball z₀ ρ := mem_ball_self hρ
  have hrel : ∀ z ∈ ball z₀ ρ, Ψ₀ (c' (f (c.symm z))) = r * Φ₀ z := by
    intro z hz
    have h1 : ∀ᶠ n in l, Ψ n (c' (F n (c.symm z))) - r * Φ n z =
        Ψ n (c' (F n (c.symm z₀))) - r * Φ n z₀ := hVn.mono fun n hn =>
      dev_translation (hF n) hca hca' hbt (fun z hz => hΦ n z (hrb z hz).2) (hΨ n)
        (fun z hz => ⟨(hn _ (hrb z hz).1).1,
          ball_subset_ball (half_le_self hR'.le) (hn _ (hrb z hz).1).2⟩) hz hz₀r
    have h2 := tendsto_nhds_unique_of_eventuallyEq
      ((hlimΨ z hz).sub ((hlimΦ z hz).const_mul (r : ℂ)))
      ((hlimΨ z₀ hz₀r).sub ((hlimΦ z₀ hz₀r).const_mul (r : ℂ))) h1
    rw [show c.symm z₀ = x from c.left_inv hx, ← hw₀, hΨ00, hΦ00, mul_zero, sub_self] at h2
    exact sub_eq_zero.1 h2
  -- the local inverse of the developing map
  have hΨC : ContDiffAt ℝ 1 Ψ₀ w₀ := contDiffAt_one_iff.2 ⟨cvL b₀ c', ball w₀ R',
    ball_mem_nhds _ hR', (continuousOn_cvL b₀ hca').mono fun w hw =>
      hb' (ball_subset_closedBall hw), hΨ₀⟩
  have hw₀p : c'.symm w₀ ∉ range p₀ := by rw [c'.left_inv hx']; exact hfx
  have hker : LinearMap.ker (cvL b₀ c' w₀ : ℂ →ₗ[ℝ] ℂ) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun v hv => cvL_inj b₀ hca' hw₀t hw₀p hv
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (cvL b₀ c' w₀) hker
    (LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.1 hker)))
  have hL : HasFDerivAt Ψ₀ (L : ℂ →L[ℝ] ℂ) w₀ := by
    refine (hΨ₀ w₀ (mem_ball_self hR')).congr_fderiv ?_
    ext v; rfl
  have hinvC := hΨC.to_localInverse hL one_ne_zero
  have hinv := (hΨC.hasStrictFDerivAt hL one_ne_zero).eventually_left_inverse
  have hWc : ContinuousAt (fun z => c' (f (c.symm z))) z₀ := by
    have h1 : ContinuousAt (fun z => f (c.symm z)) z₀ :=
      hf.continuousAt.comp (c.continuousAt_symm hz₀)
    refine ContinuousAt.comp (g := c') ?_ h1
    rw [show c.symm z₀ = x from c.left_inv hx]
    exact c'.continuousAt hx'
  have hWz₀ : c' (f (c.symm z₀)) = w₀ := by rw [show c.symm z₀ = x from c.left_inv hx]
  have hWeq : (fun z => c' (f (c.symm z))) =ᶠ[𝓝 z₀] fun z =>
      hΨC.localInverse hL one_ne_zero (r * Φ₀ z) := by
    have h1 : Tendsto (fun z => c' (f (c.symm z))) (𝓝 z₀) (𝓝 w₀) := by
      have := hWc.tendsto; rwa [hWz₀] at this
    filter_upwards [h1.eventually hinv, ball_mem_nhds z₀ hρ] with z hz hzr
    rw [← hrel z hzr]
    exact hz.symm
  have hΦC : ContDiffAt ℝ 1 Φ₀ z₀ := contDiffAt_one_iff.2 ⟨cvL a₀ c, ball z₀ R,
    ball_mem_nhds _ hR, (continuousOn_cvL a₀ hca).mono fun w hw =>
      hb (ball_subset_closedBall hw), hΦ₀⟩
  have hWC : ContDiffAt ℝ 1 (fun z => c' (f (c.symm z))) z₀ := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hWeq
    refine ContDiffAt.comp z₀ (f := fun z => (r : ℂ) * Φ₀ z) ?_ (contDiffAt_const.mul hΦC)
    rw [hΦ00, mul_zero, ← hΨ00]; exact hinvC
  have hfeq : f =ᶠ[𝓝 x] fun y => c'.symm ((fun z => c' (f (c.symm z))) (c y)) := by
    filter_upwards [c.open_source.mem_nhds hx, (hf.tendsto x).eventually
      (c'.open_source.mem_nhds hx')] with y hy hy'
    rw [c.left_inv hy, c'.left_inv hy']
  have hW2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => (fun z => c' (f (c.symm z))) (c y)) x :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := fun z => c' (f (c.symm z))) (f := c) x hWC.contMDiffAt
      (contMDiffAt_c hca hx)
  have hfC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hfeq
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := c'.symm) x ?_ hW2
    change ContMDiffAt _ _ 1 c'.symm (c' (f (c.symm (c x))))
    rw [c.left_inv hx]
    exact contMDiffAt_cs hca' hw₀t
  refine ⟨hfC, fun v => ?_⟩
  -- the derivative
  obtain ⟨T, hT⟩ : ∃ T, HasFDerivAt (fun z => c' (f (c.symm z))) T z₀ :=
    ⟨_, (hWC.differentiableAt one_ne_zero).hasFDerivAt⟩
  have hTrel : (cvL b₀ c' w₀).comp T = r • cvL a₀ c z₀ := by
    have h1 : HasFDerivAt Ψ₀ (cvL b₀ c' w₀) (c' (f (c.symm z₀))) := by
      rw [hWz₀]; exact hΨ₀ w₀ (mem_ball_self hR')
    have h2 : HasFDerivAt (fun z => (r : ℂ) * Φ₀ z) (r • cvL a₀ c z₀) z₀ :=
      hasFDerivAt_rmul (hΦ₀ z₀ (mem_ball_self hR)) r
    refine (h1.comp z₀ hT).unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [ball_mem_nhds z₀ hρ] with z hz using hrel z hz
  let C : S₀ → ℂ → ℂ := fun x v => b₀.complexCovector x v
  let C' : T₀ → ℂ → ℂ := fun x v => a₀.complexCovector x v
  have d1 := ((contMDiffAt_c hca hx).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have d2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => c' (f (c.symm z))) (c x) T := hT.hasMFDerivAt
  have d21 := HasMFDerivAt.comp x d2 d1
  have d3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c'.symm (c' (f (c.symm (c x))))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c'.symm (c' (f (c.symm (c x))))) := by
    refine MDifferentiableAt.hasMFDerivAt ?_
    rw [c.left_inv hx]
    exact (contMDiffAt_cs hca' hw₀t).mdifferentiableAt one_ne_zero
  have d321 := (HasMFDerivAt.comp x d3 d21).mfderiv
  have e1 := hfeq.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
  let u : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x) v
  have e2 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) v =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c'.symm (c' (f (c.symm (c x))))) (T u) :=
    (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e1).trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) d321)
  have e3 : C (c'.symm w₀) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c'.symm w₀) (T u)) =
      r * C' (c.symm z₀) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z₀) u) :=
    (congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hTrel).trans Complex.real_smul
  have e4 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z₀) u = v := by
    have d4 := ((contMDiffAt_cs hca hz₀).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have d5 := HasMFDerivAt.comp x d4 d1
    have d6 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c.symm ∘ c) x
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x)) :=
      (hasMFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [c.open_source.mem_nhds hx] with y hy using c.left_inv hy)
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hasMFDerivAt_unique d5 d6)
  have e5 : ∀ w, w = w₀ → C (c'.symm w) ((show ℂ →L[ℝ] ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c'.symm w) (T u)) = C (c'.symm w₀) ((show ℂ →L[ℝ] ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c'.symm w₀) (T u)) := by rintro w rfl; rfl
  have e6 := (e5 (c' (f (c.symm (c x)))) hWz₀).trans e3
  rw [e4, show c.symm z₀ = x from c.left_inv hx] at e6
  rw [← show C' x v = a₀.complexCovector x v from rfl, ← e6]
  change C (f x) _ = _
  rw [e2]
  have e7 : ∀ p q : S₀, p = q → ∀ v : ℂ, C p v = C q v := by rintro p _ rfl v; rfl
  have e8 : ∀ p q : T₀, p = q →
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c'.symm (c' (f p))) (T u) =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c'.symm (c' (f q))) (T u) := by
    rintro p _ rfl; rfl
  exact (e7 _ _ (c'.left_inv hx').symm _).trans (congrArg (C _) (e8 _ _ (c.left_inv hx)))

end Sec13
end RationalBilliards
