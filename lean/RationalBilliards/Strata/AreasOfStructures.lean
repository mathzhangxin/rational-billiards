/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.SmallFormChange
import RationalBilliards.Strata.FlatAreaAffine

/-!
# Flat areas of two structures on one surface

If `|b| ≤ K |a|` for the forms of two translation structures on a set `V`, then the flat area of `V`
for `b` is at most `K²` times that for `a` (`meas_le`); and the flat area of the disk of radius `r`
in the natural coordinate at a point is at most `(k + 1)² π r^(2 (k + 1))` (`meas_disk`).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

lemma abs_det_le (D : ℂ →L[ℝ] ℂ) : |D.det| ≤ ‖D 1‖ * ‖D Complex.I‖ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(D 1).re, (D Complex.I).re; (D 1).im, (D Complex.I).im]
  have h1 : matC B = D := by
    refine ContinuousLinearMap.ext fun v => matC_apply B ?_
    have h2 : D v = (v.re : ℂ) * D 1 + (v.im : ℂ) * D Complex.I := by
      have h3 : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im v).symm
      conv_lhs => rw [h3]
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    ext i
    fin_cases i <;> simp [B, h2, Matrix.mulVec, dotProduct] <;> ring
  have h2 : D.det = (D 1).re * (D Complex.I).im - (D Complex.I).re * (D 1).im := by
    conv_lhs => rw [← h1]
    rw [matC_det, Matrix.det_fin_two_of]
  have h3 : D.det = (D Complex.I * (starRingEnd ℂ) (D 1)).im := by
    rw [h2, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [h3]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, mul_comm]

section General

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X] [BorelSpace X]
  [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [Nonempty X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ) 1 Y] [CompactSpace Y] [Nonempty Y]

/-- **the energy of the image of a set**, when the density is bounded -/
theorem energy_image_le [T1Space X] [T1Space Y] {η : OneForm X} {η' : OneForm Y} {ν : Measure X}
    {ν' : Measure Y} (h : IsEnergy η ν) (h' : IsEnergy η' ν') (f : X ≃ₜ Y) {F V : Set X}
    (hF : F.Finite) (hV : MeasurableSet V) {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ z ∈ atlas ℂ X, ∀ w ∈ atlas ℂ Y, ∀ u ∈ z.target, z.symm u ∉ F → z.symm u ∈ V →
      f (z.symm u) ∈ w.source → ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => w (f (z.symm u))) D u ∧
        |D.det| * ‖η'.coeff w (w (f (z.symm u)))‖ ^ 2 ≤ c * ‖η.coeff z u‖ ^ 2) :
    ν' (f '' V) ≤ ENNReal.ofReal c * ν V := by
  classical
  obtain ⟨z, D, hz, hDs, hDm, hDd, hDu⟩ := exists_atlas_cover (X := X)
  obtain ⟨w, C, hw, hCs, hCm, hCd, hCu⟩ := exists_atlas_cover (X := Y)
  -- one piece
  have hpiece : ∀ n k, ∀ s ⊆ D n ∩ f ⁻¹' C k, s ⊆ Fᶜ → s ⊆ V → MeasurableSet s →
      ν' (f '' s) ≤ ENNReal.ofReal c * ν s := by
    intro n k s hs hsF hsV hm
    have hsz : s ⊆ (z n).source := fun x hx => hDs n (hs hx).1
    have hsw : ∀ x ∈ s, f x ∈ (w k).source := fun x hx => hCs k (hs hx).2
    have hsub : f '' s ⊆ (w k).source := by rintro _ ⟨x, hx, rfl⟩; exact hsw x hx
    have hfm : MeasurableSet (f '' s) := f.toMeasurableEquiv.measurableSet_image.2 hm
    rw [h' (w k) (IsManifold.subset_maximalAtlas (hw k)) _ hsub hfm,
      h (z n) (IsManifold.subset_maximalAtlas (hz n)) _ hsz hm]
    let G : ℂ → ℂ := fun u => w k (f ((z n).symm u))
    have h1 : w k '' (f '' s) = G '' (z n '' s) := by
      rw [image_image, image_image]
      exact image_congr fun y hy => by simp only [G]; rw [(z n).left_inv (hsz hy)]
    have h2 : InjOn G (z n '' s) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      simp only [G, (z n).left_inv (hsz hx), (z n).left_inv (hsz hy)] at e
      rw [f.injective ((w k).injOn (hsw x hx) (hsw y hy) e)]
    have h3 : ∀ u ∈ z n '' s, ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt G D u ∧
        |D.det| * ‖η'.coeff (w k) (G u)‖ ^ 2 ≤ c * ‖η.coeff (z n) u‖ ^ 2 := by
      rintro _ ⟨x, hx, rfl⟩
      have e := (z n).left_inv (hsz hx)
      exact hD (z n) (hz n) (w k) (hw k) _ ((z n).map_source (hsz hx)) (by rw [e]; exact hsF hx)
        (by rw [e]; exact hsV hx) (by rw [e]; exact hsw x hx)
    let G' : ℂ → ℂ →L[ℝ] ℂ := fun u => if hu : u ∈ z n '' s then (h3 u hu).choose else 0
    have h4 : ∀ u ∈ z n '' s, HasFDerivAt G (G' u) u ∧
        |(G' u).det| * ‖η'.coeff (w k) (G u)‖ ^ 2 ≤ c * ‖η.coeff (z n) u‖ ^ 2 := fun u hu => by
      simp only [G', dite_eq_left hu]; exact (h3 u hu).choose_spec
    rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (measurableSet_image (z n) hsz hm)
      (fun u hu => (h4 u hu).1.hasFDerivWithinAt) h2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_image (z n) hsz hm) fun u hu => ?_
    have e := ENNReal.ofReal_le_ofReal (h4 u hu).2
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm] at e
    exact e
  -- all pieces
  let P : ℕ × ℕ → Set X := fun i => (Fᶜ ∩ V) ∩ (D i.1 ∩ f ⁻¹' C i.2)
  have hPm : ∀ i, MeasurableSet (P i) := fun i =>
    (hF.measurableSet.compl.inter hV).inter ((hDm i.1).inter (f.continuous.measurable (hCm i.2)))
  have hPd : Pairwise (Function.onFun Disjoint P) := by
    rintro ⟨n, k⟩ ⟨n', k'⟩ hne
    rw [Function.onFun, disjoint_left]
    rintro x ⟨-, hx1, hx2⟩ ⟨-, hy1, hy2⟩
    by_cases e : n = n'
    · subst e
      have : k ≠ k' := fun e => hne (by rw [e])
      exact disjoint_left.1 (hCd this) hx2 hy2
    · exact disjoint_left.1 (hDd e) hx1 hy1
  have hPu : V ⊆ F ∪ ⋃ i, P i := fun x hx => by
    by_cases hxF : x ∈ F
    · exact .inl hxF
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hDu.symm ▸ mem_univ x : x ∈ ⋃ n, D n)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hCu.symm ▸ mem_univ (f x) : f x ∈ ⋃ n, C n)
      exact .inr (mem_iUnion.2 ⟨(n, k), ⟨hxF, hx⟩, hn, hk⟩)
  calc ν' (f '' V) ≤ ν' (f '' F ∪ ⋃ i, f '' P i) := by
        refine measure_mono ((image_mono hPu).trans ?_)
        rw [image_union, image_iUnion]
    _ ≤ ν' (f '' F) + ∑' i, ν' (f '' P i) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
    _ ≤ 0 + ∑' i, ENNReal.ofReal c * ν (P i) := by
        refine add_le_add (h'.finite (hF.image f)).le (tsum_le_tsum fun i => ?_)
        exact hpiece i.1 i.2 _ (fun x hx => hx.2) (fun x hx => hx.1.1) (fun x hx => hx.1.2) (hPm i)
    _ = ENNReal.ofReal c * ν (⋃ i, P i) := by
        rw [zero_add, ENNReal.tsum_mul_left, measure_iUnion hPd hPm]
    _ ≤ ENNReal.ofReal c * ν V :=
        mul_le_mul_right (measure_mono (iUnion_subset fun i x (hx : x ∈ P i) => hx.1.2)) _

end General

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b : TranslationStructure S₀ p₀ κ}

/-- **the areas of a set for two structures** -/
theorem meas_le {K : ℝ} (hK : 0 ≤ K) {V : Set S₀} (hV : MeasurableSet[borel S₀] V)
    (h : ∀ x ∈ V, ∀ v, ‖cv b x v‖ ≤ K * ‖cv a x v‖) :
    energyMeas b b.ω V ≤ ENNReal.ofReal (K ^ 2) * energyMeas a a.ω V := by
  have h1 : IsEnergy (X := Cx a) (om a) (energyMeas (S₀ := S₀) a a.ω) := energyMeas_spec a a.ω
  have h2 : IsEnergy (X := Cx b) (om b) (energyMeas (S₀ := S₀) b b.ω) := energyMeas_spec b b.ω
  have key := energy_image_le (X := Cx a) (Y := Cx b) h1 h2 (Homeomorph.refl S₀)
    (finite_range p₀) (V := V) hV (sq_nonneg K) ?_
  · have e : (Homeomorph.refl S₀) '' V = V := image_id V
    exact (le_of_eq (congrArg (energyMeas (S₀ := S₀) b b.ω) e.symm)).trans key
  intro z hz w hw u hu hp hx hfu
  change Zs a z u ∉ range p₀ at hp
  change Zs a z u ∈ V at hx
  change toC b (Zs a z u) ∈ w.source at hfu
  have hd1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd2 := ((contMDiffAt_Z hw (y := Zs a z u) hfu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd3 := HasMFDerivAt.comp u hd2 hd1
  let D : ℂ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z b w) (Zs a z u)).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs a z) u)
  refine ⟨D, hd3.hasFDerivAt, ?_⟩
  set β : ℂ := (om b).coeff w (Z b w (Zs a z u)) with hb
  set α : ℂ := (om a).coeff z u with ha
  have hkey : ∀ v : ℂ, ‖β‖ * ‖D v‖ ≤ K * (‖α‖ * ‖v‖) := by
    intro v
    let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs a z) u) v
    have e1 : ‖b.complexCovector (Zs a z u) v'‖ ≤ K * ‖a.complexCovector (Zs a z u) v'‖ :=
      h _ hx v'
    rw [cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu, cov_coeff hw hfu, norm_mul,
      norm_mul] at e1
    exact e1
  have h3 := hkey 1
  have h4 := hkey Complex.I
  rw [norm_one, mul_one] at h3
  rw [Complex.norm_I, mul_one] at h4
  have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
  calc |D.det| * ‖β‖ ^ 2 ≤ (‖D 1‖ * ‖D Complex.I‖) * ‖β‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (abs_det_le D) (sq_nonneg _)
    _ = ‖β‖ * ‖D 1‖ * (‖β‖ * ‖D Complex.I‖) := by ring
    _ ≤ K * ‖α‖ * (K * ‖α‖) := h5
    _ = K ^ 2 * ‖α‖ ^ 2 := by ring

/-- **the area of a disk** in the natural coordinate -/
theorem meas_disk {𝓛 : FlatLoc S₀ (range p₀)} (h : IsNatural a 𝓛) (x : S₀) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 𝓛.δ x) : energyMeas a a.ω ((𝓛.c x).symm '' ball 0 r) ≤
      ENNReal.ofReal (((𝓛.k x + 1) * r ^ 𝓛.k x) ^ 2 * (Real.pi * r ^ 2)) := by
  have hsub := (ball_subset_ball hr').trans (𝓛.ball_sub x)
  have h1 := @IsEnergy.on_disk S₀ _ a.complexCharts (borel S₀) (@BorelSpace.mk S₀ _ (borel S₀) rfl)
    a.ω _ (energyMeas_spec a a.ω) (𝓛.c x) (h.2 x).1 r hsub
  rw [h1]
  calc ∫⁻ w in ball (0 : ℂ) r, ‖@OneForm.coeff S₀ _ a.complexCharts a.ω (𝓛.c x) w‖ₑ ^ 2
      ≤ ∫⁻ _w in ball (0 : ℂ) r, ENNReal.ofReal (((𝓛.k x + 1) * r ^ 𝓛.k x) ^ 2) := by
        refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
        rw [(h.2 x).2 w (ball_subset_ball hr' hw), ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        rw [norm_mul, norm_pow]
        have h2 : ‖(𝓛.k x : ℂ) + 1‖ = (𝓛.k x : ℝ) + 1 := by
          rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
        rw [h2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _
    _ = _ := by
        rw [setLIntegral_const, Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        rw [mul_comm Real.pi, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hr]
        congr 1
        exact (ENNReal.ofReal_eq_coe_nnreal _).symm

end Surface

end Sat19Com
end RationalBilliards
