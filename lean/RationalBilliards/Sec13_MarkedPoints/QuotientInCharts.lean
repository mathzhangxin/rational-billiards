/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.ClosedFormsCovers

/-!
# Section 13: the quotient in period charts

**`quot_chart`**, the local statement behind Lemma 13.2 (i) (tex 5166–5169, 5177–5185): let the
surface `z₀` be a cyclic triple cover of `y₀`.  In period charts at `z₀` and `y₀` there are a real
subspace `J` (the classes that are invariant under the deck group) and a linear map `T`, an
isomorphism of `J` onto `H¹(S, Σ; ℝ)`, such that the surfaces near `z₀` with a group of order three
of translation automorphisms are those with periods in `J ⊗ ℂ`, and such a surface covers the
surface near `y₀` whose periods are the image under `T`.

The invariant part is identified with the cohomology below by closed forms: an invariant class has
an invariant form (the average), and that form descends (tex 5178–5181 uses invariant cochains).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

section Alg

variable {a b c : ℕ}

/-- the complexification of a real linear map -/
noncomputable def cx (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (w : Fin a → ℂ) : Fin b → ℂ := fun j =>
  (L (fun i => (w i).re) j : ℂ) + (L (fun i => (w i).im) j : ℂ) * Complex.I

lemma cx_re (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (w : Fin a → ℂ) :
    (fun j => (cx L w j).re) = L fun i => (w i).re := by funext j; simp [cx]
lemma cx_im (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (w : Fin a → ℂ) :
    (fun j => (cx L w j).im) = L fun i => (w i).im := by funext j; simp [cx]

lemma cx_comp (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (M : (Fin b → ℝ) →ₗ[ℝ] (Fin c → ℝ))
    (w : Fin a → ℂ) : cx M (cx L w) = cx (M ∘ₗ L) w := by
  funext j; rw [cx, cx_re, cx_im]; rfl

lemma cx_id (w : Fin a → ℂ) : cx LinearMap.id w = w := by
  funext j; simp [cx]

lemma cx_sub (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (v w : Fin a → ℂ) :
    cx L (v - w) = cx L v - cx L w := by
  have h1 : (fun i => ((v - w) i).re) = (fun i => (v i).re) - fun i => (w i).re := by
    funext i; simp
  have h2 : (fun i => ((v - w) i).im) = (fun i => (v i).im) - fun i => (w i).im := by
    funext i; simp
  funext j
  change (L (fun i => ((v - w) i).re) j : ℂ) + (L (fun i => ((v - w) i).im) j : ℂ) * _ = _
  rw [h1, h2, map_sub, map_sub]
  simp only [cx, Pi.sub_apply]; push_cast; ring

lemma cx_cont (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) : Continuous (cx L) := by
  have h := LinearMap.continuous_of_finiteDimensional L
  refine continuous_pi fun j => ?_
  have h1 : Continuous fun w : Fin a → ℂ => L (fun i => (w i).re) j :=
    (continuous_apply j).comp (h.comp (by fun_prop))
  have h2 : Continuous fun w : Fin a → ℂ => L (fun i => (w i).im) j :=
    (continuous_apply j).comp (h.comp (by fun_prop))
  exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul
    continuous_const)

/-- a real matrix as a linear map -/
noncomputable def mR (s : Fin b → Fin a → ℝ) : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ) where
  toFun v j := ∑ i, v i * s j i
  map_add' v w := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by funext j; simp [Finset.mul_sum, mul_assoc]

lemma cx_mR (s : Fin b → Fin a → ℝ) (w : Fin a → ℂ) (j : Fin b) :
    cx (mR s) w j = ∑ i, w i * (s j i : ℂ) := by
  have h1 : ∀ i, w i * (s j i : ℂ) = (((w i).re * s j i : ℝ) : ℂ) +
      (((w i).im * s j i : ℝ) : ℂ) * Complex.I := fun i => by
    conv_lhs => rw [← Complex.re_add_im (w i)]
    push_cast; ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp [cx, mR]

end Alg

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}

/-- **every relative period of a structure is a combination of its periods along the paths of the
chart** -/
lemma period_formula {x₀ : X} (C : PCh 𝔐 x₀) {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀}
    (hθ : ∀ i, θ i ∈ VF 𝔐.p₀) (hd : ∀ i j, fP (θ i) (C.γ j) = if i = j then 1 else 0)
    (c : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ) {δ : ℝ → 𝔐.S₀} (hδ : Adm 𝔐.p₀ δ) :
    c.pathPeriod δ = ∑ i, c.pathPeriod (C.γ i) * fP (θ i) δ := by
  obtain ⟨ξ, hξ, hP⟩ := exists_cut 𝔐.spec.1 (isCl_cv c)
  have h1 : ∀ j, C.pr ξ j = c.pathPeriod (C.γ j) := fun j => by
    rw [PCh.pr, hP _ (C.adm j), fP_cv]
  rw [← fP_cv, ← hP δ hδ, dep_eq C hξ (lin_mem hθ (C.pr ξ))
    (fun j => (congrFun (pr_lin C hθ hd (C.pr ξ)) j).symm) hδ, fP_lin (fun i => (hθ i).1) _ hδ.1]
  simp only [h1]

/-- "`z` is a cyclic triple cover of `y`", for the points of the period manifolds -/
def CovX (𝔐 : SurfaceModel g κ A) (𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A') (z : X')
    (y : X) : Prop := ∃ π τ, IsTripleCover (𝔐'.α z) (𝔐.α y) π τ

theorem quot_chart {z₀ : X'} {y₀ : X} (hcov : CovX 𝔐 𝔐' z₀ y₀) (C' : PCh 𝔐' z₀) (C : PCh 𝔐 y₀) :
    ∃ (S : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim (upGenus g m) m) → ℝ))
      (T : (Fin (abelianPeriodDim (upGenus g m) m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)),
      T ∘ₗ S = LinearMap.id ∧ C'.E z₀ = cx S (C.E y₀) ∧
      (∀ᶠ z in 𝓝 z₀, (∃ τ, IsDeckThree (𝔐'.α z) τ) → C'.E z = cx S (cx T (C'.E z))) ∧
      ∀ᶠ z in 𝓝 z₀, C'.E z = cx S (cx T (C'.E z)) →
        CovX 𝔐 𝔐' z (C.Z (cx T (C'.E z) - C.E y₀)) ∧
          C.E (C.Z (cx T (C'.E z) - C.E y₀)) = cx T (C'.E z) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  obtain ⟨π₀, τ₀, hcov⟩ := hcov
  obtain ⟨π, τ, h⟩ := hcov.congr (C'.eqv _ C'.mem).symm (C.eqv _ C.mem).symm
  obtain ⟨φ, hφ, hdφ, hreal⟩ := exists_dual C
  obtain ⟨θ, hθ, hdθ, -⟩ := exists_dual C'
  let s : Fin (abelianPeriodDim (upGenus g m) m) → Fin (abelianPeriodDim g m) → ℝ := fun j k =>
    (fP (up π (φ k)) (C'.γ j)).re
  have hs : ∀ j k, fP (up π (φ k)) (C'.γ j) = (s j k : ℂ) := fun j k => by
    refine Complex.ext (by simp [s]) ?_
    rw [Complex.ofReal_im, h.fP_up _ (C'.adm j).1, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
      hreal k _ (h.adm (C'.adm j)), mul_zero]
  -- the periods of a pull-back
  have hpr : ∀ ψ ∈ VF 𝔐.p₀, C'.pr (up π ψ) = cx (mR s) (C.pr ψ) := fun ψ hψ => by
    funext j
    rw [cx_mR, PCh.pr, h.fP_up _ (C'.adm j).1, dep_eq C hψ (lin_mem hφ (C.pr ψ))
      (fun j => (congrFun (pr_lin C hφ hdφ (C.pr ψ)) j).symm) (h.adm (C'.adm j)),
      fP_lin (fun i => (hφ i).1) _ (h.adm (C'.adm j)).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hs, h.fP_up _ (C'.adm j).1]; ring
  have hE₀ : C'.E z₀ = cx (mR s) (C.E y₀) := by
    funext j
    have h1 := h.pathPeriod (C'.adm j).1
    rw [cx_mR, C'.E_eq C'.mem]
    rw [period_formula C hφ hdφ _ (h.adm (C'.adm j))] at h1
    have h2 : (C'.β z₀).pathPeriod (C'.γ j) = ((√3 : ℝ) : ℂ)⁻¹ *
        ∑ i, (C.β y₀).pathPeriod (C.γ i) * fP (φ i) fun t => π (C'.γ j t) := by
      rw [h1, inv_mul_cancel_left₀ sqrt3_ne]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hs, h.fP_up _ (C'.adm j).1, C.E_eq C.mem]; ring
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β y₀) hφ
  obtain ⟨ε₁, hε₁, hrep⟩ := rep C
  obtain ⟨ε₂, hε₂, hrep'⟩ := rep C'
  -- the surfaces above the members of the family below
  have hup : ∀ u : Fin (abelianPeriodDim g m) → ℂ, ‖u‖ < ε → ‖u‖ < ε₁ → ‖cx (mR s) u‖ < ε₂ →
      CovX 𝔐 𝔐' (C'.Z (cx (mR s) u)) (C.Z u) := by
    intro u h1 h2 h3
    have hu := lin_mem hφ u
    have hsm := hB.small u h1
    have hsm' : Small (C'.β z₀) (up π (lin φ u)) := h.up_bdd (c := 1 / 2) hsm
    obtain ⟨a₁, ha₁⟩ := exists_add 𝔐'.spec.1 (C'.β z₀) (h.up_mem hu) hsm'
    have e1 : C.pr (lin φ u) = u := pr_lin C hφ hdφ u
    have e2 : C'.pr (up π (lin φ u)) = cx (mR s) u := by rw [hpr _ hu, e1]
    have f1 := hrep _ hu hsm (by rw [e1]; exact h2) _ (hB.cv_eq u h1)
    have f2 := hrep' _ (h.up_mem hu) hsm' (by rw [e2]; exact h3) _ ha₁
    rw [e1] at f1
    rw [e2] at f2
    exact (h.add ha₁ (hB.cv_eq u h1)).congr f2.symm f1.symm
  have hev : ∀ᶠ u in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖u‖ < ε ∧ ‖u‖ < ε₁ ∧
      ‖cx (mR s) u‖ < ε₂ := by
    have h0 : ∀ r > 0, ∀ᶠ u in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖u‖ < r := fun r hr => by
      filter_upwards [ball_mem_nhds (0 : Fin _ → ℂ) hr] with v hv using mem_ball_zero_iff.1 hv
    have h1 : Tendsto (fun u => ‖cx (mR s) u‖) (𝓝 0) (𝓝 0) := by
      have := ((cx_cont (mR s)).norm).tendsto 0
      have e : cx (mR s) 0 = 0 := by funext j; rw [cx_mR]; simp
      rwa [e, norm_zero] at this
    exact (h0 _ hB.pos).and ((h0 _ hε₁).and (h1.eventually_lt_const hε₂))
  -- the pull-back is injective
  have hinj : LinearMap.ker (mR s) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun u hu => ?_
    by_contra hu0
    let uc : Fin (abelianPeriodDim g m) → ℂ := fun k => (u k : ℂ)
    have huc : uc ≠ 0 := fun h0 => hu0 (funext fun k => by
      have h1 : (u k : ℂ) = 0 := congrFun h0 k
      exact_mod_cast h1)
    have hl : Tendsto (fun r : ℝ => (r : ℂ) • uc) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun r : ℝ => (r : ℂ) • uc := by fun_prop
      have h2 := h1.tendsto 0
      rw [Complex.ofReal_zero, zero_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hS0 : ∀ r : ℝ, cx (mR s) ((r : ℂ) • uc) = 0 := fun r => by
      funext j
      have h1 := congrFun hu j
      have h2 : ((∑ k, u k * s j k : ℝ) : ℂ) = 0 := by
        rw [show ∑ k, u k * s j k = 0 from h1, Complex.ofReal_zero]
      rw [cx_mR]
      push_cast at h2
      simp only [Pi.smul_apply, smul_eq_mul, uc, mul_assoc, ← Finset.mul_sum, h2, mul_zero,
        Pi.zero_apply]
    have h3 := (hl.eventually (hev.and C.Z_near)).and self_mem_nhdsWithin
    obtain ⟨r, hr, hrn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
    have hr0 : (0 : ℝ) < r := hr
    have h4 : ∀ t ∈ Ioo (0 : ℝ) r, C.Z ((t : ℂ) • uc) ∈
        {x | (𝔐.α x).IsMarkedDiffeoEquiv (𝔐.α y₀)} := fun t ht => by
      obtain ⟨⟨⟨a1, a2, a3⟩, -⟩, -⟩ := hrn ht
      obtain ⟨π₁, τ₁, h5⟩ := hup _ a1 a2 a3
      rw [hS0, C'.Z_zero] at h5
      exact h5.equiv hcov
    have hfin := (𝔐.spec.2.1 (𝔐.α y₀)).subset (image_subset_iff.2 h4)
    refine (Set.Ioo_infinite hr0) (hfin.of_finite_image ?_)
    intro t ht t' ht' e
    have e1 := (hrn ht).1.2.2.2
    have e2 := (hrn ht').1.2.2.2
    have e3 : C.Z ((t : ℂ) • uc) = C.Z ((t' : ℂ) • uc) := e
    rw [e3, e2] at e1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 huc
    have e4 : (t' : ℂ) * uc k = t * uc k := congrFun (add_left_cancel e1) k
    exact_mod_cast (mul_right_cancel₀ hk e4).symm
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective (mR s) hinj
  have hTE₀ : cx T (C'.E z₀) = C.E y₀ := by rw [hE₀, cx_comp, hT, cx_id]
  refine ⟨mR s, T, hT, hE₀, ?_, ?_⟩
  · -- surfaces with the group have invariant periods
    by_contra hcon
    obtain ⟨z, hz, hzn⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually (C'.isOpen.mem_nhds C'.mem))
    have hdeck : ∀ n, ∃ σ, IsDeckThree (C'.β (z n)) σ := fun n => by
      obtain ⟨σ, hσ⟩ := (Classical.not_imp.1 (hzn n).1).1
      obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo (C'.eqv _ (hzn n).2).symm
      exact ⟨_, hσ.conj (by simp) hf⟩
    choose σ hσ using hdeck
    have hconv := C'.conv' C'.mem hz fun n => (hzn n).2
    obtain ⟨σ₀, hσ₀, hcc⟩ := hconv.deck_limit hσ (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
    obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun j =>
      same_of_limit (fun n => (hσ n).aut) hσ₀.aut hcc (C'.adm j)).exists
    refine (Classical.not_imp.1 (hzn n).1).2 ?_
    set w := C'.E (z n) with hw
    have hζ := lin_mem hθ w
    have hwE : ∀ {δ : ℝ → 𝔐'.S₀}, Adm 𝔐'.p₀ δ →
        (C'.β (z n)).pathPeriod δ = fP (lin θ w) δ := fun hδ => by
      rw [period_formula C' hθ hdθ _ hδ, fP_lin (fun i => (hθ i).1) _ hδ.1]
      simp only [hw, C'.E_eq (hzn n).2]
    -- invariance under the limit
    have hi₀ : ∀ δ, Adm 𝔐'.p₀ δ → fP (lin θ w) (fun t => σ₀ (δ t)) = fP (lin θ w) δ := by
      intro δ hδ
      rw [← fP_pul (aff_c1 hσ₀.aut).1 hδ.1]
      refine dep_eq C' (pul_mem hσ₀.aut hζ) hζ (fun j => ?_) hδ
      rw [fP_pul (aff_c1 hσ₀.aut).1 (C'.adm j).1, ← hwE ((C'.adm j).comp hσ₀.aut),
        ← hwE (C'.adm j), ← hn j, period_aff (hσ n).aut (C'.adm j).1]
    have hi : ∀ δ, Adm 𝔐'.p₀ δ → fP (lin θ w) (fun t => τ (δ t)) = fP (lin θ w) δ := by
      intro δ hδ
      rcases hσ₀.eq_or_eq h.deck with e | e
      · rw [e]; exact hi₀ δ hδ
      · have h1 : (fun t => τ (δ t)) = fun t => σ₀ (σ₀ (δ t)) := funext fun t => by
          rw [e, hσ₀.symm_apply]
        rw [h1, hi₀ _ (hδ.comp hσ₀.aut), hi₀ _ hδ]
    -- the invariant form descends
    obtain ⟨ψ, hψ, hψe⟩ := h.descend (avg_mem h.deck hζ) (avg_inv h.deck _)
    have h1 : w = cx (mR s) (C.pr ψ) := by
      rw [← hpr ψ hψ, hψe]
      funext j
      rw [PCh.pr, avg_period h.deck hζ hi (C'.adm j)]
      exact (congrFun (pr_lin C' hθ hdθ w) j).symm
    rw [h1, cx_comp (mR s) T, hT, cx_id]
  · have hl : Tendsto (fun z => cx T (C'.E z) - C.E y₀) (𝓝 z₀) (𝓝 0) := by
      have := ((cx_cont T).continuousAt.tendsto.comp (C'.E_cont C'.mem)).sub_const (C.E y₀)
      simpa only [Function.comp_apply, hTE₀, sub_self] using this
    filter_upwards [hl.eventually hev, hl.eventually C.Z_near, C'.Z_E] with z ⟨a1, a2, a3⟩ hZ hz hJ
    refine ⟨?_, by rw [hZ.2.2, add_sub_cancel]⟩
    have h1 := hup _ a1 a2 a3
    rwa [cx_sub, ← hJ, ← hE₀, hz] at h1

end Sec13
end RationalBilliards
