/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SourceOfImmersion
import RationalBilliards.MarkedCover.MultipleBranchNull
import RationalBilliards.MarkedCover.Construction

/-!
# The points of the stratum near a point, in period charts of the level cover

Paper v14, tex 747–769, 985–990; [EMM15, Definitions 1.1–1.2].  Two points `x`, `y` of the level
cover over one point of the stratum `UStr 𝔐` (`Sat20U.UEquiv`) have neighbourhoods in which the
relation "the same point of the stratum" is given, in period charts, by **finitely many real linear
bijections of `H¹(S, Σ; ℝ)`**: the changes of the marking by isomorphisms, that may permute the
zeros.  These are the maps through which the branches of an orbit closure at one point of the
stratum are compared.

* (D) `Good e e' x y T`: `T` carries the chart `e` at `x` to the chart `e'` at `y`, and the points
  that correspond under `T` are the same point of the stratum;
* `Good.symm`;
* **`near_iso`**: the finite list.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Sat11Top Sat12Com Cx Sat13 Moduli Sat19Com Sat20U

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- (D) **`T` identifies the chart `e` at `x` with the chart `e'` at `y`**: near `x` the points with
the rows `z` and `T z` are the same point of the stratum -/
def Good (𝔐 : SurfaceModel g κ A)
    (e e' : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))) (x y : X)
    (T : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)) : Prop :=
  e' y = pm T (e x) ∧ ∀ᶠ u in 𝓝 x, UEquiv 𝔐 u (e'.symm (pm T (e u)))

lemma continuous_pm {d : ℕ} (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) : Continuous (pm T) :=
  (T.toLinearMap.continuous_of_finiteDimensional.comp continuous_fst).prodMk
    (T.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)

variable {e e' : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))} {x y : X}
  {T : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}

/-- the map near `x` that `T` gives -/
lemma Good.tendsto (h : Good 𝔐 e e' x y T) (hx : x ∈ e.source) (hy : y ∈ e'.source) :
    Tendsto (fun u => e'.symm (pm T (e u))) (𝓝 x) (𝓝 y) ∧
      ∀ᶠ u in 𝓝 x, pm T (e u) ∈ e'.target := by
  have h1 : Tendsto (fun u => pm T (e u)) (𝓝 x) (𝓝 (e' y)) := by
    rw [h.1]; exact (continuous_pm T).continuousAt.tendsto.comp (e.continuousAt hx)
  refine ⟨?_, h1.eventually (e'.open_target.mem_nhds (e'.map_source hy))⟩
  have h2 := e'.continuousAt_symm (e'.map_source hy)
  have h3 := h2.tendsto
  rw [e'.left_inv hy] at h3
  exact h3.comp h1

theorem Good.symm (h : Good 𝔐 e e' x y T) (hx : x ∈ e.source) (hy : y ∈ e'.source) :
    Good 𝔐 e' e y x T.symm := by
  have hs : ∀ z, pm T.symm (pm T z) = z := fun z => by simp [pm]
  have hs' : ∀ z, pm T (pm T.symm z) = z := fun z => by simp [pm]
  have h1 : e x = pm T.symm (e' y) := by rw [h.1, hs]
  refine ⟨h1, ?_⟩
  have h2 : Tendsto (fun v => pm T.symm (e' v)) (𝓝 y) (𝓝 (e x)) := by
    rw [h1]; exact (continuous_pm T.symm).continuousAt.tendsto.comp (e'.continuousAt hy)
  have h3 : Tendsto (fun v => e.symm (pm T.symm (e' v))) (𝓝 y) (𝓝 x) := by
    have := (e.continuousAt_symm (e.map_source hx)).tendsto
    rw [e.left_inv hx] at this
    exact this.comp h2
  filter_upwards [h3.eventually h.2, h2.eventually (e.open_target.mem_nhds (e.map_source hx)),
    e'.open_source.mem_nhds hy] with v a1 a2 a3
  rw [e.right_inv a2, hs', e'.left_inv a3] at a1
  exact a1.symm

/-! ### The list -/

variable {C : PCh 𝔐 x} {D : PCh 𝔐 y} {σ : Equiv.Perm (Fin m)}

/-- integrals along the paths of the marked points in the basis of a chart -/
lemma fP_adm {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀} (hθ : Dual C θ) {ξ : FF 𝔐.S₀}
    (hξ : ξ ∈ VF 𝔐.p₀) {δ : ℝ → 𝔐.S₀} (hδ : Adm 𝔐.p₀ δ) :
    fP ξ δ = ∑ k, fP ξ (C.γ k) * fP (θ k) δ := by
  rw [← fP_lin (fun k => (hθ.mem k).1) _ hδ.1]
  exact dep_eq C hξ (lin_mem hθ.mem _) (fun j => by
    rw [fP_lin (fun k => (hθ.mem k).1) _ (C.adm j).1]; simp [hθ.dual]) hδ

lemma adm_perm {a b : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : PermHomeo σ a b 1 f) {δ : ℝ → 𝔐.S₀} (hδ : Adm 𝔐.p₀ δ) :
    Adm 𝔐.p₀ fun t => f (δ t) := by
  obtain ⟨h1, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
  exact ⟨hf.c1.1.comp h1, ⟨σ i, by
    rw [← hf.map_marked, hi]⟩, ⟨σ j, by rw [← hf.map_marked, hj]⟩⟩

/-- the matrix of an isomorphism -/
noncomputable def matI (D : PCh 𝔐 y) (θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀)
    (f : 𝔐.S₀ ≃ₜ 𝔐.S₀) : Fin (abelianPeriodDim g m) → Fin (abelianPeriodDim g m) → ℂ :=
  fun j i => fP (θ i) fun t => f (D.γ j t)

variable {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}

/-- the periods of `y` are the images of those of `x` -/
lemma matI_centre (hθ : Dual C θ) (hf : PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f) :
    D.E y = mL (matI D θ f) (C.E x) := funext fun j => by
  have h1 := period_adm hθ (C.β x) (adm_perm hf (D.adm j))
  have h2 : (C.β x).pathPeriod (fun t => f (D.γ j t)) = (D.β y).pathPeriod (D.γ j) := by
    rw [← fP_cv, ← fP_cv, ← fP_pul hf.c1.1 (D.adm j).1, hf.c1.2]
  rw [h2] at h1
  rw [D.E_eq D.mem, h1]
  exact Finset.sum_congr rfl fun k _ => by rw [C.E_eq C.mem]; rfl

/-- **the matrix is real and invertible** -/
lemma matI_real (hθ : Dual C θ) (hf : PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f) :
    ∃ T : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
      ∀ z, pcH _ (pm T z) = mL (matI D θ f) (pcH _ z) := by
  set M := matI D θ f with hM
  have hre : ∀ j i, M j i = ((M j i).re : ℂ) := fun j i => hθ.im i _
  let L : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) :=
    Matrix.mulVecLin (Matrix.of fun j i => (M j i).re)
  have hL : ∀ u j, L u j = ∑ i, (M j i).re * u i := fun u j => rfl
  have hLc : ∀ u : Fin (abelianPeriodDim g m) → ℝ, ∀ j,
      mL M (fun i => (u i : ℂ)) j = ((L u j : ℝ) : ℂ) := fun u j => by
    show ∑ i, (u i : ℂ) * M j i = _
    rw [hL, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hre j i, Complex.ofReal_mul, mul_comm]; rfl
  have hfs := hf.symm_one
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun u hu => by
    have hξ := lin_mem hθ.mem fun i => (u i : ℂ)
    have h1 : ∀ δ, Adm 𝔐.p₀ δ → fP (pul f (lin θ fun i => (u i : ℂ))) δ = 0 := fun δ hδ =>
      dep D (hf.pul_mem hξ) (fun j => by
        rw [fP_pul hf.c1.1 (D.adm j).1,
          fP_lin (fun i => (hθ.mem i).1) _ (adm_perm hf (D.adm j)).1]
        have h2 := hLc u j
        rw [hu] at h2
        exact h2.trans (by simp)) hδ
    funext j
    have h2 := h1 _ (adm_perm hfs (C.adm j))
    rw [fP_pul hf.c1.1 (adm_perm hfs (C.adm j)).1] at h2
    simp only [Homeomorph.apply_symm_apply] at h2
    have h3 := fP_lin (fun i => (hθ.mem i).1) (fun i => (u i : ℂ)) (C.adm j).1
    rw [show (fun t => C.γ j t) = C.γ j from rfl] at h2
    rw [h2] at h3
    simp only [hθ.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h3
    exact_mod_cast h3.symm
  refine ⟨LinearEquiv.ofInjectiveEndo L hinj, fun z => funext fun j => ?_⟩
  have h4 : pcH _ z = (fun i => ((z.1 i : ℝ) : ℂ)) +
      Complex.I • fun i => ((z.2 i : ℝ) : ℂ) := funext fun i => by
    show ((z.1 i : ℝ) : ℂ) + ((z.2 i : ℝ) : ℂ) * Complex.I = _
    simp [mul_comm]
  rw [h4, map_add, map_smul, Pi.add_apply, Pi.smul_apply, hLc, hLc, smul_eq_mul, mul_comm]
  rfl

/-- **the points that correspond under the matrix of an isomorphism are partners** -/
theorem matI_partner (hθ : Dual C θ) (hf : PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f) :
    ∀ᶠ u in 𝓝 x, Partner 𝔐 σ u (D.Z (mL (matI D θ f) (C.E u - C.E x))) := by
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β x) hθ.mem
  obtain ⟨r, hr, hrep⟩ := rep D
  set M := matI D θ f with hMd
  have hpr : ∀ v, D.pr (pul f (lin θ v)) = mL M v := fun v => by
    funext j
    rw [PCh.pr, fP_pul hf.c1.1 (D.adm j).1]
    exact fP_lin (fun i => (hθ.mem i).1) v (hf.c1.1.comp (D.adm j).1)
  have hM0 : mL M 0 = 0 := map_zero _
  have hv : Tendsto (fun u => C.E u - C.E x) (𝓝 x) (𝓝 0) := by
    have := (C.E_cont C.mem).tendsto.sub_const (C.E x)
    rwa [sub_self] at this
  have h0 : ∀ r > 0, ∀ᶠ u in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖u‖ < r :=
    fun r hr => by
      filter_upwards [ball_mem_nhds (0 : Fin _ → ℂ) hr] with v hv using mem_ball_zero_iff.1 hv
  have hT : Tendsto (mL M) (𝓝 0) (𝓝 0) := by
    have := (mL_cont M).tendsto 0
    rwa [hM0] at this
  filter_upwards [hv.eventually (rep_dual C hθ.mem hθ.dual hB), C.Z_E,
    hv.eventually (h0 _ hB.pos), hv.eventually (hT.eventually (h0 _ hr))] with u h1 h2 h3 h4
  rw [h2] at h1
  set v := C.E u - C.E x
  have hsm : Small (D.β y) (pul f (lin θ v)) := hf.bdd (c := 1 / 2) (hB.small v h3)
  obtain ⟨b, hb⟩ := exists_add 𝔐.spec.1 (D.β y) (hf.pul_mem (lin_mem hθ.mem v)) hsm
  have h5 := hrep _ (hf.pul_mem (lin_mem hθ.mem v)) hsm (by rw [hpr]; exact h4) b hb
  rw [hpr] at h5
  have h6 : PIso σ⁻¹ b (B v) := ⟨f, hf.add (hB.cv_eq v h3) hb⟩
  have h7 := ((h6.congr_left h5.symm).congr_right h1.symm).symm
  rwa [inv_inv] at h7

/-- the point `D.Z` of a matrix in the chart -/
lemma Z_matI (hθ : Dual C θ) (hf : PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f)
    (hT : ∀ z, pcH _ (pm T z) = mL (matI D θ f) (pcH _ z)) (u : X) :
    D.Z (mL (matI D θ f) (C.E u - C.E x)) = D.e.symm (pm T (C.e u)) := by
  rw [PCh.Z, map_sub, ← matI_centre hθ hf, add_sub_cancel]
  congr 1
  rw [Homeomorph.symm_apply_eq, hT]; rfl

theorem good_matI (hθ : Dual C θ) (hf : PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f)
    (hT : ∀ z, pcH _ (pm T z) = mL (matI D θ f) (pcH _ z)) : Good 𝔐 C.e D.e x y T := by
  refine ⟨(pcH _).injective ?_, ?_⟩
  · rw [hT]; exact matI_centre hθ hf
  · filter_upwards [matI_partner hθ hf] with u hu
    rw [Z_matI hθ hf hT] at hu
    exact ⟨σ, hu⟩

lemma finite_matI (hθ : Dual C θ) (σ : Equiv.Perm (Fin m)) :
    {M | ∃ f, PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f ∧ M = matI D θ f}.Finite := by
  by_cases h : ∃ f₀ : 𝔐.S₀ ≃ₜ 𝔐.S₀, PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f₀
  · obtain ⟨f₀, hf₀⟩ := h
    refine (finite_twist (D.β y) (η := fun i => pul f₀ (θ i)) (fun i => hf₀.pul_mem (hθ.mem i))
      D.adm).subset ?_
    rintro M ⟨f, hf, rfl⟩
    have h1 := hf.trans_one hf₀.symm_one
    rw [inv_inv, mul_inv_cancel] at h1
    refine ⟨f.trans f₀.symm, h1.to_affine, ?_⟩
    funext j i
    rw [fP_pul hf₀.c1.1 (adm_perm h1 (D.adm j)).1]
    simp only [matI, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  · refine Set.finite_empty.subset ?_
    rintro M ⟨f, hf, -⟩
    exact (h ⟨f, hf⟩).elim

/-- a limit of partners is a partner -/
lemma partner_of_frequently (G : 𝔐.CoverGeom) {x y : unitAreaLocus A}
    (h : ∃ᶠ q : unitAreaLocus A × unitAreaLocus A in 𝓝 (x, y), Partner 𝔐 σ (q.1 : X) (q.2 : X)) :
    Partner 𝔐 σ (x : X) (y : X) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨q, hq, hp⟩ := exists_seq_forall_of_frequently h
  obtain ⟨w, φ, hφ, hw, h1⟩ := partner_tendsto G ((continuous_fst.tendsto _).comp hq) hp
  have h2 : w = y := tendsto_nhds_unique hw
    (((continuous_snd.tendsto _).comp hq).comp hφ.tendsto_atTop)
  rwa [h2] at h1

/-- the matrices of the partners near a pair of points -/
lemma near_partner (G : 𝔐.CoverGeom) {x y : unitAreaLocus A} (C : PCh 𝔐 (x : X))
    (D : PCh 𝔐 (y : X)) (hθ : Dual C θ) (σ : Equiv.Perm (Fin m)) :
    ∀ᶠ q : unitAreaLocus A × unitAreaLocus A in 𝓝 (x, y), Partner 𝔐 σ (q.1 : X) (q.2 : X) →
      ∃ f, PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f ∧ D.E (q.2 : X) = mL (matI D θ f) (C.E q.1) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  by_cases hP : Partner 𝔐 σ (x : X) (y : X)
  swap
  · have h1 : ¬ ∃ᶠ q : unitAreaLocus A × unitAreaLocus A in 𝓝 (x, y),
        Partner 𝔐 σ (q.1 : X) (q.2 : X) := fun h => hP (partner_of_frequently G h)
    exact (not_frequently.1 h1).mono fun q hq h => absurd h hq
  obtain ⟨f₀, hf₀⟩ : PIso σ⁻¹ (D.β y) (C.β x) :=
    ((PIso.symm hP).congr_left (D.eqv _ D.mem).symm).congr_right (C.eqv _ C.mem).symm
  obtain ⟨θ', hθ'⟩ := exists_dual' D
  set M := matI D θ f₀ with hM
  set Λ : X → X := fun u => D.Z (mL M (C.E u - C.E x)) with hΛ
  have hv : Tendsto (fun u => mL M (C.E u - C.E x)) (𝓝 (x : X)) (𝓝 0) := by
    have h1 := (C.E_cont C.mem).tendsto.sub_const (C.E x)
    rw [sub_self] at h1
    have h2 := (mL_cont M).tendsto 0
    rw [map_zero] at h2
    exact h2.comp h1
  have hΛt : Tendsto Λ (𝓝 (x : X)) (𝓝 (y : X)) := by
    have h1 := D.Z_near.self_of_nhds.1.tendsto
    rw [D.Z_zero] at h1
    exact h1.comp hv
  have hgood : ∀ᶠ u in 𝓝 (x : X), Partner 𝔐 σ u (Λ u) ∧ Λ u ∈ D.U ∧
      D.E (Λ u) = mL M (C.E u) := by
    filter_upwards [matI_partner hθ hf₀, hv.eventually D.Z_near] with u h1 h2
    refine ⟨h1, h2.2.1, h2.2.2.trans ?_⟩
    rw [map_sub, matI_centre hθ hf₀, add_sub_cancel]
  by_contra hcon
  have hfst : Tendsto (fun q : unitAreaLocus A × unitAreaLocus A => (q.1 : X)) (𝓝 (x, y))
      (𝓝 (x : X)) := (continuous_subtypeVal.comp continuous_fst).tendsto (x, y)
  have hsnd : Tendsto (fun q : unitAreaLocus A × unitAreaLocus A => (q.2 : X)) (𝓝 (x, y))
      (𝓝 (y : X)) := (continuous_subtypeVal.comp continuous_snd).tendsto (x, y)
  obtain ⟨q, hq, hp⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually (hfst.eventually hgood))
  push Not at hp
  obtain ⟨n, a, ha, -, hper⟩ := (twist D D.mem (hsnd.comp hq)
    (D.conv' D.mem (hΛt.comp (hfst.comp hq)) fun n => (hp n).2.2.1)
    (Eventually.of_forall fun n =>
      (PIso.unique (hp n).1.1 (hp n).2.1).trans (D.eqv _ (hp n).2.2.1).symm).frequently).exists
  have hcomp := (PermHomeo.of_affine ha).trans_one hf₀
  rw [mul_one] at hcomp
  refine (hp n).1.2 _ hcomp (funext fun j => ?_)
  have hj : Adm 𝔐.p₀ fun t => a (D.γ j t) := (D.adm j).comp ha
  refine (hper j).trans ?_
  change (D.β (Λ (q n).1)).pathPeriod (fun t => a (D.γ j t)) = _
  rw [period_adm hθ' _ hj]
  have h1 : ∀ k, (D.β (Λ (q n).1)).pathPeriod (D.γ k) = ∑ i, C.E (q n).1 i * M k i := fun k => by
    rw [← D.E_eq (hp n).2.2.1, (hp n).2.2.2]; rfl
  have h2 : ∀ i, matI D θ (a.trans f₀) j i = ∑ k, M k i * fP (θ' k) (fun t => a (D.γ j t)) :=
    fun i => by
      have h3 := fP_adm hθ' (hf₀.pul_mem (hθ.mem i)) hj
      rw [fP_pul hf₀.c1.1 hj.1] at h3
      refine h3.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [fP_pul hf₀.c1.1 (D.adm k).1]; rfl
  change _ = ∑ i, C.E (q n).1 i * matI D θ (a.trans f₀) j i
  simp only [h1, h2, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **near a pair of points of the level cover, "the same point of the stratum" is given in period
charts by finitely many linear bijections** (tex 747–769, 985–990) -/
theorem near_iso (G : 𝔐.CoverGeom) {x y : unitAreaLocus A}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hx : (x : X) ∈ e.source)
    (he' : e' ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hy : (y : X) ∈ e'.source) :
    ∃ 𝒯 : Set ((Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)),
      𝒯.Finite ∧ (∀ T ∈ 𝒯, Good 𝔐 e e' x y T) ∧
        ∀ᶠ q : unitAreaLocus A × unitAreaLocus A in 𝓝 (x, y), UEquiv 𝔐 (q.1 : X) (q.2 : X) →
          ∃ T ∈ 𝒯, e' (q.2 : X) = pm T (e (q.1 : X)) := by
  obtain ⟨C, rfl⟩ := exists_pCh 𝔐 he hx
  obtain ⟨D, rfl⟩ := exists_pCh 𝔐 he' hy
  obtain ⟨θ, hθ⟩ := exists_dual' C
  refine ⟨{T | ∃ σ : Equiv.Perm (Fin m), ∃ f, PermHomeo σ⁻¹ (D.β y) (C.β x) 1 f ∧
    ∀ z, pcH _ (pm T z) = mL (matI D θ f) (pcH _ z)}, ?_, ?_, ?_⟩
  · refine ((finite_iUnion fun σ => finite_matI (D := D) hθ σ).biUnion
      (t := fun M => {T | ∀ z, pcH _ (pm T z) = mL M (pcH _ z)}) fun M _ => ?_).subset ?_
    · refine Set.Subsingleton.finite fun T hT T' hT' => LinearEquiv.ext fun v => ?_
      have h1 := (pcH _).injective ((hT (v, 0)).trans (hT' (v, 0)).symm)
      exact congrArg Prod.fst h1
    · rintro T ⟨σ, f, hf, hT⟩
      exact mem_iUnion₂.2 ⟨_, mem_iUnion.2 ⟨σ, f, hf, rfl⟩, hT⟩
  · rintro T ⟨σ, f, hf, hT⟩
    exact good_matI hθ hf hT
  · filter_upwards [eventually_all.2 fun σ => near_partner G C D hθ σ] with q hq
    rintro ⟨σ, h⟩
    obtain ⟨f, hf, h1⟩ := hq σ h
    obtain ⟨T, hT⟩ := matI_real hθ hf
    exact ⟨T, ⟨σ, f, hf, hT⟩, (pcH _).injective (h1.trans (hT _).symm)⟩

end Sat22M
end RationalBilliards
