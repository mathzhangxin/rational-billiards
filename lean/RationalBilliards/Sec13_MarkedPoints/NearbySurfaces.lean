/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.RelativePeriods

/-!
# Section 13: the surfaces near a point of the stratum are the small changes of its form

**`rep`**: let `C` be a period chart at `x₀`, with central structure `a`.  If `ξ` is a small closed
form that vanishes near the marked points and has small integrals `v` along the paths of the chart,
then the point with the periods `E x₀ + v` is the surface `a + ξ`.

Path lifting (a clause of the class of strata) gives a near point for `a + ξ`, but with the periods
of `a + ξ` along the images of the paths under some automorphism of `a`.  So the statement holds
for one element of every orbit of the finite group of matrices; it is a closed condition, by path
lifting an open one off the fixed spaces of the matrices, and these do not separate the ball,
because they are complex subspaces.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

/-! ## Linear algebra -/

section Alg

variable {N : ℕ}

lemma dense_ne_zero {L : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)} (hL : L ≠ 0) :
    Dense {v | L v ≠ 0} := by
  have h : {v | L v ≠ 0} = ((LinearMap.ker L : Submodule ℂ (Fin N → ℂ)) : Set (Fin N → ℂ))ᶜ := by
    ext v; simp
  rw [h, ← interior_eq_empty_iff_dense_compl]
  by_contra hne
  have := Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.2 hne)
  exact hL (LinearMap.ker_eq_top.1 this)

lemma isOpen_ne_zero (L : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) : IsOpen {v | L v ≠ 0} :=
  isOpen_ne_fun (LinearMap.continuous_of_finiteDimensional L) continuous_const

/-- the arcs from `0` to `1` in `ℂ` -/
noncomputable def cc (τ s : ℝ) : ℂ := (s : ℂ) + ((τ * (s * (1 - s)) : ℝ) : ℂ) * Complex.I

lemma cc_re (τ s : ℝ) : (cc τ s).re = s := by simp [cc]
lemma cc_im (τ s : ℝ) : (cc τ s).im = τ * (s * (1 - s)) := by simp [cc]
lemma cc_cont : Continuous fun q : ℝ × ℝ => cc q.1 q.2 := by unfold cc; fun_prop

/-- different arcs meet at the ends only -/
lemma cc_inj {τ τ' s s' : ℝ} (h : cc τ s = cc τ' s') (h0 : s ≠ 0) (h1 : s ≠ 1) : τ = τ' := by
  have hss : s = s' := by rw [← cc_re τ s, h, cc_re]
  subst hss
  have h4 : τ * (s * (1 - s)) = τ' * (s * (1 - s)) := by rw [← cc_im, h, cc_im]
  exact mul_right_cancel₀ (mul_ne_zero h0 (sub_ne_zero.2 h1.symm)) h4

/-- the arcs in a complex line -/
noncomputable def pp (v₁ v : Fin N → ℂ) (τ s : ℝ) : Fin N → ℂ := v₁ + cc τ s • (v - v₁)

lemma pp_zero (v₁ v : Fin N → ℂ) (τ : ℝ) : pp v₁ v τ 0 = v₁ := by simp [pp, cc]
lemma pp_one (v₁ v : Fin N → ℂ) (τ : ℝ) : pp v₁ v τ 1 = v := by simp [pp, cc]
lemma pp_cont (v₁ v : Fin N → ℂ) : Continuous fun q : ℝ × ℝ => pp v₁ v q.1 q.2 :=
  continuous_const.add (cc_cont.smul continuous_const)

lemma pp_bad {L : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)} {v₁ v : Fin N → ℂ} (h₁ : L v₁ ≠ 0)
    (h : L v ≠ 0) : {τ : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, L (pp v₁ v τ s) = 0}.Subsingleton := by
  rintro τ ⟨s, -, hτ⟩ τ' ⟨s', -, hτ'⟩
  have e1 : ∀ τ s, L (pp v₁ v τ s) = L v₁ + cc τ s • L (v - v₁) := fun τ s => by
    rw [pp, map_add, map_smul]
  have hs0 : s ≠ 0 := by rintro rfl; rw [pp_zero] at hτ; exact h₁ hτ
  have hs1 : s ≠ 1 := by rintro rfl; rw [pp_one] at hτ; exact h hτ
  refine cc_inj (s' := s') ?_ hs0 hs1
  rw [e1] at hτ hτ'
  have h2 : (cc τ s - cc τ' s') • L (v - v₁) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.2 (add_left_cancel (hτ.trans hτ'.symm))
  refine sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right fun h3 => ?_)
  rw [h3, smul_zero, add_zero] at hτ
  exact h₁ hτ

lemma pp_ball {r : ℝ} {v₁ v : Fin N → ℂ} (hv₁ : v₁ ∈ ball (0 : Fin N → ℂ) r)
    (hv : v ∈ ball (0 : Fin N → ℂ) r) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, pp v₁ v τ s ∈ ball (0 : Fin N → ℂ) r := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have e : pp v₁ v 0 s = (1 - s) • v₁ + s • v := by
    funext i
    simp only [pp, cc, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have h1 : pp v₁ v 0 s ∈ ball (0 : Fin N → ℂ) r := by
    rw [e]
    exact convex_ball (0 : Fin N → ℂ) r hv₁ hv (sub_nonneg.2 hs.2) hs.1 (by ring)
  exact ((pp_cont v₁ v).tendsto (0, s)).eventually (isOpen_ball.mem_nhds h1)

/-- the parameters of the arcs that meet the kernel of `L` -/
def badT (v₁ v : Fin N → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)) : Set ℝ :=
  {τ : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, L (pp v₁ v τ s) = 0}

lemma pp_line (v₁ v : Fin N → ℂ) (τ : ℝ) : Continuous (pp v₁ v τ) := by
  unfold pp cc; fun_prop

lemma exists_good {T : Set ℝ} (hT : T.Finite) {P : ℝ → Prop} (hP : ∀ᶠ τ in 𝓝 0, P τ) :
    ∃ τ, τ ∉ T ∧ P τ :=
  ((mem_closure_iff_frequently.1 (hT.countable.dense_compl ℝ 0)).and_eventually hP).exists

/-- two points of a ball off finitely many proper complex subspaces are joined by a path in the ball
off the subspaces -/
theorem exists_path_off {𝓛 : Set ((Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))} (hfin : 𝓛.Finite) {r : ℝ}
    {v₁ v : Fin N → ℂ} (hv₁ : v₁ ∈ ball (0 : Fin N → ℂ) r) (hL₁ : ∀ L ∈ 𝓛, L v₁ ≠ 0)
    (hv : v ∈ ball (0 : Fin N → ℂ) r) (hLv : ∀ L ∈ 𝓛, L v ≠ 0) :
    ∃ p : ℝ → Fin N → ℂ, Continuous p ∧ p 0 = v₁ ∧ p 1 = v ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      p s ∈ ball (0 : Fin N → ℂ) r ∧ ∀ L ∈ 𝓛, L (p s) ≠ 0 := by
  have hbf : (⋃ L ∈ 𝓛, badT v₁ v L).Finite :=
    hfin.biUnion fun L hL => Set.Subsingleton.finite (pp_bad (hL₁ L hL) (hLv L hL))
  obtain ⟨τ, hτ, hτb⟩ := exists_good hbf (pp_ball hv₁ hv)
  exact ⟨pp v₁ v τ, pp_line v₁ v τ, pp_zero _ _ _, pp_one _ _ _, fun s hs => ⟨hτb s hs,
    fun L hL h => hτ (mem_iUnion₂.2 ⟨L, hL, s, hs, h⟩)⟩⟩

/-- finitely many proper complex subspaces do not separate a ball: a set that is relatively closed
in the ball and relatively open off the subspaces contains the ball as soon as it contains a point
off the subspaces -/
theorem ball_subset_of_clopen {𝓛 : Set ((Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))} (hfin : 𝓛.Finite)
    (h0 : ∀ L ∈ 𝓛, L ≠ 0) {r : ℝ} {G : Set (Fin N → ℂ)}
    (hcl : ∀ v ∈ ball (0 : Fin N → ℂ) r, (∃ᶠ w in 𝓝 v, w ∈ G) → v ∈ G)
    (hop : ∀ v ∈ ball (0 : Fin N → ℂ) r, v ∈ G → (∀ L ∈ 𝓛, L v ≠ 0) → ∀ᶠ w in 𝓝 v, w ∈ G)
    {v₁ : Fin N → ℂ} (hv₁ : v₁ ∈ ball (0 : Fin N → ℂ) r) (hG₁ : v₁ ∈ G) (hL₁ : ∀ L ∈ 𝓛, L v₁ ≠ 0) :
    ball (0 : Fin N → ℂ) r ⊆ G := by
  -- first the points off the subspaces
  have key : ∀ v ∈ ball (0 : Fin N → ℂ) r, (∀ L ∈ 𝓛, L v ≠ 0) → v ∈ G := by
    intro v hv hLv
    obtain ⟨p, hpc, hp0, hp1, hp⟩ := exists_path_off hfin hv₁ hL₁ hv hLv
    -- along the path the set is open and closed
    let T : Set (Icc (0 : ℝ) 1) := {s | p s ∈ G}
    have hpT : Continuous fun s : Icc (0 : ℝ) 1 => p s := hpc.comp continuous_subtypeVal
    have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun s hs =>
      (hpT.tendsto s).eventually (hop _ (hp s s.2).1 hs (hp s s.2).2)
    have hTc : IsClosed T := isClosed_of_closure_subset fun s hs =>
      hcl _ (hp s s.2).1 ((hpT.tendsto s).frequently (mem_closure_iff_frequently.1 hs))
    have hT : T = univ := IsClopen.eq_univ ⟨hTc, hTo⟩
      ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, by change p 0 ∈ G; rwa [hp0]⟩
    have : (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T := hT ▸ mem_univ _
    change p 1 ∈ G at this
    rwa [hp1] at this
  intro v hv
  refine hcl v hv ?_
  have : Finite 𝓛 := hfin
  have hd : Dense (⋂ L : 𝓛, {v | L.1 v ≠ 0}) :=
    dense_iInter_of_isOpen (fun L => isOpen_ne_zero L.1) fun L => dense_ne_zero (h0 L.1 L.2)
  refine ((mem_closure_iff_frequently.1 (hd v)).and_eventually
    (isOpen_ball.mem_nhds hv)).mono fun w hw => ?_
  exact key w hw.2 fun L hL => mem_iInter.1 hw.1 ⟨L, hL⟩

end Alg

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {x₀ : X}

/-- (D) the integrals along the paths of the chart -/
noncomputable def PCh.pr (C : PCh 𝔐 x₀) (ξ : FF 𝔐.S₀) : Fin (abelianPeriodDim g m) → ℂ :=
  fun j => fP ξ (C.γ j)

/-- the matrix of an automorphism on dual forms -/
noncomputable def PCh.mt (C : PCh 𝔐 x₀) (θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀)
    (f : 𝔐.S₀ → 𝔐.S₀) : (Fin (abelianPeriodDim g m) → ℂ) →ₗ[ℂ] (Fin (abelianPeriodDim g m) → ℂ) :=
  mL fun j i => fP (θ i) fun t => f (C.γ j t)

section Dual

variable (C : PCh 𝔐 x₀) {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀} (hθ : ∀ i, θ i ∈ VF 𝔐.p₀)
  (hd : ∀ i j, fP (θ i) (C.γ j) = if i = j then 1 else 0)

include hθ hd

lemma pr_lin (v : Fin (abelianPeriodDim g m) → ℂ) : C.pr (lin θ v) = v := by
  funext j
  rw [PCh.pr, fP_lin (fun i => (hθ i).1) v (C.adm j).1]
  simp [hd]

lemma mt_inj {f : 𝔐.S₀ ≃ₜ 𝔐.S₀} (hf : IsAffineHomeo (C.β x₀) (C.β x₀) 1 f) :
    Function.Injective (C.mt θ f) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hξ := lin_mem hθ v
  have h1 : ∀ δ, Adm 𝔐.p₀ δ → fP (pul f (lin θ v)) δ = 0 := fun δ hδ =>
    dep C (pul_mem hf hξ) (fun j => by
      rw [fP_pul (aff_c1 hf).1 (C.adm j).1, fP_lin (fun i => (hθ i).1) v ((C.adm j).comp hf).1]
      exact congrFun hv j) hδ
  rw [← pr_lin C hθ hd v]
  funext j
  have h2 := h1 _ ((C.adm j).comp (aff_symm hf))
  rw [fP_pul (aff_c1 hf).1 ((C.adm j).comp (aff_symm hf)).1] at h2
  simp only [Homeomorph.apply_symm_apply] at h2
  exact h2

/-- **near points and dual forms** -/
theorem rep_dual {ε : ℝ} {B : (Fin (abelianPeriodDim g m) → ℂ) → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hB : LinFam (C.β x₀) θ ε B) :
    ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), (𝔐.α (C.Z v)).IsMarkedDiffeoEquiv (B v) := by
  set 𝒜 := {L | ∃ f : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β x₀) (C.β x₀) 1 f ∧ L = C.mt θ f} with h𝒜
  have hfin : 𝒜.Finite := by
    refine ((finite_twist (C.β x₀) hθ C.adm).image mL).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  let G : Set (Fin (abelianPeriodDim g m) → ℂ) := {v | (𝔐.α (C.Z v)).IsMarkedDiffeoEquiv (B v)}
  have hcont : ∀ L : (Fin (abelianPeriodDim g m) → ℂ) →ₗ[ℂ] (Fin (abelianPeriodDim g m) → ℂ),
      Continuous L := fun L => LinearMap.continuous_of_finiteDimensional L
  have hε : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖v‖ < ε := by
    filter_upwards [ball_mem_nhds (0 : Fin _ → ℂ) hB.pos] with v hv using mem_ball_zero_iff.1 hv
  have hsmall : ∀ {P : (Fin (abelianPeriodDim g m) → ℂ) → Prop}, (∀ᶠ v in 𝓝 0, P v) →
      ∀ᶠ v in 𝓝 0, ∀ L ∈ 𝒜, P (L v) := fun hP =>
    (Filter.eventually_all_finite hfin).2 fun L _ => by
      have := (hcont L).tendsto 0
      rw [map_zero] at this
      exact this.eventually hP
  -- the isomorphisms of near structures act as automorphisms of the centre
  have hiso : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ∀ f : 𝔐.S₀ ≃ₜ 𝔐.S₀,
      IsAffineHomeo (C.β (C.Z v)) (B v) 1 f → ∃ h : 𝔐.S₀ ≃ₜ 𝔐.S₀,
        IsAffineHomeo (C.β x₀) (C.β x₀) 1 h ∧
          ∀ j, SameP 𝔐.p₀ κ (fun t => f (C.γ j t)) fun t => h (C.γ j t) := by
    by_contra hcon
    obtain ⟨v, hv, hvn⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually (hε.and C.Z_near))
    have hf : ∀ n, ∃ f : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β (C.Z (v n))) (B (v n)) 1 f ∧
        ¬ ∃ h : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β x₀) (C.β x₀) 1 h ∧
          ∀ j, SameP 𝔐.p₀ κ (fun t => f (C.γ j t)) fun t => h (C.γ j t) := fun n => by
      have := (hvn n).1
      push Not at this ⊢
      exact this
    choose f hf hfn using hf
    have hZ : Tendsto (fun n => C.Z (v n)) atTop (𝓝 x₀) := by
      have := C.Z_near.self_of_nhds.1.tendsto
      rw [C.Z_zero] at this
      exact this.comp hv
    obtain ⟨h, hh, hcc⟩ := limit_aff (C.conv' C.mem hZ fun n => (hvn n).2.2.2.1)
      (hB.conv_zero (fun n => (hvn n).2.1) hv) hf
      (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
    obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun j => same_of_limit hf hh hcc (C.adm j)).exists
    exact hfn n ⟨h, hh, hn⟩
  obtain ⟨r, hr, hrn⟩ := Metric.eventually_nhds_iff_ball.1 ((hε.and C.Z_near).and hiso)
  -- the periods of a member of the family along the images of the paths
  have hBper : ∀ v, ‖v‖ < ε → ∀ h : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β x₀) (C.β x₀) 1 h → ∀ j,
      (B v).pathPeriod (fun t => h (C.γ j t)) = C.E x₀ j + C.mt θ h v j := fun v hv h hh j => by
    rw [hB.period hv ((C.adm j).comp hh).1, period_aff hh (C.adm j).1, C.E_eq C.mem]
    rfl
  -- one element of every orbit is good
  have horb : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ∃ L ∈ 𝒜, L v ∈ G := by
    filter_upwards [hB.near_twist C (C.isOpen.mem_nhds C.mem), hε, hsmall (hε.and C.Z_near)]
      with v hv hvε hvL
    obtain ⟨f, hf, x, -, hxU, hxe, hxE⟩ := hv
    have hL : C.mt θ f ∈ 𝒜 := ⟨f, hf, rfl⟩
    obtain ⟨hLε, -, hZU, hZE⟩ := hvL _ hL
    refine ⟨_, hL, ?_⟩
    have hx : C.Z (C.mt θ f v) = x := C.E_inj hZU hxU (hZE.trans hxE.symm)
    have hs := hB.small v hvε
    obtain ⟨c, hc⟩ := exists_add 𝔐.spec.1 (C.β x₀) (pul_mem hf (lin_mem hθ v)) (hs.pul hf)
    have h1 := (equiv_pul hf (hB.cv_eq v hvε) hc).isMarkedDiffeoEquiv
    change (𝔐.α (C.Z _)).IsMarkedDiffeoEquiv _
    rw [hx]
    refine equiv_of_periods (pul_mem hf (lin_mem hθ v)) (lin_mem hθ _) (hs.pul hf)
      (hB.small _ hLε) hc (hB.cv_eq _ hLε) (fun δ hδ => ?_) (hxe.trans h1.symm)
    refine dep_eq C (pul_mem hf (lin_mem hθ v)) (lin_mem hθ _) (fun j => ?_) hδ
    refine Eq.trans ?_ (congrFun (pr_lin C hθ hd (C.mt θ f v)) j).symm
    rw [fP_pul (aff_c1 hf).1 (C.adm j).1, fP_lin (fun i => (hθ i).1) v ((C.adm j).comp hf).1]
    rfl
  -- closed and open
  have hcl : ∀ v ∈ ball (0 : Fin (abelianPeriodDim g m) → ℂ) r, (∃ᶠ w in 𝓝 v, w ∈ G) → v ∈ G := by
    intro v hv hw
    obtain ⟨w, hwl, hwn⟩ := exists_seq_forall_of_frequently
      (hw.and_eventually (isOpen_ball.mem_nhds hv))
    exact equiv_limit ((hrn v hv).1.2.1.tendsto.comp hwl)
      (hB.conv (fun n => (hrn _ (hwn n).2).1.1) (hrn v hv).1.1 hwl)
      (Eventually.frequently (Eventually.of_forall fun n => (hwn n).1))
  let 𝓛 := (fun L => L - LinearMap.id) '' 𝒜 \ {0}
  have hop : ∀ v ∈ ball (0 : Fin (abelianPeriodDim g m) → ℂ) r, v ∈ G → (∀ L ∈ 𝓛, L v ≠ 0) →
      ∀ᶠ w in 𝓝 v, w ∈ G := by
    intro v hv hvG hvL
    by_contra hcon
    obtain ⟨w, hwl, hwn⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually (isOpen_ball.mem_nhds hv))
    obtain ⟨⟨hvε, -, hvU, hvE⟩, hvi⟩ := hrn v hv
    have hwε : ∀ n, ‖w n‖ < ε := fun n => (hrn _ (hwn n).2).1.1
    obtain ⟨x, hx, hxe⟩ := hB.near hvε hvG hwε hwl
    obtain ⟨n, f, hf, hU, hn⟩ := (twist C hvU hx (hB.conv hwε hvε hwl)
      (Eventually.frequently (Eventually.of_forall hxe))).exists
    obtain ⟨h, hh, hs⟩ := hvi f hf
    have h1 : C.mt θ h v = v := funext fun j => by
      have h2 : C.E (C.Z v) j = C.E x₀ j + C.mt θ h v j := by
        rw [C.E_eq hvU, ← period_aff hf (C.adm j).1, hs j, hBper v hvε h hh j]
      rw [hvE, Pi.add_apply] at h2
      exact (add_left_cancel h2).symm
    have h3 : C.mt θ h - LinearMap.id = 0 := by
      by_contra hne
      refine hvL _ ⟨⟨_, ⟨h, hh, rfl⟩, rfl⟩, hne⟩ ?_
      rw [LinearMap.sub_apply, h1, LinearMap.id_apply, sub_self]
    refine (hwn n).1 ?_
    obtain ⟨-, -, hwU, hwE⟩ := (hrn _ (hwn n).2).1
    have h4 : C.Z (w n) = x n := C.E_inj hwU hU (funext fun j => by
      rw [hwE, hn j, hs j, hBper _ (hwε n) h hh j, sub_eq_zero.1 h3]; rfl)
    change (𝔐.α (C.Z _)).IsMarkedDiffeoEquiv _
    rw [h4]; exact hxe n
  -- a good point off the fixed spaces
  obtain ⟨v₁, hv₁, hG₁, hL₁⟩ : ∃ v₁ ∈ ball (0 : Fin (abelianPeriodDim g m) → ℂ) r, v₁ ∈ G ∧
      ∀ L ∈ 𝓛, L v₁ ≠ 0 := by
    obtain ⟨ρ, hρ, hρn⟩ := Metric.eventually_nhds_iff_ball.1
      (horb.and (hsmall (ball_mem_nhds (0 : Fin (abelianPeriodDim g m) → ℂ) (half_pos hr))))
    let S : 𝒜 → Set (Fin (abelianPeriodDim g m) → ℂ) := fun L =>
      {v | L.1 v ∈ closedBall (0 : Fin (abelianPeriodDim g m) → ℂ) (r / 2) ∧ L.1 v ∈ G}
    have hSc : ∀ L, IsClosed (S L) := fun L => by
      refine IsSeqClosed.isClosed fun v v₀ hv hl => ?_
      have h1 := ((hcont L.1).tendsto v₀).comp hl
      have h2 : L.1 v₀ ∈ closedBall (0 : Fin (abelianPeriodDim g m) → ℂ) (r / 2) :=
        isClosed_closedBall.mem_of_tendsto h1 (Eventually.of_forall fun n => (hv n).1)
      exact ⟨h2, hcl _ (closedBall_subset_ball (half_lt_self hr) h2)
        (h1.frequently (Eventually.frequently (Eventually.of_forall fun n => (hv n).2)))⟩
    have : Finite 𝒜 := hfin
    obtain ⟨L, hL⟩ : ∃ L, (interior (S L)).Nonempty := by
      by_contra hno
      push Not at hno
      have h1 : Dense (⋂ L, (S L)ᶜ) := dense_iInter_of_isOpen (fun L => (hSc L).isOpen_compl)
        fun L => interior_eq_empty_iff_dense_compl.1 (hno L)
      obtain ⟨v, hv, hvS⟩ := h1.inter_open_nonempty (ball 0 ρ) isOpen_ball ⟨0, mem_ball_self hρ⟩
      obtain ⟨⟨L, hL, hLG⟩, hb⟩ := hρn v hv
      exact (mem_iInter.1 hvS ⟨L, hL⟩) ⟨ball_subset_closedBall (hb L hL), hLG⟩
    obtain ⟨f, hf, hLf⟩ := L.2
    have hinj : Function.Injective L.1 := by rw [hLf]; exact mt_inj C hθ hd hf
    have hsur : Function.Surjective L.1 := LinearMap.surjective_of_injective hinj
    have h𝓛fin : 𝓛.Finite := (hfin.image _).subset sdiff_subset
    have : Finite 𝓛 := h𝓛fin
    have hd' : Dense (⋂ K : 𝓛, {v | (K.1 ∘ₗ L.1) v ≠ 0}) :=
      dense_iInter_of_isOpen (fun K => isOpen_ne_zero _) fun K => dense_ne_zero fun h0 =>
        K.2.2 (LinearMap.ext fun w => by
          obtain ⟨u, rfl⟩ := hsur w
          exact congrArg (fun T : _ →ₗ[ℂ] _ => T u) h0)
    obtain ⟨u, hu, huK⟩ := hd'.inter_open_nonempty _ isOpen_interior hL
    have huS := interior_subset hu
    exact ⟨L.1 u, closedBall_subset_ball (half_lt_self hr) huS.1, huS.2,
      fun K hK => mem_iInter.1 huK ⟨K, hK⟩⟩
  have hall := ball_subset_of_clopen ((hfin.image _).subset sdiff_subset) (fun L hL => hL.2)
    hcl hop hv₁ hG₁ hL₁
  filter_upwards [ball_mem_nhds (0 : Fin (abelianPeriodDim g m) → ℂ) hr] with v hv using hall hv

end Dual

/-- **the point with the periods `E x₀ + v` is the surface `a + ξ`**, for every small closed form
`ξ` that vanishes near the marked points and has the integrals `v` along the paths of the
chart -/
theorem rep (C : PCh 𝔐 x₀) : ∃ ε > 0, ∀ ξ ∈ VF 𝔐.p₀, Small (C.β x₀) ξ → ‖C.pr ξ‖ < ε →
    ∀ b : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ, cv b = cv (C.β x₀) + ξ →
      (𝔐.α (C.Z (C.pr ξ))).IsMarkedDiffeoEquiv b := by
  obtain ⟨θ, hθ, hd, -⟩ := exists_dual C
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β x₀) hθ
  have h1 := rep_dual C hθ hd hB
  obtain ⟨r, hr, hrn⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨min r ε, lt_min hr hB.pos, fun ξ hξ hs hv b hb => ?_⟩
  have hv1 := hv.trans_le (min_le_right _ _)
  refine equiv_of_periods (lin_mem hθ (C.pr ξ)) hξ (hB.small _ hv1) hs (hB.cv_eq _ hv1) hb
    (fun δ hδ => dep_eq C (lin_mem hθ _) hξ
      (fun j => congrFun (pr_lin C hθ hd (C.pr ξ)) j) hδ) ?_
  exact hrn _ (mem_ball_zero_iff.2 (hv.trans_le (min_le_left _ _)))

end Sec13
end RationalBilliards
