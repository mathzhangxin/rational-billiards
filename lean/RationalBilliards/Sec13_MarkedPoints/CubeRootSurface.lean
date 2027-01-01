/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.WindingNumbers

/-!
# Section 13: the space `z³ = f` over a surface

"Such a cover exists … Complete the cover" (tex 5097–5102).  For a continuous function `f` on a
compact connected surface `S` that vanishes at finitely many points, with winding number prime to
three there (`exists_fun`), let `Tri f` be the set of the pairs `(s, z)` with `z³ = f s`.

* it is compact, Hausdorff and, if `f` vanishes somewhere, connected;
* `exists_chart_reg`, `exists_chart_mark`: at a point over a regular point the coordinate of `S` is
  a coordinate; at a point over a zero of `f` there is a coordinate whose cube is the coordinate of
  `S` ("a point above an obstacle of order `a` is a zero of order `3 a + 2`").
-/

open Set Filter Topology Metric

namespace RationalBilliards
namespace Sec13

/-! ## The cube roots of unity -/

/-- a primitive cube root of unity -/
noncomputable def om3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma om3_prim : IsPrimitiveRoot om3 3 := by
  have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa [om3] using this

lemma om3_sum : om3 ^ 2 + om3 + 1 = 0 := by
  have := om3_prim.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at this
  linear_combination this

lemma om3_cube : om3 ^ 3 = 1 := om3_prim.pow_eq_one
lemma om3_ne : om3 ≠ 0 := om3_prim.ne_zero (by norm_num)
lemma om3_ne_one : om3 ≠ 1 := om3_prim.ne_one (by norm_num)
lemma om3_sq_ne_one : om3 ^ 2 ≠ 1 := fun h => om3_ne_one (by linear_combination om3_cube - om3 * h)

lemma cube_eq {z w : ℂ} (h : z ^ 3 = w ^ 3) : z = w ∨ z = om3 * w ∨ z = om3 ^ 2 * w := by
  have h1 : (z - w) * ((z - om3 * w) * (z - om3 ^ 2 * w)) = 0 := by
    linear_combination h + (z - w) * w ^ 2 * om3_cube - (z - w) * z * w * om3_sum
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl (sub_eq_zero.1 h2)
  · rcases mul_eq_zero.1 h2 with h2 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h2))

/-! ## The space -/

variable {S : Type} [TopologicalSpace S]

/-- (D) the pairs `(s, z)` with `z³ = f s` -/
def Tri (f : S → ℂ) : Type := {t : S × ℂ // t.2 ^ 3 = f t.1}

namespace Tri

variable {f : S → ℂ}

instance : TopologicalSpace (Tri f) := inferInstanceAs (TopologicalSpace {t : S × ℂ // _})
instance [T2Space S] : T2Space (Tri f) := inferInstanceAs (T2Space {t : S × ℂ // _})

/-- the projection -/
def pr (t : Tri f) : S := t.1.1
/-- the root -/
def rt (t : Tri f) : ℂ := t.1.2

lemma rt_cube (t : Tri f) : t.rt ^ 3 = f t.pr := t.2
lemma pr_cont : Continuous (pr : Tri f → S) := continuous_fst.comp continuous_subtypeVal
lemma rt_cont : Continuous (rt : Tri f → ℂ) := continuous_snd.comp continuous_subtypeVal

lemma ext' {t t' : Tri f} (h : t.pr = t'.pr) (h' : t.rt = t'.rt) : t = t' :=
  Subtype.ext (Prod.ext h h')

/-- a point -/
def mk (s : S) (z : ℂ) (h : z ^ 3 = f s) : Tri f := ⟨(s, z), h⟩

lemma continuousOn_mk {R : Type} [TopologicalSpace R] {F : R → Tri f} {A : Set R}
    (h1 : ContinuousOn (fun x => (F x).pr) A) (h2 : ContinuousOn (fun x => (F x).rt) A) :
    ContinuousOn F A := by
  have h : Topology.IsInducing (fun t : Tri f => (t.pr, t.rt)) := ⟨rfl⟩
  exact h.continuousOn_iff.2 (h1.prodMk h2)

theorem compactSpace [CompactSpace S] (hf : Continuous f) : CompactSpace (Tri f) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have h1 : IsCompact {t : S × ℂ | t.2 ^ 3 = f t.1} := by
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (max 1 M))).of_isClosed_subset
      (isClosed_eq (by fun_prop) (hf.comp continuous_fst)) ?_
    rintro ⟨s, z⟩ hz
    refine ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
    have h2 : ‖z‖ ^ 3 ≤ M := by
      rw [← norm_pow, show z ^ 3 = f s from hz]; exact hM s (mem_univ s)
    by_contra h3
    have h4 : 1 < ‖z‖ := (le_max_left _ _).trans_lt (not_le.1 h3)
    have h5 : M < ‖z‖ := (le_max_right _ _).trans_lt (not_le.1 h3)
    nlinarith [mul_self_nonneg (‖z‖ - 1), mul_pos (sub_pos.2 h4) (sub_pos.2 h4)]
  exact isCompact_iff_compactSpace.1 h1

lemma pr_surj : Function.Surjective (pr : Tri f → S) := fun s => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (f s) (n := 3) (by norm_num)
  exact ⟨mk s z hz, rfl⟩

/-- multiplication of the root by `ω` -/
noncomputable def mul1 (t : Tri f) : Tri f :=
  mk t.pr (om3 * t.rt) (by rw [mul_pow, om3_cube, one_mul, rt_cube])

/-- multiplication of the root by `ω²` -/
noncomputable def mul2 (t : Tri f) : Tri f :=
  mk t.pr (om3 ^ 2 * t.rt) (by
    rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, om3_cube, one_pow, one_mul, rt_cube])

lemma mul1_cont : Continuous (mul1 : Tri f → Tri f) :=
  Continuous.subtype_mk (pr_cont.prodMk (continuous_const.mul rt_cont)) _

lemma mul2_cont : Continuous (mul2 : Tri f → Tri f) :=
  Continuous.subtype_mk (pr_cont.prodMk (continuous_const.mul rt_cont)) _

lemma mul2_mul1 (t : Tri f) : mul2 (mul1 t) = t := ext' rfl (by
  change om3 ^ 2 * (om3 * t.rt) = t.rt
  linear_combination t.rt * om3_cube)

lemma mul1_mul2 (t : Tri f) : mul1 (mul2 t) = t := ext' rfl (by
  change om3 * (om3 ^ 2 * t.rt) = t.rt
  linear_combination t.rt * om3_cube)

/-- the deck transformation `z ↦ ω z` -/
noncomputable def tau (f : S → ℂ) : Tri f ≃ₜ Tri f where
  toFun := mul1
  invFun := mul2
  left_inv := mul2_mul1
  right_inv := mul1_mul2
  continuous_toFun := mul1_cont
  continuous_invFun := mul2_cont

lemma pr_tau (t : Tri f) : (tau f t).pr = t.pr := rfl
lemma rt_tau (t : Tri f) : (tau f t).rt = om3 * t.rt := rfl

lemma tau_cube (t : Tri f) : tau f (tau f (tau f t)) = t := ext' rfl (by
  change om3 * (om3 * (om3 * t.rt)) = t.rt
  linear_combination t.rt * om3_cube)

lemma tau_ne {t : Tri f} (h : f t.pr ≠ 0) : tau f t ≠ t := fun e => by
  have h1 : t.rt ≠ 0 := fun h0 => h (by rw [← rt_cube t, h0]; norm_num)
  have h2 : om3 * t.rt = 1 * t.rt := by rw [one_mul]; exact congrArg rt e
  exact om3_ne_one (mul_right_cancel₀ h1 h2)

lemma fibre (t t' : Tri f) : t.pr = t'.pr ↔ t' = t ∨ t' = tau f t ∨ t' = tau f (tau f t) := by
  constructor
  · intro h
    have h1 : t'.rt ^ 3 = t.rt ^ 3 := by rw [rt_cube, rt_cube, h]
    rcases cube_eq h1 with h2 | h2 | h2
    · exact Or.inl (ext' h.symm h2)
    · exact Or.inr (Or.inl (ext' h.symm h2))
    · refine Or.inr (Or.inr (ext' h.symm ?_))
      rw [h2, rt_tau, rt_tau]; ring
  · rintro (rfl | rfl | rfl) <;> rfl

lemma eq_of_zero {t t' : Tri f} (h : t.pr = t'.pr) (h0 : f t.pr = 0) : t = t' := by
  have h1 : ∀ u : Tri f, f u.pr = 0 → u.rt = 0 := fun u hu => by
    have := u.rt_cube; rw [hu] at this; exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 this
  exact ext' h (by rw [h1 t h0, h1 t' (h ▸ h0)])

/-- roots of near numbers are near -/
lemma root_near (z : ℂ) {O : Set ℂ} (hO : O ∈ 𝓝 z) : ∀ᶠ w in 𝓝 (z ^ 3), ∃ z' ∈ O, z' ^ 3 = w := by
  have h1 : ∀ᶠ ζ in 𝓝 (1 : ℂ), ζ ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  rcases eq_or_ne z 0 with rfl | hz
  · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO
    rw [zero_pow (by norm_num)]
    filter_upwards [ball_mem_nhds (0 : ℂ) (pow_pos hε 3)] with w hw
    obtain ⟨z', hz'⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 3) (by norm_num)
    refine ⟨z', hb (mem_ball_zero_iff.2 ?_), hz'⟩
    rw [mem_ball_zero_iff, ← hz', norm_pow] at hw
    exact lt_of_pow_lt_pow_left₀ 3 hε.le hw
  · obtain ⟨r, hr, hr2⟩ := exists_cbrt (f := fun w : ℂ => w) (x := z ^ 3) (z := z)
      (Eventually.of_forall fun _ => continuousAt_id) rfl (pow_ne_zero 3 hz)
    have h2 := hr2.self_of_nhds.1
    rw [ContinuousAt, hr] at h2
    filter_upwards [h2.eventually hO, hr2] with w a b using ⟨r w, a, b.2.1⟩

/-- the projection is open -/
theorem isOpenMap_pr (hf : Continuous f) : IsOpenMap (pr : Tri f → S) := by
  rw [isOpenMap_iff_nhds_le]
  intro t V hV
  have hV : pr ⁻¹' V ∈ 𝓝 t := hV
  have h : Topology.IsInducing (fun t : Tri f => (t.pr, t.rt)) := ⟨rfl⟩
  rw [h.nhds_eq_comap, mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 hW
  have h1 := (hf.tendsto t.pr).eventually (t.rt_cube ▸ root_near t.rt hO₂)
  filter_upwards [hO₁, h1] with s hs ⟨z, hz, hzs⟩
  exact hWV (a := mk s z hzs) (hO ⟨hs, hz⟩)

theorem connectedSpace [T2Space S] [CompactSpace S] [ConnectedSpace S] (hf : Continuous f) {p : S}
    (hp : f p = 0) : ConnectedSpace (Tri f) := by
  have := compactSpace hf
  let q : Tri f := mk p 0 (by rw [hp]; norm_num)
  have h1 : PreconnectedSpace (Tri f) := by
    rw [preconnectedSpace_iff_clopen]
    intro U hU
    have key : ∀ V : Set (Tri f), IsClopen V → q ∉ V → V = ∅ := by
      intro V hV hq
      have h2 : IsClopen (pr '' V) := ⟨(hV.1.isCompact.image pr_cont).isClosed,
        isOpenMap_pr hf _ hV.2⟩
      rcases isClopen_iff.1 h2 with h3 | h3
      · exact image_eq_empty.1 h3
      · obtain ⟨t, ht, htp⟩ := (h3 ▸ mem_univ p : p ∈ pr '' V)
        have : t = q := eq_of_zero htp (by rw [htp]; exact hp)
        exact absurd (this ▸ ht) hq
    by_cases hq : q ∈ U
    · right
      rw [← compl_empty_iff]
      exact key _ hU.compl fun h => h hq
    · exact Or.inl (key U hU hq)
  exact { h1 with toNonempty := ⟨q⟩ }

/-! ## Coordinates -/

/-- a coordinate from a parametrization -/
lemma oph_of_param {T : Type} [TopologicalSpace T] [T2Space T] {G : ℂ → T} {r : ℝ}
    (hG : ContinuousOn G (closedBall 0 r)) (hi : InjOn G (closedBall 0 r)) {U : Set T}
    (hU : IsOpen U) (hUG : G '' ball 0 r = U) : ∃ e : OpenPartialHomeomorph T ℂ, e.source = U ∧
      e.target = ball 0 r ∧ ∀ ζ ∈ ball (0 : ℂ) r, e (G ζ) = ζ := by
  classical
  let K : Set ℂ := closedBall 0 r
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hbij : BijOn G K (G '' K) := hi.bijOn_image
  let E : K ≃ (G '' K : Set T) := hbij.equiv
  have hEc : Continuous E := (hG.restrict).subtype_mk _
  let E' : K ≃ₜ (G '' K : Set T) := hEc.homeoOfEquivCompactToT2 (f := E)
  have hUK : U ⊆ G '' K := hUG ▸ image_mono ball_subset_closedBall
  let g : T → ℂ := fun t => if h : t ∈ G '' K then (E'.symm ⟨t, h⟩ : ℂ) else 0
  have hg : ∀ ζ ∈ K, g (G ζ) = ζ := fun ζ hζ => by
    have h1 : G ζ ∈ G '' K := ⟨ζ, hζ, rfl⟩
    have h2 : E' ⟨ζ, hζ⟩ = ⟨G ζ, h1⟩ := rfl
    simp only [g, h1, ↓reduceDIte, ← h2, Homeomorph.symm_apply_apply]
  have hgc : ContinuousOn g (G '' K) := by
    rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtypeVal.comp E'.symm.continuous).congr fun t => ?_
    simp only [restrict_apply, g, t.2, ↓reduceDIte, Function.comp_apply]
  have hsub : ball (0 : ℂ) r ⊆ K := ball_subset_closedBall
  refine ⟨{ toFun := g, invFun := G, source := U, target := ball 0 r
            map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_
            open_source := hU, open_target := isOpen_ball
            continuousOn_toFun := hgc.mono hUK
            continuousOn_invFun := hG.mono hsub }, rfl, rfl, fun ζ hζ => hg ζ (hsub hζ)⟩
  · rw [← hUG]; rintro _ ⟨ζ, hζ, rfl⟩; rw [hg ζ (hsub hζ)]; exact hζ
  · intro ζ hζ; rw [← hUG]; exact ⟨ζ, hζ, rfl⟩
  · rw [← hUG]; rintro _ ⟨ζ, hζ, rfl⟩; rw [hg ζ (hsub hζ)]
  · intro ζ hζ; exact hg ζ (hsub hζ)

variable [T2Space S]

/-- **a coordinate over a regular point** -/
theorem exists_chart_reg (hf : Continuous f) (t : Tri f) (h0 : f t.pr ≠ 0)
    (e : OpenPartialHomeomorph S ℂ) (he : t.pr ∈ e.source) (he0 : e t.pr = 0) :
    ∃ χ : OpenPartialHomeomorph (Tri f) ℂ, t ∈ χ.source ∧ χ t = 0 ∧
      ∀ u ∈ χ.source, u.pr ∈ e.source ∧ χ u ^ 1 = e u.pr := by
  classical
  obtain ⟨r, hr0, hr⟩ := exists_cbrt (x := t.pr) (Eventually.of_forall fun y => hf.continuousAt)
    t.rt_cube h0
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source he
  have hs : Tendsto e.symm (𝓝 0) (𝓝 t.pr) := by
    have := (e.continuousAt_symm h0t).tendsto
    rwa [← he0, e.left_inv he, he0] at this
  obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e.open_target.eventually_mem h0t).and (hs.eventually hr))
  let G : ℂ → Tri f := fun ζ => if h : r (e.symm ζ) ^ 3 = f (e.symm ζ) then
    mk (e.symm ζ) (r (e.symm ζ)) h else t
  have hG : ∀ ζ ∈ closedBall (0 : ℂ) ρ, (G ζ).pr = e.symm ζ ∧ (G ζ).rt = r (e.symm ζ) :=
    fun ζ hζ => by
      have : G ζ = mk _ _ (hb hζ).2.2.1 := dif_pos (hb hζ).2.2.1
      rw [this]; exact ⟨rfl, rfl⟩
  have hGc : ContinuousOn G (closedBall 0 ρ) := by
    have h1 : ContinuousOn (fun ζ => e.symm ζ) (closedBall 0 ρ) := fun ζ hζ =>
      (e.continuousAt_symm (hb hζ).1).continuousWithinAt
    have h2 : ContinuousOn (fun ζ => r (e.symm ζ)) (closedBall 0 ρ) := fun ζ hζ =>
      (ContinuousAt.comp (g := r) (hb hζ).2.1 (e.continuousAt_symm (hb hζ).1)).continuousWithinAt
    exact continuousOn_mk (h1.congr fun ζ hζ => (hG ζ hζ).1) (h2.congr fun ζ hζ => (hG ζ hζ).2)
  have hGi : InjOn G (closedBall 0 ρ) := fun ζ hζ ζ' hζ' h => by
    have h1 := congrArg pr h
    rw [(hG ζ hζ).1, (hG ζ' hζ').1] at h1
    exact e.symm.injOn (hb hζ).1 (hb hζ').1 h1
  let O : Set S := e.source ∩ e ⁻¹' ball 0 ρ
  have hO : IsOpen O := e.isOpen_inter_preimage isOpen_ball
  have hOr : ∀ s ∈ O, ContinuousAt r s ∧ r s ^ 3 = f s ∧ r s ≠ 0 := fun s hs => by
    have := (hb (ball_subset_closedBall hs.2)).2
    rwa [e.left_inv hs.1] at this
  let U : Set (Tri f) := {u | u.pr ∈ O ∧ u.rt ≠ om3 * r u.pr ∧ u.rt ≠ om3 ^ 2 * r u.pr}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun u ⟨h1, h2, h3⟩ => by
    have hc : ContinuousAt (fun u : Tri f => r u.pr) u :=
      ContinuousAt.comp (g := r) (hOr _ h1).1 pr_cont.continuousAt
    filter_upwards [(hO.preimage pr_cont).mem_nhds h1,
      (rt_cont.continuousAt.sub (hc.const_mul om3)).eventually_ne (sub_ne_zero.2 h2),
      (rt_cont.continuousAt.sub (hc.const_mul (om3 ^ 2))).eventually_ne (sub_ne_zero.2 h3)]
      with w a b d using ⟨a, sub_ne_zero.1 b, sub_ne_zero.1 d⟩
  have hmemU : ∀ {u : Tri f}, u.pr ∈ O → u.rt = r u.pr → u ∈ U := fun {u} h1 h2 => by
    have h3 := (hOr _ h1).2.2
    refine ⟨h1, fun h => om3_ne_one ?_, fun h => om3_sq_ne_one ?_⟩
    · exact mul_right_cancel₀ h3 (by rw [← h, h2, one_mul])
    · exact mul_right_cancel₀ h3 (by rw [← h, h2, one_mul])
  have hUG : G '' ball 0 ρ = U := by
    ext u
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨h1, h2⟩ := hG ζ (ball_subset_closedBall hζ)
      have h3 := (hb (ball_subset_closedBall hζ)).1
      refine hmemU ?_ (by rw [h1, h2])
      rw [h1]
      exact ⟨e.map_target h3, by rw [mem_preimage, e.right_inv h3]; exact hζ⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := hG (e u.pr) (ball_subset_closedBall h1.2)
      rw [e.left_inv h1.1] at h4 h5
      refine ⟨e u.pr, h1.2, ext' h4 (h5.trans ?_)⟩
      rcases cube_eq (u.rt_cube.trans (hOr _ h1).2.1.symm) with h6 | h6 | h6
      · exact h6.symm
      · exact absurd h6 h2
      · exact absurd h6 h3
  obtain ⟨χ, hχs, -, hχ⟩ := oph_of_param hGc hGi hU hUG
  have hval : ∀ u ∈ U, χ u = e u.pr := fun u hu => by
    obtain ⟨ζ, hζ, rfl⟩ := (hUG ▸ hu : u ∈ G '' ball 0 ρ)
    rw [hχ ζ hζ, (hG ζ (ball_subset_closedBall hζ)).1,
      e.right_inv (hb (ball_subset_closedBall hζ)).1]
  have htU : t ∈ U := hmemU ⟨he, by rw [mem_preimage, he0]; exact mem_ball_self hρ⟩ hr0.symm
  refine ⟨χ, hχs ▸ htU, by rw [hval t htU, he0], fun u hu => ?_⟩
  rw [hχs] at hu
  exact ⟨hu.1.1, by rw [pow_one, hval u hu]⟩

/-- **a coordinate over a zero of `f`**: its cube is the coordinate below -/
theorem exists_chart_mark (hf : Continuous f) (t : Tri f) (h0 : f t.pr = 0)
    (e : OpenPartialHomeomorph S ℂ) (he : t.pr ∈ e.source) (he0 : e t.pr = 0) {k : ℕ}
    (hk : k = 1 ∨ k = 2) {u : S → ℂ} (hu : ∀ᶠ y in 𝓝[≠] t.pr, ContinuousAt u y ∧ u y ≠ 0 ∧
      f y = e y ^ k * u y ^ 3) :
    ∃ χ : OpenPartialHomeomorph (Tri f) ℂ, t ∈ χ.source ∧ χ t = 0 ∧
      ∀ u ∈ χ.source, u.pr ∈ e.source ∧ χ u ^ 3 = e u.pr := by
  classical
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source he
  have hs : Tendsto e.symm (𝓝 0) (𝓝 t.pr) := by
    have := (e.continuousAt_symm h0t).tendsto
    rwa [← he0, e.left_inv he, he0] at this
  have hs0 : e.symm 0 = t.pr := by rw [← he0, e.left_inv he]
  obtain ⟨ρ', hρ', hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e.open_target.eventually_mem h0t).and (hs.eventually (eventually_nhdsWithin_iff.1 hu)))
  set ρ := min ρ' 1 with hρd
  have hρ : 0 < ρ := lt_min hρ' one_pos
  have hcub : ∀ ζ ∈ closedBall (0 : ℂ) ρ, ζ ^ 3 ∈ closedBall (0 : ℂ) ρ' := fun ζ hζ => by
    rw [mem_closedBall_zero_iff] at hζ ⊢
    rw [norm_pow]
    have h1 := hζ.trans (min_le_right _ _)
    have h2 := hζ.trans (min_le_left _ _)
    have h3 : ‖ζ‖ ^ 3 ≤ ‖ζ‖ := by
      have := pow_le_pow_of_le_one (norm_nonneg ζ) h1 (show 1 ≤ 3 by norm_num)
      rwa [pow_one] at this
    exact h3.trans h2
  have hb : ∀ ζ ∈ closedBall (0 : ℂ) ρ, ζ ^ 3 ∈ e.target := fun ζ hζ => (hb' (hcub ζ hζ)).1
  have hbu : ∀ ζ ∈ closedBall (0 : ℂ) ρ, ζ ≠ 0 → ContinuousAt u (e.symm (ζ ^ 3)) ∧
      u (e.symm (ζ ^ 3)) ≠ 0 ∧ f (e.symm (ζ ^ 3)) = (ζ ^ 3) ^ k * u (e.symm (ζ ^ 3)) ^ 3 :=
    fun ζ hζ hne => by
      have h1 : e.symm (ζ ^ 3) ≠ t.pr := fun h => by
        have h2 : ζ ^ 3 = 0 := by rw [← e.right_inv (hb ζ hζ), h, he0]
        exact hne ((pow_eq_zero_iff (by norm_num)).1 h2)
      have h2 := (hb' (hcub ζ hζ)).2 h1
      rwa [e.right_inv (hb ζ hζ)] at h2
  let z : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else ζ ^ k * u (e.symm (ζ ^ 3))
  have hz : ∀ ζ ∈ closedBall (0 : ℂ) ρ, z ζ ^ 3 = f (e.symm (ζ ^ 3)) := fun ζ hζ => by
    by_cases h : ζ = 0
    · simp only [z, h, ↓reduceIte]
      rw [show ((0 : ℂ) ^ 3) = 0 by norm_num, hs0, h0]
    · simp only [z, h, ↓reduceIte]
      rw [(hbu ζ hζ h).2.2]; ring
  let G : ℂ → Tri f := fun ζ => if h : z ζ ^ 3 = f (e.symm (ζ ^ 3)) then
    mk (e.symm (ζ ^ 3)) (z ζ) h else t
  have hG : ∀ ζ ∈ closedBall (0 : ℂ) ρ, (G ζ).pr = e.symm (ζ ^ 3) ∧ (G ζ).rt = z ζ :=
    fun ζ hζ => by
      have : G ζ = mk _ _ (hz ζ hζ) := dif_pos (hz ζ hζ)
      rw [this]; exact ⟨rfl, rfl⟩
  have hsc : ContinuousOn (fun ζ : ℂ => e.symm (ζ ^ 3)) (closedBall 0 ρ) :=
    e.continuousOn_symm.comp (by fun_prop) hb
  have hzc : ContinuousOn z (closedBall 0 ρ) := fun ζ hζ => by
    by_cases h : ζ = 0
    · subst h
      have h1 : z 0 = 0 := by simp [z]
      rw [ContinuousWithinAt, h1]
      refine Sat13.tendsto_zero_of_pow (N := 2) ?_
      have h2 := (hf.comp_continuousOn hsc) 0 hζ
      rw [ContinuousWithinAt] at h2
      simp only [Function.comp_apply] at h2
      rw [show ((0 : ℂ) ^ 3) = 0 by norm_num, hs0, h0] at h2
      exact h2.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ζ hζ using (hz ζ hζ).symm)
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun ζ : ℂ => ζ ^ k * u (e.symm (ζ ^ 3))) ζ :=
        (continuousAt_id.pow k).mul (ContinuousAt.comp (g := u) (f := fun ζ : ℂ => e.symm (ζ ^ 3))
          (hbu ζ hζ h).1 (ContinuousAt.comp (g := e.symm) (f := fun ζ : ℂ => ζ ^ 3)
            (e.continuousAt_symm (hb ζ hζ)) (by fun_prop)))
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h] with w hw
      simp only [z, show w ≠ 0 from hw, ↓reduceIte]
  have hGc : ContinuousOn G (closedBall 0 ρ) :=
    continuousOn_mk (hsc.congr fun ζ hζ => (hG ζ hζ).1) (hzc.congr fun ζ hζ => (hG ζ hζ).2)
  have hGi : InjOn G (closedBall 0 ρ) := fun ζ hζ ζ' hζ' h => by
    have h1 := congrArg pr h
    rw [(hG ζ hζ).1, (hG ζ' hζ').1] at h1
    have h2 : ζ ^ 3 = ζ' ^ 3 := e.symm.injOn (hb ζ hζ) (hb ζ' hζ') h1
    have h3 := congrArg rt h
    rw [(hG ζ hζ).2, (hG ζ' hζ').2] at h3
    by_cases hne : ζ = 0
    · rw [hne] at h2 ⊢
      have h4 : ζ' ^ 3 = 0 := by rw [← h2]; norm_num
      exact ((pow_eq_zero_iff (by norm_num)).1 h4).symm
    have hne' : ζ' ≠ 0 := fun h4 => hne (by
      rw [h4] at h2
      exact (pow_eq_zero_iff (n := 3) (by norm_num)).1 (by rw [h2]; norm_num))
    simp only [z, hne, hne', ↓reduceIte, h1] at h3
    have h5 : ζ ^ k = ζ' ^ k := mul_right_cancel₀ (hbu ζ' hζ' hne').2.1 h3
    rcases hk with rfl | rfl
    · simpa using h5
    · have h6 : ζ * ζ' ^ 2 = ζ' * ζ' ^ 2 := by rw [← h5]; linear_combination h2 + ζ' * (- h5) 
      exact mul_right_cancel₀ (pow_ne_zero 2 hne') h6
  let U : Set (Tri f) := pr ⁻¹' (e.source ∩ e ⁻¹' ball 0 (ρ ^ 3))
  have hU : IsOpen U := (e.isOpen_inter_preimage isOpen_ball).preimage pr_cont
  have hUG : G '' ball 0 ρ = U := by
    ext w
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      have hζ' := ball_subset_closedBall hζ
      change (G ζ).pr ∈ e.source ∩ e ⁻¹' ball 0 (ρ ^ 3)
      rw [(hG ζ hζ').1]
      refine ⟨e.map_target (hb ζ hζ'), ?_⟩
      rw [mem_preimage, e.right_inv (hb ζ hζ'), mem_ball_zero_iff, norm_pow]
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hζ) (norm_nonneg _) (by norm_num)
    · intro hw
      have hw1 : w.pr ∈ e.source := hw.1
      have hw2 : ‖e w.pr‖ < ρ ^ 3 := mem_ball_zero_iff.1 hw.2
      obtain ⟨ζ₀, hζ₀⟩ := IsAlgClosed.exists_pow_nat_eq (e w.pr) (n := 3) (by norm_num)
      have hn : ‖ζ₀‖ < ρ := by
        rw [← hζ₀, norm_pow] at hw2
        exact lt_of_pow_lt_pow_left₀ 3 hρ.le hw2
      by_cases h : ζ₀ = 0
      · have h1 : w.pr = t.pr := e.injOn hw1 he (by rw [← hζ₀, h, he0]; norm_num)
        refine ⟨0, mem_ball_self hρ, eq_of_zero ?_ ?_⟩
        · rw [(hG 0 (mem_closedBall_self hρ.le)).1, h1, ← hs0]; norm_num
        · rw [(hG 0 (mem_closedBall_self hρ.le)).1, show ((0 : ℂ) ^ 3) = 0 by norm_num, hs0, h0]
      · -- the three roots
        have key : ∀ l : ℕ, ‖om3 ^ l * ζ₀‖ < ρ ∧ (om3 ^ l * ζ₀) ^ 3 = ζ₀ ^ 3 ∧
            om3 ^ l * ζ₀ ≠ 0 := fun l => by
          have h1 : ‖om3‖ = 1 := om3_prim.norm'_eq_one (by norm_num)
          refine ⟨by rw [norm_mul, norm_pow, h1, one_pow, one_mul]; exact hn, ?_,
            mul_ne_zero (pow_ne_zero _ om3_ne) h⟩
          rw [mul_pow, ← pow_mul, mul_comm l 3, pow_mul, om3_cube, one_pow, one_mul]
        have hsy : e.symm (ζ₀ ^ 3) = w.pr := by rw [hζ₀, e.left_inv hw1]
        have hfin : ∀ l : ℕ, w.rt = (om3 ^ l * ζ₀) ^ k * u w.pr → w ∈ G '' ball 0 ρ := by
          intro l hl
          obtain ⟨a1, a2, a3⟩ := key l
          have a4 : om3 ^ l * ζ₀ ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 a1
          refine ⟨_, a4, ext' ?_ ?_⟩
          · rw [(hG _ (ball_subset_closedBall a4)).1, a2, hsy]
          · rw [(hG _ (ball_subset_closedBall a4)).2, hl]
            simp only [z, a3, ↓reduceIte, a2, hsy]
        have hζm : ζ₀ ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.2 hn.le
        have h2 := (hbu ζ₀ hζm h).2.2
        rw [hsy] at h2
        have h3 : w.rt ^ 3 = (ζ₀ ^ k * u w.pr) ^ 3 := by rw [w.rt_cube, h2]; ring
        rcases cube_eq h3 with h4 | h4 | h4
        · exact hfin 0 (by rw [h4]; simp)
        · rcases hk with rfl | rfl
          · exact hfin 1 (by rw [h4]; ring)
          · refine hfin 2 (by rw [h4]; linear_combination (- om3 * ζ₀ ^ 2 * u w.pr) * om3_cube)
        · rcases hk with rfl | rfl
          · exact hfin 2 (by rw [h4]; ring)
          · exact hfin 1 (by rw [h4]; ring)
  obtain ⟨χ, hχs, -, hχ⟩ := oph_of_param hGc hGi hU hUG
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ.le
  have ht0 : G 0 = t := by
    have h1 : (G 0).pr = t.pr := by
      rw [(hG 0 h00).1, show ((0 : ℂ) ^ 3) = 0 by norm_num, hs0]
    exact eq_of_zero h1 (by rw [h1]; exact h0)
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  refine ⟨χ, ?_, ?_, fun w hw => ?_⟩
  · rw [hχs, ← hUG, ← ht0]; exact ⟨0, h0b, rfl⟩
  · rw [← ht0, hχ 0 h0b]
  · rw [hχs] at hw
    refine ⟨hw.1, ?_⟩
    obtain ⟨ζ, hζ, rfl⟩ := (hUG ▸ hw : w ∈ G '' ball 0 ρ)
    rw [hχ ζ hζ, (hG ζ (ball_subset_closedBall hζ)).1,
      e.right_inv (hb ζ (ball_subset_closedBall hζ))]

end Tri

end Sec13
end RationalBilliards
