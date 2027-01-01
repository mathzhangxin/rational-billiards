/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.NearbySurfaces

/-!
# Section 13: closed forms and cyclic triple covers

"In the fixed locus the invariant part of relative cohomology is identified with the downstairs
cohomology relative to the entire obstacle set … use invariant cochains over the reals … Include the
constant factor `√3` in the inverse of pullback" (tex 5177–5183).

* `up π φ = π^* φ / √3`; `IsTripleCover.add`: if `a'` covers `b` then `a' + up π φ` covers `b + φ`,
  with the same projection and the same deck group;
* `descend`: a closed form that is invariant under the deck group and vanishes near the marked
  points is `up π φ`;
* `avg`: the average over the deck group.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

section Pul

variable {R S T : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [TopologicalSpace S]
  [ChartedSpace ℂ S] [TopologicalSpace T] [ChartedSpace ℂ T]

lemma pul_pul {f : R → S} {g : S → T} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f)
    (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g) (η : FF T) :
    pul f (pul g η) = pul (fun x => g (f x)) η := funext fun x => by
  have h := ((HD.of_contMDiffAt (hg (f x))).comp (HD.of_contMDiffAt (hf x))).dm_eq
  change ((η (g (f x))).comp (dm g (f x))).comp (dm f x) = (η (g (f x))).comp (dm _ x)
  rw [h, ContinuousLinearMap.comp_assoc]

lemma pul_id (η : FF S) : pul (fun x => x) η = η := funext fun x => by
  change (η x).comp (dm (fun x : S => x) x) = η x
  rw [(HD.id x).dm_eq, ContinuousLinearMap.comp_id]

lemma pul_smul (f : R → S) (c : ℂ) (η : FF S) : pul f (c • η) = c • pul f η := rfl

end Pul

/-- (D) `η` is at most `c` times the form of `a` -/
def Bdd {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
    {p₀ : Fin m → S₀} {κ : Fin m → ℕ} (a : TranslationStructure S₀ p₀ κ) (c : ℝ) (η : FF S₀) :
    Prop := ∀ x v, ‖η x v‖ ≤ c * ‖cv a x v‖

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' : TranslationStructure T₀ q₀ (upOrder κ)} {α : TranslationStructure S₀ p₀ κ}
  {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}

/-- (D) the pull-back divided by `√3` -/
noncomputable def up (π : T₀ → S₀) (φ : FF S₀) : FF T₀ := ((√3 : ℝ) : ℂ)⁻¹ • pul π φ

lemma csmul_zero (c : ℂ) : c • (0 : ℂ →L[ℝ] ℂ) = 0 := by
  ext v; exact mul_zero c

lemma sqrt3_ne : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)

namespace IsTripleCover

lemma c1 (h : IsTripleCover α' α π τ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 π := h.isScale.contMDiff.1

lemma cv_eq (h : IsTripleCover α' α π τ) (x : T₀) (v : ℂ) :
    cv α (π x) (dm π x v) = ((√3 : ℝ) : ℂ) * cv α' x v := h.isScale.contMDiff.2 x v

lemma up_cv (h : IsTripleCover α' α π τ) : up π (cv α) = cv α' := by
  funext x; ext v
  change ((√3 : ℝ) : ℂ)⁻¹ * cv α (π x) (dm π x v) = _
  rw [h.cv_eq, inv_mul_cancel_left₀ sqrt3_ne]

lemma tau_c1 (h : IsTripleCover α' α π τ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 τ := (aff_c1 h.deck.aut).1

lemma pul_tau (h : IsTripleCover α' α π τ) (φ : FF S₀) : pul τ (up π φ) = up π φ := by
  rw [up, pul_smul, pul_pul h.tau_c1 h.c1]
  congr 2
  exact funext h.map_deck

lemma up_mem (h : IsTripleCover α' α π τ) {φ : FF S₀} (hφ : φ ∈ VF p₀) : up π φ ∈ VF q₀ := by
  refine Submodule.smul_mem _ _ ⟨hφ.1.pul h.c1, fun i => ?_⟩
  have h1 : Tendsto π (𝓝 (q₀ i)) (𝓝 (p₀ i)) := by
    have := h.continuous.tendsto (q₀ i)
    rwa [h.map_marked] at this
  filter_upwards [h1.eventually (hφ.2 i)] with y hy
  rw [pul, hy, ContinuousLinearMap.zero_comp]

lemma up_bdd (h : IsTripleCover α' α π τ) {c : ℝ} {φ : FF S₀} (hφ : Bdd α c φ) :
    Bdd α' c (up π φ) := fun x v => by
  change ‖((√3 : ℝ) : ℂ)⁻¹ * φ (π x) (dm π x v)‖ ≤ _
  have h1 := hφ (π x) (dm π x v)
  rw [h.cv_eq, norm_mul] at h1
  have h3 : 0 < ‖((√3 : ℝ) : ℂ)‖ := norm_pos_iff.2 sqrt3_ne
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ h3]
  linarith

lemma fP_up (h : IsTripleCover α' α π τ) (φ : FF S₀) {δ : ℝ → T₀}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) :
    fP (up π φ) δ = ((√3 : ℝ) : ℂ)⁻¹ * fP φ (fun t => π (δ t)) := by
  rw [up, fP_smul, fP_pul h.c1 hδ]

lemma adm (h : IsTripleCover α' α π τ) {δ : ℝ → T₀} (hδ : Adm q₀ δ) :
    Adm p₀ (fun t => π (δ t)) := by
  obtain ⟨hs, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
  exact ⟨h.c1.comp hs, ⟨i, by simp only [← hi, h.map_marked]⟩, ⟨j, by simp only [← hj,
      h.map_marked]⟩⟩

/-- **if `α'` covers `α` then `α' + π^* φ / √3` covers `α + φ`** -/
theorem add (h : IsTripleCover α' α π τ) {φ : FF S₀} {α₁' : TranslationStructure T₀ q₀ (upOrder κ)}
    {α₁ : TranslationStructure S₀ p₀ κ} (e' : cv α₁' = cv α' + up π φ) (e : cv α₁ = cv α + φ) :
    IsTripleCover α₁' α₁ π τ := by
  have e2 : cv α₁' = up π (cv α₁) := by
    rw [e', e, ← h.up_cv]
    exact (smul_add _ _ _).symm
  refine { h with
    deck := ⟨aff_of_pul h.tau_c1 (aff_c1 (aff_symm h.deck.aut)).1 h.deck.aut.map_marked ?_,
      h.deck.cube, h.deck.ne⟩
    form := fun x _ v => ?_ }
  · rw [e2, h.pul_tau]
  · have h1 : cv α₁' x v = ((√3 : ℝ) : ℂ)⁻¹ * cv α₁ (π x) (dm π x v) :=
      congrArg (fun η : FF T₀ => η x v) e2
    have h2 : α₁.complexCovector (π x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π x v) =
        ((√3 : ℝ) : ℂ) * α₁'.complexCovector x v := by
      change cv α₁ (π x) (dm π x v) = _ * cv α₁' x v
      rw [h1, mul_inv_cancel_left₀ sqrt3_ne]
    funext i
    fin_cases i
    · exact (congrArg Complex.re h2).trans (Complex.re_ofReal_mul _ _)
    · exact (congrArg Complex.im h2).trans (Complex.im_ofReal_mul _ _)

lemma dm_inj (h : IsTripleCover α' α π τ) {x : T₀} (hx : x ∉ range q₀) {v : ℂ}
    (hv : dm π x v = 0) : v = 0 := by
  have h1 := h.cv_eq x v
  rw [hv, map_zero] at h1
  exact cv_inj α' hx ((mul_eq_zero.1 h1.symm).resolve_left sqrt3_ne)

lemma dm_surj (h : IsTripleCover α' α π τ) {x : T₀} (hx : x ∉ range q₀) (w : ℂ) :
    ∃ v, dm π x v = w :=
  LinearMap.surjective_of_injective (f := (dm π x : ℂ →ₗ[ℝ] ℂ))
    ((injective_iff_map_eq_zero _).2 fun _ hv => h.dm_inj hx hv) w

/-- **a local section** of the projection at a regular point -/
lemma exists_section (h : IsTripleCover α' α π τ) {x : T₀} (hx : x ∉ range q₀) :
    ∃ σ : S₀ → T₀, σ (π x) = x ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 σ (π x) ∧
      ∀ᶠ y in 𝓝 (π x), π (σ y) = y := by
  obtain ⟨f, hf, hfd⟩ := isCl_cv α (π x)
  obtain ⟨e, he, he0, hed, hec, hes⟩ :=
      exists_flat_chart hf hfd fun v hv => cv_inj α (h.notMem hx) hv
  have hπ : Tendsto π (𝓝 x) (𝓝 (π x)) := h.continuous.tendsto x
  obtain ⟨e', he', he0', hed', hec', hes'⟩ := exists_flat_chart (x := x)
    (f := fun y => e (π y)) (ω := pul π (cv α)) (hec.comp x (h.c1 x)) (by
      filter_upwards [hπ.eventually (e.open_source.mem_nhds he)] with y hy
      exact (hed _ hy).comp (HD.of_contMDiffAt (h.c1 y))) fun v hv => by
      refine h.dm_inj hx (cv_inj α (h.notMem hx) hv)
  have hevc : ∀ᶠ y in 𝓝 x, e' y = e (π y) := by
    have h1 := const_of_hd (f := e') (g := fun y => e (π y)) (η := pul π (cv α)) (x := x)
      (by filter_upwards [e'.open_source.mem_nhds he'] with y hy using hed' y hy) (by
        filter_upwards [hπ.eventually (e.open_source.mem_nhds he)] with y hy
        exact (hed _ hy).comp (HD.of_contMDiffAt (h.c1 y)))
    filter_upwards [h1] with y hy
    rw [he0', he0, sub_self] at hy
    exact sub_eq_zero.1 hy
  have hx0 : e'.symm 0 = x := by rw [← he0', e'.left_inv he']
  have h0t : (0 : ℂ) ∈ e'.target := by rw [← he0']; exact e'.map_source he'
  have hσc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => e'.symm (e y)) (π x) :=
    ContMDiffAt.comp (g := e'.symm) (π x) (by rw [he0]; exact hes') hec
  have hσ0 : e'.symm (e (π x)) = x := by rw [he0, hx0]
  refine ⟨fun y => e'.symm (e y), hσ0, hσc, ?_⟩
  have h2 : Tendsto (fun y => e'.symm (e y)) (𝓝 (π x)) (𝓝 x) := by
    have := hσc.continuousAt.tendsto; rwa [hσ0] at this
  have h3 : Tendsto e (𝓝 (π x)) (𝓝 0) := by
    have := (e.continuousAt he).tendsto; rwa [he0] at this
  filter_upwards [h2.eventually hevc, h3.eventually (e'.open_target.mem_nhds h0t),
    e.open_source.mem_nhds he, h2.eventually (hπ.eventually (e.open_source.mem_nhds he))]
    with y a1 a2 a3 a4
  rw [e'.right_inv a2] at a1
  exact e.injOn a4 a3 a1.symm

/-- **invariant forms descend** -/
theorem descend (h : IsTripleCover α' α π τ) {ζ : FF T₀} (hζ : ζ ∈ VF q₀)
    (hinv : pul τ ζ = ζ) : ∃ φ ∈ VF p₀, up π φ = ζ := by
  classical
  have hinv2 : ∀ x, (ζ (τ x)).comp (dm τ x) = ζ x := fun x => congrFun hinv x
  have hdπ : ∀ x, (dm π (τ x)).comp (dm τ x) = dm π x := fun x => by
    have := ((HD.of_contMDiffAt (h.c1 (τ x))).comp (HD.of_contMDiffAt (h.tau_c1 x))).dm_eq
    rw [← this]; congr 1; exact funext h.map_deck
  -- the condition on the form below
  let P : S₀ → (ℂ →L[ℝ] ℂ) → Prop := fun s L => ∀ x, π x = s →
    L.comp (dm π x) = ((√3 : ℝ) : ℂ) • ζ x
  have hstep : ∀ x (L : ℂ →L[ℝ] ℂ), L.comp (dm π x) = ((√3 : ℝ) : ℂ) • ζ x →
      L.comp (dm π (τ x)) = ((√3 : ℝ) : ℂ) • ζ (τ x) := fun x L hL => by
    ext w
    -- surjectivity of the derivative of the deck transformation
    obtain ⟨v, hv⟩ : ∃ v, dm τ x v = w := by
      refine LinearMap.surjective_of_injective (f := (dm τ x : ℂ →ₗ[ℝ] ℂ))
        ((injective_iff_map_eq_zero _).2 fun v hv => ?_) w
      have h2 := dm_symm h.tau_c1 (aff_c1 (aff_symm h.deck.aut)).1 x v
      rw [show dm τ x v = 0 from hv, map_zero] at h2
      exact h2.symm
    have h3 := congrArg (fun M : ℂ →L[ℝ] ℂ => M v) hL
    have h4 := congrArg (fun M : ℂ →L[ℝ] ℂ => M v) (hdπ x)
    have h5 := congrArg (fun M : ℂ →L[ℝ] ℂ => M v) (hinv2 x)
    simp only [ContinuousLinearMap.comp_apply] at h3 h4 h5 ⊢
    rw [← hv, h4, h3]
    change ((√3 : ℝ) : ℂ) * ζ x v = ((√3 : ℝ) : ℂ) * ζ (τ x) (dm τ x v)
    rw [h5]
  have hP : ∀ x L, L.comp (dm π x) = ((√3 : ℝ) : ℂ) • ζ x → P (π x) L := by
    intro x L hL y hy
    rcases (h.fibre x y).1 hy.symm with rfl | rfl | rfl
    · exact hL
    · exact hstep x L hL
    · exact hstep _ L (hstep x L hL)
  -- the local form
  have hloc : ∀ x, x ∉ range q₀ → ∃ f : S₀ → ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (π x) ∧
      ∀ᶠ y in 𝓝 (π x), ∃ L, HD f L y ∧ P y L := by
    intro x hx
    obtain ⟨σ, hσ0, hσc, hσ⟩ := h.exists_section hx
    obtain ⟨f, hf, hfd⟩ := hζ.1 x
    have hσt : Tendsto σ (𝓝 (π x)) (𝓝 x) := by
      have := hσc.continuousAt.tendsto; rwa [hσ0] at this
    have := isManifold_one (S₀ := S₀)
    have := isManifold_one (S₀ := T₀)
    have hσn := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hσc
    refine ⟨fun y => ((√3 : ℝ) : ℂ) * f (σ y), ?_, ?_⟩
    · have : ContDiffAt ℝ 1 (fun z : ℂ => ((√3 : ℝ) : ℂ) * z) (f (σ (π x))) := by fun_prop
      exact this.contMDiffAt.comp (π x) (ContMDiffAt.comp (π x) (by rw [hσ0]; exact hf) hσc)
    filter_upwards [hσt.eventually hfd, hσn, hσ.eventually_nhds,
      hσt.eventually ((isOpen_unmarked q₀).mem_nhds hx)] with y a1 a2 a3 a4
    refine ⟨_, (a1.comp (HD.of_contMDiffAt a2)).const_smul _, ?_⟩
    have h1 := (HD.of_contMDiffAt (h.c1 (σ y))).comp (HD.of_contMDiffAt a2)
    have h2 := h1.unique ((HD.id y).congr a3)
    have h3 : ∀ v, dm σ y (dm π (σ y) v) = v := fun v => by
      have h4 : dm π (σ y) (dm σ y (dm π (σ y) v) - v) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg (fun M : ℂ →L[ℝ] ℂ => M (dm π (σ y) v)) h2
      exact sub_eq_zero.1 (h.dm_inj a4 h4)
    have h5 := hP (σ y) (((√3 : ℝ) : ℂ) • (ζ (σ y)).comp (dm σ y)) (by
      ext v
      change ((√3 : ℝ) : ℂ) * ζ (σ y) (dm σ y (dm π (σ y) v)) = ((√3 : ℝ) : ℂ) * ζ (σ y) v
      rw [h3])
    rwa [a3.self_of_nhds] at h5
  have hex : ∀ s, s ∉ range p₀ → ∃ L, P s L := by
    intro s hs
    obtain ⟨x, rfl⟩ := h.surjective s
    have hx : x ∉ range q₀ := by
      rintro ⟨i, rfl⟩; exact hs ⟨i, (h.map_marked i).symm⟩
    obtain ⟨f, -, hf⟩ := hloc x hx
    obtain ⟨L, -, hL⟩ := hf.self_of_nhds
    exact ⟨L, hL⟩
  have huniq : ∀ s, s ∉ range p₀ → ∀ L M, P s L → P s M → L = M := by
    intro s hs L M hL hM
    obtain ⟨x, rfl⟩ := h.surjective s
    have hx : x ∉ range q₀ := by
      rintro ⟨i, rfl⟩; exact hs ⟨i, (h.map_marked i).symm⟩
    ext w
    obtain ⟨v, rfl⟩ := h.dm_surj hx w
    exact congrArg (fun K : ℂ →L[ℝ] ℂ => K v) ((hL x rfl).trans (hM x rfl).symm)
  let φ : FF S₀ := fun s => if hs : s ∉ range p₀ then (hex s hs).choose else 0
  have hφ : ∀ s, s ∉ range p₀ → P s (φ s) := fun s hs => by
    have : φ s = (hex s hs).choose := dif_pos hs
    rw [this]; exact (hex s hs).choose_spec
  -- near the marked points
  have hnear : ∀ i, ∀ᶠ y in 𝓝 (p₀ i), φ y = 0 := by
    intro i
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (hζ.2 i)
    have hcl : IsClosed (π '' Oᶜ) := (hOo.isClosed_compl.isCompact.image h.continuous).isClosed
    have hp : p₀ i ∉ π '' Oᶜ := by
      rintro ⟨x, hx, hxi⟩
      exact hx (h.fibre_marked i hxi ▸ hqO)
    filter_upwards [hcl.isOpen_compl.mem_nhds hp] with y hy
    by_cases hyp : y ∈ range p₀
    · exact dif_neg (not_not.2 hyp)
    obtain ⟨x, rfl⟩ := h.surjective y
    have hxO : x ∈ O := by
      by_contra hxO; exact hy ⟨x, hxO, rfl⟩
    refine huniq _ hyp _ 0 (hφ _ hyp) (hP x 0 ?_)
    rw [hO x hxO, ContinuousLinearMap.zero_comp]
    exact (csmul_zero _).symm
  refine ⟨φ, ⟨fun s => ?_, hnear⟩, funext fun x => ?_⟩
  · by_cases hs : s ∈ range p₀
    · obtain ⟨i, rfl⟩ := hs
      refine ⟨fun _ => 0, contMDiffAt_const, ?_⟩
      filter_upwards [hnear i] with y hy
      rw [hy]; exact HD.const 0 y
    · obtain ⟨x, rfl⟩ := h.surjective s
      have hx : x ∉ range q₀ := by
        rintro ⟨i, rfl⟩; exact hs ⟨i, (h.map_marked i).symm⟩
      obtain ⟨f, hf, hfd⟩ := hloc x hx
      refine ⟨f, hf, ?_⟩
      filter_upwards [hfd, (isOpen_unmarked p₀).mem_nhds hs] with y ⟨L, hL, hPL⟩ hy
      rwa [huniq y hy _ L (hφ y hy) hPL]
  · by_cases hx : x ∈ range q₀
    · obtain ⟨i, rfl⟩ := hx
      rw [(hζ.2 i).self_of_nhds]
      change ((√3 : ℝ) : ℂ)⁻¹ • (φ (π (q₀ i))).comp _ = 0
      rw [h.map_marked, (hnear i).self_of_nhds, ContinuousLinearMap.zero_comp]
      exact csmul_zero _
    · change ((√3 : ℝ) : ℂ)⁻¹ • (φ (π x)).comp (dm π x) = ζ x
      rw [hφ _ (h.notMem hx) x rfl]
      exact inv_smul_smul₀ sqrt3_ne _

/-- a bound of `up π φ` is a bound of `φ` -/
lemma bdd_of_up (h : IsTripleCover α' α π τ) {c : ℝ} (hc : 0 ≤ c) {φ : FF S₀} (hφ : φ ∈ VF p₀)
    (hb : Bdd α' c (up π φ)) : Bdd α c φ := fun s w => by
  by_cases hs : s ∈ range p₀
  · obtain ⟨i, rfl⟩ := hs
    rw [(hφ.2 i).self_of_nhds]
    change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]; positivity
  obtain ⟨x, rfl⟩ := h.surjective s
  have hx : x ∉ range q₀ := by
    rintro ⟨i, rfl⟩; exact hs ⟨i, (h.map_marked i).symm⟩
  obtain ⟨v, rfl⟩ := h.dm_surj hx w
  have h1 : ‖((√3 : ℝ) : ℂ)⁻¹ * φ (π x) (dm π x v)‖ ≤ c * ‖cv α' x v‖ := hb x v
  have h3 : 0 < ‖((√3 : ℝ) : ℂ)‖ := norm_pos_iff.2 sqrt3_ne
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ h3] at h1
  rw [h.cv_eq, norm_mul]
  linarith

end IsTripleCover

/-! ## The average -/

/-- (D) the average over the deck group -/
noncomputable def avg (τ : T₀ → T₀) (ζ : FF T₀) : FF T₀ :=
  (3 : ℂ)⁻¹ • (ζ + pul τ ζ + pul τ (pul τ ζ))

variable {a : TranslationStructure T₀ q₀ (upOrder κ)}

lemma avg_mem (h : IsDeckThree a τ) {ζ : FF T₀} (hζ : ζ ∈ VF q₀) : avg τ ζ ∈ VF q₀ :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ hζ (pul_mem h.aut hζ))
    (pul_mem h.aut (pul_mem h.aut hζ)))

lemma avg_inv (h : IsDeckThree a τ) (ζ : FF T₀) : pul τ (avg τ ζ) = avg τ ζ := by
  have hc := (aff_c1 h.aut).1
  have h3 : pul τ (pul τ (pul τ ζ)) = ζ := by
    rw [pul_pul hc hc, pul_pul (f := fun x => τ (τ x)) (hc.comp hc) hc]
    have : (fun x => τ (τ (τ x))) = fun x => x := funext h.cube
    rw [this, pul_id]
  rw [avg, pul_smul, pul_add, pul_add, h3]
  congr 1
  rw [add_comm (pul τ ζ + _) ζ, add_assoc]

lemma avg_bdd (h : IsDeckThree a τ) {c : ℝ} {ζ : FF T₀} (hζ : Bdd a c ζ) : Bdd a c (avg τ ζ) := by
  have h1 : ∀ η : FF T₀, Bdd a c η → Bdd a c (pul τ η) := fun η hη x v => by
    rw [← (aff_c1 h.aut).2]; exact hη (τ x) (dm τ x v)
  intro x v
  change ‖(3 : ℂ)⁻¹ * (ζ x v + pul τ ζ x v + pul τ (pul τ ζ) x v)‖ ≤ _
  have e1 := hζ x v
  have e2 := h1 _ hζ x v
  have e3 := h1 _ (h1 _ hζ) x v
  have e4 := norm_add₃_le (a := ζ x v) (b := pul τ ζ x v) (c := pul τ (pul τ ζ) x v)
  rw [norm_mul, norm_inv, show ‖(3 : ℂ)‖ = 3 by norm_num, inv_mul_le_iff₀ (by norm_num)]
  linarith

/-- if the relative periods are invariant, the average has the same relative periods -/
lemma avg_period (h : IsDeckThree a τ) {ζ : FF T₀} (hζ : ζ ∈ VF q₀)
    (hi : ∀ δ, Adm q₀ δ → fP ζ (fun t => τ (δ t)) = fP ζ δ) {δ : ℝ → T₀} (hδ : Adm q₀ δ) :
    fP (avg τ ζ) δ = fP ζ δ := by
  have hc := (aff_c1 h.aut).1
  have hδ' := hδ.comp h.aut
  have h1 := (hζ.1.pul hc)
  rw [avg, fP_smul, fP_add (hζ.1.add h1) (h1.pul hc) hδ.1, fP_add hζ.1 h1 hδ.1,
    fP_pul hc hδ.1, fP_pul hc hδ.1, fP_pul hc hδ'.1, hi _ hδ', hi _ hδ]
  ring

end Sec13
end RationalBilliards
