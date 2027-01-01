/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.HodgeTheoremAllClasses
import RationalBilliards.Hodge.SquareIntegrableForms
import RationalBilliards.Hodge.SecondVariationEstimate

/-!
# The absolute classes as square integrable forms, at every point of the marked cover

For [Fi16a, Theorem 1.3].  At a point `p` of the constructed cover every relative class `w` has a
harmonic representative `Re ϑ`; `FL C p w = ϑ / ω ∈ L²`.  This is linear, its kernel are the
coboundaries (`FL_ker`), its image is the orthogonal complement of the exact and the coexact forms
(`FL_perp`, `FL_surj`), `Ω(u, w) = ⟪FL u, i FL w⟫` (`FL_om`), the norms are continuous in `p`
(`FL_cont`) and the norm at `h p` is bounded by the energy of any competitor at `p` (`FL_move`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com

section Gen

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}

lemma fp_smul (c : ℂ) (ϑ : OneForm (Cx a)) (γ : ℝ → S₀) :
    formPeriod a (c • ϑ) γ = c * formPeriod a ϑ γ := fP_smul c (foF a ϑ) γ

lemma fp_add {ϑ η : OneForm (Cx a)} (h1 : ∀ x, ϑ.HolomorphicAt x) (h2 : ∀ x, η.HolomorphicAt x)
    {i j : Fin m} {γ : ℝ → S₀} (hγ : IsRelPath p₀ κ i j γ) :
    formPeriod a (ϑ + η) γ = formPeriod a ϑ γ + formPeriod a η γ :=
  Sat18Com.formPeriod_add a h1 h2 hγ

lemma rat_add (ϑ η : OneForm (Cx a)) (x : Cx a) : Sat17.rat (ϑ + η) (om a) x =
    Sat17.rat ϑ (om a) x + Sat17.rat η (om a) x := by
  unfold Sat17.rat
  rw [← add_div]; congr 1

lemma rat_smul (c : ℂ) (ϑ : OneForm (Cx a)) (x : Cx a) : Sat17.rat (c • ϑ) (om a) x =
    c * Sat17.rat ϑ (om a) x := by
  unfold Sat17.rat
  rw [← mul_div_assoc]; congr 1

lemma holo_zero (x : Cx a) : (0 : OneForm (Cx a)).HolomorphicAt x := OneForm.holomorphicAt_zero x

lemma fp_zero (γ : ℝ → S₀) : formPeriod a (0 : OneForm (Cx a)) γ = 0 := by
  have h := fp_smul (a := a) 0 (om a) γ
  have e : (0 : ℂ) • om a = 0 := zero_smul ℂ (om a)
  rw [e, zero_mul] at h
  exact h

lemma FF1_zero {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) :
    FF1 hν (holo_zero (a := a)) = 0 := by
  refine Lp.ext ?_
  filter_upwards [(memLp_rat hν (holo_zero (a := a))).coeFn_toLp, Lp.coeFn_zero ℂ 2 ν]
    with x h1 h2
  rw [h2]
  refine h1.trans ?_
  have h3 := rat_smul (a := a) 0 (om a) x
  have e : (0 : ℂ) • om a = 0 := zero_smul ℂ (om a)
  rw [e, zero_mul] at h3
  exact h3

lemma fp_of_energy {ϑ : OneForm (Cx a)} (h : ∀ x, ϑ.HolomorphicAt x)
    (h0 : energy (S₀ := S₀) a ϑ = 0) {i j : Fin m} {γ : ℝ → S₀} (hγ : IsRelPath p₀ κ i j γ) :
    formPeriod a ϑ γ = 0 := 
  Sat15.formPeriod_eq_zero_of_energy (S₀ := S₀) (α := a) h h0 hγ

/-- a holomorphic form is determined by the real parts of its periods -/
lemma FF1_congr {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) (i : Fin m)
    {ϑ η : OneForm (Cx a)} (h1 : ∀ x, ϑ.HolomorphicAt x)
    (h2 : ∀ x, η.HolomorphicAt x) (h : ∀ γ, IsRelPath p₀ κ i i γ →
      (formPeriod a ϑ γ).re = (formPeriod a η γ).re) : FF1 hν h1 = FF1 hν h2 := by
  have hn := fun x => (h2 x).const_smul (-1 : ℂ)
  have ha := fun x => (h1 x).add (hn x)
  have h3 : energy (S₀ := S₀) a (ϑ + (-1 : ℂ) • η) = 0 :=
    Sat18Com.energy_eq_zero_of_periods a ha i fun γ hγ => by
      have e := fp_add h1 hn hγ
      rw [fp_smul] at e
      refine (congrArg Complex.re e).trans ?_
      rw [Complex.add_re, h γ hγ]
      simp
  have hP : (range p₀).Finite := finite_range p₀
  have e1 := Sat17.lintegral_rat (Sat17.om_holo a) hν hP
    (Sat17.om_ne_zero a) (energyMeas_spec a (ϑ + (-1 : ℂ) • η))
  have e2 : ∫⁻ x, ‖Sat17.rat (ϑ + (-1 : ℂ) • η) (om a) x‖ₑ ^ 2 ∂ν = 0 := e1.symm.trans h3
  have l1 := memLp_rat hν ha
  have hm : AEMeasurable (fun x => ‖Sat17.rat (ϑ + (-1 : ℂ) • η) (om a) x‖ₑ ^ 2) ν :=
    l1.aestronglyMeasurable.eNorm.pow_const 2
  rw [lintegral_eq_zero_iff' hm] at e2
  refine Lp.ext ?_
  filter_upwards [e2, (memLp_rat hν h1).coeFn_toLp, (memLp_rat hν h2).coeFn_toLp] with x h4 h5 h6
  have h8 : Sat17.rat (ϑ + (-1 : ℂ) • η) (om a) x = 0 := by
    have : ‖Sat17.rat (ϑ + (-1 : ℂ) • η) (om a) x‖ₑ ^ 2 = 0 := h4
    simpa using this
  refine h5.trans (Eq.trans ?_ h6.symm)
  rw [rat_add, rat_smul] at h8
  exact sub_eq_zero.1 (by rw [← h8]; ring)

lemma FF1_add {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν)
    {ϑ η : OneForm (Cx a)} (h1 : ∀ x, ϑ.HolomorphicAt x) (h2 : ∀ x, η.HolomorphicAt x)
    (h3 : ∀ x, (ϑ + η).HolomorphicAt x) : FF1 hν h3 = FF1 hν h1 + FF1 hν h2 := by
  refine Lp.ext ?_
  filter_upwards [(memLp_rat hν h1).coeFn_toLp, (memLp_rat hν h2).coeFn_toLp,
    (memLp_rat hν h3).coeFn_toLp, Lp.coeFn_add (FF1 hν h1) (FF1 hν h2)] with x e1 e2 e3 e4
  rw [e4, Pi.add_apply]
  exact e3.trans ((rat_add ϑ η x).trans (congrArg₂ (· + ·) e1.symm e2.symm))

lemma FF1_smul {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) (c : ℂ)
    {ϑ : OneForm (Cx a)} (h1 : ∀ x, ϑ.HolomorphicAt x)
    (h3 : ∀ x, (c • ϑ : OneForm (Cx a)).HolomorphicAt x) : FF1 hν h3 = c • FF1 hν h1 := by
  refine Lp.ext ?_
  filter_upwards [(memLp_rat hν h1).coeFn_toLp,
    (memLp_rat hν h3).coeFn_toLp, Lp.coeFn_smul c (FF1 hν h1)] with x e1 e3 e4
  rw [e4, Pi.smul_apply, smul_eq_mul]
  exact e3.trans ((rat_smul c ϑ x).trans (congrArg (c * ·) e1.symm))

/-- the energy is the square of the norm -/
lemma FF1_norm {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {ϑ : OneForm (Cx a)}
    (h1 : ∀ x, ϑ.HolomorphicAt x) : energy (S₀ := S₀) a ϑ ≠ ⊤ ∧
      ‖FF1 hν h1‖ ^ 2 = (energy (S₀ := S₀) a ϑ).toReal := by
  have hP : (range p₀).Finite := finite_range p₀
  have e1 : energy (S₀ := S₀) a ϑ = ∫⁻ x, ‖Sat17.rat ϑ (om a) x‖ₑ ^ 2 ∂ν :=
    Sat17.lintegral_rat (Sat17.om_holo a) hν hP (Sat17.om_ne_zero a) (energyMeas_spec a ϑ)
  have l := memLp_rat hν h1
  have i1 := l.integrable_norm_pow (by norm_num)
  have e2 : ∫⁻ x, ‖Sat17.rat ϑ (om a) x‖ₑ ^ 2 ∂ν =
      ENNReal.ofReal (∫ x, ‖Sat17.rat ϑ (om a) x‖ ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨by rw [e1, e2]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [e1, e2, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [l.coeFn_toLp] with x h
  have : (FF1 hν h1) x = Sat17.rat ϑ (om a) x := h
  rw [this, real_inner_self_eq_norm_sq]

end Gen

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- the classes -/
abbrev Wd (g m : ℕ) := Fin (abelianPeriodDim g m) → ℝ

/-- the surface at `p` -/
noncomputable abbrev al (p : C.mc.Mt) : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ := 𝔐.α (C.mc.pr p)

/-- its area measure -/
noncomputable def nu (p : C.mc.Mt) : Measure (Cx (al C p)) :=
  energyMeas (S₀ := 𝔐.S₀) (al C p) (al C p).ω

lemma nu_spec (p : C.mc.Mt) : IsEnergy (om (al C p)) (nu C p) :=
  energyMeas_spec (S₀ := 𝔐.S₀) (al C p) (al C p).ω

/-- `ϑ` represents the class `w` at `p` -/
def IsRep (p : C.mc.Mt) (w : Wd g m) (ϑ : OneForm (Cx (al C p))) : Prop :=
  (∀ x, ϑ.HolomorphicAt x) ∧ ∃ f, ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
    C.ev p γ (w + C.kap f) = (formPeriod (al C p) ϑ γ).re

lemma ev_kap (p : C.mc.Mt) {i j : Fin m} {γ : ℝ → 𝔐.S₀} (hγ : IsRelPath 𝔐.p₀ κ i j γ)
    (f : Fin m → ℝ) : C.ev p γ (C.kap f) = f j - f i := by
  have h1 := (mkData 𝔐).ev_kap p.1 hγ f
  have h2 : C.kap = (mkData 𝔐).kap p.1 := p.2.2.symm
  rw [h2]; exact h1

lemma IsRep.closed {p : C.mc.Mt} {w : Wd g m} {ϑ : OneForm (Cx (al C p))} (h : IsRep C p w ϑ)
    {i : Fin m} {γ : ℝ → 𝔐.S₀} (hγ : IsRelPath 𝔐.p₀ κ i i γ) :
    C.ev p γ w = (formPeriod (al C p) ϑ γ).re := by
  obtain ⟨f, hf⟩ := h.2
  rw [← hf i i γ hγ, map_add, ev_kap C p hγ, sub_self, add_zero]

lemma isRep_add {p : C.mc.Mt} {u w : Wd g m} {ϑ η : OneForm (Cx (al C p))} (h : IsRep C p u ϑ)
    (h' : IsRep C p w η) : IsRep C p (u + w) (ϑ + η) := by
  obtain ⟨f, hf⟩ := h.2
  obtain ⟨f', hf'⟩ := h'.2
  refine ⟨fun x => (h.1 x).add (h'.1 x), f + f', fun i j γ hγ => ?_⟩
  have e : formPeriod (al C p) (ϑ + η) γ = _ := fp_add h.1 h'.1 hγ
  rw [e, Complex.add_re, ← hf i j γ hγ, ← hf' i j γ hγ, ← map_add]
  congr 1
  rw [map_add]; abel

lemma isRep_smul {p : C.mc.Mt} {u : Wd g m} {ϑ : OneForm (Cx (al C p))} (h : IsRep C p u ϑ)
    (r : ℝ) : IsRep C p (r • u) ((r : ℂ) • ϑ) := by
  obtain ⟨f, hf⟩ := h.2
  refine ⟨fun x => (h.1 x).const_smul _, r • f, fun i j γ hγ => ?_⟩
  have e : formPeriod (al C p) ((r : ℂ) • ϑ) γ = _ := fp_smul (r : ℂ) ϑ γ
  rw [e, Complex.re_ofReal_mul, ← hf i j γ hγ, map_smul, ← smul_add, map_smul, smul_eq_mul]

theorem ex_rep (p : C.mc.Mt) (w : Wd g m) : ∃ ϑ, IsRep C p w ϑ := by
  obtain ⟨h, h', ϑ, ⟨f, hf⟩, hϑ, hev⟩ := C.full_point w p
  exact ⟨ϑ, hϑ, f, fun i j γ hγ => by rw [← hf]; exact (hev i j γ hγ).1⟩

lemma rep_congr {p : C.mc.Mt} {w : Wd g m} {ϑ η : OneForm (Cx (al C p))} (h : IsRep C p w ϑ)
    (h' : IsRep C p w η) : FF1 (nu_spec C p) h.1 = FF1 (nu_spec C p) h'.1 := by
  obtain ⟨i⟩ := nonempty_fin (hS := hS)
  exact FF1_congr (nu_spec C p) i h.1 h'.1 fun γ hγ => (h.closed C hγ).symm.trans (h'.closed C hγ)

/-- **the class `w` as a square integrable form at `p`** -/
noncomputable def FL (p : C.mc.Mt) : Wd g m →ₗ[ℝ] Lp ℂ 2 (nu C p) where
  toFun w := FF1 (nu_spec C p) (ex_rep C p w).choose_spec.1
  map_add' u w := by
    have h1 := isRep_add C (ex_rep C p u).choose_spec (ex_rep C p w).choose_spec
    exact (rep_congr C (ex_rep C p (u + w)).choose_spec h1).trans (FF1_add _ _ _ _)
  map_smul' r w := by
    have h1 := isRep_smul C (ex_rep C p w).choose_spec r
    refine (rep_congr C (ex_rep C p (r • w)).choose_spec h1).trans
      ((FF1_smul (nu_spec C p) _ (ex_rep C p w).choose_spec.1 _).trans ?_)
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r _).symm

lemma FL_eq {p : C.mc.Mt} {w : Wd g m} {ϑ : OneForm (Cx (al C p))} (h : IsRep C p w ϑ) :
    FL C p w = FF1 (nu_spec C p) h.1 := rep_congr C (ex_rep C p w).choose_spec h

/-- the classes of the real and of the imaginary part of a holomorphic form -/
theorem ex_class (p : C.mc.Mt) {ϑ : OneForm (Cx (al C p))} (hϑ : ∀ x, ϑ.HolomorphicAt x) :
    ∃ u v : Wd g m, ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      C.ev p γ u = (formPeriod (al C p) ϑ γ).re ∧ C.ev p γ v = (formPeriod (al C p) ϑ γ).im := by
  let ϑ₁ : OneForm (Cx (𝔐.α p.1.base)) := ϑ
  have h0 : ∀ x, ϑ₁.HolomorphicAt x := hϑ
  let w : ℝ → (ℂ → ℝ) → Wd g m := fun _ r k =>
    r (formPeriod (𝔐.α p.1.base) ϑ₁ fun t => (mkData 𝔐).gm p.1.base ((cht 𝔐 p.1.base).γ k t))
  have h3 : ∀ (w : Wd g m) (γ : ℝ → 𝔐.S₀), C.ev p γ (gl _ ((mkData 𝔐).T p.1) w) =
      coV (tht 𝔐 p.1.base) (((mkData 𝔐).gm p.1.base).symm ∘ γ) ⬝ᵥ w := fun w γ => by
    show (mkData 𝔐).ev p.1 γ (gl _ ((mkData 𝔐).T p.1) w) = _
    rw [(mkData 𝔐).ev_apply, MkData.gl_inv_apply]; rfl
  refine ⟨gl _ ((mkData 𝔐).T p.1) (w 0 Complex.re), gl _ ((mkData 𝔐).T p.1) (w 0 Complex.im),
    fun i j γ hγ => ?_⟩
  have h1 := formPeriod_coef p.1.base h0 ((mkData 𝔐).relPath_gm (x := p.1.base) hγ)
  have h2 : (mkData 𝔐).gm p.1.base ∘ ((mkData 𝔐).gm p.1.base).symm ∘ γ = γ :=
    funext fun t => ((mkData 𝔐).gm p.1.base).apply_symm_apply _
  rw [h2] at h1
  exact ⟨(h3 _ _).trans ((dot_re _ _).symm.trans (congrArg Complex.re h1).symm),
    (h3 _ _).trans ((dot_im _ _).symm.trans (congrArg Complex.im h1).symm)⟩

/-- **the image: every harmonic form** -/
theorem FL_surj (p : C.mc.Mt) {h : Lp ℂ 2 (nu C p)}
    (h1 : ∀ x ∈ exF (nu_spec C p), inner ℝ h x = 0)
    (h2 : ∀ x ∈ exF (nu_spec C p), inner ℝ h (Complex.I • x) = 0) : ∃ w, FL C p w = h := by
  obtain ⟨ϑ, hϑ, he⟩ := harm_of_ortho (nu_spec C p) h1 h2
  obtain ⟨u, v, huv⟩ := ex_class C p hϑ
  refine ⟨u, (FL_eq C (ϑ := ϑ) ⟨hϑ, 0, fun i j γ hγ => ?_⟩).trans he⟩
  rw [map_zero, add_zero]; exact (huv i j γ hγ).1

theorem FL_perp (p : C.mc.Mt) (w : Wd g m) : ∀ x ∈ exF (nu_spec C p),
    inner ℝ (FL C p w) x = 0 ∧ inner ℝ (FL C p w) (Complex.I • x) = 0 :=
  harm_ex (nu_spec C p) (ex_rep C p w).choose_spec.1

/-- **the kernel: the coboundaries** -/
theorem FL_ker (p : C.mc.Mt) (w : Wd g m) : FL C p w = 0 ↔ ∃ f, w = C.kap f := by
  constructor
  · intro h
    obtain ⟨ϑ, hϑ⟩ := ex_rep C p w
    obtain ⟨h1, h2⟩ := FF1_norm (nu_spec C p) hϑ.1
    rw [← FL_eq C hϑ, h, norm_zero] at h2
    have h3 : energy (S₀ := 𝔐.S₀) (al C p) ϑ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 (h2.symm.trans (by norm_num)) with h4 | h4
      · exact h4
      · exact absurd h4 h1
    obtain ⟨f, hf⟩ := hϑ.2
    refine ⟨-f, ?_⟩
    have h4 : w + C.kap f = 0 := (mkData 𝔐).ev_inj p.1 _ fun i j γ hγ => by
      refine (hf i j γ hγ).trans ?_
      rw [fp_of_energy hϑ.1 h3 hγ, Complex.zero_re]
    rw [map_neg]; exact eq_neg_of_add_eq_zero_left h4
  · rintro ⟨f, rfl⟩
    have h1 : IsRep C p (C.kap f) (0 : OneForm (Cx (al C p))) :=
      ⟨fun x => holo_zero x, -f, fun i j γ hγ => by
        rw [← map_add, add_neg_cancel, map_zero, map_zero, fp_zero, Complex.zero_re]⟩
    exact (FL_eq C h1).trans (FF1_zero _)

/-! ### The star -/

theorem ex_star (w : Wd g m) : ∃ s : C.mc.Mt → Wd g m, Continuous s ∧
    ∀ p, FL C p (s p) = (-Complex.I) • FL C p w ∧ ∃ ϑ, IsRep C p w ϑ ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → C.ev p γ (s p) = (formPeriod (al C p) ϑ γ).im := by
  obtain ⟨h, h', hc, hc', hp⟩ := C.full_thm w
  refine ⟨h', hc', fun p => ?_⟩
  obtain ⟨⟨f, hf⟩, ϑ, hϑ, hev⟩ := hp p
  have h1 : IsRep C p w ϑ := ⟨hϑ, f, fun i j γ hγ => by rw [← hf]; exact (hev i j γ hγ).1⟩
  refine ⟨?_, ϑ, h1, fun i j γ hγ => (hev i j γ hγ).2⟩
  have h2 : ∀ x, ((-Complex.I) • (show OneForm (Cx (al C p)) from ϑ)).HolomorphicAt x := fun x =>
    (h1.1 x).const_smul _
  have h3 : IsRep C p (h' p) ((-Complex.I) • (show OneForm (Cx (al C p)) from ϑ)) :=
    ⟨h2, 0, fun i j γ hγ => by
      rw [map_zero, add_zero]
      have e := fp_smul (a := al C p) (-Complex.I) ϑ γ
      rw [e]
      refine (hev i j γ hγ).2.trans ?_
      simp⟩
  rw [FL_eq C h3, FL_eq C h1]
  exact FF1_smul _ _ _ _

/-- the class of the Hodge star -/
noncomputable def st (w : Wd g m) : C.mc.Mt → Wd g m := (ex_star C w).choose

lemma st_cont (w : Wd g m) : Continuous (st C w) := (ex_star C w).choose_spec.1

lemma FL_st (p : C.mc.Mt) (w : Wd g m) : FL C p (st C w p) = (-Complex.I) • FL C p w :=
  ((ex_star C w).choose_spec.2 p).1

/-- the form `Ω` -/
noncomputable abbrev Om : Wd g m →ₗ[ℝ] Wd g m →ₗ[ℝ] ℝ := stdOm (g := g) hS.admissible.2.1

lemma FF1_inner {p : C.mc.Mt} {ϑ η : OneForm (Cx (al C p))} (h1 : ∀ x, ϑ.HolomorphicAt x)
    (h2 : ∀ x, η.HolomorphicAt x) : inner ℝ (FF1 (nu_spec C p) h1) (FF1 (nu_spec C p) h2) =
      Sat18Com.eInner (al C p) ϑ η := by
  have h3 := fun x => (h1 x).add (h2 x)
  have e1 := (FF1_norm (nu_spec C p) h1).2
  have e2 := (FF1_norm (nu_spec C p) h2).2
  have e3 := (FF1_norm (nu_spec C p) h3).2
  rw [FF1_add (nu_spec C p) h1 h2 h3, norm_add_sq_real, e1, e2] at e3
  have e4 : Sat18Com.eInner (al C p) ϑ η =
      ((energy (S₀ := 𝔐.S₀) (al C p) (ϑ + η)).toReal - (energy (S₀ := 𝔐.S₀) (al C p) ϑ).toReal -
        (energy (S₀ := 𝔐.S₀) (al C p) η).toReal) / 2 := rfl
  rw [e4, ← e3]; ring

/-- `Ω` and the star -/
theorem om_st (p : C.mc.Mt) (u w : Wd g m) :
    Om (hS := hS) u (st C w p) = inner ℝ (FL C p u) (FL C p w) := by
  obtain ⟨-, ϑ, h1, h2⟩ := (ex_star C w).choose_spec.2 p
  obtain ⟨η, h3⟩ := ex_rep C p u
  rw [FL_eq C h1, FL_eq C h3, real_inner_comm, FF1_inner C h1.1 h3.1]
  let P : Fr (abelianPeriodDim g m) X := p.1
  let ϑ₁ : OneForm (Cx (𝔐.α P.base)) := ϑ
  let ϑ₂ : OneForm (Cx (𝔐.α P.base)) := η
  have k1 : ∀ x, ϑ₁.HolomorphicAt x := h1.1
  have k2 : ∀ x, ϑ₂.HolomorphicAt x := h3.1
  obtain ⟨f', hf'⟩ := h3.2
  have hA := area_frame_mt (mkData 𝔐) p.2
  have key := eInner_eq (cht 𝔐 P.base) ((mkData 𝔐).gm_spec P.base)
    (Ω := (stdOm (g := g) hS.admissible.2.1).compl₁₂ (gl _ ((mkData 𝔐).T P)).toLinearMap
      (gl _ ((mkData 𝔐).T P)).toLinearMap) hA k1 k2
  have e1 := class_vec P (F := fun γ => (formPeriod (𝔐.α P.base) ϑ₂ γ).re)
    (w := fun k => (formPeriod (𝔐.α P.base) ϑ₂ fun t =>
      (mkData 𝔐).gm P.base ((cht 𝔐 P.base).γ k t)).re) (u := u + C.kap f')
    (fun i j δ hδ => by
      rw [formPeriod_coef P.base k2 hδ, dot_re]) fun i j γ hγ => (hf' i j γ hγ).symm
  have e2 := class_vec P (F := fun γ => (formPeriod (𝔐.α P.base) ϑ₁ γ).im)
    (w := fun k => (formPeriod (𝔐.α P.base) ϑ₁ fun t =>
      (mkData 𝔐).gm P.base ((cht 𝔐 P.base).γ k t)).im) (u := st C w p)
    (fun i j δ hδ => by
      rw [formPeriod_coef P.base k1 hδ, dot_im]) fun i j γ hγ => (h2 i j γ hγ).symm
  refine Eq.trans ?_ key.symm
  show _ = stdOm (g := g) hS.admissible.2.1 (gl _ ((mkData 𝔐).T P) _) (gl _ ((mkData 𝔐).T P) _)
  rw [e1, e2, map_add, LinearMap.add_apply, (C.rad_kap f' _).1, add_zero]

lemma om_kap (u : Wd g m) (f : Fin m → ℝ) : Om (hS := hS) u (C.kap f) = 0 := (C.rad_kap f u).2

/-- **`Ω` in the Hilbert space** -/
theorem FL_om (p : C.mc.Mt) (u w : Wd g m) :
    Om (hS := hS) u w = inner ℝ (FL C p u) (Complex.I • FL C p w) := by
  set v := -st C w p with hv
  have h1 : FL C p v = Complex.I • FL C p w := by
    rw [hv, map_neg, FL_st, neg_smul, neg_neg]
  have h2 : FL C p (st C v p - w) = 0 := by
    rw [map_sub, FL_st, h1, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, sub_self]
  obtain ⟨f, hf⟩ := (FL_ker C p _).1 h2
  rw [← h1, ← om_st, eq_add_of_sub_eq hf, map_add, om_kap, zero_add]

theorem FL_cont (u w : Wd g m) : Continuous fun p => inner ℝ (FL C p u) (FL C p w) := by
  simp only [← om_st]
  exact (LinearMap.continuous_of_finiteDimensional (Om (hS := hS) u)).comp (st_cont C w)

/-! ### Dirichlet's principle along the group -/

lemma ev_smul' (h : SL(2, ℝ)) (p : C.mc.Mt) : ∃ φ : 𝔐.S₀ ≃ₜ 𝔐.S₀,
    IsAffineHomeo (al C (h • p)) (al C p) (h⁻¹).val φ ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → C.ev (h • p) γ = C.ev p (φ ∘ γ) := by
  obtain ⟨φ, hφ, hδ⟩ := (mkData 𝔐).tr h p.1
  have h2 : IsAffineHomeo (𝔐.α (h • p.1.base)) (𝔐.α p.1.base) (h⁻¹).val φ.symm := by
    have h3 := hφ.symm (by rw [h.2]; exact isUnit_one)
    have h4 : (h⁻¹).val = (h.val)⁻¹ := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, h.2]; simp
    rw [h4]; exact h3
  have h5 := h2
  rw [← Fr.base_act hS.periodManifold h p.1] at h5
  refine ⟨φ.symm, h5, fun i j γ hγ => ?_⟩
  have h3 := hδ i j _ (IsRelPath.affine h2 hγ)
  have h4 : φ ∘ φ.symm ∘ γ = γ := by funext t; exact φ.apply_symm_apply _
  rw [h4] at h3
  exact h3

/-- **the Hodge norm at `h p`** is at most the energy of a competitor at `p` -/
theorem FL_move (h : SL(2, ℝ)) (p : C.mc.Mt) (w : Wd g m) : ∀ x ∈ exF (nu_spec C p),
    ‖FL C (h • p) w‖ ^ 2 ≤
      ∫ y, ‖Sat17.tw (h⁻¹).val ((FL C p w + x : Lp ℂ 2 (nu C p)) y)‖ ^ 2 ∂(nu C p) := by
  intro x hx
  obtain ⟨φ, hφ, hev⟩ := ev_smul' C h p
  obtain ⟨ϑ, h1⟩ := ex_rep C p w
  obtain ⟨ϑ', h2⟩ := ex_rep C (h • p) w
  obtain ⟨h3, h4⟩ := FF1_norm (nu_spec C (h • p)) h2.1
  obtain ⟨i⟩ := nonempty_fin (hS := hS)
  rw [FL_eq C h1, FL_eq C h2, h4]
  refine dirichlet_ex hφ h1.1 h2.1 i (fun γ hγ => ?_) (nu_spec C p) h3 x hx
  have hγ' : IsRelPath 𝔐.p₀ κ i i (φ ∘ γ) := IsRelPath.affine hφ hγ
  have e1 := h1.closed C hγ'
  have e2 := h2.closed C hγ
  rw [hev i i γ hγ] at e2
  exact sub_eq_zero.2 (e1.symm.trans e2)

end Sat19St
end RationalBilliards
