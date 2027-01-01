/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.SmallFormChange

/-!
# Section 13: isomorphisms of converging structures and relative periods

* `limit_aff`: isomorphisms `f n : a n ≅ b n` between converging structures converge along an
  ultrafilter to an isomorphism of the limits;
* `SameP`: two paths with the same period for every structure; for a relative path `δ` the paths `f
  n ∘ δ` have eventually the periods of the limit path;
* `equiv_pul`: the pull-back of a structure of the form `a + ξ` under an automorphism of `a`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

section One

variable {a b : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀}

/-- an isomorphism is `C¹` and pulls the form back -/
lemma aff_c1 (h : IsAffineHomeo a b 1 f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f ∧ pul f (cv b) = cv a := by
  obtain ⟨h1, h2⟩ := (IsScale.of_affine h).contMDiff
  refine ⟨h1, funext fun x => ContinuousLinearMap.ext fun v => ?_⟩
  have := h2 x v
  rw [Complex.ofReal_one, one_mul] at this
  exact this

lemma aff_symm (h : IsAffineHomeo a b 1 f) : IsAffineHomeo b a 1 f.symm := by
  have := h.symm (by simp)
  rwa [inv_one] at this

lemma aff_trans {c : TranslationStructure S₀ p₀ κ} {g : S₀ ≃ₜ S₀} (h : IsAffineHomeo a b 1 f)
    (h' : IsAffineHomeo b c 1 g) : IsAffineHomeo a c 1 (f.trans g) := by
  have := h.trans h'
  rwa [one_mul] at this

lemma Adm.comp {δ : ℝ → S₀} (hδ : Adm p₀ δ) (h : IsAffineHomeo a b 1 f) :
    Adm p₀ (fun t => f (δ t)) := by
  refine ⟨(aff_c1 h).1.comp hδ.1, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hδ.2.1; exact ⟨i, by simp only [← hi, h.map_marked]⟩
  · obtain ⟨i, hi⟩ := hδ.2.2; exact ⟨i, by simp only [← hi, h.map_marked]⟩

lemma period_aff (h : IsAffineHomeo a b 1 f) {δ : ℝ → S₀} (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) :
    b.pathPeriod (fun t => f (δ t)) = a.pathPeriod δ := by
  rw [← fP_cv, ← fP_cv, ← fP_pul (aff_c1 h).1 hδ, (aff_c1 h).2]

/-- the derivative of a map and of its inverse -/
lemma dm_symm {g : S₀ ≃ₜ S₀} (h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g)
    (h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g.symm) (x : S₀) (v : ℂ) :
    dm g.symm (g x) (dm g x v) = v := by
  have h3 := (HD.of_contMDiffAt (h2 (g x))).comp (HD.of_contMDiffAt (h1 x))
  have h4 : HD (fun x => g.symm (g x)) (ContinuousLinearMap.id ℝ ℂ) x :=
    (HD.id x).congr (Eventually.of_forall fun y => g.symm_apply_apply y)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h3.unique h4)

/-- a `C¹` diffeomorphism that fixes the marked points and pulls the form of `b` back to that of
`a` is an isomorphism -/
lemma aff_of_pul (h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) (h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm)
    (hp : ∀ i, f (p₀ i) = p₀ i) (h : pul f (cv b) = cv a) : IsAffineHomeo a b 1 f where
  map_marked := hp
  smooth := h1.contMDiffOn
  smooth_symm := h2.contMDiffOn
  form x _ v := by
    rw [Matrix.one_mulVec]
    have e : b.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = a.complexCovector x v :=
      congrArg (fun η : FF S₀ => η x v) h
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e]

lemma pul_add {f : S₀ → S₀} (η θ : FF S₀) : pul f (η + θ) = pul f η + pul f θ := rfl

/-- **the pull-back of a small change under an automorphism** -/
lemma equiv_pul (h : IsAffineHomeo a a 1 f) {ξ : FF S₀} {b c : TranslationStructure S₀ p₀ κ}
    (hb : cv b = cv a + ξ) (hc : cv c = cv a + pul f ξ) : IsAffineHomeo c b 1 f := by
  refine aff_of_pul (aff_c1 h).1 (aff_c1 (aff_symm h)).1 h.map_marked ?_
  rw [hb, pul_add, (aff_c1 h).2, hc]

lemma pul_mem (h : IsAffineHomeo a b 1 f) {ξ : FF S₀} (hξ : ξ ∈ VF p₀) : pul f ξ ∈ VF p₀ := by
  refine ⟨hξ.1.pul (aff_c1 h).1, fun i => ?_⟩
  have h1 : Tendsto f (𝓝 (p₀ i)) (𝓝 (p₀ i)) := by
    have := f.continuous.tendsto (p₀ i)
    rwa [h.map_marked] at this
  filter_upwards [h1.eventually (hξ.2 i)] with y hy
  rw [pul, hy, ContinuousLinearMap.zero_comp]

lemma Small.pul (h : IsAffineHomeo a b 1 f) {ξ : FF S₀} (hs : Small b ξ) :
    Small a (pul f ξ) := fun x v => by
  rw [← (aff_c1 h).2]; exact hs (f x) (dm f x v)

end One

section Limit

variable {a b : ℕ → TranslationStructure S₀ p₀ κ} {a₀ b₀ : TranslationStructure S₀ p₀ κ}
  {f : ℕ → S₀ ≃ₜ S₀}

/-- **isomorphisms of converging structures converge to an isomorphism** -/
theorem limit_aff (h : Conv a a₀) (h' : Conv b b₀) (hf : ∀ n, IsAffineHomeo (a n) (b n) 1 (f n))
    (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ f₀ : S₀ ≃ₜ S₀, IsAffineHomeo a₀ b₀ 1 f₀ ∧ CConv (l : Filter ℕ) (fun n x => f n x) f₀ := by
  obtain ⟨F, hF, hc⟩ := exists_limit h h' (F := fun n x => f n x)
    (fun n => IsScale.of_affine (hf n)) l hl
  obtain ⟨G, hG, hc'⟩ := exists_limit h' h (F := fun n x => (f n).symm x)
    (fun n => IsScale.of_affine (aff_symm (hf n))) l hl
  have h1 : ∀ x, G (F x) = x := fun x =>
    tendsto_nhds_unique ((hc'.comp hc).pointwise x)
      (tendsto_const_nhds.congr fun n => ((f n).symm_apply_apply x).symm)
  have h2 : ∀ x, F (G x) = x := fun x =>
    tendsto_nhds_unique ((hc.comp hc').pointwise x)
      (tendsto_const_nhds.congr fun n => ((f n).apply_symm_apply x).symm)
  let f₀ : S₀ ≃ₜ S₀ :=
    { toFun := F
      invFun := G
      left_inv := h1
      right_inv := h2
      continuous_toFun := hF
      continuous_invFun := hG }
  have hmark : ∀ i, F (p₀ i) = p₀ i := fun i =>
    tendsto_nhds_unique (hc.pointwise (p₀ i))
      (tendsto_const_nhds.congr fun n => ((hf n).map_marked i).symm)
  have hmark' : ∀ i, G (p₀ i) = p₀ i := fun i => by rw [← hmark i, h1, hmark]
  have hreg : ∀ x, x ∉ range p₀ → F x ∉ range p₀ := by
    rintro x hx ⟨i, hi⟩
    exact hx ⟨i, by rw [← h1 x, ← hi, hmark']⟩
  have hreg' : ∀ x, x ∉ range p₀ → G x ∉ range p₀ := by
    rintro x hx ⟨i, hi⟩
    exact hx ⟨i, by rw [← h2 x, ← hi, hmark]⟩
  have hloc := fun x (hx : x ∉ range p₀) =>
    limit_affine h h' (F := fun n x => f n x)
      (fun n => IsScale.of_affine (hf n)) hl hF hc (hreg x hx)
  have hloc' := fun x (hx : x ∉ range p₀) =>
    limit_affine h' h (F := fun n x => (f n).symm x)
      (fun n => IsScale.of_affine (aff_symm (hf n))) hl hG hc' (hreg' x hx)
  refine ⟨f₀, ⟨hmark, fun x hx => (hloc x hx).1.contMDiffWithinAt,
    fun x hx => (hloc' x hx).1.contMDiffWithinAt, fun x hx v => ?_⟩, hc⟩
  rw [Matrix.one_mulVec]
  have := (hloc x hx).2 v
  rw [Complex.ofReal_one, one_mul] at this
  rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def]
  exact congrArg (fun c : ℂ => ![c.re, c.im]) this

/-- (D) the two paths have the same period for every structure -/
def SameP (p₀ : Fin m → S₀) (κ : Fin m → ℕ) (δ δ' : ℝ → S₀) : Prop :=
  ∀ c : TranslationStructure S₀ p₀ κ, c.pathPeriod δ = c.pathPeriod δ'

/-- the images of a relative path have eventually the periods of the limit path -/
lemma same_of_limit {f₀ : S₀ ≃ₜ S₀} (hf : ∀ n, IsAffineHomeo (a n) (b n) 1 (f n))
    (h₀ : IsAffineHomeo a₀ b₀ 1 f₀) {l : Filter ℕ}
    (hc : CConv l (fun n x => f n x) f₀) {δ : ℝ → S₀} (hδ : Adm p₀ δ) :
    ∀ᶠ n in l, SameP p₀ κ (fun t => f n (δ t)) fun t => f₀ (δ t) := by
  classical
  let c : ℕ → TranslationStructure S₀ p₀ κ := fun n =>
    if h : ∃ c : TranslationStructure S₀ p₀ κ,
      c.pathPeriod (fun t => f n (δ t)) ≠ c.pathPeriod (fun t => f₀ (δ t)) then h.choose else a₀
  obtain ⟨hs, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
  have h1 := period_close (a := c) (l := l) (δ := fun n t => f n (δ t))
    (δ₀ := fun t => f₀ (δ t)) (fun n => (aff_c1 (hf n)).1.comp hs) ((aff_c1 h₀).1.comp hs)
    (hc.comp (CConv.const hs.continuous))
    (fun n => by simp only [← hi, (hf n).map_marked, h₀.map_marked])
    (fun n => by simp only [← hj, (hf n).map_marked, h₀.map_marked])
  filter_upwards [h1] with n hn
  by_contra hcon
  simp only [SameP, not_forall] at hcon
  have h2 : c n = hcon.choose := dif_pos hcon
  rw [h2] at hn
  exact hcon.choose_spec hn

/-- such paths have the same integrals for every closed form that vanishes near the marked
points -/
lemma SameP.fP {δ δ' : ℝ → S₀} (h : SameP p₀ κ δ δ') (hinj : Function.Injective p₀)
    (a : TranslationStructure S₀ p₀ κ) (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ)
    (hδ' : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ') {ξ : FF S₀} (hξ : ξ ∈ VF p₀) : fP ξ δ = fP ξ δ' := by
  obtain ⟨C, hC0, hC⟩ := exists_bound a hξ
  have hC1 : (0 : ℝ) < 2 * (C + 1) := by positivity
  set c : ℂ := ((1 / (2 * (C + 1)) : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = 1 / (2 * (C + 1)) := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hcn]; positivity)
  have hs : Small a (c • ξ) := fun x v => by
    change ‖c * ξ x v‖ ≤ _
    rw [norm_mul, hcn]
    have h1 := hC x v
    have h2 := norm_nonneg (cv a x v)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC1]
    nlinarith
  obtain ⟨b, hb⟩ := exists_add hinj a (Submodule.smul_mem _ c hξ) hs
  have h1 := h b
  have h2 := h a
  rw [← fP_cv, ← fP_cv, hb, fP_add (isCl_cv a) (hξ.1.smul c) hδ,
    fP_add (isCl_cv a) (hξ.1.smul c) hδ', fP_cv, fP_cv, h2, fP_smul, fP_smul] at h1
  exact mul_left_cancel₀ hc0 (add_left_cancel h1)

end Limit

end Sec13
end RationalBilliards
