/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.ConvergingIsomorphisms

/-!
# Section 13: the points of a stratum near a given one

The structures near a point of the stratum: limits of isomorphic structures are isomorphic
(`equiv_limit`), small deformations of a structure are represented by near points (`lift_near`,
`LinFam.near`), and the periods of near points agree up to an automorphism (`twist`). Used for
Lemma 13.2.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

/-! ## Linear families -/

section Lin

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the structures with the forms `a + ∑ v_i η_i`, `‖v‖ < ε` -/
structure LinFam (a : TranslationStructure S₀ p₀ κ) {d : ℕ} (η : Fin d → FF S₀) (ε : ℝ)
    (B : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ) : Prop where
  pos : 0 < ε
  mem : ∀ i, η i ∈ VF p₀
  small : ∀ v, ‖v‖ < ε → Small a (lin η v)
  cv_eq : ∀ v, ‖v‖ < ε → cv (B v) = cv a + lin η v

theorem exists_linFam (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) {d : ℕ}
    {η : Fin d → FF S₀} (h : ∀ i, η i ∈ VF p₀) : ∃ ε B, LinFam a η ε B := by
  classical
  obtain ⟨ε, hε, hs⟩ := exists_small a h
  choose B hB using fun (v : Fin d → ℂ) (hv : ‖v‖ < ε) => exists_add hinj a (lin_mem h v) (hs v hv)
  exact ⟨ε, fun v => if hv : ‖v‖ < ε then B v hv else a, hε, h, hs, fun v hv => by
    simp only [hv, ↓reduceDIte]; exact hB v hv⟩

variable {a : TranslationStructure S₀ p₀ κ} {d : ℕ} {η : Fin d → FF S₀} {ε : ℝ}
  {B : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ}

lemma lin_zero {S : Type} (η : Fin d → FF S) : lin η 0 = 0 := by
  funext x; ext u; rw [lin_apply]; simp

lemma fP_lin {η : Fin d → FF S₀} (h : ∀ i, IsCl (η i)) (v : Fin d → ℂ) {δ : ℝ → S₀}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) : fP (lin η v) δ = ∑ i, v i * fP (η i) δ := by
  unfold lin
  have key : ∀ s : Finset (Fin d), IsCl (∑ i ∈ s, v i • η i) ∧
      fP (∑ i ∈ s, v i • η i) δ = ∑ i ∈ s, v i * fP (η i) δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using IsCl.zero, by simpa using fP_zero δ⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ⟨((h i).smul _).add ih.1, by
        rw [fP_add ((h i).smul _) ih.1 hδ, fP_smul, ih.2]⟩
  exact (key _).2

lemma LinFam.period (h : LinFam a η ε B) {v : Fin d → ℂ} (hv : ‖v‖ < ε) {δ : ℝ → S₀}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) :
    (B v).pathPeriod δ = a.pathPeriod δ + ∑ i, v i * fP (η i) δ := by
  rw [← fP_cv, h.cv_eq v hv, fP_add (isCl_cv a) (lin_mem h.mem v).1 hδ, fP_cv,
    fP_lin (fun i => (h.mem i).1) v hδ]

lemma LinFam.family (h : LinFam a η ε B) {T : Type*} [TopologicalSpace T] {g : T → Fin d → ℂ}
    (hg : Continuous g) (hε : ∀ t, ‖g t‖ < ε) :
    TranslationStructure.IsContinuousFamily fun t => B (g t) :=
  Sec13.family a (fun i => (h.mem i).1) hg fun t => h.cv_eq _ (hε t)

lemma LinFam.conv (h : LinFam a η ε B) {v : ℕ → Fin d → ℂ} {v₀ : Fin d → ℂ}
    (hv : ∀ n, ‖v n‖ < ε) (hv₀ : ‖v₀‖ < ε) (hl : Tendsto v atTop (𝓝 v₀)) :
    Conv (fun n => B (v n)) (B v₀) := by
  have h1 : TranslationStructure.IsContinuousFamily
      fun t : {v : Fin d → ℂ // ‖v‖ < ε} => B t := h.family continuous_subtypeVal fun t => t.2
  exact Conv.of_family h1 (t := fun n => ⟨v n, hv n⟩) (t₀ := ⟨v₀, hv₀⟩) (tendsto_subtype_rng.2 hl)

lemma Conv.congr_right {b : ℕ → TranslationStructure S₀ p₀ κ} {b₀ b₁ : TranslationStructure S₀ p₀ κ}
    (h : Conv b b₀) (e : cv b₀ = cv b₁) : Conv b b₁ := fun c hc K hK hKc ε hε => by
  have h1 : ∀ z, cvL b₁ c z = cvL b₀ c z := fun z => by rw [← ch_cv, ← ch_cv, e]
  simpa only [h1] using h c hc K hK hKc ε hε

lemma LinFam.cv_zero (h : LinFam a η ε B) : cv (B 0) = cv a := by
  rw [h.cv_eq 0 (by rw [norm_zero]; exact h.pos), lin_zero, add_zero]

/-- the structures of the family converge to the central one -/
lemma LinFam.conv_zero (h : LinFam a η ε B) {v : ℕ → Fin d → ℂ}
    (hv : ∀ n, ‖v n‖ < ε) (hl : Tendsto v atTop (𝓝 0)) : Conv (fun n => B (v n)) a :=
  (h.conv hv (by rw [norm_zero]; exact h.pos) hl).congr_right h.cv_zero

lemma LinFam.zero (h : LinFam a η ε B) : (B 0).IsMarkedDiffeoEquiv a :=
  equiv_of_cv h.cv_zero

end Lin

section Stratum

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- the period space as `ℂ^N` -/
def pcH (N : ℕ) : PeriodSpace N ≃ₜ (Fin N → ℂ) where
  toFun := periodSpaceToComplex N
  invFun w := (fun j => (w j).re, fun j => (w j).im)
  left_inv p := by ext j <;> simp [periodSpaceToComplex]
  right_inv w := by ext j; simp [periodSpaceToComplex]
  continuous_toFun := by unfold periodSpaceToComplex; fun_prop
  continuous_invFun := by fun_prop

/-- (D) a period chart at `x₀`, with the family of structures and the paths of the class -/
structure PCh (x₀ : X) where
  e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))
  he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X
  U : Set X
  β : X → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ
  γ : Fin (abelianPeriodDim g m) → ℝ → 𝔐.S₀
  isOpen : IsOpen U
  mem : x₀ ∈ U
  sub : U ⊆ e.source
  fam : TranslationStructure.IsContinuousFamily fun y : U => β y
  eqv : ∀ y ∈ U, (β y).IsMarkedDiffeoEquiv (𝔐.α y)
  adm : ∀ j, Adm 𝔐.p₀ (γ j)
  per : ∀ y ∈ U, ∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j =
    (β y).pathPeriod (γ j)

theorem exists_pCh {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) {x₀ : X} (hx : x₀ ∈ e.source) :
    ∃ C : PCh 𝔐 x₀, C.e = e := by
  classical
  obtain ⟨U, β, γ, P, hUo, hxU, hUe, hfam, hβ, hγ, hper⟩ := 𝔐.spec.2.2.2.2.1 e he x₀ hx
  exact ⟨{ e := e, he := he, U := U
           β := fun y => if h : y ∈ U then β ⟨y, h⟩ else 𝔐.α y
           γ := γ, isOpen := hUo, mem := hxU, sub := hUe
           fam := by
            have : (fun y : U => if h : (y : X) ∈ U then β ⟨y, h⟩ else 𝔐.α y) = β :=
              funext fun y => by simp only [y.2, ↓reduceDIte]
            rw [this]; exact hfam
           eqv := fun y hy => by simp only [hy, ↓reduceDIte]; exact hβ ⟨y, hy⟩
           adm := hγ
           per := fun y hy j => by simp only [hy, ↓reduceDIte]; exact (hper ⟨y, hy⟩).1 j }, rfl⟩

variable {𝔐} {x₀ : X}

namespace PCh

variable (C : PCh 𝔐 x₀)

/-- the periods -/
noncomputable def E (x : X) : Fin (abelianPeriodDim g m) → ℂ := pcH _ (C.e x)

/-- the point with the periods `E x₀ + v` -/
noncomputable def Z (v : Fin (abelianPeriodDim g m) → ℂ) : X := C.e.symm ((pcH _).symm (C.E x₀ + v))

lemma E_eq {y : X} (hy : y ∈ C.U) (j) : C.E y j = (C.β y).pathPeriod (C.γ j) := C.per y hy j

lemma E_inj {y y' : X} (hy : y ∈ C.U) (hy' : y' ∈ C.U) (h : C.E y = C.E y') : y = y' :=
  C.e.injOn (C.sub hy) (C.sub hy') ((pcH _).injective h)

lemma E_cont {y : X} (hy : y ∈ C.U) : ContinuousAt C.E y :=
  (pcH _).continuous.continuousAt.comp (C.e.continuousAt (C.sub hy))

lemma Z_zero : C.Z 0 = x₀ := by
  rw [Z, add_zero, E, Homeomorph.symm_apply_apply, C.e.left_inv (C.sub C.mem)]

lemma Z_near : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ContinuousAt C.Z v ∧ C.Z v ∈ C.U ∧
    C.E (C.Z v) = C.E x₀ + v := by
  have h0 : Tendsto (fun v => (pcH _).symm (C.E x₀ + v)) (𝓝 0) (𝓝 (C.e x₀)) := by
    have h1 : Continuous fun v => (pcH _).symm (C.E x₀ + v) :=
      (pcH _).symm.continuous.comp (continuous_const.add continuous_id)
    have h2 := h1.tendsto 0
    rwa [add_zero, E, Homeomorph.symm_apply_apply] at h2
  have ht := C.e.map_source (C.sub C.mem)
  have h1 : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ),
      (pcH _).symm (C.E x₀ + v) ∈ C.e.target := h0.eventually (C.e.open_target.mem_nhds ht)
  have hc : ∀ v, (pcH _).symm (C.E x₀ + v) ∈ C.e.target → ContinuousAt C.Z v := fun v hv =>
    ContinuousAt.comp (g := C.e.symm) (f := fun v => (pcH _).symm (C.E x₀ + v))
      (C.e.continuousAt_symm hv)
      ((pcH _).symm.continuous.comp (continuous_const.add continuous_id)).continuousAt
  have h2 : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), C.Z v ∈ C.U := by
    have h3 := (hc 0 h1.self_of_nhds).tendsto
    rw [C.Z_zero] at h3
    exact h3.eventually (C.isOpen.mem_nhds C.mem)
  filter_upwards [h1, h2] with v a b
  refine ⟨hc v a, b, ?_⟩
  change pcH _ (C.e (C.e.symm _)) = _
  rw [C.e.right_inv a, Homeomorph.apply_symm_apply]

lemma Z_E : ∀ᶠ x in 𝓝 x₀, C.Z (C.E x - C.E x₀) = x := by
  filter_upwards [C.isOpen.mem_nhds C.mem] with x hx
  rw [Z, add_sub_cancel, E, Homeomorph.symm_apply_apply, C.e.left_inv (C.sub hx)]

lemma conv' {x : ℕ → X} {y : X} (hy : y ∈ C.U) (h : Tendsto x atTop (𝓝 y))
    (hU : ∀ n, x n ∈ C.U) : Conv (fun n => C.β (x n)) (C.β y) :=
  Conv.of_family C.fam (t := fun n => ⟨x n, hU n⟩) (t₀ := ⟨y, hy⟩) (tendsto_subtype_rng.2 h)

end PCh

/-- **limits of isomorphic structures are isomorphic** -/
theorem equiv_limit {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀))
    {b : ℕ → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {b₀ : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hb : Conv b b₀) (h : ∃ᶠ n in atTop, (𝔐.α (x n)).IsMarkedDiffeoEquiv (b n)) :
    (𝔐.α x₀).IsMarkedDiffeoEquiv b₀ := by
  obtain ⟨a, a₀, ha, hae, ha₀⟩ := exists_conv 𝔐 hx
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop (h.and_eventually hae)
  have h1 : ∀ n, ∃ f, IsAffineHomeo (a (φ n)) (b (φ n)) 1 f := fun n =>
    IsAffineHomeo.of_markedDiffeo ((hh n).2.trans (hh n).1)
  choose f hf using h1
  obtain ⟨f₀, hf₀, -⟩ := limit_aff (ha.subseq hφ.tendsto_atTop) (hb.subseq hφ.tendsto_atTop) hf
    (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
  exact ha₀.symm.trans hf₀.isMarkedDiffeoEquiv

/-- **small deformations are represented by near points** -/
theorem lift_near {x₀ : X} {b₀ : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hb₀ : (𝔐.α x₀).IsMarkedDiffeoEquiv b₀)
    {c : ℕ → unitInterval → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hc : ∀ n, TranslationStructure.IsContinuousFamily (c n))
    (h0 : ∀ n, (c n 0).IsMarkedDiffeoEquiv (𝔐.α x₀))
    (hlim : ∀ s : ℕ → unitInterval, Conv (fun n => c n (s n)) b₀) :
    ∃ x : ℕ → X, Tendsto x atTop (𝓝 x₀) ∧ ∀ n, (𝔐.α (x n)).IsMarkedDiffeoEquiv (c n 1) := by
  choose w hwc hw0 hw using fun n => 𝔐.spec.2.2.2.2.2.1 x₀ (c n) (hc n) (h0 n)
  refine ⟨fun n => w n 1, fun O hO => ?_, fun n => hw n 1⟩
  change ∀ᶠ n in atTop, w n 1 ∈ O
  have hF := 𝔐.spec.2.1 b₀
  have hO' : O ∩ ({x | (𝔐.α x).IsMarkedDiffeoEquiv b₀} \ {x₀})ᶜ ∈ 𝓝 x₀ :=
    inter_mem hO ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds hO'
  by_contra hcon
  have hbad : ∃ᶠ n in atTop, w n 1 ∉ O := not_eventually.1 hcon
  have hex : ∀ n, w n 1 ∉ O → ∃ s, w n s ∈ K \ interior K := by
    intro n hn
    by_contra hno
    push Not at hno
    have h1 : IsPreconnected (univ : Set unitInterval) := isPreconnected_univ
    obtain ⟨s, -, hs1, hs2⟩ := h1 (w n ⁻¹' interior K) (w n ⁻¹' Kᶜ)
      (isOpen_interior.preimage (hwc n)) (hKc.isClosed.isOpen_compl.preimage (hwc n))
      (fun s _ => by
        by_cases hs : w n s ∈ K
        · by_contra hh
          exact hno s ⟨hs, fun h => hh (Or.inl h)⟩
        · exact Or.inr hs)
      ⟨0, mem_univ _, by rw [mem_preimage, hw0]; exact mem_interior_iff_mem_nhds.2 hK⟩
      ⟨1, mem_univ _, fun h => hn (hKO h).1⟩
    exact hs2 (interior_subset hs1)
  classical
  let s : ℕ → unitInterval := fun n => if h : ∃ s, w n s ∈ K \ interior K then h.choose else 0
  have hs : ∃ᶠ n in atTop, w n (s n) ∈ K \ interior K := hbad.mono fun n hn => by
    have h := hex n hn
    simp only [s, h, ↓reduceDIte]
    exact h.choose_spec
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop hs
  obtain ⟨k, hk, ψ, hψ, hlk⟩ := (hKc.diff isOpen_interior).tendsto_subseq hh
  have h2 := equiv_limit hlk (((hlim s).subseq hφ.tendsto_atTop).subseq hψ.tendsto_atTop)
    (Eventually.frequently (Eventually.of_forall fun n => hw (φ (ψ n)) (s (φ (ψ n)))))
  have h3 : k = x₀ := by
    by_contra hne
    exact (hKO hk.1).2 ⟨h2, hne⟩
  exact hk.2 (h3 ▸ mem_interior_iff_mem_nhds.2 hK)

/-- **the structures of a linear family are represented near a point that represents one of them**
-/
theorem LinFam.near {a : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {d : ℕ} {η : Fin d → FF 𝔐.S₀} {ε : ℝ}
    {B : (Fin d → ℂ) → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} (h : LinFam a η ε B) {v₀ : Fin d → ℂ}
    (hv₀ : ‖v₀‖ < ε) {x₀ : X} (hx₀ : (𝔐.α x₀).IsMarkedDiffeoEquiv (B v₀)) {w : ℕ → Fin d → ℂ}
    (hw : ∀ n, ‖w n‖ < ε) (hl : Tendsto w atTop (𝓝 v₀)) :
    ∃ x : ℕ → X, Tendsto x atTop (𝓝 x₀) ∧ ∀ n, (𝔐.α (x n)).IsMarkedDiffeoEquiv (B (w n)) := by
  let p : ℕ → unitInterval → Fin d → ℂ := fun n s => v₀ + ((s : ℝ) : ℂ) • (w n - v₀)
  have hp : ∀ n s, ‖p n s‖ < ε := fun n s => by
    have h1 : p n s = (1 - (s : ℝ)) • v₀ + (s : ℝ) • w n := by
      funext i
      simp only [p, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      push_cast; ring
    have h2 : p n s ∈ ball (0 : Fin d → ℂ) ε := by
      rw [h1]
      exact convex_ball (0 : Fin d → ℂ) ε (mem_ball_zero_iff.2 hv₀) (mem_ball_zero_iff.2 (hw n))
        (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    exact mem_ball_zero_iff.1 h2
  obtain ⟨x, hx, hxe⟩ := lift_near hx₀ (c := fun n s => B (p n s))
    (fun n => h.family (by simp only [p]; fun_prop) (hp n))
    (fun n => by simpa [p] using hx₀.symm) (fun s => by
      refine h.conv (fun n => hp n (s n)) hv₀ ?_
      have h3 : Tendsto (fun n => w n - v₀) atTop (𝓝 0) := by
        have := hl.sub_const v₀; rwa [sub_self] at this
      have h4 : Tendsto (fun n => (((s n : ℝ) : ℂ)) • (w n - v₀)) atTop (𝓝 0) := by
        have h5 := h3.norm
        rw [norm_zero] at h5
        refine squeeze_zero_norm (fun n => ?_) h5
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (s n).2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) (s n).2.2
      simpa [p] using h4.const_add v₀)
  exact ⟨x, hx, fun n => by simpa [p] using hxe n⟩

/-- **the periods of near points**, up to an automorphism -/
theorem twist (C : PCh 𝔐 x₀) {y : X} (hy : y ∈ C.U) {x : ℕ → X} (hx : Tendsto x atTop (𝓝 y))
    {b : ℕ → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {b₀ : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hb : Conv b b₀) (h : ∃ᶠ n in atTop, (𝔐.α (x n)).IsMarkedDiffeoEquiv (b n)) :
    ∃ᶠ n in atTop, ∃ f : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C.β y) b₀ 1 f ∧ x n ∈ C.U ∧
      ∀ j, C.E (x n) j = (b n).pathPeriod fun t => f (C.γ j t) := by
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop
    (h.and_eventually (hx.eventually (C.isOpen.mem_nhds hy)))
  have hx' := hx.comp hφ.tendsto_atTop
  have h1 : ∀ n, ∃ f, IsAffineHomeo (C.β (x (φ n))) (b (φ n)) 1 f := fun n =>
    IsAffineHomeo.of_markedDiffeo ((C.eqv _ (hh n).2).trans (hh n).1)
  choose f hf using h1
  obtain ⟨f₀, hf₀, hcc⟩ := limit_aff (C.conv' hy hx' fun n => (hh n).2)
    (hb.subseq hφ.tendsto_atTop) hf (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
  have h2 := Filter.eventually_all.2 fun j => same_of_limit hf hf₀ hcc (C.adm j)
  have h3 : ∃ᶠ n in atTop, ∀ j, SameP 𝔐.p₀ κ (fun t => f n (C.γ j t)) fun t => f₀ (C.γ j t) :=
    h2.frequently.filter_mono (Ultrafilter.of_le atTop)
  refine hφ.tendsto_atTop.frequently (h3.mono fun n hn => ⟨f₀, hf₀, (hh n).2, fun j => ?_⟩)
  rw [C.E_eq (hh n).2, ← period_aff (hf n) (C.adm j).1]
  exact hn j _

end Stratum

end Sec13
end RationalBilliards
