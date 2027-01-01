/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.LSurfacesGeneric
import RationalBilliards.Sec01_Theorems.ConstantOfComponent
import RationalBilliards.Strata.C14_MovedStructures

/-!
# Level covers with a common surface have the same surfaces

Paper v14, tex 219–224, 752–756: `P : StratumPt g κ` is a finite level cover of a component of the
stratum.  A component is determined by one of its surfaces:

* `exists_push`: a change of a structure by a closed form that vanishes near the marked points is
  carried over by an isomorphism to another smooth surface;
* **`exists_same_surface`**: if two level covers have one surface in common, every surface of the
  first is a surface of the second;
* **`lX_one_component`**: a level cover that contains one of the L-shaped surfaces `lX a b`,
  `0 < a, b < 1`, contains all of them: they lie in one component of `H(2)`.

The proof of the second item: the set of common surfaces is open and closed in the first cover,
because in a period chart two surfaces are joined by a segment of structures, and the second cover
has the lifting property for paths of structures (`SurfaceModel.spec`).

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Metric Dynamics Function
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13 Moduli Sat19

section Push

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S]
  {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T]
  {m : ℕ} {κ : Fin m → ℕ} {p : Fin m → S} {q : Fin m → T}
  {a a' : TranslationStructure S p κ} {b : TranslationStructure T q κ}

/-- **a change of the form that vanishes near the marked points is carried over by an
isomorphism** -/
theorem exists_push (hp : Injective p) (hq : Injective q) {Φ : S ≃ₜ T} (h : IsoTS a b Φ) {η : FF S}
    (hη : η ∈ VF p) (ha : cv a' = cv a + η) :
    ∃ b' : TranslationStructure T q κ, cv b' = cv b + push q Φ η := by
  refine exists_of_charts hq fun y => ?_
  by_cases hy : y ∈ range q
  · -- near a marked point nothing changes
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨V, hV, hVo, hiV⟩ := _root_.mem_nhds_iff.1 ((push_mem h hη).2 i)
    obtain ⟨e, e1, e2, e3, e4, e5⟩ := exists_nc hq b (q i)
    refine ⟨e.restrOpen V hVo, ⟨e1, hiV⟩, e2, fun z hz => ?_, e4, e5⟩
    have h1 : push q Φ η z = 0 := hV hz.2
    rw [Pi.add_apply, h1, add_zero]
    exact e3 z hz.1
  · have hx := h.notMem_symm hy
    obtain ⟨e, e1, e2, e3, e4, e5⟩ := exists_nc hp a' (Φ.symm y)
    have ho : IsOpen (range q)ᶜ := isOpen_unmarked q
    refine ⟨(Φ.symm.toOpenPartialHomeomorph.trans e).restrOpen _ ho, ⟨⟨mem_univ _, e1⟩, hy⟩, e2,
      fun z hz => ?_, ?_, ?_⟩
    · obtain ⟨⟨-, hz1⟩, hz2⟩ := hz
      have h1 := (e3 (Φ.symm z) hz1).comp (h.hd_symm hz2)
      rw [ordFun_unmarked hx] at h1
      rw [ordFun_unmarked hy]
      have h2 : (cv a' (Φ.symm z)).comp (dm Φ.symm z) = (cv b + push q Φ η) z := by
        have h3 : push q Φ η z = (η (Φ.symm z)).comp (dm Φ.symm z) := ite_eq_right hz2
        ext1 v
        rw [ha, Pi.add_apply, Pi.add_apply, h3]
        exact congrArg (· + _) (h.symm.form z hz2 v)
      rw [← h2]; exact h1
    · exact e4.comp y (h.smooth_symm.contMDiffAt (ho.mem_nhds hy))
    · have h3 : e.symm 0 = Φ.symm y := by rw [← e2, e.left_inv e1]
      refine ContMDiffAt.comp (0 : ℂ) (g := Φ) (f := e.symm) ?_ e5
      rw [h3]; exact h.smooth.contMDiffAt ((isOpen_unmarked p).mem_nhds hx)

end Push

section Same

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- near every point of the first cover: if the second cover has one of the surfaces, it has all -/
lemma common_near (P₁ P₂ : StratumPt g κ) (x₀ : P₁.X) : ∀ᶠ r : P₁.X × P₁.X in 𝓝 (x₀, x₀),
    (∃ (x₂ : P₂.X) (Φ : P₁.𝔐.S₀ ≃ₜ P₂.𝔐.S₀), IsoTS (P₁.𝔐.α r.1) (P₂.𝔐.α x₂) Φ) →
    ∃ (x₂ : P₂.X) (Φ : P₁.𝔐.S₀ ≃ₜ P₂.𝔐.S₀), IsoTS (P₁.𝔐.α r.2) (P₂.𝔐.α x₂) Φ := by
  obtain ⟨C, -⟩ := exists_pCh P₁.𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) x₀)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) x₀)
  obtain ⟨θ, hθ, hd, -⟩ := exists_dual C
  obtain ⟨ε, B, hB⟩ := exists_linFam P₁.𝔐.spec.1 (C.β x₀) hθ
  have hrep := rep_dual C hθ hd hB
  have h0 : Tendsto (fun x => C.E x - C.E x₀) (𝓝 x₀) (𝓝 0) := by
    have := (C.E_cont C.mem).tendsto.sub_const (C.E x₀)
    rwa [sub_self] at this
  -- a surface near `x₀` is a member of the linear family
  have hnear : ∀ᶠ x in 𝓝 x₀, ∃ v, ‖v‖ < ε ∧ (P₁.𝔐.α x).IsMarkedDiffeoEquiv (B v) := by
    filter_upwards [h0.eventually hrep, h0.eventually (ball_mem_nhds 0 hB.pos), C.Z_E]
      with x a1 a2 a3
    rw [a3] at a1
    exact ⟨_, mem_ball_zero_iff.1 a2, a1⟩
  filter_upwards [(continuous_fst.tendsto (x₀, x₀)).eventually hnear,
    (continuous_snd.tendsto (x₀, x₀)).eventually hnear] with r ⟨v, hv, h1⟩ ⟨w, hw, h2⟩
  rintro ⟨x₂, Φ, hΦ⟩
  obtain ⟨Ψ₁, hΨ₁⟩ := IsoTS.of_equiv h1.symm
  obtain ⟨Ψ₂, hΨ₂⟩ := IsoTS.of_equiv h2
  have h3 := hΨ₁.trans hΦ
  set Ψ := Ψ₁.trans Φ
  -- the segment of structures
  have hseg : ∀ t : unitInterval, ‖v + ((t : ℝ) : ℂ) • (w - v)‖ < ε := fun t => by
    have h4 : v + (t : ℝ) • (w - v) ∈ ball (0 : Fin (abelianPeriodDim g m) → ℂ) ε :=
      (convex_ball _ _).add_smul_sub_mem (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw) t.2
    have h5 : v + ((t : ℝ) : ℂ) • (w - v) = v + (t : ℝ) • (w - v) := by
      congr 1
    rw [h5]; exact mem_ball_zero_iff.1 h4
  have hcv : ∀ t : unitInterval, cv (B (v + ((t : ℝ) : ℂ) • (w - v))) =
      cv (B v) + lin θ (((t : ℝ) : ℂ) • (w - v)) := fun t => by
    rw [hB.cv_eq _ (hseg t), hB.cv_eq _ hv, Sat19.lin_add, add_assoc]
  choose b hb using fun t : unitInterval =>
    exists_push P₁.𝔐.spec.1 P₂.𝔐.spec.1 h3 (lin_mem hθ _) (hcv t)
  have hfam : TranslationStructure.IsContinuousFamily b :=
    Sec13.family (P₂.𝔐.α x₂) (fun i => (push_mem h3 (hθ i)).1)
      (g := fun t : unitInterval => ((t : ℝ) : ℂ) • (w - v))
      ((Complex.continuous_ofReal.comp continuous_subtypeVal).smul continuous_const) fun t => by
        rw [hb t, push_lin]
  obtain ⟨c, -, -, hc⟩ := P₂.𝔐.spec.2.2.2.2.2.1 x₂ b hfam (equiv_of_cv (by
    rw [hb 0]
    simp only [Icc.coe_zero, Complex.ofReal_zero, zero_smul]
    rw [push_lin, lin_zero, add_zero]))
  obtain ⟨Ψ₃, hΨ₃⟩ := IsoTS.of_equiv (hc 1).symm
  have h6 : IsoTS (B w) (b 1) Ψ := by
    have h7 := h3.add (hcv 1) (hb 1)
    have h8 : v + (((1 : unitInterval) : ℝ) : ℂ) • (w - v) = w := by simp
    rwa [h8] at h7
  exact ⟨c 1, _, (hΨ₂.trans h6).trans hΨ₃⟩

/-- **two level covers of components of a stratum with one common surface have the same surfaces**
(tex 219–224, 752–756): they are covers of the same component -/
theorem exists_same_surface (P₁ P₂ : StratumPt g κ) {Φ : P₁.𝔐.S₀ ≃ₜ P₂.𝔐.S₀}
    (h : IsoTS (P₁.𝔐.α (P₁.x : P₁.X)) (P₂.𝔐.α (P₂.x : P₂.X)) Φ) (y₁ : unitAreaLocus P₁.A) :
    ∃ (y₂ : unitAreaLocus P₂.A) (Ψ : P₁.𝔐.S₀ ≃ₜ P₂.𝔐.S₀),
      IsoTS (P₁.𝔐.α (y₁ : P₁.X)) (P₂.𝔐.α (y₂ : P₂.X)) Ψ := by
  let T : Set (unitAreaLocus P₁.A) := {y | ∃ (x₂ : P₂.X) (Φ : P₁.𝔐.S₀ ≃ₜ P₂.𝔐.S₀),
    IsoTS (P₁.𝔐.α (y : P₁.X)) (P₂.𝔐.α x₂) Φ}
  have hnear : ∀ y : unitAreaLocus P₁.A, ∃ O ∈ 𝓝 y, ∀ z ∈ O, ∀ z' ∈ O, z ∈ T → z' ∈ T := by
    intro y
    have h1 := common_near P₁ P₂ (y : P₁.X)
    rw [nhds_prod_eq] at h1
    obtain ⟨Q, hQ, Q', hQ', h2⟩ := Filter.mem_prod_iff.1 h1
    exact ⟨_, continuous_subtypeVal.continuousAt.preimage_mem_nhds (Filter.inter_mem hQ hQ'),
      fun z hz z' hz' h3 => h2 (show ((z : P₁.X), (z' : P₁.X)) ∈ Q ×ˢ Q' from ⟨hz.1, hz'.2⟩) h3⟩
  have hT : IsClopen T := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
      obtain ⟨O, hO, h1⟩ := hnear y
      filter_upwards [hO] with z hz h2
      exact hy (h1 z hz y (mem_of_mem_nhds hO) h2)
    · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      obtain ⟨O, hO, h1⟩ := hnear y
      filter_upwards [hO] with z hz using h1 y (mem_of_mem_nhds hO) z hz hy
  have := P₁.str.connected_unitArea
  have h1 : y₁ ∈ T := by rw [hT.eq_univ ⟨P₁.x, _, _, h⟩]; trivial
  obtain ⟨x₂, Ψ, hΨ⟩ := h1
  have h2 := Sat13.flatArea_iso Ψ hΨ.smooth hΨ.form
  rw [Sat13.flatArea_eq P₁.𝔐, Sat13.flatArea_eq P₂.𝔐, show P₁.A (y₁ : P₁.X) = 1 from y₁.2,
    ENNReal.ofReal_one] at h2
  exact ⟨⟨x₂, ENNReal.ofReal_eq_one.1 h2⟩, Ψ, hΨ⟩

end Same

end Sec13

namespace Generic

open Sat12Com Sat13 Sat18Cnt Sat19 Sec13 Moduli

section Points

variable {g m : ℕ} {κ : Fin m → ℕ} {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀]
  [ConnectedSpace T₀] [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  {q₀ : Fin m → T₀} {β : TranslationStructure T₀ q₀ κ}

/-- "the point `y` is the surface `β`" as an isomorphism of structures -/
lemma realizes_iff (P : StratumPt g κ) (y : P.X) :
    Realizes P.𝔐 y β ↔ ∃ Φ, IsoTS (P.𝔐.α y) β Φ := by
  refine exists_congr fun Φ => ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun x hx v => ?_⟩, fun h =>
    ⟨h.marks, h.smooth, h.smooth_symm, fun x hx v => ?_⟩⟩
  · have e : ![(cv β (Φ x) (dm Φ x v)).re, (cv β (Φ x) (dm Φ x v)).im] =
        ![(cv (P.𝔐.α y) x v).re, (cv (P.𝔐.α y) x v).im] := by
      have e := d x hx v
      rw [TranslationStructure.realCovector_def] at e
      exact e.trans (TranslationStructure.realCovector_def _ _ _)
    exact Complex.ext (congrFun e 0) (congrFun e 1)
  · have e : β.complexCovector (Φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v) =
      (P.𝔐.α y).complexCovector x v := h.form x hx v
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e]

/-- **if two level covers have the surface `β` in common, every surface `β'` of the first is one of
the second** -/
theorem realizes_transfer {T₁ : Type} [TopologicalSpace T₁] [T2Space T₁] [CompactSpace T₁]
    [ConnectedSpace T₁] [ChartedSpace ℂ T₁] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₁]
    {q₁ : Fin m → T₁} {β' : TranslationStructure T₁ q₁ κ} {P₁ P₂ : StratumPt g κ}
    {y₁ z₁ : unitAreaLocus P₁.A} {y₂ : unitAreaLocus P₂.A} (h₁ : Realizes P₁.𝔐 (y₁ : P₁.X) β)
    (h₂ : Realizes P₂.𝔐 (y₂ : P₂.X) β) (h : Realizes P₁.𝔐 (z₁ : P₁.X) β') :
    ∃ z₂ : unitAreaLocus P₂.A, Realizes P₂.𝔐 (z₂ : P₂.X) β' := by
  obtain ⟨Φ₁, k₁⟩ := (realizes_iff P₁ _).1 h₁
  obtain ⟨Φ₂, k₂⟩ := (realizes_iff P₂ _).1 h₂
  obtain ⟨Φ, k⟩ := (realizes_iff P₁ _).1 h
  obtain ⟨z₂, Ψ, hΨ⟩ := exists_same_surface { P₁ with x := y₁ } { P₂ with x := y₂ }
    (k₁.trans k₂.symm) z₁
  exact ⟨z₂, (realizes_iff P₂ _).2 ⟨_, hΨ.symm.trans k⟩⟩

end Points

/-- **the L-shaped surfaces lie in one component of `H(2)`** (tex 370–381).  A level cover `P` that
contains the L-shaped surface `lX a b` of area one, for one pair `0 < a, b < 1`, contains `lX a' b'`
for all `0 < a', b' < 1`. -/
theorem lX_one_component {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    {P : StratumPt 2 (lX ha ha1 hb hb1).κ} (hP : P.IsPt (lX ha ha1 hb hb1)) {a' b' : ℝ}
    (ha' : 0 < a') (ha1' : a' < 1) (hb' : 0 < b') (hb1' : b' < 1) :
    ∃ y : unitAreaLocus P.A, StratumPt.IsPt (lX ha' ha1' hb' hb1') (P.at y) := by
  let S : Set lParams := {z | ∃ y : unitAreaLocus P.A,
    Realizes P.𝔐 (y : P.X) (LSurf.lSurf (lE z.1)).β}
  have hnear : ∀ z : lParams, ∃ O ∈ 𝓝 z, ∀ w ∈ O, ∀ w' ∈ O, w ∈ S → w' ∈ S := by
    rintro ⟨z, hz⟩
    obtain ⟨ρ, hρ, e, -, hnb⟩ := (lE z).exists_nearby
    refine ⟨_, continuous_subtypeVal.continuousAt.preimage_mem_nhds (eventually_near hz hρ),
      fun w hw w' hw' ⟨y, hy⟩ => ?_⟩
    obtain ⟨y₁, -, -, h1⟩ := hnb _ hw.2.1 hw.2.2 (ar_lE hw.1)
    obtain ⟨y₂, -, -, h2⟩ := hnb _ hw'.2.1 hw'.2.2 (ar_lE hw'.1)
    exact realizes_transfer (P₁ := (lE z).lCover y₁) (P₂ := P) (y₁ := y₁) (z₁ := y₂) (y₂ := y)
      h1 hy h2
  have hS : IsClopen S := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
      obtain ⟨O, hO, h1⟩ := hnear y
      filter_upwards [hO] with z hz h2
      exact hy (h1 z hz y (mem_of_mem_nhds hO) h2)
    · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      obtain ⟨O, hO, h1⟩ := hnear y
      filter_upwards [hO] with z hz using h1 y (mem_of_mem_nhds hO) z hz hy
  have hc : PreconnectedSpace lParams :=
    Subtype.preconnectedSpace (isPreconnected_Ioo.prod isPreconnected_Ioo)
  have h₀ : (a, b) ∈ lParams := ⟨⟨ha, ha1⟩, hb, hb1⟩
  have h₁ : (a', b') ∈ lParams := ⟨⟨ha', ha1'⟩, hb', hb1'⟩
  have hSu : S = univ := hS.eq_univ ⟨⟨(a, b), h₀⟩, P.x, by
    show Realizes P.𝔐 (P.x : P.X) (LSurf.lSurf (lE (a, b))).β
    rw [lE_eq h₀]; exact hP⟩
  obtain ⟨y, hy⟩ : (⟨(a', b'), h₁⟩ : lParams) ∈ S := by rw [hSu]; trivial
  refine ⟨y, ?_⟩
  change Realizes P.𝔐 (y : P.X) (LSurf.lSurf (lE (a', b'))).β at hy
  rw [lE_eq h₁] at hy
  exact hy

end Generic
end RationalBilliards
