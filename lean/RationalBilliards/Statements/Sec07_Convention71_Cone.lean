/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec07_Convention71_Lemmas72_77

/-!
# Convention 7.1 in the cone

"This also works in the cone when straight interpolation leaves the area-one locus" (tex 2196–2198).

* `Setting.ConeMt`: the marked cover of the cone `{r x : r > 0, x ∈ M}` over `M`; `devC` its
  developed rows, `prC` its projection;
* `isLocalHomeomorph_devC`: `devC` is a local homeomorphism onto the pairs of rows of positive area,
  so that the cone has the conical period charts (tex 2187–2189);
* `convention_7_1_cone`, `convention_7_1_cone_lift`: the continuation rule in the cone;
* `convention_7_1_cone_segment`: the case of a straight segment of rows.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover

/-! ### The rule for a continuous map to a Hausdorff space -/

section Rule

variable {T E : Type*} [TopologicalSpace T]

/-- a path whose image under `f` stays in the image of `K` stays in `K` -/
theorem continuation_rule [T2Space T] {f : T → E} {O K : Set T} (hO : IsOpen O) (hinj : InjOn f O)
    (hK : IsCompact K) (hKO : K ⊆ O) {σ : ℝ → T} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hσ : ContinuousOn σ (Icc 0 t₀)) (h0 : σ 0 ∈ K) (hdev : ∀ t ∈ Icc 0 t₀, f (σ t) ∈ f '' K) :
    ∀ t ∈ Icc 0 t₀, σ t ∈ K ∧ ∀ p ∈ O, f p = f (σ t) → σ t = p := by
  have hU : ∀ t ∈ Icc 0 t₀, σ t ∈ O → σ t ∈ K := fun t ht h => by
    obtain ⟨k, hk, hkd⟩ := hdev t ht
    rwa [← hinj (hKO hk) h hkd]
  have him : IsPreconnected (σ '' Icc 0 t₀) := isPreconnected_Icc.image σ hσ
  have h1 : σ '' Icc 0 t₀ ⊆ O := by
    refine (isPreconnected_iff_subset_of_disjoint.1 him O Kᶜ hO hK.isClosed.isOpen_compl
      (fun p _ => ?_) ?_).resolve_right fun h => h ⟨0, ⟨le_rfl, ht₀⟩, rfl⟩ h0
    · by_cases hp : p ∈ K
      exacts [Or.inl (hKO hp), Or.inr hp]
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, ht, rfl⟩, h2, h3⟩
      exact h3 (hU t ht h2)
  have key : ∀ t ∈ Icc 0 t₀, σ t ∈ K := fun t ht => hU t ht (h1 ⟨t, ht, rfl⟩)
  exact fun t ht => ⟨key t ht, fun p hp h => (hinj (hKO (key t ht)) hp h.symm)⟩

/-- a path in the image of `K` is the image of a path in `K` -/
theorem continuation_lift [TopologicalSpace E] [T2Space E] {f : T → E} (hf : Continuous f)
    {K : Set T} (hK : IsCompact K) (hinj : InjOn f K) {t₀ : ℝ} {c : ℝ → E}
    (hc : ContinuousOn c (Icc 0 t₀)) (hcK : ∀ t ∈ Icc 0 t₀, c t ∈ f '' K) {p : T}
    (hp : p ∈ K) (hp0 : f p = c 0) (ht₀ : 0 ≤ t₀) :
    ∃ σ : ℝ → T, ContinuousOn σ (Icc 0 t₀) ∧ σ 0 = p ∧
      ∀ t ∈ Icc 0 t₀, σ t ∈ K ∧ f (σ t) = c t := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : IsClosedEmbedding (K.domRestrict f) :=
    (hf.comp continuous_subtypeVal).isClosedEmbedding fun a b h => Subtype.ext (hinj a.2 b.2 h)
  have : Nonempty T := ⟨p⟩
  choose! k hk using hcK
  let s : ℝ → K := fun t => if h : t ∈ Icc 0 t₀ then ⟨k t, (hk t h).1⟩ else ⟨p, hp⟩
  have hs : ∀ t ∈ Icc 0 t₀, f (s t) = c t := fun t ht => by
    simp only [s, dite_eq_left ht]; exact (hk t ht).2
  have h0 : (0 : ℝ) ∈ Icc 0 t₀ := ⟨le_rfl, ht₀⟩
  refine ⟨fun t => (s t : T), ?_, hinj (s 0).2 hp (by rw [hs 0 h0, hp0]),
    fun t ht => ⟨(s t).2, hs t ht⟩⟩
  refine continuous_subtypeVal.comp_continuousOn (hemb.isInducing.continuousOn_iff.2 ?_)
  exact hc.congr fun t ht => hs t ht

end Rule

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) **the marked cover of the cone over `M`**: the points `r p`, `r > 0`, `p` in the marked
cover of `M` -/
abbrev ConeMt : Type := {r : ℝ // 0 < r} × S.I.G.Mt

/-- (D) the projection `r p ↦ r · pr p` to the space of all areas -/
noncomputable def prC (q : S.ConeMt) : S.P.X := q.1 • (S.I.G.pr q.2 : S.P.X)

/-- the image is the cone over `M = supp μ` -/
theorem range_prC : range S.prC =
    {x : S.P.X | ∃ (r : {r : ℝ // 0 < r}) (y : unitAreaLocus S.P.A), y ∈ S.μ.support ∧
      x = r • (y : S.P.X)} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, S.I.G.pr q.2, S.I.G.pr_mem q.2, rfl⟩
  · rintro ⟨r, y, hy, rfl⟩
    obtain ⟨p, rfl⟩ := S.I.G.pr_surj y hy
    exact ⟨(r, p), rfl⟩

/-- (D) the pairs of row vectors `V × V` -/
abbrev Rows : Type := (Fin S.I.G.V.dV → ℝ) × (Fin S.I.G.V.dV → ℝ)

/-- (D) **the developed rows in the cone**: `r (x, y)` -/
noncomputable def devC (q : S.ConeMt) : S.Rows := (q.1 : ℝ) • S.I.G.dev q.2

theorem continuous_devC : Continuous S.devC :=
  (continuous_subtypeVal.comp continuous_fst).smul (S.I.G.dev_cont.comp continuous_snd)

theorem area_smul (c : ℝ) (v : S.Rows) :
    S.I.G.V.Ωf (c • v).1 (c • v).2 = c ^ 2 * S.I.G.V.Ωf v.1 v.2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- the area of `r p` is `r²` -/
theorem devC_area (q : S.ConeMt) : S.I.G.V.Ωf (S.devC q).1 (S.devC q).2 = (q.1 : ℝ) ^ 2 := by
  rw [devC, S.area_smul, S.I.G.dev_area, mul_one]

/-- on the area-one locus the developed rows are those of the marked cover -/
theorem devC_one (p : S.I.G.Mt) : S.devC (⟨1, one_pos⟩, p) = S.I.G.dev p := by
  simp [devC]

/-- (D) the pairs of rows of positive area -/
def PosRows : Set S.Rows := {v | 0 < S.I.G.V.Ωf v.1 v.2}

theorem continuous_area : Continuous fun v : S.Rows => S.I.G.V.Ωf v.1 v.2 := by
  simp only [VModel.Ωf_apply]
  have h1 : Continuous fun v : Fin S.I.G.V.dV → ℝ => S.I.G.V.absP v :=
    S.I.G.V.absP.continuous_of_finiteDimensional
  exact (h1.comp continuous_fst).dotProduct (continuous_const.matrix_mulVec
    (h1.comp continuous_snd))

theorem area_normalize {v : S.Rows} (h : v ∈ S.PosRows) :
    S.I.G.V.Ωf ((Real.sqrt (S.I.G.V.Ωf v.1 v.2))⁻¹ • v).1
      ((Real.sqrt (S.I.G.V.Ωf v.1 v.2))⁻¹ • v).2 = 1 := by
  have h' : 0 < S.I.G.V.Ωf v.1 v.2 := h
  rw [S.area_smul, inv_pow, Real.sq_sqrt h'.le, inv_mul_cancel₀ h'.ne']

/-- (D) polar coordinates in the rows of positive area: `(r, (x, y)) ↦ (r x, r y)`,
`Ω(x, y) = 1` -/
noncomputable def polar :
    {r : ℝ // 0 < r} × {q : S.Rows // S.I.G.V.Ωf q.1 q.2 = 1} ≃ₜ S.PosRows where
  toFun z := ⟨(z.1 : ℝ) • (z.2 : S.Rows), (mul_pos (pow_pos z.1.2 2)
    (z.2.2.symm ▸ one_pos)).trans_eq (S.area_smul _ _).symm⟩
  invFun v := (⟨Real.sqrt (S.I.G.V.Ωf v.1.1 v.1.2), Real.sqrt_pos.2 v.2⟩,
    ⟨(Real.sqrt (S.I.G.V.Ωf v.1.1 v.1.2))⁻¹ • v.1, S.area_normalize v.2⟩)
  left_inv z := by
    have hr := z.1.2
    have e : Real.sqrt (S.I.G.V.Ωf ((z.1 : ℝ) • (z.2 : S.Rows)).1
        ((z.1 : ℝ) • (z.2 : S.Rows)).2) = z.1 := by
      rw [S.area_smul, z.2.2, mul_one, Real.sqrt_sq hr.le]
    refine Prod.ext (Subtype.ext e) (Subtype.ext ?_)
    show (Real.sqrt _)⁻¹ • ((z.1 : ℝ) • (z.2 : S.Rows)) = z.2
    rw [e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv v := by
    have h : 0 < Real.sqrt (S.I.G.V.Ωf v.1.1 v.1.2) := Real.sqrt_pos.2 v.2
    refine Subtype.ext ?_
    show Real.sqrt _ • ((Real.sqrt _)⁻¹ • v.1) = v.1
    rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  continuous_toFun := ((continuous_subtypeVal.comp continuous_fst).smul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous fun v : S.PosRows => Real.sqrt (S.I.G.V.Ωf v.1.1 v.1.2) :=
      Real.continuous_sqrt.comp (S.continuous_area.comp continuous_subtypeVal)
    exact (h1.subtype_mk _).prodMk (((h1.inv₀ fun v =>
      (Real.sqrt_pos.2 v.2).ne').smul continuous_subtypeVal).subtype_mk _)

/-- **conical period charts** (tex 2187–2189): the developed rows are local coordinates of the cone
with values in the rows of positive area -/
theorem isLocalHomeomorph_devC : IsLocalHomeomorph fun q : S.ConeMt =>
    (⟨S.devC q, by
      show 0 < S.I.G.V.Ωf _ _
      rw [S.devC_area]; exact pow_pos q.1.2 2⟩ : S.PosRows) := by
  have h1 : IsLocalHomeomorph fun q : S.ConeMt => ((q.1, ⟨S.I.G.dev q.2, S.I.G.dev_area q.2⟩) :
      {r : ℝ // 0 < r} × {q : S.Rows // S.I.G.V.Ωf q.1 q.2 = 1}) := by
    intro q
    obtain ⟨E, hqE, hE⟩ := S.I.G.dev_local q.2
    refine ⟨(OpenPartialHomeomorph.refl _).prod E, ⟨mem_univ _, hqE⟩, ?_⟩
    funext q'
    exact Prod.ext rfl (congrFun hE q'.2)
  exact S.polar.isLocalHomeomorph.comp h1

/-- **Convention 7.1 in the cone** (tex 2191–2198): "If a straight segment, or another prescribed
path, in a starting chart has developed images strictly inside the enlarged terminal chart with the
original flat matrix, then it stays in that chart with this matrix. Otherwise, follow the path to
its first exit, using the inverse chart on the closed inner region. This also works in the cone when
straight interpolation leaves the area-one locus."

As `Setting.convention_7_1`, for paths `σ` in the marked cover of the cone, `O` an open set of the
cone on which the developed rows `devC` are injective and `K ⊂ O` its closed inner region. -/
theorem convention_7_1_cone {O K : Set S.ConeMt} (hO : IsOpen O) (hinj : InjOn S.devC O)
    (hK : IsCompact K) (hKO : K ⊆ O) {σ : ℝ → S.ConeMt} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hσ : ContinuousOn σ (Icc 0 t₀)) (h0 : σ 0 ∈ K)
    (hdev : ∀ t ∈ Icc 0 t₀, S.devC (σ t) ∈ S.devC '' K) :
    ∀ t ∈ Icc 0 t₀, σ t ∈ K ∧ ∀ p ∈ O, S.devC p = S.devC (σ t) → σ t = p :=
  continuation_rule hO hinj hK hKO ht₀ hσ h0 hdev

/-- **Convention 7.1 in the cone, the inverse chart on the closed inner region**: a developed path
in the image of `K` is followed from every start in `K`. -/
theorem convention_7_1_cone_lift {K : Set S.ConeMt} (hK : IsCompact K) (hinj : InjOn S.devC K)
    {t₀ : ℝ} {c : ℝ → S.Rows} (hc : ContinuousOn c (Icc 0 t₀))
    (hcK : ∀ t ∈ Icc 0 t₀, c t ∈ S.devC '' K) {p : S.ConeMt} (hp : p ∈ K) (hp0 : S.devC p = c 0)
    (ht₀ : 0 ≤ t₀) : ∃ σ : ℝ → S.ConeMt, ContinuousOn σ (Icc 0 t₀) ∧ σ 0 = p ∧
      ∀ t ∈ Icc 0 t₀, σ t ∈ K ∧ S.devC (σ t) = c t :=
  continuation_lift S.continuous_devC hK hinj hc hcK hp hp0 ht₀

/-- **Convention 7.1 in the cone, for a straight segment**: if `p` is a point of area one and the
segment from its rows to the rows `v` (in general not of area one in between) lies in the developed
image of the closed inner region `K`, then it is the developed image of a unique path in `K`
starting at `p`; the area of the point at the time `t` is `Ω` of the rows there. -/
theorem convention_7_1_cone_segment {K : Set S.ConeMt} (hK : IsCompact K) (hinj : InjOn S.devC K)
    {p : S.I.G.Mt} (hp : ((⟨1, one_pos⟩, p) : S.ConeMt) ∈ K) {v : S.Rows}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • S.I.G.dev p + t • v ∈ S.devC '' K) :
    ∃ σ : ℝ → S.ConeMt, ContinuousOn σ (Icc 0 1) ∧ σ 0 = (⟨1, one_pos⟩, p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ K ∧ S.devC (σ t) = (1 - t) • S.I.G.dev p + t • v ∧
        ((σ t).1 : ℝ) ^ 2 = S.I.G.V.Ωf ((1 - t) • S.I.G.dev p + t • v).1
          ((1 - t) • S.I.G.dev p + t • v).2) ∧
      ∀ σ' : ℝ → S.ConeMt, (∀ t ∈ Icc (0 : ℝ) 1, σ' t ∈ K ∧
        S.devC (σ' t) = (1 - t) • S.I.G.dev p + t • v) → EqOn σ' σ (Icc 0 1) := by
  obtain ⟨σ, h1, h2, h3⟩ := S.convention_7_1_cone_lift hK hinj
    (c := fun t => (1 - t) • S.I.G.dev p + t • v) (by fun_prop) hseg hp
    (by rw [S.devC_one]; simp) zero_le_one
  refine ⟨σ, h1, h2, fun t ht => ⟨(h3 t ht).1, (h3 t ht).2, ?_⟩, fun σ' h' t ht => ?_⟩
  · rw [← S.devC_area, (h3 t ht).2]
  · exact hinj (h' t ht).1 (h3 t ht).1 ((h' t ht).2.trans (h3 t ht).2.symm)

end Setting

end Sat21
end RationalBilliards
