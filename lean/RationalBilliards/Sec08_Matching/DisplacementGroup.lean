/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartInterface
import RationalBilliards.Sec07_Leaves.L717_FromDiscreteness

/-!
# The group of Lemma 7.17 and the bounded list of displacements

`GPar Q`: the group `𝒢` of tex 2709–2712 in parameters `(r, a, e, w)`; an element fixes the ray of
`Θ` exactly when it preserves it in the sense of Lemma 7.17 (`smul_ray_eq_iff`). With it the
bounded list of displacements of Lemma 8.8 (tex 3398–3467).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal CompactlySupported MatrixGroups

namespace RationalBilliards
namespace StageForecastV3

open StageChartsV2

section Group

variable (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- the group `𝒢` of Lemma 7.17 -/
def GPar : Type := {p : ℝ × ℝ × ℝ × Q // p.2.1 ≠ 0}

variable {Q}

instance : TopologicalSpace (GPar Q) := instTopologicalSpaceSubtype
noncomputable instance : MetricSpace (GPar Q) := Subtype.metricSpace

lemma gMul_ne (p q : GPar Q) : (gMul p.1 q.1).2.1 ≠ 0 := mul_ne_zero p.2 q.2

noncomputable instance : Group (GPar Q) where
  mul p q := ⟨gMul p.1 q.1, gMul_ne p q⟩
  one := ⟨gOne, one_ne_zero⟩
  inv p := ⟨gInv p.1, inv_ne_zero p.2⟩
  mul_assoc p q r := Subtype.ext <| gLin_injective <| by
    change gLin (gMul (gMul p.1 q.1) r.1) = gLin (gMul p.1 (gMul q.1 r.1))
    simp only [gLin_gMul, mul_assoc]
  one_mul p := Subtype.ext <| gLin_injective <| by
    change gLin (gMul gOne p.1) = gLin p.1
    rw [gLin_gMul, gLin_gOne, one_mul]
  mul_one p := Subtype.ext <| gLin_injective <| by
    change gLin (gMul p.1 gOne) = gLin p.1
    rw [gLin_gMul, gLin_gOne, mul_one]
  inv_mul_cancel p := Subtype.ext <| gLin_injective <| by
    change gLin (gMul (gInv p.1) p.1) = gLin gOne
    rw [gLin_gMul, gLin_gInv_mul p.2, gLin_gOne]

@[simp] lemma GPar.coe_mul (p q : GPar Q) : (p * q).1 = gMul p.1 q.1 := rfl
@[simp] lemma GPar.coe_one : (1 : GPar Q).1 = gOne := rfl
@[simp] lemma GPar.coe_inv (p : GPar Q) : p⁻¹.1 = gInv p.1 := rfl

lemma continuous_gMul :
    Continuous fun y : (ℝ × ℝ × ℝ × Q) × (ℝ × ℝ × ℝ × Q) => gMul y.1 y.2 := by
  unfold gMul; fun_prop

instance : IsTopologicalGroup (GPar Q) where
  continuous_mul := by
    refine continuous_induced_rng.2 ?_
    exact continuous_gMul.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact (continuousAt_gInv p.2).comp continuous_subtypeVal.continuousAt

/-- `𝒢` acts on the quotient coordinates `(h, t, z)` -/
noncomputable instance : MulAction (GPar Q) (ℝ × ℝ × Q) where
  smul p x := gAct p.1 x
  one_smul x := gAct_gOne x
  mul_smul p q x := gAct_gMul p.1 q.1 x

lemma GPar.smul_def (p : GPar Q) (x : ℝ × ℝ × Q) : p • x = gAct p.1 x := rfl

end Group

section Rays

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [MeasurableSpace Q] [BorelSpace Q]

/-- two measures span the same ray -/
def RayRel (μ ν : Measure (ℝ × ℝ × Q)) : Prop := ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • ν

variable (Q) in
/-- the setoid of rays -/
def raySetoid : Setoid (Measure (ℝ × ℝ × Q)) where
  r := RayRel
  iseqv := by
    refine ⟨fun μ => ⟨1, one_ne_zero, ENNReal.one_ne_top, (one_smul _ _).symm⟩, ?_, ?_⟩
    · rintro μ ν ⟨c, hc0, hct, rfl⟩
      refine ⟨c⁻¹, ENNReal.inv_ne_zero.2 hct, ENNReal.inv_ne_top.2 hc0, ?_⟩
      rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
    · rintro μ ν η ⟨c, hc0, hct, rfl⟩ ⟨c', hc0', hct', rfl⟩
      exact ⟨c * c', mul_ne_zero hc0 hc0', ENNReal.mul_ne_top hct hct', by rw [smul_smul]⟩

variable (Q) in
/-- rays: measures up to a positive finite scalar -/
def RayQ : Type := Quotient (raySetoid Q)

/-- the ray of a measure -/
def ray (Θ : Measure (ℝ × ℝ × Q)) : RayQ Q := Quotient.mk (raySetoid Q) Θ

lemma measurable_gAct' (p : ℝ × ℝ × ℝ × Q) : Measurable (gAct p) :=
  (continuous_gAct p).measurable

/-- `𝒢` acts on rays by push-forward -/
noncomputable instance : MulAction (GPar Q) (RayQ Q) where
  smul p := Quotient.map (fun Θ => Θ.map (gAct p.1)) (by
    rintro μ ν ⟨c, hc0, hct, rfl⟩
    exact ⟨c, hc0, hct, Measure.map_smul _ (measurable_gAct' p.1).aemeasurable⟩)
  one_smul θ := by
    induction θ using Quotient.inductionOn with
    | h Θ =>
      change Quotient.mk _ (Θ.map (gAct gOne)) = Quotient.mk _ Θ
      have e : gAct (gOne : ℝ × ℝ × ℝ × Q) = id := funext gAct_gOne
      rw [e, Measure.map_id]
  mul_smul p q θ := by
    induction θ using Quotient.inductionOn with
    | h Θ =>
      change Quotient.mk _ (Θ.map (gAct (gMul p.1 q.1))) =
        Quotient.mk _ ((Θ.map (gAct q.1)).map (gAct p.1))
      rw [Measure.map_map (measurable_gAct' _) (measurable_gAct' _)]
      congr 2
      exact funext fun x => gAct_gMul _ _ x

lemma smul_ray (p : GPar Q) (Θ : Measure (ℝ × ℝ × Q)) :
    p • ray Θ = ray (Θ.map (gAct p.1)) := rfl

/-- **a group element fixes the ray of `Θ` iff it preserves the ray in the sense of
`PreservesRay`** -/
theorem smul_ray_eq_iff (p : GPar Q) (Θ : Measure (ℝ × ℝ × Q)) :
    p • ray Θ = ray Θ ↔ PreservesRay Θ (gAct p.1) := by
  rw [smul_ray]
  exact Quotient.eq (r := raySetoid Q)

omit [MeasurableSpace Q] [BorelSpace Q] in
lemma closedBall_one_mem_nhds {r : ℝ} (hr : 0 < r) :
    closedBall (1 : GPar Q) r ∈ 𝓝 (1 : GPar Q) := closedBall_mem_nhds _ hr

/-- **`LocSymBall` gives the origin-fixing neighbourhood** for the action of `𝒢` on rays and on
the quotient coordinates with origin `0`: every element of the closed ball of radius `r` about the
identity that fixes the ray fixes the origin. -/
theorem fix_of_locSymBall {Θ : Measure (ℝ × ℝ × Q)} {r : ℝ} (h : LocSymBall Θ r)
    (g : GPar Q) (hg : g ∈ closedBall (1 : GPar Q) r) (hgθ : g • ray Θ = ray Θ) :
    g • (0 : ℝ × ℝ × Q) = 0 :=
  h g.1 hg ((smul_ray_eq_iff g Θ).1 hgθ)

end Rays

section Displacement

variable {X Ξ Θ Y 𝒢 : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace Ξ]
  [TopologicalSpace Y] [FirstCountableTopology Y]
  [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [MulAction 𝒢 Θ] [MulAction 𝒢 Ξ]

/-- **The list of displacements, with the rays given through compact data.** The pair of prescaled
rays is a function `rr y` of a datum `y` ranging over a compact set `KY` of a first countable space
(the retained compact set of points, "Take a compact subset ... by inner regularity", tex
3361–3364); no topology on the rays themselves is needed. The proof is by compactness. -/
theorem displacement_list_data (L : X → 𝒢) (hL : Continuous L) (π : X → Ξ) (hπ : Continuous π)
    (o : Ξ) (rr : Y → Θ × Θ) {KY : Set Y} (hKY : IsCompact KY)
    (hfix : ∃ 𝒩 ∈ 𝓝 (1 : 𝒢), ∀ y ∈ KY, ∀ g ∈ 𝒩, g • (rr y).2 = (rr y).2 → g • o = o)
    {E V : Type*} (l : Filter E) [l.IsCountablyGenerated] (W : E → V → Set X)
    (dat : V → Y) (hdat : ∀ v, dat v ∈ KY)
    (hlim : ∀ (e : ℕ → E) (v : ℕ → V) (x : ℕ → X) (x₀ : X) (y₀ : Y),
      Tendsto e atTop l → (∀ n, x n ∈ W (e n) (v n)) → Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n => dat (v n)) atTop (𝓝 y₀) →
      L x₀ • (rr y₀).1 = (rr y₀).2 ∧ L x₀ • π x₀ = o) :
    ∃ M₀ : ℕ, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ e in l, ∀ v : V, ∃ S : Finset Ξ, S.card ≤ M₀ ∧
      ∀ x ∈ W e v, ∃ ξ ∈ S, dist (π x) ξ < ζ := by
  classical
  obtain ⟨𝒩, h𝒩, hfix⟩ := hfix
  obtain ⟨δ, hδ, hδ𝒩⟩ := exists_dist_lt_mem_of_continuous hL h𝒩
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_univ (X := X)).finite_cover_balls (by positivity :
    (0 : ℝ) < δ / 3)
  refine ⟨ht.toFinset.card, fun ζ hζ => ?_⟩
  have hpiece : ∀ c ∈ t, ∀ᶠ e in l, ∀ v : V, ∀ x ∈ W e v, ∀ x' ∈ W e v,
      x ∈ closedBall c (δ / 3) → x' ∈ closedBall c (δ / 3) →
      dist (π x) (π x') < ζ := by
    intro c _
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨e, he, hfail⟩ := exists_seq_forall_of_frequently hcon
    have hex : ∀ n, ∃ v : V, ∃ x ∈ W (e n) v, ∃ x' ∈ W (e n) v,
        x ∈ closedBall c (δ / 3) ∧ x' ∈ closedBall c (δ / 3) ∧
        ζ ≤ dist (π x) (π x') := by
      intro n
      have h := hfail n
      push Not at h
      obtain ⟨v, x, hx, x', hx', h1, h2, h3⟩ := h
      exact ⟨v, x, hx, x', hx', h1, h2, h3⟩
    choose v x hxW x' hx'W hxc hx'c hfar using hex
    have hmem : ∀ n, ((x n, x' n), dat (v n)) ∈ (univ ×ˢ univ) ×ˢ KY :=
      fun n => ⟨⟨mem_univ _, mem_univ _⟩, hdat _⟩
    obtain ⟨⟨⟨x₀, x₀'⟩, y₀⟩, ⟨-, hy₀⟩, φ, hφ, hlim'⟩ :=
      ((isCompact_univ.prod isCompact_univ).prod hKY).tendsto_subseq hmem
    have hx₀ : Tendsto (x ∘ φ) atTop (𝓝 x₀) :=
      ((continuous_fst.comp continuous_fst).tendsto _).comp hlim'
    have hx₀' : Tendsto (x' ∘ φ) atTop (𝓝 x₀') :=
      ((continuous_snd.comp continuous_fst).tendsto _).comp hlim'
    have hy : Tendsto (fun n => dat (v (φ n))) atTop (𝓝 y₀) :=
      (continuous_snd.tendsto _).comp hlim'
    have heφ := he.comp hφ.tendsto_atTop
    obtain ⟨h1, h2⟩ := hlim (e ∘ φ) (v ∘ φ) (x ∘ φ) x₀ y₀ heφ (fun n => hxW _) hx₀ hy
    obtain ⟨h1', h2'⟩ := hlim (e ∘ φ) (v ∘ φ) (x' ∘ φ) x₀' y₀ heφ (fun n => hx'W _) hx₀' hy
    have hc₀ : dist x₀ c ≤ δ / 3 :=
      le_of_tendsto ((continuous_id.dist continuous_const).tendsto x₀ |>.comp hx₀)
        (Eventually.of_forall fun n => hxc (φ n))
    have hc₀' : dist x₀' c ≤ δ / 3 :=
      le_of_tendsto ((continuous_id.dist continuous_const).tendsto x₀' |>.comp hx₀')
        (Eventually.of_forall fun n => hx'c (φ n))
    have hdist : dist x₀ x₀' < δ := by
      have := dist_triangle_right x₀ x₀' c
      linarith
    have hg𝒩 := hδ𝒩 x₀ x₀' hdist
    have hgθ : (L x₀' * (L x₀)⁻¹) • (rr y₀).2 = (rr y₀).2 := by
      conv_lhs => rw [mul_smul, ← h1, inv_smul_smul, h1']
    have hgo := hfix y₀ hy₀ _ hg𝒩 hgθ
    have hξ : π x₀ = π x₀' := by
      have h3 : L x₀' • π x₀ = L x₀' • π x₀' := by
        rw [h2', ← hgo, mul_smul, ← h2, inv_smul_smul]
      exact smul_left_cancel _ h3
    have hfar' : ζ ≤ dist (π x₀) (π x₀') :=
      ge_of_tendsto (((hπ.tendsto x₀).comp hx₀).dist ((hπ.tendsto x₀').comp hx₀'))
        (Eventually.of_forall fun n => hfar (φ n))
    rw [hξ, dist_self] at hfar'
    linarith
  have hall : ∀ᶠ e in l, ∀ c ∈ t, ∀ v : V, ∀ x ∈ W e v, ∀ x' ∈ W e v,
      x ∈ closedBall c (δ / 3) → x' ∈ closedBall c (δ / 3) →
      dist (π x) (π x') < ζ := (ht.eventually_all).2 hpiece
  filter_upwards [hall] with e he v
  let f : X → Ξ := fun c =>
    if h : (W e v ∩ closedBall c (δ / 3)).Nonempty then π h.some else o
  refine ⟨ht.toFinset.image f, Finset.card_image_le, fun x hx => ?_⟩
  obtain ⟨c, hct, hxc⟩ : ∃ c ∈ t, x ∈ ball c (δ / 3) := by
    simpa using hcov (mem_univ x)
  have hne : (W e v ∩ closedBall c (δ / 3)).Nonempty :=
    ⟨x, hx, ball_subset_closedBall hxc⟩
  refine ⟨f c, Finset.mem_image.2 ⟨c, ht.mem_toFinset.2 hct, rfl⟩, ?_⟩
  simp only [f, hne, ↓reduceDIte]
  exact he c hct v x hx _ hne.some_mem.1 (ball_subset_closedBall hxc) hne.some_mem.2

end Displacement

section Retention

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [MeasurableSpace Q] [BorelSpace Q]

/-- **The bounded list of displacements from the retained identity neighbourhoods** (Lemma 8.8,
steps "The retained set" and "A bounded list of possible displacements", tex 3353–3467): the group
`𝒢 = GPar Q` acting on rays (`RayQ`) and on the quotient coordinates with origin `0`; the uniform
origin-fixing neighbourhood (`hfix`) is the closed ball of radius `r` given by `LocSymBall` at the
second prescaled rays of all retained data (the output of the retention).

Hypotheses:
* `X, L, hL, π, hπ` (D): the compact parameter range of `(ξ, γ₁, γ₂)` with sign tags and the
  continuous map `𝖫 = 𝒟_{γ₂}⁻¹ 𝖢 𝒟_{γ₁}` ("Subdivide the compact parameter range ...").
* `Y, KY, hKY, dat, hdat` (D): "Take a compact subset ... by inner regularity" (tex 3361–3364): the
  witnesses' data lie in a compact retained set.
* `hret` (from Lemma 7.17): "On the second prescaled rays there is a uniform origin-fixing
  neighborhood, by conjugating the terminal one by the bounded dilations" (tex 3395–3397).
* `hlim`: "`𝖫_*θ₁ ∼ θ₂`, `𝖫ξ = 0`" for limits of witnesses (tex 3411–3443). -/
theorem alternatives_of_locSymBall {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (L : X → GPar Q) (hL : Continuous L) (π : X → ℝ × ℝ × Q) (hπ : Continuous π)
    {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (Θ₁ Θ₂ : Y → Measure (ℝ × ℝ × Q)) {KY : Set Y} (hKY : IsCompact KY) {r : ℝ} (hr : 0 < r)
    (hret : ∀ y ∈ KY, LocSymBall (Θ₂ y) r)
    {E V : Type*} (l : Filter E) [l.IsCountablyGenerated] (W : E → V → Set X)
    (dat : V → Y) (hdat : ∀ v, dat v ∈ KY)
    (hlim : ∀ (e : ℕ → E) (v : ℕ → V) (x : ℕ → X) (x₀ : X) (y₀ : Y),
      Tendsto e atTop l → (∀ n, x n ∈ W (e n) (v n)) → Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n => dat (v n)) atTop (𝓝 y₀) →
      L x₀ • ray (Θ₁ y₀) = ray (Θ₂ y₀) ∧ L x₀ • π x₀ = 0) :
    ∃ M₀ : ℕ, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ e in l, ∀ v : V, ∃ S : Finset (ℝ × ℝ × Q), S.card ≤ M₀ ∧
      ∀ x ∈ W e v, ∃ ξ ∈ S, dist (π x) ξ < ζ :=
  displacement_list_data L hL π hπ 0 (fun y => (ray (Θ₁ y), ray (Θ₂ y))) hKY
    ⟨closedBall 1 r, closedBall_one_mem_nhds hr, fun y hy g hg hgθ =>
      fix_of_locSymBall (hret y hy) g hg hgθ⟩ l W dat hdat hlim

end Retention

section Planes

open ExperimentCore StratumDisc DiscreteAssembly Matrix

variable {d m : ℕ}

private lemma nsq_eq_eucl_sq (v : Fin d → ℝ) : nsq v = eucl v ^ 2 := by
  have h0 : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  unfold nsq eucl
  rw [Real.sq_sqrt h0]

/-- **The common packing plane of one list of candidates** (proof of Lemma 9.4, "The discrete
case with `k < 2n`", tex 3792–3800): choose one source as reference, `b = y_0` and `R = D_0`.
If each candidate's second row lies in its plane `D_i` (`hy`), the rows are bounded by `Crad`
(`hrad`), and any two planes of the list are within gap `g` (`hgap`), then every row is within
`δ > g Crad` of `b + R`, and `R` is within gap `g` of each `D_i`.  ("Since `y_i ∈ D_i` and
`b ∈ R`, this also bounds the distance to the packing plane, up to a compact factor.") -/
theorem common_plane {ι : Type*} (T : Finset ι) (Q₀ : Matrix (Fin d) (Fin m) ℝ)
    (hQ₀ : Q₀.transpose * Q₀ = 1) (P : ι → Matrix (Fin d) (Fin m) ℝ)
    (hP : ∀ ω ∈ T, (P ω).transpose * P ω = 1) (y : ι → Fin d → ℝ)
    (hy : ∀ ω ∈ T, y ω ∈ LinearMap.range (P ω).mulVecLin) {Crad g δ : ℝ}
    (hrad : ∀ ω ∈ T, eucl (y ω) ≤ Crad) (hg : 0 ≤ g) (hδ : T.Nonempty → g * Crad < δ)
    (hgap : ∀ ω ∈ T, ∀ ω' ∈ T, ∀ v ∈ LinearMap.range (P ω).mulVecLin,
      distTo (LinearMap.range (P ω').mulVecLin) v ≤ g * eucl v) :
    ∃ (Q : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ), Q.transpose * Q = 1 ∧
      (T.Nonempty → ∃ ω₀ ∈ T, b = y ω₀) ∧ ∀ ω ∈ T,
        (∃ w : Fin m → ℝ, nsq (b + Q *ᵥ w - y ω) ≤ δ ^ 2) ∧
        ∀ w : Fin m → ℝ,
          distTo (LinearMap.range (P ω).mulVecLin) (Q *ᵥ w) ≤ g * eucl (Q *ᵥ w) := by
  classical
  by_cases hT : T.Nonempty
  · have hδ' := hδ hT
    obtain ⟨ω₀, hω₀⟩ := hT
    refine ⟨P ω₀, y ω₀, hP ω₀ hω₀, fun _ => ⟨ω₀, hω₀, rfl⟩, fun ω hω => ⟨?_, fun w => ?_⟩⟩
    · have h1 := hgap ω hω ω₀ hω₀ (y ω) (hy ω hω)
      have h2 : distTo (LinearMap.range (P ω₀).mulVecLin) (y ω) < δ :=
        lt_of_le_of_lt h1 (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hrad ω hω) hg) hδ')
      obtain ⟨e, he, hlt⟩ := exists_eucl_sub_lt (LinearMap.range (P ω₀).mulVecLin) (y ω)
        (sub_pos.2 h2)
      rw [add_sub_cancel] at hlt
      obtain ⟨u, rfl⟩ := he
      obtain ⟨v₀, hv₀⟩ := hy ω₀ hω₀
      refine ⟨u - v₀, ?_⟩
      have e1 : y ω₀ + P ω₀ *ᵥ (u - v₀) - y ω = -(y ω - (P ω₀).mulVecLin u) := by
        rw [← hv₀]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_sub]
        abel
      rw [e1, nsq_eq_eucl_sq, eucl_neg]
      have h0 := eucl_nonneg (y ω - (P ω₀).mulVecLin u)
      nlinarith
    · exact hgap ω₀ hω₀ ω hω _ ⟨w, rfl⟩
  · refine ⟨Q₀, 0, hQ₀, fun h => absurd h hT, fun ω hω => absurd ⟨ω, hω⟩ hT⟩

/-- **`PlaneData` from the frames of the planes `D_i`** (proof of Lemma 9.4, "The discrete case
with `k < 2n`", tex 3792–3800), for a skeleton whose retained candidates are at good blocks and
late visits (`hgood`).  `R = D_0`, `b = y_0` (`common_plane`); `Pᵢ` a frame of `Dᵢ`; the chart
norms `a = b = C_n e^h` of `A_i` ("`‖e^{-h}A_i‖ + ‖L_i^{-1}‖ ≤ C`", tex 3721–3723); the gap `g`
of the two graph cells.

Hypotheses:
* `hQ₀` (D): an orthonormal `m`-frame exists (`m ≤ d`).
* `Good, hgood` (D): the retained density contains the good-block and late-visit factors ("at
  good blocks", "restrict to late visits ... with arbitrarily small averaged loss", tex 3793,
  3799–3800).  **Not** satisfied by `ChartsR.toSkeleton` (see the notes).
* `Pf, hPf` (G): orthonormal frames of the planes `D_i` of the candidates.
* `hyD` (D): `y_i ∈ D_i` ("Since `y_i ∈ D_i`", tex 3800).
* `Crad, hrad` (G): "Current row membership gives the radius bound in the whole patch".
* `gm, hgm0, hgap` (G): "The two graph cells give `gap(D_i,R) ≪ cD_j + c_r d`": candidates with
  the same message (hence the same graph cells) have planes within gap `gm`.
* `hlate` (D): "restrict to late visits where this bound is at most `ρ_b e^{-4h}`": at good
  candidates `gm ≤ c_l ρ_b e^{-4h}`.
* `Cn, hA, hAi` (G): the chart norms of `A_i` and `A_i⁻¹` are at most `C_n e^h` (tex 3721–3723).
* `hcl, hh1, hh2` (D, order of choices: `C₀` fixed before `h`, `h` large): `c_l Crad < C₀`,
  `c_l ρ_b e^{-4h} ≤ 1/2`, `2 C_n² c_l ρ_b e^{-2h} ≤ 1`.
* `hjac` ("Require `Jac(A_i|_{D_i}) ≪ e^{(-Λ+ε)h}` at good blocks, using the backward estimates and
  compact graph bounds", Theorem 1.11 / Lemma 4.2), at good candidates. -/
theorem planeData_of_frames {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) (h : ℕ)
    (lamJ γ : ℝ) (Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ) (hQ₀ : Q₀.transpose * Q₀ = 1)
    (Good : ℕ → ℕ → S.X → Prop)
    (hgood : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → Good N j ω)
    (Pf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ)
    (hPf : ∀ N j ω, Good N j ω → (Pf N j ω).transpose * Pf N j ω = 1)
    (hyD : ∀ N j ω, Good N j ω → S.y N j ω ∈ LinearMap.range (Pf N j ω).mulVecLin)
    (Crad : ℝ) (hrad : ∀ N j ω, Good N j ω → eucl (S.y N j ω) ≤ Crad)
    (gm : ℕ → ℕ → S.Msg → ℝ) (hgm0 : ∀ N j m, 0 ≤ gm N j m)
    (hgap : ∀ N j ω ω', Good N j ω → Good N j ω' → S.msg N j ω = S.msg N j ω' →
      ∀ v ∈ LinearMap.range (Pf N j ω).mulVecLin,
        distTo (LinearMap.range (Pf N j ω').mulVecLin) v ≤ gm N j (S.msg N j ω) * eucl v)
    (cl : ℝ) (hlate : ∀ N j ω, Good N j ω →
      gm N j (S.msg N j ω) ≤ cl * K.ρb * Real.exp (-(4 * h)))
    (Cn : ℝ) (hCn : 0 ≤ Cn)
    (hA : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
      nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ (Cn * Real.exp h) ^ 2 * nsq v)
    (hAi : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
      nsq v ≤ (Cn * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v))
    (hcl : cl * Crad < K.C₀) (hh1 : cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2)
    (hh2 : 2 * Cn ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1)
    (hjac : ∀ N j ω, Good N j ω →
      Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Pf N j ω)) ≤
        K.KJ * Real.exp ((-lamJ + γ) * h)) :
    PlaneData S h lamJ γ := by
  intro N ζ j m T hT hinj
  refine Eventually.of_forall fun a _ => ?_
  have hG : ∀ ω ∈ T, Good N j ω := fun ω hω =>
    hgood N j ω (hT ω hω).1.1.2 (hT ω hω).1.2
  have hmsg : ∀ ω ∈ T, S.msg N j ω = m := fun ω hω => (hT ω hω).2
  set g := gm N j m with hgdef
  have hg0 : 0 ≤ g := hgm0 N j m
  set L := cl * K.ρb * Real.exp (-(4 * (h : ℝ))) with hL
  have hgle : T.Nonempty → g ≤ L := fun ⟨ω, hω⟩ => by
    have := hlate N j ω (hG ω hω)
    rwa [hmsg ω hω] at this
  have hδ : T.Nonempty → g * Crad < K.C₀ * K.ρb * Real.exp (-(4 * (h : ℝ))) := by
    intro hT0
    obtain ⟨ω, hω⟩ := hT0
    have hC0 : 0 ≤ Crad := (eucl_nonneg _).trans (hrad N j ω (hG ω hω))
    have hpos : 0 < K.ρb * Real.exp (-(4 * (h : ℝ))) := mul_pos K.hρb (Real.exp_pos _)
    calc g * Crad ≤ L * Crad := mul_le_mul_of_nonneg_right (hgle ⟨ω, hω⟩) hC0
      _ = (cl * Crad) * (K.ρb * Real.exp (-(4 * (h : ℝ)))) := by rw [hL]; ring
      _ < K.C₀ * (K.ρb * Real.exp (-(4 * (h : ℝ)))) := mul_lt_mul_of_pos_right hcl hpos
      _ = _ := by ring
  obtain ⟨Q, b, hQ, hb, hω⟩ := common_plane T Q₀ hQ₀ (Pf N j) (fun ω hω => hPf N j ω (hG ω hω))
    (S.y N j) (fun ω hω => hyD N j ω (hG ω hω)) (fun ω hω => hrad N j ω (hG ω hω)) hg0 hδ
    (fun ω hω ω' hω' v hv => by
      have := hgap N j ω ω' (hG ω hω) (hG ω' hω') ((hmsg ω hω).trans (hmsg ω' hω').symm) v hv
      rwa [hmsg ω hω] at this)
  refine ⟨Q, b, hQ, hb, fun ω hωT => ?_⟩
  obtain ⟨hrow, hgapω⟩ := hω ω hωT
  have hgL := hgle ⟨ω, hωT⟩
  have hL2 : L ≤ 1 / 2 := hh1
  have hg1 : g < 1 := by linarith
  have h1g : 1 / 2 ≤ 1 - g := by linarith
  set a := Cn * Real.exp (h : ℝ) with ha
  have ha0 : 0 ≤ a := mul_nonneg hCn (Real.exp_pos _).le
  refine ⟨hrow, Pf N j ω, g, a, a, hPf N j ω (hG ω hωT), hg0, hg1, hgapω, ha0, ha0,
    hA N j ω (hG ω hωT), hAi N j ω (hG ω hωT), ?_, hjac N j ω (hG ω hωT)⟩
  have hdiv : g / (1 - g) ≤ 2 * g := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hexp : Real.exp (h : ℝ) * Real.exp (h : ℝ) * Real.exp (-(4 * (h : ℝ))) =
      Real.exp (-(2 * (h : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have haa : 0 ≤ a * a := mul_nonneg ha0 ha0
  calc a * a * (g / (1 - g)) ≤ a * a * (2 * L) :=
        mul_le_mul_of_nonneg_left (hdiv.trans (by linarith)) haa
    _ = 2 * Cn ^ 2 * cl * K.ρb * (Real.exp (h : ℝ) * Real.exp (h : ℝ) *
          Real.exp (-(4 * (h : ℝ)))) := by rw [ha, hL]; ring
    _ = 2 * Cn ^ 2 * cl * K.ρb * Real.exp (-(2 * (h : ℝ))) := by rw [hexp]
    _ ≤ 1 := hh2

end Planes

section Assign

/-- **"Assign one retained failing witness per occupied cell to one ball"** (Lemma 8.8, step
"Returning to the experiment", tex 3566–3575). If on each data fiber `w` the parameters `ξ` of the
failing pairs are covered by at most `M₀` balls of radius `ζ` (the output of the list of
displacements), the alternatives are **defined** as the cells of the failing pairs whose parameter
lies in the `i`-th ball: every failing pair has its cell in some alternative (`hwit`), and every
cell of an alternative carries a failing witness within `ζ` of its centre (what the tests use). -/
theorem exists_alt_of_cover {Pr Cell Wv Ξ : Type*} [Fintype Cell] [PseudoMetricSpace Ξ]
    [Nonempty Ξ] (M₀ : ℕ) (fail : Pr → Prop) (cell : Pr → Cell) (wv : Pr → Wv) (ξ : Pr → Ξ)
    (ζ : ℝ) (hcov : ∀ w, ∃ S : Finset Ξ, S.card ≤ M₀ ∧
      ∀ q, fail q → wv q = w → ∃ c ∈ S, dist (ξ q) c < ζ) :
    ∃ (ctr : Fin (M₀ + 1) → Wv → Ξ) (Alt : Fin (M₀ + 1) → Wv → Finset Cell),
      (∀ q, fail q → ∃ i, cell q ∈ Alt i (wv q)) ∧
      ∀ i w, ∀ c ∈ Alt i w, ∃ q, fail q ∧ wv q = w ∧ cell q = c ∧ dist (ξ q) (ctr i w) < ζ := by
  classical
  choose S hS hSc using hcov
  let ctr : Fin (M₀ + 1) → Wv → Ξ := fun i w =>
    if h : i.val < (S w).card then ((S w).equivFin.symm ⟨i.val, h⟩ : Ξ)
    else Classical.arbitrary Ξ
  let Alt : Fin (M₀ + 1) → Wv → Finset Cell := fun i w =>
    Finset.univ.filter fun c => ∃ q, fail q ∧ wv q = w ∧ cell q = c ∧ dist (ξ q) (ctr i w) < ζ
  refine ⟨ctr, Alt, fun q hq => ?_, fun i w c hc => (Finset.mem_filter.1 hc).2⟩
  obtain ⟨c, hcS, hc⟩ := hSc (wv q) q hq rfl
  set k := (S (wv q)).equivFin ⟨c, hcS⟩ with hk
  have hk' : k.val < M₀ + 1 := lt_of_lt_of_le k.2 (Nat.le_succ_of_le (hS _))
  refine ⟨⟨k.val, hk'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, q, hq, rfl, rfl, ?_⟩⟩
  have e : ctr ⟨k.val, hk'⟩ (wv q) = c := by
    simp only [ctr, k.2, ↓reduceDIte]
    have : (⟨k.val, k.2⟩ : Fin (S (wv q)).card) = k := rfl
    rw [this, hk, Equiv.symm_apply_apply]
  rw [e]
  exact hc

end Assign

end StageForecastV3
end RationalBilliards
