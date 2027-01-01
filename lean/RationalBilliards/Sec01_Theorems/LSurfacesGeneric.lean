/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.LSurfacesNearby
import RationalBilliards.Sec01_Theorems.AlmostEverySurface
import RationalBilliards.Sec01_Theorems.DoubleZeroSurfaces
import RationalBilliards.Sec15_LShape.DiagonalsPersist

/-!
# The orbit of a generic L-shaped surface is dense

`lX a b` is the L-shaped surface of area one with the side ratios `a, b` (tex 376–381, 5656–5658),
a point of `H(2)`.

* `lines_of_proper`: a proper subspace `V` of `ℝ⁴` contains the two rows of sides of the L with the
  ratios `a, b` only for one value of `a`, or only for one value of `b`;
* **`exists_generic`**: near every `(a₀, b₀)` there are countable sets `E`, `F` of numbers such that
  for `a ∉ E`, `b ∉ F` the orbit of `lX a b` is dense in the level cover of the component of `H(2)`
  that contains `lX a₀ b₀`.

The proof: the points whose orbit is not dense lie in countably many affine invariant submanifolds
(`Generic.exists_family`); in period coordinates such a submanifold is locally a finite union of
proper subspaces `V ⊗ ℂ`, and the coordinates of `lX a b` are its sides (`Dims.exists_nearby`).

No `sorry`; the cited theorems are [EMM15, Theorem 2.1, Proposition 2.16].
-/

open MeasureTheory Set Filter Topology Metric Dynamics Function
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Generic

open Moduli Sat19 PolySystem PolySystem.Dims

attribute [local instance] Dims.isAbelianStratum

/-! ### Linear algebra -/

/-- a subspace that contains two different normalized rows of widths and two different normalized
rows of heights is everything -/
lemma top_of_rows {V : Submodule ℝ (Fin 4 → ℝ)} {a a' b b' : ℝ} (ha : a ≠ a') (hb : b ≠ b')
    (h1 : ![a, 1 - a, 0, 0] ∈ V) (h2 : ![a', 1 - a', 0, 0] ∈ V) (h3 : ![0, 0, b, 1 - b] ∈ V)
    (h4 : ![0, 0, b', 1 - b'] ∈ V) : V = ⊤ := by
  have ha' := sub_ne_zero.2 ha
  have hb' := sub_ne_zero.2 hb
  refine Submodule.eq_top_iff'.2 fun x => ?_
  have e : x = ((x 0 * (1 - a') - x 1 * a') / (a - a')) • ![a, 1 - a, 0, 0] +
      ((x 1 * a - x 0 * (1 - a)) / (a - a')) • ![a', 1 - a', 0, 0] +
      ((x 2 * (1 - b') - x 3 * b') / (b - b')) • ![0, 0, b, 1 - b] +
      ((x 3 * b - x 2 * (1 - b)) / (b - b')) • ![0, 0, b', 1 - b'] := by
    funext i
    fin_cases i <;> simp <;> field_simp <;> ring
  rw [e]
  exact V.add_mem (V.add_mem (V.add_mem (V.smul_mem _ h1) (V.smul_mem _ h2)) (V.smul_mem _ h3))
    (V.smul_mem _ h4)

/-- a proper subspace contains the rows of the L with the ratios `a, b` only for one `a` or only for
one `b` -/
lemma lines_of_proper {V : Submodule ℝ (Fin 4 → ℝ)} (hV : V ≠ ⊤) : ∃ E F : Set ℝ,
    E.Countable ∧ F.Countable ∧ ∀ a b s : ℝ, 0 < s → ![s * a, s * (1 - a), 0, 0] ∈ V →
      ![0, 0, -(s * b), -(s * (1 - b))] ∈ V → a ∈ E ∨ b ∈ F := by
  have key : ∀ a b s : ℝ, 0 < s → ![s * a, s * (1 - a), 0, 0] ∈ V →
      ![0, 0, -(s * b), -(s * (1 - b))] ∈ V → ![a, 1 - a, 0, 0] ∈ V ∧ ![0, 0, b, 1 - b] ∈ V := by
    intro a b s hs h1 h2
    have e1 : (![a, 1 - a, 0, 0] : Fin 4 → ℝ) = s⁻¹ • ![s * a, s * (1 - a), 0, 0] := by
      funext i; fin_cases i <;> simp [hs.ne']
    have e2 : (![0, 0, b, 1 - b] : Fin 4 → ℝ) = (-s⁻¹) • ![0, 0, -(s * b), -(s * (1 - b))] := by
      funext i; fin_cases i <;> simp [hs.ne']
    exact ⟨e1 ▸ V.smul_mem _ h1, e2 ▸ V.smul_mem _ h2⟩
  by_cases h : ({a | ![a, 1 - a, 0, 0] ∈ V} : Set ℝ).Subsingleton
  · exact ⟨_, ∅, h.countable, countable_empty, fun a b s hs h1 h2 => Or.inl (key a b s hs h1 h2).1⟩
  · refine ⟨∅, {b | ![0, 0, b, 1 - b] ∈ V}, countable_empty, Subsingleton.countable ?_,
      fun a b s hs h1 h2 => Or.inr (key a b s hs h1 h2).2⟩
    rw [not_subsingleton_iff] at h
    obtain ⟨a, h1, a', h2, ha⟩ := h
    intro b h3 b' h4
    by_contra hb
    exact hV (top_of_rows ha hb h1 h2 h3 h4)

/-! ### The surfaces -/

lemma ar_lE {z : ℝ × ℝ} (h : z ∈ lParams) : LSurf.ar (lE z) = 1 := by
  rw [lE_eq h]; exact ar_lDims h.1.1 h.1.2 h.2.1 h.2.2

/-- the sides of the L with the ratios `z` -/
lemma sideRows_lE {z : ℝ × ℝ} (h : z ∈ lParams) : (lE z).sideRows =
    ((![Table.lScale z.1 z.2 * z.1, Table.lScale z.1 z.2 * (1 - z.1), 0, 0] : Fin 4 → ℝ),
      (![0, 0, -(Table.lScale z.1 z.2 * z.2), -(Table.lScale z.1 z.2 * (1 - z.2))] :
        Fin 4 → ℝ)) := by
  rw [lE_eq h]; rfl

lemma lScale_pos' {z : ℝ × ℝ} (h : z ∈ lParams) : 0 < Table.lScale z.1 z.2 :=
  div_pos one_pos (Real.sqrt_pos.2 (add_pos h.2.1 (mul_pos h.1.1 (sub_pos.2 h.2.2))))

lemma continuousAt_sideRows {z : ℝ × ℝ} (h : z ∈ lParams) :
    ContinuousAt (fun z => (lE z).sideRows) z := by
  have hs := continuousAt_lScale h
  have h1 : ContinuousAt (fun z : ℝ × ℝ => z.1) z := continuousAt_fst
  have h2 : ContinuousAt (fun z : ℝ × ℝ => z.2) z := continuousAt_snd
  have e : (fun z => (lE z).sideRows) =ᶠ[𝓝 z] fun z =>
      ((![Table.lScale z.1 z.2 * z.1, Table.lScale z.1 z.2 * (1 - z.1), 0, 0] : Fin 4 → ℝ),
      (![0, 0, -(Table.lScale z.1 z.2 * z.2), -(Table.lScale z.1 z.2 * (1 - z.2))] :
        Fin 4 → ℝ)) := by
    filter_upwards [isOpen_lParams.mem_nhds h] with w hw using sideRows_lE hw
  refine ContinuousAt.congr ?_ e.symm
  refine ContinuousAt.prodMk (continuousAt_pi.2 fun i => ?_) (continuousAt_pi.2 fun i => ?_)
  · fin_cases i
    · exact hs.mul h1
    · exact hs.mul (continuousAt_const.sub h1)
    · exact continuousAt_const
    · exact continuousAt_const
  · fin_cases i
    · exact continuousAt_const
    · exact continuousAt_const
    · exact (hs.mul h2).neg
    · exact (hs.mul (continuousAt_const.sub h2)).neg

/-- the sides near `z₀` are near those at `z₀` -/
lemma eventually_near {z₀ : ℝ × ℝ} (h : z₀ ∈ lParams) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ z in 𝓝 z₀, z ∈ lParams ∧ (lE z₀).NearSides (lE z) ∧ ‖(lE z₀).dv (lE z)‖ < ρ := by
  have hc := continuousAt_sideRows h
  have hc1 : ∀ i : Fin 4,
      Tendsto (fun z => (lE z).sideRows.1 i) (𝓝 z₀) (𝓝 ((lE z₀).sideRows.1 i)) :=
    fun i => ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hc
  have hc2 : ∀ i : Fin 4,
      Tendsto (fun z => (lE z).sideRows.2 i) (𝓝 z₀) (𝓝 ((lE z₀).sideRows.2 i)) :=
    fun i => ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hc
  have t0 : Tendsto (fun z => (lE z).a₀) (𝓝 z₀) (𝓝 (lE z₀).a₀) := hc1 0
  have t1 : Tendsto (fun z => (lE z).a₁) (𝓝 z₀) (𝓝 (lE z₀).a₁) := hc1 1
  have t2 : Tendsto (fun z => (lE z).b₀) (𝓝 z₀) (𝓝 (lE z₀).b₀) := by
    have := (hc2 2).neg; simpa [sideRows] using this
  have t3 : Tendsto (fun z => (lE z).b₁) (𝓝 z₀) (𝓝 (lE z₀).b₁) := by
    have := (hc2 3).neg; simpa [sideRows] using this
  have near : ∀ {f : ℝ × ℝ → ℝ} {w : ℝ}, 0 < w → Tendsto f (𝓝 z₀) (𝓝 w) →
      ∀ᶠ z in 𝓝 z₀, |f z - w| * lip < w := fun {f w} hw hf => by
    have h1 : Tendsto (fun z => |f z - w| * lip) (𝓝 z₀) (𝓝 (|w - w| * lip)) :=
      ((hf.sub_const w).abs).mul_const lip
    rw [sub_self, abs_zero, zero_mul] at h1
    exact h1.eventually (gt_mem_nhds hw)
  have hdv : Tendsto (fun z => (lE z₀).dv (lE z)) (𝓝 z₀) (𝓝 0) := by
    have d : ∀ {f : ℝ × ℝ → ℝ} {w : ℝ}, Tendsto f (𝓝 z₀) (𝓝 w) →
        Tendsto (fun z => ((f z - w : ℝ) : ℂ)) (𝓝 z₀) (𝓝 0) := fun {f w} hf => by
      have h1 := (Complex.continuous_ofReal.tendsto _).comp (hf.sub_const w)
      rwa [sub_self, Complex.ofReal_zero] at h1
    have h1 : Tendsto (fun z => (![(((lE z).a₀ - (lE z₀).a₀ : ℝ) : ℂ),
        (((lE z).a₁ - (lE z₀).a₁ : ℝ) : ℂ), -(((lE z).b₀ - (lE z₀).b₀ : ℝ) : ℂ) * Complex.I,
        -(((lE z).b₁ - (lE z₀).b₁ : ℝ) : ℂ) * Complex.I] : Fin 4 → ℂ)) (𝓝 z₀) (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      fin_cases i
      · exact d t0
      · exact d t1
      · have := ((d t2).neg).mul_const Complex.I
        rwa [neg_zero, zero_mul] at this
      · have := ((d t3).neg).mul_const Complex.I
        rwa [neg_zero, zero_mul] at this
    exact h1
  have hn : Tendsto (fun z => ‖(lE z₀).dv (lE z)‖) (𝓝 z₀) (𝓝 0) := by
    have := hdv.norm; rwa [norm_zero] at this
  filter_upwards [isOpen_lParams.mem_nhds h, near (lE z₀).ha₀ t0, near (lE z₀).ha₁ t1,
    near (lE z₀).hb₀ t2, near (lE z₀).hb₁ t3, hn.eventually (gt_mem_nhds hρ)]
    with z a1 a2 a3 a4 a5 a6
  refine ⟨a1, fun i => ?_, a6⟩
  fin_cases i
  exacts [⟨a2, a4⟩, ⟨a3, a4⟩, ⟨a2, a5⟩]

/-- **a generic L-shaped surface has a dense orbit** -/
theorem exists_generic {z₀ : ℝ × ℝ} (h₀ : z₀ ∈ lParams) : ∃ (O : Set (ℝ × ℝ)) (E F : Set ℝ),
    IsOpen O ∧ z₀ ∈ O ∧ O ⊆ lParams ∧ E.Countable ∧ F.Countable ∧
    ∀ z ∈ O, ∃ y : unitAreaLocus (lE z₀).arH, ((lE z₀).lCover y).IsPt (LSurf.lSurf (lE z)) ∧
      (z.1 ∉ E → z.2 ∉ F → closure (MulAction.orbit SL(2, ℝ) y) = univ) := by
  set D := lE z₀ with hD
  obtain ⟨ρ, hρ, e, he, hnb⟩ := D.exists_nearby
  obtain ⟨O, hOs, hO, hzO⟩ := _root_.mem_nhds_iff.1 (eventually_near h₀ hρ)
  have hO' : ∀ z ∈ O, ∃ y : unitAreaLocus D.arH, (y : D.H2) ∈ e.source ∧
      e (y : D.H2) = (lE z).sideRows ∧ (D.lCover y).IsPt (LSurf.lSurf (lE z)) := fun z hz =>
    hnb _ (hOs hz).2.1 (hOs hz).2.2 (ar_lE (hOs hz).1)
  have hne : Nonempty (unitAreaLocus D.arH) := ⟨(hO' z₀ hzO).choose⟩
  choose! y hy1 hy2 hy3 using hO'
  obtain ⟨𝒞, hc, h1, h2⟩ := exists_family D.model le_rfl (fun i => by
    change 1 ≤ (![2] : Fin 1 → ℕ) i; fin_cases i; exact one_le_two)
    (D.lCover hne.some).cover
  have hP := D.isAbelianStratum.periodManifold
  -- the points depend continuously on the ratios
  have hcont : ∀ z ∈ O, ContinuousAt (fun z => (y z : D.H2)) z := fun z hz => by
    have h3 : (fun z => (y z : D.H2)) =ᶠ[𝓝 z] fun z => e.symm (lE z).sideRows := by
      filter_upwards [hO.mem_nhds hz] with w hw
      rw [← hy2 w hw, e.left_inv (hy1 w hw)]
    refine ContinuousAt.congr ?_ h3.symm
    refine ContinuousAt.comp (g := e.symm) ?_ (continuousAt_sideRows (hOs hz).1)
    rw [← hy2 z hz]
    exact e.continuousAt_symm (e.map_source (hy1 z hz))
  -- one submanifold, locally
  have key : ∀ M ∈ 𝒞, ∀ z ∈ O, y z ∈ M → ∃ W ∈ 𝓝 z, ∃ E F : Set ℝ, E.Countable ∧ F.Countable ∧
      ∀ w ∈ W, y w ∈ M → w.1 ∈ E ∨ w.2 ∈ F := by
    intro M hM z hz hyM
    obtain ⟨e', he', hze', k, V, U, hV, hU, hzU, hUe, heq⟩ := exists_proper (κ := k2) (h1 M hM).1
      (h1 M hM).2 (y z : D.H2) ((mem_cone (g := 2) (κ := k2) (y z) M).2 hyM)
    obtain ⟨U₂, γ, hU₂, hzU₂, hU₂s, hγ⟩ := hP.integral_transitions e e' he he' (y z : D.H2)
      ⟨hy1 z hz, hze'⟩
    let G : Matrix (Fin (abelianPeriodDim 2 1)) (Fin (abelianPeriodDim 2 1)) ℝ :=
      (γ.map (Int.castRingHom ℝ)).val
    have hG : Function.Surjective (Matrix.mulVecLin G) := fun v => by
      refine ⟨Matrix.mulVec ((γ.map (Int.castRingHom ℝ))⁻¹).val v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mulVec]
    have hVc : ∀ j, (V j).comap (Matrix.mulVecLin G) ≠ ⊤ := fun j h => hV j (by
      rw [← Submodule.map_comap_eq_of_surjective hG (V j), h, Submodule.map_top,
        LinearMap.range_eq_top.2 hG])
    choose E F hE hF hEF using fun j =>
      lines_of_proper (V := ((V j).comap (Matrix.mulVecLin G) : Submodule ℝ (Fin 4 → ℝ))) (hVc j)
    refine ⟨O ∩ (fun z => (y z : D.H2)) ⁻¹' (U ∩ U₂), inter_mem (hO.mem_nhds hz)
      ((hcont z hz).preimage_mem_nhds ((hU.inter hU₂).mem_nhds ⟨hzU, hzU₂⟩)), ⋃ j, E j, ⋃ j, F j,
      countable_iUnion hE, countable_iUnion hF, ?_⟩
    rintro w ⟨hw, hwU, hwU₂⟩ hwM
    have h4 : e' (y w : D.H2) ∈ e' '' (U ∩ radialConeMap D.arH '' (univ ×ˢ M)) :=
      ⟨_, ⟨hwU, (mem_cone (g := 2) (κ := k2) (y w) M).2 hwM⟩, rfl⟩
    rw [heq] at h4
    obtain ⟨j, hj⟩ := mem_iUnion.1 h4.2
    rw [hγ _ hwU₂, hy2 w hw, sideRows_lE (hOs hw).1] at hj
    rcases hEF j w.1 w.2 _ (lScale_pos' (hOs hw).1) hj.1 hj.2 with h5 | h5
    · exact Or.inl (mem_iUnion.2 ⟨j, h5⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, h5⟩)
  -- one submanifold
  have key2 : ∀ M ∈ 𝒞, ∃ E F : Set ℝ, E.Countable ∧ F.Countable ∧
      ∀ w ∈ O, y w ∈ M → w.1 ∈ E ∨ w.2 ∈ F := by
    intro M hM
    choose! W hW E F hE hF hEF using key M hM
    obtain ⟨T, hTs, hT, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := {z | z ∈ O ∧ y z ∈ M}) (f := W) fun z hz => mem_nhdsWithin_of_mem_nhds (hW z hz.1 hz.2)
    refine ⟨⋃ z ∈ T, E z, ⋃ z ∈ T, F z, hT.biUnion fun z hz => hE z (hTs hz).1 (hTs hz).2,
      hT.biUnion fun z hz => hF z (hTs hz).1 (hTs hz).2, fun w hw hwM => ?_⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hcov ⟨hw, hwM⟩)
    rcases hEF z (hTs hz).1 (hTs hz).2 w hwz hwM with h5 | h5
    · exact Or.inl (mem_iUnion₂.2 ⟨z, hz, h5⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨z, hz, h5⟩)
  choose! E F hE hF hEF using key2
  refine ⟨O, ⋃ M ∈ 𝒞, E M, ⋃ M ∈ 𝒞, F M, hO, hzO, fun z hz => (hOs hz).1, hc.biUnion hE,
    hc.biUnion hF, fun z hz => ⟨y z, hy3 z hz, fun hz1 hz2 => ?_⟩⟩
  by_contra hcon
  obtain ⟨M, hM, hyM⟩ := h2 (y z) hcon
  rcases hEF M hM z hz hyM with h5 | h5
  · exact hz1 (mem_iUnion₂.2 ⟨M, hM, h5⟩)
  · exact hz2 (mem_iUnion₂.2 ⟨M, hM, h5⟩)

end Generic
end RationalBilliards
