/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CylindersConverging
import RationalBilliards.Sec15_LShape.CylindersOfCovers
import RationalBilliards.Sec15_LShape.GeodesicsOfTiledSurface

/-!
# The core curve of a cylinder is not zero in `H₁(Z; 𝔽_p)`

Paper, proof of Lemma 15.14 (tex 6131–6134): "The curve `γ` is simple and has nonzero period, hence
is nonseparating.  A closed curve crossing it once shows that its class is nonzero in
`H₁(Z; 𝔽_p)`."  Here for every translation surface.  The proof is another one: the surface is the
limit of surfaces with rational relative periods, the cylinder persists on them with a homotopic
core curve, and a multiple of such a surface is tiled by unit squares, where the statement is that
of polygonal surfaces.

* `exists_gauss_seq`: structures converging to a given one, with multiples whose relative periods
  are Gaussian integers;
* **`Core.exists_ne`**: some homomorphism `π₁ → ℤ/p` is not zero on the core curve.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Function Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat22

open Sat11Top Sat12Com Sat13 Sec13 Sat18Cnt Sat19 Sat20

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **surfaces with rational relative periods converge to every surface** -/
theorem exists_gauss_seq (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) :
    ∃ (b : ℕ → TranslationStructure S₀ p₀ κ) (M : ℕ → {r : ℝ // 0 < r}), Conv b a ∧
      ∀ n, Gauss (scl hinj (M n) (b n)) := by
  obtain ⟨ζ, hζ, h1⟩ := exists_cut hinj (isCl_cv a)
  obtain ⟨r, e, ξ, hξ, h2⟩ := exists_intg_comb hζ
  obtain ⟨ε, B, hB⟩ := exists_linFam hinj a fun k => (hξ k).1
  have hpos : ∀ n : ℕ, 0 < min ε (1 / ((n : ℝ) + 1)) := fun n => lt_min hB.pos (by positivity)
  choose M x y hM hv using fun n => exists_gauss_near e (hpos n)
  let v : ℕ → Fin r → ℂ := fun n k => ((x n k : ℂ) + y n k * Complex.I) / M n - e k
  have hvε : ∀ n, ‖v n‖ < ε := fun n => (hv n).trans_le (min_le_left _ _)
  have hM0 : ∀ n, (0 : ℝ) < M n := fun n => by exact_mod_cast hM n
  refine ⟨fun n => B (v n), fun n => ⟨M n, hM0 n⟩, hB.conv_zero hvε ?_, fun n δ hδ => ?_⟩
  · refine squeeze_zero_norm (fun n => ((hv n).trans_le (min_le_right _ _)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hMC : (M n : ℂ) ≠ 0 := by exact_mod_cast (hM n).ne'
    choose l hl using fun k => (hξ k).2 δ hδ
    refine ⟨∑ k, x n k * l k, ∑ k, y n k * l k, ?_⟩
    have hc : ∀ k, IsCl (ξ k) := fun k => (hξ k).1.1
    rw [cv_scl, fP_smul, hB.cv_eq (v n) (hvε n), fP_add (isCl_cv a)
      (lin_mem (fun k => (hξ k).1) (v n)).1 hδ.1, fP_lin hc (v n) hδ.1, ← h1 δ hδ, h2 δ hδ,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hl]
    simp only [v]
    field_simp
    ring

/-- the identity pulls a structure back to a multiple of it -/
lemma pulls_scl (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    (M : {r : ℝ // 0 < r}) : Pulls (scl hinj M a) a id (M : ℝ)⁻¹ where
  pos := inv_pos.2 M.2
  continuous := continuous_id
  marked := rfl
  diff x _ := mdifferentiableAt_id
  form x _ v := by
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S₀ → S₀) x v) = v := by rw [mfderiv_id]; rfl
    rw [scl_covector]
    have h2 : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast M.2.ne'
    refine (congrArg (a.complexCovector x) h1).trans ?_
    rw [Complex.ofReal_inv, inv_mul_cancel_left₀ h2]

/-- the parameter of a persisting strip is continuous -/
lemma close_continuousAt [Nonempty (Fin m)] {𝓛 : FlatLoc S₀ (range p₀)}
    {v : ℂ} (hv : v ≠ 0) {E F : ℂ → S₀} {h₀ h' ε : ℝ}
    (hE : Str 𝓛 v E (-h₀) h₀) (hon : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → Once E z)
    {ψ : ℂ → ℂ} (hψ : Close ψ h' ε) (hε : ε ≤ 1 / 4) (hh : h' + 2 * ε ≤ h₀)
    (hFE : ∀ w, F w = E (ψ w)) {w : ℂ} (h1 : -h' < w.im) (h2 : w.im < h') (hF : ContinuousAt F w) :
    ContinuousAt ψ w := by
  have hε0 : 0 < ε := (norm_nonneg _).trans_lt (hψ.near w h1 h2)
  set K₀ : Set ℂ := closedBall w (3 / 2 * ε) with hK₀
  have hin : ∀ u ∈ K₀, -h₀ < u.im ∧ u.im < h₀ := fun u hu => by
    have h3 := (Complex.abs_im_le_norm (u - w)).trans (mem_closedBall_iff_norm.1 hu)
    rw [Complex.sub_im, abs_le] at h3
    constructor <;> linarith
  have hinj : InjOn E K₀ := fun u hu u' hu' e => by
    obtain ⟨k, hk⟩ := hE.injective (range_nonempty p₀) hv hon (hin u hu).1 (hin u hu).2
      (hin u' hu').1 (hin u' hu').2 e
    have h3 : ‖u' - u‖ < 1 := by
      have a1 := mem_closedBall_iff_norm.1 hu
      have a2 := mem_closedBall_iff_norm.1 hu'
      have := norm_sub_le (u' - w) (u - w)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    rw [hk, add_sub_cancel_left, Complex.norm_intCast] at h3
    have h4 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [hk, h4]; simp
  have hcE : ContinuousOn E K₀ := hE.continuousOn.mono fun u hu => hin u hu
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hemb : IsClosedEmbedding (K₀.domRestrict E) :=
    (continuousOn_iff_continuous_domRestrict.1 hcE).isClosedEmbedding (injOn_iff_injective.1 hinj)
  -- near `w` the values stay in the compact set
  have hw0 : ψ w ∈ K₀ := by
    rw [hK₀, mem_closedBall_iff_norm]; linarith [hψ.near w h1 h2]
  have hnear : ∀ᶠ w' in 𝓝 w, ψ w' ∈ K₀ := by
    have h3 : ∀ᶠ w' : ℂ in 𝓝 w, -h' < w'.im ∧ w'.im < h' :=
      ((continuous_const.continuousAt.eventually_lt Complex.continuous_im.continuousAt h1)).and
        (Complex.continuous_im.continuousAt.eventually_lt continuous_const.continuousAt h2)
    filter_upwards [h3, ball_mem_nhds w (half_pos hε0)] with w' h4 h5
    rw [hK₀, mem_closedBall_iff_norm]
    have := norm_add_le (ψ w' - w') (w' - w)
    rw [sub_add_sub_cancel] at this
    linarith [hψ.near w' h4.1 h4.2, mem_ball_iff_norm.1 h5]
  classical
  let ψ' : ℂ → K₀ := fun w' => if h : ψ w' ∈ K₀ then ⟨ψ w', h⟩ else ⟨ψ w, hw0⟩
  have hψ' : ∀ {w'}, ψ w' ∈ K₀ → (ψ' w' : ℂ) = ψ w' := fun {w'} h => by
    simp only [ψ', h, ↓reduceDIte]
  have h3 : ContinuousAt ψ' w := by
    rw [hemb.isInducing.continuousAt_iff]
    refine hF.congr ?_
    filter_upwards [hnear] with w' h4
    show F w' = E (ψ' w')
    rw [hψ' h4, hFE]
  refine (continuous_subtypeVal.continuousAt.comp h3).congr ?_
  filter_upwards [hnear] with w' h4 using hψ' h4

namespace Core

variable {α : TranslationStructure S₀ p₀ κ} {𝓛 : FlatLoc S₀ (range p₀)} {c : Cylinder α}
  (K : Core 𝓛 c)

/-- (D) the core curve as a continuous map -/
def loopC : C(ℝ, S₀) := ⟨K.loop, K.continuous_loop⟩

/-- **the core curve of a cylinder is not zero in `H₁(Z; 𝔽_p)`** (tex 6131–6134) -/
theorem exists_ne [PathConnectedSpace S₀] [Nonempty (Fin m)] (hinj : Function.Injective p₀)
    (h𝓛 : IsNatural α 𝓛) {p : ℕ} [Fact p.Prime] (x₀ : S₀) :
    ∃ χ : Hm x₀ p, along K.loopC χ 0 1 ≠ 0 := by
  classical
  have hm : 0 < m := Fin.pos_iff_nonempty.2 ‹_›
  have hv := c.vec_ne
  -- the strip about the core curve
  set h₀ := min (K.ζ.im - K.A) (K.B - K.ζ.im) with hh₀
  have hh0 : 0 < h₀ := lt_min (by linarith [K.h1]) (by linarith [K.h2])
  let E : ℂ → S₀ := fun z => K.D (z + K.ζ)
  have hin : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → K.A < (z + K.ζ).im ∧ (z + K.ζ).im < K.B :=
    fun z h1 h2 => by
      rw [Complex.add_im]
      constructor <;>
        linarith [min_le_left (K.ζ.im - K.A) (K.B - K.ζ.im),
          min_le_right (K.ζ.im - K.A) (K.B - K.ζ.im)]
  have hE : Str 𝓛 c.vec E (-h₀) h₀ :=
    ⟨fun z h1 h2 => Sol.shift (K.str.sol _ (hin z h1 h2).1 (hin z h1 h2).2), fun z h1 h2 => by
      show K.D (z + 1 + K.ζ) = K.D (z + K.ζ)
      rw [add_right_comm]; exact K.str.per _ (hin z h1 h2).1 (hin z h1 h2).2⟩
  have hon : ∀ z : ℂ, -h₀ < z.im → z.im < h₀ → Once E z := fun z h1 h2 t ht e =>
    K.once _ (hin z h1 h2).1 (hin z h1 h2).2 t ht (by
      have : K.D (z + t + K.ζ) = K.D (z + K.ζ) := e
      rwa [add_right_comm] at this)
  -- a nearby surface with rational periods
  obtain ⟨a, M, hconv, hG⟩ := exists_gauss_seq hinj α
  choose 𝓛' h𝓛' using fun n => exists_natural (a n)
  set ε := min (min (1 / 4) (h₀ / 4)) ‖c.vec‖ with hε
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) (by linarith)) (norm_pos_iff.2 hv)
  have hε1 : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ h₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨n, v', F, ψ, hF, hv', hFE, hψ⟩ :=
    (hconv.persist_strip h𝓛 h𝓛' hv hE (h' := h₀ / 2) (by linarith) (by linarith) hε0).exists
  have hv'0 : v' ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg] at hv'
    exact absurd (hv'.trans_le (min_le_right _ _)) (lt_irrefl _)
  have him : ∀ z : ℂ, -(h₀ / 2) < z.im → z.im < h₀ / 2 → -h₀ < (ψ z).im ∧ (ψ z).im < h₀ := by
    intro z h1 h2
    have h3 := (Complex.abs_im_le_norm (ψ z - z)).trans_lt (hψ.near z h1 h2)
    rw [Complex.sub_im, abs_lt] at h3
    constructor <;> linarith
  have honF : ∀ z : ℂ, -(h₀ / 2) < z.im → z.im < h₀ / 2 → Once F z := by
    intro z h1 h2 t ht e
    have h1' : -(h₀ / 2) < (z + t).im := by simpa using h1
    have h2' : (z + t).im < h₀ / 2 := by simpa using h2
    rw [hFE, hFE] at e
    obtain ⟨k, hk⟩ := hE.injective (range_nonempty p₀) hv hon (him z h1 h2).1 (him z h1 h2).2
      (him _ h1' h2').1 (him _ h1' h2').2 e.symm
    rw [← hψ.add_int] at hk
    have h5 := hψ.inj _ _ h1' h2' (by simpa using h1) (by simpa using h2) hk
    have h6 : (t : ℂ) = ((k : ℝ) : ℂ) := by push_cast; exact add_left_cancel h5
    have h7 : t = k := by exact_mod_cast h6
    rw [h7] at ht
    have h8 : 0 < k := by exact_mod_cast ht.1
    have h9 : k < 1 := by exact_mod_cast ht.2
    omega
  -- its multiple is tiled
  obtain ⟨𝓛b, h𝓛b⟩ := exists_natural (scl hinj (M n) (a n))
  obtain ⟨Q⟩ := exists_tile hm (hG n) h𝓛b
  have hMn : ((M n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (M n).2.ne'
  have hFb : Str 𝓛b ((M n : ℝ) * v') F (-(h₀ / 2)) (h₀ / 2) := by
    refine ⟨fun z h1 h2 => ?_, hF.per⟩
    have h3 := (pulls_scl hinj (a n) (M n)).sol_up h𝓛b (h𝓛' n) (e := F) (hF.sol z h1 h2).cont
      (hF.sol z h1 h2)
    refine h3.congr_coord 0 (Eventually.of_forall fun s => ?_)
    push_cast; rw [inv_inv]; ring
  obtain ⟨y, g, χ, hy1, hy2, hg, hχ⟩ := Q.exists_ne_of_strip (p := p) (mul_ne_zero hMn hv'0)
    (by linarith : (0 : ℝ) < h₀ / 2) hFb honF x₀
  refine ⟨χ, fun h0 => hχ ?_⟩
  -- the two curves are homotopic in the strip
  let C : Set ℂ := {z | -h₀ < z.im ∧ z.im < h₀}
  have hCc : Convex ℝ C := convex_strip _ _
  have h0C : (0 : ℂ) ∈ C := by simp [C, hh0]
  have : ContractibleSpace C := hCc.contractibleSpace ⟨0, h0C⟩
  let G : C(C, S₀) := ⟨fun z => E z, hE.continuousOn.comp_continuous continuous_subtypeVal
    fun z => z.2⟩
  have hadd : ∀ (z : C) (t : ℝ), (z : ℂ) + t ∈ C := fun z t => by
    have h1 : -h₀ < (z : ℂ).im ∧ (z : ℂ).im < h₀ := z.2
    show -h₀ < ((z : ℂ) + t).im ∧ ((z : ℂ) + t).im < h₀
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  have hyt : ∀ t : ℝ, -(h₀ / 2) < (y + t).im ∧ (y + t).im < h₀ / 2 := fun t => by
    simpa using ⟨hy1, hy2⟩
  have hz : ∀ t : ℝ, ψ (y + t) ∈ C := fun t => him _ (hyt t).1 (hyt t).2
  -- the persisting curve
  have hψc : Continuous fun t : ℝ => ψ (y + t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := ψ) (f := fun t : ℝ => (y + t : ℂ)) (close_continuousAt hv hE hon hψ hε1
      (by linarith) hFE (hyt t).1 (hyt t).2 (hF.sol _ (hyt t).1 (hyt t).2).cont) (by fun_prop)
  let z₀ : C := ⟨ψ (y + (0 : ℝ)), hz 0⟩
  let z₁ : C := ⟨ψ (y + (1 : ℝ)), hz 1⟩
  let o : C := ⟨0, h0C⟩
  let o₁ : C := ⟨1, by simpa [o] using hadd o 1⟩
  have hz1 : (z₁ : ℂ) = z₀ + 1 := by
    show ψ (y + (1 : ℝ)) = ψ (y + (0 : ℝ)) + 1
    rw [← hψ.add_one]; simp
  have e1 : along g χ 0 1 = val χ (patch G z₀ z₁) := by
    let δ : Path z₀ z₁ := ⟨⟨fun t => ⟨ψ (y + (t : ℝ)), hz t⟩, by
      exact (hψc.comp continuous_subtypeVal).subtype_mk _⟩, rfl, rfl⟩
    unfold along
    rw [patch_eq g (tpath 0 1), patch_eq G δ]
    refine val_mk_congr χ _ _ fun t => ?_
    change g (0 + t * (1 - 0)) = E (ψ (y + (t : ℝ)))
    rw [hg, hFE]; congr 2; push_cast; ring
  have e2 : along K.loopC χ 0 1 = val χ (patch G o o₁) := by
    let δ : Path o o₁ := ⟨⟨fun t => ⟨((t : ℝ) : ℂ), by simpa [o] using hadd o t⟩, by fun_prop⟩,
      Subtype.ext (by simp [o]), Subtype.ext (by simp [o₁])⟩
    unfold along
    rw [patch_eq K.loopC (tpath 0 1), patch_eq G δ]
    refine val_mk_congr χ _ _ fun t => ?_
    change K.D (K.ζ + ((0 + t * (1 - 0) : ℝ) : ℂ)) = K.D (((t : ℝ) : ℂ) + K.ζ)
    rw [add_comm]; congr 2; push_cast; ring
  have e3 : val χ (patch G o₁ z₁) = val χ (patch G o z₀) := by
    rw [patch_eq G (segPath hCc o₁ z₁), patch_eq G (segPath hCc o z₀)]
    refine val_mk_congr χ _ _ fun t => ?_
    change E (AffineMap.lineMap (1 : ℂ) (z₁ : ℂ) (t : ℝ)) =
      E (AffineMap.lineMap (0 : ℂ) (z₀ : ℂ) (t : ℝ))
    have h3 : (AffineMap.lineMap (0 : ℂ) (z₀ : ℂ) (t : ℝ) : ℂ) ∈ C :=
      hCc.segment_subset o.2 z₀.2 (lineMap_mem_seg _ _ t)
    rw [← hE.per _ h3.1 h3.2, hz1]
    congr 1
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    ring
  have h4 := val_patch_add G χ o z₀ z₁
  have h5 := val_patch_add G χ o o₁ z₁
  rw [e1]
  rw [e2] at h0
  linear_combination h4 - h5 + h0 + e3

end Core

end Sat22
end RationalBilliards
