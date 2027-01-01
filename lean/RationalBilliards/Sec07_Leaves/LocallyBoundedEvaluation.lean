/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.BorelChoices

/-!
# A locally bounded Borel evaluation map of Lemma 7.2

* `exists_param_iso`: the jointly Borel evaluation map `Φ` of Lemma 7.2 (tex 2207–2216, 2355–2362)
  with the base row nearest to `0` on `{Ω(x, y) = 1}` and isometric linear coordinates of `y^⊥`.
  `Sat9Top.CoverCore.toCover` takes this map; it is `GeomAtlas.PhiLocBdd` (first-row coordinates
  bounded over compact sets), which the plaque atlases need (`GeomAtlas.plaqueProper`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Top
open Dynamics Moduli Thm18 Sat9Top

/-- the covector `Ω(·, y)` -/
noncomputable def cov (V : VModel) (y : Fin V.dV → ℝ) : Fin V.dV → ℝ :=
  fun i => V.Ωf (Pi.single i 1) y

lemma cov_dot (V : VModel) (v y : Fin V.dV → ℝ) : v ⬝ᵥ cov V y = V.Ωf v y := by
  have h : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin V.dV → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply]; rfl

lemma continuous_cov (V : VModel) : Continuous (cov V) :=
  continuous_pi fun i => (V.Ωf (Pi.single i 1)).continuous_of_finiteDimensional

/-- the nearest point to `0` on `{Ω(x, y) = 1}` -/
noncomputable def base (V : VModel) (y : Fin V.dV → ℝ) : Fin V.dV → ℝ :=
  (cov V y ⬝ᵥ cov V y)⁻¹ • cov V y

/-- the Householder reflection exchanging `e` and `f` (unit vectors) -/
noncomputable def refl {n : ℕ} (e f : Fin n → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  w - (2 * ((f - e) ⬝ᵥ w) / ((f - e) ⬝ᵥ (f - e))) • (f - e)

lemma refl_dot {n : ℕ} (e f w : Fin n → ℝ) : refl e f w ⬝ᵥ refl e f w = w ⬝ᵥ w := by
  unfold refl
  by_cases h : (f - e) ⬝ᵥ (f - e) = 0
  · rw [h]; simp
  · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h ⊢
    rw [dotProduct_comm w f, dotProduct_comm w e]
    field_simp
    ring

lemma refl_perp {n : ℕ} {e f : Fin n → ℝ} (he : e ⬝ᵥ e = 1) (hf : f ⬝ᵥ f = 1) {w : Fin n → ℝ}
    (hw : e ⬝ᵥ w = 0) : f ⬝ᵥ refl e f w = 0 := by
  unfold refl
  by_cases h : (f - e) ⬝ᵥ (f - e) = 0
  · have h1 : f - e = 0 := dotProduct_self_eq_zero.1 h
    rw [h1]
    simp only [smul_zero, sub_zero]
    rw [sub_eq_zero.1 h1]; exact hw
  · have h2 : (f - e) ⬝ᵥ (f - e) = 2 - 2 * (f ⬝ᵥ e) := by
      simp only [sub_dotProduct, dotProduct_sub, he, hf, dotProduct_comm e f]; ring
    have h3 : f ⬝ᵥ (f - e) = 1 - f ⬝ᵥ e := by rw [dotProduct_sub, hf]
    have h4 : (f - e) ⬝ᵥ w = f ⬝ᵥ w := by rw [sub_dotProduct, hw, sub_zero]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, h3, h4, h2]
    have h5 : 1 - f ⬝ᵥ e ≠ 0 := fun h5 => h (by rw [h2]; linarith)
    have h6 : 2 * (f ⬝ᵥ w) / (2 - 2 * f ⬝ᵥ e) = (f ⬝ᵥ w) / (1 - f ⬝ᵥ e) := by
      rw [← mul_one_sub, mul_div_mul_left _ _ two_ne_zero]
    rw [h6, div_mul_cancel₀ _ h5, sub_self]

variable {V : VModel} {Mt : Type} [TopologicalSpace Mt] [T2Space Mt] [MeasurableSpace Mt]
  [BorelSpace Mt] {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}

set_option maxHeartbeats 1600000 in
/-- **The Borel evaluation map of Lemma 7.2 in isometric coordinates of `y^⊥`**, with the base row
nearest to `0`. -/
theorem exists_param_iso (h𝒟 : IsDev V dev) [SecondCountableTopology Mt] [StandardBorelSpace Mt]
    [Nonempty Mt] {Cmp : Type} [MeasurableSpace Cmp] [StandardBorelSpace Cmp] {c : Mt → Cmp}
    {s : Cmp → Mt} (hcm : Measurable c) (hsm : Measurable s)
    (hc : ∀ p q, c q = c p ↔ q ∈ Cc V dev p) (hs : ∀ p, c (s (c p)) = c p) :
    ∃ Φ : Cmp × (Fin (V.dV - 1) → ℝ) → Mt, Measurable Φ ∧
      ∀ b, IsCompleteCmp V dev c b → (∀ w, c (Φ (b, w)) = b) ∧
        ∃ (y : Fin V.dV → ℝ) (ι : (Fin (V.dV - 1) → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ)),
          Function.Injective ι ∧ V.Ωf (base V y) y = 1 ∧ (∀ w, V.Ωf (ι w) y = 0) ∧
            (∀ w, dev (Φ (b, w)) = (base V y + ι w, y)) ∧ ∀ w, ι w ⬝ᵥ ι w = w ⬝ᵥ w := by
  classical
  obtain ⟨p₀⟩ := ‹Nonempty Mt›
  have hcne : ∀ p, cov V (dev p).2 ⬝ᵥ cov V (dev p).2 ≠ 0 := fun p h => by
    have h1 := h𝒟.area p
    rw [← cov_dot, dotProduct_self_eq_zero.1 h, dotProduct_zero] at h1
    exact zero_ne_one h1
  obtain ⟨n, hn⟩ : ∃ n, V.dV = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    refine hcne p₀ ?_
    have : IsEmpty (Fin V.dV) := by rw [h0]; exact Fin.isEmpty
    exact Finset.sum_of_isEmpty _
  let e : Fin V.dV → ℝ := Pi.single ⟨0, by omega⟩ 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  -- the coordinate hyperplane
  let L : (Fin (V.dV - 1) → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ) :=
    { toFun := fun w i => if h : (i : ℕ) = 0 then 0 else w ⟨i - 1, by omega⟩
      map_add' := fun a b => by ext i; by_cases h : (i : ℕ) = 0 <;> simp [h]
      map_smul' := fun a b => by ext i; by_cases h : (i : ℕ) = 0 <;> simp [h] }
  have hLe : ∀ w, e ⬝ᵥ L w = 0 := fun w => by simp [e, L]
  have hLL : ∀ w, L w ⬝ᵥ L w = w ⬝ᵥ w := fun w => by
    let σ : Fin (V.dV - 1) → Fin V.dV := fun i => ⟨i + 1, by omega⟩
    have h1 : ∀ i, L w (σ i) = w i := fun i => by simp [L, σ]
    have hσ : Function.Injective σ := fun i j h => by
      simp only [σ, Fin.mk.injEq] at h; exact Fin.ext (by omega)
    unfold dotProduct
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ)) fun i _ hi => ?_,
      Finset.sum_image fun i _ j _ h => hσ h]
    · exact Finset.sum_congr rfl fun i _ => by rw [h1]
    · have : (i : ℕ) = 0 := by
        by_contra h
        exact hi (Finset.mem_image.2 ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by
          simp only [σ]; omega)⟩)
      have h2 : L w i = 0 := by simp [L, this]
      rw [h2, zero_mul]
  let f : (Fin V.dV → ℝ) → (Fin V.dV → ℝ) := fun y =>
    (Real.sqrt (cov V y ⬝ᵥ cov V y))⁻¹ • cov V y
  have hff : ∀ p, f (dev p).2 ⬝ᵥ f (dev p).2 = 1 := fun p => by
    have h1 := hcne p
    have h2 : 0 ≤ cov V (dev p).2 ⬝ᵥ cov V (dev p).2 :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [f, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h2, inv_mul_cancel₀ h1]
  let ι : (Fin V.dV → ℝ) → (Fin (V.dV - 1) → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ) := fun y =>
    { toFun := fun w => refl e (f y) (L w)
      map_add' := fun a b => by
        simp only [refl, map_add, dotProduct_add]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun a b => by
        simp only [refl, map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring }
  have hιι : ∀ y w, ι y w ⬝ᵥ ι y w = w ⬝ᵥ w := fun y w => (refl_dot _ _ _).trans (hLL w)
  have hιinj : ∀ y, Function.Injective (ι y) := fun y => by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 := hιι y w
    rw [hw, zero_dotProduct] at h1
    exact dotProduct_self_eq_zero.1 h1.symm
  have hιy : ∀ p w, V.Ωf (ι (dev p).2 w) (dev p).2 = 0 := fun p w => by
    have h1 : f (dev p).2 ⬝ᵥ ι (dev p).2 w = 0 := refl_perp he (hff p) (hLe w)
    rw [← cov_dot, dotProduct_comm]
    have h2 : (Real.sqrt (cov V (dev p).2 ⬝ᵥ cov V (dev p).2))⁻¹ ≠ 0 := by
      have h3 : 0 ≤ cov V (dev p).2 ⬝ᵥ cov V (dev p).2 :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact inv_ne_zero ((Real.sqrt_ne_zero h3).2 (hcne p))
    simp only [f, smul_dotProduct, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left h2
  have hbase : ∀ p, V.Ωf (base V (dev p).2) (dev p).2 = 1 := fun p => by
    rw [← cov_dot, base, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (hcne p)]
  let t : Mt × (Fin (V.dV - 1) → ℝ) → (Fin V.dV → ℝ) × (Fin V.dV → ℝ) := fun z =>
    (base V (dev z.1).2 + ι (dev z.1).2 z.2, (dev z.1).2)
  have htm : Measurable t := by
    have h2 : Measurable fun z : Mt × (Fin (V.dV - 1) → ℝ) => (dev z.1).2 :=
      (measurable_snd.comp h𝒟.cont.measurable).comp measurable_fst
    have hcv : Measurable (cov V) := (continuous_cov V).measurable
    have hdot : ∀ {β : Type} [MeasurableSpace β] {a b : β → Fin V.dV → ℝ}, Measurable a →
        Measurable b → Measurable fun z => a z ⬝ᵥ b z := fun ha hb =>
      Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp ha).mul
        ((measurable_pi_apply i).comp hb)
    have hb : Measurable (base V) := (hdot hcv hcv).inv.smul hcv
    have hf : Measurable f := (hdot hcv hcv).sqrt.inv.smul hcv
    have hL : Measurable fun z : Mt × (Fin (V.dV - 1) → ℝ) => L z.2 :=
      L.continuous_of_finiteDimensional.measurable.comp measurable_snd
    have hd : Measurable fun z : Mt × (Fin (V.dV - 1) → ℝ) => f (dev z.1).2 - e :=
      (hf.comp h2).sub_const e
    have hι : Measurable fun z : Mt × (Fin (V.dV - 1) → ℝ) => ι (dev z.1).2 z.2 :=
      hL.sub ((((hdot hd hL).const_mul 2).div (hdot hd hd)).smul hd)
    exact ((hb.comp h2).add hι).prodMk h2
  let F : Mt → Cmp × ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) := fun q => (c q, dev q)
  have hF : Measurable F := hcm.prodMk h𝒟.cont.measurable
  let S : Set Mt := {q | IsCpl V dev q}
  have hS : MeasurableSet S := (isGδ_isCpl h𝒟).measurableSet
  have hinj : InjOn F S := by
    intro q hq q' _ h
    rw [Prod.mk.injEq] at h
    exact hq.2 (mem_fibComp_self q) ((hc _ _).1 h.1.symm) h.2
  have : Nonempty Mt := ⟨p₀⟩
  refine ⟨fun z => Function.invFunOn F S (z.1, t (s z.1, z.2)),
    (measurable_invFunOn hF hS hinj).comp (measurable_fst.prodMk
      (htm.comp ((hsm.comp measurable_fst).prodMk measurable_snd))), fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := (isCompleteCmp_iff h𝒟 hc hs b).1 hb
  have key : ∀ w, F (Function.invFunOn F S (b, t (s b, w))) = (b, t (s b, w)) := fun w => by
    obtain ⟨q, hq, hqd⟩ := h2.1 (base V (dev (s b)).2 + ι (dev (s b)).2 w - (dev (s b)).1) (by
      rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, hbase, hιy, h𝒟.area]; ring)
    exact Function.invFunOn_eq ⟨q, isCpl_of_mem h𝒟 hq h2,
      Prod.ext (((hc _ _).2 hq).trans h1) (by show dev q = _; rw [hqd, add_sub_cancel])⟩
  exact ⟨fun w => congrArg Prod.fst (key w), (dev (s b)).2, ι (dev (s b)).2, hιinj _,
    hbase _, hιy _, fun w => congrArg Prod.snd (key w), hιι _⟩

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

end Sat10Top
end RationalBilliards
