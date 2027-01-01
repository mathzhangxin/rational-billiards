/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.GraphLink
import RationalBilliards.Sec11_Relative.WedgeOnto

/-!
# The graph data of Lemma 11.6 in rank at least two

`graphDataUPS_of_ties` (tex 4745–4896): from the retained rows of a pair of labels, with `H/d`
bounded and `Ω(x, y) = 1`, the projection of each row to `Q` along `D + C_j` (tex 4763, 4796–4797),
its displacement (tex 4828–4830) and a bounded chart `(𝓑; x, y) ≃ V` at the centre of the row, the
operators `𝖡_i` of Lemma 11.6 with their bounds.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat6RelGraph

open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9 StageChartsV2
  RelCocyclePin CocyclePinS Pencils115

/-- every subspace of `ℝ^a` of dimension `c` is the column space of a frame of volume one -/
theorem exists_unit_frame {a c : ℕ} (U : Submodule ℝ (Fin a → ℝ)) (hU : Module.finrank ℝ U = c) :
    ∃ F : Matrix (Fin a) (Fin c) ℝ, gramDet F = 1 ∧ colSpan F = U := by
  let T : (Fin a → ℝ) ≃ₗ[ℝ] En a := (WithLp.linearEquiv 2 ℝ (Fin a → ℝ)).symm
  have hn : Module.finrank ℝ (U.map T.toLinearMap) = c := by
    rw [LinearEquiv.finrank_map_eq]; exact hU
  let b : OrthonormalBasis (Fin c) ℝ (U.map T.toLinearMap) :=
    (stdOrthonormalBasis ℝ (U.map T.toLinearMap)).reindex (finCongr hn)
  refine ⟨Matrix.of fun i j => (b j : En a) i, ?_, ?_⟩
  · have h1 : (Matrix.of fun i j => (b j : En a) i).transpose *
        (Matrix.of fun i j => (b j : En a) i) = (1 : Matrix (Fin c) (Fin c) ℝ) := by
      ext j j'
      have h2 : ⟪b j, b j'⟫_ℝ = if j = j' then 1 else 0 :=
        orthonormal_iff_ite.1 b.orthonormal j j'
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h2
      rw [Matrix.one_apply, ← h2]
      simp [Matrix.mul_apply, dotProduct, mul_comm]
    rw [gramDet, h1, Matrix.det_one]
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      obtain ⟨u, hu, hu2⟩ := (b j).2
      have h : (fun i => (b j : En a) i) = u := by
        funext i
        rw [← hu2]; rfl
      change (fun i => (b j : En a) i) ∈ U
      rw [h]; exact hu
    · intro u hu
      have h1 := congrArg (fun v : U.map T.toLinearMap => WithLp.ofLp (v : En a))
        (b.sum_repr ⟨T u, Submodule.mem_map_of_mem hu⟩)
      rw [mem_colSpan_iff]
      refine ⟨fun j => b.repr ⟨T u, Submodule.mem_map_of_mem hu⟩ j, ?_⟩
      refine Eq.trans ?_ (h1.trans rfl)
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- the residual of a vector in the wedge model: `v` minus a combination of the columns of `M` -/
theorem exists_rep {d i : ℕ} (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ∃ (u : En (d - i)) (c : Fin i → ℝ), wedgeE M hM T u = v - M *ᵥ c ∧
      ‖u‖ = eucl (v - M *ᵥ c) := by
  obtain ⟨c, hc⟩ := exists_orth_residual M (by rw [hM]; exact one_pos) v
  obtain ⟨u, h1, h2⟩ := Sat6RelStage.GraphToy.wedgeE_surj M hM T hc
  exact ⟨u, c, h1, h2⟩

/-- the columns of `augM` span `ℝ x ⊕ ℝ y ⊕ col F` -/
theorem mem_range_augM {d k c : ℕ} (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ)
    {u : Fin k → ℝ} (hu : u ∈ colSpan F) (s : Fin 2 → ℝ) : ∃ v, augM e F *ᵥ v = aug e u s := by
  obtain ⟨w, rfl⟩ := mem_colSpan_iff.1 hu
  refine ⟨Fin.append s w, ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    augM, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, aug]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) (e i) <;>
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- the columns of `augM` span `ℝ x ⊕ ℝ y ⊕ col F` (converse) -/
theorem augM_mulVec_eq {d k c : ℕ} (e : Fin d ≃ Fin (k + 2)) (F : Matrix (Fin k) (Fin c) ℝ)
    (v : Fin (2 + c) → ℝ) : ∃ u ∈ colSpan F, ∃ s, augM e F *ᵥ v = aug e u s := by
  refine ⟨F *ᵥ (fun j => v (Fin.natAdd 2 j)), mem_colSpan_iff.2 ⟨_, rfl⟩,
    fun j => v (Fin.castAdd c j), ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add,
    augM, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, aug]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) (e i) <;>
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma aug_add {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (u u' : Fin k → ℝ) (s s' : Fin 2 → ℝ) :
    aug e (u + u') (s + s') = aug e u s + aug e u' s' := by
  funext i
  simp only [aug, Pi.add_apply]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) (e i) <;> simp

/-- the embedding of the coordinates of `𝓑` -/
def augL {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) : (Fin k → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun u := aug e u 0
  map_add' u u' := by
    have := aug_add e u u' 0 0
    rwa [add_zero] at this
  map_smul' a u := by
    funext i
    simp only [aug, Pi.smul_apply, RingHom.id_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) (e i) <;> simp

lemma augL_apply {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (u : Fin k → ℝ) : augL e u = aug e u 0 := rfl

lemma augL_injective {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) : Function.Injective (augL e) := by
  intro u u' h
  funext a
  have h1 := congrFun h (e.symm (Fin.castAdd 2 a))
  simpa [augL_apply, aug] using h1

lemma finrank_colSpan_of_inj' {a b : ℕ} {F : Matrix (Fin a) (Fin b) ℝ}
    (hF : Function.Injective F.mulVec) : Module.finrank ℝ (colSpan F) = b := by
  rw [Pencils115.colSpan_eq_range, LinearMap.finrank_range_of_inj hF, Module.finrank_fin_fun]

lemma finrank_Kspace' (nB r : ℕ) : Module.finrank ℝ (Kspace nB r) = r := by
  rw [← Pencils115.colSpan_Kfr]
  refine finrank_colSpan_of_inj' fun w w' h => funext fun c => ?_
  have h1 := Pencils115.Kfr_mulVec_natAdd (nB := nB) w c
  have h2 := Pencils115.Kfr_mulVec_natAdd (nB := nB) w' c
  rw [← h1, ← h2, h]

section Main

variable {d dd nB r nP qk p : ℕ}

/-- the hyperplane `ker ξ_k` of `Q`: the span of the other basis vectors -/
noncomputable def K0 {Q : Submodule ℝ (En d)} (b : OrthonormalBasis (Fin qk) ℝ Q) (k : Fin qk) :
    Submodule ℝ (En d) := Submodule.span ℝ ((fun j => (b j : En d)) '' {j | j ≠ k})

lemma K0_le {Q : Submodule ℝ (En d)} (b : OrthonormalBasis (Fin qk) ℝ Q) (k : Fin qk) :
    K0 b k ≤ Q := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, -, rfl⟩
  exact (b j).2

lemma inner_K0 {Q : Submodule ℝ (En d)} (b : OrthonormalBasis (Fin qk) ℝ Q) (k : Fin qk)
    {v : En d} (hv : v ∈ K0 b k) : ⟪(b k : En d), v⟫_ℝ = 0 := by
  have hsp : K0 b k ≤ LinearMap.ker (innerSL ℝ (b k : En d)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    change ⟪(b k : En d), (b j : En d)⟫_ℝ = 0
    rw [← Submodule.coe_inner]
    exact b.orthonormal.2 (Ne.symm hj)
  exact hsp hv

lemma expand {Q : Submodule ℝ (En d)} (b : OrthonormalBasis (Fin qk) ℝ Q) {v : En d}
    (hv : v ∈ Q) : ∑ i, ⟪(b i : En d), v⟫_ℝ • (b i : En d) = v := by
  have h1 := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner]
    at h1
  exact h1

lemma sub_mem_K0 {Q : Submodule ℝ (En d)} (b : OrthonormalBasis (Fin qk) ℝ Q) (k : Fin qk)
    {v : En d} (hv : v ∈ Q) : v - ⟪(b k : En d), v⟫_ℝ • (b k : En d) ∈ K0 b k := by
  classical
  have h : v - ⟪(b k : En d), v⟫_ℝ • (b k : En d) =
      ∑ i ∈ Finset.univ.erase k, ⟪(b i : En d), v⟫_ℝ • (b i : En d) := by
    rw [sub_eq_iff_eq_add, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    exact (expand b hv).symm
  rw [h]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, Finset.ne_of_mem_erase hi, rfl⟩)

/-- the `K`-part of `D + ker ξ_k` is a hyperplane of `K` -/
lemma finrank_hyper {D Q Kv : Submodule ℝ (En d)} (hQK : Q ≤ Kv) (hKv : Kv ≤ (D ⊓ Kv) ⊔ Q)
    (b : OrthonormalBasis (Fin qk) ℝ Q) (PrQ : En d →L[ℝ] En d) (hPrD : ∀ v ∈ D, PrQ v = 0)
    (hPrQ : ∀ v ∈ Q, PrQ v = v) (k : Fin qk) :
    Module.finrank ℝ ((D ⊔ K0 b k) ⊓ Kv : Submodule ℝ (En d)) + 1 = Module.finrank ℝ Kv := by
  have hbn : ‖(b k : En d)‖ = 1 := by rw [Submodule.norm_coe]; exact b.orthonormal.1 k
  have hb0 : (b k : En d) ≠ 0 := fun h => by rw [h, norm_zero] at hbn; exact zero_ne_one hbn
  have hsup : ((D ⊔ K0 b k) ⊓ Kv) ⊔ Submodule.span ℝ {(b k : En d)} = Kv := by
    apply le_antisymm
    · refine sup_le inf_le_right ?_
      rw [Submodule.span_le, singleton_subset_iff]
      exact hQK (b k).2
    · intro v hv
      obtain ⟨a, ha, q, hq, rfl⟩ := Submodule.mem_sup.1 (hKv hv)
      have h1 := sub_mem_K0 b k hq
      have e : a + q = (a + (q - ⟪(b k : En d), q⟫_ℝ • (b k : En d))) +
          ⟪(b k : En d), q⟫_ℝ • (b k : En d) := by abel
      rw [e]
      exact Submodule.add_mem_sup ⟨Submodule.add_mem_sup ha.1 h1,
        Kv.add_mem ha.2 (hQK (K0_le b k h1))⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hinf : ((D ⊔ K0 b k) ⊓ Kv) ⊓ Submodule.span ℝ {(b k : En d)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    obtain ⟨a, ha, q, hq, h⟩ := Submodule.mem_sup.1 hv.1.1
    have h1 := congrArg (fun w => ⟪(b k : En d), PrQ w⟫_ℝ) h
    simp only [map_add, map_smul, hPrD a ha, hPrQ q (K0_le b k hq), hPrQ _ (b k).2, zero_add,
      inner_K0 b k hq, inner_smul_right, real_inner_self_eq_norm_sq, hbn] at h1
    have hc : c = 0 := by linarith
    rw [hc, zero_smul]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq ((D ⊔ K0 b k) ⊓ Kv)
    (Submodule.span ℝ {(b k : En d)})
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hb0] at h
  exact h.symm

/-- **The graph data of Lemma 11.6 in rank at least two from the row-level geometry: the
decomposition (11.4), the pencil normalization and the last coefficient are proved.**   See the
module docstring for the hypotheses. -/
theorem graphDataUPS_of_ties {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℝ Wq]
    {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m M₀ : ℕ} {ζ τ c Cz δ : ℝ}
    {Ret : Set (Fin (p + 1) → ℝ)} (hRet : Ret ⊆ Icc 0 1) {sG : ℝ≥0∞}
    (hnP : nP = nB / 2)
    -- the planes: `D`, `Q = K ⊖ S`, `K`, and `P₊ = span(x, y, Ê_n) ⊂ D`
    {D Q Kv Pd : Submodule ℝ (En d)} (hPD : Pd ≤ D) (hQK : Q ≤ Kv) (hKv : Kv ≤ (D ⊓ Kv) ⊔ Q)
    (b : OrthonormalBasis (Fin qk) ℝ Q)
    (PrQ : En d →L[ℝ] En d) (hPrD : ∀ v ∈ D, PrQ v = 0) (hPrQ : ∀ v ∈ Q, PrQ v = v)
    (hPrm : ∀ v, PrQ v ∈ Q) {Cπ : ℝ} (hPrn : ‖PrQ‖ ≤ Cπ)
    (πD : En d →L[ℝ] Wq) (H : En d →L[ℝ] En d) (φ : En d →L[ℝ] ℝ)
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin qk → ℝ)} (CL : CoverList Ret dsp M₀ ζ)
    (E : Exc115 Λn Dl δ L m dd (iPpin nB r)) (ctr : (Fin (p + 1) → ℝ) → E.Z)
    (act : SL(2, ℝ) → E.Z → E.Z) (Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ) {qS : ℕ}
    (Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ) (Cθ : ℝ) (eV : Fin dd ≃ Fin (nB + r + 2))
    (Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ)
    -- the section basis
    (x₀ : En d) (w : Fin (p + 1) → En d) {Cb : ℝ} (hCb : 0 < Cb)
    (hbasis : ∀ v ∈ D, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
    -- the rows and their displacements
    (hφ : ∀ t ∈ Ret, φ (x₀ + ∑ k, t k • w k) = 1) {CH : ℝ}
    (hH : ∀ t ∈ Ret, ‖H (x₀ + ∑ k, t k • w k)‖ ≤ CH)
    (Γ : (Fin (p + 1) → ℝ) → En d →L[ℝ] En d) {CΓ : ℝ} (hΓn : ∀ t ∈ Ret, ‖Γ t‖ ≤ CΓ)
    (hΓD : ∀ t ∈ Ret, ∀ v ∈ D, Γ t v = 0) (hΓQ : ∀ t ∈ Ret, ∀ v ∈ Q, Γ t v = v)
    (hΓm : ∀ t ∈ Ret, ∀ v, Γ t v ∈ Q)
    (hz : ∀ t ∈ Ret, ∀ i, (dsp t).2.2 i = ⟪(b i : En d), Γ t (H (x₀ + ∑ k, t k • w k))⟫_ℝ)
    (hzc : ∀ t ∈ Ret, qk * ‖(dsp t).2.2‖ ≤ Cz * c)
    -- the charts at the centers of the rows
    (X : (Fin (p + 1) → ℝ) → (Fin dd → ℝ) ≃ₗ[ℝ] En d) {CX : ℝ} (hCX : 1 ≤ CX)
    (hXn : ∀ t ∈ Ret, ∀ v, ‖X t v‖ ≤ CX * eucl v)
    (hXi : ∀ t ∈ Ret, ∀ v, eucl ((X t).symm v) ≤ CX * ‖v‖)
    (hXK : ∀ t ∈ Ret, (Kspace nB r).map ((X t).toLinearMap ∘ₗ augL eV) = Kv)
    (hXP : ∀ t ∈ Ret, ∀ u ∈ colSpan (Eh (ctr t)), ∀ s, X t (aug eV u s) ∈ Pd)
    (hXP' : ∀ t ∈ Ret, ∀ v ∈ Pd, ∃ u ∈ colSpan (Eh (ctr t)), ∃ s, v = X t (aug eV u s))
    (hEh : ∀ t ∈ Ret, Function.Injective (Eh (ctr t)).mulVec)
    (hEK : ∀ t ∈ Ret, colSpan (Eh (ctr t)) ⊓ Kspace nB r = ⊥)
    -- the splitting: `C_j = range`, killed by `Γ`; "subtracting the splitting leaves `P₊ + K`"
    (hΓS : ∀ t ∈ Ret, ∀ θ, Γ t (X t (Sc (ctr t) *ᵥ θ)) = 0)
    (hsplit : ∀ t ∈ Ret, ∀ v : En d, ‖v‖ ≤ CH + Cz * c →
      ∃ θ, eucl θ ≤ Cθ ∧ v - X t (Sc (ctr t) *ᵥ θ) ∈ Pd ⊔ Kv)
    -- the chords are horocycle arcs, the charts are flat along them, the kernel is fixed
    {hl : ℝ} (hhl : 0 < hl) {M : ℕ} (hM : 1 ≤ M * hl)
    (hctrU : ∀ t ∈ Ret, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ Ret →
      ctr (t + s • Pi.single 0 1) = act (SL2.uSL (s / hl)) (ctr t))
    (hflat : ∀ t ∈ Ret, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ Ret → ∀ v,
      X (t + s • Pi.single 0 1) (Tr (SL2.uSL (s / hl)) (ctr t) *ᵥ v) = X t v)
    (hTK : ∀ t ∈ Ret, ∀ σ, ∀ u ∈ Kspace nB r, E.T (ctr t) σ *ᵥ aug eV u 0 = aug eV u 0)
    -- the order of choices
    (hτc : 0 < τ * c) (hCk : ((qk : ℝ) + 1) * (1 + Cπ) ≤ Ck) (hc₂ : 0 ≤ c₂) (hc₂X : c₂ * CX ≤ 1)
    (hsmall : CX * (1 * (CΓ * (qk * (2 * ζ)))) ≤ Real.exp (-(Dl + 2) * m)) (hC₁ : 0 ≤ C₁)
    (hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
      (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG) :
    Nonempty (RelGraphDataUPS dd nB r Λn lam ε Dl C₁ c₂ Ck L m p Ret sG D πD H φ Q τ c Cz qk CL
      δ E (fun _ _ x => ctr x) act Tr Sc Cθ eV Eh Kv) := by
  classical
  have hbn : ∀ i, ‖(b i : En d)‖ = 1 := fun i => by
    rw [Submodule.norm_coe]; exact b.orthonormal.1 i
  have hCπ : 0 ≤ Cπ := (norm_nonneg _).trans hPrn
  have hCX0 : 0 < CX := lt_of_lt_of_le one_pos hCX
  -- the coordinates of `Q`
  let ιQ : (Fin qk → ℝ) →L[ℝ] En d :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin qk => ℝ) i).smulRight (b i : En d)
  have hιQ : ∀ q, ιQ q = ∑ i, q i • (b i : En d) := fun q => by simp [ιQ]
  have hιn : ∀ q, ‖ιQ q‖ ≤ qk * ‖q‖ := fun q => by
    rw [hιQ]
    calc ‖∑ i, q i • (b i : En d)‖ ≤ ∑ i, ‖q i • (b i : En d)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin qk, ‖q‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, hbn, mul_one]; exact norm_le_pi_norm q i
      _ = qk * ‖q‖ := by simp
  have hιm : ∀ q, ιQ q ∈ Q := fun q => by
    rw [hιQ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
  -- the maps `𝖡_i` and the rows
  let B : ℝ × ℝ × (Fin qk → ℝ) → En d →L[ℝ] En d := fun i => H - φ.smulRight (ιQ (CL.ctr i).2.2)
  let row : (Fin (p + 1) → ℝ) → En d := fun t => x₀ + ∑ k, t k • w k
  have hrowS : ∀ (t : Fin (p + 1) → ℝ) (s : ℝ),
      row (t + s • Pi.single 0 1) = row t + s • w 0 := fun t s => by
    simp only [row, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
    rw [← add_assoc]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have hBn : ∀ i ∈ CL.alts, ∀ t ∈ Ret, ‖B i (row t)‖ ≤ CH + Cz * c := fun i hi t ht => by
    obtain ⟨t', ht', e⟩ := CL.hctr i hi
    have h1 : B i (row t) = H (row t) - ιQ (dsp t').2.2 := by
      change H (row t) - φ (row t) • ιQ (CL.ctr i).2.2 = _
      rw [e, hφ t ht, one_smul]
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add (hH t ht) ((hιn _).trans (hzc t' ht')))
  let χ : (Fin (p + 1) → ℝ) → (Fin (nB + r) → ℝ) →ₗ[ℝ] En d := fun t =>
    (X t).toLinearMap ∘ₗ augL eV
  have hχi : ∀ t, Function.Injective (χ t) := fun t =>
    (X t).injective.comp (augL_injective eV)
  let Lk : Fin qk → Submodule ℝ (En d) := fun k => (D ⊔ K0 b k) ⊓ Kv
  let Kξ : Fin qk → (Fin (p + 1) → ℝ) → Submodule ℝ (Fin (nB + r) → ℝ) := fun k t =>
    (Lk k).comap (χ t)
  have hKξK : ∀ k, ∀ t ∈ Ret, Kξ k t ≤ Kspace nB r := fun k t ht u hu => by
    have h1 : χ t u ∈ Kv := hu.2
    rw [← hXK t ht] at h1
    obtain ⟨u', hu', e⟩ := h1
    rw [← hχi t e]; exact hu'
  have hKξm : ∀ k, ∀ t ∈ Ret, (Kξ k t).map (χ t) = Lk k := fun k t ht => by
    apply le_antisymm (Submodule.map_comap_le _ _)
    intro v hv
    have h1 : v ∈ Kv := hv.2
    rw [← hXK t ht] at h1
    obtain ⟨u', -, e⟩ := h1
    exact ⟨u', by change χ t u' ∈ Lk k; rw [show χ t u' = v from e]; exact hv, e⟩
  -- the wedge `p₀` of `P₊ + ker ξ_k`
  have keyP : ∀ (k : Fin qk) (t : Fin (p + 1) → ℝ),
      ∃ F : Matrix (Fin (nB + r)) (Fin (qP nB r)) ℝ, t ∈ Ret →
        gramDet F = 1 ∧ colSpan F = colSpan (Eh (ctr t)) ⊔ Kξ k t := by
    intro k t
    by_cases ht : t ∈ Ret
    · have h1 : Module.finrank ℝ (Kξ k t) + 1 = r := by
        have h2 := finrank_hyper hQK hKv b PrQ hPrD hPrQ k
        have h3 : Module.finrank ℝ ((Kξ k t).map (χ t)) = Module.finrank ℝ (Kξ k t) :=
          (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (hχi t) _)).symm
        have h4 : Module.finrank ℝ Kv = r := by
          rw [← hXK t ht]
          exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (hχi t) _)).symm.trans
            (finrank_Kspace' nB r)
        rw [hKξm k t ht] at h3
        rw [← h3, h2, h4]
      have h2 : Module.finrank ℝ (colSpan (Eh (ctr t)) ⊔ Kξ k t : Submodule ℝ _) = qP nB r := by
        have h3 := Submodule.finrank_sup_add_finrank_inf_eq (colSpan (Eh (ctr t))) (Kξ k t)
        have h4 : colSpan (Eh (ctr t)) ⊓ Kξ k t = ⊥ :=
          eq_bot_iff.2 ((inf_le_inf_left _ (hKξK k t ht)).trans (hEK t ht).le)
        rw [h4, finrank_bot, finrank_colSpan_of_inj' (hEh t ht)] at h3
        unfold qP
        omega
      obtain ⟨F, hF⟩ := exists_unit_frame _ h2
      exact ⟨F, fun _ => hF⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose P0 hP0 using keyP
  have hAs : ∀ i ∈ CL.alts, ∀ x ∈ CL.As i, x ∈ Ret := fun i hi x hx => CL.hAsR i hi hx
  -- the pencil in the wedge model
  have keyW : ∀ (i : ℝ × ℝ × (Fin qk → ℝ)) (k : Fin qk) (x : Fin (p + 1) → ℝ),
      ∃ (u u₁ : En (dd - iPpin nB r)) (c₀ c₁ : Fin (iPpin nB r) → ℝ), ∀ (hx : x ∈ Ret),
        wedgeE (augM eV (P0 k x)) ((gramDet_augM eV _).trans (hP0 k x hx).1) (E.T (ctr x)) u =
          (X x).symm (B i (row x)) - augM eV (P0 k x) *ᵥ c₀ ∧
        ‖u‖ = eucl ((X x).symm (B i (row x)) - augM eV (P0 k x) *ᵥ c₀) ∧
        wedgeE (augM eV (P0 k x)) ((gramDet_augM eV _).trans (hP0 k x hx).1) (E.T (ctr x)) u₁ =
          (X x).symm (hl • B i (w 0)) - augM eV (P0 k x) *ᵥ c₁ := by
    intro i k x
    by_cases hx : x ∈ Ret
    · obtain ⟨u, c₀, h1, h2⟩ := exists_rep (augM eV (P0 k x))
        ((gramDet_augM eV _).trans (hP0 k x hx).1) (E.T (ctr x)) ((X x).symm (B i (row x)))
      obtain ⟨u₁, c₁, h3, -⟩ := exists_rep (augM eV (P0 k x))
        ((gramDet_augM eV _).trans (hP0 k x hx).1) (E.T (ctr x)) ((X x).symm (hl • B i (w 0)))
      exact ⟨u, u₁, c₀, c₁, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hx⟩
  choose pen B₁ c₀ c₁ hW using keyW
  -- the last coefficient and the kernel vector
  let ud : (ℝ × ℝ × (Fin qk → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ := fun i k x s =>
    CX * ⟪(b k : En d), Γ (x + s • Pi.single 0 1) (B i (row (x + s • Pi.single 0 1)))⟫_ℝ
  let zs : (ℝ × ℝ × (Fin qk → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ := fun _ k x _ =>
    CX⁻¹ • (X x).symm (b k)
  -- the decomposition (11.4) at the rows of a chord
  have keyD : ∀ (i : ℝ × ℝ × (Fin qk → ℝ)) (k : Fin qk) (x : Fin (p + 1) → ℝ) (s : ℝ),
      ∃ (θ : Fin qS → ℝ) (cs : Fin (iPpin nB r) → ℝ), i ∈ CL.alts → x ∈ Ret → s ∈ Icc (-hl) hl →
        x + s • Pi.single 0 1 ∈ Ret → eucl θ ≤ Cθ ∧
        (X x).symm (B i (row (x + s • Pi.single 0 1))) = augM eV (P0 k x) *ᵥ cs +
          (X x).symm (X (x + s • Pi.single 0 1) (Sc (ctr (x + s • Pi.single 0 1)) *ᵥ θ)) +
          ud i k x s • zs i k x s := by
    intro i k x s
    by_cases hyp : i ∈ CL.alts ∧ x ∈ Ret ∧ s ∈ Icc (-hl) hl ∧ x + s • Pi.single 0 1 ∈ Ret
    · obtain ⟨hi, hx, hs, hy⟩ := hyp
      set y := x + s • Pi.single 0 1 with hydef
      obtain ⟨θ, hθ, hsp⟩ := hsplit y hy (B i (row y)) (hBn i hi y hy)
      obtain ⟨a, ha, k', hk', he⟩ := Submodule.mem_sup.1 hsp
      obtain ⟨s', hs', q, hq, rfl⟩ := Submodule.mem_sup.1 (hKv hk')
      -- the value of `Γ`
      have hΓv : Γ y (B i (row y)) = q := by
        have h1 : B i (row y) = X y (Sc (ctr y) *ᵥ θ) + (a + (s' + q)) := by
          rw [he]; abel
        rw [h1, map_add, map_add, map_add, hΓS y hy, hΓD y hy a (hPD ha), hΓD y hy s' hs'.1,
          hΓQ y hy q hq]
        simp
      set u := ⟪(b k : En d), q⟫_ℝ with hu
      have hℓ : s' + (q - u • (b k : En d)) ∈ Lk k :=
        ⟨Submodule.add_mem_sup hs'.1 (sub_mem_K0 b k hq),
          Kv.add_mem hs'.2 (hQK (K0_le b k (sub_mem_K0 b k hq)))⟩
      rw [← hKξm k x hx] at hℓ
      obtain ⟨u₂, hu₂, e₂⟩ := hℓ
      obtain ⟨u₁, hu₁, ab, e₁⟩ := hXP' x hx a ha
      have hmem : u₁ + u₂ ∈ colSpan (P0 k x) := by
        rw [(hP0 k x hx).2]; exact Submodule.add_mem_sup hu₁ hu₂
      obtain ⟨cs, hcs⟩ := mem_range_augM eV (P0 k x) hmem (ab + 0)
      refine ⟨θ, cs, fun _ _ _ _ => ⟨hθ, ?_⟩⟩
      have h1 : B i (row y) = (a + (s' + (q - u • (b k : En d)))) + X y (Sc (ctr y) *ᵥ θ) +
          u • (b k : En d) := by
        have : B i (row y) = X y (Sc (ctr y) *ᵥ θ) + (a + (s' + q)) := by rw [he]; abel
        rw [this]; abel
      have h2 : X x (augM eV (P0 k x) *ᵥ cs) = a + (s' + (q - u • (b k : En d))) := by
        rw [hcs, aug_add, map_add, ← e₁, ← e₂]; rfl
      have h3 : ud i k x s • zs i k x s = (X x).symm (u • (b k : En d)) := by
        change (CX * ⟪(b k : En d), Γ y (B i (row y))⟫_ℝ) • (CX⁻¹ • (X x).symm (b k)) = _
        have hc : CX * u * CX⁻¹ = u := by rw [mul_right_comm, mul_inv_cancel₀ hCX0.ne', one_mul]
        rw [hΓv, smul_smul, map_smul, ← hu, hc]
      rw [h3, h1, map_add, map_add, ← h2, LinearEquiv.symm_apply_apply]
    · exact ⟨0, 0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hyp⟩
  choose θd cs hD using keyD
  refine ⟨{
    hRc := hRet
    ιQ := ιQ
    Cι := qk
    hιn := hιn
    hιQ := hιm
    hdspz := hzc
    K₀ := K0 b
    cξ := fun i => (innerSL ℝ (b i : En d)).comp PrQ
    e := fun i => b i
    ab := (Dᗮ.starProjection).comp (ContinuousLinearMap.id ℝ (En d) - PrQ)
    hdec := fun v => ?_
    hcD := fun i v hv => ?_
    hcK := fun i v hv => ?_
    habD := fun v hv => ?_
    habK := fun i v hv => ?_
    he := fun i => (hbn i).le
    Cξ := 1 + Cπ
    hc := fun i => ?_
    hab := ?_
    hCk := hCk
    hτc := hτc
    x₀ := x₀
    w := w
    Cb := Cb
    hCb := hCb
    hbasis := hbasis
    hl := hl
    hhl := hhl
    M := M
    hM := hM
    pen := pen
    hpen := fun i hi k x hx => ?_
    P0 := fun _ k x => P0 k x
    hP0 := fun i hi k x hx => (hP0 k x (hAs i hi x hx)).1
    hP0E := fun _ i hi k x hx => by
      rw [(hP0 k x (hAs i hi x hx)).2]; exact le_sup_left
    hP0K := fun _ i hi k x hx => by
      rw [(hP0 k x (hAs i hi x hx)).2]
      exact sup_le_sup_left (hKξK k x (hAs i hi x hx)) _
    χ := fun _ _ x => χ x
    hχ := fun i hi k x hx => ⟨hχi x, hXK x (hAs i hi x hx)⟩
    hP0ξ := fun _ i hi k x hx => ?_
    Tc := fun _ _ x => E.T (ctr x)
    hTc := fun _ _ _ _ _ => rfl
    B₁ := B₁
    cd := fun i k x s => cs i k x s - c₀ i k x - (s / hl) • c₁ i k x
    σd := fun i k x s =>
      (X x).symm (X (x + s • Pi.single 0 1) (Sc (ctr (x + s • Pi.single 0 1)) *ᵥ θd i k x s))
    ud := ud
    zs := zs
    hdecw := fun i hi k x hx s hs hy => ?_
    hTz := fun i hi k x hx s hs hy => ?_
    hzs := fun i hi k x hx s hs hy => ?_
    hctrU := fun i hi k x hx s hs hy => hctrU x (hAs i hi x hx) s hs (hAs i hi _ hy)
    θd := θd
    hθd := fun i hi k x hx s hs hy => (hD i k x s hi (hAs i hi x hx) hs (hAs i hi _ hy)).1
    hσpin := fun i hi k x hx s hs hy => ?_
    lk := {
      hCι := Nat.cast_nonneg _
      Cφ := 1
      hφ := fun t ht => by rw [hφ t ht, abs_one]
      γ := fun k t => (innerSL ℝ (b k : En d)).comp (Γ t)
      Cγ := CΓ
      hγ := fun k t ht => ?_
      el := 0
      hlink := fun t ht k => ?_
      Cu := CX
      hCu := hCX0.le
      hudγ := fun i hi k x hx s hs hy => ?_
      hsmall := by rw [zero_add]; exact hsmall }
    hC₁ := hC₁
    hsG := hsG }⟩
  · -- hdec
    have h : ∑ i, ((innerSL ℝ (b i : En d)).comp PrQ) v • (b i : En d) = PrQ v :=
      expand b (hPrm v)
    rw [h]
    change v - (PrQ v + Dᗮ.starProjection (v - PrQ v)) ∈ D
    have h2 := Submodule.sub_starProjection_mem_orthogonal (K := Dᗮ) (v - PrQ v)
    rw [Submodule.orthogonal_orthogonal] at h2
    rwa [← sub_sub]
  · change ⟪(b i : En d), PrQ v⟫_ℝ = 0
    rw [hPrD v hv, inner_zero_right]
  · change ⟪(b i : En d), PrQ v⟫_ℝ = 0
    rw [hPrQ v (K0_le b i hv)]
    exact inner_K0 b i hv
  · change Dᗮ.starProjection (v - PrQ v) = 0
    rw [hPrD v hv, sub_zero, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
    exact hv
  · change Dᗮ.starProjection (v - PrQ v) = 0
    rw [hPrQ v (K0_le b i hv), sub_self, map_zero]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    change ‖⟪(b i : En d), PrQ v⟫_ℝ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hbn, one_mul]
    refine (PrQ.le_of_opNorm_le hPrn v).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    change ‖Dᗮ.starProjection (v - PrQ v)‖ ≤ _
    refine (Submodule.norm_starProjection_apply_le _ _).trans ((norm_sub_le _ _).trans ?_)
    have := PrQ.le_of_opNorm_le hPrn v
    linarith
  · -- hpen
    have hxR := hAs i hi x hx
    obtain ⟨-, h2, -⟩ := hW i k x hxR
    obtain ⟨u, hu, s, hus⟩ := augM_mulVec_eq eV (P0 k x) (c₀ i k x)
    have hm : X x (augM eV (P0 k x) *ᵥ c₀ i k x) ∈ D ⊔ K0 b k := by
      rw [(hP0 k x hxR).2] at hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
      have e : aug eV (u₁ + u₂) s = aug eV u₁ s + aug eV u₂ 0 := by rw [← aug_add, add_zero]
      rw [hus, e, map_add]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (hPD (hXP x hxR u₁ hu₁ s))) ?_
      have h3 : χ x u₂ ∈ Lk k := hu₂
      exact h3.1
    have h3 : infDist (B i (row x)) ((D ⊔ K0 b k : Submodule ℝ (En d)) : Set (En d)) ≤
        CX * ‖pen i k x‖ := by
      refine (infDist_le_dist_of_mem hm).trans ?_
      rw [dist_eq_norm, h2]
      have e : B i (row x) - X x (augM eV (P0 k x) *ᵥ c₀ i k x) =
          X x ((X x).symm (B i (row x)) - augM eV (P0 k x) *ᵥ c₀ i k x) := by
        rw [map_sub, LinearEquiv.apply_symm_apply]
      rw [e]
      exact hXn x hxR _
    calc c₂ * infDist (B i (row x)) ((D ⊔ K0 b k : Submodule ℝ (En d)) : Set (En d))
        ≤ c₂ * (CX * ‖pen i k x‖) := mul_le_mul_of_nonneg_left h3 hc₂
      _ = (c₂ * CX) * ‖pen i k x‖ := by ring
      _ ≤ 1 * ‖pen i k x‖ := mul_le_mul_of_nonneg_right hc₂X (norm_nonneg _)
      _ = _ := one_mul _
  · -- hP0ξ
    have hxR := hAs i hi x hx
    rw [(hP0 k x hxR).2]
    apply le_antisymm
    · rintro _ ⟨u, ⟨hu, huK⟩, rfl⟩
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
      have h1 : u₁ ∈ colSpan (Eh (ctr x)) ⊓ Kspace nB r := by
        refine ⟨hu₁, ?_⟩
        have := (Kspace nB r).sub_mem huK (hKξK k x hxR hu₂)
        rwa [add_sub_cancel_right] at this
      rw [hEK x hxR, Submodule.mem_bot] at h1
      rw [h1, zero_add]
      exact hu₂
    · intro v hv
      have h1 : v ∈ (Kξ k x).map (χ x) := by rw [hKξm k x hxR]; exact hv
      obtain ⟨u, hu, rfl⟩ := h1
      exact ⟨u, ⟨Submodule.mem_sup_right hu, hKξK k x hxR hu⟩, rfl⟩
  · -- hdecw
    have hxR := hAs i hi x hx
    obtain ⟨h1, -, h3⟩ := hW i k x hxR
    have h4 := (hD i k x s hi hxR hs (hAs i hi _ hy)).2
    rw [map_add, map_smul, h1, h3]
    have e : (X x).symm (B i (row (x + s • Pi.single 0 1))) =
        (X x).symm (B i (row x)) + (s / hl) • (X x).symm (hl • B i (w 0)) := by
      rw [hrowS, map_add, map_add, map_smul, map_smul, map_smul, smul_smul,
        div_mul_cancel₀ _ hhl.ne']
    rw [e] at h4
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub]
    rw [← sub_eq_zero] at h4 ⊢
    rw [← h4]
    abel
  · -- hTz
    have hxR := hAs i hi x hx
    have h1 : (b k : En d) ∈ Kv := hQK (b k).2
    rw [← hXK x hxR] at h1
    obtain ⟨u, hu, e⟩ := h1
    have e2 : (X x).symm (b k) = aug eV u 0 := by
      rw [← e]; exact (X x).symm_apply_apply _
    change E.T (ctr x) (s / hl) *ᵥ (CX⁻¹ • (X x).symm (b k)) = CX⁻¹ • (X x).symm (b k)
    rw [Matrix.mulVec_smul, e2, hTK x hxR _ u hu]
  · -- hzs
    have hxR := hAs i hi x hx
    change eucl (CX⁻¹ • (X x).symm (b k)) ≤ 1
    rw [MixedCase.eucl_smul, abs_of_pos (inv_pos.2 hCX0), inv_mul_le_iff₀ hCX0]
    refine (hXi x hxR _).trans ?_
    rw [hbn]
  · -- hσpin
    have hxR := hAs i hi x hx
    have hyR := hAs i hi _ hy
    apply (X (x + s • Pi.single 0 1)).injective
    rw [hflat x hxR s hs hyR, LinearEquiv.apply_symm_apply]
  · -- hγ
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hΓn t ht)) fun v => ?_
    change ‖⟪(b k : En d), Γ t v⟫_ℝ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hbn, one_mul]
    exact (Γ t).le_of_opNorm_le (hΓn t ht) v
  · -- hlink
    have h : ιQ (dsp t).2.2 = Γ t (H (x₀ + ∑ k, t k • w k)) := by
      rw [hιQ]
      simp_rw [hz t ht]
      exact expand b (hΓm t ht _)
    change |⟪(b k : En d), Γ t (H (x₀ + ∑ j, t j • w j) -
      φ (x₀ + ∑ j, t j • w j) • ιQ (dsp t).2.2)⟫_ℝ| ≤ 0
    rw [hφ t ht, one_smul, map_sub, hΓQ t ht _ (hιm _), h, sub_self, inner_zero_right, abs_zero]
  · -- hudγ
    change |CX * ⟪(b k : En d), Γ (x + s • Pi.single 0 1)
      (B i (row (x + s • Pi.single 0 1)))⟫_ℝ| ≤ _
    rw [abs_mul, abs_of_pos hCX0]
    exact le_rfl

end Main

end Sat6RelGraph
end RationalBilliards
