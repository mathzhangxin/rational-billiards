/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.FlatSplitting

/-!
# The generator `[p̂]_{D̄}` of the graph tests is bounded below

Paper, tex 4326–4331: "The generator `[p̂]_{D̄}` has norm bounded below. Indeed, the limiting
plane contains `K/Q'` and projects to `P_ℓ`, to which `p` is uniformly transverse."

* `gen_low`: the distance of `p̂` to `D̃ + Q'` at a retained earlier point with `|α| ≤ 1`, with an
  explicit constant `genK`;
* `gen_src`: the same for the vector `g` of the graph tests of a pair of labels.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas
  Sat8Rel Centered StratumDisc2 CD2 Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
  DiscreteAssembly Sat13Disc Sat14Mix Thm18.Sat9Len MixedForecast StageMixedV6 Sat9Mix Sat15Mix
  StageGraphObjs StageTestsV4 StageDiscV7 StageIncV3 StageGoodBlocks StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Dl : Lbl I → I.CoordData dw dq} {j : ℕ} {ω : unitAreaLocus A}

/-- the constant of the generator: `genK⁻¹` bounds `|[p̂]_{D̄}|` below -/
noncomputable def genK (I : StratumInputs 𝔐 μ) (Cp C : ℝ) : ℝ :=
  Cp * (1 + pairB I * C * C) + (1 + lowK I C)

lemma genK_pos (I : StratumInputs 𝔐 μ) {Cp : ℝ} (hCp : 0 ≤ Cp) {C : ℝ} (hC : 0 ≤ C) :
    0 < genK I Cp C := by
  have h1 := one_le_lowK I C
  have h2 := pairB_nonneg I
  unfold genK; positivity

/-- the vectors of `S + ℝy + Ê_k` pair to zero with the second row -/
lemma pair_y {k : ℕ} {q : I.G.Mt} {T : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hT : T ≤ I.G.V.K)
    {y : unitAreaLocus A} (hy : y ∈ I.G.good) (hq : q = I.G.sec y) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ T ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin) :
    I.G.V.Ωf v (I.G.dev q).2 = 0 := by
  subst hq
  obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 hv
  have h1 : I.G.V.absP r ∈ UB I FI Fl k y ⊔ Submodule.span ℝ {I.G.V.absP (I.G.dev (I.G.sec y)).2}
      := by
    rw [← map_relPl_sec hy hy.2]; exact ⟨r, hr, rfl⟩
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 h1
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h2 : ∀ e : Fin I.G.V.N → ℝ, e ⬝ᵥ (I.G.V.J *ᵥ e) = 0 := fun e => by
    have := dotJ_anti (I := I) e e; linarith
  rw [map_add, LinearMap.add_apply, (I.G.V.mem_K_iff _).1 (hT hs), zero_add, VModel.Ωf_apply, ← huw,
    add_dotProduct, dotJ_anti u, (UB_inB hu).2, smul_dotProduct, h2]
  simp

/-- **`p̂` is away from `D̃ + Q'`** (tex 4326–4331), at an earlier point with bounded data: `P` the
flat vector `p̂`, `z = z₀`, `αP + z` the mixed vector modulo `W` -/
theorem gen_low {k : ℕ} {C Cp α : ℝ} {y : unitAreaLocus A} (hy : y ∈ I.G.good) {q : I.G.Mt}
    (hq : q = I.G.sec y) (L : LowAt I FI Fl k C q) {P z q' x' : Fin I.G.V.dV → ℝ}
    (hW : LinearMap.range (planeAt lab Dl q).mulVecLin ≤
      I.relStab (lab (I.G.pr q)) ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin)
    (hP : P ∈ I.relStab (lab (I.G.pr q)) ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin)
    (B : PinBd lab Dl q P Cp) (hα : |α| ≤ 1) (hz : z ∈ I.G.V.K)
    (hzS : ∀ s ∈ I.relStab (lab (I.G.pr q)), z ⬝ᵥ s = 0) (hz1 : eucl z = 1) (hqK : q' ∈ I.G.V.K)
    (hqS : ∀ s ∈ I.relStab (lab (I.G.pr q)), q' ⬝ᵥ s = 0) (hqz : z ⬝ᵥ q' = 0) (t c : ℝ)
    (u : Fin (dw + 1) → ℝ)
    (hx' : x' = t • (I.G.dev q).1 + planeAt lab Dl q *ᵥ u + c • (α • P + z)) :
    1 ≤ genK I Cp C * eucl (P - x' - q') := by
  have hC := L.nonneg
  have hCp : 0 ≤ Cp := (eucl_nonneg _).trans B.up
  have hlK := one_le_lowK I C
  have hpB := pairB_nonneg I
  set γ := P - x' - q' with hγ
  set a := 1 - c * α with ha
  set w := planeAt lab Dl q *ᵥ u with hw
  have e1 : γ = (-t) • (I.G.dev q).1 + (a • P - w) + -(c • z + q') := by
    rw [hγ, hx', ha]; module
  have hv : a • P - w ∈ I.relStab (lab (I.G.pr q)) ⊔
      LinearMap.range (I.relPl FI Fl k q).mulVecLin :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (hW ⟨u, rfl⟩)
  have hK : c • z + q' ∈ I.G.V.K := I.G.V.K.add_mem (I.G.V.K.smul_mem _ hz) hqK
  -- the coefficient of the mixed vector
  have h1 : |c| ≤ (1 + lowK I C) * eucl γ := by
    have h2 := L.kpart (I.relStab_le_K _) (Submodule.add_mem_sup
      (Submodule.smul_mem _ (-t) (Submodule.mem_span_singleton_self _)) hv)
      (I.G.V.K.neg_mem hK) (fun s hs => by
        rw [neg_dotProduct, add_dotProduct, smul_dotProduct, hzS s hs, hqS s hs]; simp)
    rw [← e1] at h2
    refine le_trans ?_ h2
    have h3 := (eucl_le_of_perp (a := c • z) (b := q') (by rw [smul_dotProduct, hqz, smul_zero])).1
    rw [Sat11Mix.eucl_smul, hz1, mul_one] at h3
    refine h3.trans (le_of_eq ?_)
    rw [← neg_one_smul ℝ (c • z + q'), Sat11Mix.eucl_smul]; simp
  -- the coefficient of the first row
  have h4 : |t| ≤ pairB I * C * eucl γ := by
    have h5 : I.G.V.Ωf γ (I.G.dev q).2 = -t := by
      rw [e1, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        pair_y (I.relStab_le_K _) hy hq hv, (I.G.V.mem_K_iff _).1 (I.G.V.K.neg_mem hK), map_smul,
        LinearMap.smul_apply, I.G.dev_area]
      simp
    have h6 := pairB_le I γ (I.G.dev q).2
    rw [h5, abs_neg] at h6
    refine h6.trans ?_
    have := mul_le_mul_of_nonneg_left L.rowy (mul_nonneg hpB (eucl_nonneg γ))
    linarith
  -- the coefficient of `p̂`
  have h7 : |a| ≤ Cp * ((1 + pairB I * C * C) * eucl γ) := by
    rcases eq_or_ne a 0 with h0 | h0
    · rw [h0, abs_zero]
      exact mul_nonneg hCp (mul_nonneg (by positivity) (eucl_nonneg _))
    have h8 := B.low (a⁻¹ • -(c • z + q')) (I.G.V.K.smul_mem _ (I.G.V.K.neg_mem hK)) (-(a⁻¹ • u))
    have h9 : P + (a⁻¹ • -(c • z + q') + planeAt lab Dl q *ᵥ (-(a⁻¹ • u))) =
        a⁻¹ • (γ + t • (I.G.dev q).1) := by
      have h10 : a⁻¹ • (a • P) = P := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [mulVec_neg, mulVec_smul, ← hw, e1]
      nth_rewrite 1 [← h10]
      module
    rw [h9, Sat11Mix.eucl_smul, abs_inv] at h8
    have h11 : 0 < |a| := abs_pos.2 h0
    have h12 : |a| ≤ Cp * eucl (γ + t • (I.G.dev q).1) := by
      calc |a| = |a| * 1 := (mul_one _).symm
        _ ≤ |a| * (Cp * (|a|⁻¹ * eucl (γ + t • (I.G.dev q).1))) :=
            mul_le_mul_of_nonneg_left h8 h11.le
        _ = _ := by field_simp
    refine h12.trans (mul_le_mul_of_nonneg_left ?_ hCp)
    have h13 := Sat11Mix.eucl_add_le' γ (t • (I.G.dev q).1)
    rw [Sat11Mix.eucl_smul] at h13
    have h14 := mul_le_mul h4 L.rowx (eucl_nonneg _)
      (mul_nonneg (mul_nonneg hpB hC) (eucl_nonneg γ))
    linarith
  have h15 : (1 : ℝ) ≤ |a| + |c| := by
    have h16 : (1 : ℝ) = a + c * α := by rw [ha]; ring
    calc (1 : ℝ) = |a + c * α| := by rw [← h16, abs_one]
      _ ≤ |a| + |c * α| := abs_add_le _ _
      _ ≤ |a| + |c| := by
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left hα (abs_nonneg c)
          linarith
  rw [genK]
  linarith

/-- **The generator of the graph tests of a pair of labels is bounded below** (tex 4326–4331): `a` a
label on the enlarged section of a retained source, with `|α| ≤ 1` -/
theorem gen_src {Wst : Measure (unitAreaLocus A) → I.G.Cmp →
    Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {top : Prop}
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {k : ℕ}
    (h : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) top k j) (hp : p = dw + 1) {C : ℝ}
    (L : LowAt I FI Fl k C (secAtJ I.G j ω))
    (hα : |ofC D Wf Pc.D (αS Pc lq j) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1| ≤ 1)
    {a : ℕ × (atl D Wf).𝒜}
    (hs : SameEnl D Wf Pc.D (DmL Pc.D lq hlq Bq) a (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) :
    0 < (genK I (pinC I C) C)⁻¹ ∧ (genK I (pinC I C) C)⁻¹ ≤
      ‖mCLM (barM (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a) (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
          a))
        (WithLp.toLp 2 (ofC D Wf Pc.D (phS Pc lq hd) a))‖ := by
  obtain ⟨hg, V, R⟩ := h
  have hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hg.2.1
  have B := pinBd_src (D := D) (Wf := Wf) hd Pc hlq Bq hg hp V L
  have hpos : 0 < genK I (pinC I C) C := genK_pos I ((eucl_nonneg _).trans B.up) L.nonneg
  refine ⟨inv_pos.2 hpos, ?_⟩
  obtain ⟨-, g2, g3, g4, -⟩ := sameLab hd hg hp hs
  rw [g4 (phS Pc lq hd), g3]
  obtain ⟨hα0, w, hw⟩ := pin_src (D := D) (Wf := Wf) (hd := hd) hg hp (fun H hc =>
    pinL_S Pc hlq Bq hd j _ H hc)
  set P := (rowCastL I.G hd).symm (ofC D Wf Pc.D (phS Pc lq hd)
    (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) with hPd
  have hrP : WithLp.toLp 2 (ofC D Wf Pc.D (phS Pc lq hd)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) = toEn I.G hd P := by
    rw [toEn_apply]
    exact congrArg (WithLp.toLp 2) ((rowCastL I.G hd).apply_symm_apply _).symm
  set α := ofC D Wf Pc.D (αS Pc lq j) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with hαd
  have H := hg.2.2.2.1
  have hmem : P ∈ I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
      LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin := by
    have e2 : mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) =
        unitS (relQ (DmL Pc.D lq hlq Bq (lab (I.G.pr (secAtJ I.G j ω))))
          ((Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω))) •
          (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).e (secAtJ I.G j ω) +
          zAt lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) := MixGeo.mixU_split _
    have e1 := hw
    rw [e2, add_right_comm] at e1
    have e3 : α • P ∈ I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
        LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin := by
      rw [add_right_cancel e1]
      exact Submodule.add_mem _ (V.le (Submodule.mem_sup_right (Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self _)))) (V.le (Submodule.mem_sup_left ⟨w, rfl⟩))
    have e4 := Submodule.smul_mem _ α⁻¹ e3
    rwa [smul_smul, inv_mul_cancel₀ hα0, one_smul] at e4
  -- the projection to `D̃ + Q'`
  set M := Matrix.fromCols (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a)
    (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) with hM
  have h1 := projM_mem M (WithLp.ofLp (toEn I.G hd P))
  rw [hM, colS_fromCols] at h1
  obtain ⟨d', hd', q', hq', hdq⟩ := Submodule.mem_sup.1 h1
  rw [g2, ← colS_Ft_early hd hg hp] at hd'
  rw [colS_ZqF_early hd hg hp] at hq'
  obtain ⟨_, ⟨x', hx', rfl⟩, rfl⟩ := hd'
  obtain ⟨q₀, hq₀, rfl⟩ := hq'
  obtain ⟨t, u, c, hxe⟩ := mem_dtAt hx'
  obtain ⟨w1, w2, w3⟩ := (PtGeo.mem_Q' H q₀).1 hq₀
  have h2 := gen_low hy rfl L (le_sup_left.trans V.le) hmem B hα (z_mem H)
    (fun s hs => z_perp H hs) (z_unit H) w1 w2 w3 t c (u - c • w) (x' := x') (by
      rw [hxe]
      have e : mixU (DmL Pc.D lq hlq Bq (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω) =
          α • P + zAt lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) -
            planeAt lab Pc.D (secAtJ I.G j ω) *ᵥ w := by rw [hw, add_sub_cancel_right]; rfl
      rw [e, mulVec_sub, mulVec_smul]
      have e' : ∀ X Wu Ww Y : Fin I.G.V.dV → ℝ,
          t • X + Wu + c • (Y - Ww) = t • X + (Wu - c • Ww) + c • Y := fun X Wu Ww Y => by module
      exact e' _ _ _ _)
  have h3 : mCLM (barM (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a)
      (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1))
        (toEn I.G hd P) = toEn I.G hd (P - x' - q₀) := by
    have e1 : mCLM (barM (Ft hd D Wf Pc.D (DmL Pc.D lq hlq Bq) a)
        (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1))
          (toEn I.G hd P) = toEn I.G hd P -
            WithLp.toLp 2 (StageMixedV7.projM M *ᵥ WithLp.ofLp (toEn I.G hd P)) := by
      show WithLp.toLp 2 ((1 - StageMixedV7.projM M) *ᵥ _) = _
      rw [sub_mulVec, one_mulVec]; rfl
    rw [e1, ← hdq, map_sub, map_sub, sub_sub]; rfl
  rw [hrP, h3, Sat14Mix.norm_toEn, inv_le_iff_one_le_mul₀ hpos, mul_comm]
  exact h2

end Sat16Mix
end RationalBilliards
