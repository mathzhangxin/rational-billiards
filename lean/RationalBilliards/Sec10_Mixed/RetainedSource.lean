/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.TerminalTruncations
import RationalBilliards.Sec10_Mixed.RetainedSourceBranch
import RationalBilliards.Sec10_Mixed.FlagPlaneOfRow

/-!
# A retained source of a mixed stage

`srcHit_src`: the bounds and relations that Lemma 8.5 uses at a retained source (tex 4100–4119,
4137–4201), from the compact restriction and the truncations at the terminal label; `hat_le_src`:
`|v̂| ≤ C b_j` (tex 4141–4148).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Mix

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat12Mix Sat13Mix
  Sat13Com Sat14Mix Sat10Inc GeomAtlas GeomCoords CoordData Sat15Com Sat15Mix Sat16Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat16Com Sat15Disc
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {j : ℕ} {ω : unitAreaLocus A}

/-- the matrix of the transport to the terminal point, two names -/
lemma trMat_eq_γret (hω : ω ∈ I.G.good) :
    Sat13Rel.trMat I.G j (secAtJ I.G j ω) = γret I.G j ω := by
  have hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hω
  refine mk_unique' ?_
  rw [I.G.pr_smul, show I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω from I.G.pr_sec _ hy.2]
  exact I.G.deckElt_spec _ hy

/-- **the pairing with `q_j` is the pairing with the terminal representative** (tex 2066–2067,
4222–4226): `Ω(v, q_j) = D_j⁻¹ Ω(T v, w)` -/
lemma pair_qj (hω : ω ∈ I.G.good) {z : Fin I.G.V.N → ℝ} (hz : IsQj I FI Fl hl j ω z)
    (v : Fin I.G.V.dV → ℝ) : I.G.V.Ωf v (I.G.V.incl z) =
      (depQ I FI Fl hl j ω)⁻¹ * pairT I FI Fl hl ω
        (I.G.ρ (Sat13Rel.trMat I.G j (secAtJ I.G j ω))⁻¹ v) := by
  have hgy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hω
  have hpr : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ hgy.2
  have hγ : γint I.G j 0 ω = (Sat13Rel.trMat I.G j (secAtJ I.G j ω))⁻¹ := by
    have h1 := γint_eq_trMat (I := I) (p := secAtJ I.G j ω) (by rw [hpr]; exact hgy)
      (by rw [hpr]; rfl) j
    rw [hpr, aSL_cancel, zero_add] at h1
    rw [Sat12Mix.γint_to_zero, ← h1, StageCodingV3.γint_zero]
  set T := (Sat13Rel.trMat I.G j (secAtJ I.G j ω))⁻¹ with hT
  have h2 := IsQj.transport I FI Fl hl hω hz
  rw [hγ] at h2
  rw [← I.G.ρ_symp T v (I.G.V.incl z), VModel.Ωf_apply, I.G.absP_ρ T (I.G.V.incl z),
    VModel.absP_incl, h2, mulVec_smul, dotProduct_smul, smul_eq_mul]
  rfl

variable {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {p : ℕ} {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {top : Prop}

/-- the bound of `p̂` turned orthogonal to the first row of the source -/
noncomputable def pinX (I : StratumInputs 𝔐 μ) (C : ℝ) : ℝ :=
  pinC I C + pairB I * pinC I C * C * C

/-- the constant of `|v̂| ≤ C b_j` -/
noncomputable def hatC (I : StratumInputs 𝔐 μ) (C M Mt : ℝ) : ℝ :=
  pinX I C * C * (pairB I * M * (Sat13Disc.cIn I.G.V * Mt))

lemma pinX_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ pinX I C := by
  have h1 := pinC_nonneg (I := I) C
  have h2 := pairB_nonneg I
  unfold pinX; positivity

include D Wf in
/-- **`|v̂| ≤ C b_j`** (tex 4141–4148), one half: at a source with the flag facts, `L` (C) the
compact restriction of the earlier point, `F` the flags at the terminal point, `R₀` the transport
of `v̂`, `hW` the terminal `W` pairs to zero with `F/G`, `hM, hMt` (C) the truncations at the
terminal point -/
theorem hat_le_src (h : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) top
      (I.G.V.N - 2 - (l + 1)) j) (hp : p = dw + 1) {C M Mt : ℝ} {k' : ℕ}
    (L : LowAt I FI Fl (I.G.V.N - 2 - (l + 1)) C (secAtJ I.G j ω))
    (R₀ : LiftRel lab FI Fl Pc.D (DmL Pc.D lq hlq Bq) k' j ω)
    (hW : ∀ u, pairT I FI Fl hl ω (planeAt lab Pc.D (I.G.sec ω) *ᵥ u) = 0)
    (hM : eucl (hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)) ≤ M)
    (hMt : eucl (termQ I FI Fl hl ω) ≤ Mt * eucl (I.wCan FI
      (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω))) :
    eucl (hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω)) ≤
      hatC I C M Mt * bT I FI Fl hl j ω := by
  classical
  obtain ⟨hs, V, R⟩ := h
  have hω : ω ∈ I.G.good := hs.2.1
  have hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hω
  have hC := L.nonneg
  obtain ⟨hB0, hB⟩ := (Sat15Disc.exists_pair_bd I.G.V).choose_spec
  let hd : (Sat13Rel.K85 I.G).d = I.G.V.dV := rfl
  set q := secAtJ I.G j ω with hq
  set vh := hatV lab Pc.D (DmL Pc.D lq hlq Bq) q with hvh
  set P := (rowCastL I.G hd).symm (ofC D Wf Pc.D (phS Pc lq hd)
    (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) with hPd
  have hPin := pinBd_src (D := D) (Wf := Wf) hd Pc hlq Bq hs hp V L
  obtain ⟨hα, w, hw⟩ := pin_src (D := D) (Wf := Wf) (hd := hd) hs hp (fun H hc =>
    pinL_S Pc hlq Bq hd j _ H hc)
  have hαe := αS_src (D := D) (Wf := Wf) Pc hlq Bq hs hp j
  set α := ofC D Wf Pc.D (αS Pc lq j) (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with hαd
  have e1 : α • P = vh + planeAt lab Pc.D q *ᵥ w := by
    have e2 : mixAt lab Pc.D (DmL Pc.D lq hlq Bq) q = vh + zAt lab Pc.D (DmL Pc.D lq hlq Bq) q :=
      MixGeo.mixU_split _
    rw [e2, add_right_comm] at hw
    exact add_right_cancel hw
  have hmem : P ∈ I.relStab (lab (I.G.pr q)) ⊔
      LinearMap.range (I.relPl FI Fl (I.G.V.N - 2 - (l + 1)) q).mulVecLin := by
    have e3 : α • P ∈ I.relStab (lab (I.G.pr q)) ⊔
        LinearMap.range (I.relPl FI Fl (I.G.V.N - 2 - (l + 1)) q).mulVecLin := by
      rw [e1]
      exact Submodule.add_mem _ (V.le (Submodule.mem_sup_right (Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self _)))) (V.le (Submodule.mem_sup_left ⟨w, rfl⟩))
    have e4 := Submodule.smul_mem _ α⁻¹ e3
    rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at e4
  -- `p̂` turned orthogonal to the first row
  set c := I.G.V.Ωf P (I.G.dev q).1 with hc
  set e0 : Fin (dw + 1) → ℝ := Pi.single 0 1 with he0
  have hye : planeAt lab Pc.D q *ᵥ e0 = (I.G.dev q).2 := by
    show Mw _ _ *ᵥ _ = _
    rw [Mw_mulVec]
    have e : (fun k : Fin dw => e0 k.succ) = 0 := by
      funext k; simp [he0, Fin.succ_ne_zero]
    rw [e, mulVec_zero, add_zero, he0, Pi.single_eq_same, one_smul]
  set P' := P + c • (I.G.dev q).2 with hP'
  have hyW : (I.G.dev q).2 ∈ I.relStab (lab (I.G.pr q)) ⊔
      LinearMap.range (I.relPl FI Fl (I.G.V.N - 2 - (l + 1)) q).mulVecLin :=
    V.le (Submodule.mem_sup_left ⟨e0, hye⟩)
  have hx' : I.G.V.Ωf P' (I.G.dev q).1 = 0 := by
    have h1 : I.G.V.Ωf (I.G.dev q).2 (I.G.dev q).1 = -1 := by
      rw [I.Ωf_anti, I.G.dev_area]
    rw [hP', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, smul_eq_mul, ← hc]
    ring
  have hP'm := pin_mem hy (I.relStab_le_K _)
    (Submodule.add_mem _ hmem (Submodule.smul_mem _ c hyW)) hx'
  have hPB : PinBd lab Pc.D q P' (pinX I C) := by
    have hp0 := pinC_nonneg (I := I) C
    have hc1 : |c| ≤ pairB I * pinC I C * C :=
      (hB _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hPin.up hB0) L.rowx (eucl_nonneg _)
        (mul_nonneg hB0 hp0))
    constructor
    · refine (Sat11Mix.eucl_add_le' _ _).trans (add_le_add hPin.up ?_)
      rw [Sat11Mix.eucl_smul]
      exact mul_le_mul hc1 L.rowy (eucl_nonneg _) (mul_nonneg (mul_nonneg hB0 hp0) hC)
    · intro k hk u
      have h1 := hPin.low k hk (u + c • e0)
      have h2 : P' + (k + planeAt lab Pc.D q *ᵥ u) =
          P + (k + planeAt lab Pc.D q *ᵥ (u + c • e0)) := by
        rw [mulVec_add, mulVec_smul, hye, hP']; abel
      rw [h2]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
      have h3 := pairB_nonneg I
      unfold pinX
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h3 hp0) hC) hC]
  obtain ⟨z, hz, -⟩ := existsUnique_isQj I FI Fl hl j ω
  obtain ⟨h1, -, -⟩ := pair_low hd hω hy R L hP'm hPB hz
  -- the plane `W` pairs to zero with `q_j`
  have hWq : ∀ u, I.G.V.Ωf (planeAt lab Pc.D q *ᵥ u) (I.G.V.incl z) = 0 := fun u => by
    obtain ⟨u', hu'⟩ := R₀.plane u
    rw [pair_qj hω hz, trMat_eq_γret hω, ← hu']
    rw [show (planeAt lab Pc.D (I.G.sec ω)).mulVecLin u' = planeAt lab Pc.D (I.G.sec ω) *ᵥ u' from
      rfl, hW, mul_zero]
  have h2 : α * I.G.V.Ωf P' (I.G.V.incl z) = I.G.V.Ωf vh (I.G.V.incl z) := by
    have h3 : α • P' = vh + planeAt lab Pc.D q *ᵥ (w + (α * c) • e0) := by
      rw [hP', smul_add, e1, mulVec_add, mulVec_smul, hye, smul_smul]; abel
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, h3, map_add, LinearMap.add_apply, hWq,
      add_zero]
  -- the pairing of `v̂` with `q_j` at the terminal point
  set D₀ := depQ I FI Fl hl j ω with hD₀
  have hD0 : 0 ≤ D₀ := eucl_nonneg _
  have h4 : |I.G.V.Ωf vh (I.G.V.incl z)| ≤ D₀⁻¹ * (pairB I * M * (Sat13Disc.cIn I.G.V *
      (Mt * eucl (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)
        (τB FI ω))))) := by
    obtain ⟨r, hr, u', hu'⟩ := R₀.vec
    have h5 : I.G.ρ (γret I.G j ω)⁻¹ vh = r • hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) +
        planeAt lab Pc.D (I.G.sec ω) *ᵥ u' := by
      rw [show planeAt lab Pc.D (I.G.sec ω) *ᵥ u' = _ from hu']; abel
    rw [pair_qj hω hz, trMat_eq_γret hω, h5, pairT_add, hW, add_zero, pairT_smul, abs_mul, abs_mul,
      hr, one_mul, abs_of_nonneg (inv_nonneg.2 hD0)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hD0)
    have h6 : pairT I FI Fl hl ω (hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)) =
        I.G.V.Ωf (hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω))
          (I.G.V.incl (termQ I FI Fl hl ω)) := by
      rw [VModel.Ωf_apply, VModel.absP_incl]; rfl
    rw [h6]
    exact (hB _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hM hB0)
      ((Sat13Disc.eucl_incl_le _ _).trans (mul_le_mul_of_nonneg_left hMt (Sat13Disc.cIn_nonneg _))) (eucl_nonneg _)
        (mul_nonneg hB0 ((eucl_nonneg _).trans hM)))
  have hα0 : 0 ≤ α := by rw [hαe]; exact eucl_nonneg _
  have hK0 : 0 ≤ pinX I C * C := mul_nonneg (pinX_nonneg hC) hC
  calc eucl vh = α * 1 := by rw [mul_one, hαe]
    _ ≤ α * (pinX I C * C * |I.G.V.Ωf P' (I.G.V.incl z)|) := mul_le_mul_of_nonneg_left h1 hα0
    _ = pinX I C * C * |I.G.V.Ωf vh (I.G.V.incl z)| := by
        rw [← h2, abs_mul, abs_of_nonneg hα0]; ring
    _ ≤ pinX I C * C * (D₀⁻¹ * (pairB I * M * (Sat13Disc.cIn I.G.V *
      (Mt * eucl (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)
        (τB FI ω)))))) := mul_le_mul_of_nonneg_left h4 hK0
    _ = _ := by
        show _ = pinX I C * C * (pairB I * M * (Sat13Disc.cIn I.G.V * Mt)) *
          (eucl (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)) / D₀)
        rw [div_eq_mul_inv]; ring

/-- **What is used of a retained source** (tex 4100–4119, 4137–4201), the record `Sat16Com.SrcHit`
without the compact set of the earlier point: from the compact restriction `L`, `hα`, the bound of
`q_j`, the terminal truncations `T₀, hM, hMt`, the exceptional set of Lemma 8.5 and the margin -/
theorem srcHit_src {GD : GeomData I} {Lq : ℝ} {hLq : 0 < Lq} {Lt : Set I.G.Mt}
    {Cq κt δm : ℝ} {Bad : ℕ → Set (unitAreaLocus A)} {ℓ : ℕ}
    (hℓ : ℓ = I.G.V.N - 2 - (l + 1) - 1)
    (h : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) top (I.G.V.N - 2 - (l + 1)) j)
    (hp : p = dw + 1) {na : ℕ} (hna : p + 1 + 1 + (dq - 1) + na = I.G.V.dV) {C M Mt : ℝ} {k' : ℕ}
    (L : LowAt I FI Fl (I.G.V.N - 2 - (l + 1)) C (secAtJ I.G j ω))
    (hα : eucl (hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω)) ≤ 1)
    (R₀ : LiftRel lab FI Fl Pc.D (DmL Pc.D lq hlq Bq) k' j ω)
    (hW : ∀ u, pairT I FI Fl hl ω (planeAt lab Pc.D (I.G.sec ω) *ᵥ u) = 0)
    (hM : eucl (hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)) ≤ M)
    (hMt : eucl (termQ I FI Fl hl ω) ≤ Mt * eucl (I.wCan FI
      (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)))
    (T₀ : SrcTerm D Wf Pc hlq Bq κt j ω) (bad : ω ∉ Bad j) (term : I.G.sec ω ∈ Lt)
    (qn : I.qnPin FI Fl hl j ω ≤ Cq)
    (marg : ∀ k, δm ≤ ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 k ∧
      ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 k ≤ 1 - δm) :
    SrcHit D Wf GD Pc hlq Bq hLq FI Fl hl ℓ univ Lt Cq
      (Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * (1 + 2 * κt)) (hatC I C M Mt) (splC I C) δm Bad j
      ω := by
  subst hℓ
  refine srcHit_mk (K := Sat13Rel.K85 I.G) (hd := rfl) h.1 hp (mem_univ _) bad term qn ?_
    (splitBd_src (K := Sat13Rel.K85 I.G) rfl h.1 hp h.2.1 L hna) T₀ hα
    (hat_le_src (D := D) (Wf := Wf) h hp L R₀ hW hM hMt) marg
  rw [h.2.2.eqW]
  exact le_sup_right

end Sat17Mix
end RationalBilliards
