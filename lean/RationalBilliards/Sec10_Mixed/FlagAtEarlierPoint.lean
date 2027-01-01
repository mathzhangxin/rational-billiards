/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.FlagPlanesFromLabels

/-!
# The canonical flag at the earlier point of a source, and the representative `q_j`

Paper, tex 1716–1731, 1961–1966, 4100, 4137–4141, 4198–4213.

* `harm_split`: linear algebra of the quotient pairing: for `E₀ ⊂ E₁` of codimension one, `G` the
  annihilator of `E₁` for a form given by an orthogonal matrix, and `α` orthogonal to `E₀` with
  distance one from `G`, a vector `β ∈ E₁` is at distance `|β · J α|` from `E₀`;
* `RowFl`: the facts of the flag at the earlier point of a source (the flag is transported, nested
  and self-dual, `W = S + ℝy + Ê_ℓ`); almost every source has them at every visit (`ae_rowFl`);
* `row_pair`: the representative `q_j` (`Sat10Mix.IsQj`) in the harmonic coordinates of the earlier
  point: its length is `θ_j` (`qnPin`), it kills `Ê_ℓ`, and its pairing with a vector of `Ê_{ℓ+1}`
  is the distance of this vector from `Ê_ℓ` ("by the quotient pairing", tex 4212).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Mix

/-! ## 1. Linear algebra -/

/-- the distance from `E₀` is read by the pairing with `α` ("by the quotient pairing", tex 4212) -/
theorem harm_split {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose * J = 1)
    (hA : J.transpose = -J) {E₀ E₁ G : Submodule ℝ (Fin n → ℝ)} (h01 : E₀ ≤ E₁)
    (hd : Module.finrank ℝ E₁ = Module.finrank ℝ E₀ + 1)
    (hG : Module.finrank ℝ E₁ + Module.finrank ℝ G = n)
    (hEG : ∀ e ∈ E₁, ∀ g ∈ G, e ⬝ᵥ (J *ᵥ g) = 0) {r α : Fin n → ℝ} (hr : r ⬝ᵥ r = 1)
    (hrG : ∀ g ∈ G, r ⬝ᵥ g = 0) (hα : α - r ∈ G) (h0 : ∀ e ∈ E₀, e ⬝ᵥ (J *ᵥ α) = 0)
    {β : Fin n → ℝ} (hβ : β ∈ E₁) : ∃ h ∈ E₀, eucl (β - h) = |β ⬝ᵥ (J *ᵥ α)| := by
  have hdot0 : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 0 → v = 0 := fun v h => dotProduct_self_eq_zero.1 h
  have hdJ : ∀ a b : Fin n → ℝ, (J *ᵥ a) ⬝ᵥ b = -(a ⬝ᵥ (J *ᵥ b)) := fun a b => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  have hJJ : ∀ a : Fin n → ℝ, J *ᵥ (J *ᵥ a) = -a := fun a => by
    have h1 : J.transpose *ᵥ (J *ᵥ a) = a := by rw [mulVec_mulVec, hJ, one_mulVec]
    rw [hA, neg_mulVec] at h1
    rw [← h1, neg_neg, h1]
  have hinj : Function.Injective J.mulVecLin := fun a b h => by
    have h1 := congrArg (fun v => J *ᵥ v) h
    simp only [mulVecLin_apply, hJJ] at h1
    exact neg_injective h1
  -- the pairing with `α` is that with `r`
  have hpr : ∀ e ∈ E₁, e ⬝ᵥ (J *ᵥ α) = e ⬝ᵥ (J *ᵥ r) := fun e he => by
    have h1 := hEG e he _ hα
    rw [mulVec_sub, dotProduct_sub] at h1
    linarith
  -- `r ∈ J E₁`
  set Q := E₁.map J.mulVecLin with hQ
  have hQG : Q ⊓ G = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨a, ha, rfl⟩, hv⟩
    refine hdot0 _ ?_
    have h1 := hEG a ha _ hv
    show (J *ᵥ a) ⬝ᵥ (J *ᵥ a) = 0
    rw [hdJ]; exact neg_eq_zero.2 h1
  have hQt : Q ⊔ G = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Q G
    rw [hQG, finrank_bot, add_zero, hQ,
      ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj E₁)] at h1
    rw [h1, hG, Module.finrank_fin_fun]
  obtain ⟨_, ⟨b, hb, rfl⟩, g, hg, hbg⟩ := Submodule.mem_sup.1 (hQt ▸ Submodule.mem_top (x := r))
  have hg0 : g = 0 := by
    refine hdot0 _ ?_
    have h1 := hrG g hg
    have h2 : (J *ᵥ b) ⬝ᵥ g = 0 := by rw [hdJ, hEG b hb g hg, neg_zero]
    rw [← hbg, add_dotProduct] at h1
    have h3 : J.mulVecLin b = J *ᵥ b := rfl
    rw [h3, h2, zero_add] at h1
    exact h1
  rw [hg0, add_zero] at hbg
  set f := J *ᵥ r with hf
  have hfE : f ∈ E₁ := by
    rw [hf, ← hbg]
    show J *ᵥ (J *ᵥ b) ∈ E₁
    rw [hJJ]; exact E₁.neg_mem hb
  have hff : f ⬝ᵥ f = 1 := by rw [hf, hdJ, hJJ, dotProduct_neg, neg_neg, hr]
  have hf0 : ∀ e ∈ E₀, e ⬝ᵥ f = 0 := fun e he => by rw [hf, ← hpr e (h01 he), h0 e he]
  -- `E₁ = E₀ ⊕ ℝ f`
  have hinf : E₀ ⊓ Submodule.span ℝ {f} = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv, hv'⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv'
    have h1 := hf0 _ hv
    rw [smul_dotProduct, hff, smul_eq_mul, mul_one] at h1
    rw [h1, zero_smul]; exact Submodule.zero_mem _
  have hfne : f ≠ 0 := fun h => by rw [h, dotProduct_zero] at hff; exact zero_ne_one hff
  have hsup : E₀ ⊔ Submodule.span ℝ {f} = E₁ := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le h01
      ((Submodule.span_singleton_le_iff_mem _ _).2 hfE)) ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq E₀ (Submodule.span ℝ {f})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hfne] at h1
    rw [h1, hd]
  obtain ⟨h, hh, v, hv, hhv⟩ := Submodule.mem_sup.1 (hsup ▸ hβ)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
  refine ⟨h, hh, ?_⟩
  have h1 : β ⬝ᵥ (J *ᵥ α) = t := by
    rw [hpr β hβ, ← hhv, add_dotProduct, hf0 h hh, smul_dotProduct, hff, smul_eq_mul,
      mul_one, zero_add]
  rw [h1, ← hhv, add_sub_cancel_left, Sat11Mix.eucl_smul]
  have h2 : eucl f = 1 := by
    have := MixedCase.eucl_sq f
    rw [hff] at this
    nlinarith [eucl_nonneg f, this]
  rw [h2, mul_one]

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel
  Centered StratumDisc2 CD2 Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle DiscreteAssembly
  Sat13Disc Thm18.Sat9Len MixedForecast StageMixedV6

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-! ## 2. The flag at the earlier point -/

/-- **The facts of the canonical flag at the earlier point `a_{-j} ω` of a source** (Proposition
5.3 and tex 1716–1731, 4100; almost sure at every visit, `ae_rowFl`): the flag is a field of
planes, transported from `ω`, nested and self-dual at both points; `W = S + ℝy + Ê_{k-1}` -/
structure RowFl (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (k : ℕ)
    {dw dq : ℕ} (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (j : ℕ) (ω : unitAreaLocus A) : Prop where
  pi : ∀ k hk ω', piB FI k (Fl k hk ω').1 = ω'
  tr : ∀ k hk, Fl k hk (τB FI (SL2.aSL (-(j : ℝ)) • ω)) = SL2.aSL (-(j : ℝ)) • Fl k hk (τB FI ω)
  perp : ∀ k hk, PerpAt I FI Fl k hk (SL2.aSL (-(j : ℝ)) • ω)
  perp0 : ∀ k hk, PerpAt I FI Fl k hk ω
  nest : ∀ r (hr : r + 1 ≤ I.G.V.N - 2),
    ∃ c : Matrix (Fin (r + 1)) (Fin r) ℝ,
      frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1 =
      frS FI (r + 1) (Fl (r + 1) hr (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1 * c
  nest0 : ∀ r (hr : r + 1 ≤ I.G.V.N - 2),
    ∃ c : Matrix (Fin (r + 1)) (Fin r) ℝ, frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI ω)).1 =
      frS FI (r + 1) (Fl (r + 1) hr (τB FI ω)).1 * c
  eqW : LinearMap.range (Mw (Dl (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)).mulVecLin =
    I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
      LinearMap.range (I.relPl FI Fl (k - 1) (secAtJ I.G j ω)).mulVecLin

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {dw dq : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Dl : Lbl I → I.CoordData dw dq}

/-- the pairing of two vectors of `B` in the harmonic frame -/
lemma bframe_dot (q : I.G.Mt) (a b : Fin (I.G.V.N - 2) → ℝ) :
    (I.G.bframe q *ᵥ a) ⬝ᵥ (I.G.V.J *ᵥ (I.G.bframe q *ᵥ b)) = a ⬝ᵥ (I.G.V.Jb *ᵥ b) := by
  rw [← I.G.bframe_symp q, dotProduct_comm, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec a, ← mulVec_transpose, transpose_transpose, dotProduct_comm]

/-- **The representative `q_j` in the harmonic coordinates of the earlier point** (tex 1961–1966,
4198–4213): `z = b(q) α`, `|α| = θ_j`, and the pairing with a vector of `Ê_{ℓ+1}` is its distance
from `Ê_ℓ` -/
theorem row_pair {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {k j : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ I.G.good) (R : RowFl I FI Fl k lab Dl j ω) {z : Fin I.G.V.N → ℝ}
    (hz : IsQj I FI Fl hl j ω z) : ∃ α : Fin (I.G.V.N - 2) → ℝ,
      z = I.G.bframe (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) *ᵥ α ∧
      eucl α = I.qnPin FI Fl hl j ω ∧
      (∀ u ∈ UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) (SL2.aSL (-(j : ℝ)) • ω),
        u ⬝ᵥ (I.G.V.J *ᵥ z) = 0) ∧
      ∀ c : Fin (I.G.V.N - 2 - (l + 1)) → ℝ, ∃ h ∈ LinearMap.range
          (I.canonFrames FI Fl (I.G.V.N - 2 - (l + 1 + 1)) (SL2.aSL (-(j : ℝ)) • ω)).mulVecLin,
        eucl (I.canonFrames FI Fl (I.G.V.N - 2 - (l + 1)) (SL2.aSL (-(j : ℝ)) • ω) *ᵥ c - h) =
          |(I.canonFrames FI Fl (I.G.V.N - 2 - (l + 1)) (SL2.aSL (-(j : ℝ)) • ω) *ᵥ c) ⬝ᵥ
            (I.G.V.Jb *ᵥ α)| := by
  set y := SL2.aSL (-(j : ℝ)) • ω with hy
  set O := orthB FI y with hO
  have hOO : O * O.transpose = 1 := orthB_mul_transpose FI y
  have hbase : τB FI y = SL2.aSL (-(j : ℝ)) • τB FI ω := τB_smul FI _ hω
  set wt := I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) with hwt
  set P := Abw FI j (τB FI ω) * frS FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)).1
    with hPd
  set v := Abw FI j (τB FI ω) *ᵥ wt (τB FI ω) with hv
  have hP : 0 < gramDet P := gramDet_Abw_pos FI j _ _
  set Dj := DqΩ (Abw FI) (fun ω => frS FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) ω).1) wt j
    (τB FI ω) with hDj
  have hDr : Dj = eucl (res P v) := rfl
  -- the quotient length is positive
  have hD0 : 0 < Dj := by
    obtain ⟨c, hc⟩ := R.nest0 (l + 1) hl
    obtain ⟨E, hE, hwE⟩ := termRep_frame
      (frS_pos FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)))
      (frS_pos FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω))) hc
    exact (log_eucl_res_eq (A := Abw FI j (τB FI ω)) hE hwE (gramDet_Abw_pos FI j _ _)
      (gramDet_Abw_pos FI j _ (Fl (l + 1 + 1) hl (τB FI ω)))).1
  set q₀ := qRep I FI (Fl (l + 1) (Nat.le_of_succ_le hl)) wt j (τB FI ω) with hq₀
  have hq₀' : q₀ = Dj⁻¹ • v := rfl
  set α := O.transpose *ᵥ q₀ with hα
  have hOt : ∀ a b : Fin (I.G.V.N - 2) → ℝ, (O.transpose *ᵥ a) ⬝ᵥ (O.transpose *ᵥ b) = a ⬝ᵥ b :=
    fun a b => by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hOO,
        one_mulVec]
  -- the vector in the frame of the earlier point
  have hz1 : z = I.G.bframe (I.G.sec y) *ᵥ α := by
    have h1 : I.G.ρabs (dkB FI (I.G.sec y)) *ᵥ z =
        I.G.bframe (secB FI (toBase FI (I.G.sec y))) *ᵥ q₀ := hz
    have hρ : I.G.ρabs (dkB FI (I.G.sec y))⁻¹ * I.G.ρabs (dkB FI (I.G.sec y)) = 1 := by
      rw [← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one]
    have h2 : I.G.bframe (secB FI (toBase FI (I.G.sec y))) *ᵥ (O *ᵥ α) =
        I.G.ρabs (dkB FI (I.G.sec y)) *ᵥ (I.G.bframe (I.G.sec y) *ᵥ α) := by
      have h3 := bframe_mul_orthB FI y
      rw [τB] at h3
      calc _ = (I.G.bframe (secB FI (toBase FI (I.G.sec y))) * orthB FI y) *ᵥ α :=
            Matrix.mulVec_mulVec α _ _
        _ = (I.G.ρabs (dkB FI (I.G.sec y)) * I.G.bframe (I.G.sec y)) *ᵥ α := by rw [h3]
        _ = _ := (Matrix.mulVec_mulVec α _ _).symm
    have h4 : O *ᵥ α = q₀ := by rw [hα, mulVec_mulVec, hOO, one_mulVec]
    rw [h4, ← h1] at h2
    have h5 := congrArg (fun u => I.G.ρabs (dkB FI (I.G.sec y))⁻¹ *ᵥ u) h2
    simpa only [mulVec_mulVec, hρ, one_mulVec, ← Matrix.mul_assoc, Matrix.one_mul] using h5
  -- its length
  have hlen : eucl α = I.qnPin FI Fl hl j ω := by
    have h1 : eucl α = eucl q₀ := by unfold eucl; rw [hα, hOt]
    rw [h1, hq₀', Sat11Mix.eucl_smul, abs_of_pos (inv_pos.2 hD0)]
    show _ = eucl v / Dj
    rw [div_eq_inv_mul]
  -- it kills `Ê_ℓ`
  have h0 : ∀ u ∈ UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) y, u ⬝ᵥ (I.G.V.J *ᵥ z) = 0 := by
    intro u hu
    set Eh : Submodule ℝ (En K.d) :=
      (UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) y).map (absIn I.G hd) with hEh
    have hab : ∀ w, absL I.G hd (absIn I.G hd w) = w := fun w => by
      rw [absL_apply, absOut_absIn]
    have hEm : Eh.map (absL I.G hd) = UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) y := by
      rw [hEh, ← Submodule.map_comp]
      convert Submodule.map_id _
      exact LinearMap.ext hab
    have hH : IsEh I FI Fl hl hd j ω Eh := by
      refine ⟨?_, R.perp0 (l + 1 + 1) hl, R.nest0 (l + 1) hl⟩
      rw [hEm]
      have h1 := flatPlaneAt_UB I FI Fl R.pi (Nat.sub_le (I.G.V.N - 2) (l + 1 + 1)) y
      rw [R.tr] at h1
      exact h1
    have h1 := hH.perpQ (R.pi _ hl _) hz (e := absIn I.G hd u) ⟨u, hu, rfl⟩
    rwa [hab] at h1
  refine ⟨α, hz1, hlen, h0, fun c => ?_⟩
  have hinj : ∀ k (_ : k ≤ I.G.V.N - 2), Module.finrank ℝ
      (LinearMap.range (I.canonFrames FI Fl k y).mulVecLin) = k := fun k hk => by
    rw [LinearMap.finrank_range_of_inj (f := (I.canonFrames FI Fl k y).mulVecLin)
      (I.canonFrames_injective FI Fl hk y), Module.finrank_fin_fun]
  -- the plane `G` in harmonic coordinates
  obtain ⟨d, hdu, hdf⟩ := frS_smul_bSub FI (SL2.aSL (-(j : ℝ)))
    (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω))
  have hcG : I.canonFrames FI Fl (l + 1) y = O.transpose * (P * d) := by
    rw [canonFrames_eq I FI Fl (Nat.le_of_succ_le hl), R.tr]
    have h1 : frS FI (l + 1) (SL2.aSL (-(j : ℝ)) • Fl (l + 1) (Nat.le_of_succ_le hl)
        (τB FI ω)).1 = P * d := by
      refine Eq.trans hdf ?_
      rw [R.pi]; rfl
    rw [h1]
  have hGm : ∀ x ∈ LinearMap.range (I.canonFrames FI Fl (l + 1) y).mulVecLin,
      ∃ e, x = O.transpose *ᵥ (P *ᵥ e) := by
    rintro _ ⟨e, rfl⟩
    exact ⟨d *ᵥ e, by rw [mulVecLin_apply, hcG, ← mulVec_mulVec, ← mulVec_mulVec]⟩
  have hGm' : ∀ e, O.transpose *ᵥ (P *ᵥ e) ∈
      LinearMap.range (I.canonFrames FI Fl (l + 1) y).mulVecLin := fun e =>
    ⟨d⁻¹ *ᵥ e, by
      rw [mulVecLin_apply, hcG, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec e d d⁻¹,
        Matrix.mul_nonsing_inv _ hdu, one_mulVec]⟩
  have hsub : I.G.V.N - 2 - (l + 1) = I.G.V.N - 2 - (l + 1 + 1) + 1 := by omega
  refine harm_split (J := I.G.V.Jb) (G := LinearMap.range (I.canonFrames FI Fl (l + 1) y).mulVecLin)
    (E₁ := LinearMap.range (I.canonFrames FI Fl (I.G.V.N - 2 - (l + 1)) y).mulVecLin)
    (r := O.transpose *ᵥ (Dj⁻¹ • res P v))
    I.G.V.Jb_orth I.G.V.Jb_anti ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨c, rfl⟩
  · -- nested
    have h1 : ∀ a b : ℕ, (ha : a ≤ I.G.V.N - 2) → a = b + 1 →
        LinearMap.range (I.canonFrames FI Fl b y).mulVecLin ≤
          LinearMap.range (I.canonFrames FI Fl a y).mulVecLin := by
      rintro a b ha rfl
      obtain ⟨c, hc⟩ := R.nest b ha
      rintro _ ⟨e, rfl⟩
      refine ⟨c *ᵥ e, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, canonFrames_eq I FI Fl ha,
        canonFrames_eq I FI Fl (Nat.le_of_succ_le ha), hc]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
      rfl
    exact h1 _ _ (Nat.sub_le _ _) hsub
  · rw [hinj _ (Nat.sub_le _ _), hinj _ (Nat.sub_le _ _), hsub]
  · rw [hinj _ (Nat.sub_le _ _), hinj _ (Nat.le_of_succ_le hl)]; omega
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have h1 := UB_perp (R.perp (l + 1) (Nat.le_of_succ_le hl))
      ((mem_UB I FI Fl).2 ⟨a, rfl⟩) ((mem_UB I FI Fl).2 ⟨b, rfl⟩)
    rwa [bframe_dot] at h1
  · rw [hOt, smul_dotProduct, dotProduct_smul, ← eucl_sq, ← hDr, smul_eq_mul, smul_eq_mul]
    field_simp
  · intro x hx
    obtain ⟨e, rfl⟩ := hGm x hx
    rw [hOt, smul_dotProduct, res_dot_mulVec hP, smul_zero]
  · have h1 : α - O.transpose *ᵥ (Dj⁻¹ • res P v) = O.transpose *ᵥ (P *ᵥ (Dj⁻¹ • coef P v)) := by
      rw [hα, ← mulVec_sub, hq₀', ← smul_sub, res, sub_sub_cancel]
      simp only [mulVec_smul]
    rw [h1]; exact hGm' _
  · rintro _ ⟨a, rfl⟩
    have h1 := h0 _ ((mem_UB I FI Fl).2 ⟨a, rfl⟩)
    rwa [hz1, bframe_dot] at h1

/-- **Almost every source has the facts of the flag at every visit**, where the enlarged frame has
the plane `W = S + ℝy + Ê_{k-1}` (`hW`; tex 1716–1731, 2457–2482) -/
theorem ae_rowFl [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hFl : I.IsCanonFlag FI ν Fl)
    (hFlE : ∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) {k : ℕ}
    {S : Set (Measure (unitAreaLocus A))}
    (hW : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ,
      LinearMap.range (Mw (Dl (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)).mulVecLin =
        I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
          LinearMap.range (I.relPl FI Fl (k - 1) (secAtJ I.G j ω)).mulVecLin) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, RowFl I FI Fl k lab Dl j ω := by
  have h1 : ∀ᵐ ω ∂ν, ∀ j : ℕ,
      (∀ k hk, Fl k hk (τB FI (SL2.aSL (-(j : ℝ)) • ω)) =
        SL2.aSL (-(j : ℝ)) • Fl k hk (τB FI ω)) ∧
      (∀ k hk, PerpAt I FI Fl k hk (SL2.aSL (-(j : ℝ)) • ω)) ∧
      ∀ r (hr : r + 1 ≤ I.G.V.N - 2), ∃ c : Matrix (Fin (r + 1)) (Fin r) ℝ,
        frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1 =
          frS FI (r + 1) (Fl (r + 1) hr (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1 * c := by
    refine ae_all_iff.2 fun j => ?_
    have hmj : Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y := measurable_aSL j
    have hpj : IsProbabilityMeasure (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) :=
      (Measure.isProbabilityMeasure_map_iff hmj.aemeasurable).2 inferInstance
    have hUj := fun s => BackwardMoments.map_uSL_bwd ν hU j s
    have hgj := EarlierLaws.ae_good_earlier I ν hgood (-(j : ℝ))
    have hhj := heights_earlier hheight j
    have e1 : ∀ᵐ x ∂ν, ∀ k hk, Fl k hk (τB FI (SL2.aSL (-(j : ℝ)) • x)) =
        SL2.aSL (-(j : ℝ)) • Fl k hk (τB FI x) :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun hk =>
        Sat8Depth.ae_flag_smul FI ν hgood Fl hFl (-(j : ℝ)) (hFlE j) k hk
    have e2 : ∀ᵐ x ∂ν, ∀ k hk, PerpAt I FI Fl k hk (SL2.aSL (-(j : ℝ)) • x) :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun hk =>
        ae_of_ae_map hmj.aemeasurable (ae_perpAt hg hκ x₀ _ hgj hUj hhj (hFlE j) k hk)
    have e3 : ∀ᵐ x ∂ν, ∀ r (hr : r + 1 ≤ I.G.V.N - 2), ∃ c : Matrix (Fin (r + 1)) (Fin r) ℝ,
        frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI (SL2.aSL (-(j : ℝ)) • x))).1 =
          frS FI (r + 1) (Fl (r + 1) hr (τB FI (SL2.aSL (-(j : ℝ)) • x))).1 * c :=
      ae_all_iff.2 fun r => ae_all_iff.2 fun hr =>
        ae_of_ae_map hmj.aemeasurable (ae_nestB hg hκ x₀ _ hgj hUj hhj (hFlE j) r hr)
    filter_upwards [e1, e2, e3] with x a1 a2 a3 using ⟨a1, a2, a3⟩
  have h2 : ∀ᵐ x ∂ν, ∀ k hk, PerpAt I FI Fl k hk x :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun hk => ae_perpAt hg hκ x₀ ν hgood hU hheight hFl k hk
  have h3 : ∀ᵐ x ∂ν, ∀ r (hr : r + 1 ≤ I.G.V.N - 2), ∃ c : Matrix (Fin (r + 1)) (Fin r) ℝ,
      frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI x)).1 =
        frS FI (r + 1) (Fl (r + 1) hr (τB FI x)).1 * c :=
    ae_all_iff.2 fun r => ae_all_iff.2 fun hr => ae_nestB hg hκ x₀ ν hgood hU hheight hFl r hr
  filter_upwards [h1, h2, h3, hW] with ω a1 a2 a3 a4 hω j
  exact ⟨hFl.2.1, (a1 j).1, (a1 j).2.1, a2, (a1 j).2.2, a3, a4 hω j⟩

end Sat16Mix
end RationalBilliards
