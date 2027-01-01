/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscretePartner
import RationalBilliards.Sec08_Matching.TerminalDisplacementPositive

/-!
# The two terminal ends of a pair at one visit, positive stages

Paper, tex 3063–3150, 3398–3436.

* `partner_Bw`: `Sat15Com.exists_partner_B` with its correction `v₀` exported for the
  explicit operators `P_Y = PYB`, `h = hBm`;
* `HmB`, `DeB`: the two parts `H π_D`, `Δ π_D` of `h`;
* `near_pos_visit`: the developed rows of the two marked terminal ends: `X' = (X + w) / ω`,
  `ω ≈ κ`, `Y' ≈ κ Y`, and `w` is near the vector of `W⁺` with the coordinates
  `(e^j Ω(T H x, f_Y) / Ω(e, f_Y), e^j Δ x)` read at the source.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com Sat15Com Sat10Geom
open Thm18.Cover Thm18.Cover.FlatBundle Thm18.GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the corrected partner with its correction** (tex 3126–3141): `Sat15Com.exists_partner_B` with
the same proof at one source; the conclusion names the operators.  `hrs`: the second rows of the
patch are close ("The second rows need only lie in a common small chart", tex 2841–2842); given by
`Sat17Com.RowSm` -/
theorem partner_Bw {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} {P : PlaqueAtlas G Wf p} {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (ha' : P.cmp a'.2 ∈ G.completeC)
    (hh : GraphOp P a.2 a'.2 (annN G.V (labFrame G P a))
      (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin) {j : ℕ} {κ₀ σ M : ℝ} (hκ : 0 ≤ κ₀)
    (hσ : 0 ≤ σ) (hs1 : σ * κ₀ ≤ 1 / 2) (hs2 : σ * κ₀ * (2 * M) ≤ 1) {x : Fin p → ℝ}
    (hpg : G.pr (P.plaqueEv (a.2, x)) ∈ G.good)
    (hps : G.sec (G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x))
    (hM : ‖G.dev (P.plaqueEv (a.2, x))‖ ≤ M)
    (hrs : ∀ w, G.V.Ωf w (G.dev (P.plaqueEv (a.2, x))).2 = 0 → ‖w‖ ≤ 1 →
      |G.V.Ωf ((G.dev (P.plaqueEv (a.2, x))).1 + w) (labRow G P a') - 1| ≤ 1 / 2)
    (H2 : CorrBd P a.2 (Sat13Rel.trMat G j (P.plaqueEv (a.2, x))) j
      (PYB G.V (flatHom G (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a)
        (labRow G P a)).mulVecLin
      (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin κ₀ σ) :
    ∃ w, IsCorr (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))
      (PYB G.V (flatHom G (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a)
        (labRow G P a)).mulVecLin
      (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin (rowX P a.2 x) w ∧
      rowX P a'.2 (PhiB P j a a' x) = (G.V.Ωf (rowX P a.2 x + w) (labRow G P a'))⁻¹ •
        (rowX P a.2 x + w) := by
  have H1 := corrOps_B ha hh (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))
  obtain ⟨w, hw, hΦ⟩ := exists_partner ha ha' H1 H2 hσ hs1 x
  have HO := H1.toOp H2 ha x
  have hX : ‖rowX P a.2 x‖ ≤ M := (norm_fst_le _).trans hM
  obtain ⟨c1, c2, -⟩ := corr_facts HO hσ hκ hs1 hX hw
  obtain ⟨z, h3⟩ := hΦ (fun h0 => by
    have h4 := hrs w c1 (c2.trans hs2)
    rw [show G.V.Ωf ((G.dev (P.plaqueEv (a.2, x))).1 + w) (labRow G P a') = 0 from h0] at h4
    norm_num at h4)
  refine ⟨w, hw, ?_⟩
  suffices h : PhiB P j a a' x = z by
    rw [h, h3]; congr 3; exact snd_const ha' z 0
  -- the first solution
  set γ := Sat13Rel.trMat G j (P.plaqueEv (a.2, x)) with hγ
  set Km := flatHom G γ * (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *
    (flatHom G γ⁻¹ * hBm G.V (labFrame G P a) (labFrame G P a'))) with hKm
  have hKa : ∀ c, Km *ᵥ c = G.ρ γ ((PYB G.V (flatHom G γ⁻¹) (labFrame G P a)
      (labRow G P a)).mulVecLin (G.ρ γ⁻¹ ((hBm G.V (labFrame G P a)
        (labFrame G P a')).mulVecLin c))) := fun c => by
    rw [hKm, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, flatHom_mulVec, flatHom_mulVec]; rfl
  have hu : IsUnit (1 - Km).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
    have h4 : c - Km *ᵥ c = 0 := by
      have : (1 - Km) *ᵥ c = 0 := hc
      rwa [sub_mulVec, one_mulVec] at this
    have h5 := HO.norm_le hσ c
    rw [← hKa, ← sub_eq_zero.1 h4] at h5
    have h6 : σ * κ₀ * ‖c‖ ≤ 1 / 2 * ‖c‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
    exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
  have hv : vB G.V (flatHom G γ⁻¹) (flatHom G γ) (labFrame G P a) (labFrame G P a') (rowX P a.2 x)
      (labRow G P a) = rowX P a.2 x + w := by
    have h4 : (1 - Km) *ᵥ (rowX P a.2 x + w) = rowX P a.2 x := by
      have h5 : w = Km *ᵥ (rowX P a.2 x + w) := by rw [hKa]; exact hw
      rw [sub_mulVec, one_mulVec, ← h5, add_sub_cancel_right]
    show (1 - Km)⁻¹ *ᵥ _ = _
    conv_lhs => rw [← h4]
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
  have ht : IsUnit ((tailM G.V (labFrame G P a')).transpose * tailM G.V (labFrame G P a')).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
    have h4 : ((tailM G.V (labFrame G P a')).transpose * tailM G.V (labFrame G P a')) *ᵥ c = 0 := hc
    have h5 : c ⬝ᵥ ((tailM G.V (labFrame G P a')).transpose *ᵥ
        (tailM G.V (labFrame G P a') *ᵥ c)) = 0 := by rw [mulVec_mulVec, h4, dotProduct_zero]
    rw [dotProduct_mulVec, vecMul_transpose] at h5
    exact tail_inj ha' (dotProduct_self_eq_zero.1 h5)
  have h7 : (G.V.Ωf (rowX P a.2 x + w) (labRow G P a'))⁻¹ • (rowX P a.2 x + w) -
      (labFrame G P a').col 0 = tailM G.V (labFrame G P a') *ᵥ z := by
    have h8 := rowX_frame (P := P) (a := a') z ha'
    rw [h3, snd_const ha' z 0] at h8
    have h9 : labRow G P a' = (G.dev (P.plaqueEv (a'.2, 0))).2 := rfl
    rw [h9, h8, add_sub_cancel_left]
  rw [PhiB, gB_eq hpg hps, ← hγ, hv, cubeB, h7, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ht, one_mulVec]

section Parts

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {pd : ℕ}
  (P : PlaqueAtlas G Wf pd)

/-- the graph operator `h = (H + Δ) π_D` of a pair of labels -/
noncomputable def hL (a a' : ℕ × P.𝒜) : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin

/-- the absolute part `H π_D` (tex 3063–3071) -/
noncomputable def HmB (a a' : ℕ × P.𝒜) : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  (absProj G).mulVecLin ∘ₗ hL P a a'

/-- the relative part `Δ π_D` (tex 3063–3071) -/
noncomputable def DeB (a a' : ℕ × P.𝒜) : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  (1 - absProj G).mulVecLin ∘ₗ hL P a a'

variable {P}

lemma hL_split (a a' : ℕ × P.𝒜) (v : Fin G.V.dV → ℝ) :
    hL P a a' v = HmB P a a' v + DeB P a a' v := by
  show hL P a a' v = absProj G *ᵥ hL P a a' v + (1 - absProj G) *ᵥ hL P a a' v
  rw [← add_mulVec, add_sub_cancel, one_mulVec]

/-- `Δ` has values in `Q' = K ⊖ S` -/
lemma DeB_mem {a a' : ℕ × P.𝒜} (htr : IsUnit (annL G.V (labFrame G P a) (labFrame G P a')).det)
    (v : Fin G.V.dV → ℝ) : DeB P a a' v ∈ relQ G.V (labFrame G P a) := by
  have hv : hL P a a' v = gIncL G P a a' *ᵥ coF (labFrame G P a) v := hBm_apply _ _ _ _
  have hmem := gIncN_mem G.V htr (coF (labFrame G P a) v)
  refine ⟨?_, fun c hc => ?_⟩
  · show G.V.absP ((1 - absProj G) *ᵥ hL P a a' v) = 0
    rw [sub_mulVec, one_mulVec, Sat13Disc.absProj_eq, map_sub, VModel.absP_incl, sub_self]
  · show relP G.V (labFrame G P a *ᵥ c) ⬝ᵥ relP G.V ((1 - absProj G) *ᵥ hL P a a' v) = 0
    have e : relP G.V (G.V.incl (G.V.absP (hL P a a' v))) = 0 := by
      show (G.V.adapt (G.V.adapt.symm (G.V.absP (hL P a a' v), 0))).2 = 0
      rw [LinearEquiv.apply_symm_apply]
    rw [sub_mulVec, one_mulVec, Sat13Disc.absProj_eq, map_sub, e, sub_zero, hv]
    exact hmem.2 c hc

/-- the parts on the plane, in the frame -/
lemma parts_frame {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (c : Fin (pd + 1) → ℝ) :
    HmB P a a' (labFrame G P a *ᵥ c) = (absProj G * gIncL G P a a') *ᵥ c ∧
      DeB P a a' (labFrame G P a *ᵥ c) = ((1 - absProj G) * gIncL G P a a') *ᵥ c := by
  have hinj : Function.Injective (labFrame G P a).mulVec := fun x y hxy => sub_eq_zero.1
    (labFrame_injective G P ha _ (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hxy))
  have hv : hL P a a' (labFrame G P a *ᵥ c) = gIncL G P a a' *ᵥ c := by
    have h1 : hL P a a' (labFrame G P a *ᵥ c) =
      gIncL G P a a' *ᵥ coF (labFrame G P a) (labFrame G P a *ᵥ c) := hBm_apply _ _ _ _
    rw [h1, coF_frame hinj]
  constructor
  · show absProj G *ᵥ hL P a a' (labFrame G P a *ᵥ c) = _
    rw [hv, mulVec_mulVec]
  · show (1 - absProj G) *ᵥ hL P a a' (labFrame G P a *ᵥ c) = _
    rw [hv, mulVec_mulVec]

/-- the projection `P_Y` of a label at the visit `j` -/
noncomputable def PYL (P : PlaqueAtlas G Wf pd) (a : ℕ × P.𝒜) (γ : G.Γ) :
    (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a)).mulVecLin

end Parts

section Visit

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {η : Measure (unitAreaLocus A)} {s ℓ : ℕ} {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {pd : ℕ} {P : PlaqueAtlas I.G Wf pd}
  {a a' : ℕ × P.𝒜} {j : ℕ} {x : Fin pd → ℝ} {Y : unitAreaLocus A}

/-- **the rows of the terminal end of the partner** (tex 3143–3146): with `w = e^j T v₀`,
`X' = (X + w) / ω`, and `Y' - κ Y = e^{-j} T (y' - κ y)` for the same matrix `T` at both ends -/
theorem rows_pair {p p' : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (hp' : I.G.pr p' ∈ I.G.good)
    (hT : Sat13Rel.trMat I.G j p' = Sat13Rel.trMat I.G j p) {v₀ : Fin I.G.V.dV → ℝ} {ω : ℝ}
    (h1 : (I.G.dev p').1 = ω⁻¹ • ((I.G.dev p).1 + v₀)) (k : ℝ) :
    (I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr p'))).1 =
      ω⁻¹ • ((I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr p))).1 +
        Real.exp j • I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v₀) ∧
    (I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr p'))).2 -
      k • (I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr p))).2 =
        Real.exp (-(j : ℝ)) • I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ ((I.G.dev p').2 - k • (I.G.dev p).2)
        := by
  obtain ⟨a1, a2⟩ := rows_term hp j
  obtain ⟨b1, b2⟩ := rows_term hp' j
  rw [hT] at b1 b2
  have e1 : Real.exp j * Real.exp (-(j : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e2 : Real.exp (-(j : ℝ)) * Real.exp j = 1 := by rw [mul_comm]; exact e1
  constructor
  · have h2 := congrArg (Real.exp j • ·) b1
    rw [smul_smul, e1, one_smul, h1, map_smul, map_add, a1] at h2
    rw [← h2, smul_comm, smul_add, smul_smul, e1, one_smul]
  · rw [map_sub, map_smul, a2, b2, smul_sub, smul_smul, e2, one_smul, smul_comm _ k, smul_smul _ _
      ((I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr p))).2), e2, one_smul]

/-- **the two terminal ends at one visit of a positive stage** (tex 3098–3150, 3398–3436).
Data of the visit: `VisAt`; frame of `W⁺` at the terminal lift: `FrAt`; the conclusions of
`exists_line` (`hw`, `h1`, `heH`, `key`), of `exists_rowY` (`hrow`), the numbers of the correction
(`hBd`, `hP`), the sizes of `H`, `Δ` (eq:HD), the correction `v₀` and the partner `p'`.  With
`κ = Ω(x, y')` -/
theorem near_pos_visit {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} (V : VisAt FI Fl η ℓ P a x j Y)
    (ha' : P.cmp a'.2 ∈ I.G.completeC) (hSK : I.relStab η ≤ I.G.V.K) (hℓ : ℓ + 1 ≤ I.G.V.N - 2)
    (H : FrAt FI Fl η s ℓ D (I.G.sec Y))
    (htr : IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det)
    (hh : GraphOp P a.2 a'.2 (annN I.G.V (labFrame I.G P a)) (hL P a a'))
    (hw : TermRep I FI Fl ℓ Y (wN I FI Fl hr1 Y))
    (hle : LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin ≤
      LinearMap.range (I.relPl FI Fl (ℓ + 1) (I.G.sec Y)).mulVecLin)
    (h1 : I.G.V.Ωf (eH I FI Fl hr1 ℓ Y) (fN I FI Fl hr1 Y) = 1)
    {CP C₉ ε₁ c₁ c₂ κ₀ σ M M' B err : ℝ} (hCP : 0 ≤ CP)
    (hC₉ : 0 ≤ C₉) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hκ : 0 ≤ κ₀) (hσ : 0 ≤ σ) (hs : σ * κ₀ ≤ 1 / 2)
    (hP : ∀ v, ‖PYL P a (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) v‖ ≤ CP * ‖v‖)
    (hBd : CorrBd P a.2 (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) j
      (PYL P a (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))) (hL P a a') κ₀ σ)
    (hb : 0 < bT I FI Fl hr1 j Y)
    (hH : ∀ v, ‖HmB P a a' v‖ ≤ c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖)
    (hΔ : ∀ v, ‖DeB P a a' v‖ ≤ c₂ * Real.exp (-(j : ℝ)) * ‖v‖) (heH : ‖eH I FI Fl hr1 ℓ Y‖ ≤ C₉)
    (key : ∀ v, |bT I FI Fl hr1 j Y * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ v) (fN I FI Fl hr1 Y)| ≤ C₉ * ‖v‖ ∧
      ∃ u ∈ coreD I FI Fl ℓ (P.plaqueEv (a.2, x)), ‖bT I FI Fl hr1 j Y • I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ v - (bT I FI Fl hr1 j Y * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ v) (fN I FI Fl hr1 Y)) • eH I FI Fl hr1 ℓ Y -
        I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))⁻¹ u‖ ≤
          C₉ * Real.exp (-(ε₁ * j)) * ‖v‖)
    (hrow : ∀ u, I.G.V.Ωf (I.G.dev (P.plaqueEv (a.2, x))).1 u = 0 → Real.exp (-(j : ℝ)) *
      ‖I.G.ρ (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))⁻¹ u‖ ≤ err * ‖u‖) (herr : 0 ≤ err)
    (hM : ‖I.G.dev (P.plaqueEv (a.2, x))‖ ≤ M) (hM' : ‖labRow I.G P a'‖ ≤ M') (hB : 0 ≤ B)
    (hΩ : ∀ u v : Fin I.G.V.dV → ℝ, |I.G.V.Ωf u v| ≤ B * ‖u‖ * ‖v‖)
    {v₀ : Fin I.G.V.dV → ℝ} (hv₀ : IsCorr (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))
      (PYL P a (Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)))) (hL P a a') (rowX P a.2 x) v₀)
    {x' : Fin pd → ℝ} (hx' : rowX P a'.2 x' = (I.G.V.Ωf (rowX P a.2 x + v₀) (labRow I.G P a'))⁻¹ •
      (rowX P a.2 x + v₀)) (hp'g : I.G.pr (P.plaqueEv (a'.2, x')) ∈ I.G.good)
    (hT : Sat13Rel.trMat I.G j (P.plaqueEv (a'.2, x')) =
      Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x))) :
    ∃ (ω : ℝ) (w : Fin I.G.V.dV → ℝ) (u : Fin (s + ℓ + 1) → ℝ),
      |ω - I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a')| ≤ B * (σ * κ₀ * (2 * M)) * M' ∧
      ‖w‖ ≤ κ₀ * (2 * M) ∧
      (I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a'.2, x'))))).1 =
        ω⁻¹ • ((I.G.dev (I.G.sec Y)).1 + w) ∧
      ‖(I.G.dev (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a'.2, x'))))).2 -
        I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a') • (I.G.dev (I.G.sec Y)).2‖ ≤
          err * (M' + B * M * M' * M) ∧
      ‖w - D.Z (I.G.sec Y) *ᵥ cz (Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
          (P.plaqueEv (a.2, x)))⁻¹ (HmB P a a' (rowX P a.2 x))) (fN I FI Fl hr1 Y) /
            I.G.V.Ωf (D.e (I.G.sec Y)) (fN I FI Fl hr1 Y))
        (zCo I.G.V (labFrame I.G P a) D.ιQ (Real.exp j • DeB P a a' (rowX P a.2 x))) u‖ ≤
      CP * C₉ * c₁ * Real.exp (-(ε₁ * j)) * (2 * M) +
        (C₉ * c₁ * (CP * C₉) + c₂) * (σ * κ₀ * (2 * M)) := by
  set p := P.plaqueEv (a.2, x) with hp
  set γ := Sat13Rel.trMat I.G j p with hγ
  set y' := labRow I.G P a' with hy'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans hM'
  have C : CorrOps P a.2 a'.2 (annN I.G.V (labFrame I.G P a)) (relQ I.G.V (labFrame I.G P a)) γ
      (PYL P a γ) (hL P a a') := corrOps_B V.cmpl hh γ
  have hX : ‖rowX P a.2 x‖ ≤ M := (norm_fst_le _).trans hM
  obtain ⟨c1, c2, c3⟩ := corr_facts (C.toOp hBd V.cmpl x) hσ hκ hs hX hv₀
  have hxv : ‖rowX P a.2 x + v₀‖ ≤ 2 * M := by
    refine (norm_add_le _ _).trans ?_
    have : σ * κ₀ * (2 * M) ≤ 1 / 2 * (2 * M) := mul_le_mul_of_nonneg_right hs (by positivity)
    linarith
  obtain ⟨u, hu⟩ := coords_near V hSK hℓ H C hw hle h1 hCP hC₉ hc₁ hP hb (hL_split a a')
    (DeB_mem htr) (fun v => C.fix _ (DeB_mem htr v)) hH hΔ heH key (rowX P a.2 x) v₀
  have hw0 : I.G.ρ γ⁻¹ v₀ = PYL P a γ (I.G.ρ γ⁻¹ (hL P a a' (rowX P a.2 x + v₀))) := by
    conv_lhs => rw [show v₀ = _ from hv₀]
    exact rho_cancel' _ _
  obtain ⟨r1, r2⟩ := rows_pair (p := p) (p' := P.plaqueEv (a'.2, x')) V.good hp'g hT (v₀ := v₀)
    (ω := I.G.V.Ωf (rowX P a.2 x + v₀) y') hx' (I.G.V.Ωf (rowX P a.2 x) y')
  rw [← V.term] at r1 r2
  have hy2 : (I.G.dev (P.plaqueEv (a'.2, x'))).2 = y' := snd_const ha' x' 0
  have hκn : |I.G.V.Ωf (rowX P a.2 x) y'| ≤ B * M * M' := (hΩ _ _).trans (by gcongr)
  refine ⟨I.G.V.Ωf (rowX P a.2 x + v₀) y', Real.exp j • I.G.ρ γ⁻¹ v₀, u, ?_, ?_, r1, ?_, ?_⟩
  · rw [map_add, LinearMap.add_apply, add_sub_cancel_left]
    exact (hΩ _ _).trans (by gcongr)
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact c3
  · rw [r2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hy2]
    have h5 : I.G.V.Ωf (I.G.dev p).1 (y' - I.G.V.Ωf (rowX P a.2 x) y' • (I.G.dev p).2) = 0 := by
      have h6 : I.G.V.Ωf (I.G.dev p).1 (I.G.dev p).2 = 1 := I.G.dev_area p
      rw [map_sub, map_smul, h6, smul_eq_mul, mul_one]
      exact sub_self _
    refine (hrow _ h5).trans (mul_le_mul_of_nonneg_left ?_ herr)
    refine (norm_sub_le _ _).trans (add_le_add hM' ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hκn ((norm_snd_le _).trans hM) (norm_nonneg _) (by positivity)
  · rw [hw0]
    refine hu.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hxv (by positivity)
    · exact mul_le_mul_of_nonneg_left c2 (by positivity)

end Visit

end Sat17Com
end RationalBilliards
