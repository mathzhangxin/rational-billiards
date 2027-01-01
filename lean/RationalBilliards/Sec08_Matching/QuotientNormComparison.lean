/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.QuotientLateVisits
import RationalBilliards.Sec08_Matching.DepthConfiguration

/-!
# The flat and the Hodge norms of `F/G` over a compact set

"uniformly comparable to the ordinary quotient norm on compact boxes" (tex 1950–1952), "using frame
patches of compact closure" (tex 2955): `exists_normBd`, one constant for all visits over a compact
set of the base.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StratumDisc2 Sat8Depth FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
open Sat10Inc GeomAtlas MixedCase Sat13Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
  {r : ℕ} {hr : r + 1 ≤ I.G.V.N - 2} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- **the comparisons of tex 1950–1952 at the visits over `C₀`**, with one constant `C`: the norms
of
the class of the representative in `F_j/G_j`; the flat and the Hodge norm of a vector; the flat norm
    of
the unit quotient representative `q_j` (`Sat11Depth.qE`) and the norm bounded in Corollary 5.9 -/
def NormBd (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr)
    (C₀ : Set (unitAreaLocus A)) (C : ℝ≥0) : Prop :=
  ∀ j, ∀ x ∈ T.H j, SL2.aSL (-(j : ℝ)) • x ∈ C₀ →
    |Real.log |T.ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ flatRep I FI (Fl r (Nat.le_of_succ_le hr))
        (Fl (r + 1) hr) j x| - hodLog I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) j x| ≤ C ∧
      (∀ u : Fin I.G.V.N → ℝ, ‖(WithLp.toLp 2 u : Sat11Depth.EN I.G.V.N)‖ ≤ C * nHod I.G j x u) ∧
      ‖(WithLp.toLp 2 ((T.ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ flatRep I FI
        (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) j x)⁻¹ • flatRep I FI
        (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) j x) : Sat11Depth.EN I.G.V.N)‖ ≤
          C * I.qnPin FI Fl hr j x

/-- **the flat and the Hodge norm of the class of the representative in `F_j/G_j` are comparable at
the visits over a compact set of the base** (tex 1950–1952, 2955) -/
theorem exists_norm_cmp (GD : GeomData I) (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω)
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr)
    (C₀ : Set (unitAreaLocus A)) (hC₀ : IsCompact C₀) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ y ∈ C₀, y ∈ μ.support → ∀ v : Fin I.G.V.N → ℝ,
        v ⬝ᵥ v ≤ C * (v ⬝ᵥ (I.G.hodgeG (I.G.sec y) *ᵥ v))) ∧ ∀ j, ∀ x ∈ T.H j, SL2.aSL (-(j : ℝ)) •
            x ∈ C₀ →
      |Real.log |T.ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ flatRep I FI (Fl r (Nat.le_of_succ_le hr))
        (Fl (r + 1) hr) j x| - hodLog I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) j x| ≤
          Real.log C := by
  obtain ⟨L, hL, hLs⟩ := GD.sec_bdd C₀ hC₀
  obtain ⟨C, hC, hq⟩ := Sat10Mix.exists_quad_bounds_of hL (fun q => I.G.hodgeG q) I.G.hodgeG_cont
    fun q v hv => by
      rw [← Sat10Mix.hL_quad]
      refine RelFlat.dot_self_pos fun h0 => hv ?_
      have h1 := congrArg ((I.G.hL q)⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (I.G.isUnit_hL q)] using h1
  refine ⟨C, hC, fun y h1 h2 v => (hq _ (hLs y h1 h2) v).2, fun j x hx hK => ?_⟩
  set y := SL2.aSL (-(j : ℝ)) • x with hy
  set l := T.ln (PlaqueAtlasT.earlyPt P j x).1 with hl
  have hyL : I.G.sec y ∈ L := hLs y hK ((I.G.smul_mem_support_iff _ _).2 (T.hHg j hx).2)
  obtain ⟨c, hc⟩ := T.hnest j x hx
  obtain ⟨E, hE, hwE⟩ := termRep_frame (frS_pos FI r (Fl r (Nat.le_of_succ_le hr) (τB FI x)))
    (frS_pos FI (r + 1) (Fl (r + 1) hr (τB FI x))) hc
  have hD := (log_eucl_res_eq (A := Abw FI j (τB FI x)) hE hwE
    (gramDet_Abw_pos FI j _ (Fl r (Nat.le_of_succ_le hr) (τB FI x)))
    (gramDet_Abw_pos FI j _ (Fl (r + 1) hr (τB FI x)))).1
  -- the planes of the label are the planes of the flag at the visit
  have hUg : T.Gp (PlaqueAtlasT.earlyPt P j x).1 = UB I FI Fl r y :=
    (T.hGp j x hx).unique (flatPlaneAt_UB I FI Fl hπ _ _)
  have hUk : T.Gp (PlaqueAtlasT.earlyPt P j x).1 ⊔ Submodule.span ℝ {l} = UB I FI Fl (r + 1) y :=
    (T.hFp j x hx).unique (flatPlaneAt_UB I FI Fl hπ _ _)
  -- the frames at the visit are the transported frames
  have htr : ∀ (k : ℕ) (hk : k ≤ I.G.V.N - 2), Fl k hk (τB FI y) =
      SL2.aSL (-(j : ℝ)) • Fl k hk (τB FI x) → ∃ d : Matrix (Fin k) (Fin k) ℝ, IsUnit d.det ∧
        frS FI k (Fl k hk (τB FI y)).1 =
          Abw FI j (τB FI x) * frS FI k (Fl k hk (τB FI x)).1 * d := fun k hk h => by
    obtain ⟨d, hd, h1⟩ := frS_smul_bSub FI (SL2.aSL (-(j : ℝ))) (Fl k hk (τB FI x))
    refine ⟨d, hd, ?_⟩
    rw [h, h1, hπ]
    rfl
  obtain ⟨d, hd, hdg⟩ := htr r _ (Subtype.ext (T.heqg j x hx))
  obtain ⟨d', hd', hdk⟩ := htr (r + 1) _ (Subtype.ext (T.heqk j x hx))
  have hD' : 0 < DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr) ω).1)
      (I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)) j (τB FI x) := hD
  have hrep := VisitFlag.flatRep_eq (T.hHg j hx) j hD'
  have hback : ∀ (k : ℕ) (hk : k ≤ I.G.V.N - 2) (d : Matrix (Fin k) (Fin k) ℝ), IsUnit d.det →
      frS FI k (Fl k hk (τB FI y)).1 = Abw FI j (τB FI x) * frS FI k (Fl k hk (τB FI x)).1 * d →
      ∀ v, VisitFlag.frM I FI y *ᵥ ((Abw FI j (τB FI x) * frS FI k (Fl k hk (τB FI x)).1) *ᵥ v) ∈
        UB I FI Fl k y := fun k hk d hd h v => by
    refine (VisitFlag.mem_UB_frM hk).2 ⟨d⁻¹ *ᵥ v, ?_⟩
    rw [h, mulVec_mulVec (M := _ * d), Matrix.mul_assoc _ d, Matrix.mul_nonsing_inv _ hd,
      Matrix.mul_one]
  show |Real.log |l ⬝ᵥ flatRep I FI _ _ j x| - Real.log (eucl (res
    (Abw FI j (τB FI x) * frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI x)).1)
    (Abw FI j (τB FI x) *ᵥ I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)
      (τB FI x))))| ≤ Real.log C
  rw [hrep]
  refine log_cmp hC (fun b => ?_) (gramDet_Abw_pos FI j _ _) (T.hln1 j x hx)
    (fun c => T.hlnG j x hx _ (hUg ▸ hback r _ d hd hdg c)) ?_ hD
  · have h1 : b ⬝ᵥ b = (VisitFlag.frM I FI y *ᵥ b) ⬝ᵥ (I.G.hodgeG (I.G.sec y) *ᵥ (VisitFlag.frM I
      FI y *ᵥ b)) := by
      have h2 := orthB_mul_transpose FI y
      rw [VisitFlag.frM, ← mulVec_mulVec, dot_conj_mulVec, I.G.bframe_orth, one_mulVec,
          dotProduct_mulVec,
        ← mulVec_transpose, transpose_transpose, mulVec_mulVec, h2, one_mulVec]
    rw [h1]
    exact ⟨(hq _ hyL _).2, (hq _ hyL _).1⟩
  · have h1 : VisitFlag.frM I FI y *ᵥ (Abw FI j (τB FI x) *ᵥ I.wCan FI (Fl r (Nat.le_of_succ_le
      hr))
        (Fl (r + 1) hr) (τB FI x)) ∈ UB I FI Fl (r + 1) y := by
      have h2 : I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI x) =
          frS FI (r + 1) (Fl (r + 1) hr (τB FI x)).1 *ᵥ (E *ᵥ Pi.single (Fin.last r) 1) := by
        rw [mulVec_mulVec, ← hwE]
        ext a
        simp [mulVec, dotProduct, Pi.single_apply, StratumInputs.wCan]
      rw [h2, mulVec_mulVec (M := Abw FI j (τB FI x))]
      exact hback (r + 1) _ d' hd' hdk _
    rw [← hUk] at h1
    obtain ⟨g₀, hg₀, s, hs, hgs⟩ := Submodule.mem_sup.1 h1
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hs
    obtain ⟨c₀, rfl⟩ := (VisitFlag.mem_UB_frM (Nat.le_of_succ_le hr)).1 (hUg ▸ hg₀)
    refine ⟨d *ᵥ c₀, t, ?_⟩
    rw [← hgs, hdg, mulVec_mulVec (M := _ * frS FI r _)]

/-- **the comparisons over a compact set of the base hold with one constant** -/
theorem exists_normBd (GD : GeomData I) (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω)
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr)
    (C₀ : Set (unitAreaLocus A)) (hC₀ : IsCompact C₀) : ∃ C : ℝ≥0, NormBd T C₀ C := by
  obtain ⟨C, hC, h1, h2⟩ := exists_norm_cmp GD hπ T C₀ hC₀
  have hC0 : 0 < C := by linarith
  have hCC : C ≤ C * C := by nlinarith
  refine ⟨(C * C).toNNReal, fun j x hx hK => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have h3 := h2 j x hx hK
  have hs : SL2.aSL (-(j : ℝ)) • x ∈ μ.support := (I.G.smul_mem_support_iff _ _).2 (T.hHg j hx).2
  have hu : ∀ u : Fin I.G.V.N → ℝ, ‖(WithLp.toLp 2 u : Sat11Depth.EN I.G.V.N)‖ ≤
      C * nHod I.G j x u := fun u => by
    rw [← eucl_eq_norm]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC0.le (nHod_nonneg _ _ _ _), ?_⟩
    have h4 := h1 _ hK hs u
    have h5 : 0 ≤ u ⬝ᵥ (I.G.hodgeG (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) *ᵥ u) := by
      have : 0 ≤ u ⬝ᵥ u := by rw [← eucl_sq]; positivity
      exact (mul_nonneg_iff_of_pos_left hC0).1 (this.trans h4)
    rw [mul_pow, nHod, Real.sq_sqrt h5]
    exact h4.trans (mul_le_mul_of_nonneg_right (by nlinarith) h5)
  refine ⟨h3.trans ((Real.log_le_sub_one_of_pos hC0).trans (by linarith)), fun u => (hu u).trans
    (mul_le_mul_of_nonneg_right hCC (nHod_nonneg _ _ _ _)), ?_⟩
  have hD := (T.hpos j x hx).2
  set l := T.ln (PlaqueAtlasT.earlyPt P j x).1
  set v := flatRep I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) j x with hv
  have hv1 : nHod I.G j x v = eucl (Abw FI j (τB FI x) *ᵥ
      I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI x)) := by
    rw [hv, VisitFlag.flatRep_eq (T.hHg j hx) j hD, nHod_frM]
  have hq : I.qnPin FI Fl hr j x = nHod I.G j x v / DqΩ (Abw FI)
      (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr) ω).1)
      (I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)) j (τB FI x) := by
    rw [hv1]; rfl
  have hq0 : 0 ≤ I.qnPin FI Fl hr j x := by
    rw [hq]; exact div_nonneg (nHod_nonneg _ _ _ _) hD.le
  rcases eq_or_ne (l ⬝ᵥ v) 0 with h0 | h0
  · rw [h0, _root_.inv_zero, zero_smul, WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (by positivity) hq0
  have ht := abs_pos.2 h0
  set D := DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr) ω).1)
    (I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)) j (τB FI x) with hDd
  have h6 : D ≤ C * |l ⬝ᵥ v| := by
    have h7 : Real.log D ≤ Real.log (C * |l ⬝ᵥ v|) := by
      rw [Real.log_mul hC0.ne' ht.ne']
      have h8 : |Real.log |l ⬝ᵥ v| - Real.log D| ≤ Real.log C := h3
      linarith [(abs_le.1 h8).1]
    exact (Real.log_le_log_iff hD (by positivity)).1 h7
  rw [WithLp.toLp_smul, norm_smul, norm_inv, Real.norm_eq_abs, hq, inv_mul_le_iff₀ ht]
  refine (hu v).trans ?_
  have hn := nHod_nonneg I.G j x v
  rw [show |l ⬝ᵥ v| * (C * C * (nHod I.G j x v / D)) =
    C * nHod I.G j x v * ((C * |l ⬝ᵥ v|) / D) by ring]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div hD).2 h6)

/-- one constant for every compact set of the base, as a function of the set (handed to the prover
of a stage before the choices of the patches) -/
theorem exists_normFun (GD : GeomData I) (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω)
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr) :
    ∃ Cst : Set (unitAreaLocus A) → ℝ≥0, ∀ C₀, IsCompact C₀ → NormBd T C₀ (Cst C₀) := by
  classical
  refine ⟨fun C₀ => if h : IsCompact C₀ then (exists_normBd GD hπ T C₀ h).choose else 0,
    fun C₀ h => ?_⟩
  simp only [h, ↓reduceDIte]
  exact (exists_normBd GD hπ T C₀ h).choose_spec

end Sat14Disc
end RationalBilliards
