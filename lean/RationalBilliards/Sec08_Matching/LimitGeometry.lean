/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CoordinatesEmbed
import RationalBilliards.Sec08_Matching.DisplacementLimits

/-!
# The flat geometry at a limit of witnesses

The proof of Lemma 8.8 passes to a limit of pairs of terminal centres (tex 3419–3442). `LimPair` is
the position of the two limiting centres; their relation follows from the group law of the
recentering (7.8) (`cenG_recG`), because the conditional measure of a centre depends only on its
label and its larger coset. The result is `LimPair.termGeom`.
-/

open MeasureTheory Set Filter
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Geom

open Dynamics Moduli StageChartsV2 StageForecastV3 WitnessLimits Meas77 Sat8Limit
open Thm18 Thm18.StratumInputs Thm18.GeomCoords Thm18.Stage717 SheetInputs

section Group

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- the coordinates of the point `c₂` centred at the point `c₁` (the recentering (7.8) with the
generator `v` itself) -/
noncomputable def relC (c₁ c₂ : ℝ × ℝ × Q) : ℝ × ℝ × Q :=
  (c₂.1 - c₁.1, Real.exp c₁.1 * (c₂.2.1 - c₁.2.1), Real.exp c₁.1 • (c₂.2.2 - c₁.2.2))

/-- **the group law of (7.8)**: the coordinates centred at `c₂` are the recentering (eq:recenter) of
those centred at `c₁`, at the relative coordinates of `c₂` -/
lemma cenG_recG (c₁ c₂ v : ℝ × ℝ × Q) :
    cenG c₂ • (recG (relC c₁ c₂) 1 one_ne_zero • v) = cenG c₁ • v := by
  rw [recG_smul, cenG_smul, cenG_smul]
  have e1 : Real.exp (-c₂.1) * Real.exp (c₂.1 - c₁.1) = Real.exp (-c₁.1) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-c₁.1) * Real.exp c₁.1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [relC]; ring
  · simp only [relC, div_one]
    calc Real.exp (-c₂.1) * (Real.exp (c₂.1 - c₁.1) *
          (v.2.1 - Real.exp c₁.1 * (c₂.2.1 - c₁.2.1))) + c₂.2.1
        = Real.exp (-c₂.1) * Real.exp (c₂.1 - c₁.1) * v.2.1 -
          Real.exp (-c₂.1) * Real.exp (c₂.1 - c₁.1) * Real.exp c₁.1 * (c₂.2.1 - c₁.2.1) +
            c₂.2.1 := by ring
      _ = _ := by rw [e1, e2]; ring
  · simp only [relC, smul_sub, smul_smul]
    rw [← mul_assoc, e1, e2, one_smul, one_smul]
    abel

/-- two recenterings of one coordinate map differ by (eq:recenter) and an affine map of `u` -/
theorem termGeom_of_two {k w : ℕ} {Mc M : Type*} [MeasurableSpace M] {φ : (Fin w → ℝ) → ℝ≥0∞}
    {lc : Mc → Measure M} {Ψ : Mc → (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ) → M} {q₁ q₂ : Mc}
    {γ₁ : ℝ} {ξ : ℝ × ℝ × (Fin k → ℝ)} (F : (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ) → M)
    (c₁ c₂ : (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ))
    (h1 : ∀ v u, Ψ q₁ (v, u) = F (cenG c₁.1 • v, Real.exp (-c₁.1.1) • u + c₁.2))
    (h2 : ∀ v u, Ψ q₂ (v, u) = F (cenG c₂.1 • v, Real.exp (-c₂.1.1) • u + c₂.2))
    (hcoord : relC c₁.1 c₂.1 = dScale γ₁ 1 ξ) (hsame : lc q₂ = lc q₁)
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      lc q₁ = c₀ • ((theta77 φ (Ψ q₁) (lc q₁)).prod volume).map (Ψ q₁))
    (hemb : MeasurableEmbedding (Ψ q₂)) :
    Nonempty (TermGeom φ lc Ψ q₁ q₂ γ₁ (one_ne_zero (α := ℝ)) ξ) := by
  have ha₂ : Real.exp (-c₂.1.1) ≠ 0 := (Real.exp_pos _).ne'
  exact ⟨{
    hsame := hsame
    h77 := h77
    hemb := hemb
    A := ((Real.exp (-c₂.1.1))⁻¹ * Real.exp (-c₁.1.1)) • LinearMap.id
    hA := det_smul_id_ne (mul_ne_zero (inv_ne_zero ha₂) (Real.exp_pos _).ne')
    b := fun _ => (Real.exp (-c₂.1.1))⁻¹ • (c₁.2 - c₂.2)
    hb := measurable_const
    hsub := fun v u => by
      rw [h1, h2, ← hcoord, cenG_recG]
      have e : Real.exp (-c₂.1.1) • (((Real.exp (-c₂.1.1))⁻¹ * Real.exp (-c₁.1.1)) •
          LinearMap.id (R := ℝ) (M := Fin w → ℝ) u +
            (Real.exp (-c₂.1.1))⁻¹ • (c₁.2 - c₂.2)) + c₂.2 = Real.exp (-c₁.1.1) • u + c₁.2 := by
        simp only [LinearMap.id_apply, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ ha₂,
          one_mul, one_smul]
        abel
      exact congrArg (fun y => F (cenG c₁.1 • v, y)) e.symm }⟩

end Group

section Stage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **a genuine centre** (tex 3433–3435, 3359–3364: the compact set of terminal centres is chosen
"inside the graph of true conditional versions"): the frame conditions (7.3) and the coordinates at
`q`, and formula (7.7) for the conditional measure `lc η b` of its label and enlarged coset.  Each
holds at almost every centre of almost every label (`SlicePL.GoodF`: `StageFrames`; `F77.Coord77`:
`h77S`).  the step `emb` ("the coordinates (7.7) embed") is proved from `frame`
(`Sat14Com.emb_of_goodF`). -/
structure CenterOK (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    (q : I.G.Mt) : Prop where
  /-- (D) the frame conditions (7.3) -/
  frame : SlicePL.GoodF (Dl (lab (I.G.pr q))) Pf q
  /-- Formula (7.7), tex 2685–2690 -/
  f77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lc (lab (I.G.pr q)) (qcP Pf q) =
    c₀ • ((theta77 φ (PsiCL Dl lab q) (lc (lab (I.G.pr q)) (qcP Pf q))).prod volume).map
      (PsiCL Dl lab q)

/-- **The position of the two limiting terminal centres** (tex 3419–3438): both genuine, with one
label, in one enlarged coset, the second at the coordinates `𝒟_{γ₁} ξ` centred at the first, and
equal
quotient units -/
structure LimPair (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    (q₁ q₂ : I.G.Mt) (γ₁ c : ℝ) (ξ : ℝ × ℝ × (Fin dq → ℝ)) : Prop where
  ok₁ : CenterOK Pf Dl lab φ lc q₁
  ok₂ : CenterOK Pf Dl lab φ lc q₂
  hlab : lab (I.G.pr q₂) = lab (I.G.pr q₁)
  hcos : qcP Pf q₂ = qcP Pf q₁
  hcoord : relC (coordsN (Dl (lab (I.G.pr q₁))) q₁).1 (coordsN (Dl (lab (I.G.pr q₁))) q₂).1 =
    dScale γ₁ 1 ξ
  hc : c = 1

/-- **the flat geometry at the limit from the position of the centres** (tex 3436–3442: "the
coordinate change `𝖢` of (eq:recenter) between the two terminal centers") -/
theorem LimPair.termGeom (I7 : Sec7Inputs I.G)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
    {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    {q₁ q₂ : I.G.Mt} {γ₁ c : ℝ} (hc0 : c ≠ 0) {ξ : ℝ × ℝ × (Fin dq → ℝ)}
    (h : LimPair Pf Dl lab φ lc q₁ q₂ γ₁ c ξ) :
    Nonempty (TermGeom φ (fun q => lc (lab (I.G.pr q)) (qcP Pf q)) (PsiCL Dl lab) q₁ q₂ γ₁ hc0
      ξ) := by
  obtain ⟨ok₁, ok₂, hlab, hcos, hcoord, rfl⟩ := h
  have he := SlicePL.PsiN_eq_of_qcP hPc ok₁.frame hcos
  refine termGeom_of_two (PsiN (Dl (lab (I.G.pr q₁))) q₁) (coordsN (Dl (lab (I.G.pr q₁))) q₁)
    (coordsN (Dl (lab (I.G.pr q₁))) q₂) (fun v u => rfl) (fun v u => ?_) hcoord
    (by simp only [hlab, hcos]) ok₁.f77 (Sat14Com.emb_of_goodF I7 ok₂.frame)
  show PsiC (Dl (lab (I.G.pr q₂))) q₂ (v, u) = _
  rw [hlab]
  exact congrFun he _

end Stage

end Sat10Geom
end RationalBilliards
