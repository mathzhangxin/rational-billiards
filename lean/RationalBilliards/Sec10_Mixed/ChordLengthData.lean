/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GrowthAtRows
import RationalBilliards.Sec10_Mixed.TerminalAngle
import RationalBilliards.Sec10_Mixed.ChordFrames

/-!
# The data of the length test on the chords of a cube

`lenRows0_mk`: the length test of the mixed case (tex 4377–4404) on the rows of a cube, from one
component and one plane `Ê_ℓ` for all rows, earlier points in a compact set, the direction of the
cube along `y`, bounds of `H₀, p̂, x` and of the coefficient `a`, and the inequalities between the
numbers.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open Thm18 Thm18.Sat9Len Sat9Orth MixedCase MixedForecast Dynamics Moduli FlatGr Cor59Alg
  Thm18.Cover Thm18.Cover.FlatBundle Sat8HH StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7
  Sat9Mix DiscreteAssembly StageMixRelV9 Sat8Depth Thm18.StratumInputs RelFlat L57R StratumDisc2
  StratumCharts StageChartsV2 StageTestsV4 Sat10Mix Sat10Len Sat14Mix Sat15Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {K : DiscreteConstants} {hd : K.d = I.G.V.dV}

variable (I hd l) in
/-- the constant of the coordinates of a covector in an orthonormal frame (C) -/
noncomputable def covK : ℝ := ((l + 2 : ℕ) + 1) * (‖omCLM (omK I.G hd)‖ * absInC I hd)

lemma covK_nonneg : 0 ≤ covK I l hd := by
  have := absInC_nonneg I hd
  unfold covK; positivity

/-- **the coordinates of the covector `Ω(z, ·)` in an orthonormal frame are bounded by `‖z‖`** -/
lemma covCoord_le (z : En K.d) {E : Fin I.G.V.N → Fin (l + 2) → ℝ}
    (hE : E ∈ orthFrames I.G.V.N (l + 2)) :
    eucl (covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd) z) (Matrix.of E)).ofLp ≤
      covK I l hd * ‖z‖ := by
  have hE' : (Matrix.of E).transpose * Matrix.of E = 1 := hE
  have h0 := absInC_nonneg I hd
  have h1 : ‖(covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd) z) (Matrix.of E)).ofLp‖ ≤
      ‖omCLM (omK I.G hd)‖ * absInC I hd * ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    show ‖omCLM (omK I.G hd) z (absIn I.G hd (Matrix.of E *ᵥ Pi.single i 1))‖ ≤ _
    have h2 : eucl (Matrix.of E *ᵥ Pi.single i 1) = 1 := by
      have h3 : (Matrix.of E *ᵥ Pi.single i 1) ⬝ᵥ (Matrix.of E *ᵥ Pi.single i 1) = 1 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hE', one_mulVec]; simp
      rw [eucl, h3, Real.sqrt_one]
    calc _ ≤ ‖omCLM (omK I.G hd)‖ * ‖z‖ * ‖absIn I.G hd (Matrix.of E *ᵥ Pi.single i 1)‖ :=
          (omCLM (omK I.G hd)).le_opNorm₂ _ _
      _ ≤ ‖omCLM (omK I.G hd)‖ * ‖z‖ * (absInC I hd * 1) := by
          gcongr; exact (norm_absIn_le I hd _).trans_eq (by rw [h2])
      _ = _ := by ring
  calc _ ≤ ((l + 2 : ℕ) + 1) * ‖(covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd) z)
        (Matrix.of E)).ofLp‖ := Sat16Com.euclLeNorm _
    _ ≤ ((l + 2 : ℕ) + 1) * (‖omCLM (omK I.G hd)‖ * absInC I hd * ‖z‖) := by gcongr
    _ = _ := by rw [covK]; ring

set_option maxHeartbeats 1000000 in
/-- **the data of the length test on the rows of one alternative** (tex 4377-4404; step `len`).
`hpt`: at the rows of `A₀` the source is good, the earlier point is in the compact set `L`, in one
component, its rows are the row of the cube and `y`, and `Eh` is the plane `Ê_ℓ` of the source;
`hh, hw0` (D): the first direction of the cube is `h⁻¹ y`; the rest (C, order of choices): numbers
-/
theorem lenRows0_mk {ν : Measure (unitAreaLocus A)} {L : Set I.G.Mt} {hLc : IsCompact L}
    {RE δE : ℝ} {hδE : 0 < δE} (hRE : 1 ≤ RE) (hδ1 : δE ≤ 1) {Cc Cq : ℝ} {hCq : 0 < Cq}
    (Λ : LenConst I FI Fl hl hd ν ((⟨L, hLc, RE, δE, hδE, Cc, Cq, hCq⟩ : LenNum I).chart l))
    {u j p : ℕ} {G : PairGeo K.d K.d} {x₀ : En K.d} {w : Fin (p + 1) → En K.d}
    {A₀ : Set (Fin (p + 1) → ℝ)} {src : (Fin (p + 1) → ℝ) → unitAreaLocus A} {a κ₀ δ ζ' : ℝ}
    (hu : Λ.u₁ ≤ u) (hL0 : L.Nonempty) {Eh : Submodule ℝ (En K.d)} {b : I.G.Cmp}
    (hb : b ∈ I.G.completeC)
    (hpt : ∀ t ∈ A₀, src t ∈ I.G.good ∧ earlierLift I j (src t) ∈ L ∧
      I.G.comp (earlierLift I j (src t)) = b ∧
      cubeRow x₀ w t = toEn I.G hd (I.G.dev (earlierLift I j (src t))).1 ∧
      G.y = toEn I.G hd (I.G.dev (earlierLift I j (src t))).2 ∧
      IsEh I FI Fl hl hd j (src t) Eh ∧
      piB FI _ (Fl (l + 1 + 1) hl (τB FI (src t))).1 = τB FI (src t))
    {h : ℝ} (hh : 0 < h) (hw0 : w 0 = h⁻¹ • G.y) {mm : ℕ} (hmm : 1 ≤ mm * h)
    (hδ : mm * (h * (Λ.C * Real.exp (-Λ.c * u))) ≤ δ)
    (hκ : ‖G.Br‖ * Λ.Cs * Real.exp (-(u : ℝ)) ≤ κ₀) (hz0 : 0 ≤ ζ')
    (hz : Cq * ζ' ≤ Real.exp (-((Λ.D₁ + 2) * u)))
    (hB : ∀ t ∈ A₀, covK I l hd * ‖G.H₀ (cubeRow x₀ w t) + a • G.pv‖ ≤ Cc) :
    Nonempty (LenRows0 Λ u j G x₀ w A₀ src a κ₀ δ ζ') := by
  classical
  obtain ⟨q₀, hq₀⟩ := hL0
  have hrow : ∀ t ∈ A₀, (if ht : earlierLift I j (src t) ∈ L then
        (⟨earlierLift I j (src t), ht⟩ : L)
      else ⟨q₀, hq₀⟩).1 = earlierLift I j (src t) := fun t ht => by
    rw [dite_eq_left (hpt t ht).2.1]
  refine ⟨{
    hu := hu
    Ef := fun t => EfL I FI Fl hl j (src t)
    row := fun t => if ht : earlierLift I j (src t) ∈ L then ⟨earlierLift I j (src t), ht⟩
      else ⟨q₀, hq₀⟩
    h := h
    mm := mm
    hh := hh
    hw0 := hw0
    hmm := hmm
    hδ := hδ
    hκ := hκ
    hres0 := hz0
    hres := hz
    hrow := fun t ht => ⟨mem_univ _, hrow t ht, ?_⟩
    hEf := fun t ht => ?_
    hch := fun t ht s _ hs => ?_
    hcb := fun t ht => ?_ }⟩
  · obtain ⟨h1, -, -, -, -, -, h7⟩ := hpt t ht
    have h8 := efL_rowLift (hl := hl) (j := j) h1 h7
    rw [← hrow t ht] at h8
    exact h8
  · obtain ⟨h1, -, -, -, -, -, h7⟩ := hpt t ht
    obtain ⟨h8, h9⟩ := efL_mem_frBox (hl := hl) (j := j) h1 h7
    exact ⟨fun i k => (h8 i k).trans hRE, hδ1.trans h9⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpt t ht
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hpt _ hs
    have hy : (I.G.dev (earlierLift I j (src (t + s • Pi.single 0 1)))).2 =
        (I.G.dev (earlierLift I j (src t))).2 := (toEn I.G hd).injective (k5.symm.trans h5)
    have hx : (I.G.dev (earlierLift I j (src (t + s • Pi.single 0 1)))).1 =
        (I.G.dev (earlierLift I j (src t))).1 +
          (s / h) • (I.G.dev (earlierLift I j (src t))).2 := by
      refine (toEn I.G hd).injective ?_
      rw [← k4, cubeRow_line, h4, hw0, h5, map_add, map_smul, smul_smul, div_eq_mul_inv]
    refine ⟨efL_chord h1 k1 h7 k7 h6 k6 hx hy, ?_⟩
    have h8 := eq_uSL_of_rows (by rw [h3]; exact hb) (k3.trans h3.symm) hx
    exact (hrow _ hs).trans (h8.trans (congrArg _ (hrow t ht).symm))
  · obtain ⟨h1, -, -, -, -, -, h7⟩ := hpt t ht
    exact ((covCoord_le _ (efL_spec (hl := hl) (j := j) h1 h7).1).trans (hB t ht)).trans
      (le_max_left _ _)

end Sat17Com
end RationalBilliards
