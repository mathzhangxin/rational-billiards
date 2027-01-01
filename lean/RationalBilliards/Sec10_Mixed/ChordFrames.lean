/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LengthTestRow
import RationalBilliards.Sec10_Mixed.LengthTestNumbers

/-!
# The frames of `F(x)` on the chords of the length test

The plane `F(x)` of tex 4391 and an orthonormal frame of it depend on the plane only (`UF`), so
they are fixed along the chords of the test (`efL_chord`); along a chord the marked point moves by
the horocycle flow (`eq_uSL_of_rows`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open Thm18 Thm18.Sat9Len Sat9Orth MixedCase MixedForecast Dynamics Moduli FlatGr Cor59Alg
  Thm18.Cover Thm18.Cover.FlatBundle Sat8HH StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7
  Sat9Mix DiscreteAssembly StageMixRelV9 Sat8Depth Thm18.StratumInputs RelFlat L57R StratumDisc2
  StratumCharts StageChartsV2 StageTestsV4 Sat10Mix Sat10Len

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)

open Classical in
/-- **the plane `F(x)`** (D; tex 4391): `a_{-j} F_{l+2}(ω)` in the flat coordinates of the marked
earlier point -/
noncomputable def UF (j : ℕ) (ω : unitAreaLocus A) : Submodule ℝ (Fin I.G.V.N → ℝ) :=
  if h : ∃ U, FlatPlaneAt FI (SL2.aSL (-(j : ℝ)) • (Fl (l + 1 + 1) hl (τB FI ω)).1)
    (earlierLift I j ω) U then h.choose else ⊥

open Classical in
/-- an orthonormal frame of a plane, a function of the plane -/
noncomputable def ofrU {n k : ℕ} (U : Submodule ℝ (Fin n → ℝ)) : Fin n → Fin k → ℝ :=
  if h : ∃ E ∈ orthFrames n k, LinearMap.range (Matrix.of E).mulVecLin = U then h.choose else 0

/-- **the frame of `F(x)`** (D) -/
noncomputable def EfL (j : ℕ) (ω : unitAreaLocus A) : Fin I.G.V.N → Fin (l + 2) → ℝ :=
  ofrU (UF I FI Fl hl j ω)

variable {I FI Fl hl} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}

lemma uF_spec {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ I.G.good)
    (hπ : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω) :
    FlatPlaneAt FI (SL2.aSL (-(j : ℝ)) • (Fl (l + 1 + 1) hl (τB FI ω)).1) (earlierLift I j ω)
      (UF I FI Fl hl j ω) := by
  have h : ∃ U, FlatPlaneAt FI (SL2.aSL (-(j : ℝ)) • (Fl (l + 1 + 1) hl (τB FI ω)).1)
      (earlierLift I j ω) U := Sat8Depth.exists_flatPlaneAt (by
    rw [piB_smul, hπ]; exact (toBase_sec hg _).symm)
  rw [UF, dite_eq_left h]
  exact h.choose_spec

lemma efL_spec {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ I.G.good)
    (hπ : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω) :
    EfL I FI Fl hl j ω ∈ orthFrames I.G.V.N (l + 2) ∧
      LinearMap.range (Matrix.of (EfL I FI Fl hl j ω)).mulVecLin = UF I FI Fl hl j ω := by
  have h := exists_orthFrame (uF_spec (hl := hl) (j := j) hg hπ)
  rw [EfL, ofrU, dite_eq_left h]
  exact h.choose_spec

/-- **the frame lies in the plane `a_{-j} F(ω)` of the marked earlier point** (field `hrow` of
`LenRows0`) -/
theorem efL_rowLift {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ I.G.good)
    (hπ : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω) :
    IsRowLift I FI (Fl (l + 1 + 1) hl) j (τB FI ω) (earlierLift I j ω)
      (Matrix.of (EfL I FI Fl hl j ω)) := by
  obtain ⟨Q, hQ, hU⟩ := uF_spec (hl := hl) (j := j) hg hπ
  refine ⟨toBase_sec hg _, Q, (mem_bSub_mk FI _ _).1 (by
    rw [hQ]; exact (SL2.aSL (-(j : ℝ)) • Fl (l + 1 + 1) hl (τB FI ω)).2), hQ, fun t => ?_⟩
  rw [← hU, ← (efL_spec (hl := hl) (j := j) hg hπ).2]
  exact ⟨t, rfl⟩

/-- **the frames lie in one compact box** (field `hEf` of `LenRows0`, with `R_E = 1`, `δ_E = 1`) -/
theorem efL_mem_frBox {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ I.G.good)
    (hπ : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω) :
    EfL I FI Fl hl j ω ∈ Sat14Mix.frBox I.G.V.N (l + 2) 1 1 := by
  have h : (Matrix.of (EfL I FI Fl hl j ω)).transpose * Matrix.of (EfL I FI Fl hl j ω) = 1 :=
    (efL_spec (hl := hl) (j := j) hg hπ).1
  refine ⟨fun i k => ?_, by rw [h, Matrix.det_one]⟩
  have h1 := congrFun (congrFun h k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : EfL I FI Fl hl j ω i k * EfL I FI Fl hl j ω i k ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun a => (Matrix.of (EfL I FI Fl hl j ω)).transpose k a *
      Matrix.of (EfL I FI Fl hl j ω) a k) (fun a _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one

/-- a vector in every functional that vanishes on a subspace of `ℝ^N` is in the subspace; the
functionals written with the matrix of the form -/
lemma mem_of_double_annih {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose * J = 1)
    {F : Submodule ℝ (Fin n → ℝ)} {f : Fin n → ℝ}
    (h : ∀ w : Fin n → ℝ, (∀ v ∈ F, w ⬝ᵥ (J *ᵥ v) = 0) → w ⬝ᵥ (J *ᵥ f) = 0) : f ∈ F := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := F), Submodule.mem_dualCoannihilator]
  intro φ hφ
  have hφ' := (Submodule.mem_dualAnnihilator φ).1 hφ
  set c : Fin n → ℝ := fun i => φ (Pi.single i 1) with hc
  have h1 : ∀ v, φ v = c ⬝ᵥ v := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    simp only [dotProduct, hc, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    funext k
    simp [Pi.single_apply, eq_comm]
  have h2 : ∀ v, (J *ᵥ c) ⬝ᵥ (J *ᵥ v) = φ v := fun v => by
    rw [h1, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hJ, one_mulVec]
  rw [← h2]
  exact h _ fun v hv => by rw [h2]; exact hφ' v hv

/-- **"Along each chord parallel to `y`, `F(x)` is fixed"** (tex 4393-4394), one inclusion -/
lemma uF_le {j : ℕ} {ω ω' : unitAreaLocus A} (hg : ω ∈ I.G.good) (hg' : ω' ∈ I.G.good)
    (hπ : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω)
    (hπ' : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω')).1 = τB FI ω') {Eh : Submodule ℝ (En K.d)}
    (hE : IsEh I FI Fl hl hd j ω Eh) (hE' : IsEh I FI Fl hl hd j ω' Eh) {σ : ℝ}
    (hx : (I.G.dev (earlierLift I j ω')).1 =
      (I.G.dev (earlierLift I j ω)).1 + σ • (I.G.dev (earlierLift I j ω)).2)
    (hy : (I.G.dev (earlierLift I j ω')).2 = (I.G.dev (earlierLift I j ω)).2) :
    UF I FI Fl hl j ω' ≤ UF I FI Fl hl j ω := by
  have hN := I.G.V.J_orth
  have hsk : ∀ a b, a ⬝ᵥ (I.G.V.J *ᵥ b) = -(b ⬝ᵥ (I.G.V.J *ᵥ a)) := fun a b => by
    have h1 := form_abs I.G hd (absIn I.G hd a) (absIn I.G hd b)
    have h2 := form_abs I.G hd (absIn I.G hd b) (absIn I.G hd a)
    simp only [absL_apply, absOut_absIn] at h1 h2
    have h3 := antisymm (Ω := omCLM (omK I.G hd)) (fun v => by
      obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective v
      rw [form_toEn, I.G.V.Ωf_self]) (absIn I.G hd a) (absIn I.G hd b)
    rw [h1, h2] at h3
    exact h3
  -- the planes lie in `B` of their points
  have hB : ∀ {ω₁ : unitAreaLocus A}, ω₁ ∈ I.G.good →
      piB FI _ (Fl (l + 1 + 1) hl (τB FI ω₁)).1 = τB FI ω₁ →
      ∀ f ∈ UF I FI Fl hl j ω₁, I.G.inB (earlierLift I j ω₁) f := fun {ω₁} h1 h2 f hf => by
    obtain ⟨Q, hQ, hU⟩ := uF_spec (hl := hl) (j := j) h1 h2
    have h3 : I.G.planeInB (earlierLift I j ω₁, Q) := (mem_bSub_mk FI _ _).1 (by
      rw [hQ]; exact (SL2.aSL (-(j : ℝ)) • Fl (l + 1 + 1) hl (τB FI ω₁)).2)
    rw [hU] at hf
    obtain ⟨c, rfl⟩ := hf
    exact h3 c
  have hEB : ∀ f ∈ Eh.map (absL I.G hd), I.G.inB (earlierLift I j ω) f := fun f hf => by
    obtain ⟨Q, hQ, hU⟩ := hE.1
    have h3 : I.G.planeInB (earlierLift I j ω, Q) := (mem_bSub_mk FI _ _).1 (by
      rw [hQ]; exact (SL2.aSL (-(j : ℝ)) • Fl _ (Nat.sub_le _ _) (τB FI ω)).2)
    rw [hU] at hf
    obtain ⟨c, rfl⟩ := hf
    exact h3 c
  have hperp : ∀ {ω₁ : unitAreaLocus A}, ω₁ ∈ I.G.good →
      piB FI _ (Fl (l + 1 + 1) hl (τB FI ω₁)).1 = τB FI ω₁ → IsEh I FI Fl hl hd j ω₁ Eh →
      ∀ e ∈ Eh.map (absL I.G hd), ∀ f ∈ UF I FI Fl hl j ω₁, e ⬝ᵥ (I.G.V.J *ᵥ f) = 0 := by
    rintro ω₁ h1 h2 h3 _ ⟨e, he, rfl⟩ f hf
    rw [← (efL_spec (hl := hl) (j := j) h1 h2).2] at hf
    obtain ⟨c, rfl⟩ := hf
    exact h3.perpF rfl (efL_rowLift h1 h2) he c
  have hdE : Module.finrank ℝ (Eh.map (absL I.G hd)) = I.G.V.N - 2 - (l + 1 + 1) := by
    obtain ⟨Q, hQ, hr⟩ := hE.1
    rw [hr, finrank_range_of_isOrthProj Q.2.1 Q.2.2]
  have hdF : Module.finrank ℝ (UF I FI Fl hl j ω) = l + 2 := by
    obtain ⟨Q, hQ, hr⟩ := uF_spec (hl := hl) (j := j) hg hπ
    rw [hr, finrank_range_of_isOrthProj Q.2.1 Q.2.2]
  intro f hf
  have hfB := hB hg' hπ' f hf
  refine mem_of_double_annih hN fun w hw => ?_
  set x := I.G.V.absP (I.G.dev (earlierLift I j ω)).1 with hxd
  set y := I.G.V.absP (I.G.dev (earlierLift I j ω)).2 with hyd
  have hf2 : y ⬝ᵥ (I.G.V.J *ᵥ f) = 0 := by rw [hyd, ← hy]; exact hfB.2
  have hf1 : x ⬝ᵥ (I.G.V.J *ᵥ f) = 0 := by
    have h1 : I.G.V.absP (I.G.dev (earlierLift I j ω')).1 ⬝ᵥ (I.G.V.J *ᵥ f) = 0 := hfB.1
    rw [hx, map_add, map_smul, add_dotProduct, smul_dotProduct, hf2, smul_zero, add_zero] at h1
    exact h1
  obtain ⟨a, b, e, he, rfl⟩ := mem_of_annih hN hsk (x := x) (y := y) (by
      have := I.G.dev_area (earlierLift I j ω)
      rwa [VModel.Ωf_apply] at this)
    (E := Eh.map (absL I.G hd)) (F := UF I FI Fl hl j ω)
    (fun e he => by rw [hsk]; exact neg_eq_zero.2 (hEB e he).1)
    (fun e he => by rw [hsk]; exact neg_eq_zero.2 (hEB e he).2)
    (fun f hf => (hB hg hπ f hf).1) (fun f hf => (hB hg hπ f hf).2)
    (hperp hg hπ hE) (by rw [hdE, hdF]; omega) (v := w) hw
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hf1, hf2,
    hperp hg' hπ' hE' e he f hf]
  simp

/-- **"Along each chord parallel to `y`, `F(x)` is fixed"** (tex 4393-4394) -/
theorem uF_chord {j : ℕ} {ω ω' : unitAreaLocus A} (hg : ω ∈ I.G.good) (hg' : ω' ∈ I.G.good)
    (hπ : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω)
    (hπ' : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω')).1 = τB FI ω') {Eh : Submodule ℝ (En K.d)}
    (hE : IsEh I FI Fl hl hd j ω Eh) (hE' : IsEh I FI Fl hl hd j ω' Eh) {σ : ℝ}
    (hx : (I.G.dev (earlierLift I j ω')).1 =
      (I.G.dev (earlierLift I j ω)).1 + σ • (I.G.dev (earlierLift I j ω)).2)
    (hy : (I.G.dev (earlierLift I j ω')).2 = (I.G.dev (earlierLift I j ω)).2) :
    UF I FI Fl hl j ω' = UF I FI Fl hl j ω := by
  refine le_antisymm (uF_le hg hg' hπ hπ' hE hE' hx hy) (uF_le hg' hg hπ' hπ hE' hE (σ := -σ) ?_
    hy.symm)
  rw [hx, hy, neg_smul, add_neg_cancel_right]

/-- **the frame is fixed along the chords** (field `hch` of `LenRows0`, first part) -/
theorem efL_chord {j : ℕ} {ω ω' : unitAreaLocus A} (hg : ω ∈ I.G.good) (hg' : ω' ∈ I.G.good)
    (hπ : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω)
    (hπ' : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω')).1 = τB FI ω') {Eh : Submodule ℝ (En K.d)}
    (hE : IsEh I FI Fl hl hd j ω Eh) (hE' : IsEh I FI Fl hl hd j ω' Eh) {σ : ℝ}
    (hx : (I.G.dev (earlierLift I j ω')).1 =
      (I.G.dev (earlierLift I j ω)).1 + σ • (I.G.dev (earlierLift I j ω)).2)
    (hy : (I.G.dev (earlierLift I j ω')).2 = (I.G.dev (earlierLift I j ω)).2) :
    EfL I FI Fl hl j ω' = EfL I FI Fl hl j ω :=
  congrArg ofrU (uF_chord hg hg' hπ hπ' hE hE' hx hy)

/-- **the marked point moves by the horocycle flow along a chord** (field `hch` of `LenRows0`,
second part) -/
theorem eq_uSL_of_rows {G : Cover (g := g) (κ := κ) μ} {q q' : G.Mt} (hc : G.comp q ∈ G.completeC)
    (h : G.comp q' = G.comp q) {σ : ℝ} (hx : (G.dev q').1 = (G.dev q).1 + σ • (G.dev q).2) :
    q' = SL2.uSL σ • q := by
  have h1 : G.comp (SL2.uSL σ • q) = G.comp q := G.comp_u σ q
  refine G.eq_of_dev_fst_eq (by rw [h1]; exact hc) (h.trans h1.symm) ?_
  rw [hx, G.dev_uSL]

end Sat17Com
end RationalBilliards
