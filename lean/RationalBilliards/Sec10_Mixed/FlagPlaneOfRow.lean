/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.CorrectionObjects
import RationalBilliards.Sec10_Mixed.GrowthAtRows
import RationalBilliards.Sec10_Mixed.ForecastOnPatch
import RationalBilliards.Sec10_Mixed.FlatSplitting

/-!
# The representative `q_j` and the flag plane of a row, at the retained sources

Paper, tex 4100, 4137–4141, 4198–4213, 4237–4241.

* `pin_mem`: the absolute part of `p̂` lies in `E_{ℓ+1}` at the earlier point;
* `pair_low`: **the factor `Ω(p̂, q_j)` and its reciprocal are bounded**, and `q_j` is bounded by
  `θ_j` ("This factor and its reciprocal are bounded on the retained patches, by the quotient
  pairing", tex 4210–4213; "which has bounded norm by Corollary 5.9", tex 4200–4201);
* `lift_low`: the plane `Ê_ℓ + ℝ p̂` has bounded slope ("bounded lifts", tex 4240);
* `flagRow_core`: the facts `Sat16Mix.FlagRow` of a row, with explicit constants.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas
  Sat8Rel Centered StratumDisc2 CD2 Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
  DiscreteAssembly Sat13Disc Sat14Mix Thm18.Sat9Len MixedForecast StageMixedV6 Sat9Mix Sat15Mix
  StageGraphObjs StageTestsV4 StageDiscV7 StageIncV3 StageGoodBlocks

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {l : ℕ} {hl : l + 2 ≤ I.G.V.N - 2}
  {dw dq dq' : ℕ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Dl : Lbl I → I.CoordData dw dq} {j : ℕ} {ω : unitAreaLocus A}

/-- **`p = π p̂` lies in `E_{ℓ+1}`** at the earlier point (tex 4137–4139): `p̂ ∈ S + ℝy + Ê_{ℓ+1}`
is
orthogonal to the first row -/
lemma pin_mem {k : ℕ} (hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good) {T : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hT : T ≤ I.G.V.K) {P : Fin I.G.V.dV → ℝ}
    (hP : P ∈ T ⊔ LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin)
    (hx : I.G.V.Ωf P (I.G.dev (secAtJ I.G j ω)).1 = 0) :
    I.G.V.absP P ∈ UB I FI Fl k (SL2.aSL (-(j : ℝ)) • ω) := by
  obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 hP
  have hs0 : I.G.V.absP s = 0 := hT hs
  have h1 : I.G.V.absP r ∈ UB I FI Fl k (SL2.aSL (-(j : ℝ)) • ω) ⊔
      Submodule.span ℝ {I.G.V.absP (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).2} := by
    rw [← map_relPl_sec hy hy.2]
    exact ⟨r, hr, rfl⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have h2 : I.G.V.absP (s + r) = u + t • I.G.V.absP
      (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).2 := by rw [map_add, hs0, zero_add, huv]
  have harea : I.G.V.absP (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).1 ⬝ᵥ
      (I.G.V.J *ᵥ I.G.V.absP (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).2) = 1 := I.G.dev_area _
  have h3 : I.G.V.absP (s + r) ⬝ᵥ (I.G.V.J *ᵥ
      I.G.V.absP (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).1) = 0 := hx
  rw [h2, add_dotProduct, smul_dotProduct, dotJ_anti u, (UB_inB hu).1, dotJ_anti _
    (I.G.V.absP (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).1), harea] at h3
  have h4 : t = 0 := by simpa using h3
  rw [h2, h4, zero_smul, add_zero]
  exact hu

/-- the planes `E_ℓ` are the absolute parts of vectors of `W` -/
lemma exists_W {k : ℕ} (hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (R : RowFl I FI Fl k lab Dl j ω) {u : Fin I.G.V.N → ℝ}
    (hu : u ∈ UB I FI Fl (k - 1) (SL2.aSL (-(j : ℝ)) • ω)) :
    ∃ w, I.G.V.absP (planeAt lab Dl (secAtJ I.G j ω) *ᵥ w) = u := by
  have h1 : u ∈ (LinearMap.range (I.relPl FI Fl (k - 1)
      (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).mulVecLin).map I.G.V.absP := by
    rw [map_relPl_sec hy hy.2]; exact Submodule.mem_sup_left hu
  obtain ⟨r, hr, rfl⟩ := h1
  have h2 : r ∈ LinearMap.range (Mw (Dl (lab (I.G.pr (secAtJ I.G j ω))))
      (secAtJ I.G j ω)).mulVecLin := by
    rw [R.eqW]; exact Submodule.mem_sup_right hr
  obtain ⟨w, rfl⟩ := h2
  exact ⟨w, rfl⟩

lemma eucl_append_zero {a c : ℕ} (x : Fin a → ℝ) :
    eucl (Fin.append x (0 : Fin c → ℝ)) ≤ eucl x := by
  refine (RelPrefix58.eucl_append_le x 0).trans (le_of_eq ?_)
  simp [eucl]

lemma absP_frV_sec {y : unitAreaLocus A} (hy : y ∈ I.G.good) (a : Fin (I.G.V.N - 2) → ℝ) :
    I.G.V.absP (Sat10Rel.frV I.G (I.G.sec y) (Fin.append a 0)) = I.G.bframe (I.G.sec y) *ᵥ a := by
  rw [Sat15Com.frV_sec' hy, Sat10Rel.frS_append, VModel.absP_vec]

/-- **The factor `Ω(p̂, q_j)` is bounded below and `q_j` above** (tex 4200–4213) -/
theorem pair_low {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hω : ω ∈ I.G.good)
    (hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (R : RowFl I FI Fl (I.G.V.N - 2 - (l + 1)) lab Dl j ω) {C Cp : ℝ}
    (L : LowAt I FI Fl (I.G.V.N - 2 - (l + 1)) C (secAtJ I.G j ω)) {P : Fin I.G.V.dV → ℝ}
    (hP : I.G.V.absP P ∈ UB I FI Fl (I.G.V.N - 2 - (l + 1)) (SL2.aSL (-(j : ℝ)) • ω))
    (B : PinBd lab Dl (secAtJ I.G j ω) P Cp) {z : Fin I.G.V.N → ℝ}
    (hz : IsQj I FI Fl hl j ω z) :
    1 ≤ Cp * C * |I.G.V.Ωf P (I.G.V.incl z)| ∧
      eucl (I.G.V.incl z) ≤ absB I * C * I.qnPin FI Fl hl j ω ∧
      ∀ u ∈ UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) (SL2.aSL (-(j : ℝ)) • ω),
        u ⬝ᵥ (I.G.V.J *ᵥ z) = 0 := by
  set y := SL2.aSL (-(j : ℝ)) • ω with hyd
  have hC := L.nonneg
  have hCp : 0 ≤ Cp := (eucl_nonneg _).trans B.up
  obtain ⟨α, hzα, hlen, h0, hsp⟩ := row_pair hd hω R hz
  obtain ⟨c, hc⟩ := (mem_UB I FI Fl).1 hP
  obtain ⟨h, ⟨e, rfl⟩, hh⟩ := hsp c
  set β := I.canonFrames FI Fl (I.G.V.N - 2 - (l + 1)) y *ᵥ c with hβ
  have hs : I.G.V.Ωf P (I.G.V.incl z) = β ⬝ᵥ (I.G.V.Jb *ᵥ α) := by
    rw [VModel.Ωf_apply, VModel.absP_incl, ← hc, hzα, bframe_dot]
  refine ⟨?_, ?_, h0⟩
  · set h' := I.canonFrames FI Fl (I.G.V.N - 2 - (l + 1 + 1)) y *ᵥ e with hh'
    obtain ⟨w, hw⟩ := exists_W (u := I.G.bframe (I.G.sec y) *ᵥ h') hy R
      ((mem_UB I FI Fl).2 ⟨e, rfl⟩)
    set V := Sat10Rel.frV I.G (I.G.sec y) (Fin.append (β - h') 0) with hV
    have hVa : I.G.V.absP V = I.G.bframe (I.G.sec y) *ᵥ (β - h') := absP_frV_sec hy _
    have hk : V - P + planeAt lab Dl (secAtJ I.G j ω) *ᵥ w ∈ I.G.V.K := by
      show I.G.V.absP _ = 0
      rw [map_add, map_sub, hVa, hw, ← hc, mulVec_sub]; abel
    have h1 := B.low _ hk (-w)
    have h2 : P + (V - P + planeAt lab Dl (secAtJ I.G j ω) *ᵥ w +
        planeAt lab Dl (secAtJ I.G j ω) *ᵥ (-w)) = V := by rw [mulVec_neg]; abel
    rw [h2] at h1
    have h3 : eucl V ≤ C * |I.G.V.Ωf P (I.G.V.incl z)| := by
      rw [hs, ← hh]
      exact (L.up _).trans (mul_le_mul_of_nonneg_left (eucl_append_zero _) hC)
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hCp)
  · set U := Sat10Rel.frV I.G (I.G.sec y) (Fin.append α 0) with hU
    have hUa : I.G.V.absP U = z := (absP_frV_sec hy _).trans hzα.symm
    rw [← hlen]
    calc eucl (I.G.V.incl z) = eucl (I.G.V.incl (I.G.V.absP U)) := by rw [hUa]
      _ ≤ absB I * eucl U := absB_le I U
      _ ≤ absB I * (C * eucl α) := mul_le_mul_of_nonneg_left
          ((L.up _).trans (mul_le_mul_of_nonneg_left (eucl_append_zero _) hC)) (absB_nonneg I)
      _ = _ := by ring

/-- the constant of the lifts of `Ê_ℓ + ℝ p̂` -/
def liftK (Cp CE : ℝ) : ℝ := CE * (1 + Cp * Cp) + Cp * Cp

/-- **The plane `Ê_ℓ + ℝ p̂` has bounded slope** (tex 4237–4241): a vector `e + c p̂`, `π e ∈ E_ℓ`,
`e` a bounded lift, is bounded by its absolute part -/
theorem lift_low {k : ℕ} (hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (R : RowFl I FI Fl k lab Dl j ω) {Cp CE : ℝ} (hCE : 0 ≤ CE) {P : Fin I.G.V.dV → ℝ}
    (B : PinBd lab Dl (secAtJ I.G j ω) P Cp) {e : Fin I.G.V.dV → ℝ}
    (he : I.G.V.absP e ∈ UB I FI Fl (k - 1) (SL2.aSL (-(j : ℝ)) • ω))
    (heC : ∀ z ∈ I.G.V.K, eucl e ≤ CE * eucl (e + z)) (c : ℝ) :
    eucl (e + c • P) ≤ liftK Cp CE * eucl (I.G.V.incl (I.G.V.absP (e + c • P))) := by
  have hCp : 0 ≤ Cp := (eucl_nonneg _).trans B.up
  set w₀ := I.G.V.incl (I.G.V.absP (e + c • P)) with hw₀
  obtain ⟨u, hu⟩ := exists_W hy R he
  have hz : w₀ - (e + c • P) ∈ I.G.V.K := by
    show I.G.V.absP _ = 0
    rw [map_sub, hw₀, VModel.absP_incl, sub_self]
  -- the coefficient of `p̂`
  have hc : |c| ≤ Cp * eucl w₀ := by
    rcases eq_or_ne c 0 with h0 | h0
    · rw [h0, abs_zero]; exact mul_nonneg hCp (eucl_nonneg _)
    have hk : c⁻¹ • (w₀ - (e + c • P) + (e - planeAt lab Dl (secAtJ I.G j ω) *ᵥ u)) ∈
        I.G.V.K := by
      refine I.G.V.K.smul_mem _ (I.G.V.K.add_mem hz ?_)
      show I.G.V.absP _ = 0
      rw [map_sub, hu, sub_self]
    have h1 := B.low _ hk (c⁻¹ • u)
    have h2 : P + (c⁻¹ • (w₀ - (e + c • P) + (e - planeAt lab Dl (secAtJ I.G j ω) *ᵥ u)) +
        planeAt lab Dl (secAtJ I.G j ω) *ᵥ (c⁻¹ • u)) = c⁻¹ • w₀ := by
      rw [mulVec_smul]
      have h3 : c⁻¹ • (w₀ - (e + c • P) + (e - planeAt lab Dl (secAtJ I.G j ω) *ᵥ u)) =
          c⁻¹ • w₀ - P - c⁻¹ • (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) := by
        rw [show w₀ - (e + c • P) + (e - planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) =
          w₀ - c • P - planeAt lab Dl (secAtJ I.G j ω) *ᵥ u by abel, smul_sub, smul_sub,
          smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [h3]; abel
    rw [h2, Sat11Mix.eucl_smul, abs_inv] at h1
    have h4 : 0 < |c| := abs_pos.2 h0
    calc |c| = |c| * 1 := (mul_one _).symm
      _ ≤ |c| * (Cp * (|c|⁻¹ * eucl w₀)) := mul_le_mul_of_nonneg_left h1 h4.le
      _ = _ := by field_simp
  have hcP : eucl (c • P) ≤ Cp * Cp * eucl w₀ := by
    rw [Sat11Mix.eucl_smul]
    calc _ ≤ (Cp * eucl w₀) * Cp := mul_le_mul hc B.up (eucl_nonneg _)
          (mul_nonneg hCp (eucl_nonneg _))
      _ = _ := by ring
  have h5 : eucl e ≤ CE * ((1 + Cp * Cp) * eucl w₀) := by
    refine (heC _ hz).trans (mul_le_mul_of_nonneg_left ?_ hCE)
    have e1 : e + (w₀ - (e + c • P)) = w₀ - c • P := by abel
    rw [e1]
    have := Sat15Disc.eucl_sub_le' w₀ (c • P)
    linarith
  have h6 := Sat11Mix.eucl_add_le' e (c • P)
  calc _ ≤ eucl e + eucl (c • P) := h6
    _ ≤ CE * ((1 + Cp * Cp) * eucl w₀) + Cp * Cp * eucl w₀ := add_le_add h5 hcP
    _ = _ := by rw [liftK]; ring

/-- the slope constant of a frame of `Ê_ℓ + ℝ p̂` -/
noncomputable def slK (I : StratumInputs 𝔐 μ) {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    (Cp CE : ℝ) : ℝ := max 1 (liftK Cp CE * absInC I hd)

/-- **the constant `c_J` of the flag plane of a row** (tex 4237–4241), from the bound `CE` of the
lifts of `Ê_ℓ` -/
noncomputable def cJK (I : StratumInputs 𝔐 μ) {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (l : ℕ)
    (Da Cp CE : ℝ) : ℝ :=
  (slK I hd Cp CE ^ (I.G.V.N - 2 - (l + 1)) *
    ((max 1 |Da|) ^ (I.G.V.N - 2 - (l + 1))) ^ 3)⁻¹

lemma cJK_pos (I : StratumInputs 𝔐 μ) {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (l : ℕ)
    (Da Cp CE : ℝ) : 0 < cJK I hd l Da Cp CE := by
  have h1 : 0 < slK I hd Cp CE := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : 0 < max 1 |Da| := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold cJK; positivity

/-- the numerical bound of the volume of a frame -/
lemma cJ_num {s D Da V : ℝ} {k : ℕ} (hs : 1 ≤ s) (hD : 1 ≤ D) (hDa : |Da| ≤ D)
    (hV : s⁻¹ ^ (2 * k) ≤ V) : ((s ^ k * (D ^ k) ^ 3)⁻¹) ^ 2 * (Da ^ (2 * k)) ^ 3 ≤ V := by
  refine le_trans ?_ hV
  have h1 : Da ^ (2 * k) ≤ (D ^ k) ^ 2 := by
    rw [pow_mul, ← sq_abs, ← pow_mul, ← pow_mul, mul_comm k 2]
    exact pow_le_pow_left₀ (abs_nonneg _) hDa _
  have h0 : 0 ≤ Da ^ (2 * k) := by rw [pow_mul]; positivity
  have h2 : (Da ^ (2 * k)) ^ 3 ≤ ((D ^ k) ^ 2) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have hs0 : 0 < s ^ k := by positivity
  have hD0 : 0 < D ^ k := by positivity
  calc _ ≤ ((s ^ k * (D ^ k) ^ 3)⁻¹) ^ 2 * ((D ^ k) ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = s⁻¹ ^ (2 * k) := by
        rw [mul_comm 2 k, pow_mul, inv_pow s k]
        field_simp

variable {ν : Measure (unitAreaLocus A)} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'}

/-- **The facts `FlagRow` at the source of a row** (tex 4198–4213, 4237–4241), from the facts of the
flag at the earlier point, the compact restriction of it and the bound of `θ_j`.  `P` is the flat
vector `p̂` -/
theorem flagRow_core {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {Ch : LenChart I l}
    (Λ : LenConst I FI Fl hl hd ν Ch) (p u : ℕ) (hω : ω ∈ I.G.good)
    (hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good)
    (R : RowFl I FI Fl (I.G.V.N - 2 - (l + 1)) lab Dl j ω) {C Cp Cθ : ℝ}
    (L : LowAt I FI Fl (I.G.V.N - 2 - (l + 1)) C (secAtJ I.G j ω)) {P : Fin I.G.V.dV → ℝ}
    (hP : I.G.V.absP P ∈ UB I FI Fl (I.G.V.N - 2 - (l + 1)) (SL2.aSL (-(j : ℝ)) • ω))
    (B : PinBd lab Dl (secAtJ I.G j ω) P Cp) (hθ : I.qnPin FI Fl hl j ω ≤ Cθ)
    (hCq1 : Cp * C ≤ Ch.Cq) (hCq2 : pairB I * Cp * (absB I * C * Cθ) ≤ Ch.Cq)
    {G : PairGeo K.d K.d} (hΩ : G.Ω = omCLM (omK I.G hd)) (hpv : G.pv = toEn I.G hd P) :
    FlagRow (mixSpec I FI Fl hl hd Λ lab Dl Dq p u) (flagJ I FI Fl (l := l) hd Λ.Da)
      (cJK I hd l Λ.Da Cp) (Cp * C * (absB I * C * Cθ)) j ω G := by
  set y := SL2.aSL (-(j : ℝ)) • ω with hyd
  have hC := L.nonneg
  have hCp : 0 ≤ Cp := (eucl_nonneg _).trans B.up
  obtain ⟨z, hz, hzu⟩ := existsUnique_isQj I FI Fl hl j ω
  obtain ⟨h1, h2, h3⟩ := pair_low hd hω hy R L hP B hz
  set s := I.G.V.Ωf P (I.G.V.incl z) with hs
  have h2' : eucl (I.G.V.incl z) ≤ absB I * C * Cθ := h2.trans
    (mul_le_mul_of_nonneg_left hθ (mul_nonneg (absB_nonneg I) hC))
  have hs0 : s ≠ 0 := fun h => by rw [h, abs_zero, mul_zero] at h1; linarith
  have hsp : 0 < |s| := abs_pos.2 hs0
  have hform : ∀ v : En K.d, G.Ω v (absIn I.G hd z) = I.G.V.Ωf ((toEn I.G hd).symm v)
      (I.G.V.incl z) := fun v => by
    rw [hΩ]
    conv_lhs => rw [← LinearEquiv.apply_symm_apply (toEn I.G hd) v]
    exact form_toEn I.G hd _ _
  have hpz : G.Ω G.pv (absIn I.G hd z) = s := by rw [hform, hpv, LinearEquiv.symm_apply_apply]
  constructor
  · -- the normalized representative
    refine ⟨s⁻¹ • absIn I.G hd z, fun z' hz' => ?_, ?_, ?_⟩
    · obtain rfl : z' = z := hzu z' hz'
      refine ⟨s, ?_, ?_, fun v => ?_⟩
      · rw [inv_le_comm₀ Ch.hCq hsp]
        refine le_trans ?_ hCq1
        rw [inv_le_iff_one_le_mul₀ hsp]
        exact h1
      · refine le_trans ?_ hCq2
        refine (pairB_le I P _).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left B.up (pairB_nonneg I)) h2' (eucl_nonneg _)
          (mul_nonneg (pairB_nonneg I) hCp)
      · rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hs0]
    · rw [map_smul, hpz, smul_eq_mul, inv_mul_cancel₀ hs0]
    · rw [norm_smul, Real.norm_eq_abs, abs_inv]
      have e1 : ‖absIn I.G hd z‖ = eucl (I.G.V.incl z) := Sat14Mix.norm_toEn hd _
      rw [e1]
      refine mul_le_mul ?_ h2' (eucl_nonneg _) (mul_nonneg hCp hC)
      rw [inv_le_iff_one_le_mul₀ hsp]
      exact h1
  · -- the flag plane
    intro Eh _ hE CE hCE0 hCE
    set U : Submodule ℝ (En K.d) := Eh ⊔ Submodule.span ℝ {G.pv} with hU
    intro F hF1 hF2
    set k₁ := I.G.V.N - 2 - (l + 1) with hk₁
    have hE1 : Eh.map (absL I.G hd) = UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) y := by
      have h4 := flatPlaneAt_UB I FI Fl R.pi (Nat.sub_le (I.G.V.N - 2) (l + 1 + 1)) y
      rw [R.tr] at h4
      exact Sat8Depth.FlatPlaneAt.unique hE.1.1 h4
    have hk1 : k₁ = I.G.V.N - 2 - (l + 1 + 1) + 1 := by omega
    -- vectors of the plane
    have hlow : ∀ v ∈ U, ‖v‖ ≤ slK I hd Cp CE * eucl (absL I.G hd v) := by
      intro v hv
      obtain ⟨e, he, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      obtain ⟨e', rfl⟩ := (toEn I.G hd).surjective e
      have h5 : I.G.V.absP e' ∈ UB I FI Fl (k₁ - 1) y := by
        have : absL I.G hd (toEn I.G hd e') ∈ Eh.map (absL I.G hd) := ⟨_, he, rfl⟩
        rw [hE1, show absL I.G hd (toEn I.G hd e') = I.G.V.absP e' by simp [absL]] at this
        exact this
      have h6 : ∀ z ∈ I.G.V.K, eucl e' ≤ CE * eucl (e' + z) := fun z hz => by
        have h7 := hCE _ he (toEn I.G hd z) (PairGeo.mem_rad.2 fun w => by
          rw [hΩ]
          exact form_of_absL_eq_zero I.G hd (by
            have : I.G.V.absP z = 0 := hz
            simpa [absL] using this) w)
        rwa [← map_add, Sat14Mix.norm_toEn, Sat14Mix.norm_toEn] at h7
      have h8 := lift_low hy R hCE0 B h5 h6 c
      have e2 : toEn I.G hd e' + c • G.pv = toEn I.G hd (e' + c • P) := by
        rw [hpv, map_add, map_smul]
      have e3 : absL I.G hd (toEn I.G hd (e' + c • P)) = I.G.V.absP (e' + c • P) := by
        simp [absL]
      rw [e2, e3, Sat14Mix.norm_toEn]
      have h9 : eucl (I.G.V.incl (I.G.V.absP (e' + c • P))) ≤
          absInC I hd * eucl (I.G.V.absP (e' + c • P)) := by
        have := norm_absIn_le I hd (I.G.V.absP (e' + c • P))
        rwa [show ‖absIn I.G hd (I.G.V.absP (e' + c • P))‖ = _ from Sat14Mix.norm_toEn hd _] at this
      have hl0 : 0 ≤ liftK Cp CE := by unfold liftK; positivity
      refine h8.trans ((mul_le_mul_of_nonneg_left h9 hl0).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (eucl_nonneg _)
    -- its absolute part is `E_{ℓ+1}`
    have hUm : U.map (absL I.G hd) = UB I FI Fl k₁ y := by
      have e4 : absL I.G hd G.pv = I.G.V.absP P := by rw [hpv]; simp [absL]
      have e5 : U.map (absL I.G hd) = UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) y ⊔
          Submodule.span ℝ {I.G.V.absP P} := by
        rw [hU, Submodule.map_sup, hE1, Submodule.map_span, image_singleton, e4]
      have hle : ∀ a b : ℕ, (ha : a ≤ I.G.V.N - 2) → a = b + 1 →
          UB I FI Fl b y ≤ UB I FI Fl a y := by
        rintro a b ha rfl; exact UB_mono (R.nest b ha)
      have hnot : I.G.V.absP P ∉ UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) y := fun h => by
        have h7 := h3 _ h
        exact hs0 (by rw [hs, VModel.Ωf_apply, VModel.absP_incl]; exact h7)
      rw [e5]
      refine Submodule.eq_of_le_of_finrank_le (sup_le (hle _ _ (Nat.sub_le _ _) hk1)
        ((Submodule.span_singleton_le_iff_mem _ _).2 hP)) ?_
      have h7 : UB I FI Fl (I.G.V.N - 2 - (l + 1 + 1)) y < UB I FI Fl
          (I.G.V.N - 2 - (l + 1 + 1)) y ⊔ Submodule.span ℝ {I.G.V.absP P} :=
        lt_of_le_of_ne le_sup_left fun h => hnot (h ▸ Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self _))
      have h8 := Submodule.finrank_lt_finrank_of_lt h7
      rw [finrank_UB (Nat.sub_le _ _)] at h8
      rw [finrank_UB (Nat.sub_le _ _)]
      omega
    have hinj : ∀ v ∈ U, absL I.G hd v = 0 → v = 0 := fun v hv h => by
      have h7 := hlow v hv
      rw [h, show eucl (0 : Fin I.G.V.N → ℝ) = 0 by simp [eucl], mul_zero] at h7
      exact norm_le_zero_iff.1 h7
    have hrk : Module.finrank ℝ U = k₁ := by
      have h7 : Function.Injective ((absL I.G hd).domRestrict U) := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨v, hv⟩ h
        exact Subtype.ext (hinj v hv h)
      have h8 := LinearMap.finrank_range_of_inj h7
      rw [← h8, LinearMap.range_domRestrict, hUm, finrank_UB (Nat.sub_le _ _)]
    have habsM : ∀ a, (absM I.G hd * F) *ᵥ a = absL I.G hd (WithLp.toLp 2 (F *ᵥ a)) := fun a => by
      rw [← mulVec_mulVec, absM_mulVec]; rfl
    have hrange : LinearMap.range (absM I.G hd * F).mulVecLin = UB I FI Fl k₁ y := by
      rw [← hUm]
      ext v
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨_, (hF2 _).2 ⟨a, rfl⟩, (habsM a).symm⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨a, ha⟩ := (hF2 w).1 hw
        exact ⟨a, by rw [mulVecLin_apply, habsM, ← ha]⟩
    -- the transported flag
    have hfl : ∀ k (hk : k ≤ I.G.V.N - 2), k = k₁ →
        Sat8Depth.FlatPlaneAt FI (SL2.aSL (-(j : ℝ)) • (Fl k hk (τB FI ω)).1)
          (earlierLift I j ω) (UB I FI Fl k₁ y) := by
      rintro k hk rfl
      have h4 := flatPlaneAt_UB I FI Fl R.pi hk y
      rw [R.tr] at h4
      exact h4
    refine ⟨by omega, cJK_pos _ _ _ _ _ _, ?_, ?_⟩
    · rw [hrange]; exact hfl _ _ hrk
    · -- the volume
      have h7 := le_gramDet_mul_of_lower (absM I.G hd * F)
        (1 : Matrix (Fin (Module.finrank ℝ U)) (Fin (Module.finrank ℝ U)) ℝ)
        (c := (slK I hd Cp CE)⁻¹) (inv_nonneg.2 (zero_le_one.trans (le_max_left _ _)))
        fun a => by
          have h8 := hlow _ ((hF2 _).2 ⟨a, rfl⟩)
          have h9 : ‖(WithLp.toLp 2 (F *ᵥ a) : En K.d)‖ = eucl a := by
            rw [← eucl_eq_norm, Sat10Len.eucl_orth hF1]
          rw [h9, ← habsM] at h8
          have hs1 : 0 < slK I hd Cp CE := lt_of_lt_of_le one_pos (le_max_left _ _)
          rw [← MixedCase.eucl_sq, ← MixedCase.eucl_sq, ← mul_pow]
          refine pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 hs1.le) (eucl_nonneg _)) ?_ 2
          rw [inv_mul_le_iff₀ hs1]
          exact h8
      have h10 : gramDet (1 : Matrix (Fin (Module.finrank ℝ U)) (Fin (Module.finrank ℝ U)) ℝ) =
          1 := by simp [gramDet]
      rw [h10, mul_one, Matrix.mul_one] at h7
      have h11 := cJ_num (Da := Λ.Da) (le_max_left 1 (liftK Cp CE * absInC I hd))
        (le_max_left 1 |Λ.Da|) (le_max_right 1 |Λ.Da|) h7
      have h12 : cJK I hd l Λ.Da Cp CE = ((max 1 (liftK Cp CE * absInC I hd)) ^
          Module.finrank ℝ U * ((max 1 |Λ.Da|) ^ Module.finrank ℝ U) ^ 3)⁻¹ := by
        rw [hrk]; rfl
      rw [h12]
      exact h11

/-- **The facts `FlagRow` at a retained source of the stage** (tex 4198–4213, 4237–4241): `G` is a
pair whose source label is on the enlarged section of `ω`, `hx` the orthogonality of `p̂` to the
first row (`Sat14Mix.PairFacts.hip`), `L` the compact restriction of the earlier point, `hθ` the
bound of `θ_j = |q_j|` of the retained sources (Corollary 5.9) -/
theorem flagRow_src {Wst : Measure (unitAreaLocus A) → I.G.Cmp →
    Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {top : Prop}
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {Ch : LenChart I l}
    (Λ : LenConst I FI Fl hl hd ν Ch) (r u : ℕ)
    (h : ω ∈ srcV I FI Fl lab Wst Pc.D (DmL Pc.D lq hlq Bq) top (I.G.V.N - 2 - (l + 1)) j)
    (hp : p = dw + 1) {C Cθ : ℝ}
    (L : LowAt I FI Fl (I.G.V.N - 2 - (l + 1)) C (secAtJ I.G j ω))
    (hθ : I.qnPin FI Fl hl j ω ≤ Cθ) (hCq1 : pinC I C * C ≤ Ch.Cq)
    (hCq2 : pairB I * pinC I C * (absB I * C * Cθ) ≤ Ch.Cq)
    {G : PairGeo K.d K.d} (hΩ : G.Ω = omCLM (omK I.G hd))
    (hpv : G.pv = WithLp.toLp 2 (ofC D Wf Pc.D (phS Pc lq hd)
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1))
    (hx : G.Ω G.pv (WithLp.toLp 2 (rowCast I.G hd (rows I.G j ω).1)) = 0) :
    FlagRow (mixSpec I FI Fl hl hd Λ lab Pc.D (DmL Pc.D lq hlq Bq) r u)
      (flagJ I FI Fl (l := l) hd Λ.Da)
      (cJK I hd l Λ.Da (pinC I C)) (pinC I C * C * (absB I * C * Cθ)) j ω G := by
  obtain ⟨hs, V, R⟩ := h
  have hω : ω ∈ I.G.good := hs.2.1
  have hy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hω
  set P := (rowCastL I.G hd).symm (ofC D Wf Pc.D (phS Pc lq hd)
    (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) with hPd
  have hrP : rowCast I.G hd P = ofC D Wf Pc.D (phS Pc lq hd)
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 :=
    (rowCastL I.G hd).apply_symm_apply _
  have hpv' : G.pv = toEn I.G hd P := by rw [hpv, toEn_apply, hrP]
  -- `p̂` lies in `S + ℝy + Ê_{ℓ+1}`
  obtain ⟨hα, w, hw⟩ := pin_src (D := D) (Wf := Wf) (hd := hd) hs hp (fun H hc =>
    pinL_S Pc hlq Bq hd j _ H hc)
  set α := ofC D Wf Pc.D (αS Pc lq j) (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with hαd
  have hmem : P ∈ I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
      LinearMap.range (I.relPl FI Fl (I.G.V.N - 2 - (l + 1)) (secAtJ I.G j ω)).mulVecLin := by
    have e1 : α • P = unitS (relQ (DmL Pc.D lq hlq Bq (lab (I.G.pr (secAtJ I.G j ω))))
        ((Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω))) •
          (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).e (secAtJ I.G j ω) +
        planeAt lab Pc.D (secAtJ I.G j ω) *ᵥ w := by
      have e2 : mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) =
          unitS (relQ (DmL Pc.D lq hlq Bq (lab (I.G.pr (secAtJ I.G j ω))))
            ((Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω))) •
            (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).e (secAtJ I.G j ω) +
          zAt lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) := MixGeo.mixU_split _
      rw [e2] at hw
      rw [add_right_comm] at hw
      exact add_right_cancel hw
    have e3 : α • P ∈ I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
        LinearMap.range (I.relPl FI Fl (I.G.V.N - 2 - (l + 1)) (secAtJ I.G j ω)).mulVecLin := by
      rw [e1]
      exact Submodule.add_mem _ (V.le (Submodule.mem_sup_right (Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self _)))) (V.le (Submodule.mem_sup_left ⟨w, rfl⟩))
    have e4 := Submodule.smul_mem _ α⁻¹ e3
    rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at e4
  have hx' : I.G.V.Ωf P (I.G.dev (secAtJ I.G j ω)).1 = 0 := by
    rw [hpv', hΩ] at hx
    exact (form_toEn I.G hd P _).symm.trans hx
  exact flagRow_core hd Λ r u hω hy R L (pin_mem hy (I.relStab_le_K _) hmem hx')
    (pinBd_src hd Pc hlq Bq hs hp V L) hθ hCq1 hCq2 hΩ hpv'

end Sat16Mix
end RationalBilliards
