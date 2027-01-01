/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.CorrectionNumbers
import RationalBilliards.Sec08_Matching.PartnerOfPair

/-!
# The graph operator and the estimates of its parts from the increment of the message code

The message code describes the partner's plane by its increment `H + Δ` along `𝒩_a ⊕ Q`; this
increment is the graph operator `h = h₀ π_D` of the correction equation, with the bounds of tex
3063–3071 for `H` and `Δ` (`graphOp_of_inc`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 Sat10Len Sat13Disc Sat10Rel Sat14Com
open Thm18.Cover Thm18.Cover.FlatBundle

section Lin

variable (V : VModel) {q : ℕ}

/-- `𝒩_a ⊕ Q` of the frame `F` (D; tex 3063–3067): the absolute part orthogonal to `πD`, the
relative part orthogonal to `S = D ∩ K` -/
def annN (F : Matrix (Fin V.dV) (Fin q) ℝ) : Submodule ℝ (Fin V.dV → ℝ) where
  carrier := {w | ∀ c, annB V F c w = 0}
  add_mem' := fun ha hb c => by rw [map_add, ha c, hb c, add_zero]
  zero_mem' := fun c => map_zero _
  smul_mem' := fun t w hw c => by rw [map_smul, hw c, smul_zero]

/-- the relative part `Q` of the complement (D; tex 2838, 3065): the vectors of `K` orthogonal to
`S = D ∩ K` -/
def relQ (F : Matrix (Fin V.dV) (Fin q) ℝ) : Submodule ℝ (Fin V.dV → ℝ) where
  carrier := {w | V.absP w = 0 ∧ ∀ c, V.absP (F *ᵥ c) = 0 → relP V (F *ᵥ c) ⬝ᵥ relP V w = 0}
  add_mem' := fun ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], fun c hc => by
    rw [map_add, dotProduct_add, ha.2 c hc, hb.2 c hc, add_zero]⟩
  zero_mem' := ⟨map_zero _, fun c _ => by rw [map_zero, dotProduct_zero]⟩
  smul_mem' := fun t w hw => ⟨by rw [map_smul, hw.1, smul_zero], fun c hc => by
    rw [map_smul, dotProduct_smul, hw.2 c hc, smul_zero]⟩

variable {V}

lemma relQ_le_K (F : Matrix (Fin V.dV) (Fin q) ℝ) : relQ V F ≤ V.K := fun _ hw => hw.1

lemma relQ_le_annN (F : Matrix (Fin V.dV) (Fin q) ℝ) : relQ V F ≤ annN V F := fun w hw c =>
  annB_eq_zero V (fun c => by rw [hw.1, dotProduct_zero]) hw.2 c

/-- the coefficients of the projection to `D` along `𝒩_a ⊕ Q` -/
noncomputable def coF (F : Matrix (Fin V.dV) (Fin q) ℝ) : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
  (annL V F F)⁻¹.mulVecLin ∘ₗ LinearMap.pi fun i => annB V F (Pi.single i 1)

lemma annB_single (F : Matrix (Fin V.dV) (Fin q) ℝ) (c : Fin q → ℝ) (w : Fin V.dV → ℝ) :
    annB V F c w = c ⬝ᵥ fun i => annB V F (Pi.single i 1) w := by
  have h1 : c = ∑ i, c i • (Pi.single i 1 : Fin q → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

lemma coF_frame {F : Matrix (Fin V.dV) (Fin q) ℝ} (hF : Function.Injective F.mulVec)
    (c : Fin q → ℝ) : coF F (F *ᵥ c) = c := by
  have h1 : (fun i => annB V F (Pi.single i 1) (F *ᵥ c)) = annL V F F *ᵥ c :=
    eq_of_dot fun e => by rw [← annB_single, annL_mulVec]
  show (annL V F F)⁻¹ *ᵥ (fun i => annB V F (Pi.single i 1) (F *ᵥ c)) = c
  rw [h1, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_annL_self V hF), one_mulVec]

lemma coF_annN {F : Matrix (Fin V.dV) (Fin q) ℝ} {w : Fin V.dV → ℝ} (hw : w ∈ annN V F) :
    coF F w = 0 := by
  show (annL V F F)⁻¹ *ᵥ (fun i => annB V F (Pi.single i 1) w) = 0
  rw [show (fun i => annB V F (Pi.single i 1) w) = 0 from funext fun i => hw _, mulVec_zero]

lemma sub_coF_mem {F : Matrix (Fin V.dV) (Fin q) ℝ} (hF : Function.Injective F.mulVec)
    (v : Fin V.dV → ℝ) : v - F *ᵥ coF F v ∈ annN V F := fun c => by
  have h1 : annL V F F *ᵥ coF F v = fun i => annB V F (Pi.single i 1) v := by
    show annL V F F *ᵥ ((annL V F F)⁻¹ *ᵥ _) = _
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_annL_self V hF), one_mulVec]; rfl
  rw [map_sub, ← annL_mulVec, h1, ← annB_single, sub_self]

/-- `V = D ⊕ (𝒩_a ⊕ Q)` -/
theorem isCompl_annN {F : Matrix (Fin V.dV) (Fin q) ℝ} (hF : Function.Injective F.mulVec) :
    IsCompl (LinearMap.range F.mulVecLin) (annN V F) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
  · rintro _ ⟨c, rfl⟩ hv
    have h1 := coF_frame hF c
    rw [← mulVecLin_apply, coF_annN hv] at h1
    rw [← h1, map_zero]
  · have : v = F *ᵥ coF F v + (v - F *ᵥ coF F v) := by abel
    rw [this]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ (sub_coF_mem hF v)

/-- the constant of the relative coordinates -/
noncomputable def cRP (V : VModel) : ℝ := entrySum (LinearMap.toMatrix' (relP V))

/-- the constant of the relative inclusion -/
noncomputable def cRI (V : VModel) : ℝ :=
  entrySum (LinearMap.toMatrix' (V.adapt.symm.toLinearMap ∘ₗ LinearMap.inr ℝ (Fin V.N → ℝ)
    (Fin V.r → ℝ)))

lemma cRP_nonneg (V : VModel) : 0 ≤ cRP V := entrySum_nonneg _
lemma cRI_nonneg (V : VModel) : 0 ≤ cRI V := entrySum_nonneg _

lemma eucl_relP_le (v : Fin V.dV → ℝ) : eucl (relP V v) ≤ cRP V * eucl v := by
  have h := RelPrefix58.eucl_mulVec_le (LinearMap.toMatrix' (relP V)) v
  rwa [LinearMap.toMatrix'_mulVec] at h

lemma eucl_le_relP {v : Fin V.dV → ℝ} (h0 : V.absP v = 0) :
    eucl v ≤ cRI V * eucl (relP V v) := by
  have h := RelPrefix58.eucl_mulVec_le (LinearMap.toMatrix' (V.adapt.symm.toLinearMap ∘ₗ
    LinearMap.inr ℝ (Fin V.N → ℝ) (Fin V.r → ℝ))) (relP V v)
  rw [LinearMap.toMatrix'_mulVec] at h
  have e : (V.adapt.symm.toLinearMap ∘ₗ LinearMap.inr ℝ (Fin V.N → ℝ) (Fin V.r → ℝ)) (relP V v) =
      v := by
    show V.adapt.symm (0, (V.adapt v).2) = v
    rw [← h0]
    exact V.adapt.symm_apply_apply v
  rwa [e] at h

/-- Pythagoras as an inequality -/
lemma eucl_le_of_perp {n : ℕ} {u w : Fin n → ℝ} (h : u ⬝ᵥ w = 0) : eucl u ≤ eucl (u + w) := by
  refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 ?_
  rw [eucl_sq, eucl_sq, add_dotProduct, dotProduct_add, dotProduct_add, h, dotProduct_comm w u, h]
  have : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg w
  linarith

/-- the coefficients split along the vectors of the frame in `K` -/
lemma split_coeff (F : Matrix (Fin V.dV) (Fin q) ℝ) (c : Fin q → ℝ) :
    ∃ z c₂, c = c₂ + z ∧ V.absP (F *ᵥ z) = 0 ∧ ∀ z', V.absP (F *ᵥ z') = 0 → c₂ ⬝ᵥ z' = 0 := by
  obtain ⟨R, h1, h2⟩ := exists_orth_compl (LinearMap.ker (V.absP ∘ₗ F.mulVecLin))
  obtain ⟨z, hz, c₂, hc, e⟩ := Submodule.mem_sup.1
    (show c ∈ LinearMap.ker (V.absP ∘ₗ F.mulVecLin) ⊔ R by rw [h1.sup_eq_top]; trivial)
  refine ⟨z, c₂, by rw [← e, add_comm], hz, fun z' hz' => ?_⟩
  rw [dotProduct_comm]; exact h2 _ hz' _ hc

/-- **the projection to `D` along `𝒩_a ⊕ Q` is bounded by the slope of `D`** (tex 3081–3083:
"compact
lifted flag bounds"): `hlow` is `Sat15Disc.LowBd` -/
theorem eucl_projD_le {F : Matrix (Fin V.dV) (Fin q) ℝ} (hF : Function.Injective F.mulVec) {κ₂ : ℝ}
    (hκ : 0 ≤ κ₂) (hlow : ∀ c : Fin q → ℝ, (∀ z, V.absP (F *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
      eucl (F *ᵥ c) ≤ κ₂ * eucl (V.incl (V.absP (F *ᵥ c)))) (v : Fin V.dV → ℝ) :
    eucl (F *ᵥ coF F v) ≤ (κ₂ * (cIn V * cAP V) +
      cRI V * (cRP V * (1 + κ₂ * (cIn V * cAP V)))) * eucl v := by
  have hi := cIn_nonneg V; have ha := cAP_nonneg V; have hr := cRP_nonneg V; have hs := cRI_nonneg V
  obtain ⟨p1, p2⟩ := perp_of_annB V (sub_coF_mem hF v)
  set c := coF F v with hc
  set n := v - F *ᵥ c with hn
  have hv : v = F *ᵥ c + n := by rw [hn]; abel
  have h1 : eucl (V.absP (F *ᵥ c)) ≤ cAP V * eucl v := by
    refine (eucl_le_of_perp (p1 c)).trans ?_
    rw [← map_add, ← hv]; exact eucl_absP_le V v
  obtain ⟨z, c₂, e, hz, hc₂⟩ := split_coeff F c
  have h2 : V.absP (F *ᵥ c₂) = V.absP (F *ᵥ c) := by
    conv_rhs => rw [e, mulVec_add, map_add, hz, add_zero]
  have h3 : eucl (F *ᵥ c₂) ≤ κ₂ * (cIn V * cAP V) * eucl v := by
    refine (hlow c₂ hc₂).trans ?_
    rw [h2]
    calc _ ≤ κ₂ * (cIn V * (cAP V * eucl v)) := by
          refine mul_le_mul_of_nonneg_left ((eucl_incl_le V _).trans
            (mul_le_mul_of_nonneg_left h1 hi)) hκ
      _ = _ := by ring
  have h4 : eucl (relP V (F *ᵥ z)) ≤ cRP V * ((1 + κ₂ * (cIn V * cAP V)) * eucl v) := by
    have e1 : relP V (F *ᵥ z) + relP V n = relP V (v - F *ᵥ c₂) := by
      rw [← map_add, hv, e, mulVec_add]; congr 1; abel
    refine (eucl_le_of_perp (p2 z hz)).trans ?_
    rw [e1]
    refine (eucl_relP_le _).trans (mul_le_mul_of_nonneg_left ((eucl_sub_le _ _).trans ?_) hr)
    linarith
  have h5 := (eucl_le_relP hz).trans (mul_le_mul_of_nonneg_left h4 hs)
  rw [e, mulVec_add]
  refine (eucl_add_le _ _).trans ((add_le_add h3 h5).trans_eq (by ring))

/-- the angle of `Q` and `S` is a constant of the linear model -/
theorem angle_relQ {F : Matrix (Fin V.dV) (Fin q) ℝ} {s w : Fin V.dV → ℝ}
    (hs : s ∈ LinearMap.range F.mulVecLin) (hsK : s ∈ V.K) (hw : w ∈ relQ V F) :
    eucl w ≤ cRI V * cRP V * eucl (s + w) := by
  obtain ⟨c, rfl⟩ := hs
  have h1 := hw.2 c hsK
  rw [mul_assoc]
  refine (eucl_le_relP hw.1).trans (mul_le_mul_of_nonneg_left ?_ (cRI_nonneg V))
  refine le_trans ?_ (eucl_relP_le _)
  rw [map_add, add_comm]
  exact eucl_le_of_perp (by rw [dotProduct_comm]; exact h1)

end Lin

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the plane of a label is the range of its frame -/
theorem planeX_eq_labFrame {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) :
    planeX P a.2 = LinearMap.range (labFrame G P a).mulVecLin := by
  have hco : ∀ c : Fin (p + 1) → ℝ, labFrame G P a *ᵥ c =
      c 0 • rowX P a.2 0 + G.secι (P.cmp a.2) (P.Lsec a.2 fun i => c i.succ) := fun c => by
    have h1 : (fun i => c i.succ) = ∑ i, c i.succ • (Pi.single i 1 : Fin p → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h2 : ∀ i, (labFrame G P a).col (Fin.succ i) =
        G.secι (P.cmp a.2) (P.Lsec a.2 (Pi.single i 1)) := fun i => by
      show rowX P a.2 (Pi.single i 1) - rowX P a.2 0 = _
      rw [rowX_affine ha (Pi.single i 1)]; abel
    have h3 : labFrame G P a *ᵥ c = ∑ k, c k • (labFrame G P a).col k := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [h3, Fin.sum_univ_succ, h1, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, map_smul, map_smul]
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨z, rfl⟩
    refine ⟨Fin.cons 1 z, ?_⟩
    rw [mulVecLin_apply, hco, rowX_affine ha z]
    simp
  · rintro _ ⟨c, rfl⟩
    rw [mulVecLin_apply, hco]
    have h1 : G.secι (P.cmp a.2) (P.Lsec a.2 fun i => c i.succ) =
        rowX P a.2 (fun i => c i.succ) - rowX P a.2 0 := by rw [rowX_affine ha]; abel
    rw [h1]
    have h0 : ∀ z, rowX P a.2 z ∈ planeX P a.2 := fun z => Submodule.subset_span ⟨z, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h0 _)) (Submodule.sub_mem _ (h0 _) (h0 _))

lemma bT_nonneg (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (j : ℕ) (Y : unitAreaLocus A) : 0 ≤ bT I FI Fl hr1 j Y := by
  exact div_nonneg (eucl_nonneg _) (eucl_nonneg _)

/-- the constant of the projection `π_D` -/
noncomputable def cPi (V : VModel) (κ₂ : ℝ) : ℝ :=
  (κ₂ * (cIn V * cAP V) + cRI V * (cRP V * (1 + κ₂ * (cIn V * cAP V)))) * ((V.dV : ℝ) + 1)

lemma cPi_nonneg (V : VModel) {κ₂ : ℝ} (hκ : 0 ≤ κ₂) : 0 ≤ cPi V κ₂ := by
  have := cIn_nonneg V; have := cAP_nonneg V; have := cRP_nonneg V; have := cRI_nonneg V
  unfold cPi; positivity

/-- **eq:HD from the increment of the code** (tex 3063–3071): `h = (H + Δ) π_D` is the graph
operator
of the pair along `𝒩_a ⊕ Q`; its sizes are those of the increment on the frame of `a` -/
theorem graphOp_of_inc {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ I.G.completeC) (ha' : P.cmp a'.2 ∈ I.G.completeC)
    (htr : IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det) {κ₂ : ℝ} (hκ : 0 ≤ κ₂)
    (hlow : ∀ c, (∀ z, I.G.V.absP (labFrame I.G P a *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
      eucl (labFrame I.G P a *ᵥ c) ≤
        κ₂ * eucl (I.G.V.incl (I.G.V.absP (labFrame I.G P a *ᵥ c)))) :
    ∃ h, (∀ v, h v = gIncL I.G P a a' *ᵥ coF (labFrame I.G P a) v) ∧
      GraphOp P a.2 a'.2 (annN I.G.V (labFrame I.G P a)) h ∧
      ∀ (j : ℕ) (Y : unitAreaLocus A) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ bT I FI Fl hr1 j Y →
        (∀ c, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤
          c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * eucl (labFrame I.G P a *ᵥ c)) →
        (∀ c, eucl ((1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤
          c₂ * Real.exp (-(j : ℝ)) * eucl (labFrame I.G P a *ᵥ c)) →
        SizeH I FI Fl hr1 j Y (relQ I.G.V (labFrame I.G P a)) h (cPi I.G.V κ₂ * c₁)
          (cPi I.G.V κ₂ * c₂) := by
  set F := labFrame I.G P a with hF
  have hinj : Function.Injective F.mulVec := fun x y hxy => sub_eq_zero.1
    (labFrame_injective I.G P ha _ (by
      rw [← hF, Matrix.mulVec_sub]; exact sub_eq_zero.2 hxy))
  set h : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) := (gIncL I.G P a a').mulVecLin ∘ₗ coF F
    with hh
  have hap : ∀ v, h v = gIncL I.G P a a' *ᵥ coF F v := fun _ => rfl
  have hmem := fun c => gIncN_mem I.G.V htr c
  have hπ : ∀ v, eucl (F *ᵥ coF F v) ≤ cPi I.G.V κ₂ * ‖v‖ := fun v => by
    refine (eucl_projD_le hinj hκ hlow v).trans ?_
    have := cIn_nonneg I.G.V; have := cAP_nonneg I.G.V
    have := cRP_nonneg I.G.V; have := cRI_nonneg I.G.V
    unfold cPi
    rw [mul_assoc _ _ ‖v‖]
    exact mul_le_mul_of_nonneg_left (eucl_le_norm v) (by positivity)
  refine ⟨h, hap, ⟨?_, fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩, ?_⟩
  · rw [planeX_eq_labFrame P ha]; exact isCompl_annN hinj
  · exact fun c => annB_eq_zero I.G.V (hmem _).1 (hmem _).2 c
  · rw [hap, coF_annN hv, mulVec_zero]
  · rw [planeX_eq_labFrame P ha] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [planeX_eq_labFrame P ha', hap, mulVecLin_apply, coF_frame hinj]
    exact ⟨_, (gIncN_graph I.G.V _ _ c).symm⟩
  · intro j Y c₁ c₂ hc₁ hc₂ hb hA hD
    refine ⟨(absProj I.G).mulVecLin ∘ₗ h, (1 - absProj I.G).mulVecLin ∘ₗ h, fun v => ?_, fun v =>
        ?_,
      fun v => ⟨?_, fun c hc => ?_⟩, fun v => ?_⟩
    · show h v = absProj I.G *ᵥ h v + (1 - absProj I.G) *ᵥ h v
      rw [← add_mulVec, add_sub_cancel, one_mulVec]
    · refine (norm_le_eucl _).trans ((hA (coF F v)).trans ?_)
      calc _ ≤ c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * (cPi I.G.V κ₂ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (hπ v) (by positivity)
        _ = _ := by ring
    · show I.G.V.absP ((1 - absProj I.G) *ᵥ h v) = 0
      rw [sub_mulVec, one_mulVec, Sat13Disc.absProj_eq, map_sub, VModel.absP_incl, sub_self]
    · show relP I.G.V (F *ᵥ c) ⬝ᵥ relP I.G.V ((1 - absProj I.G) *ᵥ h v) = 0
      have e : relP I.G.V (I.G.V.incl (I.G.V.absP (h v))) = 0 := by
        show (I.G.V.adapt (I.G.V.adapt.symm (I.G.V.absP (h v), 0))).2 = 0
        rw [LinearEquiv.apply_symm_apply]
      rw [sub_mulVec, one_mulVec, Sat13Disc.absProj_eq, map_sub, e, sub_zero]
      exact (hmem _).2 c hc
    · refine (norm_le_eucl _).trans ((hD (coF F v)).trans ?_)
      calc _ ≤ c₂ * Real.exp (-(j : ℝ)) * (cPi I.G.V κ₂ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (hπ v) (by positivity)
        _ = _ := by ring

end Sat15Com
end RationalBilliards
