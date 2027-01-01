/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_LargerCosetLine
import RationalBilliards.Sec07_Leaves.LabelsAlongFlow

/-!
# Lemma 7.16 with the shortest representative of the direction

The shortest representative of a transported class is controlled by any representative
(`norm_offProj_le_of_class`), so the vanishing of the multiplier passes from the shortest
representative to the given direction of the mixed line (`lemma716Q_of_shortDirQ`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace ShortDirBoxes

open Dynamics Moduli CanonStage GeomCoords BoxFlow StratumInputs Units2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ} {k : ℕ}

/-! ## 1. The bound of the shortest representative from a class relation (vector level) -/

private lemma norm_sq_le_dot {n : ℕ} (v : Fin n → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v ⬝ᵥ v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = v ⬝ᵥ v := Real.sq_sqrt h0

private lemma dot_le_card_norm_sq {n : ℕ} (v : Fin n → ℝ) : v ⬝ᵥ v ≤ n * ‖v‖ ^ 2 := by
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have h1 : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
    rw [← abs_mul_abs_self, sq]
    exact mul_le_mul h1 h1 (abs_nonneg _) (norm_nonneg _)
  calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = n * ‖v‖ ^ 2 := by simp

private lemma norm_le_of_dot_le {n : ℕ} {a b : Fin n → ℝ} (h : a ⬝ᵥ a ≤ b ⬝ᵥ b) :
    ‖a‖ ≤ (n + 1) * ‖b‖ := by
  have h1 : ‖a‖ ^ 2 ≤ ((n + 1) * ‖b‖) ^ 2 := by
    have hb := sq_nonneg ‖b‖
    calc ‖a‖ ^ 2 ≤ a ⬝ᵥ a := norm_sq_le_dot a
      _ ≤ b ⬝ᵥ b := h
      _ ≤ n * ‖b‖ ^ 2 := dot_le_card_norm_sq b
      _ ≤ ((n + 1) * ‖b‖) ^ 2 := by
          rw [mul_pow]
          have : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this hb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- **The shortest representative of a transported class is controlled by the transport**
(linear algebra): let `F`, `Gm` be frames (`F` of full rank), `L` a linear map with
`L (range Gm) ⊆ range F`, `vs` a vector and `ws` a representative of its class modulo `range Gm`;
if `vt ≡ c L vs` modulo `range F`, then `‖P_F vt‖ ≤ (n + 1) |c| ‖L ws‖` (`P_F = offProj F`, the
shortest representative). -/
theorem norm_offProj_le_of_class {n k' k'' : ℕ} {F : Matrix (Fin n) (Fin k') ℝ}
    {Gm : Matrix (Fin n) (Fin k'') ℝ} (hF : IsUnit (F.transpose * F).det)
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hLW : ∀ u, L (Gm *ᵥ u) ∈ LinearMap.range F.mulVecLin) {vs ws vt : Fin n → ℝ} {c : ℝ}
    (hws : vs - ws ∈ LinearMap.range Gm.mulVecLin)
    (hcl : vt - c • L vs ∈ LinearMap.range F.mulVecLin) :
    ‖offProj F *ᵥ vt‖ ≤ (n + 1) * (|c| * ‖L ws‖) := by
  obtain ⟨u1, hu1⟩ := hcl
  change F *ᵥ u1 = _ at hu1
  obtain ⟨u2, hu2⟩ := hws
  change Gm *ᵥ u2 = _ at hu2
  obtain ⟨u3, hu3⟩ := hLW u2
  change F *ᵥ u3 = _ at hu3
  have hrep : vt = c • L ws + F *ᵥ (c • u3 + u1) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu3, hu2, hu1, map_sub]
    simp only [smul_sub]
    abel
  have hs : offProj F *ᵥ vt = offProj F *ᵥ (c • L ws) := by
    rw [hrep, offProj_add_frame hF]
  have hdot := dot_offProj_le_add hF (c • L ws) 0
  rw [Matrix.mulVec_zero, add_zero, ← hs] at hdot
  have h1 := norm_le_of_dot_le hdot
  rwa [norm_smul, Real.norm_eq_abs] at h1

/-! ## 3. The class relation at a centre from the coordinate frames -/

/-- **`LinkE` at one centre**: the developed stage direction of the component of `q` lies in
`W⁺ = W + ℝe` of the coordinate data with zero `Q` coordinate (the pointwise form of
`StratumInputs.LinkE`; tex 2477, 2482). -/
def LinkAt (D : I.CoordData dw dq) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (q : I.G.Mt) : Prop :=
  ∃ ce : StratumInputs.IZ dw dq → ℝ, (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧
    I.G.secι (I.G.comp q) (e (I.G.comp q)) = D.Z q *ᵥ ce

/-- at a full centre with `LinkAt`, the developed direction is its scalar coordinate (7.3) times
the frame vector `e` of the data, plus a vector of `W = span(y, A)` -/
theorem secι_eq_csc_add (D : I.CoordData dw dq) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    {q : I.G.Mt} (hF : D.Full q) (h : LinkAt D e q) :
    ∃ u : Fin (dw + 1) → ℝ, I.G.secι (I.G.comp q) (e (I.G.comp q)) =
      D.csc e q • D.e q + Mw D q *ᵥ u := by
  obtain ⟨ce, hce0, hce⟩ := h
  set u : Fin (dw + 1) → ℝ :=
    Fin.cons (ce (Sum.inl (Sum.inl ()))) (fun k => ce (Sum.inl (Sum.inr k))) with hu
  have hce' : ce = cz (ce (Sum.inr (Sum.inl ()))) 0 u := by
    funext j
    rcases j with (i | i) | (i | i)
    · simp [cz, u]
    · simp [cz, u]
    · simp [cz]
    · simp [cz, hce0 i]
  have hcsc : D.csc e q = ce (Sum.inr (Sum.inl ())) := by
    simp only [StratumInputs.CoordData.csc, hce, D.Lm_Z_mulVec hF]
  refine ⟨u, ?_⟩
  calc I.G.secι (I.G.comp q) (e (I.G.comp q)) = D.Z q *ᵥ ce := hce
    _ = D.Z q *ᵥ cz (ce (Sum.inr (Sum.inl ()))) 0 u := congrArg _ hce'
    _ = _ := by rw [Z_cz, Matrix.mulVec_zero, add_zero, hcsc]

/-- **The deck relation of the coordinate frames at a centre** (tex 2623: "equivariance of the
coordinates"; tex 2470–2472: "All these parallel spaces are fixed on the component"): the deck
matrix `ρ_γ` carries `W(p) = span(y_p, A_p)` into `W(γp)` and the frame vector `e_p` to `λ e_{γp}`
modulo `W(γp)`.  For the data `Dpos` this is the deck equivariance of the stage subspaces
`W_ℓ ⊂ W_{ℓ+1}` (frames chosen with `CoordProps`), i.e. Lemma 5.7 (constancy of the planes on a
component) together with the deck equivariance of the lifted flag; it is not derivable from the
present interface (notes). -/
def FrameDeck (D : I.CoordData dw dq) (p : I.G.Mt) (γ : I.G.Γ) (lam : ℝ) : Prop :=
  (∀ u, I.G.ρ γ (Mw D p *ᵥ u) ∈ LinearMap.range (Mw D (γ • p)).mulVecLin) ∧
    I.G.ρ γ (D.e p) - lam • D.e (γ • p) ∈ LinearMap.range (Mw D (γ • p)).mulVecLin

/-- **`FrameDeck` from the deck equivariance of the stage subspaces** (linear algebra): if `ρ_γ`
maps `W(p)` onto `W(γp)` and `e_p` into `W⁺(γp) = W(γp) + ℝ e_{γp}`, and `e_p ∉ W(p)` (part of
`CoordProps`: `e ∈ W_{ℓ+1} \ W_ℓ`), then `FrameDeck` holds with some unit `λ ≠ 0`.  So the frame
relation needed by `classRel_of_link` is exactly the deck equivariance of the subspaces
`W_ℓ ⊂ W_{ℓ+1}` at the components of `p` and `γ p`, independently of the choice of the frames. -/
theorem frameDeck_of_subspaces (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ}
    (hW : (LinearMap.range (Mw D p).mulVecLin).map (I.G.ρ γ).toLinearMap =
      LinearMap.range (Mw D (γ • p)).mulVecLin)
    (hWp : I.G.ρ γ (D.e p) ∈
      LinearMap.range (Mw D (γ • p)).mulVecLin ⊔ Submodule.span ℝ {D.e (γ • p)})
    (hne : D.e p ∉ LinearMap.range (Mw D p).mulVecLin) :
    ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck D p γ lam := by
  obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.1 hWp
  obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have hsub : I.G.ρ γ (D.e p) - lam • D.e (γ • p) ∈ LinearMap.range (Mw D (γ • p)).mulVecLin := by
    rw [← hwv, add_sub_cancel_right]; exact hw
  have hmapW : ∀ u, I.G.ρ γ (Mw D p *ᵥ u) ∈ LinearMap.range (Mw D (γ • p)).mulVecLin := by
    intro u
    rw [← hW]
    exact Submodule.mem_map_of_mem ⟨u, rfl⟩
  refine ⟨lam, fun h0 => hne ?_, hmapW, hsub⟩
  rw [h0, zero_smul, sub_zero, ← hW] at hsub
  obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hsub
  have : x = D.e p := (I.G.ρ γ).injective hxe
  rw [← this]; exact hx

/-- **The class relation from the scalar coordinates** (algebra): at full centres `p`, `γ p` with
`LinkAt`, under the frame relation `FrameDeck` with unit `λ ≠ 0`, the relation `csc(γp) = c csc(p)`
of the scalar coordinates gives `ι e(comp γp) ≡ (c/λ) ρ_γ ι e(comp p)` modulo `W(γp)`. -/
theorem classRel_of_link (D : I.CoordData dw dq) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    {p : I.G.Mt} {γ : I.G.Γ} {lam c : ℝ} (hFp : D.Full p) (hFq : D.Full (γ • p))
    (hlp : LinkAt D e p) (hlq : LinkAt D e (γ • p)) (hfd : FrameDeck D p γ lam) (hlam : lam ≠ 0)
    (hcsc : D.csc e (γ • p) = c * D.csc e p) :
    I.G.secι (I.G.comp (γ • p)) (e (I.G.comp (γ • p))) -
      (c / lam) • I.G.ρ γ (I.G.secι (I.G.comp p) (e (I.G.comp p))) ∈
        LinearMap.range (Mw D (γ • p)).mulVecLin := by
  obtain ⟨u, hu⟩ := secι_eq_csc_add D e hFp hlp
  obtain ⟨u', hu'⟩ := secι_eq_csc_add D e hFq hlq
  obtain ⟨hW, he⟩ := hfd
  rw [hu', hu, map_add, map_smul, hcsc]
  set t := D.csc e p
  have hct : c * t = (c / lam * t) * lam := by field_simp
  have e1 : (c * t) • D.e (γ • p) + Mw D (γ • p) *ᵥ u' -
      (c / lam) • (t • I.G.ρ γ (D.e p) + I.G.ρ γ (Mw D p *ᵥ u)) =
      Mw D (γ • p) *ᵥ u' - (c / lam) • I.G.ρ γ (Mw D p *ᵥ u) -
        (c / lam * t) • (I.G.ρ γ (D.e p) - lam • D.e (γ • p)) := by
    rw [hct]
    simp only [smul_add, smul_sub, mul_smul]
    abel
  rw [e1]
  exact sub_mem (sub_mem ⟨u', rfl⟩ (Submodule.smul_mem _ _ (hW u))) (Submodule.smul_mem _ _ he)

/-! ## 5. The shortest representative in the consumers of the stage line -/

/-- **(D) The frame `WF` of `W` at the component of a complete centre** is first-row and spans a
subspace of `W = span(y, A)` of the coordinate data, and the coordinates (7.3) are full. -/
def WFin (D : I.CoordData dw dq) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (p : I.G.Mt) : Prop :=
  I.G.comp p ∈ I.G.completeC → D.Full p ∧
    (∀ c, I.G.V.Ωf (WF (I.G.comp p) *ᵥ c) (I.G.secY (I.G.comp p)) = 0) ∧
    LinearMap.range (WF (I.G.comp p)).mulVecLin ≤ LinearMap.range (Mw D p).mulVecLin

/-- the shortest representative differs from the direction by a vector of `W(p)` -/
lemma secι_shortDir_eq_sub (D : I.CoordData dw dq) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC)
    (hW : WFin D WF q) : ∃ u : Fin (dw + 1) → ℝ,
      I.G.secι (I.G.comp q) (shortDir WF e (I.G.comp q)) =
        I.G.secι (I.G.comp q) (e (I.G.comp q)) - Mw D q *ᵥ u := by
  obtain ⟨-, hWy, hle⟩ := hW hq
  obtain ⟨u, hu⟩ := hle (secι_shortDir_sub_mem e hq hWy)
  change Mw D q *ᵥ u = _ at hu
  exact ⟨u, by rw [hu]; abel⟩

/-- `LinkAt` passes to the shortest representative -/
theorem linkAt_shortDir (D : I.CoordData dw dq) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) {p : I.G.Mt} (hW : WFin D WF p)
    (hpc : I.G.comp p ∈ I.G.completeC) (h : LinkAt D e p) : LinkAt D (shortDir WF e) p := by
  obtain ⟨ce, hce0, hce⟩ := h
  obtain ⟨u, hu⟩ := secι_shortDir_eq_sub D WF e hpc hW
  refine ⟨ce - cz 0 0 u, fun j => by simp [hce0 j, cz], ?_⟩
  rw [hu, Matrix.mulVec_sub, ← Mw_mulVec_eq_Z, ← hce]

/-- **`LinkE` passes to the shortest representative** -/
theorem linkE_shortDir {D : I.CoordData dw dq} {η : Measure (unitAreaLocus A)}
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ) {e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ}
    (hlinkE : I.LinkE D η e) (hW : ∀ᵐ p ∂(I.G.lift η), WFin D WF p) :
    I.LinkE D η (shortDir WF e) := by
  filter_upwards [hlinkE, hW] with p h1 h2 hpc
  exact linkAt_shortDir D WF e h2 hpc (h1 hpc)

/-- **Transfer of the conclusion**: the vanishing of the measurable multiplier per unit of the
shortest representative gives that of `e` (the scalar coordinates agree almost surely,
`csc_shortDir`). -/
theorem ae_Mmes_eq_zero_transfer (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hW : ∀ᵐ p ∂(I.G.lift η), WFin D WF p) (hcsc : AEMeasurable (D.csc e) (I.G.lift η))
    (hcsc' : AEMeasurable (D.csc (shortDir WF e)) (I.G.lift η))
    (h0 : ∀ᵐ p ∂(I.G.lift η), D.Mmes η (shortDir WF e) hcsc' p = 0) :
    ∀ᵐ p ∂(I.G.lift η), D.Mmes η e hcsc p = 0 := by
  filter_upwards [h0, hW, hcsc.ae_eq_mk, hcsc'.ae_eq_mk] with p h1 h2 h3 h4
  simp only [StratumInputs.CoordData.Mmes] at h1 ⊢
  rw [← h4, csc_shortDir D WF e p h2] at h1
  rw [← h3]
  exact h1

/-! ## 6. The coset line: shortest representative of the coset direction -/

/-- **the shortest representative of the coset direction `e (b, a)` modulo `W(b)`** (as
`shortDir`, for each larger coset `a`) -/
noncomputable def shortDirQ (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Fin (I.G.V.dV - 1) → ℝ :=
  secInv I c.1 *ᵥ (offProj (WF c.1) *ᵥ (secMat I c.1 *ᵥ e c))

lemma measurable_shortDirQ (GD : GeomData I) {WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ}
    (hWF : Measurable WF) {e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ}
    (he : Measurable e) : Measurable (shortDirQ WF e) :=
  CoordData.measurable_mulVec_gen ((measurable_secInv GD).comp measurable_fst)
    (CoordData.measurable_mulVec_gen (measurable_offProj (hWF.comp measurable_fst))
      (CoordData.measurable_mulVec_gen ((measurable_secMat GD).comp measurable_fst) he))

/-- the shortest representative of the coset direction differs from it by a vector of `W(p)` -/
lemma secι_shortDirQ_eq_sub (Dl : I.CoordData dw dq)
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {q : I.G.Mt}
    (hq : I.G.comp q ∈ I.G.completeC) (hW : WFin Dl WF q) : ∃ u : Fin (dw + 1) → ℝ,
      I.G.secι (I.G.comp q) (shortDirQ WF e (Dl.qc q)) =
        I.G.secι (I.G.comp q) (e (Dl.qc q)) - Mw Dl q *ᵥ u :=
  secι_shortDir_eq_sub Dl WF (fun b => e (b, (Dl.qc q).2)) hq hW

/-- **the coordinates (7.3) of the shortest representative of the coset direction** differ from
those of the direction only in the `W` block -/
lemma ceQ_shortDirQ (Dl : I.CoordData dw dq) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {q : I.G.Mt}
    (hW : WFin Dl WF q) : ∃ u : Fin (dw + 1) → ℝ,
      BoxQ.ceQ Dl (shortDirQ WF e) q = BoxQ.ceQ Dl e q - cz 0 0 u := by
  by_cases hq : I.G.comp q ∈ I.G.completeC
  · obtain ⟨u, hu⟩ := secι_shortDirQ_eq_sub Dl WF e hq hW
    refine ⟨u, ?_⟩
    simp only [BoxQ.ceQ]
    rw [hu, Matrix.mulVec_sub, Mw_mulVec_eq_Z, Dl.Lm_Z_mulVec (hW hq).1]
  · refine ⟨0, ?_⟩
    simp only [BoxQ.ceQ, I.G.secι_of_not_complete hq, LinearMap.zero_apply, Matrix.mulVec_zero]
    funext j
    rcases j with (i | i) | (i | i) <;> simp [cz]

/-- the scalar coordinate of the coset direction does not see the free directions -/
lemma cq_shortDirQ (Dl : I.CoordData dw dq) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {q : I.G.Mt}
    (hW : WFin Dl WF q) : BoxQ.cq Dl (shortDirQ WF e) q = BoxQ.cq Dl e q := by
  obtain ⟨u, hu⟩ := ceQ_shortDirQ Dl WF e hW
  simp only [BoxQ.cq, hu, Pi.sub_apply]
  simp [cz]

private lemma cz0_eq_cW (u : Fin (dw + 1) → ℝ) :
    (cz 0 0 u : IZ dw dq → ℝ) = CoordData.cW (fun i => (cz 0 0 u : IZ dw dq → ℝ) (Sum.inl i)) := by
  funext j
  rcases j with i | (i | i) <;> rfl

private lemma cW_sub (w w' : Ew dw) :
    (CoordData.cW (dq := dq) (w - w') : IZ dw dq → ℝ) = CoordData.cW w - CoordData.cW w' := by
  funext j
  rcases j with i | i <;> simp [CoordData.cW]

/-- **`LinkQ` passes to the shortest representative** -/
theorem linkQ_shortDirQ {dq' : ℕ} {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {p : I.G.Mt}
    (hpc : I.G.comp p ∈ I.G.completeC) (hW : WFin Dl WF p) (h : CosetSec.LinkQ D e p) :
    CosetSec.LinkQ D (shortDirQ WF e) p := by
  obtain ⟨w₀, t, ht, he⟩ := h
  obtain ⟨u, hu⟩ := secι_shortDirQ_eq_sub Dl WF e hpc hW
  refine ⟨w₀ - fun i => (cz 0 0 u : IZ dw dq → ℝ) (Sum.inl i), t, ht, ?_⟩
  rw [hu, he, Mw_mulVec_eq_Z, cz0_eq_cW, cW_sub, Matrix.mulVec_sub]
  abel

/-- **the case of the coset line passes to the shortest representative** -/
theorem caseAt_scalSetQ_shortDirQ {dq' : ℕ} {Dl : I.CoordData dw dq}
    (D : CDQ.CoordDataQ Dl dq') {η : Measure (unitAreaLocus A)}
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    {e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ}
    (hcase : I.CaseAt (· ∈ CosetSec.ScalSetQ D e η) η)
    (hW : ∀ᵐ p ∂(I.G.lift η), WFin Dl WF p) :
    I.CaseAt (· ∈ CosetSec.ScalSetQ D (shortDirQ WF e) η) η := by
  unfold StratumInputs.CaseAt at hcase ⊢
  filter_upwards [hcase, hW] with p h1 h2 hpc
  exact ⟨(h1 hpc).1, fun hc => linkQ_shortDirQ D WF e hc h2 ((h1 hpc).2 hc)⟩

/-- **Transfer of the conclusion for the coset line**: the vanishing of the measurable multiplier
per unit of the shortest representative gives `Lemma716Q` for the coset direction `e` itself
(`lemma716Q_of_M` with `M = MQmes (shortDirQ WF e)`, which is `MQ e` almost everywhere:
`cq_shortDirQ`). -/
theorem lemma716Q_of_shortDirQ {dq' : ℕ} {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] (I7 : Sec7Inputs I.G)
    {WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ}
    {e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ}
    (hcase : I.CaseAt (· ∈ CosetSec.ScalSetQ D e η) η)
    (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p) (hW : ∀ᵐ p ∂(I.G.lift η), WFin Dl WF p)
    (hcq' : AEMeasurable (BoxQ.cq Dl (shortDirQ WF e)) (I.G.lift η))
    (h0 : ∀ᵐ p ∂(I.G.lift η), BoxQ.MQmes D η (shortDirQ WF e) hcq' p = 0) :
    CosetSec.Lemma716Q Dl η e := by
  refine BoxQ.lemma716Q_of_M D η I7 e hcase hgood _ ?_ h0
  filter_upwards [BoxQ.ae_MQmes_eq D η _ hcq', hW] with p h1 h2
  rw [h1]
  simp only [BoxQ.MQ, cq_shortDirQ Dl WF e h2]

end ShortDirBoxes
end Thm18
end RationalBilliards
