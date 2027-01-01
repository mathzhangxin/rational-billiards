/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.FlagDataOfLabels
import RationalBilliards.Sec09_Counting.FlagVolumeCocycle

/-!
# The Jacobian of the transport on the planes of a stage

Paper, tex 3634–3642: "At a retained hit the determinant of `T` on `D` is comparable to
`Jac(T|_P)`, by bounded graph slopes and the identity on `S`.  Symplectic duality between `V_a/P`
and `F` identifies this last volume with `Jac(T|_F)`, up to compact constants."

* `vol_pos`: at a positive stage `D = ℝx + S + ℝy + Ê_i`, the frame `[x, y, S, Ê_i]` is moved by
  the transport to `[e^l x', e^{-l} y', S, Ê_i' C]`;
* `vol_neg`: at a negative stage `D = ℝx + (ℝy + Ê_k)^⊥ = F_k^⊥`, by duality;
* both have the form `vol(TM)² Φ_j = vol(M)² Φ_{j+l} e^{2c}` with a function `Φ` of the visit.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Com

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  FlatGr RelPrefix58 Sat10Inc Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the deck matrices on `𝒱_a` have determinant `± 1` -/
lemma det_ρabs_sq (G : Cover (g := g) (κ := κ) μ) (γ : G.Γ) : (G.ρabs γ).det ^ 2 = 1 := by
  have h := congrArg det (G.ρabs_symp γ)
  rw [det_mul, det_mul, det_transpose] at h
  have h2 := congrArg det G.V.J_orth
  rw [det_mul, det_transpose, det_one] at h2
  linear_combination G.V.J.det * h - (G.ρabs γ).det ^ 2 * h2 + h2

/-- **the deck matrices on `V` have determinant `± 1`**: they fix `K` and are symplectic on `V/K` -/
theorem det_flatHom_sq (G : Cover (g := g) (κ := κ) μ) (γ : G.Γ) :
    (flatHom G γ).det ^ 2 = 1 := by
  set f : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) := (G.ρ γ).toLinearMap with hf
  have hdet : (flatHom G γ).det = LinearMap.det f := by
    show (LinearMap.toMatrix' f).det = _
    rw [LinearMap.det_toMatrix']
  have hK : G.V.K ≤ G.V.K.comap f := fun v hv => by
    show G.ρ γ v ∈ G.V.K
    rw [G.ρ_K γ v hv]; exact hv
  have h1 := LinearMap.det_eq_det_mul_det G.V.K f hK
  have h2 : f.restrict hK = LinearMap.id := by
    ext v : 2
    exact congrArg Subtype.val (Subtype.ext (G.ρ_K γ v v.2) : (⟨_, _⟩ : G.V.K) = v)
  have hsurj : Function.Surjective G.V.absP := fun a => ⟨G.V.incl a, G.V.absP_incl a⟩
  set e := G.V.absP.quotKerEquivOfSurjective hsurj with he
  have h3 : LinearMap.det (G.V.K.mapQ G.V.K f hK) = (G.ρabs γ).det := by
    refine (LinearMap.det_conj _ e).symm.trans ((congrArg LinearMap.det ?_).trans
      (LinearMap.det_toLin' _))
    refine LinearMap.ext fun a => ?_
    obtain ⟨v, rfl⟩ := hsurj a
    have h4 : e.symm (G.V.absP v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    show e ((G.V.K.mapQ G.V.K f hK) (e.symm (G.V.absP v))) = _
    rw [h4, Matrix.toLin'_apply, ← G.absP_ρ]
    rfl
  rw [hdet, h1, h2, h3, LinearMap.det_id, one_mul]
  exact det_ρabs_sq G γ

variable {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)

/-- the frame `[x, y, S, Ê_i]` of the plane of a positive stage at a marked point (tex 2465) -/
noncomputable def posFr {s : ℕ} (σ : Matrix (Fin I.G.V.dV) (Fin s) ℝ) (i : ℕ) (q : I.G.Mt) :
    Matrix (Fin I.G.V.dV) ((Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i)) ℝ :=
  fromCols (fromCols (replicateCol Unit (I.G.dev q).1) (replicateCol Unit (I.G.dev q).2))
    (fromCols σ (liftFr I FI Fl i q))

/-- the equations of the plane `F_k^⊥` of a negative stage at a marked point (tex 2497) -/
noncomputable def negEq (k : ℕ) (q : I.G.Mt) : Matrix (Fin k) (Fin I.G.V.dV) ℝ :=
  (I.G.bframe q * onFrame I FI Fl k (I.G.pr q)).transpose * I.G.V.J * Sat13Disc.absMx I.G.V

variable {I FI Fl}

lemma posFr_mulVec {s : ℕ} (σ : Matrix (Fin I.G.V.dV) (Fin s) ℝ) (i : ℕ) (q : I.G.Mt)
    (v : (Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i) → ℝ) : posFr I FI Fl σ i q *ᵥ v =
      (v (.inl (.inl ())) • (I.G.dev q).1 + v (.inl (.inr ())) • (I.G.dev q).2) +
        (σ *ᵥ (fun k => v (.inr (.inl k))) + liftFr I FI Fl i q *ᵥ fun k => v (.inr (.inr k))) := by
  have h : ∀ (w : Fin I.G.V.dV → ℝ) (u : Unit → ℝ), replicateCol Unit w *ᵥ u = u () • w :=
    fun w u => by ext r; simp [mulVec, dotProduct, mul_comm]
  rw [posFr, fromCols_mulVec, fromCols_mulVec, fromCols_mulVec, h, h]
  rfl

/-- **The volume of the transport at a positive stage** (tex 3634–3642): "the determinant of `T` on
`D` is comparable to `Jac(T|_P)`, by bounded graph slopes and the identity on `S`" -/
theorem vol_pos {s i : ℕ} (hi : i ≤ I.G.V.N - 2) {j l : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ I.G.good) (hπ : ∀ ω, piB FI i (Fl i hi ω).1 = ω)
    (hrel : LinearMap.range (I.relPl FI Fl i (secAtJ I.G (j + l) ω)).mulVecLin =
      (LinearMap.range (I.relPl FI Fl i (secAtJ I.G j ω)).mulVecLin).map
        (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap)
    (σ : Matrix (Fin I.G.V.dV) (Fin s) ℝ) (hσ : ∀ u, σ *ᵥ u ∈ I.G.V.K)
    {T : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hT : T = LinearMap.range σ.mulVecLin) {n : ℕ}
    (hn : n = 2 + s + i) (M : Matrix (Fin I.G.V.dV) (Fin n) ℝ)
    (hM : ∀ u, M *ᵥ u ∈ Submodule.span ℝ {(rows I.G j ω).1} ⊔
      (T ⊔ LinearMap.range (I.relPl FI Fl i (secAtJ I.G j ω)).mulVecLin)) :
    gd (flatHom I.G (γint I.G j (j + l) ω) * M) * gd (posFr I FI Fl σ i (secAtJ I.G j ω)) =
      gd M * gd (posFr I FI Fl σ i (secAtJ I.G (j + l) ω)) *
        Real.exp (2 * c FI i (SL2.aSL (-(l : ℝ)))
          (Fl i hi (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1) := by
  obtain ⟨C, h1, -, h3⟩ := flag_transport hi hω hπ hrel
  obtain ⟨r2, r1⟩ := rows_transport I.G j (j + l) hω
  set γ := γint I.G j (j + l) ω
  set q := secAtJ I.G j ω with hq
  set q' := secAtJ I.G (j + l) ω
  set t : ℝ := ((j + l : ℕ) : ℝ) - j
  have hx : I.G.ρ γ (I.G.dev q).1 = Real.exp t • (I.G.dev q').1 := by
    show _ = Real.exp t • (rows I.G (j + l) ω).1
    rw [r1, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]; rfl
  have hy : I.G.ρ γ (I.G.dev q).2 = Real.exp (-t) • (I.G.dev q').2 := by
    show _ = Real.exp (-t) • (rows I.G (j + l) ω).2
    rw [r2, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]; rfl
  set Δ : Matrix ((Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i)) ((Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i)) ℝ :=
    fromBlocks (fromBlocks (Matrix.of fun _ _ => Real.exp t) 0 0
      (Matrix.of fun _ _ => Real.exp (-t))) 0 0 (fromBlocks 1 0 0 C) with hΔ
  have hdet : Δ.det = C.det := by
    rw [hΔ, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul,
      det_unique, det_unique, of_apply, of_apply, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul]
  have hTF : flatHom I.G γ * posFr I FI Fl σ i q = posFr I FI Fl σ i q' * Δ := by
    refine Matrix.mulVec_injective (funext fun v => ?_)
    have hL := congrFun (congrArg Matrix.mulVec h1) fun k => v (.inr (.inr k))
    rw [← mulVec_mulVec, ← mulVec_mulVec, flatHom_mulVec] at hL
    show (flatHom I.G γ * posFr I FI Fl σ i q) *ᵥ v = (posFr I FI Fl σ i q' * Δ) *ᵥ v
    rw [← mulVec_mulVec, ← mulVec_mulVec, flatHom_mulVec, posFr_mulVec, posFr_mulVec, map_add,
      map_add, map_add, map_smul, map_smul, hx, hy, I.G.ρ_K γ _ (hσ _), hL]
    have e1 : (Δ *ᵥ v) (.inl (.inl ())) = Real.exp t * v (.inl (.inl ())) := by
      simp [hΔ, mulVec, dotProduct]
    have e2 : (Δ *ᵥ v) (.inl (.inr ())) = Real.exp (-t) * v (.inl (.inr ())) := by
      simp [hΔ, mulVec, dotProduct]
    have e3 : (fun k => (Δ *ᵥ v) (.inr (.inl k))) = fun k => v (.inr (.inl k)) := by
      funext k; simp [hΔ, mulVec, dotProduct, Matrix.one_apply]
    have e4 : (fun k => (Δ *ᵥ v) (.inr (.inr k))) = C *ᵥ fun k => v (.inr (.inr k)) := by
      funext k; simp [hΔ, mulVec, dotProduct]
    rw [e1, e2, e3, e4, smul_smul, smul_smul, mul_comm (Real.exp t), mul_comm (Real.exp (-t))]
  -- the columns of `M` in the frame
  have hcol : ∀ k, ∃ w, M *ᵥ Pi.single k 1 = posFr I FI Fl σ i q *ᵥ w := fun k => by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hM (Pi.single k 1))
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [hT] at hb1
    obtain ⟨u1, rfl⟩ := hb1
    obtain ⟨u2, rfl⟩ := hb2
    have hR := isUnit_onR (FI := FI) (Fl := Fl) hi (I.G.pr q)
    refine ⟨Sum.elim (Sum.elim (fun _ => α) (fun _ => u2 (Fin.last i)))
      (Sum.elim u1 ((onR I FI Fl i (I.G.pr q))⁻¹ *ᵥ fun k => u2 k.castSucc)), ?_⟩
    rw [← hab, posFr_mulVec, mulVecLin_apply, mulVecLin_apply, StratumInputs.relPl,
      CD2.snocCol_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [liftFr, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
    show α • (I.G.dev q).1 + _ = _
    abel
  choose w hw using hcol
  have hMF : M = posFr I FI Fl σ i q * Matrix.of fun r k => w k r := by
    ext r k
    have := congrFun (hw k) r
    rw [mulVec_single_one] at this
    refine this.trans ?_
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have e : Fin n ≃ (Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i) := Fintype.equivOfCardEq (by simp; omega)
  have h := gram_ratio (flatHom I.G γ) _ _ Δ hTF M e _ hMF
  rw [h, hdet, h3]

/-- the equations of `F_k^⊥` are independent -/
lemma gd_negEq_pos {k : ℕ} (hk : k ≤ I.G.V.N - 2) (q : I.G.Mt) :
    0 < gd (negEq I FI Fl k q).transpose := by
  refine (gramDet_pos_iff _).2 fun u v huv => ?_
  have habs : ∀ v, Sat13Disc.absMx I.G.V *ᵥ v = I.G.V.absP v :=
    fun v => LinearMap.toMatrix'_mulVec _ _
  set F := I.G.bframe q * onFrame I FI Fl k (I.G.pr q) with hF
  -- pair with every vector of `V`
  have h1 : ∀ w : Fin I.G.V.N → ℝ, (I.G.V.J.transpose *ᵥ (F *ᵥ u)) ⬝ᵥ w =
      (I.G.V.J.transpose *ᵥ (F *ᵥ v)) ⬝ᵥ w := fun w => by
    have h2 := congrArg (· ⬝ᵥ I.G.V.incl w) huv
    simp only [negEq, ← hF] at h2
    have h3 : ∀ u, ((F.transpose * I.G.V.J * Sat13Disc.absMx I.G.V).transpose *ᵥ u) ⬝ᵥ
        I.G.V.incl w = (I.G.V.J.transpose *ᵥ (F *ᵥ u)) ⬝ᵥ w := fun u => by
      rw [dot_mulVec_l, transpose_transpose, ← mulVec_mulVec, habs, I.G.V.absP_incl,
        ← mulVec_mulVec, dot_mulVec_l, dot_mulVec_l, transpose_transpose]
    rwa [h3, h3] at h2
  have h4 : I.G.V.J.transpose *ᵥ (F *ᵥ u) = I.G.V.J.transpose *ᵥ (F *ᵥ v) :=
    dotProduct_eq _ _ h1
  have hJ : I.G.V.J * I.G.V.J.transpose = 1 := mul_eq_one_comm.1 I.G.V.J_orth
  have h5 := congrArg (I.G.V.J *ᵥ ·) h4
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hJ, Matrix.one_mul] at h5
  have h6 := congrArg ((F.transpose * I.G.hodgeG q) *ᵥ ·) h5
  have h7 : F.transpose * I.G.hodgeG q * F = 1 := by
    rw [hF, transpose_mul]
    calc _ = (onFrame I FI Fl k (I.G.pr q)).transpose * ((I.G.bframe q).transpose *
          I.G.hodgeG q * I.G.bframe q) * onFrame I FI Fl k (I.G.pr q) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [I.G.bframe_orth, Matrix.mul_one, onFrame_orth hk]
  simpa only [mulVec_mulVec, h7, one_mulVec] using h6

/-- **The volume of the transport at a negative stage** (tex 3638–3642): "Symplectic duality between
`V_a/P` and `F` identifies this last volume with `Jac(T|_F)`" -/
theorem vol_neg {k : ℕ} (hk : k ≤ I.G.V.N - 2) {j l : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ I.G.good) (hπ : ∀ ω, piB FI k (Fl k hk ω).1 = ω)
    (hrel : LinearMap.range (I.relPl FI Fl k (secAtJ I.G (j + l) ω)).mulVecLin =
      (LinearMap.range (I.relPl FI Fl k (secAtJ I.G j ω)).mulVecLin).map
        (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap) {n : ℕ} (hn : n + k = I.G.V.dV)
    (M : Matrix (Fin I.G.V.dV) (Fin n) ℝ) (hMi : 0 < gd M)
    (hM : ∀ u, ∀ v ∈ Sat13Disc.UB I FI Fl k (SL2.aSL (-(j : ℝ)) • ω),
      I.G.V.absP (M *ᵥ u) ⬝ᵥ (I.G.V.J *ᵥ v) = 0) :
    gd (flatHom I.G (γint I.G j (j + l) ω) * M) * gd (negEq I FI Fl k (secAtJ I.G j ω)).transpose =
      gd M * gd (negEq I FI Fl k (secAtJ I.G (j + l) ω)).transpose *
        Real.exp (2 * c FI k (SL2.aSL (-(l : ℝ)))
          (Fl k hk (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1) := by
  obtain ⟨C, -, h2, h3⟩ := flag_transport hk hω hπ hrel
  set γ := γint I.G j (j + l) ω
  set q := secAtJ I.G j ω with hq
  set q' := secAtJ I.G (j + l) ω
  set x := SL2.aSL (-(j : ℝ)) • ω with hx
  set x' := SL2.aSL (-((j + l : ℕ) : ℝ)) • ω with hx'
  have hxg : x ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hω
  have hxg' : x' ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hω
  have hpr : I.G.pr q = x := I.G.pr_sec x hxg.2
  have hpr' : I.G.pr q' = x' := I.G.pr_sec x' hxg'.2
  have habs : ∀ v, Sat13Disc.absMx I.G.V *ᵥ v = I.G.V.absP v :=
    fun v => LinearMap.toMatrix'_mulVec _ _
  set F := I.G.bframe q * onFrame I FI Fl k x with hF
  set F' := I.G.bframe q' * onFrame I FI Fl k x' with hF'
  have hE : negEq I FI Fl k q = F.transpose * I.G.V.J * Sat13Disc.absMx I.G.V := by
    rw [negEq, hpr]
  have hE' : negEq I FI Fl k q' = F'.transpose * I.G.V.J * Sat13Disc.absMx I.G.V := by
    rw [negEq, hpr']
  have hπT : Sat13Disc.absMx I.G.V * flatHom I.G γ = I.G.ρabs γ * Sat13Disc.absMx I.G.V := by
    refine Matrix.mulVec_injective (funext fun v => ?_)
    show (_ * _) *ᵥ v = (_ * _) *ᵥ v
    rw [← mulVec_mulVec, ← mulVec_mulVec, habs, habs, flatHom_mulVec, I.G.absP_ρ]
  have hC : C.transpose * (negEq I FI Fl k q' * flatHom I.G γ) = negEq I FI Fl k q := by
    rw [hE, hE']
    calc _ = (F' * C).transpose * I.G.V.J * (Sat13Disc.absMx I.G.V * flatHom I.G γ) := by
          rw [transpose_mul F' C]; simp only [Matrix.mul_assoc]
      _ = F.transpose * ((I.G.ρabs γ).transpose * I.G.V.J * I.G.ρabs γ) *
            Sat13Disc.absMx I.G.V := by
          rw [hπT, ← h2, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [I.G.ρabs_symp]
  have hEM : negEq I FI Fl k q * M = 0 := by
    refine Matrix.mulVec_injective (funext fun u => ?_)
    show (_ * _) *ᵥ u = (0 : Matrix _ _ ℝ) *ᵥ u
    rw [zero_mulVec, hE, ← mulVec_mulVec, ← mulVec_mulVec, habs, ← mulVec_mulVec]
    funext r
    have hFr : I.G.bframe (I.G.sec x) *ᵥ (I.canonFrames FI Fl k x *ᵥ
        (onR I FI Fl k x *ᵥ Pi.single r 1)) = F *ᵥ Pi.single r 1 := by
      rw [hF, onFrame, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]; rfl
    have h4 := hM u (F *ᵥ Pi.single r 1) ((Sat13Disc.mem_UB I FI Fl).2
      ⟨onR I FI Fl k x *ᵥ Pi.single r 1, hFr⟩)
    rw [Sat13Disc.dotJ_anti, neg_eq_zero, dot_mulVec_l, single_one_dotProduct] at h4
    exact h4
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0] at h3; have := Real.exp_pos (2 * c FI k (SL2.aSL (-(l : ℝ))) (Fl k hk (τB FI x)).1)
    rw [← h3] at this; norm_num at this
  have hTM : negEq I FI Fl k q' * (flatHom I.G γ * M) = 0 := by
    have h4 : C.transpose * (negEq I FI Fl k q' * (flatHom I.G γ * M)) = 0 := by
      rw [← Matrix.mul_assoc (negEq I FI Fl k q'), ← Matrix.mul_assoc, hC, hEM]
    have hCt : IsUnit C.transpose.det := by rwa [det_transpose]
    have h5 := congrArg (C.transpose⁻¹ * ·) h4
    simpa only [← Matrix.mul_assoc C.transpose⁻¹, Matrix.nonsing_inv_mul _ hCt, Matrix.one_mul,
      Matrix.mul_zero] using h5
  have hTu : IsUnit (flatHom I.G γ).det := isUnit_iff_ne_zero.2 fun h0 => by
    have := det_flatHom_sq I.G γ
    rw [h0] at this; norm_num at this
  have hG : 0 < gd (flatHom I.G γ * M) :=
    gramDet_mul_left_pos hTu ((gramDet_pos_iff _).1 hMi)
  rw [← h3]
  exact gram_dual (flatHom I.G γ) (det_flatHom_sq I.G γ) M _ _ C hn hEM hTM hC
    (gd_negEq_pos hk q) hG

end Sat14Com
end RationalBilliards
