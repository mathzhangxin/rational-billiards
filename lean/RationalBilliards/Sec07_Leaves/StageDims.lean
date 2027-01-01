/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.PlaqueLabel
import RationalBilliards.Sec07_Leaves.StagesAtGenericPoints

/-!
# Dimensions of the stage planes

At a complete component: `Ê_ℓ` meets `span(y, K)` only in `0` (`liftMap_indep`), and the dimension
of the plane `W_k^-` of a negative stage is `dim V - 1 - k` (`finrank_gWneg`); similarly at the
positive stages (tex 2457–2499).
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

namespace StratumInputs

/-- the first developed row of a complete component is the deck translate of the first row at
the fundamental-domain point -/
theorem secX_eq {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0) :
    I.G.secX b = I.G.ρ (I.cmpDeck b) (I.G.dev (I.G.sec (I.basePt b))).1 := by
  obtain ⟨-, -, -, hd⟩ := I.G.sec_spec hb
  have h0 := congrArg Prod.fst (hd 0)
  rw [← hγ, I.G.dev_deck, map_zero, add_zero] at h0
  exact h0.symm

/-- `Ω(x_b, Ê_k) = 0` -/
theorem omega_secX_liftMap (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0) (u : Fin k → ℝ) :
    I.G.V.Ωf (I.G.secX b) (I.liftMap Pf k b u) = 0 := by
  simp only [liftMap, harmLin, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [I.secX_eq hb hγ, I.G.ρ_symp, VModel.Ωf_apply, harmVec, VModel.absP_vec,
    (I.G.bframe_perp _ _).1]

/-- `Ω(x_b, F_k) = 0` -/
theorem omega_secX_absMap (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0) (u : Fin k → ℝ) :
    I.G.V.Ωf (I.G.secX b) (I.absMap Pf k b u) = 0 := by
  simp only [absMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Matrix.mulVecLin_apply]
  rw [I.secX_eq hb hγ, I.G.ρ_symp, VModel.Ωf_apply, VModel.absP_incl,
    (I.G.bframe_perp _ _).1]

/-- `coefMap` vanishes on `K` -/
theorem coefMap_of_mem_K (b : I.G.Cmp) {v : Fin I.G.V.dV → ℝ} (hv : v ∈ I.G.V.K) :
    I.coefMap b v = 0 := by
  have h1 : (I.G.ρ (I.cmpDeck b)).symm v = v := by
    rw [LinearEquiv.symm_apply_eq]
    exact (I.G.ρ_K _ v hv).symm
  have h2 : I.G.V.absP v = 0 := hv
  simp only [coefMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, h1,
    h2, map_zero]

/-- `Ω(x, s) = 0` for `s ∈ K` -/
theorem omega_mem_K (v : Fin I.G.V.dV → ℝ) {s : Fin I.G.V.dV → ℝ} (hs : s ∈ I.G.V.K) :
    I.G.V.Ωf v s = 0 := by
  have h2 : I.G.V.absP s = 0 := hs
  rw [VModel.Ωf_apply, h2, Matrix.mulVec_zero, dotProduct_zero]

/-- **Independence of `Ê_ℓ` from `span(y, K)`**: at a complete component whose base point is the
deck translate of its fundamental-domain point, if `Ê_ℓ u = c y + s` with `s ∈ K` and the frame
`P_ℓ` is injective, then `u = 0` and `c = 0`. -/
theorem liftMap_indep (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (ℓ : ℕ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0)
    (hP : Function.Injective (Pf ℓ (I.basePt b)).mulVec) {u : Fin ℓ → ℝ} {c : ℝ}
    {s : Fin I.G.V.dV → ℝ} (hs : s ∈ I.G.V.K) (h : I.liftMap Pf ℓ b u = c • I.G.secY b + s) :
    u = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    have h1 := I.omega_secX_liftMap Pf ℓ hb hγ u
    rw [h, map_add, map_smul, (I.G.sec_spec hb).2.1, I.omega_mem_K _ hs, smul_eq_mul,
      mul_one, add_zero] at h1
    exact h1
  rw [hc, zero_smul, zero_add] at h
  have h2 := I.coefMap_liftMap Pf ℓ b u
  rw [h, I.coefMap_of_mem_K b hs] at h2
  exact ⟨hP (by rw [← h2, Matrix.mulVec_zero]), hc⟩

/-- `dim span(y, S) = 1 + dim S` in `V` (`y ∉ K`) -/
theorem finrank_span_secY_sup {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    {S : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hS : S ≤ I.G.V.K) :
    Module.finrank ℝ (Submodule.span ℝ {I.G.secY b} ⊔ S : Submodule ℝ _) =
      1 + Module.finrank ℝ S := by
  have hinf : Submodule.span ℝ {I.G.secY b} ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv1
    have h2 : I.G.V.absP (c • I.G.secY b) = 0 := hS hv2
    rw [map_smul] at h2
    rw [(smul_eq_zero.1 h2).resolve_right (PlaqueLabel.absP_secY_ne I.G hb), zero_smul]
    exact Submodule.zero_mem _
  have hy : I.G.secY b ≠ 0 := fun h => PlaqueLabel.absP_secY_ne I.G hb (by rw [h, map_zero])
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {I.G.secY b}) S
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hy] at hd
  exact hd

/-- **`dim W_ℓ^+ = 1 + s + ℓ`** (tex 2466–2469: `W = span(y, Ê_ℓ, S)`): at a complete component
whose base point is the deck translate of its fundamental-domain point and carries nested
full-rank frames up to `n ≥ ℓ`, for a label with `dim S(η) = s`, the positive stage subspace
(section coordinates) has dimension `1 + s + ℓ`.  Linear algebra: `ι_b` is injective, `y ∉ K`,
and `Ê_ℓ` meets `span(y, K)` only in `0` (`liftMap_indep`: `Ω(x_b, Ê_ℓ) = 0`, `Ω(x_b, y) = 1`,
and the coefficients of `Ê_ℓ` in the frame of `B` are those of the injective frame `P_ℓ`). -/
theorem finrank_stageWpos (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    {n : ℕ} {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0) (h : I.NestedAt Pf n (I.basePt b))
    (η : Measure (unitAreaLocus A)) {s : ℕ} (hs : Module.finrank ℝ (I.relStab η) = s)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    Module.finrank ℝ (I.stageWpos (I.stageEpos Pf) ℓ η b) = 1 + s + ℓ := by
  have hι := (I.G.sec_spec hb).1
  have e := (Submodule.equivMapOfInjective (I.G.secι b) hι
    (I.stageWpos (I.stageEpos Pf) ℓ η b)).finrank_eq
  rw [e, I.stageWpos_map_secι Pf hb hγ h η hℓ]
  have hP := h.1 ℓ hℓ
  set Y : Submodule ℝ (Fin I.G.V.dV → ℝ) := Submodule.span ℝ {I.G.secY b} ⊔ I.relStab η
  have hY : Module.finrank ℝ Y = 1 + s := by
    rw [I.finrank_span_secY_sup hb (I.relStab_le_K η), hs]
  have hinj : Function.Injective (I.liftMap Pf ℓ b) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    have hu' : I.liftMap Pf ℓ b u = (0 : ℝ) • I.G.secY b + 0 := by
      rw [LinearMap.mem_ker.1 hu, zero_smul, add_zero]
    rw [(I.liftMap_indep Pf ℓ hb hγ hP I.G.V.K.zero_mem hu').1]
    exact Submodule.zero_mem _
  have hR : Module.finrank ℝ (LinearMap.range (I.liftMap Pf ℓ b)) = ℓ := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hinf : Y ⊓ LinearMap.range (I.liftMap Pf ℓ b) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, ⟨u, rfl⟩⟩
    obtain ⟨w, hw, t, ht, hwt⟩ := Submodule.mem_sup.1 hv1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hu := (I.liftMap_indep Pf ℓ hb hγ hP (I.relStab_le_K η ht) hwt.symm).1
    rw [hu, map_zero]
    exact Submodule.zero_mem _
  have hd := Submodule.finrank_sup_add_finrank_inf_eq Y (LinearMap.range (I.liftMap Pf ℓ b))
  rw [hinf, finrank_bot, add_zero, hY, hR] at hd
  exact hd

/-- **`dim W_ℓ^+ = 1 + s + ℓ` for the generic stages** (`gWpos`, read at the reading point of the
component): at a complete component whose reading point is a good base point (`BaseGood`), for a
label with `dim S(η) = s` and `ℓ ≤ n = dim B / 2`. -/
theorem finrank_gWpos (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hg : I.BaseGood FI Fl ((I.genI (I.RdGood FI Fl Gd)).basePt b))
    (η : Measure (unitAreaLocus A)) {s : ℕ} (hs : Module.finrank ℝ (I.relStab η) = s)
    {ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) :
    Module.finrank ℝ (I.gWpos FI Fl Gd ℓ η b) = 1 + s + ℓ := by
  set I' := I.genI (I.RdGood FI Fl Gd) with hI'
  have hγ := I'.cmpDeck_spec hg.1
  have h := I'.finrank_stageWpos (I.canonFrames FI Fl) hb hγ hg.2.1 η hs hℓ
  rw [I.genI_stageWpos] at h
  exact h

/-- **The `Ω`-orthogonal of a subspace meeting `K` only in `0` has codimension its dimension.**
If `L : ℝ^m → V` is such that `π ∘ L` is injective, the map `v ↦ (Ω(v, L e_j))_j` is onto `ℝ^m`
(`Ω` is the pullback of the symplectic form of `V/K`), so its kernel
`{v : Ω(v, L e) = 0 ∀ e}` has dimension `dim V - m`. -/
theorem exists_omega_test {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ))
    (hL : Function.Injective (I.G.V.absP ∘ₗ L)) :
    ∃ T : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      (∀ v, T v = 0 ↔ ∀ e, I.G.V.Ωf v (L e) = 0) ∧
        Module.finrank ℝ (LinearMap.ker T) = I.G.V.dV - m := by
  set Am := LinearMap.toMatrix' (I.G.V.absP ∘ₗ L) with hAm
  have hA : ∀ e, Am *ᵥ e = I.G.V.absP (L e) := fun e => by
    rw [hAm, LinearMap.toMatrix'_mulVec]
    rfl
  set M := I.G.V.J * Am with hM
  have hJinj : Function.Injective I.G.V.J.mulVec := fun u v h => by
    have := congrArg (fun w => I.G.V.J.transpose *ᵥ w) h
    simpa [Matrix.mulVec_mulVec, I.G.V.J_orth] using this
  have hMinj : Function.Injective M.mulVec := fun u v h => by
    rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hA] at h
    exact hL (hJinj h)
  set T : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin m → ℝ) := M.transpose.mulVecLin ∘ₗ I.G.V.absP with hT
  have hdot : ∀ v e, T v ⬝ᵥ e = I.G.V.Ωf v (L e) := fun v e => by
    rw [hT, LinearMap.comp_apply, Matrix.mulVecLin_apply, dotProduct_comm,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, hM,
      ← Matrix.mulVec_mulVec, hA, VModel.Ωf_apply]
  have hsurj : Function.Surjective T := fun t => by
    obtain ⟨a, ha⟩ := AssemblyLin.transpose_mulVec_surjective M hMinj t
    exact ⟨I.G.V.vec a 0, by rw [hT, LinearMap.comp_apply, VModel.absP_vec,
      Matrix.mulVecLin_apply, ha]⟩
  refine ⟨T, fun v => ⟨fun h e => by rw [← hdot, h, zero_dotProduct], fun h => ?_⟩, ?_⟩
  · refine dotProduct_self_eq_zero.1 ?_
    rw [hdot]
    exact h _
  · have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega

/-- the frame `(f_1, …, f_k, y)`: `w ↦ F_k (w_1, …, w_k) + w_{k+1} y` -/
noncomputable def negFrame (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) (b : I.G.Cmp) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) :=
  I.absMap Pf k b ∘ₗ LinearMap.funLeft ℝ ℝ Fin.castSucc +
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) (Fin.last k)).smulRight
      (I.G.secY b)

lemma negFrame_apply (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) (b : I.G.Cmp) (w : Fin (k + 1) → ℝ) :
    I.negFrame Pf k b w = I.absMap Pf k b (fun i => w (Fin.castSucc i)) +
      w (Fin.last k) • I.G.secY b := rfl

/-- **`π⁻¹F_k` and `y` are independent modulo `K`**: `π ∘ (f_1, …, f_k, y)` is injective
(`Ω(x_b, F_k) = 0`, `Ω(x_b, y) = 1`, coefficients of `F_k` in the frame of `B` = the injective
frame `P_k`). -/
theorem negFrame_absP_injective
    (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0)
    (hP : Function.Injective (Pf k (I.basePt b)).mulVec) :
    Function.Injective (I.G.V.absP ∘ₗ I.negFrame Pf k b) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro w hw
  have hK : I.negFrame Pf k b w ∈ I.G.V.K := hw
  have hlast : w (Fin.last k) = 0 := by
    have h1 := I.omega_mem_K (I.G.secX b) hK
    rw [negFrame_apply, map_add, map_smul, I.omega_secX_absMap Pf k hb hγ,
      (I.G.sec_spec hb).2.1, smul_eq_mul, mul_one, zero_add] at h1
    exact h1
  rw [negFrame_apply, hlast, zero_smul, add_zero] at hK
  have h2 := I.coefMap_absMap Pf k b (fun i => w (Fin.castSucc i))
  rw [I.coefMap_of_mem_K b hK] at h2
  have hu : (fun i => w (Fin.castSucc i)) = 0 := hP (by rw [← h2, Matrix.mulVec_zero])
  show w = 0
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hlast
  · exact congrFun hu j

/-- **`dim(π⁻¹F_k^⊥ ∩ y^⊥) = dim V - 1 - k`** in section coordinates: at a complete component
whose base point is the deck translate of its fundamental-domain point, with an injective frame
`P_k`, the negative stage space `ι_b⁻¹(π⁻¹F_k^⊥)` has dimension `dim V - (k + 1)`. -/
theorem finrank_comap_omegaPerp
    (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hγ : I.cmpDeck b • I.G.sec (I.basePt b) = I.G.Φ b 0)
    (hP : Function.Injective (Pf k (I.basePt b)).mulVec) :
    Module.finrank ℝ ((I.omegaPerp (LinearMap.range (I.absMap Pf k b))).comap (I.G.secι b)) =
      I.G.V.dV - (k + 1) := by
  obtain ⟨hι, hxy, hιy, -⟩ := I.G.sec_spec hb
  obtain ⟨T, hT, hdim⟩ := I.exists_omega_test (I.negFrame Pf k b)
    (I.negFrame_absP_injective Pf k hb hγ hP)
  set U := I.omegaPerp (LinearMap.range (I.absMap Pf k b))
  have e := (Submodule.equivMapOfInjective (I.G.secι b) hι (U.comap (I.G.secι b))).finrank_eq
  rw [e, Submodule.map_comap_eq, I.G.range_ι_eq hι hxy hιy, ← hdim]
  have hU : U ⊓ LinearMap.ker (I.G.V.Ωf.flip (I.G.secY b)) = LinearMap.ker T := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.flip_apply, hT, negFrame_apply,
      map_add, map_smul, smul_eq_mul]
    constructor
    · rintro ⟨hv1, hv2⟩ w
      rw [hv1 _ ⟨_, rfl⟩, hv2, mul_zero, add_zero]
    · intro h
      have hy : I.G.V.Ωf v (I.G.secY b) = 0 := by
        have := h (Pi.single (Fin.last k) 1)
        have h0 : (fun i : Fin k => (Pi.single (Fin.last k) (1 : ℝ) : Fin (k + 1) → ℝ)
            (Fin.castSucc i)) = 0 := funext fun i => by simp [Fin.castSucc_ne_last]
        have hz : I.absMap Pf k b (fun _ => 0) = 0 := map_zero _
        simpa [h0, hz] using this
      refine ⟨?_, hy⟩
      rintro _ ⟨u, rfl⟩
      have := h (Fin.snoc u 0)
      simpa [Fin.snoc_castSucc, hy] using this
  rw [inf_comm, hU]

/-- **`dim W_k^- = dim V - 1 - k` for the generic negative stages** (`gWneg`, tex 2492–2499):
at a complete component whose reading point is a good base point, for `k ≤ n = dim B / 2` and
every label. -/
theorem finrank_gWneg (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hg : I.BaseGood FI Fl ((I.genI (I.RdGood FI Fl Gd)).basePt b))
    (η : Measure (unitAreaLocus A)) {k : ℕ} (hk : k ≤ (I.G.V.N - 2) / 2) :
    Module.finrank ℝ (I.gWneg FI Fl Gd k η b) = I.G.V.dV - (k + 1) := by
  set I' := I.genI (I.RdGood FI Fl Gd) with hI'
  have hγ := I'.cmpDeck_spec hg.1
  rw [(I.gStages_eq_spans FI Fl Gd hb hg η).2 k hk]
  have h := I'.finrank_comap_omegaPerp (I.canonFrames FI Fl) k hb hγ (hg.2.1.1 k hk)
  rw [Cover.shift_secι] at h
  exact h

end StratumInputs

end Thm18

end RationalBilliards
