/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec07_Lemma711
import RationalBilliards.Statements.Sec08_Lemma83
import RationalBilliards.Sec08_Matching.FlatLineData
import RationalBilliards.Sec08_Matching.FlagPlanesFromLabels

/-!
# The factor `b_j` of (5.8) is the quotient norm of a unit representative

* `qnorm_read`: the quotient length `Dq` of the cocycle in the Hodge frames is the Hodge quotient
  norm `qnorm` of a flat vector modulo a flat plane;
* `bT_mul_qnorm`: `b_j ‖f‖_q = ‖f‖_p` for `f` in `F` and `q = a_{-j} p`, the norms being those of
  `F/G`: `b_j = ‖T : F_j/G_j → F_Y/G_Y‖` (tex 1946–1957);
* `annPl`, `annPl_deck`, `flatPlaneAt_pos`, `flatPlaneAt_neg`: the planes `F_{2n-ℓ}`, `F_k` of the
  canonical flag are the annihilators of `π span(x, W)`, at every marked lift.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10
open Thm18.StratumInputs Thm18.Top34 FlatGr Cor59Alg MixedCase Sat8Depth Sat13Disc

section Factor

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {FI : FlatInputs I.G}

variable (I FI) in
/-- (D) the flat vector at the marked point `p` with the coordinates `b` in the Hodge frame of `B`
at the section point of the flat bundle -/
noncomputable def readB (p : I.G.Mt) (b : Fin (I.G.V.N - 2) → ℝ) : Fin I.G.V.N → ℝ :=
  I.G.ρabs (dkB FI p)⁻¹ *ᵥ (I.G.bframe (secB FI (toBase FI p)) *ᵥ b)

lemma readB_add (p : I.G.Mt) (b b' : Fin (I.G.V.N - 2) → ℝ) :
    readB I FI p (b + b') = readB I FI p b + readB I FI p b' := by
  simp only [readB, mulVec_add]

lemma readB_smul (p : I.G.Mt) (c : ℝ) (b : Fin (I.G.V.N - 2) → ℝ) :
    readB I FI p (c • b) = c • readB I FI p b := by
  simp only [readB, mulVec_smul]

/-- the Hodge norm of a flat vector after the time `h` is the euclidean norm of its image under the
cocycle in the Hodge frames -/
lemma hodge_readB (p : I.G.Mt) (h : SL(2, ℝ)) (b : Fin (I.G.V.N - 2) → ℝ) :
    Real.sqrt (readB I FI p b ⬝ᵥ (I.G.hodgeG (h • p) *ᵥ readB I FI p b)) =
      eucl (cocB FI h (toBase FI p) *ᵥ b) := by
  set ω := toBase FI p with hω
  set γ := dkB FI p with hγ
  have hq : γ • p = secB FI ω := dkB_spec FI p
  have e1 : (γ⁻¹ * deckB FI h ω) • secB FI (h • ω) = h • p := by
    rw [mul_smul, deckB_spec, ← hq, ← I.G.deck_comm, inv_smul_smul]
  have e2 : readB I FI p b = I.G.ρabs (γ⁻¹ * deckB FI h ω) *ᵥ
      (I.G.bframe (secB FI (h • ω)) *ᵥ (cocB FI h ω *ᵥ b)) := by
    have e3 : I.G.ρabs (deckB FI h ω) * I.G.ρabs (deckB FI h ω)⁻¹ = 1 := by
      rw [← I.G.ρabs_mul, mul_inv_cancel, I.G.ρabs_one]
    rw [mulVec_mulVec (M := I.G.bframe _), bframe_mul_cocB, readB, I.G.ρabs_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec (M := I.G.ρabs (deckB FI h ω)), e3, one_mulVec]
  set c := cocB FI h ω *ᵥ b
  have hd := I.G.hodgeG_deck (γ⁻¹ * deckB FI h ω) (secB FI (h • ω))
  rw [e1] at hd
  have key : ∀ (M H : Matrix (Fin I.G.V.N) (Fin I.G.V.N) ℝ) (v : Fin I.G.V.N → ℝ),
      (M *ᵥ v) ⬝ᵥ (H *ᵥ (M *ᵥ v)) = v ⬝ᵥ ((M.transpose * H * M) *ᵥ v) := fun M H v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  have key2 : ∀ (F : Matrix (Fin I.G.V.N) (Fin (I.G.V.N - 2)) ℝ) (H : Matrix _ _ ℝ),
      F.transpose * H * F = 1 → (F *ᵥ c) ⬝ᵥ (H *ᵥ (F *ᵥ c)) = c ⬝ᵥ c := fun F H hF => by
    have e4 : (F *ᵥ c) ⬝ᵥ (H *ᵥ (F *ᵥ c)) = c ⬝ᵥ ((F.transpose * H * F) *ᵥ c) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c, vecMul_transpose]
    rw [e4, hF, one_mulVec]
  rw [e2, key, ← hd, key2 _ _ (I.G.bframe_orth _)]
  rfl

/-- every vector of a flat plane of `B` is read in the frame of the plane -/
lemma exists_readB {k : ℕ} {z : bSub FI k} {p : I.G.Mt} {U : Submodule ℝ (Fin I.G.V.N → ℝ)}
    (h : FlatPlaneAt FI z.1 p U) {u : Fin I.G.V.N → ℝ} (hu : u ∈ U) :
    ∃ c, u = readB I FI p (frS FI k z.1 *ᵥ c) := by
  have hin : I.G.inB p u := by
    obtain ⟨Q, hQ, hUQ⟩ := id h
    have hB : I.G.planeInB (p, Q) := (mem_bSub_mk FI k (p, Q)).1 (by rw [hQ]; exact z.2)
    rw [hUQ] at hu
    obtain ⟨v, rfl⟩ := hu
    exact hB v
  have h1 : I.G.inB (secB FI (toBase FI p)) (I.G.ρabs (dkB FI p) *ᵥ u) := by
    have h2 : (dkB FI p)⁻¹ • secB FI (toBase FI p) = p := by
      rw [← dkB_spec FI p, inv_smul_smul]
    have h3 := I.G.inB_deck (γ := (dkB FI p)⁻¹) (p := secB FI (toBase FI p)) (v := u)
      (by rw [h2]; exact hin)
    rwa [← I.G.ρabs_inv, inv_inv] at h3
  have hρ : I.G.ρabs (dkB FI p)⁻¹ * I.G.ρabs (dkB FI p) = 1 := by
    rw [← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one]
  obtain ⟨b, hb⟩ : ∃ b, u = readB I FI p b := by
    have h2 := I.G.bframe_proj h1
    exact ⟨_, by rw [readB, h2, mulVec_mulVec, hρ, one_mulVec]⟩
  obtain ⟨c, hc⟩ := (h.mem_iff b).1 (by rw [hb] at hu; exact hu)
  exact ⟨c, by rw [hb, hc]⟩

/-- **the quotient length of the cocycle is the Hodge quotient norm** (tex 1942–1960): for a flat
plane `U` at `p` with the frame `P`, `Dq_n(b) = ‖u + U‖` at `a_{-n} p`, `u` the vector read by `b`
-/
theorem qnorm_read {k : ℕ} {z : bSub FI k} {p : I.G.Mt} {U : Submodule ℝ (Fin I.G.V.N → ℝ)}
    (h : FlatPlaneAt FI z.1 p U) (b : Fin (I.G.V.N - 2) → ℝ) (n : ℕ) :
    qnorm I (SL2.aSL (-(n : ℝ)) • p) U (readB I FI p b) =
      Dq (fun n => Abw FI n (toBase FI p)) (frS FI k z.1) b n := by
  have hpos := gramDet_Abw_pos FI n (toBase FI p) z
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨readB I FI p (frS FI k z.1 *ᵥ (-(kap (fun n => Abw FI n (toBase FI p))
      (frS FI k z.1) b n))), (h.mem_iff _).2 ⟨_, rfl⟩, ?_⟩
    show Real.sqrt _ = _
    rw [← readB_add, hodge_readB, mulVec_neg, ← sub_eq_add_neg]
    exact congrArg eucl (mulVec_sub_kap (fun n => Abw FI n (toBase FI p)) _ b n)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨c, rfl⟩ := exists_readB h hu
    show _ ≤ Real.sqrt _
    rw [← readB_add, hodge_readB]
    have h1 := Dq_le (fun n => Abw FI n (toBase FI p)) (frS FI k z.1) b hpos (-c)
    rwa [mulVec_neg, sub_neg_eq_add] at h1

variable {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

/-- **`b_j` is the norm of the transport `F_j/G_j → F_Y/G_Y`** (tex 1946–1957): for every `f ∈ F`,
`b_j ‖f‖_q = ‖f‖_p`, the Hodge quotient norms modulo `G` at a marked lift `p` of `Y` and at `q =
a_{-j} p`; `f` itself is the transported vector, since flat transport is the identity in the marked
coordinates -/
theorem bT_mul_qnorm {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {Y : unitAreaLocus A} (hY : Y ∈ I.G.good)
    {p : I.G.Mt} (hp : I.G.pr p = Y)
    (hnest : ∃ c, frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI Y)).1 =
      frS FI (r + 1) (Fl (r + 1) hr1 (τB FI Y)).1 * c)
    {G F : Submodule ℝ (Fin I.G.V.N → ℝ)}
    (hG : FlatPlaneAt FI (Fl r (Nat.le_of_succ_le hr1) (τB FI Y)).1 p G)
    (hF : FlatPlaneAt FI (Fl (r + 1) hr1 (τB FI Y)).1 p F) (j : ℕ) {f : Fin I.G.V.N → ℝ}
    (hf : f ∈ F) :
    Sat15Com.bT I FI Fl hr1 j Y * qnorm I (SL2.aSL (-(j : ℝ)) • p) G f = qnorm I p G f := by
  have hbase : toBase FI p = τB FI Y := by
    obtain ⟨γ, hγ⟩ := I.G.fiber (I.G.sec Y) p (by rw [I.G.pr_sec Y hY.2, hp])
      (by rw [I.G.pr_sec Y hY.2]; exact hY.1)
    rw [← hγ, toBase_deck]; rfl
  set P := frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI Y)).1 with hP
  set P' := frS FI (r + 1) (Fl (r + 1) hr1 (τB FI Y)).1 with hP'
  set w := I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y) with hw
  have hP0 : 0 < gramDet P := frS_pos FI r _
  have hPw : P.transpose *ᵥ w = 0 := termRep_orth hP0 _
  obtain ⟨c₀, hc₀⟩ := hnest
  obtain ⟨E, hE, hwE⟩ := termRep_frame hP0 (frS_pos FI (r + 1) (Fl (r + 1) hr1 (τB FI Y))) hc₀
  -- the norm of the representative at the two ends
  have h0 : qnorm I p G (readB I FI p w) = eucl w := by
    have h1 := qnorm_read hG w 0
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul] at h1
    rw [h1, Dq, resT, Abw_zero, one_mulVec, Matrix.one_mul]
    have h2 : res P w = w := by rw [res, coef, hPw, mulVec_zero, mulVec_zero, sub_zero]
    exact congrArg eucl h2
  have hj : qnorm I (SL2.aSL (-(j : ℝ)) • p) G (readB I FI p w) =
      DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr1) ω).1)
        (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j (τB FI Y) := by
    rw [qnorm_read hG w j, hbase]; rfl
  have hpos : 0 < DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr1) ω).1)
        (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j (τB FI Y) :=
    (log_eucl_res_eq (A := Abw FI j (τB FI Y)) hE hwE (gramDet_Abw_pos FI j _ _)
      (gramDet_Abw_pos FI j _ _)).1
  -- a vector of `F` is a multiple of the representative modulo `G`
  obtain ⟨a, u, hu, hfa⟩ : ∃ a : ℝ, ∃ u ∈ G, f = a • readB I FI p w + u := by
    obtain ⟨c, hc⟩ := exists_readB hF hf
    have h1 : P' *ᵥ c = snocCol P w *ᵥ (E⁻¹ *ᵥ c) := by
      rw [hw, StratumInputs.wCan, hwE, mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hE, Matrix.mul_one]
    rw [CD2.snocCol_mulVec] at h1
    refine ⟨(E⁻¹ *ᵥ c) (Fin.last r), readB I FI p (P *ᵥ fun k => (E⁻¹ *ᵥ c) k.castSucc),
      (hG.mem_iff _).2 ⟨_, rfl⟩, ?_⟩
    rw [hc, h1, readB_add, readB_smul, add_comm]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hfa, zero_smul, zero_add, qnorm_eq_zero _ G hu, qnorm_eq_zero _ G hu, mul_zero]
  · rw [hfa, qnorm_smul_add _ G _ ha hu, qnorm_smul_add _ G _ ha hu, h0, hj, Sat15Com.bT]
    rw [← hw]
    field_simp

/-! ### The planes of the stages as annihilators -/

variable (I) in
/-- (D) the annihilator `(πU)^⊥` of the absolute part of a plane `U` of row vectors, in the flat
absolute coordinates: `F = P^⊥`, `P = πD` (7.2) -/
def annPl (U : Submodule ℝ (Fin I.G.V.dV → ℝ)) : Submodule ℝ (Fin I.G.V.N → ℝ) :=
  annJ I (U.map I.G.V.absP)

lemma mem_annPl {U : Submodule ℝ (Fin I.G.V.dV → ℝ)} {u : Fin I.G.V.N → ℝ} :
    u ∈ annPl I U ↔ ∀ w ∈ U, pairA I w u = 0 := by
  rw [annPl, mem_annJ]
  exact ⟨fun h w hw => h _ ⟨w, hw, rfl⟩, by rintro h _ ⟨w, hw, rfl⟩; exact h w hw⟩

lemma mem_annPl_span {x : Fin I.G.V.dV → ℝ} {W : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    {u : Fin I.G.V.N → ℝ} : u ∈ annPl I (Submodule.span ℝ {x} ⊔ W) ↔
      pairA I x u = 0 ∧ ∀ w ∈ W, pairA I w u = 0 := by
  rw [mem_annPl]
  refine ⟨fun h => ⟨h x (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
    fun w hw => h w (Submodule.mem_sup_right hw)⟩, fun h w hw => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [pairA_add_left, pairA_smul_left, h.1, h.2 b hb, mul_zero, add_zero]

/-- the pairing is invariant under the deck group -/
lemma pairA_deck (γ : I.G.Γ) (w : Fin I.G.V.dV → ℝ) (u : Fin I.G.V.N → ℝ) :
    pairA I (I.G.ρ γ w) (I.G.ρabs γ *ᵥ u) = pairA I w u := by
  have h := I.G.ρabs_symp γ
  rw [pairA, I.G.absP_ρ, pairA]
  conv_rhs => rw [← h]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (I.G.V.absP w), vecMul_transpose]

/-- the annihilators are deck equivariant -/
lemma annPl_deck (γ : I.G.Γ) (U : Submodule ℝ (Fin I.G.V.dV → ℝ)) :
    annPl I (U.map (I.G.ρ γ).toLinearMap) = (annPl I U).map (I.G.ρabs γ).mulVecLin := by
  have hρ : I.G.ρabs γ * I.G.ρabs γ⁻¹ = 1 := by
    rw [← I.G.ρabs_mul, mul_inv_cancel, I.G.ρabs_one]
  ext u
  constructor
  · intro hu
    refine ⟨I.G.ρabs γ⁻¹ *ᵥ u, mem_annPl.2 fun w hw => ?_, ?_⟩
    · have h1 := mem_annPl.1 hu _ ⟨w, hw, rfl⟩
      rw [← pairA_deck γ, mulVec_mulVec, hρ, one_mulVec]
      exact h1
    · rw [mulVecLin_apply, mulVec_mulVec, hρ, one_mulVec]
  · rintro ⟨v, hv, rfl⟩
    refine mem_annPl.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (pairA_deck γ w v).trans (mem_annPl.1 hv w hw)

lemma omegaPerp_deck (γ : I.G.Γ) (U : Submodule ℝ (Fin I.G.V.dV → ℝ)) :
    I.omegaPerp (U.map (I.G.ρ γ).toLinearMap) = (I.omegaPerp U).map (I.G.ρ γ).toLinearMap := by
  ext v
  constructor
  · intro hv
    refine ⟨(I.G.ρ γ).symm v, fun f hf => ?_, LinearEquiv.apply_symm_apply _ v⟩
    have h1 := hv _ ⟨f, hf, rfl⟩
    rw [← I.G.ρ_symp γ, LinearEquiv.apply_symm_apply]
    exact h1
  · rintro ⟨w, hw, rfl⟩ _ ⟨f, hf, rfl⟩
    exact (I.G.ρ_symp γ w f).trans (hw f hf)

lemma range_relPl_deck (i : ℕ) (γ : I.G.Γ) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) :
    LinearMap.range (I.relPl FI Fl i (γ • p)).mulVecLin =
      (LinearMap.range (I.relPl FI Fl i p).mulVecLin).map (I.G.ρ γ).toLinearMap := by
  ext v
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, (relPl_deck FI Fl i γ hp c).symm⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, relPl_deck FI Fl i γ hp c⟩

/-- the plane of an equivariant family at every lift from the plane at the section point -/
lemma flatPlaneAt_of_sec {Y : unitAreaLocus A} (hY : Y ∈ I.G.good) {p : I.G.Mt}
    (hp : I.G.pr p = Y) {D : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hD : ∀ γ : I.G.Γ, D (γ • I.G.sec Y) = (D (I.G.sec Y)).map (I.G.ρ γ).toLinearMap) {k : ℕ}
    {z : FlatBundle FI k} (h : FlatPlaneAt FI z (I.G.sec Y) (annPl I (D (I.G.sec Y)))) :
    FlatPlaneAt FI z p (annPl I (D p)) := by
  obtain ⟨γ, rfl⟩ := I.G.fiber (I.G.sec Y) p (by rw [I.G.pr_sec Y hY.2, hp])
    (by rw [I.G.pr_sec Y hY.2]; exact hY.1)
  rw [hD, annPl_deck]
  exact h.deck γ

/-- **the planes of the positive stages** (tex 2459–2465): the annihilator of `π span(x, y, Ê_i, S)`
is the plane `F_{2n-i}` of the canonical flag, at every marked lift -/
theorem flatPlaneAt_pos (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω) {Y : unitAreaLocus A}
    (hY : Y ∈ I.G.good) (hperp : ∀ k hk, PerpAt I FI Fl k hk Y) {p : I.G.Mt} (hp : I.G.pr p = Y)
    (η : Measure (unitAreaLocus A)) {i k : ℕ} (hik : k + i = I.G.V.N - 2) :
    FlatPlaneAt FI (Fl k (by omega) (τB FI Y)).1 p (absF I FI Fl η i p) := by
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec Y hY.2
  have e : ∀ q, absF I FI Fl η i q = annPl I (Submodule.span ℝ {(I.G.dev q).1} ⊔
      (I.relStab η ⊔ LinearMap.range (I.relPl FI Fl i q).mulVecLin)) := fun q => by
    ext u
    rw [mem_annPl_span]
    rfl
  obtain rfl : k = I.G.V.N - 2 - i := by omega
  rw [e]
  refine flatPlaneAt_of_sec hY hp (D := fun q => Submodule.span ℝ {(I.G.dev q).1} ⊔
    (I.relStab η ⊔ LinearMap.range (I.relPl FI Fl i q).mulVecLin)) (fun γ => ?_) ?_
  · have hK : (I.relStab η).map (I.G.ρ γ).toLinearMap = I.relStab η := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        have h1 : (I.G.ρ γ).toLinearMap w = w := I.G.ρ_K γ w (I.relStab_le_K η hw)
        rw [h1]; exact hw
      · exact fun hv => ⟨v, hv, I.G.ρ_K γ v (I.relStab_le_K η hv)⟩
    show Submodule.span ℝ {(I.G.dev (γ • I.G.sec Y)).1} ⊔ _ = _
    rw [Submodule.map_sup, Submodule.map_sup, hK, Submodule.map_span, image_singleton,
      range_relPl_deck i γ (by rw [hprY]; exact hY), I.G.dev_deck]
    rfl
  · have h1 := annJ_pos (FI := FI) (Fl := Fl) (i := i) (by omega) hY hY.2 hperp
      (I.relStab_le_K η)
    show FlatPlaneAt FI _ _ (annJ I _)
    rw [h1]
    exact flatPlaneAt_UB I FI Fl hπ _ Y

variable (I FI Fl) in
/-- (D) **the plane `F_k` of a negative stage** (tex 2492–2499) in the flat absolute coordinates at
the marked point `p`: the annihilator of `πD`, `D = span(x, W)`, `W = π⁻¹F_k^⊥ ∩ y^⊥ = (ℝy +
Ê_k)^{⊥_Ω}`.  The plane `G = F_{k-1}` of the stage `k` is the plane of the stage `k - 1`. -/
noncomputable def absFn (k : ℕ) (p : I.G.Mt) : Submodule ℝ (Fin I.G.V.N → ℝ) :=
  annPl I (Submodule.span ℝ {(I.G.dev p).1} ⊔
    I.omegaPerp (LinearMap.range (I.relPl FI Fl k p).mulVecLin))

/-- **the planes of the negative stages**: `absFn k` is the plane `F_k` of the canonical flag, at
every marked lift -/
theorem flatPlaneAt_neg (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω) {Y : unitAreaLocus A}
    (hY : Y ∈ I.G.good) (hperp : ∀ k hk, PerpAt I FI Fl k hk Y) {p : I.G.Mt} (hp : I.G.pr p = Y)
    {k : ℕ} (hk : k ≤ I.G.V.N - 2) :
    FlatPlaneAt FI (Fl k hk (τB FI Y)).1 p (absFn I FI Fl k p) := by
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec Y hY.2
  refine flatPlaneAt_of_sec hY hp (D := fun q => Submodule.span ℝ {(I.G.dev q).1} ⊔
    I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin)) (fun γ => ?_) ?_
  · show Submodule.span ℝ {(I.G.dev (γ • I.G.sec Y)).1} ⊔ _ = _
    rw [Submodule.map_sup, ← omegaPerp_deck, Submodule.map_span, image_singleton,
      range_relPl_deck k γ (by rw [hprY]; exact hY), I.G.dev_deck]
    rfl
  · have h1 := annJ_neg (FI := FI) (Fl := Fl) hk hY hY.2 hperp
    show FlatPlaneAt FI _ _ (annJ I _)
    rw [h1]
    exact flatPlaneAt_UB I FI Fl hπ _ Y

end Factor

end Sat21
end RationalBilliards
