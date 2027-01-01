/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.StageDataFromProjections
import RationalBilliards.Sec08_Matching.DiscreteFirstRow

/-!
# The flat line data of a discrete stage from the flag planes on the plaque labels

Tex 1946–1956, 2894 ("the plaque datum contains the projected flag planes") and 2994–3002: with the
flag planes `G ⊂ F` read on the plaque labels, the return matrix maps `G_J` into `G_j` and carries
the representative of `F_J/G_J` to that of `F_j/G_j`, which lies in `F_j ∖ G_j`; so the quotient
line of a discrete stage has its flat data (`FlagLabelIn.toDepthData`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Depth

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
  StageTestsV4
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Planes

variable {G : Cover (g := g) (κ := κ) μ} {FI : FlatInputs G} {k : ℕ}

/-- a deck transformation moves the plane by its matrix -/
theorem FlatPlaneAt.deck {z : FlatBundle FI k} {p : G.Mt} {U : Submodule ℝ (Fin G.V.N → ℝ)}
    (h : FlatPlaneAt FI z p U) (γ : G.Γ) :
    FlatPlaneAt FI z (γ • p) (U.map (G.ρabs γ).mulVecLin) := by
  obtain ⟨Q, hQ, rfl⟩ := h
  refine ⟨γ • Q, ?_, ?_⟩
  · rw [← hQ, ← mk_smul FI k γ (p, Q)]
    rfl
  · rw [smul_gr_val, RelFlat.range_push (G.isUnit_ρabs γ) Q.2.1]

/-- the action moves the point and not the plane -/
theorem FlatPlaneAt.act {z : FlatBundle FI k} {p : G.Mt} {U : Submodule ℝ (Fin G.V.N → ℝ)}
    (h : FlatPlaneAt FI z p U) (s : SL(2, ℝ)) : FlatPlaneAt FI (s • z) (s • p) U := by
  obtain ⟨Q, hQ, rfl⟩ := h
  exact ⟨Q, by rw [← hQ]; rfl, rfl⟩

/-- **the flat transport between marked lifts** -/
theorem FlatPlaneAt.sec_smul {z : FlatBundle FI k} {x : unitAreaLocus A} (hx : x ∈ G.good)
    {U : Submodule ℝ (Fin G.V.N → ℝ)} (h : FlatPlaneAt FI z (G.sec x) U) (s : SL(2, ℝ)) :
    FlatPlaneAt FI (s • z) (G.sec (s • x)) (U.map (G.ρabs (G.deckElt s x)⁻¹).mulVecLin) := by
  have h1 := (h.act s).deck (G.deckElt s x)⁻¹
  rwa [← G.deckElt_spec s hx, inv_smul_smul] at h1

/-- a point of the bundle over `[p]` is a plane at `p` -/
theorem exists_flatPlaneAt {z : FlatBundle FI k} {p : G.Mt} (hz : piB FI k z = toBase FI p) :
    ∃ U, FlatPlaneAt FI z p U := by
  obtain ⟨⟨q, Q⟩, rfl⟩ := mk_surjective FI k z
  obtain ⟨γ, hγ⟩ := Quotient.exact (hz : mk FI 0 (q, gr0) = mk FI 0 (p, gr0))
  have h1 : γ • p = q := congrArg Prod.fst hγ
  have h2 : FlatPlaneAt FI (mk FI k (q, Q)) q _ := ⟨Q, rfl, rfl⟩
  have h3 := h2.deck γ⁻¹
  rw [← h1, inv_smul_smul] at h3
  rw [h1] at h3
  exact ⟨_, h3⟩

/-- **The plane in the Hodge frame of `B` at the section point.**  For a plane of `B` over `[p]`: a
vector `b` of `ℝ^{N-2}` has its image `Ψ_B b`, read at `p`, in the plane iff `b` is in the range of
the frame `frS`. -/
theorem FlatPlaneAt.mem_iff {z : bSub FI k} {p : G.Mt} {U : Submodule ℝ (Fin G.V.N → ℝ)}
    (h : FlatPlaneAt FI z.1 p U) (b : Fin (G.V.N - 2) → ℝ) :
    G.ρabs (dkB FI p)⁻¹ *ᵥ (G.bframe (secB FI (toBase FI p)) *ᵥ b) ∈ U ↔
      ∃ c, b = frS FI k z.1 *ᵥ c := by
  obtain ⟨Q, hQ, rfl⟩ := h
  have hB : G.planeInB (p, Q) := (mem_bSub_mk FI k (p, Q)).1 (by rw [hQ]; exact z.2)
  set C := canS FI k (p, Q) with hC
  have hB' := planeInB_canS FI k hB
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k C.1
  have hproj := G.bframe_proj_mul (q := secB FI (toBase FI p)) (Q := C.1) hB' M
  rw [← hM] at hproj
  have hfr : frS FI k z.1 = (G.bframe (secB FI (toBase FI p))).transpose *
      G.hodgeG (secB FI (toBase FI p)) * colFrame k C.1 := by
    rw [← hQ, frS_mk]; rfl
  have hbf : G.bframe (secB FI (toBase FI p)) * frS FI k z.1 = colFrame k C.1 := by
    rw [hfr]; exact hproj
  have hCr : LinearMap.range C.1.mulVecLin =
      (LinearMap.range Q.1.mulVecLin).map (G.ρabs (dkB FI p)).mulVecLin :=
    RelFlat.range_push (G.isUnit_ρabs (dkB FI p)) Q.2.1
  have hρ : G.ρabs (dkB FI p) * G.ρabs (dkB FI p)⁻¹ = 1 := by
    rw [← G.ρabs_mul, mul_inv_cancel, G.ρabs_one]
  have hρ' : G.ρabs (dkB FI p)⁻¹ * G.ρabs (dkB FI p) = 1 := by
    rw [← G.ρabs_mul, inv_mul_cancel, G.ρabs_one]
  have h1 : ∀ v : Fin G.V.N → ℝ, G.ρabs (dkB FI p)⁻¹ *ᵥ v ∈ LinearMap.range Q.1.mulVecLin ↔
      v ∈ LinearMap.range C.1.mulVecLin := fun v => by
    rw [hCr]
    constructor
    · intro hv
      refine ⟨_, hv, ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, hρ, one_mulVec]
    · rintro ⟨w, hw, rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, hρ', one_mulVec]
      exact hw
  rw [h1, ← CanonFr.range_colFrame' C.2.1 C.2.2]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h2 := congrArg (fun v => ((G.bframe (secB FI (toBase FI p))).transpose *
      G.hodgeG (secB FI (toBase FI p))) *ᵥ v) hc
    simp only [mulVecLin_apply, mulVec_mulVec] at h2
    rw [G.bframe_orth, one_mulVec, ← hfr] at h2
    exact h2.symm
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [mulVecLin_apply, mulVec_mulVec, hbf]⟩

end Planes

section Vectors

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}

/-- the terminal representative in the flat coordinates at the marked lift `sec x` -/
noncomputable def flatRep₀ (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1))
    (x : unitAreaLocus A) : Fin I.G.V.N → ℝ :=
  I.G.ρabs (dkB FI (I.G.sec x))⁻¹ *ᵥ
    (I.G.bframe (secB FI (τB FI x)) *ᵥ I.wCan FI Fg Fk (τB FI x))

variable {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}

/-- the representative lies in `F_Y` (`termRep_frame`, for nested planes) -/
theorem flatRep₀_mem {x : unitAreaLocus A} {U : Submodule ℝ (Fin I.G.V.N → ℝ)}
    (h : FlatPlaneAt FI (Fk (τB FI x)).1 (I.G.sec x) U)
    (hnest : ∃ c, frS FI r (Fg (τB FI x)).1 = frS FI (r + 1) (Fk (τB FI x)).1 * c) :
    flatRep₀ I FI Fg Fk x ∈ U := by
  obtain ⟨c, hc⟩ := hnest
  obtain ⟨E, -, hE⟩ := termRep_frame (frS_pos FI r (Fg (τB FI x)))
    (frS_pos FI (r + 1) (Fk (τB FI x))) hc
  refine (h.mem_iff _).2 ⟨E *ᵥ Pi.single (Fin.last r) 1, ?_⟩
  rw [mulVec_mulVec, ← hE]
  ext a
  simp [mulVec, dotProduct, Pi.single_apply, wCan]

/-- the representative is not in `G_Y` when it does not vanish (it is orthogonal to `G_Y`) -/
theorem flatRep₀_notMem {x : unitAreaLocus A} {U : Submodule ℝ (Fin I.G.V.N → ℝ)}
    (h : FlatPlaneAt FI (Fg (τB FI x)).1 (I.G.sec x) U)
    (hpos : 0 < eucl (I.wCan FI Fg Fk (τB FI x))) : flatRep₀ I FI Fg Fk x ∉ U := by
  intro hmem
  obtain ⟨c, hc⟩ := (h.mem_iff _).1 hmem
  have h1 : (frS FI r (Fg (τB FI x)).1).transpose *ᵥ I.wCan FI Fg Fk (τB FI x) = 0 :=
    termRep_orth (frS_pos FI r (Fg (τB FI x))) _
  have h2 : I.wCan FI Fg Fk (τB FI x) ⬝ᵥ I.wCan FI Fg Fk (τB FI x) = 0 := by
    calc I.wCan FI Fg Fk (τB FI x) ⬝ᵥ I.wCan FI Fg Fk (τB FI x)
        = I.wCan FI Fg Fk (τB FI x) ⬝ᵥ (frS FI r (Fg (τB FI x)).1 *ᵥ c) :=
          congrArg (fun v => I.wCan FI Fg Fk (τB FI x) ⬝ᵥ v) hc
      _ = 0 := by rw [dotProduct_mulVec, ← mulVec_transpose, h1, zero_dotProduct]
  rw [← eucl_sq] at h2
  exact hpos.ne' (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- the flat transport composes -/
theorem flatTr_mulVec_flatRep {J j : ℕ} {x : unitAreaLocus A} (hx : x ∈ I.G.good) :
    flatRep I FI Fg Fk j x = flatTr I.G J j x *ᵥ flatRep I FI Fg Fk J x := by
  have h1 : SL2.aSL (-(j : ℝ)) = SL2.aSL ((J : ℝ) - j) * SL2.aSL (-(J : ℝ)) := by
    rw [SL2.aSL_mul]; congr 1; ring
  have h2 : I.G.ρabs (I.G.deckElt (SL2.aSL (-(j : ℝ))) x)⁻¹ =
      flatTr I.G J j x * I.G.ρabs (I.G.deckElt (SL2.aSL (-(J : ℝ))) x)⁻¹ := by
    rw [flatTr, ← I.G.ρabs_mul, h1, I.G.deckElt_mul _ _ hx, _root_.mul_inv_rev]
  rw [flatRep, flatRep, h2, ← mulVec_mulVec]

end Vectors

section Record

/-- **Data for the norms of a discrete stage** (/(G)/(D); tex 1946–1956, 2894, 2994–3002): the flag
planes at a complete visit are functions of the plaque label.

* `H`, `hH`, `hHg` (D): the complete visits; single-branch sources (conull);
* `heqg`, `heqk` (Proposition 5.3/(5.8), the canonical flag is equivariant almost surely);
* `hnest` (Proposition 5.3, `ae_nested_stratum`): `G_Y ⊂ F_Y`;
* `Gp`, `ln` (D): the plane `G` of a label and the unit vector of `F ∩ G^⊥`;
* `hGp`, `hFp`: "projected flag data" are part of the plaque datum (Definition 8.1, tex 2518–2520,
  2894), and the flag is constant along the section in flat coordinates (Lemma 5.7);
* `hPF` (D): `P = πD = F^⊥` for the plaque plane;
* `tF`, `hCt`, `hCe` (G): the comparisons of tex 1950–1952. -/
structure FlagLabelIn (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1))
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (P : PlaqueAtlas I.G Wf p) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) where
  H : ℕ → Set (unitAreaLocus A)
  hH : ∀ j, MeasurableSet (H j)
  hHg : ∀ j, H j ⊆ I.G.good
  heqg : ∀ j, ∀ x ∈ H j, (Fg (τB FI (SL2.aSL (-(j : ℝ)) • x))).1 =
    SL2.aSL (-(j : ℝ)) • (Fg (τB FI x)).1
  heqk : ∀ j, ∀ x ∈ H j, (Fk (τB FI (SL2.aSL (-(j : ℝ)) • x))).1 =
    SL2.aSL (-(j : ℝ)) • (Fk (τB FI x)).1
  hnest : ∀ j, ∀ x ∈ H j,
    ∃ c, frS FI r (Fg (τB FI x)).1 = frS FI (r + 1) (Fk (τB FI x)).1 * c
  Gp : ℕ × P.𝒜 → Submodule ℝ (Fin I.G.V.N → ℝ)
  ln : ℕ × P.𝒜 → Fin I.G.V.N → ℝ
  hln : Measurable ln
  hGp : ∀ j, ∀ x ∈ H j, FlatPlaneAt FI (Fg (τB FI (SL2.aSL (-(j : ℝ)) • x))).1
    (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) (Gp (PlaqueAtlasT.earlyPt P j x).1)
  hFp : ∀ j, ∀ x ∈ H j, FlatPlaneAt FI (Fk (τB FI (SL2.aSL (-(j : ℝ)) • x))).1
    (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) (Gp (PlaqueAtlasT.earlyPt P j x).1 ⊔
      Submodule.span ℝ {ln (PlaqueAtlasT.earlyPt P j x).1})
  /-- (D) `P = πD = F^⊥` (eq:WDP, tex 2465; tex 1945, 2497): the plaque plane of the label
  (`labFrame`, `D = span(x, W)`) has the absolute projection `F^⊥`, for the pairing `u ↦ J u` -/
  hPF : ∀ j, ∀ x ∈ H j, ∀ u, u ∈ Gp (PlaqueAtlasT.earlyPt P j x).1 ⊔
      Submodule.span ℝ {ln (PlaqueAtlasT.earlyPt P j x).1} ↔
    ∀ c, I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j x).1 *ᵥ c) ⬝ᵥ (I.G.V.J *ᵥ u) = 0
  hlnG : ∀ j, ∀ x ∈ H j, ∀ u ∈ Gp (PlaqueAtlasT.earlyPt P j x).1,
    ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ u = 0
  hln1 : ∀ j, ∀ x ∈ H j,
    ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ ln (PlaqueAtlasT.earlyPt P j x).1 = 1
  tF : unitAreaLocus A → ℝ
  htF : Measurable tF
  Ct : ℝ
  hCt : ∀ x, |tF x - Real.log (eucl (I.wCan FI Fg Fk (τB FI x)))| ≤ Ct
  Ce : ℝ
  hCe : ∀ j, ∀ x ∈ H j, PlaqueAtlasT.earlyPt P j x ∈ Kr →
    |Real.log |ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ flatRep I FI Fg Fk j x| -
      hodLog I FI Fg Fk j x| ≤ Ce

namespace FlagLabelIn

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
  {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- the representative does not vanish -/
theorem hpos (T : FlagLabelIn I FI Fg Fk P Kr) (j : ℕ) (x : unitAreaLocus A) (hx : x ∈ T.H j) :
    0 < eucl (I.wCan FI Fg Fk (τB FI x)) ∧
      0 < DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x) := by
  obtain ⟨c, hc⟩ := T.hnest j x hx
  obtain ⟨E, hE, hwE⟩ := termRep_frame (frS_pos FI r (Fg (τB FI x)))
    (frS_pos FI (r + 1) (Fk (τB FI x))) hc
  have hD : 0 < DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x) :=
    (log_eucl_res_eq (A := Abw FI j (τB FI x)) hE hwE (gramDet_Abw_pos FI j _ (Fg (τB FI x)))
      (gramDet_Abw_pos FI j _ (Fk (τB FI x)))).1
  refine ⟨?_, hD⟩
  rcases (eucl_nonneg (I.wCan FI Fg Fk (τB FI x))).eq_or_lt with h | h
  · exfalso
    have h1 := Dq_le_eucl (fun n => Abw FI n (τB FI x)) (frS FI r (Fg (τB FI x)).1)
      (I.wCan FI Fg Fk (τB FI x)) (gramDet_Abw_pos FI j _ (Fg (τB FI x)))
    have h2 : I.wCan FI Fg Fk (τB FI x) = 0 := by
      have h3 : I.wCan FI Fg Fk (τB FI x) ⬝ᵥ I.wCan FI Fg Fk (τB FI x) = 0 := by
        rw [← eucl_sq, ← h]; ring
      exact dotProduct_self_eq_zero.1 h3
    rw [h2, mulVec_zero] at h1
    have h4 : eucl (0 : Fin (I.G.V.N - 2) → ℝ) = 0 := by simp [eucl]
    rw [h4] at h1
    refine absurd hD (not_lt.2 ?_)
    rw [DqΩ, h2]
    exact h1
  · exact h

/-- the plane of the flag at the visit is the transported terminal plane -/
theorem plane_transport {k : ℕ} {z : FlatBundle FI k} {x : unitAreaLocus A} (hx : x ∈ I.G.good)
    {U U' : Submodule ℝ (Fin I.G.V.N → ℝ)} {s : SL(2, ℝ)} (h : FlatPlaneAt FI z (I.G.sec x) U)
    (h' : FlatPlaneAt FI (s • z) (I.G.sec (s • x)) U') :
    U' = U.map (I.G.ρabs (I.G.deckElt s x)⁻¹).mulVecLin :=
  h'.unique (h.sec_smul hx s)

private theorem mem_map_iff {γ : I.G.Γ} {U : Submodule ℝ (Fin I.G.V.N → ℝ)}
    {v : Fin I.G.V.N → ℝ} : I.G.ρabs γ *ᵥ v ∈ U.map (I.G.ρabs γ).mulVecLin ↔ v ∈ U := by
  refine ⟨?_, fun h => ⟨v, h, rfl⟩⟩
  rintro ⟨w, hw, he⟩
  have h1 : I.G.ρabs γ⁻¹ * I.G.ρabs γ = 1 := by
    rw [← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one]
  have h2 := congrArg (fun u => I.G.ρabs γ⁻¹ *ᵥ u) he
  simp only [mulVecLin_apply, mulVec_mulVec, h1, one_mulVec] at h2
  exact h2 ▸ hw

theorem hvF (T : FlagLabelIn I FI Fg Fk P Kr) (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (j : ℕ) (x : unitAreaLocus A) (hx : x ∈ T.H j) :
    flatRep I FI Fg Fk j x ∈ T.Gp (PlaqueAtlasT.earlyPt P j x).1 ⊔
      Submodule.span ℝ {T.ln (PlaqueAtlasT.earlyPt P j x).1} := by
  obtain ⟨U, hU⟩ := exists_flatPlaneAt (p := I.G.sec x) (hbk (τB FI x))
  have h1 := T.hFp j x hx
  rw [T.heqk j x hx] at h1
  rw [plane_transport (T.hHg j hx) hU h1]
  exact mem_map_iff.2 (flatRep₀_mem hU (T.hnest j x hx))

theorem hvG (T : FlagLabelIn I FI Fg Fk P Kr) (hbg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (j : ℕ) (x : unitAreaLocus A) (hx : x ∈ T.H j) :
    flatRep I FI Fg Fk j x ∉ T.Gp (PlaqueAtlasT.earlyPt P j x).1 := by
  obtain ⟨U, hU⟩ := exists_flatPlaneAt (p := I.G.sec x) (hbg (τB FI x))
  have h1 := T.hGp j x hx
  rw [T.heqg j x hx] at h1
  rw [plane_transport (T.hHg j hx) hU h1]
  exact fun h => flatRep₀_notMem hU (T.hpos j x hx).1 (mem_map_iff.1 h)

theorem hTG (T : FlagLabelIn I FI Fg Fk P Kr) (J j : ℕ) (x : unitAreaLocus A) (hx : x ∈ T.H j)
    (hx' : x ∈ T.H J) (u : Fin I.G.V.N → ℝ) (hu : u ∈ T.Gp (PlaqueAtlasT.earlyPt P J x).1) :
    flatTr I.G J j x *ᵥ u ∈ T.Gp (PlaqueAtlasT.earlyPt P j x).1 := by
  have h1 := T.hGp j x hx
  have h2 := T.hGp J x hx'
  rw [T.heqg j x hx] at h1
  rw [T.heqg J x hx'] at h2
  have e : SL2.aSL (-(j : ℝ)) = SL2.aSL ((J : ℝ) - j) * SL2.aSL (-(J : ℝ)) := by
    rw [SL2.aSL_mul]; congr 1; ring
  rw [e, mul_smul, mul_smul] at h1
  rw [plane_transport ((I.G.smul_mem_good_iff _ _).2 (T.hHg j hx)) h2 h1]
  exact ⟨u, hu, rfl⟩

lemma measurable_ρabs_deckElt (G : Cover (g := g) (κ := κ) μ) (s : SL(2, ℝ)) :
    Measurable fun x : unitAreaLocus A => G.ρabs (G.deckElt s x)⁻¹ :=
  (measurable_from_top (f := fun γ : G.Γ => G.ρabs γ⁻¹)).comp (G.measurable_deckElt s)

lemma measurable_flatTr (G : Cover (g := g) (κ := κ) μ) (J j : ℕ) : Measurable (flatTr G J j) :=
  (measurable_ρabs_deckElt G _).comp (continuous_const_smul _).measurable

lemma measurable_flatRep (hFg : Measurable Fg) (hFk : Measurable Fk) (j : ℕ) :
    Measurable (flatRep I FI Fg Fk j) := by
  have h1 : Measurable fun x : unitAreaLocus A => I.G.ρabs (dkB FI (I.G.sec x))⁻¹ := by
    let _ : MeasurableSpace I.G.Γ := ⊤
    have h2 : Measurable fun x : unitAreaLocus A => dkB FI (I.G.sec x) :=
      measurable_to_countable' fun γ => I.G.sec_meas (measurableSet_dkB_preimage FI γ)
    exact (measurable_from_top (f := fun γ : I.G.Γ => I.G.ρabs γ⁻¹)).comp h2
  have h3 : Measurable fun x : unitAreaLocus A => I.G.bframe (secB FI (τB FI x)) :=
    I.G.bframe_meas.comp ((measurable_secB FI).comp (measurable_τB FI))
  exact measurable_mulVec' (measurable_ρabs_deckElt I.G _) (measurable_mulVec' h1
    (measurable_mulVec' h3 ((I.measurable_wCan FI hFg hFk).comp (measurable_τB FI))))

/-- **The norms of a discrete stage from the flag planes on the labels** -/
noncomputable def toDepthData (T : FlagLabelIn I FI Fg Fk P Kr) (hFg : Measurable Fg)
    (hFk : Measurable Fk) (hbg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω) : DepthData I FI Fg Fk P Kr where
  L :=
    { lbl := fun j x => (PlaqueAtlasT.earlyPt P j x).1
      H := T.H
      Fp := fun a => T.Gp a ⊔ Submodule.span ℝ {T.ln a}
      Gp := T.Gp
      ln := T.ln
      Tm := flatTr I.G
      v := flatRep I FI Fg Fk
      hH := T.hH
      hlbl := fun j => (PlaqueAtlasT.measurable_earlyPt P j).fst
      hln := T.hln
      hTm := measurable_flatTr I.G
      hv := measurable_flatRep hFg hFk
      hlnF := fun _ _ _ => le_rfl
      hlnG := T.hlnG
      hln1 := T.hln1
      hvF := T.hvF hbk
      hvG := T.hvG hbg
      hTG := fun J j _ x hx hx' u hu => T.hTG J j x hx hx' u hu
      hTv := fun _ j _ _ hx _ => flatTr_mulVec_flatRep (T.hHg j hx) }
  hHg := T.hHg
  hlbl := fun _ _ _ => rfl
  hGpP := T.hGp
  hFpP := T.hFp
  hTmP := fun _ _ _ _ _ _ => rfl
  hvP := fun _ _ _ => rfl
  hpos := T.hpos
  tF := T.tF
  htF := T.htF
  Ct := T.Ct
  hCt := T.hCt
  Ce := T.Ce
  hCe := T.hCe

/-- the depth data of a stage from the flag data of its labels: the flags of `hgeom`, `hgeomn` are
the canonical ones, so they are measurable sections over the base (`StratumInputs.IsCanonFlag`) -/
noncomputable def depth {ρ : Measure (unitAreaLocus A)}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {hr : r ≤ I.G.V.N - 2}
    {hr' : r + 1 ≤ I.G.V.N - 2} (T : FlagLabelIn I FI (Fl r hr) (Fl (r + 1) hr') P Kr)
    (hFl : I.IsCanonFlag FI ρ Fl) : DepthData I FI (Fl r hr) (Fl (r + 1) hr') P Kr :=
  T.toDepthData (hFl.1 _ _) (hFl.1 _ _) (hFl.2.1 _ _) (hFl.2.1 _ _)

end FlagLabelIn

end Record

section Equivariance

/-- **The canonical flag is equivariant under the backward flow, almost surely** (the field `heqg`,
`heqk` of `FlagLabelIn`; Proposition 5.3): `a_{-j}` carries the invariant lift of `ν` to an
invariant lift of `(a_{-j})_* ν`, and the invariant lift is unique (`IsCanonFlag`). -/
theorem ae_flag_smul {I : StratumInputs 𝔐 μ} (FI : FlatInputs I.G) (ν : Measure (unitAreaLocus A))
    [IsProbabilityMeasure ν] (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    (t₀ : ℝ) (hFl' : I.IsCanonFlag FI (ν.map fun y => SL2.aSL t₀ • y) Fl) (k : ℕ)
    (hk : k ≤ I.G.V.N - 2) :
    ∀ᵐ x ∂ν, Fl k hk (τB FI (SL2.aSL t₀ • x)) = SL2.aSL t₀ • Fl k hk (τB FI x) := by
  obtain ⟨hm, hπ, hU, -, -, -⟩ := hFl
  obtain ⟨-, -, -, -, hun, -⟩ := hFl'
  have hs : Measurable fun z : bSub FI k => SL2.aSL t₀ • z := (continuous_const_smul _).measurable
  have hsX : Measurable fun x : unitAreaLocus A => SL2.aSL t₀ • x :=
    (continuous_const_smul _).measurable
  have hτ := measurable_τB FI
  have hF : Measurable fun x => Fl k hk (τB FI x) := (hm k hk).comp hτ
  set M := (((ν.map (τB FI)).map (Fl k hk)).map fun z => SL2.aSL t₀ • z) with hM
  have hMm : Measurable fun x => SL2.aSL t₀ • Fl k hk (τB FI x) := hs.comp hF
  have hM' : M = ν.map fun x => SL2.aSL t₀ • Fl k hk (τB FI x) := by
    rw [hM, Measure.map_map hs (hm k hk), Measure.map_map (hs.comp (hm k hk)) hτ]
    rfl
  have hMp : IsProbabilityMeasure M := by
    rw [hM']; exact (Measure.isProbabilityMeasure_map_iff hMm.aemeasurable).2 inferInstance
  have hMU : ∀ t : ℝ, M.map (fun z => SL2.uSL t • z) = M := by
    intro t
    have hu : ∀ t : ℝ, Measurable fun z : bSub FI k => SL2.uSL t • z := fun t =>
      (continuous_const_smul _).measurable
    have e : (fun z : bSub FI k => SL2.uSL t • z) ∘ (fun z => SL2.aSL t₀ • z) =
        (fun z => SL2.aSL t₀ • z) ∘ fun z => SL2.uSL (Real.exp (-2 * t₀) * t) • z := by
      funext z
      simp only [Function.comp_apply, smul_smul]
      rw [SL2.uSL_mul_aSL]
    rw [hM, Measure.map_map (hu t) hs, e, ← Measure.map_map hs (hu _), hU k hk]
  have hMπ : M.map (fun z => piB FI k z.1) = (ν.map fun y => SL2.aSL t₀ • y).map (τB FI) := by
    have hp : Measurable fun z : bSub FI k => piB FI k z.1 :=
      (continuous_piB FI k).measurable.comp measurable_subtypeVal
    rw [hM', Measure.map_map hp hMm, Measure.map_map hτ hsX]
    refine Measure.map_congr (hgood.mono fun x hx => ?_)
    show piB FI k (SL2.aSL t₀ • (Fl k hk (τB FI x)).1) = τB FI (SL2.aSL t₀ • x)
    rw [piB_smul, hπ, τB_smul FI _ hx]
  have hkey := hun k hk M hMp hMU hMπ
  -- the lift is carried by the graph of the flag
  have hgr : ∀ᵐ z ∂M, z = Fl k hk (piB FI k z.1) := by
    have hp : Measurable fun z : bSub FI k => Fl k hk (piB FI k z.1) :=
      (hm k hk).comp ((continuous_piB FI k).measurable.comp measurable_subtypeVal)
    rw [hkey]
    refine (ae_map_iff (hm k hk).aemeasurable (measurableSet_eq_fun measurable_id hp)).2 ?_
    exact Eventually.of_forall fun ω => by simp only [id, hπ]
  rw [hM'] at hgr
  filter_upwards [ae_of_ae_map hMm.aemeasurable hgr, hgood] with x hx hxg
  rw [hx]
  congr 1
  show τB FI (SL2.aSL t₀ • x) = piB FI k (SL2.aSL t₀ • (Fl k hk (τB FI x)).1)
  rw [piB_smul, hπ, τB_smul FI _ hxg]

end Equivariance

end Sat8Depth
end RationalBilliards
