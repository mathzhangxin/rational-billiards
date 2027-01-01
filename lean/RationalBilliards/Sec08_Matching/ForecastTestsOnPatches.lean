/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PatchCubesAsCharts

/-!
# The tests of Lemma 8.8 on the patches of a discrete stage

`exists_patchTests`: the chart data of a patch and the constants that Lemma 8.8 uses, with one
constant that depends on the patches only (tex 2937–2955, 2963–2972, 3470–3473, 3534–3551,
3814–3815). The frame of the cube of a label is `(1, z₀), (0, e_i/(n+1))` in the cone coordinates,
and the frame of the atlas starts with the direction of the second row.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Disc

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle Meas77 GeomAtlas GeomPatches
open Sat8Depth Thm18.Sat9Len Sat9Orth StageTestsV4 Sat8HH Disc38Repair DiscreteBuilder21
  DiscreteBuilder23 Sat10Len Sat14Disc Sat10Inc Sat11Com ChartRestStage Sat14Rel StageCodingV3
  PatchCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Hits

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {C : CodeIn (atl D Wf)} {nN : ℕ}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) nN}
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {δy cy : {c : ℝ // 0 < c}}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}
  (Qp : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs)

/-- the hits of the patch `i` at the visit `j` -/
noncomputable abbrev Hq (i : Fin Qp.Kp) (j : ℕ) : Set (unitAreaLocus A) :=
  patchHs (fun j => rdQ D Wf Qp.n j) (hitQ D Wf ν S C (HLn Gs Ln) Qp.n Qp.hpt Qp.Ap i) j

lemma hit_good {i : Fin Qp.Kp} {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ Hq Qp i j) :
    ω ∈ goodAt I.G j ∧ (rdQ D Wf Qp.n j ω).1.2 ∈ Qp.Ap i ∧
      ∀ k, (rdQ D Wf Qp.n j ω).2 k ∈ Ico (0 : ℝ) 1 :=
  ⟨((atl (sub D Qp.n) Wf).earlyPt_mem_iff j ω).1 (Qp.hfull i h.2.1).1, h.2.1,
    fun k => h.2.2.1 k (mem_univ _)⟩

/-- the closed fine cube of a hit lies in every compact set over `Qp.Cb` -/
theorem hit_cube (I7 : Sec7Inputs I.G) {L : Set I.G.Mt} (hL : IsClosed L)
    (hsec : ∀ x ∈ Qp.Cb, x ∈ μ.support → I.G.sec x ∈ L) {i : Fin Qp.Kp} {j : ℕ}
    {ω : unitAreaLocus A} (h : ω ∈ Hq Qp i j) {z : Fin p → ℝ} (hz : z ∈ Icc (0 : Fin p → ℝ) 1) :
    (atl D Wf).cmp (glT D Wf Qp.n (rdQ D Wf Qp.n j ω).1).2 ∈ I.G.completeC ∧
    (atl D Wf).plaqueEv ((glT D Wf Qp.n (rdQ D Wf Qp.n j ω).1).2,
      toZ D Wf Qp.n (rdQ D Wf Qp.n j ω).1 z) ∈ L := by
  obtain ⟨h1, h2, -⟩ := hit_good Qp h
  constructor
  · show D.cmpOf _ ∈ _
    rw [(label_hit D Wf Qp.n j h1).2, D.cmpOf_codeOf]
    exact h1.2
  · rw [ev_toZ D Wf Qp.n j h1]
    exact cube_mem Wf I7 (D' := sub D Qp.n) hL hsec (Qp.hfull i h2)
      (fun z hz => Qp.hbox i (_, z) h2 hz) z hz

end Hits

section Tests

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
  {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {C : CodeIn (atl D Wf)} {nN : ℕ}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) nN}
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {δy cy : {c : ℝ // 0 < c}}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}
  (Qp : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs)

/-- **The tests of a patch are constructed** (tex 2937–2972, 3470–3473, 3534–3551), see the head of
the file.  `hy`: the frame of the atlas starts, at the sources of `Gs`, with the direction of the
second row. -/
theorem exists_patchTests (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : Sat11Mix.SecIso I.G)
    {dP : ℕ} (hdp : dP + 1 = p)
    (hy : ∀ ω ∈ Gs.1, ∀ j, ω ∈ goodAt I.G j →
      D.F.fr (lab (I.G.pr (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))))
          (I.G.comp (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))) (Fin.cast hdp 0) =
        (lenY (I := I) (I.G.comp (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))))⁻¹ •
          I.G.vy (I.G.comp (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)))) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ (i : Fin Qp.Kp) {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
      {hρM : ρ (μ.support)ᶜ = 0}
      {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
      {R : ChartRestV2 (atl D Wf) ρ W Bst} {Qv : Type} [NormedAddCommGroup Qv] [NormedSpace ℝ Qv]
      [FiniteDimensional ℝ Qv] [MeasurableSpace Qv] [BorelSpace Qv]
      {DL : FlagLabelIn I FI Fg Fk (atl D Wf) Kc}
      {cell : (N : ℕ) → ℕ → unitAreaLocus A → (Fin (dP + 1) → Fin (N + 1))} {rT : ℝ}
      {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {T : TestPar}
      {H : ℕ → Set (unitAreaLocus A)} {v : ℕ → ℕ → unitAreaLocus A → ℤ × Lb D Wf Qp.n}
      {Φ : ℕ → ℕ → unitAreaLocus A × (ℕ × (atl D Wf).𝒜) →
        (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)}
      {Mc M : Type} [MeasurableSpace M]
      {w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞} {lc : Mc → Measure M}
      {Ψ : Mc → (ℝ × ℝ × Qv) × (Fin w → ℝ) → M}
      {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {hv : ∀ N j, Measurable (v N j)}
      {κ' : ℕ → ℕ → Kernel (ℤ × Lb D Wf Qp.n) (ℕ × (atl D Wf).𝒜)}
      (Md : AltModelSE rT Bad (objD DL hρM hρC R) T (srcCone I.G (atl D Wf)) H v Φ φ lc Ψ Ret hv κ')
      (Bx : ℝ) (cD cA cB : ℝ → ℝ) (Rb : ℝ),
      (∀ j, H j ⊆ Hq Qp i j) → (∀ N j ω, (v N j ω).2 = (rdQ D Wf Qp.n j ω).1) →
      (∀ N j ω, ω ∈ H j → cell N j ω = cubeCells N (castZ hdp (rdQ D Wf Qp.n j ω).2)) →
      0 < T.τ → 0 < T.c → 0 < T.cr → cD Rb < T.B → (T.top = true → cB (Cb * 1) ≤ T.Brow) →
      Nonempty (PatchTests DL dP cell Md (glT D Wf Qp.n) Bx cD cA cB Rb) := by
  classical
  have hlc := I.G.locallyCompactSpace_Mt
  have hpol := Labels.polishSpace_of_locallyCompact I.G.Mt
  let hmet : MetricSpace I.G.Mt := TopologicalSpace.metrizableSpaceMetric I.G.Mt
  obtain ⟨L, hL, hLs⟩ := GD.sec_bdd Qp.Cb Qp.hCb
  have hn : (0 : ℝ) < ((Qp.n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 Qp.n.succ_pos
  obtain ⟨Mb, Cb, l₁, l₂, hCb, hl₁, hequi, hbd⟩ := exists_cube_bds D Wf hι
    (ds := fun x y => dist x y) (fun q => dist_self q)
    (fun q => continuous_id.dist continuous_const) (fun p q => dist_comm p q)
    (fun p q r => dist_triangle p q r) I7 hL (one_div_pos.2 hn)
  refine ⟨Cb, hCb, ?_⟩
  intro i ρ _ hρM hρC R Qv _ _ _ _ _ DL cell rT Bad T H v Φ Mc M _ w φ lc Ψ Ret hv κ' Md Bx cD cA
    cB Rb hH hv2 hcell hτ hc hcr hB hBr
  -- the data of a hit
  have h01 : (0 : Fin p → ℝ) ∈ Icc (0 : Fin p → ℝ) 1 := ⟨le_rfl, fun _ => zero_le_one⟩
  have hoff : ∀ a, toZ D Wf Qp.n a 0 ∈ Icc (0 : Fin p → ℝ) 1 := fun a => by
    have e : toZ D Wf Qp.n a 0 = off D Wf Qp.n a := by funext k; simp [Sat14Disc.toZ]
    rw [e]
    exact ⟨fun k => (off_mem D Wf Qp.n a k).1, fun k => (off_mem D Wf Qp.n a k).2.le⟩
  have key := fun (j : ℕ) (ω : unitAreaLocus A) (h : ω ∈ H j) =>
    hbd (glT D Wf Qp.n (rdQ D Wf Qp.n j ω).1) (toZ D Wf Qp.n (rdQ D Wf Qp.n j ω).1 0)
      (hit_cube Qp I7 hL.isClosed hLs (hH j h) h01).1 (hoff _)
      (hit_cube Qp I7 hL.isClosed hLs (hH j h) h01).2
  have hyc : ∀ (a : Lb D Wf Qp.n) (t : Fin (dP + 1) → ℝ),
      Fin.tail (affineCube (cO D Wf Qp.n a) (cWd Qp.n hdp) t) =
        toZ D Wf Qp.n a fun k => t (Fin.cast hdp.symm k) := fun a t => by
    have := affine_cube D Wf Qp.n hdp a t
    show Fin.tail (cO D Wf Qp.n a + ∑ i, t i • cWd Qp.n hdp i) = _
    rw [this, Fin.tail_cons]
  have hcast : ∀ {t : Fin (dP + 1) → ℝ}, t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1 →
      (fun k => t (Fin.cast hdp.symm k)) ∈ Icc (0 : Fin p → ℝ) 1 := fun ht =>
    ⟨fun k => ht.1 _, fun k => ht.2 _⟩
  refine ⟨{
    c₀ := cO D Wf Qp.n
    cw := fun _ => cWd Qp.n hdp
    hc0 := fun _ => rfl
    hcw := fun _ _ => rfl
    hcube := ?_
    lam := fun a => 1 / ((Qp.n + 1 : ℕ) : ℝ) *
      (D.L / lenY (I := I) (D.cmpOf (glT D Wf Qp.n a).2))
    lmin := l₁
    lmax := l₂
    hlmin := hl₁
    hlam := ?_
    𝒴 := I.G.Mt
    m𝒴 := hmet.toPseudoMetricSpace
    K := L
    hKc := hL
    Ch := id
    hCh := continuousOn_id
    yc := fun a t => (atl D Wf).plaqueEv ((glT D Wf Qp.n a).2,
      toZ D Wf Qp.n a fun k => t (Fin.cast hdp.symm k))
    hyc := ?_
    hequi := ?_
    Cb := Cb
    Mc := Mb
    hCb := hCb
    hτ := hτ
    hc := hc
    hcr := hcr
    hB := hB
    hMc := ?_
    hbas := ?_
    Mf := 1
    hMf0 := zero_le_one
    hMf := fun N j ω _ _ => ⟨norm_cO D Wf Qp.n _, fun i => norm_cWd Qp.n hdp i⟩
    hBrow := hBr }⟩
  · intro N j ω h _
    obtain ⟨g1, g2, g3⟩ := hit_good Qp (hH j h)
    refine ⟨castZ hdp (rdQ D Wf Qp.n j ω).2, ?_, ?_⟩
    · rw [hcell N j ω h]
      exact mem_gridCell_cubeCells N fun k => g3 _
    · rw [affine_cube D Wf Qp.n hdp, hv2]
      show (Fin.cons 1 (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 : Fin (p + 1) → ℝ) = _
      congr 1
      exact (toZ_earlyPt D Wf Qp.n j g1).symm
  · intro N j ω h _
    obtain ⟨g1, g2, g3⟩ := hit_good Qp (hH j h)
    have h1 := hit_cube Qp I7 hL.isClosed hLs (hH j h) h01
    have k1 := key j ω h
    rw [hv2]
    refine ⟨k1.1.1, k1.1.2, ?_⟩
    refine first_dir h1.1 (Fin.cast hdp 0) ?_ _
    rw [(label_hit D Wf Qp.n j g1).2, D.cmpOf_codeOf, D.frm_codeOf g1.2]
    exact hy ω (Qp.hit_G i j (hH j h)) j g1
  · intro N j ω h _ t ht
    rw [hv2]
    refine ⟨(hit_cube Qp I7 hL.isClosed hLs (hH j h) (hcast ht)).2, ?_⟩
    rw [hyc]; rfl
  · intro e he
    obtain ⟨δ, hδ, h1⟩ := hequi e he
    refine ⟨δ, hδ, fun N j ω h _ t ht t' ht' htt => ?_⟩
    rw [hv2]
    have h2 := hit_cube Qp I7 hL.isClosed hLs (hH j h) h01
    refine h1 _ (toZ D Wf Qp.n (rdQ D Wf Qp.n j ω).1 0) _ _ h2.1 (hoff _) h2.2
      (hit_cube Qp I7 hL.isClosed hLs (hH j h) (hcast ht)).2 fun k => ?_
    have h3 := (dist_le_pi_dist t t' (Fin.cast hdp.symm k)).trans htt.le
    rw [Real.dist_eq] at h3
    have e1 : toZ D Wf Qp.n (rdQ D Wf Qp.n j ω).1 (fun k => t (Fin.cast hdp.symm k)) k -
        toZ D Wf Qp.n (rdQ D Wf Qp.n j ω).1 (fun k => t' (Fin.cast hdp.symm k)) k =
        (t (Fin.cast hdp.symm k) - t' (Fin.cast hdp.symm k)) / ((Qp.n + 1 : ℕ) : ℝ) := by
      simp only [Sat14Disc.toZ]; ring
    rw [e1, abs_div, abs_of_pos hn]
    refine (div_le_self (abs_nonneg _) ?_).trans h3
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le Qp.n)
  · intro N j ω h _
    rw [hv2]
    exact ⟨(key j ω h).2.1, fun i => (key j ω h).2.2.1 (Fin.cast hdp i)⟩
  · intro N j ω h _ c hc
    rw [hv2] at hc ⊢
    obtain ⟨a₀, al, e1, e2⟩ := (key j ω h).2.2.2 c hc
    refine ⟨a₀, fun i => al (Fin.cast hdp i), ?_, ?_⟩
    · rw [e1]
      congr 1
      exact (Equiv.sum_comp (finCongr hdp) fun i => al i •
        (Fin.cons 0 ((1 / ((Qp.n + 1 : ℕ) : ℝ)) • Pi.single i 1) : Fin (p + 1) → ℝ)).symm
    · exact (congrArg (|a₀| + ·) (Equiv.sum_comp (finCongr hdp) fun i => |al i|)).trans_le e2

end Tests

end Sat16Disc
end RationalBilliards
