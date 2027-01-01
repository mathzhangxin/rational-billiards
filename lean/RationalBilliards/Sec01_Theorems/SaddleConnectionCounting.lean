/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddleContinuity
import RationalBilliards.Sec14_Billiards.SaddlesCounting
import RationalBilliards.Sec14_Billiards.SaddlesOfTori
import RationalBilliards.Sec01_Theorems.CylinderCountingUnlabelled

/-!
# Counting saddle connections of a marked translation surface

For a marked translation surface `X` let `N^sc_X(L)` be the number of saddle connections of `X` of
length at most `L`: straight segments that join marked points (the same one allowed) without a
marked point inside, counted once, without orientation, different segments with the same holonomy
separately.  The marked points may be regular.  With `μ_X` as in Theorem 1.3 there is a constant
`0 < c_sc(μ_X) < ∞` with `∫ N^sc_Y(L) dμ_X(Y) = π c_sc(μ_X) L²` for all `L > 0`, and
`N^sc_X(L) ~ π c_sc(μ_X) L²`.

* `MarkedSurface.Nsc`: (D) `N^sc_X(L)`; it is finite (`MarkedSurface.Nsc_lt_top`) and not always
  zero (`MarkedSurface.nonempty_saddle`), for every `X`;
* `IsMuX.saddles`: the count on the stratum, by the three cases of the definition of `μ_X`: marked
  at the zeros (`sad_zeros_stratum`), at least two marked points (`sad_marked`, from the triple
  cover), a torus with one marked point (`IsTorus.sadCount_eq`), where `c_sc = 3/π²` (`csc_torus`);
* **`saddle_connections`**: the statement for a marked surface `Z`;
* `csc_indep`: the constant depends only on the surface;
* `csc_torsion`: for the torus marked at the points of order dividing `n` it is `3 n⁴/π²`, so
  `48/π²` for `n = 2`;
* `mean_xiSad`: the Siegel–Veech formula for every Borel set of the plane;
* **`saddle_connections_unlabelled`**: the same on the stratum whose marked points have no names.

No hypothesis beyond those of the paper; no `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat19

open Moduli Sec13 Sat13 Sat18Cnt

/-! ### Isomorphic surfaces -/

section Iso

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {m' : ℕ}
  {q₀ : Fin m' → T₀} {κ' : Fin m' → ℕ}
  {α : TranslationStructure S₀ p₀ κ} {β : TranslationStructure T₀ q₀ κ'}

/-- a homeomorphism that maps marked points to marked points and is a `C¹` isomorphism of the forms
off them carries saddle connections to saddle connections with the same holonomy -/
lemma sadConn_of_iso {f : S₀ → T₀} (hf : Continuous f) (hm : ∀ x ∈ range p₀, f x ∈ range q₀)
    (hn : ∀ x, x ∉ range p₀ → f x ∉ range q₀) (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (range p₀)ᶜ)
    (hF : ∀ x, x ∉ range p₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      β.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α.realCovector x v)
    {γ : ℝ → S₀} {c : ℂ} (hγ : IsSaddleConnection α γ c) :
    IsSaddleConnection β (fun t => f (γ t)) c :=
  sadConn_map (L := fun c => c) hf hm (fun _ h => h) (fun _ ht => ht.map
    ((hd.contMDiffAt ((isOpen_unmarked p₀).mem_nhds ht.avoid)).mdifferentiableAt one_ne_zero)
    (hn _ ht.avoid) (fun c => c) fun v => ofReal2_eq (hF _ ht.avoid v)) hγ

/-- the inverse of an isomorphism of the forms is one -/
lemma form_symm {f : S₀ ≃ₜ T₀} (hn' : ∀ y, y ∉ range q₀ → f.symm y ∉ range p₀)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (range p₀)ᶜ)
    (hd' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm (range q₀)ᶜ)
    (hF : ∀ x, x ∉ range p₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      β.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α.realCovector x v) :
    ∀ y, y ∉ range q₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      α.realCovector (f.symm y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm y v) = β.realCovector y v := by
  intro y hy v
  have hx := hn' y hy
  have c2 := (hd.contMDiffAt ((isOpen_unmarked p₀).mem_nhds hx)).mdifferentiableAt one_ne_zero
  have c3 := (hd'.contMDiffAt ((isOpen_unmarked q₀).mem_nhds hy)).mdifferentiableAt one_ne_zero
  rw [← hF _ hx]
  have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm y)).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm y) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : T₀ → T₀) y := by
    rw [← mfderiv_comp y c2 c3]
    congr 1
    exact funext f.apply_symm_apply
  have e1 : ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm y) : ℂ →L[ℝ] ℂ)
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm y : ℂ →L[ℝ] ℂ) v) : ℂ) = v := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e
    rw [mfderiv_id] at this
    exact this
  have e2 : ∀ (y y' : T₀) (a a' : ℂ), y = y' → a = a' →
      β.realCovector y a = β.realCovector y' a' := by
    rintro y _ a _ rfl rfl; rfl
  exact e2 _ _ _ _ (f.apply_symm_apply y) e1

/-- an isomorphism of marked surfaces, with any correspondence of the names of the marked points -/
lemma sadEquiv_of_iso {f : S₀ ≃ₜ T₀} (hm : ∀ x, x ∈ range p₀ ↔ f x ∈ range q₀)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (range p₀)ᶜ)
    (hd' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm (range q₀)ᶜ)
    (hF : ∀ x, x ∉ range p₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      β.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α.realCovector x v) :
    SadEquiv α β f (LinearEquiv.refl ℝ ℂ) := by
  have hm' : ∀ y, y ∈ range q₀ ↔ f.symm y ∈ range p₀ := fun y => by
    rw [hm, f.apply_symm_apply]
  have hn' : ∀ y, y ∉ range q₀ → f.symm y ∉ range p₀ := fun y hy h => hy ((hm' y).2 h)
  exact ⟨fun _ _ hγ => sadConn_of_iso f.continuous (fun x => (hm x).1)
      (fun x hx h => hx ((hm x).2 h)) hd hF hγ,
    fun _ _ hγ => sadConn_of_iso f.symm.continuous (fun y => (hm' y).1) hn' hd'
      (form_symm hn' hd hd' hF) hγ⟩

end Iso

section Realize

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}
  {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {q₀ : Fin m → T₀}
  {β : TranslationStructure T₀ q₀ κ} {z : X}

/-- **the saddle connections of a point of the stratum are those of the surface** -/
theorem exists_sadEquiv (h : Realizes 𝔐 z β) :
    ∃ Φ : 𝔐.S₀ ≃ₜ T₀, SadEquiv (𝔐.α z) β Φ (LinearEquiv.refl ℝ ℂ) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  refine ⟨Φ, sadEquiv_of_iso (fun x => ⟨?_, ?_⟩) h2 h3 h4⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, (h1 i).symm⟩
  · rintro ⟨i, hi⟩; exact ⟨i, Φ.injective ((h1 i).trans hi)⟩

end Realize

/-! ### The number of saddle connections of a surface -/

/-- (D) **`N^sc_X(L)`**, the number of saddle connections of `X` of length at most `L`: the straight
segments that join marked points (the same one allowed) without a marked point inside, counted once,
without orientation, different segments with the same holonomy separately -/
noncomputable def MarkedSurface.Nsc (Z : MarkedSurface) (L : ℝ) : ℕ∞ := sadCount Z.β L

lemma StratumPt.IsPt.count_saddles {g : ℕ} {Z : MarkedSurface} {P : StratumPt g Z.κ}
    (h : P.IsPt Z) (L : ℝ) : sadN P.𝔐 P.pt L = Z.Nsc L := by
  rw [StratumPt.pt, sadN_proj]
  obtain ⟨Φ, hΦ⟩ := exists_sadEquiv h
  exact (hΦ.sadCount_eq_one L).symm

/-- **every marked translation surface has a saddle connection** -/
theorem MarkedSurface.nonempty_saddle (Z : MarkedSurface) : Nonempty (Saddle Z.β) := by
  obtain ⟨g, P, hP⟩ := strataFacts Z
  obtain ⟨Φ, hΦ⟩ := exists_sadEquiv hP
  obtain ⟨c⟩ := Sat18Cnt.nonempty_saddle P.𝔐 (P.x : P.X)
  obtain ⟨c', -⟩ := hΦ.exists_map c
  exact ⟨c'⟩

/-- **`N^sc_X(L)` is finite**: no continuity and no cited theorem is used -/
theorem MarkedSurface.Nsc_lt_top (Z : MarkedSurface) (L : ℝ) : Z.Nsc L < ⊤ :=
  sadCount_lt_top' Z.inj Z.β L

/-! ### The count on the stratum -/

/-- the saddle connections of the surfaces of a stratum persist and converge (the step "Continuity",
the analogue of tex 5344–5405) -/
theorem saddleContinuity {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
    [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
    (𝔐 : SurfaceModel g κ A) : SaddleContinuity 𝔐 :=
  have : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  ⟨fun _ z => persistAt_saddles 𝔐 z, ae_upperAt_saddles 𝔐 (periodsLinear 𝔐)⟩

section Stratum

variable {g m : ℕ} {κ : Fin m → ℕ} {P : StratumPt g κ} {ν : Measure P.𝔐.Stratum}

/-- on the stratum of the tori with one marked point the saddle connections are counted by the
cylinders -/
lemma sadN_torus {κ : Fin 1 → ℕ} (P : StratumPt 1 κ) (h0 : ∀ i, κ i = 0) :
    sadN P.𝔐 = cylN P.𝔐 := by
  funext z L
  obtain ⟨k, T, hT⟩ := exists_torus P.𝔐 h0 z
  exact hT.sadCount_eq L

/-- **the number of saddle connections on the stratum**: `0 < c_sc(μ_X) < ∞`,
`N^sc_X(L) ~ π c_sc(μ_X) L²`, and `∫ N^sc_Y(L) dμ_X(Y) = π c_sc(μ_X) L²` for all `L > 0` -/
theorem IsMuX.saddles (h : IsMuX P ν) :
    CylAsymptotics ν (sadN P.𝔐) P.pt := by
  rcases h with ⟨ho, μ, hμ, rfl⟩ | ⟨⟨hm1, h0⟩, hp, h⟩ | ⟨hm, P', q, μ', hq, hμ', rfl⟩
  · exact sad_zeros_stratum (saddleContinuity P.𝔐) ho.1 ho.2 P.cover.toCoverGeom P.x μ hμ.affine
      hμ.ergodic hμ.support (P.weakLimit ho hμ)
  · subst hm1
    obtain rfl : g = 1 := genus_one P.admissible h0
    rw [sadN_torus P h0]
    exact (theorem_1_3_torus_stratum P.𝔐 h0 ν h P.pt).1
  · exact sad_marked (saddleContinuity P'.𝔐) P.admissible.1 hm P.cover.toCoverGeom hq
      (isProperMap_quot' P.cover.toCoverGeom hq) hμ'
      (P'.weakLimit (isOrdinary_up P.admissible.1 hm) hμ')

/-- **for a torus with one marked point `c_sc(μ_X) = 3/π²`** -/
theorem IsMuX.csc_torus (h : IsMuX P ν) (ht : IsTorusOne κ) :
    csc ν = ENNReal.ofReal (3 / π ^ 2) := by
  have h1 := h.ccyl_torus ht
  obtain ⟨hm1, h0⟩ := ht
  subst hm1
  obtain rfl : g = 1 := genus_one P.admissible h0
  rw [csc, sadN_torus P h0, h1]

/-- (D) `ξ^sc_Y`: half the sum of the unit masses at the holonomies `± v` of the saddle connections
of the point `Y` of the stratum -/
noncomputable def xiSad (P : StratumPt g κ) (Y : P.𝔐.Stratum) : Measure ℂ :=
  xiM (Saddle.vec (α := P.𝔐.α (rep P.𝔐 Y : P.X)))

lemma xiSad_proj (z : unitAreaLocus P.A) :
    xiSad P (P.𝔐.proj z) = xiM (Saddle.vec (α := P.𝔐.α (z : P.X))) := by
  obtain ⟨e, he⟩ := exists_saddle_equiv (equiv_rep P.𝔐 (y := z) rfl)
  exact (xiM_congr _ _ e fun c => Or.inl (he c)).symm

lemma xiSad_closedBall (Y : P.𝔐.Stratum) (L : ℝ) :
    xiSad P Y (Metric.closedBall 0 L) = (sadN P.𝔐 Y L : ℝ≥0∞) := xiM_closedBall _ L

/-- `Y ↦ ξ^sc_Y(E)` is a Borel function on the stratum -/
theorem measurable_xiSad (P : StratumPt g κ) {E : Set ℂ}
    (hE : MeasurableSet E) : Measurable fun Y : P.𝔐.Stratum => xiSad P Y E := by
  have : LocallyCompactSpace (unitAreaLocus P.A) := locallyCompact_unitArea g κ P.A
  have : T2Space P.𝔐.Stratum := t2Space_stratum P.cover.toCoverGeom
  have : Nonempty (unitAreaLocus P.A) := ⟨P.x⟩
  obtain ⟨s, hs, h1⟩ :=
    Sat21.exists_borel_section P.cover.toCoverGeom.deckQuotient.isProperMap
  have h2 : (fun Y : P.𝔐.Stratum => xiSad P Y E) =
      fun Y => xiM (Saddle.vec (α := P.𝔐.α (s Y : P.X))) E := funext fun Y => by
    rw [← xiSad_proj, h1 Y (P.𝔐.isQuotientMap_proj.surjective Y)]
  rw [h2]
  exact (measurable_xi_saddle (saddleContinuity P.𝔐) hE).comp hs

/-- **`Y ↦ N^sc_Y(L)` is a Borel function on the stratum** -/
theorem measurable_sadN (P : StratumPt g κ) (L : ℝ) :
    Measurable fun Y : P.𝔐.Stratum => (sadN P.𝔐 Y L : ℝ≥0∞) := by
  simpa only [xiSad_closedBall] using
    measurable_xiSad P (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := L)).measurableSet

/-- **the Siegel–Veech formula for saddle connections and every Borel set** `E` of the plane:
`∫ ξ^sc_Y(E) dμ_X(Y) = c_sc(μ_X) · area(E)` -/
theorem IsMuX.mean_xiSad (hν : IsMuX P ν) (E : Set ℂ)
    (hE : MeasurableSet E) : ∫⁻ Y, xiSad P Y E ∂ν = csc ν * volume E := by
  have i1 := hν.isProbabilityMeasure
  have i2 := hν.ergodic.1
  have hA := hν.saddles
  have hinv : ∀ h : SL(2, ℝ), MeasurePreserving (fun Y : P.𝔐.Stratum => h • Y) ν ν := fun h =>
    ⟨P.𝔐.measurable_const_smul_stratum h, Measure.ext fun s hs => by
      rw [Measure.map_apply (P.𝔐.measurable_const_smul_stratum h) hs]
      exact i2.measure_preimage_smul h hs⟩
  have hon : ∀ (Y : P.𝔐.Stratum) E, xiOn univ
      (fun Y : P.𝔐.Stratum => Saddle.vec (α := P.𝔐.α (rep P.𝔐 Y : P.X))) Y E = xiSad P Y E :=
    fun Y E => by rw [xiOn, ite_eq_left (mem_univ Y)]; rfl
  have hball : ∀ L : ℝ, 0 < L → ∫⁻ Y, xiSad P Y (Metric.closedBall 0 L) ∂ν =
      ENNReal.ofReal (π * L ^ 2) * csc ν := fun L hL => by
    rw [← hA.mean L hL]; exact lintegral_congr fun Y => xiSad_closedBall Y L
  have hW : ∫⁻ Y, xiSad P Y Squeeze.window ∂ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ Y, xiSad P Y (Metric.closedBall 0 2) ∂ν) ?_
      (lintegral_mono fun Y => measure_mono fun u hu => ?_)
    · rw [hball 2 two_pos]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.lt_top.ne
    · rw [mem_closedBall_zero_iff]; exact norm_le_two_of_mem_window hu
  have key := lintegral_xiM_eq ν hinv (M := univ) (fun _ _ => by simp)
    (fun Y : P.𝔐.Stratum => Saddle.vec (α := P.𝔐.α (rep P.𝔐 Y : P.X))) (fun _ c => c.vec_ne)
    (fun Y _ h => smul_sadS P.𝔐 Y h)
    (fun E hE => by simpa only [hon] using measurable_xiSad P hE)
    (by simpa only [hon] using hW)
  simp only [hon] at key
  have h1 := key (Metric.closedBall 0 1) Metric.isClosed_closedBall.measurableSet
  rw [hball 1 one_pos, Complex.volume_closedBall] at h1
  have hπ : ENNReal.ofReal π ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have e : ENNReal.ofReal (π * 1 ^ 2) = ENNReal.ofReal 1 ^ 2 * NNReal.pi := by
    rw [one_pow, mul_one, ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le
  rw [← e, mul_comm] at h1
  simp only [one_pow, mul_one] at h1
  rw [key E hE, (ENNReal.mul_left_inj hπ ENNReal.ofReal_ne_top).1 h1]

end Stratum

/-! ### The statement for a surface -/

section Surface

variable {Z : MarkedSurface}

/-- **Counting saddle connections on individual translation surfaces.**  Let `X` be a marked
translation surface; its marked points may be regular.  Then `0 < c_sc(μ_X) < ∞`,
`N^sc_X(L) ~ π c_sc(μ_X) L²`, and `∫ N^sc_Y(L) dμ_X(Y) = π c_sc(μ_X) L²` for all `L > 0`.

`Z.Nsc L = N^sc_X(L)` is the number of saddle connections of `X` itself, `sadN P.𝔐 y L = N^sc_Y(L)`
for a point `y` of the stratum, and `csc ν = c_sc(ν)` is defined by
`π c_sc(ν) = ∫ N^sc_Y(1) dν(Y)`.  The marked points are labelled here; for the stratum without
labels see `saddle_connections_unlabelled`.  This is the first part of Theorem 1.6, which the paper
has from version 21 on; the proof is that of Theorem 1.3 (tex 294–303, 5300–5515) with saddle
connections in place of cylinders. -/
theorem saddle_connections (Z : MarkedSurface) :
    (∃ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z ∧ IsMuX P ν) ∧
    ∀ (g : ℕ) (P : StratumPt g Z.κ) (ν : Measure P.𝔐.Stratum), P.IsPt Z → IsMuX P ν →
      0 < csc ν ∧ csc ν < ⊤ ∧
      (∀ L, Z.Nsc L < ⊤) ∧
      Tendsto (fun L : ℝ => ((Z.Nsc L).toNat : ℝ) / L ^ 2) atTop
        (𝓝 (π * (csc ν).toReal)) ∧
      ∀ L : ℝ, 0 < L → ∫⁻ y, (sadN P.𝔐 y L : ℝ≥0∞) ∂ν =
        ENNReal.ofReal (π * L ^ 2) * csc ν := by
  constructor
  · obtain ⟨g, P, hP⟩ := strataFacts Z
    obtain ⟨ν, hν⟩ := exists_isMuX strataFacts P
    exact ⟨g, P, ν, hP, hν⟩
  · intro g P ν hP hν
    have h := hν.saddles
    exact ⟨h.pos, h.lt_top, Z.Nsc_lt_top,
      by simpa only [hP.count_saddles] using h.asymptotic, h.mean⟩

/-- **`c_sc(μ_X)` depends on the surface only**, not on the level cover that describes the
stratum -/
theorem csc_indep {g g' : ℕ} {P : StratumPt g Z.κ}
    {P' : StratumPt g' Z.κ} (hP : P.IsPt Z) (hP' : P'.IsPt Z) {ν : Measure P.𝔐.Stratum}
    {ν' : Measure P'.𝔐.Stratum} (h : IsMuX P ν) (h' : IsMuX P' ν') :
    csc ν = csc ν' := by
  obtain ⟨-, a1, -, a2, -⟩ := (saddle_connections Z).2 g P ν hP h
  obtain ⟨-, b1, -, b2, -⟩ := (saddle_connections Z).2 g' P' ν' hP' h'
  exact (ENNReal.toReal_eq_toReal_iff' a1.ne b1.ne).1
    (mul_left_cancel₀ Real.pi_ne_zero (tendsto_nhds_unique a2 b2))

/-- **the constant of a torus marked at its points of order dividing `n`** is `3 n⁴/π²`; for the
four points of order dividing two it is `48/π²`.  The lattice is spanned by the columns of `k`. -/
theorem csc_torsion {g n : ℕ} {k : SL(2, ℝ)} {T : ℂ → Z.T₀}
    (hZ : IsTorusN Z.β (Sat18Cnt.col k 0) (Sat18Cnt.col k 1) T n) {P : StratumPt g Z.κ}
    (hP : P.IsPt Z) {ν : Measure P.𝔐.Stratum} (hν : IsMuX P ν) :
    csc ν = ENNReal.ofReal (3 * n ^ 4 / π ^ 2) := by
  have : NeZero n := ⟨hZ.hn⟩
  obtain ⟨-, a1, -, a2, -⟩ := (saddle_connections Z).2 g P ν hP hν
  obtain ⟨ν', -, -, h3, h4⟩ := saddles_torsion n
  have h5 := (h3 k).asymptotic
  have h6 : ∀ L, torSadN n (k : Haar.Lat) L = Z.Nsc L := fun L => by
    rw [torSadN_coe, sadCount_torTSN k hZ.hn, MarkedSurface.Nsc,
      hZ.sadCount_eq (isTorus_torTS k) L]
    rfl
  simp only [h6, h4] at h5
  have h7 := mul_left_cancel₀ Real.pi_ne_zero (tendsto_nhds_unique a2 h5)
  exact (ENNReal.toReal_eq_toReal_iff' a1.ne ENNReal.ofReal_ne_top).1 h7

end Surface

end Sat19

/-! ### The stratum without the names of the marked points -/

namespace Sat21

open Moduli Sat20U Sat18 Sat18Cnt Sat19 Sec13

section Perm

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α β : TranslationStructure S₀ p₀ κ} {σ : Equiv.Perm (Fin m)}

/-- **the number of saddle connections does not depend on the names of the marked points** -/
theorem sadCount_perm (h : PIso σ α β) (L : ℝ) : sadCount α L = sadCount β L := by
  obtain ⟨f, h⟩ := h
  have h1 : SadEquiv α β f (LinearEquiv.refl ℝ ℂ) := by
    refine sadEquiv_of_iso (fun x => ⟨?_, fun hx => ?_⟩) h.smooth h.smooth_symm fun x hx v => ?_
    · rintro ⟨i, rfl⟩; exact ⟨σ i, (h.map_marked i).symm⟩
    · by_contra hx'; exact h.notMem hx' hx
    · rw [h.form x hx v, Matrix.one_mulVec]
  exact (h1.sadCount_eq_one L).symm

end Perm

section Stratum

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  (𝔐 : SurfaceModel g κ A)

/-- (D) **`N^sc_Y(L)` as a function of the point `Y` of the stratum without names** -/
noncomputable def uSad (z : UStr 𝔐) (L : ℝ) : ℕ∞ :=
  Quotient.lift (fun x : unitAreaLocus A => sadCount (𝔐.α (x : X)) L)
    (fun _ _ h => by obtain ⟨_, h⟩ := h; exact sadCount_perm h L) z

lemma uSad_forget (z : 𝔐.Stratum) (L : ℝ) : uSad 𝔐 (forget 𝔐 z) L = sadN 𝔐 z L := by
  conv_lhs => rw [← proj_rep 𝔐 z]
  rfl

end Stratum

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- `Y ↦ N^sc_Y(L)` is a Borel function on the stratum without names -/
theorem measurable_uSad (P : StratumPt g κ) (L : ℝ) :
    Measurable fun w : UStr P.𝔐 => (uSad P.𝔐 w L : ℝ≥0∞) := by
  have H := P.cover.toCoverGeom
  have := t2Space_uStr H
  have : Nonempty (unitAreaLocus P.A) := ⟨P.x⟩
  have : LocallyCompactSpace (unitAreaLocus P.A) := locallyCompact_unitArea g κ P.A
  obtain ⟨s, hs, h1⟩ := exists_borel_section (isProperMap_uproj H)
  have h2 : (fun w : UStr P.𝔐 => (uSad P.𝔐 w L : ℝ≥0∞)) =
      fun w => (sadN P.𝔐 (P.𝔐.proj (s w)) L : ℝ≥0∞) := funext fun w => by
    rw [← uSad_forget, forget_proj, h1 w ((isQuotientMap_uproj P.𝔐).surjective w)]
  rw [h2]
  exact (measurable_sadN P L).comp (P.𝔐.measurable_proj.comp hs)

/-- **Counting saddle connections on the stratum of the paper**, whose marked points have orders and
no names: `N^sc_Y(L)` is a Borel function `uSad` of the point `Y`; for the image `μ'` of `μ_X` the
constant `c_sc(μ')` is `c_sc(μ_X)`, and `0 < c_sc(μ') < ∞`, `N^sc_X(L) < ∞`,
`N^sc_X(L) ~ π c_sc(μ') L²`, `∫ N^sc_Y(L) dμ'(Y) = π c_sc(μ') L²` for all `L > 0`.  That `μ'` has
the properties of `μ_X` is `muX_forget`. -/
theorem saddle_connections_unlabelled {P : StratumPt g κ}
    {ν : Measure P.𝔐.Stratum} (hν : IsMuX P ν) :
    (∀ (y : P.𝔐.Stratum) (L : ℝ), uSad P.𝔐 (forget P.𝔐 y) L = sadN P.𝔐 y L) ∧
    (∀ L, Measurable fun y => (uSad P.𝔐 y L : ℝ≥0∞)) ∧
    ccyl (ν.map (forget P.𝔐)) (uSad P.𝔐) = csc ν ∧
    CylAsymptotics (ν.map (forget P.𝔐)) (uSad P.𝔐) (uproj P.𝔐 P.x) := by
  obtain ⟨h1, h2⟩ := (hν.saddles).of_eq (ν := ν.map (forget P.𝔐)) (N' := uSad P.𝔐)
    (x' := uproj P.𝔐 P.x) (fun L => by
      rw [lintegral_map (measurable_uSad P L) (continuous_forget P.𝔐).measurable]
      simp only [uSad_forget]) fun L => uSad_forget P.𝔐 P.pt L
  exact ⟨uSad_forget P.𝔐, measurable_uSad P, h2, h1⟩

end Sat21
end RationalBilliards
