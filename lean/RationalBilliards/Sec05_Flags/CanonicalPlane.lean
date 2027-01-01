/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.FlagRates
import RationalBilliards.Sec07_Leaves.InvariantLift
import RationalBilliards.Basic.SingularPlanes

/-!
# Section 5: the canonical plane field (Proposition 5.3 (i))

Let `B : PlaneBundle Ω Z ι d k` be the bundle of `k`-planes over the base `Ω`, and let `ρ` be a
`U`-invariant probability measure on the base, along which the exterior norms of the backward
transport `A (a_{-N}, x)` grow at the rates `Λ l`, with a gap `Λ (d-k-1) + Λ (d-k+1) < 2 Λ (d-k)`.

* `eq_of_backward_rates`: pointwise uniqueness.  Over a base point with the above rates, there
  is at most one plane whose backward volume decays at the minimal rate `-Λ (d-k)`
  (from `frames_eq_of_rates`).
* `exists_canonical_plane`: by Proposition 5.3 (ii) (`ae_tendsto_backward_volume`) every
  `U`-invariant lift `ν` of `ρ` is carried by the set `G₁` of the planes with this decay, over
  good base points.  The projection is injective on the Borel set `G₁`, so by the Lusin–Souslin
  theorem the images of its Borel subsets are Borel, and the inverse of the projection on
  `π '' G₁`, extended by a coordinate section, is a measurable section `F` with `F ∘ π = id`
  on `G₁`.  Hence `ν = (F ∘ π)_* ν = F_* ρ`.  A lift exists (`GrowthSetup.exists_invariant_lift`),
  so the graph measure of `F` is `U`-invariant, and `F` is `U`-equivariant.
* `ae_eq_of_map_eq`, `ae_eq_of_unique`: two measurable sections with the same graph measure
  agree almost everywhere; hence a section with a `U`-invariant graph measure is the canonical
  one.
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

namespace PlaneBundle

variable {Ω Z ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] {d k : ℕ} (B : PlaneBundle Ω Z ι d k)

/-! ### Pointwise uniqueness -/

lemma A_det_sq (g : SL(2, ℝ)) (x : Ω) : (B.A g x).det ^ 2 = 1 := by
  have hJ : B.J.det ≠ 0 := by
    intro h
    have h1 := congrArg Matrix.det B.J_orth
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have h := congrArg Matrix.det (B.A_symp g x)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  refine mul_right_cancel₀ hJ ?_
  rw [one_mul]
  nlinarith [h]

/-- **pointwise uniqueness**: two planes over the same base point whose backward volumes decay
at the minimal rate coincide, when the exterior norms of the backward transport have a gap -/
theorem eq_of_backward_rates (hkd : k ≤ d) (Λ : ℕ → ℝ)
    (hgap : 0 < k → k < d → Λ (d - k - 1) + Λ (d - k + 1) < 2 * Λ (d - k))
    {z z' : Z} (hπ : B.π z = B.π z')
    (hbase : ∀ l ≤ d, Filter.Tendsto
      (fun N : ℕ => Real.log (extNormSq l (B.A (SL2.aSL (-(N : ℝ))) (B.π z))) / (2 * N))
      Filter.atTop (nhds (Λ l)))
    (hz : Filter.Tendsto (fun N : ℕ => B.c (SL2.aSL (-(N : ℝ))) z / N) Filter.atTop
      (nhds (-Λ (d - k))))
    (hz' : Filter.Tendsto (fun N : ℕ => B.c (SL2.aSL (-(N : ℝ))) z' / N) Filter.atTop
      (nhds (-Λ (d - k)))) : z = z' := by
  have hev : ∀ w : Z, B.π w = B.π z →
      Tendsto (fun N : ℕ => B.c (SL2.aSL (-(N : ℝ))) w / N) atTop (𝓝 (-Λ (d - k))) →
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
        logJac (B.A (SL2.aSL (-(j : ℝ))) (B.π z)) (B.frame w) ≤ (-Λ (d - k) + ε) * j := by
    intro w hw h ε hε
    have h1 := h.eventually (eventually_lt_nhds (show -Λ (d - k) < -Λ (d - k) + ε by linarith))
    filter_upwards [h1, eventually_ge_atTop 1] with j hj hj1
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    rw [← hw, ← B.c_eq]
    rw [div_lt_iff₀ hj0] at hj
    exact hj.le
  obtain ⟨c, hc, hcc⟩ := frames_eq_of_rates hkd
    (T := fun j : ℕ => B.A (SL2.aSL (-(j : ℝ))) (B.π z)) (fun j => B.A_det_sq _ _) Λ hbase hgap
    (B.frame_pos z) (B.frame_pos z') (hev z rfl hz) (hev z' hπ.symm hz')
  exact B.frame_ext z z' hπ ⟨c, hc, hcc⟩

/-! ### Sections with the same graph measure -/

/-- two measurable sections with the same graph measure agree almost everywhere -/
theorem ae_eq_of_map_eq (ρ : Measure Ω) {F G : Ω → Z} (hF : Measurable F) (hG : Measurable G)
    (hπF : ∀ᵐ x ∂ρ, B.π (F x) = x) (hπG : ∀ᵐ x ∂ρ, B.π (G x) = x)
    (h : ρ.map G = ρ.map F) : ∀ᵐ x ∂ρ, G x = F x := by
  have hD : MeasurableSet {z : Z | F (B.π z) = z} :=
    measurableSet_eq_fun (hF.comp B.π_cont.measurable) measurable_id
  have h1 : ∀ᵐ z ∂(ρ.map F), F (B.π z) = z := by
    rw [ae_map_iff hF.aemeasurable hD]
    filter_upwards [hπF] with x hx
    rw [hx]
  rw [← h, ae_map_iff hG.aemeasurable hD] at h1
  filter_upwards [h1, hπG] with x hx hx'
  exact hx.symm.trans (by rw [hx'])

/-- consequence of uniqueness: a measurable section whose graph measure is `U`-invariant is the
canonical one (used for the orthogonal flag `F_i^⊥ = F_{2n-i}`, for nestedness, and for the flat
transports of the flags to negative times) -/
theorem ae_eq_of_unique (ρ : Measure Ω) [IsProbabilityMeasure ρ] {F : Ω → Z} (hF : Measurable F)
    (hπF : ∀ x, B.π (F x) = x)
    (huniq : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B.π = ρ → ν = ρ.map F)
    {G : Ω → Z} (hG : Measurable G) (hπG : ∀ᵐ x ∂ρ, B.π (G x) = x)
    (hGinv : ∀ t : ℝ, (ρ.map G).map (fun z => SL2.uSL t • z) = ρ.map G) :
    ∀ᵐ x ∂ρ, G x = F x := by
  have hprob : IsProbabilityMeasure (ρ.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hproj : (ρ.map G).map B.π = ρ := by
    rw [Measure.map_map B.π_cont.measurable hG]
    have e : B.π ∘ G =ᵐ[ρ] id := hπG
    rw [Measure.map_congr e, Measure.map_id]
  exact B.ae_eq_of_map_eq ρ hF hG (ae_of_all _ hπF) hπG (huniq _ hprob hGinv hproj)

/-! ### The canonical plane field -/

/-- **Proposition 5.3 (i)**: the canonical measurable `k`-plane field.  Every `U`-invariant
lift of `ρ` is the graph measure of `F`; in particular `F` is `U`-equivariant, and its backward
volume decays at the rate `Λ (d - k)`. -/
theorem exists_canonical_plane [StandardBorelSpace Z] [SecondCountableTopology Ω]
    (hkd : k ≤ d) (Λ : ℕ → ℝ)
    (hgap : 0 < k → k < d → Λ (d - k - 1) + Λ (d - k + 1) < 2 * Λ (d - k))
    (hrate : B.HasRate (Λ (d - k))) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hH : B.HeightBound Cb ρ)
    (hbase : ∀ᵐ x ∂ρ, ∀ l ≤ d, Filter.Tendsto
      (fun N : ℕ => Real.log (extNormSq l (B.A (SL2.aSL (-(N : ℝ))) x)) / (2 * N))
      Filter.atTop (nhds (Λ l))) :
    ∃ F : Ω → Z, Measurable F ∧ (∀ x, B.π (F x) = x) ∧
      (∀ t : ℝ, (ρ.map F).map (fun z => SL2.uSL t • z) = ρ.map F) ∧
      (∀ᵐ x ∂ρ, Filter.Tendsto (fun N : ℕ => B.c (SL2.aSL (-(N : ℝ))) (F x) / N) Filter.atTop
        (nhds (-Λ (d - k)))) ∧
      (∀ t : ℝ, ∀ᵐ x ∂ρ, F (SL2.uSL t • x) = SL2.uSL t • F x) ∧
      ∀ ν : Measure Z, IsProbabilityMeasure ν →
        (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B.π = ρ → ν = ρ.map F := by
  classical
  have hZm : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (B.act_cont g).measurable
  have hπm : Measurable B.π := B.π_cont.measurable
  -- (a) a measurable conull set of good base points
  obtain ⟨N₁, hN₁sub, hN₁meas, hN₁⟩ := exists_measurable_superset_of_null (ae_iff.1 hbase)
  obtain ⟨Ω₁, hΩ₁⟩ : ∃ Ω₁ : Set Ω, Ω₁ = N₁ᶜ := ⟨_, rfl⟩
  have hΩ₁meas : MeasurableSet Ω₁ := hΩ₁ ▸ hN₁meas.compl
  have hΩ₁base : ∀ x ∈ Ω₁, ∀ l ≤ d, Tendsto
      (fun N : ℕ => Real.log (extNormSq l (B.A (SL2.aSL (-(N : ℝ))) x)) / (2 * N))
      atTop (𝓝 (Λ l)) := by
    intro x hx
    by_contra hcon
    rw [hΩ₁] at hx
    exact hx (hN₁sub hcon)
  have hΩ₁ae : ∀ᵐ x ∂ρ, x ∈ Ω₁ := by
    rw [ae_iff]
    have e : {x | x ∉ Ω₁} = N₁ := by
      rw [hΩ₁]
      ext x
      simp
    rw [e]
    exact hN₁
  -- (b) the planes of minimal backward volume over the good points
  obtain ⟨Good, hGood⟩ : ∃ Good : Set Z, Good = {z | Tendsto
      (fun N : ℕ => B.c (SL2.aSL (-(N : ℝ))) z / N) atTop (𝓝 (-Λ (d - k)))} := ⟨_, rfl⟩
  have hGoodmeas : MeasurableSet Good := by
    rw [hGood]
    exact measurableSet_tendsto (𝓝 (-Λ (d - k)))
      fun N : ℕ => (B.c_cont (SL2.aSL (-(N : ℝ)))).measurable.div_const (N : ℝ)
  have hGoodmem : ∀ z ∈ Good, Tendsto
      (fun N : ℕ => B.c (SL2.aSL (-(N : ℝ))) z / N) atTop (𝓝 (-Λ (d - k))) := by
    intro z hz
    rw [hGood] at hz
    exact hz
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : Set Z, G₁ = Good ∩ B.π ⁻¹' Ω₁ := ⟨_, rfl⟩
  have hG₁meas : MeasurableSet G₁ := hG₁ ▸ hGoodmeas.inter (hπm hΩ₁meas)
  have hinj : Set.InjOn B.π G₁ := by
    intro z hz z' hz' hzz'
    rw [hG₁] at hz hz'
    exact B.eq_of_backward_rates hkd Λ hgap hzz' (hΩ₁base _ hz.2) (hGoodmem z hz.1)
      (hGoodmem z' hz'.1)
  -- (c) the inverse of the projection on `G₁`, extended by a coordinate section
  have himg : ∀ E : Set Z, MeasurableSet E → MeasurableSet (B.π '' (G₁ ∩ E)) := fun E hE =>
    (hG₁meas.inter hE).image_of_measurable_injOn hπm (hinj.mono Set.inter_subset_left)
  obtain ⟨S₀⟩ := nonempty_subsets (d := d) hkd
  obtain ⟨F, hFdef⟩ : ∃ F : Ω → Z, F = fun x =>
      if h : x ∈ B.π '' G₁ then Classical.choose h else B.sec S₀ x := ⟨_, rfl⟩
  have hFin : ∀ x (h : x ∈ B.π '' G₁), F x ∈ G₁ ∧ B.π (F x) = x := by
    intro x h
    rw [hFdef]
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hFout : ∀ x, x ∉ B.π '' G₁ → F x = B.sec S₀ x := by
    intro x h
    rw [hFdef]
    simp only [h, ↓reduceDIte]
  have hFspec : ∀ z ∈ G₁, F (B.π z) = z := fun z hz =>
    hinj (hFin _ ⟨z, hz, rfl⟩).1 hz (hFin _ ⟨z, hz, rfl⟩).2
  have hFπ : ∀ x, B.π (F x) = x := by
    intro x
    by_cases h : x ∈ B.π '' G₁
    · exact (hFin x h).2
    · rw [hFout x h, B.π_sec]
  have hFpre : ∀ E : Set Z, F ⁻¹' E =
      B.π '' (G₁ ∩ E) ∪ ((B.π '' G₁)ᶜ ∩ (B.sec S₀) ⁻¹' E) := by
    intro E
    ext x
    by_cases h : x ∈ B.π '' G₁
    · constructor
      · intro hx
        exact Or.inl ⟨F x, ⟨(hFin x h).1, hx⟩, (hFin x h).2⟩
      · rintro (⟨w, ⟨hw, hwE⟩, rfl⟩ | ⟨hx, -⟩)
        · change F (B.π w) ∈ E
          rw [hFspec w hw]
          exact hwE
        · exact absurd h hx
    · constructor
      · intro hx
        refine Or.inr ⟨h, ?_⟩
        change B.sec S₀ x ∈ E
        rw [← hFout x h]
        exact hx
      · rintro (⟨w, ⟨hw, -⟩, rfl⟩ | ⟨-, hx⟩)
        · exact absurd ⟨w, hw, rfl⟩ h
        · change F x ∈ E
          rw [hFout x h]
          exact hx
  have hFmeas : Measurable F := by
    intro E hE
    rw [hFpre E]
    exact (himg E hE).union
      (((Set.inter_univ G₁ ▸ himg Set.univ MeasurableSet.univ).compl).inter
        (B.sec_meas S₀ hE))
  -- (d) every invariant lift is carried by `G₁`, hence is the graph measure of `F`
  have hGoodae : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B.π = ρ → ∀ᵐ z ∂ν, z ∈ Good := by
    intro ν hν hνU hνρ
    rw [hGood]
    exact B.ae_tendsto_backward_volume (Λ (d - k)) hrate Cb hCb ρ hH ν hνU hνρ
  have huniq : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B.π = ρ → ν = ρ.map F := by
    intro ν hν hνU hνρ
    have h1 : ∀ᵐ z ∂ν, B.π z ∈ Ω₁ := by
      have h := hΩ₁ae
      rw [← hνρ] at h
      exact (ae_map_iff hπm.aemeasurable hΩ₁meas).1 h
    have h2 : F ∘ B.π =ᵐ[ν] id := by
      filter_upwards [hGoodae ν hν hνU hνρ, h1] with z hz hz'
      exact hFspec z (hG₁ ▸ ⟨hz, hz'⟩)
    rw [← hνρ, Measure.map_map hFmeas hπm, Measure.map_congr h2, Measure.map_id]
  -- (e) there is an invariant lift
  have hν₀prob : IsProbabilityMeasure (ρ.map (B.sec S₀)) :=
    (Measure.isProbabilityMeasure_map_iff (B.sec_meas S₀).aemeasurable).2 inferInstance
  have hν₀ : (ρ.map (B.sec S₀)).map B.π = ρ := by
    rw [Measure.map_map hπm (B.sec_meas S₀)]
    have e : B.π ∘ B.sec S₀ = id := funext fun x => B.π_sec S₀ x
    rw [e, Measure.map_id]
  have hρf : ∫⁻ x, B.fΩ B.a₀ x ∂ρ ≠ ∞ := by
    have h := hH 0 B.a₀
    have e : (fun x : Ω => SL2.aSL (-((0 : ℕ) : ℝ)) • x) = id := by
      funext x
      simp [SL2.aSL_zero]
    rw [e, Measure.map_id] at h
    exact ne_top_of_le_ne_top (hCb _) h
  obtain ⟨ν, hν, hνU, hνρ⟩ := B.toGrowthSetup.exists_invariant_lift B.actΩ_meas B.π B.π_cont
    B.π_eq (B.fΩ B.a₀) (B.fΩ_meas _) (B.f_eq _) ρ hρ hρf (ρ.map (B.sec S₀)) hν₀
  have hνF : ν = ρ.map F := huniq ν hν hνU hνρ
  have hFU : ∀ t : ℝ, (ρ.map F).map (fun z => SL2.uSL t • z) = ρ.map F := fun t => by
    rw [← hνF]
    exact hνU t
  refine ⟨F, hFmeas, hFπ, hFU, ?_, ?_, huniq⟩
  · have h := hGoodae ν hν hνU hνρ
    rw [hνF] at h
    filter_upwards [(ae_map_iff hFmeas.aemeasurable hGoodmeas).1 h] with x hx
    exact hGoodmem _ hx
  -- (f) equivariance
  · intro t
    obtain ⟨G, hGdef⟩ : ∃ G : Ω → Z, G = fun x => SL2.uSL (-t) • F (SL2.uSL t • x) := ⟨_, rfl⟩
    have hGmeas : Measurable G := by
      have h := (hZm (SL2.uSL (-t))).comp (hFmeas.comp (B.actΩ_meas (SL2.uSL t)))
      simp only [Function.comp_def] at h
      rw [hGdef]
      exact h
    have hGπ : ∀ x, B.π (G x) = x := by
      intro x
      rw [hGdef]
      simp only [B.π_eq, hFπ, ← mul_smul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, one_smul]
    have hGmap : ρ.map G = ρ.map F := by
      have e : G = (fun z : Z => SL2.uSL (-t) • z) ∘ F ∘ fun x : Ω => SL2.uSL t • x := by
        rw [hGdef]
        rfl
      rw [e, ← Measure.map_map (hZm _) (hFmeas.comp (B.actΩ_meas _)),
        ← Measure.map_map hFmeas (B.actΩ_meas _), hρ t, hFU (-t)]
    filter_upwards [B.ae_eq_of_map_eq ρ hFmeas hGmeas (ae_of_all _ hFπ) (ae_of_all _ hGπ) hGmap]
      with x hx
    rw [← hx, hGdef]
    simp only [← mul_smul, SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero, one_smul]

end PlaneBundle

end RationalBilliards
