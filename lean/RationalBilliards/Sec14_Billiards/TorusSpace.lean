/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.TorusSpaceMeasure
import RationalBilliards.Strata.ConeAtlas

/-!
# Theorem 1.3 on the space of tori with one marked point

The tori `ℂ/Λ` with one marked point, as translation structures on one smooth torus, and Theorem 1.3
with its constant for them, **without hypotheses**:

* `TorMap P`: `P : ℂ → T` is the quotient map by a lattice; `TorMap.atlas`: its local inverses are a
  flat atlas; `TorMap.ts`: the translation structure on `T`, for the smooth structure of another
  such map;
* `Tor`: the smooth torus `ℝ²/ℤ²`; `torP g`: the quotient map `ℂ → Tor` whose period lattice is
  spanned by the columns of `g ∈ SL(2, ℝ)`; `torTS g`: the translation structure;
* `isTorus_torTS`: this is the torus of the lattice in the sense of `IsTorus`;
* **`theorem_1_3_tori`**: there is an `SL(2, ℝ)`-invariant probability measure on
  `SL(2, ℝ)/SL(2, ℤ)`, and for every torus `X` with one marked point `N_X(L) ~ π c_cyl L²`,
  `∫ N_Y(L) = π c_cyl L²`, `c_cyl = 3/π²` (Theorem 1.3 in the case tex 277–278, Lemma 14.2).
-/

open Set Filter Topology Metric MeasureTheory Function Dynamics Matrix
open scoped ENNReal MatrixGroups Real Manifold

namespace RationalBilliards
namespace Sat18Cnt

open Sat18 Sat12Com

/-! ### Quotient maps of the plane by a lattice -/

section TorMap

variable {T : Type} [TopologicalSpace T]

/-- (D) `P` is the quotient map by a lattice -/
structure TorMap (P : ℂ → T) : Prop where
  cont : Continuous P
  opn : IsOpenMap P
  surj : Surjective P
  per : ∀ z w, P z = P w → ∀ u, P (z + u) = P (w + u)
  disc : ∃ ε > 0, ∀ z w, P z = P w → ‖z - w‖ < ε → z = w

namespace TorMap

variable {P : ℂ → T} (h : TorMap P)
include h

lemma exists_chart (x : T) : ∃ (z₀ : ℂ) (e : OpenPartialHomeomorph T ℂ), P z₀ = x ∧ x ∈ e.source ∧
    e x = 0 ∧ ∀ w ∈ e.source, P (z₀ + e w) = w := by
  obtain ⟨ε, hε, hd⟩ := h.disc
  obtain ⟨z₀, rfl⟩ := h.surj x
  set f : ℂ → T := fun w => P (z₀ + w) with hf
  have hinj : InjOn f (ball 0 (ε / 2)) := fun a ha b hb hab => by
    have h1 := hd _ _ hab (by
      rw [add_sub_add_left_eq_sub]
      rw [mem_ball_zero_iff] at ha hb
      linarith [norm_sub_le a b])
    exact add_left_cancel h1
  have hc : Continuous f := h.cont.comp (by fun_prop)
  have ho : IsOpenMap f := h.opn.comp (isOpenMap_add_left z₀)
  let e₀ : OpenPartialHomeomorph ℂ T := OpenPartialHomeomorph.ofContinuousOpen
    (hinj.toPartialEquiv f _) hc.continuousOn ho isOpen_ball
  have h0 : (0 : ℂ) ∈ e₀.source := mem_ball_self (by positivity)
  have h1 : e₀ 0 = P z₀ := by change P (z₀ + 0) = _; rw [add_zero]
  refine ⟨z₀, e₀.symm, rfl, ?_, ?_, fun w hw => ?_⟩
  · rw [← h1]; exact e₀.map_source h0
  · rw [← h1]; exact e₀.left_inv h0
  · exact e₀.right_inv hw

/-- (D) the base point over `x` -/
noncomputable def base (x : T) : ℂ := (h.exists_chart x).choose

/-- (D) the local inverse at `x` -/
noncomputable def cht (x : T) : OpenPartialHomeomorph T ℂ := (h.exists_chart x).choose_spec.choose

lemma cht_spec (x : T) : P (h.base x) = x ∧ x ∈ (h.cht x).source ∧ h.cht x x = 0 ∧
    ∀ w ∈ (h.cht x).source, P (h.base x + h.cht x w) = w :=
  (h.exists_chart x).choose_spec.choose_spec

/-- a line in the plane is a line in every chart -/
lemma cht_near (x : T) {z : ℂ} (hz : P z ∈ (h.cht x).source) :
    ∀ᶠ w in 𝓝 z, h.cht x (P w) = w - z + h.cht x (P z) := by
  obtain ⟨ε, hε, hd⟩ := h.disc
  obtain ⟨-, -, -, h4⟩ := h.cht_spec x
  have h1 : ContinuousAt (fun w => h.cht x (P w) - (w - z)) z :=
    (((h.cht x).continuousAt hz).comp h.cont.continuousAt).sub (by fun_prop)
  have h2 := h1.eventually (ball_mem_nhds _ hε)
  filter_upwards [h2, h.cont.continuousAt.eventually ((h.cht x).open_source.mem_nhds hz)] with w a b
  have h5 : P (h.base x + h.cht x (P w)) = P (h.base x + h.cht x (P z) + (w - z)) := by
    rw [h4 _ b, h.per _ z (h4 _ hz) (w - z)]; congr 1; ring
  have h6 := hd _ _ h5 (by
    have a' : dist (h.cht x (P w) - (w - z)) (h.cht x (P z) - (z - z)) < ε := a
    rw [dist_eq_norm, sub_self, sub_zero] at a'
    rw [show h.base x + h.cht x (P w) - (h.base x + h.cht x (P z) + (w - z)) =
      h.cht x (P w) - (w - z) - h.cht x (P z) by ring]
    exact a')
  linear_combination h6

/-- (D) the flat atlas -/
noncomputable def atlas : ConeAtlas T where
  chart := h.cht
  deg _ := 1
  deg_ne _ := one_ne_zero
  mem x := (h.cht_spec x).2.1
  centre x := (h.cht_spec x).2.2.1
  compat x y w hx hy := by
    obtain ⟨z, rfl⟩ := h.surj w
    have h1 : ∀ᶠ v in 𝓝 z, h.cht x (P v) - h.cht y (P v) =
        h.cht x (P z) - h.cht y (P z) := by
      filter_upwards [h.cht_near x hx, h.cht_near y hy] with v a b
      rw [a, b]; ring
    have h2 : ∀ᶠ v in 𝓝 (P z), h.cht x v - h.cht y v = h.cht x (P z) - h.cht y (P z) :=
      h.opn.nhds_le z (eventually_map.2 h1)
    filter_upwards [h2] with v hv
    simpa only [pow_one] using hv

/-- the quotient map is smooth -/
lemma contMDiff (n : WithTop ℕ∞) :
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) T _ h.atlas.charted n P := by
  let _ := h.atlas.charted
  have _ := h.atlas.isManifold_real n
  intro z
  set x := P z with hx
  have hm : x ∈ (h.cht x).source := (h.cht_spec x).2.1
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (h.cht x).symm (h.cht x x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (mem_range_self x)))
      |>.contMDiffAt ((h.cht x).open_target.mem_nhds ((h.cht x).map_source hm))
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (fun w : ℂ => w - z + h.cht x x) z :=
    ContDiff.contMDiff (by fun_prop) z
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n
      ((h.cht x).symm ∘ fun w : ℂ => w - z + h.cht x x) z := by
    refine ContMDiffAt.comp z ?_ h2
    simpa using h1
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [h.cht_near x hm,
    h.cont.continuousAt.eventually ((h.cht x).open_source.mem_nhds hm)] with w a b
  rw [Function.comp_apply, ← a, (h.cht x).left_inv b]

end TorMap

/-- two quotient maps that differ by a smooth map of the plane have the same smooth structure -/
lemma contMDiff_id_of {P P' : ℂ → T} (h : TorMap P) (h' : TorMap P') {A : ℂ → ℂ}
    (hA : ContDiff ℝ 1 A) (hP : ∀ z, P z = P' (A z)) :
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) T _ h.atlas.charted ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) T _ h'.atlas.charted 1
      id := by
  intro x
  have hm : x ∈ (h.cht x).source := (h.cht_spec x).2.1
  have h1 : @ContMDiffAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) T _ h.atlas.charted ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ _ 1
      (h.cht x) x := by
    let _ := h.atlas.charted
    have _ := h.atlas.isManifold_real 1
    exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (mem_range_self x)))
      |>.contMDiffAt ((h.cht x).open_source.mem_nhds hm)
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun w : ℂ => A (h.base x + w) :=
    ContDiff.contMDiff (hA.comp (by fun_prop))
  have h3 := @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) T _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _
    h.atlas.charted _ _ _ 1 _ x h2.contMDiffAt h1
  have h4 := @ContMDiffAt.comp ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) T _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) ℂ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) T _
    h.atlas.charted _ h'.atlas.charted _ 1 _ x (h'.contMDiff 1 _) h3
  refine @ContMDiffAt.congr_of_eventuallyEq ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) T _ h.atlas.charted ℂ _ _ ℂ _
    𝓘(ℝ, ℂ) T _ h'.atlas.charted _ _ _ 1 h4 ?_
  filter_upwards [(h.cht x).open_source.mem_nhds hm] with w hw
  simp only [Function.comp_apply, id]
  rw [← hP, (h.cht_spec x).2.2.2 w hw]

end TorMap

/-! ### The tori -/

/-- (D) the torus `ℝ²/ℤ²` as a topological space -/
def Tor : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

instance : TopologicalSpace Tor := inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ) × _))
instance : T2Space Tor := inferInstanceAs (T2Space (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
instance : CompactSpace Tor :=
  inferInstanceAs (CompactSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
instance : ConnectedSpace Tor :=
  inferInstanceAs (ConnectedSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))

/-- (D) a column of a matrix as a vector -/
noncomputable def col (g : SL(2, ℝ)) (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => g.val i j

lemma det_eq (g : SL(2, ℝ)) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2

lemma planarBasisDet_col (g : SL(2, ℝ)) : planarBasisDet (col g 0) (col g 1) = 1 := by
  rw [planarBasisDet_def]
  change g.val 0 0 * g.val 1 1 - g.val 1 0 * g.val 0 1 = 1
  linear_combination det_eq g

/-- (D) the coordinates in the basis of the columns of `g`, as a complex number -/
noncomputable def crd (g : SL(2, ℝ)) (z : ℂ) : ℂ :=
  ⟨z.re * g.val 1 1 - z.im * g.val 0 1, z.im * g.val 0 0 - z.re * g.val 1 0⟩

/-- (D) the vector with given coordinates -/
noncomputable def vec (g : SL(2, ℝ)) (p : ℂ) : ℂ :=
  ⟨p.re * g.val 0 0 + p.im * g.val 0 1, p.re * g.val 1 0 + p.im * g.val 1 1⟩

lemma crd_vec (g : SL(2, ℝ)) (p : ℂ) : crd g (vec g p) = p := by
  apply Complex.ext <;> simp only [crd, vec]
  · linear_combination p.re * det_eq g
  · linear_combination p.im * det_eq g

lemma vec_crd (g : SL(2, ℝ)) (z : ℂ) : vec g (crd g z) = z := by
  apply Complex.ext <;> simp only [crd, vec]
  · linear_combination z.re * det_eq g
  · linear_combination z.im * det_eq g

lemma mk_eq (a b : ℝ) : (⟨a, b⟩ : ℂ) = a + b * Complex.I := by apply Complex.ext <;> simp

lemma contDiff_crd (g : SL(2, ℝ)) (n : WithTop ℕ∞) : ContDiff ℝ n (crd g) := by
  unfold crd; simp only [mk_eq]
  have h1 : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  have h3 : ContDiff ℝ n ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact (h3.comp (by fun_prop)).add ((h3.comp (by fun_prop)).mul contDiff_const)

lemma contDiff_vec (g : SL(2, ℝ)) (n : WithTop ℕ∞) : ContDiff ℝ n (vec g) := by
  unfold vec; simp only [mk_eq]
  have h1 : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  have h3 : ContDiff ℝ n ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact (h3.comp (by fun_prop)).add ((h3.comp (by fun_prop)).mul contDiff_const)

/-- (D) the quotient map of `ℝ²` -/
noncomputable def torQ (p : ℂ) : Tor := ((p.re : AddCircle (1 : ℝ)), (p.im : AddCircle (1 : ℝ)))

/-- (D) the quotient map of the plane by the lattice of the columns of `g` -/
noncomputable def torP (g : SL(2, ℝ)) (z : ℂ) : Tor := torQ (crd g z)

lemma torQ_eq {p q : ℂ} : torQ p = torQ q ↔ ∃ r : ℤ × ℤ, q = p + ⟨r.1, r.2⟩ := by
  have h1 : ∀ a b : ℝ, (a : AddCircle (1 : ℝ)) = b ↔ ∃ n : ℤ, b = a + n := fun a b => by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun n => ?_
    rw [zsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  have h2 : torQ p = torQ q ↔ (p.re : AddCircle (1 : ℝ)) = q.re ∧
      (p.im : AddCircle (1 : ℝ)) = q.im := Prod.mk_inj
  rw [h2, h1, h1]
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨(a, b), Complex.ext (by simpa using ha) (by simpa using hb)⟩
  · rintro ⟨r, hr⟩
    exact ⟨⟨r.1, by simpa using congrArg Complex.re hr⟩, r.2, by simpa using congrArg Complex.im hr⟩

lemma lat_col (g : SL(2, ℝ)) (r : ℤ × ℤ) : lat (col g 0) (col g 1) r = vec g ⟨r.1, r.2⟩ := by
  rw [lat_eq, toC_apply, toC_apply]
  apply Complex.ext <;> simp [vec, col]

lemma crd_add (g : SL(2, ℝ)) (z w : ℂ) : crd g (z + w) = crd g z + crd g w := by
  apply Complex.ext <;> simp [crd] <;> ring

lemma torP_eq (g : SL(2, ℝ)) {z w : ℂ} :
    torP g z = torP g w ↔ ∃ r : ℤ × ℤ, w = z + lat (col g 0) (col g 1) r := by
  rw [torP, torP, torQ_eq]
  refine exists_congr fun r => ?_
  rw [lat_col]
  constructor
  · intro h
    rw [← vec_crd g w, h, ← crd_vec g ⟨r.1, r.2⟩, ← crd_add, vec_crd, crd_vec]
  · rintro rfl
    rw [crd_add, crd_vec]

lemma torMap (g : SL(2, ℝ)) : TorMap (torP g) where
  cont := by
    have h1 := (contDiff_crd g 0).continuous
    exact (((AddCircle.continuous_mk' 1).comp (Complex.continuous_re.comp h1)).prodMk
      ((AddCircle.continuous_mk' 1).comp (Complex.continuous_im.comp h1)))
  opn := by
    let e : ℂ ≃ₜ ℂ := ⟨⟨crd g, vec g, vec_crd g, crd_vec g⟩, (contDiff_crd g 0).continuous,
      (contDiff_vec g 0).continuous⟩
    have h1 : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
    exact ((h1.prodMap h1).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap).comp e.isOpenMap
  surj := by
    rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨vec g ⟨a, b⟩, ?_⟩
    rw [torP, crd_vec]; rfl
  per z w h u := by
    obtain ⟨r, rfl⟩ := (torP_eq g).1 h
    exact (torP_eq g).2 ⟨r, by ring⟩
  disc := by
    set C := |g.val 0 0| + |g.val 0 1| + |g.val 1 0| + |g.val 1 1| + 1 with hC
    have h1 := abs_nonneg (g.val 0 0)
    have h2 := abs_nonneg (g.val 0 1)
    have h3 := abs_nonneg (g.val 1 0)
    have h4 := abs_nonneg (g.val 1 1)
    have hC0 : 0 < C := by linarith
    refine ⟨1 / C, by positivity, fun z w h hd => ?_⟩
    obtain ⟨r, rfl⟩ := (torP_eq g).1 h
    rw [lat_col, sub_add_cancel_left, norm_neg, lt_div_iff₀ hC0] at hd
    set l := vec g ⟨r.1, r.2⟩ with hl
    have h5 : crd g l = ⟨r.1, r.2⟩ := crd_vec g _
    have h6 : ((r.1 : ℤ) : ℝ) = l.re * g.val 1 1 - l.im * g.val 0 1 :=
      (congrArg Complex.re h5).symm
    have h7 : ((r.2 : ℤ) : ℝ) = l.im * g.val 0 0 - l.re * g.val 1 0 :=
      (congrArg Complex.im h5).symm
    have h8 := Complex.abs_re_le_norm l
    have h9 := Complex.abs_im_le_norm l
    have key : ∀ a b c d : ℝ, |a| ≤ ‖l‖ → |b| ≤ ‖l‖ → |c| + |d| ≤ C → |a * c - b * d| < 1 :=
      fun a b c d ha hb hcd => by
        calc |a * c - b * d| ≤ |a * c| + |b * d| := abs_sub _ _
          _ = |a| * |c| + |b| * |d| := by rw [abs_mul, abs_mul]
          _ ≤ ‖l‖ * |c| + ‖l‖ * |d| := by gcongr
          _ = ‖l‖ * (|c| + |d|) := by ring
          _ ≤ ‖l‖ * C := by gcongr
          _ < 1 := hd
    have h10 : r.1 = 0 := by
      have := key _ _ (g.val 1 1) (g.val 0 1) h8 h9 (by linarith)
      rw [← h6] at this
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    have h11 : r.2 = 0 := by
      have := key _ _ (g.val 0 0) (g.val 1 0) h9 h8 (by linarith)
      rw [← h7] at this
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [lat_col, h10, h11]
    apply Complex.ext <;> simp [vec]

/-- the smooth structure of the torus: the one of `ℝ²/ℤ²` -/
noncomputable instance : ChartedSpace ℂ Tor := (torMap 1).atlas.charted

instance : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) Tor := (torMap 1).atlas.isManifold_real _

/-- (D) the marked point -/
noncomputable def org : Fin 1 → Tor := fun _ => torQ 0

lemma torP_zero (g : SL(2, ℝ)) : torP g 0 = torQ 0 := by
  rw [torP]; congr 1; apply Complex.ext <;> simp [crd]

lemma crd_one (z : ℂ) : crd 1 z = z := by apply Complex.ext <;> simp [crd]

lemma torP_eq_one (g : SL(2, ℝ)) (z : ℂ) : torP g z = torP 1 (crd g z) := by
  rw [torP, torP, crd_one]

lemma torP_one_eq (g : SL(2, ℝ)) (z : ℂ) : torP 1 z = torP g (vec g z) := by
  rw [torP, torP, crd_one, crd_vec]

/-- (D) **the torus of the lattice spanned by the columns of `g`**, marked at the origin, as a
translation structure on the smooth torus `ℝ²/ℤ²` -/
noncomputable def torTS (g : SL(2, ℝ)) : TranslationStructure Tor org fun _ => 0 where
  complexCharts := (torMap g).atlas.charted
  isRiemannSurface := (torMap g).atlas.isManifold 1
  contMDiff_id_toComplex :=
    contMDiff_id_of (torMap 1) (torMap g) (contDiff_vec g 1) (torP_one_eq g)
  contMDiff_id_fromComplex :=
    contMDiff_id_of (torMap g) (torMap 1) (contDiff_crd g 1) (torP_eq_one g)
  ω := (torMap g).atlas.form
  holomorphic := (torMap g).atlas.holomorphicAt_form
  ne_zero :=
    have : Nonempty Tor := ⟨torQ 0⟩
    (torMap g).atlas.exists_form_ne
  divisor_eq := by
    let _ := (torMap g).atlas.charted
    have _ := (torMap g).atlas.isManifold_real ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact ((torMap g).atlas.translationStructure (p₀ := org) (κ := fun _ => 0)
      (fun i j _ => Subsingleton.elim i j) (fun _ => rfl) fun _ _ => rfl).divisor_eq

/-- **`torTS g` is the torus `ℂ/Λ` marked at the origin**, `Λ` the lattice of the columns -/
theorem isTorus_torTS (g : SL(2, ℝ)) : IsTorus (torTS g) (col g 0) (col g 1) (torP g) := by
  have hmd : ∀ (z v : ℂ) (t : ℝ),
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => torP g (z + s * v)) t := fun z v t => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torP 1) (crd g (z + t * v)) :=
      ((torMap 1).contMDiff 1).mdifferentiable one_ne_zero _
    have h2 : DifferentiableAt ℝ (fun s : ℝ => crd g (z + s * v)) t :=
      ((contDiff_crd g 1).differentiable one_ne_zero _).comp t
        (((Complex.ofRealCLM.differentiableAt).mul_const v).const_add z)
    have h3 := h1.comp t h2.mdifferentiableAt
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun s => torP_eq_one g _)
  refine ⟨by rw [planarBasisDet_col]; exact one_ne_zero, (torMap g).cont, (torMap g).surj,
    fun z w => torP_eq g, ?_, hmd, fun z v t => ?_⟩
  · rw [torP_zero]; exact range_const
  · set h := torMap g
    set γ : ℝ → Tor := fun s => torP g (z + s * v) with hγ
    set x := γ t with hx
    have hm : x ∈ (h.cht x).source := (h.cht_spec x).2.1
    have hc : h.cht x ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 Tor _
        (torTS g).complexCharts :=
      @IsManifold.subset_maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 Tor _ h.atlas.charted
        (h.atlas.isManifold 1) _ (mem_range_self x)
    obtain ⟨w', hw', hη⟩ := exists_vel_chart (torTS g) hc (hmd z v t) hm
    have h1 : HasDerivAt (fun s : ℝ => h.cht x (γ s)) v t := by
      have h2 : HasDerivAt (fun s : ℝ => z + s * v - (z + t * v) + h.cht x x) v t := by
        have h3 := ((((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z).sub_const
          (z + t * v)).add_const (h.cht x x)
        simpa using h3
      refine h2.congr_of_eventuallyEq ?_
      have h4 : ContinuousAt (fun s : ℝ => z + s * v) t := by fun_prop
      exact h4.eventually (h.cht_near x (z := z + t * v) hm)
    have h5 := hη (torTS g).ω
    rw [formVel_ω, hw'.unique h1] at h5
    have h6 := h.atlas.coeff_form x (z := h.cht x x) ((h.cht x).map_source hm)
    change pathVelocity (torTS g) γ t = _
    rw [h5]
    refine (congrArg (· * v) h6).trans ?_
    change ((1 : ℕ) : ℂ) * (h.cht x x) ^ 0 * v = v
    simp

/-! ### Theorem 1.3 -/

lemma latSet_act (g h : SL(2, ℝ)) : planarLatticeSet (col (g * h) 0) (col (g * h) 1) =
    sl2PlanarAct g '' planarLatticeSet (col h 0) (col h 1) := by
  rw [planarLatticeSet_def, planarLatticeSet_def, ← range_comp]
  congr 1; funext r
  ext i
  fin_cases i <;>
    simp [planarLatticeVec, sl2PlanarAct, col, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma latSet_le (g : SL(2, ℝ)) {δ : SL(2, ℝ)} (hδ : δ ∈ specialLinearIntSubgroup 2) :
    planarLatticeSet (col (g * δ) 0) (col (g * δ) 1) ⊆ planarLatticeSet (col g 0) (col g 1) := by
  obtain ⟨d, rfl⟩ := hδ
  rw [planarLatticeSet_def, planarLatticeSet_def]
  rintro _ ⟨r, rfl⟩
  refine ⟨(d.val 0 0 * r.1 + d.val 0 1 * r.2, d.val 1 0 * r.1 + d.val 1 1 * r.2), ?_⟩
  ext i
  fin_cases i <;> simp [planarLatticeVec, col, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma latSet_mul (g : SL(2, ℝ)) {δ : SL(2, ℝ)} (hδ : δ ∈ specialLinearIntSubgroup 2) :
    planarLatticeSet (col (g * δ) 0) (col (g * δ) 1) = planarLatticeSet (col g 0) (col g 1) := by
  refine (latSet_le g hδ).antisymm ?_
  have := latSet_le (g * δ) (inv_mem hδ)
  rwa [mul_inv_cancel_right] at this

/-- **Theorem 1.3 on the space of tori with one marked point** (tex 277–278, 294–303, Lemma 14.2).
`ν` is an `SL(2, ℝ)`-invariant probability measure on `SL(2, ℝ)/SL(2, ℤ)`; the class of a matrix `g`
is the torus `torTS g` of the lattice spanned by the columns of `g`, marked at the origin
(`s` chooses a matrix in each class).  For every such torus `0 < c_cyl < ∞`,
`∫ N_Y(L) dν(Y) = π c_cyl L²` for all `L > 0`, `N_X(L)/L² → π c_cyl`, and `c_cyl = 3/π²`. -/
theorem theorem_1_3_tori : ∃ (ν : Measure Haar.Lat) (s : Haar.Lat → SL(2, ℝ)),
    IsProbabilityMeasure ν ∧ (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧ Measurable s ∧
    (∀ y, (s y : Haar.Lat) = y) ∧
    (∀ y, IsTorus (torTS (s y)) (col (s y) 0) (col (s y) 1) (torP (s y))) ∧
    (∀ y, CylAsymptotics ν (fun y => cylCount (torTS (s y))) y) ∧
    ccyl ν (fun y => cylCount (torTS (s y))) = ENNReal.ofReal (3 / π ^ 2) := by
  obtain ⟨ν, s, hν, hinv, hs, hsy⟩ := Haar.exists_measure
  have hval : Measurable fun y => (s y).val := measurable_subtypeVal.comp hs
  have hent : ∀ i j, Measurable fun y => (s y).val i j := fun i j =>
    measurable_pi_iff.1 (measurable_pi_iff.1 hval i) j
  have hcol : ∀ j, Measurable fun y => col (s y) j := fun j =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => hent i j)
  have hT := fun y => theorem_1_3_torus (fun y => isTorus_torTS (s y))
    (fun y => by rw [planarBasisDet_col, abs_one]) (hcol 0) (hcol 1) (fun g y => by
      have h1 : ((s (g • y) : SL(2, ℝ)) : Haar.Lat) = ((g * s y : SL(2, ℝ)) : Haar.Lat) := by
        rw [hsy]; conv_lhs => rw [← hsy y]
        rfl
      have h2 := QuotientGroup.eq.1 h1.symm
      have h3 := latSet_mul (g * s y) h2
      rw [mul_inv_cancel_left] at h3
      rw [h3, latSet_act]) ν hinv y
  exact ⟨ν, s, hν, hinv, hs, hsy, fun y => isTorus_torTS _, fun y => (hT y).1,
    (hT (1 : SL(2, ℝ))).2⟩

/-- the number of cylinders depends on the lattice only -/
lemma cylCount_torTS_mul (g : SL(2, ℝ)) {δ : SL(2, ℝ)} (hδ : δ ∈ specialLinearIntSubgroup 2)
    (L : ℝ) : cylCount (torTS (g * δ)) L = cylCount (torTS g) L := by
  have h1 : planarLatticePrim (col (g * δ) 0) (col (g * δ) 1) =
      planarLatticePrim (col g 0) (col g 1) :=
    Torus.planarLatticePrim_eq_of_set_eq (by rw [planarBasisDet_col]; exact one_ne_zero)
      (by rw [planarBasisDet_col]; exact one_ne_zero) (latSet_mul g hδ)
  have h2 := (isTorus_torTS (g * δ)).two_mul_cylCount L
  rw [h1, ← (isTorus_torTS g).two_mul_cylCount L] at h2
  have a := ((isTorus_torTS (g * δ)).toNat_cylCount L).1
  have b := ((isTorus_torTS g).toNat_cylCount L).1
  lift cylCount (torTS (g * δ)) L to ℕ using a.ne with x
  lift cylCount (torTS g) L to ℕ using b.ne with y
  have h3 : 2 * x = 2 * y := by exact_mod_cast h2
  have h4 : x = y := by omega
  rw [h4]

/-- (D) the number `N_Y(L)` on the space `SL(2, ℝ)/SL(2, ℤ)` of tori with one marked point -/
noncomputable def torCyl (y : Haar.Lat) (L : ℝ) : ℕ∞ :=
  Quotient.liftOn' y (fun g => cylCount (torTS g) L) fun a b h => by
    have h1 := cylCount_torTS_mul a (QuotientGroup.leftRel_apply.1 h) L
    rw [mul_inv_cancel_left] at h1; exact h1.symm

/-- **Theorem 1.3 for tori with one marked point** (tex 277–278, 294–303, Lemma 14.2), without a
choice of matrices and without hypotheses: for the invariant probability measure `ν` on
`SL(2, ℝ)/SL(2, ℤ)` and every `g`, the torus `X = torTS g` satisfies `N_X(L)/L² → π c_cyl(ν)`, with
`∫ N_Y(L) dν(Y) = π c_cyl(ν) L²` for all `L > 0`, and `c_cyl(ν) = 3/π²`. -/
theorem theorem_1_3_space_of_tori : ∃ ν : Measure Haar.Lat, IsProbabilityMeasure ν ∧
    (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧
    (∀ g : SL(2, ℝ), CylAsymptotics ν torCyl (g : Haar.Lat)) ∧
    ccyl ν torCyl = ENNReal.ofReal (3 / π ^ 2) := by
  obtain ⟨ν, s, h1, h2, -, h3, -, h4, h5⟩ := theorem_1_3_tori
  have h6 : torCyl = fun y => cylCount (torTS (s y)) := by
    funext y L; conv_lhs => rw [← h3 y]
    rfl
  rw [h6]
  exact ⟨ν, h1, h2, fun g => h4 g, h5⟩

end Sat18Cnt
end RationalBilliards
