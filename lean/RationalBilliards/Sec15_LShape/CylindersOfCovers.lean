/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.CylindersOfTripleCover
import RationalBilliards.Sec14_Billiards.CylindersPersistDistinct
import RationalBilliards.Sec15_LShape.StructureOnCover

/-!
# The cylinders of an unbranched cyclic cover of a marked surface

Lemma 15.14, "Lifting cylinders" (tex 6130–6148), for translation structures and covering maps:
"If `χ(γ) = 0`, the preimage of `𝒞` in `Z_χ` consists of `p` cylinders of the same circumference.
Otherwise it is a single cylinder, of `p` times the circumference. … Every periodic leaf of `Z_χ`
projects to a periodic leaf of `Z`, so the list is exhaustive."

* `Pulls b α f l`: `f` is a local homeomorphism with `f^* α = l b` that takes the marked points, and
  no others, to marked points;
* `Core 𝓛 c`: a parametrized strip of the cylinder `c` and a point of it, so a chosen core curve
  `Core.loop`;
* `Core.Mon f M`, `Core.exists_mon`: the lifts of the core curve move the end by `M ∈ ℤ/p`;
* **`ncard_cover`**: the number of cylinders of the cover of circumference at most `R / l` is
  `p #{c : M c = 0, |c| ≤ R} + #{c : M c ≠ 0, |c| ≤ R / p}`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold ENNReal Real

namespace RationalBilliards
namespace Sat22

open Sat11Top Sat12Com Sat13 Sec13 Sat18Cnt

set_option linter.unusedSectionVars false

variable {E S₀ : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E] [ConnectedSpace E]
  [ChartedSpace ℂ E] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) E]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m m' : ℕ}
  {q : Fin m' → E} {p₀ : Fin m → S₀} {κ' : Fin m' → ℕ} {κ : Fin m → ℕ}
  {b : TranslationStructure E q κ'} {α : TranslationStructure S₀ p₀ κ}
  {f : E → S₀} {l : ℝ} {𝓛' : FlatLoc E (range q)} {𝓛 : FlatLoc S₀ (range p₀)}

/-- (D) `f` pulls the form of `α` back to `l` times the form of `b` -/
structure Pulls (b : TranslationStructure E q κ') (α : TranslationStructure S₀ p₀ κ) (f : E → S₀)
    (l : ℝ) : Prop where
  pos : 0 < l
  continuous : Continuous f
  marked : f ⁻¹' range p₀ = range q
  diff : ∀ x, x ∉ range q → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  form : ∀ x, x ∉ range q → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
    α.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = l * b.complexCovector x v

namespace Pulls

variable (h : Pulls b α f l)
include h

lemma ne : (l : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'

lemma notMem {x : E} (hx : x ∉ range q) : f x ∉ range p₀ := fun hf => hx (h.marked ▸ hf)

lemma notMem' {x : E} (hx : f x ∉ range p₀) : x ∉ range q := fun hq => hx (by
  rw [← h.marked] at hq; exact hq)

/-- a primitive downstairs, divided by `l`, is a primitive upstairs -/
lemma prim_up {P : S₀ → ℂ} {x : E} (hx : x ∉ range q)
    (hP : IsPrimAt α P (f x)) : IsPrimAt b (fun y => (l : ℂ)⁻¹ * P (f y)) x := by
  obtain ⟨L, hL, hLv⟩ := hP
  have h1 := HasMFDerivAt.comp x hL (h.diff x hx).hasMFDerivAt
  have e : (fun y => (l : ℂ)⁻¹ * P (f y)) = (l⁻¹ : ℝ) • (P ∘ f) := by
    ext y; simp
  rw [e]
  refine ⟨_, h1.const_smul l⁻¹, fun v => ?_⟩
  show (l⁻¹ : ℝ) • L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = _
  rw [hLv, h.form x hx v, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ h.ne]

/-- flat coordinates go down with a factor `l` -/
lemma sol_down (h𝓛' : IsNatural b 𝓛') (h𝓛 : IsNatural α 𝓛)
    {T : Type*} [TopologicalSpace T] {e : T → E} {Φ : T → ℂ} {t : T} (hs : Sol 𝓛' e Φ t) :
    Sol 𝓛 (fun s => f (e s)) (fun s => (l : ℂ) * Φ s) t := by
  obtain ⟨P, -, hP⟩ := exists_c1_prim α (f (e t))
  have h1 : ∀ᶠ y in 𝓝 (e t), IsPrimAt b (fun y => (l : ℂ)⁻¹ * P (f y)) y := by
    filter_upwards [h.continuous.continuousAt.eventually hP,
      (finite_range q).isClosed.isOpen_compl.mem_nhds hs.notMem] with y h1 h2
    exact h.prim_up h2 h1
  refine sol_of_prim h𝓛 (h.continuous.continuousAt.comp hs.cont) (h.notMem hs.notMem) hP ?_
  filter_upwards [prim_of_sol h𝓛' hs h1] with s hs'
  rw [← mul_sub, ← hs', ← mul_sub, mul_inv_cancel_left₀ h.ne]

/-- flat coordinates of a lift -/
lemma sol_up (h𝓛' : IsNatural b 𝓛') (h𝓛 : IsNatural α 𝓛)
    {T : Type*} [TopologicalSpace T] {e : T → E} {Φ : T → ℂ} {t : T} (hc : ContinuousAt e t)
    (hs : Sol 𝓛 (fun s => f (e s)) Φ t) :
    Sol 𝓛' e (fun s => (l : ℂ)⁻¹ * Φ s) t := by
  obtain ⟨P, -, hP⟩ := exists_c1_prim α (f (e t))
  have hreg : e t ∉ range q := h.notMem' hs.notMem
  have h1 : ∀ᶠ y in 𝓝 (e t), IsPrimAt b (fun y => (l : ℂ)⁻¹ * P (f y)) y := by
    filter_upwards [h.continuous.continuousAt.eventually hP,
      (finite_range q).isClosed.isOpen_compl.mem_nhds hreg] with y h1 h2
    exact h.prim_up h2 h1
  refine sol_of_prim h𝓛' hc hreg h1 ?_
  filter_upwards [prim_of_sol h𝓛 hs hP] with s hs'
  rw [← mul_sub, ← mul_sub, hs']

/-- a strip goes down to a strip -/
lemma str_down (h𝓛' : IsNatural b 𝓛') (h𝓛 : IsNatural α 𝓛) {w : ℂ} {D : ℂ → E} {A B : ℝ}
    (hD : Str 𝓛' w D A B) : Str 𝓛 ((l : ℂ) * w) (fun z => f (D z)) A B :=
  ⟨fun z k1 k2 => (h.sol_down h𝓛' h𝓛 (hD.sol z k1 k2)).congr_coord 0
    (Eventually.of_forall fun s => by ring), fun z k1 k2 => congrArg f (hD.per z k1 k2)⟩

end Pulls

/-! ### Strips downstairs -/

section Down

/-- **a strip that meets a cylinder in its direction lies in it** -/
theorem strip_subset (h𝓛 : IsNatural α 𝓛) {u : ℂ} (hu : u ≠ 0) {G : ℂ → S₀} {A B : ℝ}
    (hS : Str 𝓛 u G A B) {ζ : ℂ} (h1 : A < ζ.im) (h2 : ζ.im < B) {c : Cylinder α}
    (hc : G ζ ∈ c.band) {r : ℝ} (hr : r ≠ 0) (hcr : c.vec = r * u) :
    ∀ z : ℂ, A < z.im → z.im < B → G z ∈ c.band := by
  obtain ⟨k, hk, hcore⟩ := hS.exists_primitive h𝓛 hu h1 h2
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set v := u / k with hv
  have hv0 : v ≠ 0 := div_ne_zero hu hkC
  have hpar : c.vec = ((r * k : ℝ) : ℂ) * v := by
    rw [hcr, hv]; push_cast; field_simp
  have hcv : c.vec = v ∨ c.vec = -v := by
    have hcc := (c.band_eq hc).1
    rcases lt_or_gt_of_ne hr with hr' | hr'
    · right
      have h3 : -c.vec = ((-(r * k) : ℝ) : ℂ) * v := by rw [hpar]; push_cast; ring
      have h4 := vec_unique h𝓛 (v := v) (v' := -c.vec) (r := -(r * k))
        (by rw [neg_pos]; exact mul_neg_of_neg_of_pos hr' hkR) h3 hcore
        (by rw [core_neg]; exact hcc)
      rw [h4, neg_neg]
    · left
      exact (vec_unique h𝓛 (v := v) (v' := c.vec) (r := r * k) (by positivity) hpar hcore
        hcc).symm
  obtain ⟨γ, hγ, hγ0⟩ := hcore
  have hline : ∀ t : ℝ, γ (k * t) = G (ζ + t) := fun t =>
    Sol.eqOn (𝓛 := 𝓛) (e₁ := fun t : ℝ => γ (k * t)) isPreconnected_univ
      (fun t _ => (Sol.comp (g := fun t : ℝ => (k : ℝ) * t) (t' := t)
        (sol_of_geo h𝓛 hγ.toIsGeo (k * t)) (by fun_prop)).congr_coord
          (Ψ := fun t : ℝ => (t : ℂ) * u) 0
          (Eventually.of_forall fun s => by
            simp only [Function.comp_apply, hv]; push_cast; field_simp; ring))
      (fun t _ => hS.line h1 h2 t) (mem_univ 0) (by simpa using hγ0) (mem_univ t)
  have hper0 : G (ζ + ((k : ℝ)⁻¹ : ℝ)) = G ζ := by
    rw [← hline, mul_inv_cancel₀ hkR.ne']
    have h3 : γ (0 + 1) = γ 0 := hγ.periodic 0
    rw [← hγ0, ← h3, zero_add]
  have him : ∀ z : ℂ, (z / k).im = z.im / k := fun z => by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
  have hin : ∀ z : ℂ, k * A < z.im → z.im < k * B → A < (z / k).im ∧ (z / k).im < B := by
    intro z k1 k2
    rw [him, lt_div_iff₀ hkR, div_lt_iff₀ hkR]
    constructor <;> linarith
  have hS' : Str 𝓛 v (fun z => G (z / k)) (k * A) (k * B) := by
    refine ⟨fun z k1 k2 => ?_, fun z k1 k2 => ?_⟩
    · obtain ⟨j1, j2⟩ := hin z k1 k2
      refine (Sol.comp (g := fun z : ℂ => z / k) (t' := z) (hS.sol _ j1 j2)
        (by fun_prop)).congr_coord 0 (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply, hv]; field_simp; ring
    · obtain ⟨j1, j2⟩ := hin z k1 k2
      show G ((z + 1) / k) = G (z / k)
      rw [show (z + 1) / (k : ℂ) = z / k + ((k : ℝ)⁻¹ : ℝ) by push_cast; field_simp]
      exact hS.eq_add (z₀ := ζ) ⟨h1, h2, by simpa using h1, by simpa using h2⟩ hper0
        ⟨j1, j2, by simpa using j1, by simpa using j2⟩
  have hup : ∀ z : ℂ, A < z.im → z.im < B → k * A < ((k : ℂ) * z).im ∧ ((k : ℂ) * z).im < k * B :=
    fun z h1 h2 => by
      rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
      exact ⟨mul_lt_mul_of_pos_left h1 hkR, mul_lt_mul_of_pos_left h2 hkR⟩
  have hk1 : ∀ z : ℂ, G ((k : ℂ) * z / k) = G z := fun z => by rw [mul_div_cancel_left₀ _ hkC]
  have hcore' : G ((k : ℂ) * ζ / k) ∈ core α v := by rw [hk1]; exact ⟨γ, hγ, hγ0⟩
  obtain ⟨a1, a2⟩ := hup ζ h1 h2
  have hon := hS'.once_of_core h𝓛 a1 a2 hcore'
  intro z k1 k2
  obtain ⟨b1, b2⟩ := hup z k1 k2
  have := hS'.subset_band' c hcv (fun z k1 k2 => hS'.subset_core h𝓛 hv0 a1 a2 hon k1 k2)
    a1 a2 (by simp only [hk1]; exact hc) b1 b2
  simpa only [hk1] using this

/-- **two cylinders with parallel vectors and a common point are equal** -/
theorem eq_of_parallel (h𝓛 : IsNatural α 𝓛) {c₁ c₂ : Cylinder α} {r : ℝ} (hr : r ≠ 0)
    (hpar : c₂.vec = r * c₁.vec) {x : S₀} (b1 : x ∈ c₁.band) (b2 : x ∈ c₂.band) : c₁ = c₂ := by
  have g1 := (c₁.band_eq b1).1
  have g2 := (c₂.band_eq b2).1
  refine Cylinder.eq_of_mem (v := c₁.vec) (Or.inl rfl) ?_ b1 b2
  rcases lt_or_gt_of_ne hr with hq' | hq'
  · right
    have h4 := vec_unique h𝓛 (v := c₁.vec) (v' := -c₂.vec) (r := -r) (neg_pos.2 hq')
      (by rw [hpar]; push_cast; ring) g1 (by rw [core_neg]; exact g2)
    rw [h4, neg_neg]
  · left
    exact (vec_unique h𝓛 (v := c₁.vec) (v' := c₂.vec) hq' hpar g1 g2).symm

end Down

/-! ### Lifts of a cylinder -/

/-- (D) the cylinder `c` as the image of a strip, with a chosen line `im z = im ζ`; the core curve
is `t ↦ D (ζ + t)` -/
structure Core (𝓛 : FlatLoc S₀ (range p₀)) (c : Cylinder α) where
  /-- the strip -/
  D : ℂ → S₀
  /-- its lower side -/
  A : ℝ
  /-- its upper side -/
  B : ℝ
  /-- a point -/
  ζ : ℂ
  str : Str 𝓛 c.vec D A B
  once : ∀ z : ℂ, A < z.im → z.im < B → Once D z
  mem : ∀ z : ℂ, A < z.im → z.im < B → D z ∈ c.band
  sur : ∀ x ∈ c.band, ∃ z : ℂ, A < z.im ∧ z.im < B ∧ D z = x
  h1 : A < ζ.im
  h2 : ζ.im < B

theorem exists_core [Nonempty (Fin m)] (h𝓛 : IsNatural α 𝓛) (c : Cylinder α) :
    Nonempty (Core 𝓛 c) := by
  obtain ⟨D, A, B, h, h1, h2, h3, h4, -, -⟩ := c.exists_param h𝓛
  exact ⟨⟨D, A, B, ⟨0, (A + B) / 2⟩, h1, h2, h3, h4, by simp; linarith, by simp; linarith⟩⟩

namespace Core

variable {c : Cylinder α} (K : Core 𝓛 c)

/-- (D) the strip as a set -/
def S : Set ℂ := {z | K.A < z.im ∧ z.im < K.B}

lemma convex_S : Convex ℝ K.S := convex_strip _ _
lemma isOpen_S : IsOpen K.S := (isOpen_lt continuous_const Complex.continuous_im).inter
  (isOpen_lt Complex.continuous_im continuous_const)
lemma ζ_mem : K.ζ ∈ K.S := ⟨K.h1, K.h2⟩
lemma add_mem {z : ℂ} (hz : z ∈ K.S) (t : ℝ) : z + t ∈ K.S := by
  simpa [S] using hz

/-- (D) the core curve -/
def loop (t : ℝ) : S₀ := K.D (K.ζ + t)

lemma continuous_loop : Continuous K.loop :=
  K.str.continuousOn.comp_continuous (by fun_prop) fun t => K.add_mem K.ζ_mem t

lemma loop_one : K.loop 1 = K.loop 0 := by
  have := K.str.per K.ζ K.h1 K.h2
  simpa [loop] using this

section Lift

variable {p : ℕ} [NeZero p] [AddAction (ZMod p) E] (hf : IsAddQuotientCoveringMap f (ZMod p))
include hf

/-- (D) `F` is a lift of the strip -/
structure IsLift (f : E → S₀) (F : ℂ → E) : Prop where
  cont : ContinuousOn F K.S
  eq : ∀ z ∈ K.S, f (F z) = K.D z

lemma exists_isLift {e : E} (he : f e = K.D K.ζ) : ∃ F, K.IsLift f F ∧ F K.ζ = e := by
  classical
  have : Nonempty K.S := ⟨⟨_, K.ζ_mem⟩⟩
  have hc : ContractibleSpace K.S := K.convex_S.contractibleSpace ⟨_, K.ζ_mem⟩
  have hl : LocallyPathConnectedSpace K.S := K.isOpen_S.locallyPathConnectedSpace
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hf.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨fun z : K.S => K.D z, K.str.continuousOn.comp_continuous continuous_subtypeVal
      fun z => z.2⟩ : C(K.S, S₀)) (a₀ := ⟨_, K.ζ_mem⟩) (e₀ := e) he
  refine ⟨fun z => if hz : z ∈ K.S then F ⟨z, hz⟩ else e, ⟨?_, fun z hz => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine F.continuous.congr fun z => ?_
    simp [z.2]
  · simp only [hz, ↓reduceDIte]
    exact congrFun h2 ⟨z, hz⟩
  · simp only [K.ζ_mem, ↓reduceDIte]; exact h1

omit hf [AddAction (ZMod p) E] in
lemma IsLift.eqOn (hf : IsCoveringMap f) {F F' : ℂ → E} (h : K.IsLift f F) (h' : K.IsLift f F')
    {z : ℂ} (hz : z ∈ K.S) (h0 : F z = F' z) : EqOn F F' K.S :=
  hf.eqOn_of_comp_eqOn K.convex_S.isPreconnected h.cont h'.cont
    (fun w hw => (h.eq w hw).trans (h'.eq w hw).symm) hz h0

lemma IsLift.vadd {F : ℂ → E} (h : K.IsLift f F) (g : ZMod p) :
    K.IsLift f fun z => g +ᵥ F z :=
  ⟨(hf.continuous_const_vadd g).comp_continuousOn h.cont, fun z hz => by
    rw [hf.map_vadd, h.eq z hz]⟩

/-- (D) the lifts of the core curve move their ends by `M` -/
def Mon (f : E → S₀) (M : ZMod p) : Prop :=
  ∀ Γ : ℝ → E, Continuous Γ → (∀ t, f (Γ t) = K.loop t) → Γ 1 = M +ᵥ Γ 0

/-- **the lifts of the core curve move their ends by one element of `ℤ/p`** -/
theorem exists_mon : ∃ M : ZMod p, K.Mon f M := by
  obtain ⟨e, he⟩ := hf.surjective (K.D K.ζ)
  obtain ⟨F, hF, h0⟩ := K.exists_isLift hf he
  let Γ₀ : ℝ → E := fun t => F (K.ζ + t)
  have hc : Continuous Γ₀ :=
    hF.cont.comp_continuous (by fun_prop) fun t => K.add_mem K.ζ_mem t
  have hl : ∀ t, f (Γ₀ t) = K.loop t := fun t => hF.eq _ (K.add_mem K.ζ_mem t)
  obtain ⟨M, hM⟩ := hf.apply_eq_iff_mem_orbit.1
    (((hl 1).trans K.loop_one).trans (hl 0).symm)
  have hM : M +ᵥ Γ₀ 0 = Γ₀ 1 := hM
  refine ⟨M, fun Γ hΓ hΓl => ?_⟩
  obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 ((hΓl 0).trans (hl 0).symm)
  have hg : g +ᵥ Γ₀ 0 = Γ 0 := hg
  have h2 : Γ = fun t => g +ᵥ Γ₀ t :=
    hf.isCoveringMap.eq_of_comp_eq hΓ ((hf.continuous_const_vadd g).comp hc)
      (funext fun t => by
        rw [comp_apply, comp_apply, hf.map_vadd, hl, hΓl]) 0 hg.symm
  rw [h2]
  show g +ᵥ Γ₀ 1 = M +ᵥ (g +ᵥ Γ₀ 0)
  rw [← hM, vadd_vadd, vadd_vadd, add_comm]

/-- a lift of the strip moves by `M` in one period -/
lemma IsLift.add_one {F : ℂ → E} (h : K.IsLift f F) {M : ZMod p} (hM : K.Mon f M) {z : ℂ}
    (hz : z ∈ K.S) : F (z + 1) = M +ᵥ F z := by
  have h1 : K.IsLift f fun z => F (z + 1) := by
    have hm : ∀ z ∈ K.S, z + 1 ∈ K.S := fun z hz => by
      simpa using K.add_mem hz 1
    exact ⟨h.cont.comp (by fun_prop) hm, fun z hz => by
      rw [h.eq _ (hm z hz), K.str.per z hz.1 hz.2]⟩
  refine IsLift.eqOn K hf.isCoveringMap h1 (h.vadd K hf M) K.ζ_mem ?_ hz
  have := hM (fun t => F (K.ζ + t))
    (h.cont.comp_continuous (by fun_prop) fun t => K.add_mem K.ζ_mem t)
    fun t => h.eq _ (K.add_mem K.ζ_mem t)
  simpa using this

lemma IsLift.add_nat {F : ℂ → E} (h : K.IsLift f F) {M : ZMod p} (hM : K.Mon f M) (n : ℕ) {z : ℂ}
    (hz : z ∈ K.S) : F (z + n) = (n : ZMod p) * M +ᵥ F z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h.add_one K hf hM (z := z + n) (by simpa using K.add_mem hz n)
    rw [Nat.cast_succ, ← add_assoc, h1, ih, vadd_vadd]
    congr 1; push_cast; ring

variable [hp : Fact p.Prime] [Nonempty (Fin m)]

open Classical in
/-- **the lift of a cylinder** (tex 6138–6140): with `k = 1` if `M = 0` and `k = p` otherwise there
is a cylinder upstairs of circumference `k |c| / l` that contains the lift `F` of the strip -/
theorem exists_up (hP : Pulls b α f l) (h𝓛' : IsNatural b 𝓛') (h𝓛 : IsNatural α 𝓛) {F : ℂ → E}
    (h : K.IsLift f F) {M : ZMod p} (hM : K.Mon f M) :
    ∃ d : Cylinder b, (∃ r : ℝ, r ≠ 0 ∧ d.vec = r * c.vec) ∧
      ‖d.vec‖ = (if M = 0 then 1 else (p : ℝ)) * ‖c.vec‖ / l ∧ ∀ z ∈ K.S, F z ∈ d.band := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = if M = 0 then 1 else p := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; split_ifs; exacts [one_pos, hp.out.pos]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hkM : (k : ZMod p) * M = 0 := by
    rw [hk]; split_ifs with h0
    · rw [h0, mul_zero]
    · rw [ZMod.natCast_self, zero_mul]
  have him : ∀ z : ℂ, ((k : ℂ) * z).im = k * z.im := fun z => by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
  have hin : ∀ z : ℂ, K.A / k < z.im → z.im < K.B / k → (k : ℂ) * z ∈ K.S := fun z h1 h2 => by
    rw [div_lt_iff₀ hkR] at h1
    rw [lt_div_iff₀ hkR] at h2
    show K.A < ((k : ℂ) * z).im ∧ ((k : ℂ) * z).im < K.B
    rw [him]; constructor <;> linarith
  set v : ℂ := (((k : ℝ) / l : ℝ) : ℂ) * c.vec with hv
  have hkl : 0 < (k : ℝ) / l := div_pos hkR hP.pos
  have hv0 : v ≠ 0 := mul_ne_zero (by exact_mod_cast hkl.ne') c.vec_ne
  have hsol : ∀ z ∈ K.S, Sol 𝓛' F (fun w => (l : ℂ)⁻¹ * (w * c.vec)) z := fun z hz =>
    hP.sol_up h𝓛' h𝓛 (h.cont.continuousAt (K.isOpen_S.mem_nhds hz))
      ((K.str.sol z hz.1 hz.2).congr (by
        filter_upwards [K.isOpen_S.mem_nhds hz] with w hw using h.eq w hw))
  have hS : Str 𝓛' v (fun z => F (k * z)) (K.A / k) (K.B / k) := by
    refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
    · refine (Sol.comp (g := fun z : ℂ => (k : ℂ) * z) (t' := z) (hsol _ (hin z h1 h2))
        (by fun_prop)).congr_coord 0 (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply, hv]; push_cast; ring
    · show F (k * (z + 1)) = F (k * z)
      rw [mul_add, mul_one, h.add_nat K hf hM k (hin z h1 h2), hkM, zero_vadd]
  have honce : ∀ z : ℂ, K.A / k < z.im → z.im < K.B / k → Once (fun z => F (k * z)) z := by
    intro z h1 h2 t ht e
    have hz := hin z h1 h2
    have e1 : F (k * z + ((k * t : ℝ) : ℂ)) = F (k * z) :=
      Eq.trans (congrArg F (by push_cast; ring)) e
    have e2 : K.D (k * z + ((k * t : ℝ) : ℂ)) = K.D (k * z) := by
      rw [← h.eq _ (K.add_mem hz _), e1, h.eq _ hz]
    have hz' := K.add_mem hz (k * t)
    obtain ⟨n, hn⟩ := K.str.injective (range_nonempty p₀) c.vec_ne K.once hz.1 hz.2 hz'.1 hz'.2
      e2.symm
    have hn' : (k : ℝ) * t = n := by exact_mod_cast add_left_cancel hn
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := by rw [← hn']; exact mul_pos hkR ht.1
      exact_mod_cast this
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
    have hnk : n < k := by
      have h3 : (n : ℝ) < k := by
        have := mul_lt_mul_of_pos_left ht.2 hkR
        rw [hn', mul_one] at this; exact_mod_cast this
      exact_mod_cast h3
    have hn0' : 0 < n := by exact_mod_cast hn0
    rw [hn'] at e1
    have e3 : F (k * z + (n : ℂ)) = F (k * z) := by simpa using e1
    rw [h.add_nat K hf hM n hz] at e3
    have h4 : (n : ZMod p) * M = 0 :=
      (isCancelVAdd_iff_eq_zero_of_vadd_eq.1 hf.isCancelVAdd) _ _ e3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 := (ZMod.natCast_eq_zero_iff n p).1 h5
      have h7 := Nat.le_of_dvd hn0' h6
      have h8 : k ≤ p := by rw [hk]; split_ifs; exacts [hp.out.pos, le_rfl]
      omega
    · rw [hk, ite_eq_left h5] at hnk; omega
  have hζ : K.A / k < (K.ζ / k).im ∧ (K.ζ / k).im < K.B / k := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
    exact ⟨div_lt_div_of_pos_right K.h1 hkR, div_lt_div_of_pos_right K.h2 hkR⟩
  have hcore : ∀ z : ℂ, K.A / k < z.im → z.im < K.B / k → F (k * z) ∈ core b v := fun z h1 h2 =>
    hS.subset_core h𝓛' hv0 hζ.1 hζ.2 (honce _ hζ.1 hζ.2) h1 h2
  let d := mkCyl hv0 (hcore _ hζ.1 hζ.2)
  have hdv : d.vec = v ∨ d.vec = -v := mkCyl_vec _ _
  refine ⟨d, ?_, ?_, fun z hz => ?_⟩
  · rcases hdv with h1 | h1
    · exact ⟨_, hkl.ne', h1⟩
    · exact ⟨-(k / l), neg_ne_zero.2 hkl.ne', by rw [h1, hv]; push_cast; ring⟩
  · have h1 : ‖d.vec‖ = ‖v‖ := by rcases hdv with h1 | h1 <;> rw [h1]; exact norm_neg _
    have h2 : (k : ℝ) = if M = 0 then 1 else (p : ℝ) := by rw [hk]; split_ifs <;> simp
    rw [h1, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hkl.le, ← h2]; ring
  · have hz' : K.A / k < (z / k).im ∧ (z / k).im < K.B / k := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
      exact ⟨div_lt_div_of_pos_right hz.1 hkR, div_lt_div_of_pos_right hz.2 hkR⟩
    have := hS.subset_band' d hdv hcore hζ.1 hζ.2 (by
      show _ ∈ (mkCyl hv0 (hcore _ hζ.1 hζ.2)).band
      rw [mkCyl_band]; exact mem_connectedComponentIn (hcore _ hζ.1 hζ.2)) hz'.1 hz'.2
    simpa only [mul_div_cancel₀ _ hkC] using this

end Lift

end Core

/-! ### The number of cylinders upstairs -/

section Count

variable {p : ℕ} [hp : Fact p.Prime] [AddAction (ZMod p) E] [Nonempty (Fin m)]
  [Nonempty (Fin m')]

open Classical in
/-- **the cylinders upstairs** (tex 6138–6143): they are the lifts `U c g`, `g ∈ ℤ/p`, of the
cylinders `c`; lifts of different cylinders are different; the `p` lifts of `c` are different if
`M c = 0`, and equal if `M c ≠ 0` -/
theorem exists_lifts (hf : IsAddQuotientCoveringMap f (ZMod p)) (hP : Pulls b α f l)
    (K : ∀ c : Cylinder α, Core 𝓛 c) (h𝓛 : IsNatural α 𝓛) {M : Cylinder α → ZMod p}
    (hM : ∀ c, (K c).Mon f (M c)) :
    ∃ U : Cylinder α → ZMod p → Cylinder b,
      (∀ c g, ‖(U c g).vec‖ = (if M c = 0 then 1 else (p : ℝ)) * ‖c.vec‖ / l) ∧
      (∀ d, ∃ c g, U c g = d) ∧
      ∀ c g c' g', U c g = U c' g' ↔ c = c' ∧ (M c = 0 → g = g') := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural b
  have hl := hP.pos
  have hlC := hP.ne
  choose e he using fun c => hf.surjective ((K c).D (K c).ζ)
  choose F hF hF0 using fun c => (K c).exists_isLift hf (he c)
  choose U hU1 hU2 hU3 using fun c g => (K c).exists_up hf hP h𝓛' h𝓛 ((hF c).vadd (K c) hf g) (hM c)
  have hin : ∀ c g, g +ᵥ F c (K c).ζ ∈ (U c g).band := fun c g => hU3 c g _ (K c).ζ_mem
  have hfin : ∀ c g, f (g +ᵥ F c (K c).ζ) = (K c).D (K c).ζ := fun c g => by
    rw [hf.map_vadd, (hF c).eq _ (K c).ζ_mem]
  -- the band upstairs goes into the band downstairs
  have hdown : ∀ c g, ∀ x ∈ (U c g).band, f x ∈ c.band := fun c g x hx => by
    obtain ⟨Kd⟩ := exists_core h𝓛' (U c g)
    obtain ⟨r, hr, hcr⟩ := hU1 c g
    obtain ⟨z₀, a1, a2, a3⟩ := Kd.sur _ (hin c g)
    obtain ⟨z, b1, b2, rfl⟩ := Kd.sur x hx
    refine strip_subset h𝓛 (mul_ne_zero hlC (U c g).vec_ne) (hP.str_down h𝓛' h𝓛 Kd.str) a1 a2
      (c := c) (r := (r * l)⁻¹) ?_ (inv_ne_zero (mul_ne_zero hr hl.ne')) ?_ z b1 b2
    · rw [a3, hfin]; exact (K c).mem _ (K c).h1 (K c).h2
    · have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
      rw [hcr]; push_cast; field_simp
  refine ⟨U, hU2, fun d => ?_, fun c g c' g' => ⟨fun h => ?_, ?_⟩⟩
  · -- every cylinder is a lift
    obtain ⟨x, hx⟩ := d.nonempty
    obtain ⟨Kd⟩ := exists_core h𝓛' d
    obtain ⟨z₀, a1, a2, rfl⟩ := Kd.sur _ hx
    have hw : (l : ℂ) * d.vec ≠ 0 := mul_ne_zero hlC d.vec_ne
    obtain ⟨k, hk, hcore⟩ := (hP.str_down h𝓛' h𝓛 Kd.str).exists_primitive h𝓛 hw a1 a2
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hv0 := div_ne_zero hw hkC
    let c := mkCyl hv0 hcore
    have hc : f (Kd.D z₀) ∈ c.band := by
      show _ ∈ (mkCyl hv0 hcore).band
      rw [mkCyl_band]; exact mem_connectedComponentIn hcore
    obtain ⟨z, b1, b2, b3⟩ := (K c).sur _ hc
    obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 (b3.symm.trans ((hF c).eq z ⟨b1, b2⟩).symm)
    have hg : g +ᵥ F c z = Kd.D z₀ := hg
    refine ⟨c, g, ?_⟩
    obtain ⟨r, hr, hcr⟩ := hU1 c g
    have hin2 : Kd.D z₀ ∈ (U c g).band := by rw [← hg]; exact hU3 c g z ⟨b1, b2⟩
    obtain ⟨s, hs, hcs⟩ : ∃ s : ℝ, s ≠ 0 ∧ c.vec = s * d.vec := by
      rcases mkCyl_vec hv0 hcore with h1 | h1
      · exact ⟨l / k, (div_pos hl hkR).ne', h1.trans (by push_cast; ring)⟩
      · exact ⟨-(l / k), neg_ne_zero.2 (div_pos hl hkR).ne', h1.trans (by push_cast; ring)⟩
    exact (eq_of_parallel h𝓛' (r := r * s) (mul_ne_zero hr hs)
      (by rw [hcr, hcs]; push_cast; ring) hx hin2).symm
  · have h1 := hdown c g _ (hin c g)
    have h2 := hdown c' g' _ (h ▸ hin c g)
    obtain ⟨r, hr, hcr⟩ := hU1 c g
    obtain ⟨r', hr', hcr'⟩ := hU1 c' g'
    have hrC : (r' : ℂ) ≠ 0 := by exact_mod_cast hr'
    have hcc : c = c' := eq_of_parallel h𝓛 (r := r / r') (div_ne_zero hr hr') (by
      have : (r : ℂ) * c.vec = r' * c'.vec := by rw [← hcr, ← hcr', h]
      push_cast
      rw [div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ hrC]) h1 h2
    subst hcc
    refine ⟨rfl, fun h0 => ?_⟩
    obtain ⟨Kd⟩ := exists_core h𝓛' (U c g)
    obtain ⟨z, a1, a2, a3⟩ := Kd.sur _ (hin c g)
    obtain ⟨z', b1, b2, b3⟩ := Kd.sur _ (h ▸ hin c g')
    have hS := hP.str_down h𝓛' h𝓛 Kd.str
    have hu : (l : ℂ) * (U c g).vec = c.vec ∨ (l : ℂ) * (U c g).vec = -c.vec := by
      have h3 := hU2 c g
      have h4 := norm_pos_iff.2 c.vec_ne
      rw [ite_eq_left h0, one_mul, hcr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        eq_div_iff hl.ne'] at h3
      have h5 : |r * l| = 1 := by
        rw [abs_mul, abs_of_pos hl]
        exact mul_right_cancel₀ h4.ne' (by linear_combination h3)
      rw [hcr, ← mul_assoc, mul_comm (l : ℂ), ← Complex.ofReal_mul]
      rcases (abs_eq zero_le_one).1 h5 with h6 | h6 <;> rw [h6] <;> simp
    have honce : ∀ w : ℂ, Kd.A < w.im → w.im < Kd.B → Once (fun z => f (Kd.D z)) w := by
      intro w k1 k2
      refine hS.once_of_core h𝓛 k1 k2 ?_
      have h4 := (c.band_eq (hdown c g _ (Kd.mem w k1 k2))).1
      rcases hu with h5 | h5 <;> rw [h5]
      · exact h4
      · rw [core_neg]; exact h4
    obtain ⟨n, hn⟩ := hS.injective (range_nonempty p₀) (mul_ne_zero hlC (U c g).vec_ne) honce
      a1 a2 b1 b2 (by rw [a3, b3, hfin, hfin])
    have h6 := Kd.str.per_int n z a1 a2
    rw [← hn, a3, b3] at h6
    exact (hf.isCancelVAdd.right_cancel _ _ _ h6).symm
  · rintro ⟨rfl, h⟩
    by_cases h0 : M c = 0
    · rw [h h0]
    · obtain ⟨r, hr, hcr⟩ := hU1 c g
      obtain ⟨r', hr', hcr'⟩ := hU1 c g'
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
      let n : ℕ := ((g' - g) * (M c)⁻¹).val
      have hn : (n : ZMod p) * M c = g' - g := by
        rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ h0]
      have hm : (K c).ζ + n ∈ (K c).S := by simpa using (K c).add_mem (K c).ζ_mem n
      have h1 := hU3 c g _ hm
      rw [(hF c).add_nat (K c) hf (hM c) n (K c).ζ_mem, hn, vadd_vadd, add_sub_cancel] at h1
      exact eq_of_parallel h𝓛' (r := r' / r) (div_ne_zero hr' hr) (by
        rw [hcr, hcr']; push_cast; field_simp) h1 (hin c g')

/-- **the number of cylinders of the cover** (tex 6143–6148) -/
theorem ncard_cover (hf : IsAddQuotientCoveringMap f (ZMod p)) (hP : Pulls b α f l)
    (K : ∀ c : Cylinder α, Core 𝓛 c) (h𝓛 : IsNatural α 𝓛) {M : Cylinder α → ZMod p}
    (hM : ∀ c, (K c).Mon f (M c)) (hfin : ∀ R, {c : Cylinder α | ‖c.vec‖ ≤ R}.Finite) (R : ℝ) :
    {d : Cylinder b | ‖d.vec‖ ≤ R / l}.Finite ∧
    {d : Cylinder b | ‖d.vec‖ ≤ R / l}.ncard =
      p * {c : Cylinder α | M c = 0 ∧ ‖c.vec‖ ≤ R}.ncard +
        {c : Cylinder α | M c ≠ 0 ∧ ‖c.vec‖ ≤ R / p}.ncard := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨U, h1, h2, h3⟩ := exists_lifts hf hP K h𝓛 hM
  have hU : ∀ c g, ‖(U c g).vec‖ ≤ R / l ↔
      (M c = 0 ∧ ‖c.vec‖ ≤ R) ∨ (M c ≠ 0 ∧ ‖c.vec‖ ≤ R / p) := fun c g => by
    rw [h1, div_le_div_iff_of_pos_right hP.pos]
    by_cases h0 : M c = 0
    · simp [h0]
    · simp [h0, le_div_iff₀' hp0]
  set A : Set (Cylinder α) := {c | M c = 0 ∧ ‖c.vec‖ ≤ R}
  set B : Set (Cylinder α) := {c | M c ≠ 0 ∧ ‖c.vec‖ ≤ R / p}
  have hA : A.Finite := (hfin R).subset fun c h => h.2
  have hB : B.Finite := (hfin (R / p)).subset fun c h => h.2
  let φ : Cylinder α × ZMod p → Cylinder b := fun x => U x.1 x.2
  have e1 : {d : Cylinder b | ‖d.vec‖ ≤ R / l} =
      φ '' (A ×ˢ (univ : Set (ZMod p))) ∪ (fun c => U c 0) '' B := by
    ext d
    constructor
    · intro hd
      obtain ⟨c, g, rfl⟩ := h2 d
      rcases (hU c g).1 hd with h | h
      · exact Or.inl ⟨(c, g), ⟨h, mem_univ _⟩, rfl⟩
      · exact Or.inr ⟨c, h, (h3 _ _ _ _).2 ⟨rfl, fun h0 => absurd h0 h.1⟩⟩
    · rintro (⟨⟨c, g⟩, ⟨h, -⟩, rfl⟩ | ⟨c, h, rfl⟩)
      · exact (hU c g).2 (Or.inl h)
      · exact (hU c 0).2 (Or.inr h)
  have hfin' : (A ×ˢ (univ : Set (ZMod p))).Finite := hA.prod finite_univ
  have hdis : Disjoint (φ '' (A ×ˢ (univ : Set (ZMod p)))) ((fun c => U c 0) '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨c, g⟩, ⟨h, -⟩, rfl⟩ ⟨c', h', he⟩
    have h4 := ((h3 _ _ _ _).1 he).1
    exact h'.1 (h4 ▸ h.1)
  have hinjA : InjOn φ (A ×ˢ (univ : Set (ZMod p))) := by
    rintro ⟨c, g⟩ ⟨h, -⟩ ⟨c', g'⟩ - he
    obtain ⟨h4, h5⟩ := (h3 _ _ _ _).1 he
    exact Prod.ext h4 (h5 h.1)
  have hinjB : InjOn (fun c => U c 0) B := fun c _ c' _ he => ((h3 _ _ _ _).1 he).1
  rw [e1]
  refine ⟨(hfin'.image _).union (hB.image _), ?_⟩
  rw [ncard_union_eq hdis (hfin'.image _) (hB.image _), hinjA.ncard_image,
    hinjB.ncard_image, ncard_prod, ncard_univ, Nat.card_zmod, mul_comm]

end Count

end Sat22
end RationalBilliards
