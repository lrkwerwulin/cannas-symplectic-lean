import CannasHarness.CodexAIGCChapter23MomentImage
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Cannas da Silva §23.2 PDF150:b005: tangent directions of the actual
regular fiber, realized by differentiable curve germs. This does not
install a global smooth atlas on the fiber. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Filter

namespace CannasHarness.Smooth.Ch23MomentImage

private theorem implicit_level_curve {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x v : E}
    (hf : HasStrictFDerivAt f L x) (hs : Function.Surjective L) (hv : L v = 0) :
    ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c v 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (c t) = f x := by
  have htop : L.range = ⊤ := LinearMap.range_eq_top.mpr hs
  let k : L.ker := ⟨v,hv⟩
  let a : ℝ → L.ker := fun t ↦ t • k
  let c : ℝ → E := (hf.implicitFunction f L htop (f x)) ∘ a
  have hzero : a 0 = 0 := zero_smul ℝ _
  have hc0 : c 0 = x := by
    change hf.implicitFunction f L htop (f x) (a 0) = x
    rw [hzero, hf.implicitFunction_apply_image htop]
  have ha : HasDerivAt a k 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const k
  have hg := (hf.to_implicitFunction htop).hasFDerivAt
  have hg' : HasFDerivAt (hf.implicitFunction f L htop (f x)) L.ker.subtypeL (a 0) :=
    hzero.symm ▸ hg
  have hder : HasDerivAt c v 0 := hg'.comp_hasDerivAt 0 ha
  refine ⟨c,hc0,hder,?_⟩
  have hna : Tendsto a (𝓝 0) (𝓝 0) := by
    have hna' : Tendsto a (𝓝 0) (𝓝 (a 0)) := ha.continuousAt
    rwa [hzero] at hna'
  have hpair : Tendsto (fun t : ℝ ↦ (f x,a t)) (𝓝 0) (𝓝 (f x,0)) :=
    tendsto_const_nhds.prodMk_nhds hna
  exact hpair.eventually (hf.map_implicitFunction_eq htop)

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)
local notation "R" => 𝓘(ℝ,ℝ)

/-- A native tangent vector is a velocity of an actual curve germ in the
fiber exactly when the actual manifold differential kills it. -/
theorem regular_fiber_velocity_iff (f : M → F) (hf : ContMDiff I J ∞ f)
    (p : M) (hr : Function.Surjective (mfderiv I J f p))
    (u : TangentSpace I p) :
    mfderiv I J f p u = 0 ↔
      ∃ c : ℝ → M, c 0 = p ∧
        HasMFDerivAt R I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight u) ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), f (c t) = f p := by
  constructor
  · intro hu
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    let e := chartAt E p
    let x := e p
    let g := f ∘ e.symm
    have hp : p ∈ e.source := mem_chart_source E p
    have hx : x ∈ e.target := e.map_source hp
    have hp' : e.symm x = p := e.left_inv hp
    have heAtlas : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hs : ContMDiffAt I I ∞ e.symm x := contMDiffAt_symm_of_mem_maximalAtlas heAtlas hx
    have hg : ContDiffAt ℝ ∞ g x := (hf.contMDiffAt.comp x hs).contDiffAt
    let L : E →L[ℝ] F := fderiv ℝ g x
    let B : E →L[ℝ] E := mfderiv I I e p
    let C : E →L[ℝ] E := mfderiv I I e.symm x
    have heD : e.MDifferentiable I I := mdifferentiable_chart p
    have hCB : C.comp B = ContinuousLinearMap.id ℝ E := heD.symm_comp_deriv hp
    have hcb (v : E) : C (B v) = v := congrArg (fun A : E →L[ℝ] E ↦ A v) hCB
    have hder := mfderiv_comp x (hf.mdifferentiableAt (x := e.symm x) (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, hp'] at hder
    have hL (v : E) : L v = mfderiv I J f p (C v) :=
      congrArg (fun A : E →L[ℝ] F ↦ A v) hder
    have hsurj : Function.Surjective L := by
      intro y
      obtain ⟨v,hv⟩ := hr y
      refine ⟨B v,?_⟩
      rw [hL,hcb,hv]
    have hu' : L (B u) = 0 := by rw [hL,hcb]; exact hu
    obtain ⟨a,ha0,ha,hal⟩ := implicit_level_curve
      (hg.hasStrictFDerivAt (by simp : (∞ : ℕ∞ω) ≠ 0)) hsurj hu'
    refine ⟨e.symm ∘ a, ?_, ?_, ?_⟩
    · exact (congrArg e.symm ha0).trans hp'
    · have hm : MDifferentiableAt I I e.symm (a 0) := ha0.symm ▸ hs.mdifferentiableAt (by simp)
      have hc := hm.hasMFDerivAt.comp (0 : ℝ) ha.hasFDerivAt.hasMFDerivAt
      let CV : E →L[ℝ] E := mfderiv I I e.symm (a 0)
      have hCV : CV = C := congrArg (fun y : E ↦
        (show E →L[ℝ] E from mfderiv I I e.symm y)) ha0
      have hmap : CV.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (B u)) =
          (1 : ℝ →L[ℝ] ℝ).smulRight u := by
        rw [hCV]
        apply ContinuousLinearMap.ext
        intro t
        change C (t • B u) = t • u
        rw [map_smul,hcb]
        rfl
      exact (congrArg (fun A : ℝ →L[ℝ] E ↦
        HasMFDerivAt R I (e.symm ∘ a) 0 A) hmap).mp hc
    · have hh : g x = f p := congrArg f hp'
      filter_upwards [hal] with t ht
      exact ht.trans hh
  · rintro ⟨c,hc,hd,he⟩
    have hfc := (hf.mdifferentiableAt (x := c 0) (by simp)).hasMFDerivAt.comp 0 hd
    have hs := (hfc.mfderiv).symm
    have hg : (f ∘ c) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ f p := he
    have hzero : mfderiv R J (f ∘ c) 0 = mfderiv R J (fun _ : ℝ ↦ f p) 0 := hg.mfderiv_eq
    rw [hzero, mfderiv_const, hc] at hs
    have h1 := congrArg (fun A : ℝ →L[ℝ] F ↦ A (1 : ℝ)) hs
    change mfderiv I J f p ((1 : ℝ) • u) = 0 at h1
    rw [one_smul] at h1
    exact h1

/-- The actual zero fiber of every regular dual-valued moment map,
expressed using ambient velocities of genuine level curve germs. -/
theorem moment_zero_velocity_iff
    {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ)
    (p : M) (hz : μ p = 0) (hr : Function.Injective (orbitLinear ψ p))
    (u : TangentSpace I p) :
    u ∈ (momentLinear (E := E) μ p).ker ↔
      ∃ c : ℝ → M, c 0 = p ∧
        HasMFDerivAt R I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight u) ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), μ (c t) = 0 := by
  have hsurj := (moment_surjective_iff_orbit_injective ψ w μ h p).mpr hr
  have he := regular_fiber_velocity_iff μ h.smooth p hsurj u
  rw [hz] at he
  exact he

#print axioms moment_zero_velocity_iff
#print axioms regular_fiber_velocity_iff
end CannasHarness.Smooth.Ch23MomentImage
