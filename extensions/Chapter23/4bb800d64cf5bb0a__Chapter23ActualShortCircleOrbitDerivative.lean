import CannasHarness.Chapter23ActualShortCircleOrbitHomeo
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Cannas §23.2 p.151 b010. On the actual shortened-period circle, the
ambient orbit map in the literal open real-time chart has an injective
manifold derivative and its image is the real orbit line. This is a local
derivative statement, not a formalized global smooth embedding. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

private theorem real_curve_locallyConstant_of_zero (f : ℝ → M)
    (hf : ContMDiff IR IM ∞ f) (hz : ∀ s : ℝ, mfderiv IR IM f s = 0) :
    IsLocallyConstant f := by
  have hfd : MDifferentiable IR IM f := hf.mdifferentiable (by simp)
  apply (IsLocallyConstant.iff_exists_open f).mpr
  intro t
  let e := extChartAt IM (f t)
  let U : Set ℝ := f ⁻¹' (chartAt E (f t)).source
  have hU : IsOpen U := (chartAt E (f t)).open_source.preimage hf.continuous
  have htU : t ∈ U := mem_chart_source E (f t)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htU)
  have hd (s : ℝ) (hs : s ∈ Metric.ball t r) :
      MDifferentiableAt IM IM e (f s) :=
    mdifferentiableAt_extChartAt (I := IM) (hb hs)
  have hd' (s : ℝ) (hs : s ∈ Metric.ball t r) :
      DifferentiableAt ℝ (e ∘ f) s :=
    ((hd s hs).comp s (hfd s)).differentiableAt
  have hd0 (s : ℝ) (hs : s ∈ Metric.ball t r) :
      fderivWithin ℝ (e ∘ f) (Metric.ball t r) s = 0 := by
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, ← mfderiv_eq_fderiv,
      mfderiv_comp s (hd s hs) (hfd s), hz s, ContinuousLinearMap.comp_zero]
  refine ⟨Metric.ball t r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro s hs
  have eq := (convex_ball t r).is_const_of_fderivWithin_eq_zero
    (fun z hz => (hd' z hz).differentiableWithinAt) hd0 hs (Metric.mem_ball_self hr)
  apply e.injOn ?_ ?_ eq
  · change f s ∈ (extChartAt IM (f t)).source
    rw [extChartAt_source]
    exact hb hs
  · exact mem_extChartAt_source (f t)

variable (P : ℝ) [AddAction (AddCircle P) M]

/-- The genuine real lift of the given circle action. -/
def actualLiftedOrbitCurve (x : M) (t : ℝ) : M := (t : AddCircle P) +ᵥ x

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actualLiftedOrbitCurve_smooth
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) : ContMDiff IR IM ∞ (actualLiftedOrbitCurve P x) :=
  hA.comp (contMDiff_id.prodMk contMDiff_const)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actualLiftedOrbitCurve_shift_mfderiv
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) (r t : ℝ) :
    mfderiv IR IM (actualLiftedOrbitCurve P x) (r + t) =
      (mfderiv IM IM (fun y : M => (r : AddCircle P) +ᵥ y)
        (actualLiftedOrbitCurve P x t)).comp (mfderiv IR IM (actualLiftedOrbitCurve P x) t) := by
  let f := actualLiftedOrbitCurve P x
  let g := fun y : M => (r : AddCircle P) +ᵥ y
  let T := fun u : ℝ => r + u
  have hfd : MDifferentiable IR IM f :=
    (actualLiftedOrbitCurve_smooth P hA x).mdifferentiable (by simp)
  have hg : ContMDiff IM IM ∞ g := hA.comp (contMDiff_const.prodMk contMDiff_id)
  have hT : HasMFDerivAt IR IR T t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).const_add r).hasMFDerivAt
  have heq : g ∘ f = f ∘ T := by
    funext u
    change (r : AddCircle P) +ᵥ ((u : AddCircle P) +ᵥ x) =
      ((r + u : ℝ) : AddCircle P) +ᵥ x
    rw [AddCircle.coe_add, add_vadd]
  have h₁ := mfderiv_comp t (hfd (T t)) hT.mdifferentiableAt
  rw [hT.mfderiv] at h₁
  have h₁' : (mfderiv IR IM (f ∘ T) t : ℝ →L[ℝ] E) =
      (mfderiv IR IM f (T t) : ℝ →L[ℝ] E) := by
    apply ContinuousLinearMap.ext
    intro u
    exact DFunLike.congr_fun h₁ u
  calc
    (mfderiv IR IM f (T t) : ℝ →L[ℝ] E) =
        (mfderiv IR IM (f ∘ T) t : ℝ →L[ℝ] E) := h₁'.symm
    _ = (mfderiv IR IM (g ∘ f) t : ℝ →L[ℝ] E) := by rw [heq]
    _ = _ := mfderiv_comp t (hg.mdifferentiableAt (by simp)) (hfd t)

private theorem actualLiftedOrbitCurve_mfderiv_ne_zero (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (t : ℝ) :
    mfderiv IR IM (actualLiftedOrbitCurve P x) t ≠ 0 := by
  intro hz
  have hz' (s : ℝ) : mfderiv IR IM (actualLiftedOrbitCurve P x) s = 0 := by
    have h := actualLiftedOrbitCurve_shift_mfderiv P hA x (s - t) t
    rw [sub_add_cancel, hz, ContinuousLinearMap.comp_zero] at h
    exact h
  have hc := real_curve_locallyConstant_of_zero _
    (actualLiftedOrbitCurve_smooth P hA x) hz'
  let τ := shortenedOrbitPeriod P x
  have hτ : 0 < τ := div_pos hP (Nat.cast_pos.mpr Nat.card_pos)
  have heq := hc.apply_eq_of_preconnectedSpace (τ / 2) 0
  have hreturn : ((τ / 2 : ℝ) : AddCircle P) +ᵥ x = x := by
    simpa only [actualLiftedOrbitCurve, AddCircle.coe_zero, zero_vadd] using heq
  have hb : τ ≤ τ / 2 := (actual_circle_least_positive_return P hP x).2
    (show τ / 2 ∈ {s : ℝ | 0 < s ∧ (s : AddCircle P) +ᵥ x = x} from
      ⟨div_pos hτ (by norm_num), hreturn⟩)
  linarith

/-- A stock open chart parametrization of the same shortened circle, at a
literal lift of its center. -/
def shortCircleOrbitTimeChart (hP : 0 < P) (x : M) [Finite (pointStabilizer P x)]
    (t : ℝ) : OpenPartialHomeomorph ℝ (AddCircle (shortenedOrbitPeriod P x)) := by
  let τ := shortenedOrbitPeriod P x
  letI : Fact (0 < τ) := ⟨div_pos hP (Nat.cast_pos.mpr Nat.card_pos)⟩
  exact AddCircle.openPartialHomeomorphCoe τ (t - τ / 2)

omit [TopologicalSpace M] in
theorem shortCircleOrbitTimeChart_center_mem (hP : 0 < P) (x : M)
    [Finite (pointStabilizer P x)] (t : ℝ) :
    t ∈ (shortCircleOrbitTimeChart P hP x t).source := by
  let τ := shortenedOrbitPeriod P x
  have hτ : 0 < τ := div_pos hP (Nat.cast_pos.mpr Nat.card_pos)
  change t ∈ Ioo (t - τ / 2) (t - τ / 2 + τ)
  exact ⟨by linarith, by linarith⟩

variable [ContinuousVAdd (AddCircle P) M] [T2Space M]

/-- Coordinate map used for the derivative: the actual shortened-circle
orbit homeomorphism after the explicit real-time local chart. -/
def shortCircleOrbitInRealChart (hP : 0 < P) (x : M) [Finite (pointStabilizer P x)]
    (t u : ℝ) : M := actualShortOrbitHomeo P hP x (shortCircleOrbitTimeChart P hP x t u)

theorem shortCircleOrbitInRealChart_eq_lift (hP : 0 < P) (x : M)
    [Finite (pointStabilizer P x)] (t : ℝ) :
    shortCircleOrbitInRealChart P hP x t = actualLiftedOrbitCurve P x := by
  funext u
  exact actualShortOrbitHomeo_apply_mk P hP x u

/-- The actual ambient map in the real-time chart is smooth and its
derivative at the chart center is injective with image the generated line. -/
theorem actual_short_circle_orbit_chart_derivative (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (t : ℝ) :
    ContMDiff IR IM ∞ (shortCircleOrbitInRealChart P hP x t) ∧
      let D := mfderiv IR IM (shortCircleOrbitInRealChart P hP x t) t
      Injective D ∧ D (1 : ℝ) ≠ 0 ∧
        LinearMap.range D.toLinearMap = Submodule.span ℝ {D (1 : ℝ)} := by
  rw [shortCircleOrbitInRealChart_eq_lift]
  refine ⟨actualLiftedOrbitCurve_smooth P hA x, ?_⟩
  let D : ℝ →L[ℝ] E := mfderiv IR IM (actualLiftedOrbitCurve P x) t
  have hD : D ≠ 0 := actualLiftedOrbitCurve_mfderiv_ne_zero P hP hA x t
  have hDmul (u : ℝ) : D u = u • D (1 : ℝ) := by
    simpa only [smul_eq_mul, mul_one] using D.map_smul u (1 : ℝ)
  have hone : D (1 : ℝ) ≠ 0 := by
    intro h
    apply hD
    apply ContinuousLinearMap.ext
    intro u
    change D u = (0 : E)
    rw [hDmul, h, smul_zero]
  refine ⟨?_, hone, ?_⟩
  · intro u v h
    exact smul_left_injective ℝ hone ((hDmul u).symm.trans (h.trans (hDmul v)))
  · ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨u, (hDmul u).symm⟩
    · intro hv
      obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hv
      exact ⟨u, (hDmul u).trans hu⟩

#print axioms shortCircleOrbitTimeChart_center_mem
#print axioms shortCircleOrbitInRealChart_eq_lift
#print axioms actual_short_circle_orbit_chart_derivative
end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
