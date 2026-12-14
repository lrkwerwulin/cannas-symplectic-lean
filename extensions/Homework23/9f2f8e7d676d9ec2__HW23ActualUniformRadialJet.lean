import CannasHarness.HW23ActualSurfacePrimitiveTangent
import CannasHarness.HW23ActualFixedPointMixedJet

/-! Uniform first-order actual generator on the positively parameterized
round circles of the ordinary chart. No equivariant chart is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Topology Asymptotics ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos

/-- The actual positively parameterized unit circle in an oriented
complex frame, with radian time. -/
def ordinaryUnitClock (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

theorem ordinaryUnitClock_norm (t : ℝ) : ‖ordinaryUnitClock t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "z₀" => extChartAt IE p p

/-- The ordinary round chart circle of radius r, with the prescribed
frame at p. Its parameter is not an assumed circle-action time along
the chosen coordinate circle. -/
def ordinaryFixedPointChartCircle (r t : ℝ) : E :=
  z₀ + r • e.symm (ordinaryUnitClock t)

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold IE ∞ M] [AddAction RadianCircle M] in
private theorem uniform_radial_derivative
    (F : E → E) (L : E →L[ℝ] E) (z : E)
    (hD : HasFDerivAt F L z) (hZero : F z = 0) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ r : ℝ, 0 < r → r < δ → ∀ v : E, ‖v‖ = 1 →
        ‖r⁻¹ • F (z + r • v) - L v‖ < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hD.isLittleO.def (half_pos hε))
  refine ⟨δ,hδ,?_⟩
  intro r hr hrd v hv
  have hStep : ‖(z + r • v) - z‖ = r := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
  have hMem : z + r • v ∈ Metric.ball z δ := by
    rwa [Metric.mem_ball,dist_eq_norm,hStep]
  have hSmall := hBall hMem
  have hn : ‖F (z + r • v) - L (r • v)‖ ≤ ε / 2 * r := by
    simpa only [Set.mem_setOf_eq,hZero,sub_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,hv,mul_one] using hSmall
  have hScale : r⁻¹ • F (z + r • v) - L v = r⁻¹ • (F (z + r • v) - L (r • v)) := by
    rw [smul_sub,map_smul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  rw [hScale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  calc
    r⁻¹ * ‖F (z + r • v) - L (r • v)‖ ≤ r⁻¹ * (ε / 2 * r) :=
      mul_le_mul_of_nonneg_left hn (inv_pos.mpr hr).le
    _ = ε / 2 := by rw [mul_left_comm,inv_mul_cancel₀ hr.ne',mul_one]
    _ < ε := by linarith

variable
  (hA : ActualRadianActionSmooth (E := E) (M := M))
  (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
  (hFinite : (actualSurfaceFixedSet M).Finite)
  (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)

include hA hFix hFinite hFree in
/-- For the original finite-fixed/free-away circle action, in the actual
orthonormal tangent frame e, the true rescaled chart generator converges
uniformly on the ordinary round circle to its signed rate. The radius is
positive and nothing asserts that these coordinate circles are orbits. -/
theorem actualOriginalUniformSmallCircleGenerator
    (hMetric : ∀ (g : RadianCircle) (v : E), ‖actualFixedTangent IE p g v‖ = ‖v‖) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ r : ℝ, 0 < r → r < δ → ∀ t : ℝ,
          ordinaryFixedPointChartCircle p e r t ∈ (extChartAt IE p).target ∧
          ‖e (r⁻¹ • actualRadianChartField p (ordinaryFixedPointChartCircle p e r t)) -
            (n : ℂ) * Complex.I * ordinaryUnitClock t‖ < ε := by
  obtain ⟨n,hn,_hRep,hVel⟩ :=
    actualSurface_orientedTangent_primitiveWeight p hA hFix e hFinite hFree hMetric
  let X := actualRadianChartField (E := E) p
  let L := fderiv ℝ X z₀
  have hD : HasFDerivAt X L z₀ :=
    ((actualRadianChartField_smoothAt p hA hFix).differentiableAt (by simp)).hasFDerivAt
  have hZero : X z₀ = 0 := actualRadianChartField_zero p hFix
  have hL (v : E) : e (L v) = (n : ℂ) * Complex.I * e v := by
    let F : ℝ → E := fun t => actualFixedTangent IE p (t : RadianCircle) v
    have hV : HasDerivAt F (L v) 0 := actualRadianChartField_mixedJet p hA hFix v
    have hE : HasFDerivAt (e : E → ℂ) e.toContinuousLinearEquiv.toContinuousLinearMap (F 0) :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hW := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hE hV
    change HasDerivAt (fun t : ℝ => e (actualFixedTangent IE p (t : RadianCircle) v))
      (e (L v)) 0 at hW
    exact hW.unique (hVel v)
  refine ⟨n,hn,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hRad⟩ := uniform_radial_derivative X L z₀ hD hZero ε hε
  have hTarget : (extChartAt IE p).target ∈ 𝓝 z₀ := by
    simpa only [modelWithCornersSelf_coe,range_id,nhdsWithin_univ] using
      (extChartAt_target_mem_nhds (I := IE) p)
  obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp hTarget
  refine ⟨min δ s,lt_min hδ hs,?_⟩
  intro r hr hrd t
  have hδr : r < δ := hrd.trans_le (min_le_left _ _)
  have hsr : r < s := hrd.trans_le (min_le_right _ _)
  let u := ordinaryUnitClock t
  let v := e.symm u
  have hv : ‖v‖ = 1 := by rw [show v = e.symm u from rfl,e.symm.norm_map]; exact ordinaryUnitClock_norm t
  refine ⟨hS ?_,?_⟩
  · change dist (z₀ + r • v) z₀ < s
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hv,mul_one]
    exact hsr
  have heq : (n : ℂ) * Complex.I * u = e (L v) := by
    rw [hL,show v = e.symm u from rfl,e.apply_symm_apply]
  change ‖e (r⁻¹ • X (z₀ + r • v)) - (n : ℂ) * Complex.I * u‖ < ε
  rw [heq,← map_sub,e.norm_map]
  exact hRad r hr hδr v hv

#print axioms ordinaryUnitClock_norm
#print axioms actualOriginalUniformSmallCircleGenerator
end CannasHarness.Smooth.HW23ActualUniformRadialJet
