import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The actual compact-unit-path integration operator

The signed Picard construction uses a bounded linear operator taking
u to s ↦ ∫₀ˢ u. This module constructs that operator on the genuine
Banach space C([0,1],E), proves its norm bound and its actual within-
interval ODE derivative. Compact-path nonlinear superposition is a
separate prerequisite and is not assumed or claimed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval ContDiff

namespace CannasHarness.Smooth.Ch18CompactPathIntegral

abbrev UnitTime := Icc (0 : ℝ) 1
abbrev Path (E : Type*) [TopologicalSpace E] := C(UnitTime, E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extendPath (u : Path E) (t : ℝ) : E := u (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] in
theorem extendPath_continuous (u : Path E) : Continuous (extendPath u) :=
  u.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] in
@[simp] theorem extendPath_of_mem (u : Path E) {t : ℝ} (ht : t ∈ UnitTime) :
    extendPath u t = u ⟨t, ht⟩ := by
  unfold extendPath
  exact congrArg u (projIcc_of_mem zero_le_one ht)

def integralPath (u : Path E) : Path E :=
  ⟨fun t => ∫ s in (0 : ℝ)..t.1, extendPath u s,
    (intervalIntegral.continuous_primitive
      (fun a b => (extendPath_continuous u).intervalIntegrable a b) 0).comp continuous_subtype_val⟩

/-- The genuine uniform norm bound on C([0,1],E). -/
theorem norm_integralPath_le (u : Path E) : ‖integralPath u‖ ≤ ‖u‖ := by
  apply ((integralPath u).norm_le (norm_nonneg u)).mpr
  intro t
  change ‖∫ s in (0 : ℝ)..t.1, extendPath u s‖ ≤ ‖u‖
  calc
    ‖∫ s in (0 : ℝ)..t.1, extendPath u s‖ ≤ ‖u‖ * |t.1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => u.norm_coe_le_norm (projIcc 0 1 zero_le_one s))
    _ ≤ ‖u‖ := by rw [sub_zero, abs_of_nonneg t.2.1]; nlinarith [norm_nonneg u, t.2.2]

/-- The actual primitive operator, not an arbitrary bounded provider. -/
def integralPathL : Path E →L[ℝ] Path E :=
  LinearMap.mkContinuous
    { toFun := integralPath
      map_add' := by
        intro u v
        ext t
        change (∫ s in (0 : ℝ)..t.1, extendPath (u + v) s) =
          (∫ s in (0 : ℝ)..t.1, extendPath u s) + (∫ s in (0 : ℝ)..t.1, extendPath v s)
        exact intervalIntegral.integral_add
          ((extendPath_continuous u).intervalIntegrable _ _)
          ((extendPath_continuous v).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        ext t
        change (∫ s in (0 : ℝ)..t.1, c • extendPath u s) =
          c • ∫ s in (0 : ℝ)..t.1, extendPath u s
        exact intervalIntegral.integral_smul c (extendPath u) }
    1 (fun u => by
      change ‖integralPath u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      exact norm_integralPath_le u)

@[simp] theorem integralPathL_apply (u : Path E) (t : UnitTime) :
    integralPathL u t = ∫ s in (0 : ℝ)..t.1, extendPath u s := rfl

@[simp] theorem integralPathL_zero (u : Path E) :
    integralPathL u ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  rw [integralPathL_apply, intervalIntegral.integral_same]

/-- Its dependence on the entire input path is C∞ in the Banach norm. -/
theorem integralPathL_contDiff : ContDiff ℝ ∞ (integralPathL : Path E → Path E) :=
  ContinuousLinearMap.contDiff (integralPathL (E := E))

variable [CompleteSpace E]

/-- The primitive is a genuine curve solving the original integrand
ODE within the closed unit interval, including both endpoints. -/
theorem integralPathL_hasDerivWithinAt (u : Path E) {t : ℝ} (ht : t ∈ UnitTime) :
    HasDerivWithinAt (extendPath (integralPathL u)) (extendPath u t) UnitTime t := by
  have hC := extendPath_continuous u
  have hD := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 t)
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  apply hD.hasDerivWithinAt.congr_of_mem _ ht
  intro s hs
  rw [extendPath_of_mem _ hs, integralPathL_apply]

end CannasHarness.Smooth.Ch18CompactPathIntegral
