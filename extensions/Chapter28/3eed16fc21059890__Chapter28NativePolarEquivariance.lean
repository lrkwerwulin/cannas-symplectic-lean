import CannasHarness.Chapter13PolarMetricUniqueness
import CannasHarness.Chapter13PairingOperator

/-! Genuine invariance of the ACTUAL polar complex structure under any
real linear map preserving the actual positive metric and symplectic
pairing. This is a proved uniqueness/conjugation calculation, not an
assumption that group elements commute with a chosen polar root or J. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped InnerProductSpace
namespace CannasHarness.Chapter28NativePolarEquivariance
open CannasHarness.Smooth.Ch13FixedPolar
open CannasHarness.Smooth.Ch13PolarRootAlgebra
open CannasHarness.Smooth.Ch13PolarOperatorRoot
open CannasHarness.Smooth.Ch13VariableMetricPolar
open CannasHarness.Smooth.Ch13PolarMetricUniqueness
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The ACTUAL polar factors are natural under the true pairings, even
when the map does not preserve the arbitrary background inner product. -/
theorem native_metric_polar_conjugation (G W : Op F)
    (hG : SymmetricPositive G) (hW : SkewOp W) (hi : Function.Injective W)
    (e : F≃L[ℝ]F)
    (hMetric : ∀ u v,metricPair G (e u) (e v)=metricPair G u v)
    (hForm : ∀ u v,inner ℝ (W (e u)) (e v)=inner ℝ (W u) v) :
    (∀ u, e (metricPolarJ G W u)=metricPolarJ G W (e u)) ∧
    (∀ u, e (metricPolarP G W u)=metricPolarP G W (e u)) := by
  let J := metricPolarJ G W
  let P := metricPolarP G W
  let Jc : Op F := e.toContinuousLinearMap.comp (J.comp e.symm.toContinuousLinearMap)
  let Pc : Op F := e.toContinuousLinearMap.comp (P.comp e.symm.toContinuousLinearMap)
  have h := metricPolar_spec G W hG hW hi
  have hMove (u v : F) : metricPair G (e u) v=metricPair G u (e.symm v) := by
    have hh := hMetric u (e.symm v)
    rwa [e.apply_symm_apply] at hh
  have hMove' (u v : F) : metricPair G u (e v)=metricPair G (e.symm u) v := by
    have hh := hMetric (e.symm u) v
    rwa [e.apply_symm_apply] at hh
  have hO (u v : F) : metricPair G (Jc u) (Jc v)=metricPair G u v := by
    change metricPair G (e (J (e.symm u))) (e (J (e.symm v)))=metricPair G u v
    rw [hMetric,h.2.1]
    exact (hMetric (e.symm u) (e.symm v)).symm.trans (by rw [e.apply_symm_apply,e.apply_symm_apply])
  have hS (u v : F) : metricPair G (Pc u) v=metricPair G u (Pc v) := by
    change metricPair G (e (P (e.symm u))) v=metricPair G u (e (P (e.symm v)))
    rw [hMove,hMove']
    exact h.2.2.1 _ _
  have hP (u : F) (hu : u≠0) : 0<metricPair G (Pc u) u := by
    change 0<metricPair G (e (P (e.symm u))) u
    rw [hMove]
    apply h.2.2.2.1
    intro hz
    exact hu ((e.apply_symm_apply u).symm.trans ((congrArg e hz).trans e.map_zero))
  have hJP (u v : F) : metricPair G (Jc (Pc u)) v=inner ℝ (W u) v := by
    change metricPair G (e (J (e.symm (e (P (e.symm u)))))) v=inner ℝ (W u) v
    rw [e.symm_apply_apply,hMove,h.2.2.2.2.1]
    have hh := hForm (e.symm u) (e.symm v)
    rw [e.apply_symm_apply,e.apply_symm_apply] at hh
    exact hh.symm
  obtain ⟨hJ,hP'⟩ := metricPolar_unique G W Jc Pc hG hW hi hO hS hP hJP
  constructor
  · intro u
    have hh := DFunLike.congr_fun hJ (e u)
    change e (J (e.symm (e u)))=J (e u) at hh
    rwa [e.symm_apply_apply] at hh
  · intro u
    have hh := DFunLike.congr_fun hP' (e u)
    change e (P (e.symm (e u)))=P (e u) at hh
    rwa [e.symm_apply_apply] at hh

end CannasHarness.Chapter28NativePolarEquivariance
