import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Both self-models use the same literal chosen ChartedSpace. Thus
native scalar restriction can be made on the exact same coordinate
function and basepoint, not by assuming a second system of charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
noncomputable section
open Set Function
open scoped Manifold Topology
namespace CannasHarness.Ch16SameSelfModelScalarRestriction

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedSpace ℝ F] [NormedSpace ℂ F]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N]

theorem sameSelfModel_real_extended_chart (x : M) :
    (extChartAt 𝓘(ℝ,E) x : M → E) = (extChartAt 𝓘(ℂ,E) x : M → E) := by
  simp only [extChartAt_coe,modelWithCornersSelf_coe]

theorem sameSelfModel_real_extended_chart_inverse (x : M) :
    ((extChartAt 𝓘(ℝ,E) x).symm : E → M) = ((extChartAt 𝓘(ℂ,E) x).symm : E → M) := by
  simp only [extChartAt_coe_symm,modelWithCornersSelf_coe_symm]

theorem sameSelfModel_real_writtenInExtChartAt (f : M → N) (x : M) :
    (writtenInExtChartAt 𝓘(ℝ,E) 𝓘(ℝ,F) x f : E → F) =
      (writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f : E → F) := by
  unfold writtenInExtChartAt
  rw [sameSelfModel_real_extended_chart (f x),sameSelfModel_real_extended_chart_inverse x]

variable [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]

theorem sameSelfModel_hasMFDerivAt_real_of_complex {f : M → N} {x : M}
    {D : E →L[ℂ] F} (h : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x D) :
    HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x (D.restrictScalars ℝ) := by
  refine ⟨h.1,?_⟩
  have hD := h.2.restrictScalars ℝ
  rw [sameSelfModel_real_writtenInExtChartAt f x,ModelWithCorners.range_eq_univ,
    congrFun (sameSelfModel_real_extended_chart x) x]
  simpa only [ModelWithCorners.range_eq_univ] using hD

theorem sameSelfModel_mfderiv_real_eq_complex_restrict {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) :
    let Dr : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x
    let Dc : E →L[ℂ] F := mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x
    Dr = Dc.restrictScalars ℝ := by
  let Dc : E →L[ℂ] F := mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x
  have hC : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x Dc := h.hasMFDerivAt
  exact (sameSelfModel_hasMFDerivAt_real_of_complex hC).mfderiv

#print axioms sameSelfModel_real_extended_chart
#print axioms sameSelfModel_real_extended_chart_inverse
#print axioms sameSelfModel_real_writtenInExtChartAt
#print axioms sameSelfModel_hasMFDerivAt_real_of_complex
#print axioms sameSelfModel_mfderiv_real_eq_complex_restrict
end CannasHarness.Ch16SameSelfModelScalarRestriction
