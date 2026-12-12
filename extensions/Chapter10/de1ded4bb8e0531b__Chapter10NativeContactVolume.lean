import CannasHarness.Chapter10ContactWedgeSmooth
import CannasHarness.Chapter11NativeExactOneForm

/-! Literal native α∧(dα)^n, with actual smoothness and the unchanged
historical nonvanishing theorem. Nonvanishing alone is deliberately
separate from the native orientation bridge. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch10NativeContactVolume
open Ch10ContactWedgeSmooth Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair
open Ch11NativeExactOneForm
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def contactVolume (α : Form E M 1) (n : ℕ) : Form E M (2*n+1) :=
  fun p => show E [⋀^Fin (2*n+1)]→L[ℝ] ℝ from ch10ContactTopForm α n p

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The literal contact volume transports to the exact same literal
wedge of the actual native one-form and exterior derivative coefficients. -/
theorem contactVolume_inChart (α : Form E M 1) (n : ℕ) (p : M) (y : E) :
    (contactVolume α n).inChart p y = ch10WedgeCovector (chartCovector α p y)
      (ch10TwoFormPower (α.exteriorDerivative.inChart p y) n) := by
  let x := (chartAt E p).symm y
  let L := chartInverseDerivative p y
  have hA : chartCovector α p y = (ch10ContactCovector α x).comp L := by
    ext v
    rw [chartCovector_eval]
    exact (ch10ContactCovector_apply α x (L v)).symm
  change (ch10WedgeCovector (ch10ContactCovector α x)
    (ch10TwoFormPower (show E [⋀^Fin 2]→L[ℝ] ℝ from α.exteriorDerivative x) n)).compContinuousLinearMap L = _
  rw [← wedgeCovector_pullback,← power_pullback,← hA]
  rfl

/-- Smoothness includes the real native exterior derivative and
actual pullback naturality of both literal wedge operations. -/
theorem contactVolume_smooth [FiniteDimensional ℝ E] (α : Form E M 1) (hα : α.IsSmooth) (n : ℕ) :
    (contactVolume α n).IsSmooth := by
  intro p
  have hA : ContDiffOn ℝ ∞ (chartCovector α p) (chartAt E p).target :=
    (unbundleOne (E := E)).contDiff.comp_contDiffOn (hα p)
  have hB := oneFormExterior_smooth α hα p
  have hP := power_smoothOn (α.exteriorDerivative.inChart p) hB n
  have hW := wedgeCovector_smoothOn (chartCovector α p)
    (fun y => ch10TwoFormPower (α.exteriorDerivative.inChart p y) n) hA hP
  exact hW.congr fun y _ => contactVolume_inChart α n p y

variable [FiniteDimensional ℝ E]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Reuses, and does not recount, the accepted literal full-dimensional
Proposition10.3 nonvanishing proof for the actual original distribution. -/
theorem contactVolume_nonzero (H : ContactStructure E M) (n : ℕ)
    (hd : Module.finrank ℝ E = 2*n+1) (α : Form E M 1)
    (hα : IsDefiningFormOn H.hyperplanes α univ) :
    ∀ p : M, contactVolume α n p ≠ 0 := by
  intro p
  exact ch10_contact_topForm H n hd univ isOpen_univ α hα p (mem_univ p)

#print axioms contactVolume_smooth
#print axioms contactVolume_nonzero
end CannasHarness.Smooth.Ch10NativeContactVolume
