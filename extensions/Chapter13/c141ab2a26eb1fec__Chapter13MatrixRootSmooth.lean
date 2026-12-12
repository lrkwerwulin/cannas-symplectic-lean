import CannasHarness.Chapter13MatrixRootContinuity
import CannasHarness.Chapter13MatrixSylvester

/-! # The actual C∞ positive real matrix root in arbitrary smooth families
Continuity of the canonical positive root, the true invertible derivative
of squaring, and the native Banach inverse-function theorem identify the
canonical root with a smooth local inverse. No root selection, derivative
solver, smooth eigenbasis, or smoothness premise is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ContDiff
namespace CannasHarness.Smooth.Ch13MatrixRootSmooth

open Ch13MatrixSylvester
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive definite matrix has a genuinely positive definite canonical root. -/
theorem sqrt_posDef (A : Mat (n := n)) (hA : A.PosDef) : (CFC.sqrt A).PosDef :=
  (CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The canonical square root is smooth along any actual C∞ positive-definite
matrix family, on an arbitrary parameter set. This includes closed time slabs. -/
theorem sqrt_contDiffOn {s : Set X} {A : X → Mat (n := n)}
    (hA : ContDiffOn ℝ ∞ A s) (hPos : ∀ x ∈ s, (A x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => CFC.sqrt (A x)) s := by
  intro x hx
  let P := CFC.sqrt (A x)
  have hP : P.PosDef := sqrt_posDef (A x) (hPos x hx)
  have hSq : P * P = A x := CFC.sqrt_mul_sqrt_self (A x) (hPos x hx).posSemidef.nonneg
  let S : Mat (n := n) → Mat (n := n) := fun B => B * B
  have hS : ContDiffAt ℝ ∞ S P := contDiff_id.mul contDiff_id |>.contDiffAt
  let L := sylvesterEquiv P hP
  have hD : HasFDerivAt S (L : Mat (n := n) →L[ℝ] Mat (n := n)) P := hasFDerivAt_square P
  let r := hS.localInverse hD (by simp)
  have hr : ContDiffAt ℝ ∞ r (A x) := by
    rw [← hSq]
    exact hS.to_localInverse hD (by simp)
  have hleft : ∀ᶠ B in 𝓝 P, r (B * B) = B :=
    (hS.hasStrictFDerivAt' hD (by simp)).eventually_left_inverse
  have hc : ContinuousWithinAt (fun y => CFC.sqrt (A y)) s x :=
    ((Ch13MatrixRootContinuity.continuousOn_sqrt.comp hA.continuousOn
      (fun y hy => (hPos y hy).posSemidef.nonneg)) x hx)
  have he : (fun y => r (A y)) =ᶠ[𝓝[s] x] (fun y => CFC.sqrt (A y)) := by
    filter_upwards [hc.tendsto.eventually hleft,self_mem_nhdsWithin] with y hy hys
    rw [CFC.sqrt_mul_sqrt_self (A y) (hPos y hys).posSemidef.nonneg] at hy
    exact hy
  exact (hr.comp_contDiffWithinAt x (hA x hx)).congr_of_eventuallyEq he.symm (he.symm.eq_of_nhdsWithin hx)

end CannasHarness.Smooth.Ch13MatrixRootSmooth
