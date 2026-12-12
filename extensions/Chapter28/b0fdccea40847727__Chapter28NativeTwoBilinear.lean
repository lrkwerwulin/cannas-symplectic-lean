import CannasHarness.Chapter28CanonicalAssociatedSymplecticModel

/-! Literal canonical bilinear notation for a native two-form. This
removes an auxiliary original-tensor representation assumption in the
strict native symplectic-form entry; no geometric matching is assumed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical native continuous bilinear currying of an alternating
2-tensor, retaining its unchanged order/sign. -/
def continuousTwoBilinear (A : E [⋀^Fin 2]→L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.symm.toContinuousLinearMap).comp A.curryLeft

/-- Its literal algebraic bilinear form, not a separately chosen tensor. -/
def tensorTwoBilinear (A : E [⋀^Fin 2]→L[ℝ] ℝ) : LinearMap.BilinForm ℝ E where
  toFun u := (continuousTwoBilinear A u).toLinearMap
  map_add' u v := by
    apply LinearMap.ext
    intro w
    exact congrArg (fun B : E →L[ℝ] ℝ ↦ B w) (map_add (continuousTwoBilinear A) u v)
  map_smul' r u := by
    apply LinearMap.ext
    intro w
    exact congrArg (fun B : E →L[ℝ] ℝ ↦ B w) (map_smul (continuousTwoBilinear A) r u)

/-- Literal evaluation, with neither factor nor sign convention changed. -/
theorem tensorTwoBilinear_apply (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    tensorTwoBilinear A u v = A ![u,v] := by
  change A (Fin.cons u (fun _ : Fin 1 ↦ v)) = A ![u,v]
  apply congrArg A
  funext i
  fin_cases i <;> rfl

/-- Alternation is DERIVED from the original native two-tensor. -/
theorem tensorTwoBilinear_isAlt (A : E [⋀^Fin 2]→L[ℝ] ℝ) : (tensorTwoBilinear A).IsAlt := by
  intro u
  rw [tensorTwoBilinear_apply]
  exact A.map_eq_zero_of_eq ![u,u] (i := 0) (j := 1) rfl (by decide)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
/-- Canonical bilinear field of the ORIGINAL native form itself. -/
def originalFormBilinear (eta : Form E M 2) (p : M) : LinearMap.BilinForm ℝ E := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := eta p
  exact tensorTwoBilinear A

/-- The representation identity is a theorem, never an extra matching
hypothesis about the canonical model. -/
theorem originalFormBilinear_apply (eta : Form E M 2) (p : M) (u v : E) :
    originalFormBilinear eta p u v = eta p ![u,v] := by
  exact tensorTwoBilinear_apply (E := E) (eta p) u v

/-- Original native-form bilinear alternation, without a supplied proof. -/
theorem originalFormBilinear_isAlt (eta : Form E M 2) (p : M) : (originalFormBilinear eta p).IsAlt :=
  tensorTwoBilinear_isAlt (E := E) (eta p)

/-- Original native form nondegeneracy transports with identical slots. -/
theorem originalFormBilinear_nondegenerate (eta : Form E M 2) (hEta : Form.IsNondegenerate eta) (p : M) :
    (originalFormBilinear eta p).Nondegenerate := by
  constructor
  · intro u hu
    apply hEta p u
    intro v
    exact (originalFormBilinear_apply eta p u v).symm.trans (hu v)
  · intro u hu
    apply hEta p u
    intro v
    have ha := originalFormBilinear_isAlt eta p
    have hSkew := ha.neg_eq u v
    have hv := hu v
    exact (originalFormBilinear_apply eta p u v).symm.trans (neg_eq_zero.mp (hSkew.trans hv))

end CannasHarness.Chapter28NativeTwoBilinear
