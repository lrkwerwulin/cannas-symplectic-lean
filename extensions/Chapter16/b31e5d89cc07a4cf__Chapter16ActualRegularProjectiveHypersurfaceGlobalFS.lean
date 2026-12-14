import CannasHarness.Chapter16ActualRegularProjectiveHypersurfaceInclusionJet
import CannasHarness.Chapter16ActualProjectiveHypersurfaceLocalFSTensor

/-! One original homogeneous equation with the explicit affine-regular
criterion at every actual zero. The global native tensor is precisely
the same normalized ambient Fubini–Study form pulled back along the
literal inclusion of its original zero subtype. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1750000
noncomputable section
open Set Function TopologicalSpace Topology ChartedSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
  Ch16HW12Log Ch16ActualPotential Ch17ActualKahlerProduct Ch17ActualAnalyticPullback
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instActualRegularProjectiveGlobalFSAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

variable {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
local notation "Z" => Subtype (fun q : Q (n+1) => q ∈ actualHomogeneousProjectiveZero P)
local notation "HC" => 𝓘(ℂ,V n)
local notation "IC" => 𝓘(ℂ,V (n+1))
local notation "HR" => 𝓘(ℝ,V n)
local notation "IR" => 𝓘(ℝ,V (n+1))
variable (h : ActualProjectiveZeroEverywhereAffineRegular P)

/-- Genuine global native Kähler data on the *same* previously
constructed charted subtype, with no unspecified ambient form. -/
def actualRegularProjectiveZeroNormalizedFSTensor :
    letI := actualRegularProjectiveZeroChartedSpace P h
    NativeKahlerTensor (V n) Z := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  letI : IsManifold HC ω Z := actualRegularProjectiveZero_isManifold P h
  exact nativeKahlerAnalyticPullback (hw12ActualNativeProjectiveFSTensor n)
    (Subtype.val : Z → Q (n+1)) (actualRegularProjectiveZero_inclusion_analytic P h)
    (actualRegularProjectiveZero_inclusion_mfderiv_injective P h)

theorem actualRegularProjectiveZeroNormalizedFSTensor_omega_ambient (x : Z) (u v : V n) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let D : V n →L[ℝ] V (n+1) := mfderiv HR IR (Subtype.val : Z → Q (n+1)) x
    (actualRegularProjectiveZeroNormalizedFSTensor P h).omega x u v =
      (hw12ActualNativeProjectiveFSTensor n).omega x.val (D u) (D v) := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  letI : IsManifold HC ω Z := actualRegularProjectiveZero_isManifold P h
  exact nativeKahlerAnalyticPullback_omega (hw12ActualNativeProjectiveFSTensor n)
    (Subtype.val : Z → Q (n+1)) (actualRegularProjectiveZero_inclusion_analytic P h)
    (actualRegularProjectiveZero_inclusion_mfderiv_injective P h) x u v

theorem actualRegularProjectiveZeroNormalizedFSTensor_hermitian_ambient (x : Z) (u v : V n) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let D : V n →L[ℝ] V (n+1) := mfderiv HR IR (Subtype.val : Z → Q (n+1)) x
    (actualRegularProjectiveZeroNormalizedFSTensor P h).hermitian x u v =
      (hw12ActualNativeProjectiveFSTensor n).hermitian x.val (D u) (D v) := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  letI : IsManifold HC ω Z := actualRegularProjectiveZero_isManifold P h
  exact nativeKahlerAnalyticPullback_hermitian (hw12ActualNativeProjectiveFSTensor n)
    (Subtype.val : Z → Q (n+1)) (actualRegularProjectiveZero_inclusion_analytic P h)
    (actualRegularProjectiveZero_inclusion_mfderiv_injective P h) x u v

theorem actualRegularProjectiveZeroNormalizedFSTensor_omega (x : Z) (u v : V n) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let D : V n →L[ℝ] V (n+1) := mfderiv HR IR (Subtype.val : Z → Q (n+1)) x
    (actualRegularProjectiveZeroNormalizedFSTensor P h).omega x u v =
      hw12ActualProjectiveGlobalPointwiseFS n x.val ![D u,D v] := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  let D : V n →L[ℝ] V (n+1) := mfderiv HR IR (Subtype.val : Z → Q (n+1)) x
  exact (actualRegularProjectiveZeroNormalizedFSTensor_omega_ambient P h x u v).trans
    (hw12ActualNativeProjectiveFSTensor_omega_eval x.val (D u) (D v))

/-- The literal printed scale in any genuine ambient pivot, on actual
tangent vectors mapped by the real native inclusion and pivot jets. -/
theorem actualRegularProjectiveZeroNormalizedFSTensor_pivot_printed
    (x : Z) (l : Fin (n+2)) (hl : x.val ∈ (C l).source) (u v : V n) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    let D : V n →L[ℝ] V (n+1) := mfderiv HR IR (Subtype.val : Z → Q (n+1)) x
    let T : V (n+1) →L[ℝ] V (n+1) := mfderiv IR IR (C l : Q (n+1) → V (n+1)) x.val
    ((actualRegularProjectiveZeroNormalizedFSTensor P h).omega x u v : ℂ) =
      (Complex.I / 2) *
        potentialTruePartialDbarValue (hw12OriginalAffinePotential (n:=n)) (C l x.val)
          (T (D u)) (T (D v)) := by
  letI := actualRegularProjectiveZeroChartedSpace P h
  let D : V n →L[ℝ] V (n+1) := mfderiv HR IR (Subtype.val : Z → Q (n+1)) x
  let T : V (n+1) →L[ℝ] V (n+1) := mfderiv IR IR (C l : Q (n+1) → V (n+1)) x.val
  change ((actualRegularProjectiveZeroNormalizedFSTensor P h).omega x u v : ℂ) =
    (Complex.I / 2) * potentialTruePartialDbarValue (hw12OriginalAffinePotential (n:=n))
      (C l x.val) (T (D u)) (T (D v))
  rw [actualRegularProjectiveZeroNormalizedFSTensor_omega P h x u v,
    hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot l x.val hl]
  change (hw12ActualAmbientFS (C l x.val) (T ∘ ![D u,D v]) : ℂ) = _
  have hs : (T ∘ ![D u,D v] : Fin 2 → V (n+1)) = ![T (D u),T (D v)] := by
    funext i
    fin_cases i <;> rfl
  rw [hs]
  exact hw12ActualAmbientFS_original_normalization (C l x.val) (T (D u)) (T (D v))

#print axioms actualRegularProjectiveZeroNormalizedFSTensor
#print axioms actualRegularProjectiveZeroNormalizedFSTensor_omega_ambient
#print axioms actualRegularProjectiveZeroNormalizedFSTensor_hermitian_ambient
#print axioms actualRegularProjectiveZeroNormalizedFSTensor_omega
#print axioms actualRegularProjectiveZeroNormalizedFSTensor_pivot_printed
end CannasHarness.Ch16RegularProjectiveHypersurface
