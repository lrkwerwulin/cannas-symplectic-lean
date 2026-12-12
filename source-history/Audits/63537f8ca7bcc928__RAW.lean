import CannasHarness.Chapter26ActualHW20UnitaryPivotGlue
import CannasHarness.Chapter26ActualHW20TorusPivotGlue

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Function Complex
open scoped Topology Matrix Matrix.Norms.Operator Manifold ContDiff
open scoped CannasHarness.Smooth.Ch25HW19Weights CannasHarness.Smooth.Ch25HW19Unitary
namespace CannasActualHW20PivotGlueRaw
open CannasHarness.Smooth CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth.Ch26HW20Hopf
open CannasHarness.Chapter29StandardCircleProductManifold
variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix N N ℂ
local notation "K" => UnitaryModel N
local notation "T" => (N → Circle)
local notation "B" => CircleProductModel N
local instance : NormedAddCommGroup K := (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))

theorem literal_ratio_overlap_and_derivative (i j : N) (w u : A) (k : Fin n)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    bookPivotTransition j i (bookPivotTransition i j w) = w ∧
    bookPivotTransition i j w k = bookChartRep i w (j.succAbove k) / bookChartRep i w j ∧
    (fderiv ℝ (bookPivotTransition i j) w u) k =
      (bookChartInsert i u (j.succAbove k) * bookChartRep i w j -
        bookChartRep i w (j.succAbove k) * bookChartInsert i u j) / (bookChartRep i w j)^2 := by
  refine ⟨bookPivotTransition_inverse i j w hw,bookDehomog_apply j _ k,?_⟩
  rw [fderiv_bookPivotTransition_real i j w u hw, fderiv_bookDehomog_real_eval j _ _ hw]

theorem literal_U_flow_generator_and_moment (i j : N) (X : K) (w u : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    (∀ᶠ t in 𝓝 (0:ℝ),
      bookDehomog i (unitaryRayCurve X (bookChartRep i w) t) ∈ bookPivotTransitionDomain i j ∧
      bookPivotTransition i j (bookDehomog i (unitaryRayCurve X (bookChartRep i w) t)) =
        bookDehomog j (unitaryRayCurve X (bookChartRep j (bookPivotTransition i j w)) t)) ∧
    fderiv ℝ (bookPivotTransition i j) w
      (deriv (fun t => bookDehomog i (unitaryRayCurve X (bookChartRep i w) t)) 0) =
        deriv (fun t => bookDehomog j (unitaryRayCurve X (bookChartRep j (bookPivotTransition i j w)) t)) 0 ∧
    bookAffineUnitaryMoment j X (bookPivotTransition i j w) = bookAffineUnitaryMoment i X w ∧
    fderiv ℝ (bookAffineUnitaryMoment i X) w u =
      fderiv ℝ (bookAffineUnitaryMoment j X) (bookPivotTransition i j w)
        (fderiv ℝ (bookPivotTransition i j) w u) :=
  ⟨bookPivotTransition_unitary_chart_flow i j X w hw,
    bookPivotTransition_unitary_generator i j X w hw,
    bookPivotTransition_unitary_moment i j X w hw,bookPivotTransition_unitary_moment_jet i j X w u hw⟩

theorem literal_T_action_generator_and_moment (i j : N) (g : T) (X : B) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    ((bookProjectiveTorusAction i).action g w ∈ bookPivotTransitionDomain i j ∧
      bookPivotTransition i j ((bookProjectiveTorusAction i).action g w) =
        (bookProjectiveTorusAction j).action g (bookPivotTransition i j w)) ∧
    fderiv ℝ (bookPivotTransition i j) w ((bookProjectiveTorusAction i).fundamental X w) =
      (bookProjectiveTorusAction j).fundamental X (bookPivotTransition i j w) ∧
    bookProjectiveTorusMoment j (bookPivotTransition i j w) X = bookProjectiveTorusMoment i w X ∧
    bookProjectiveTorusNormalizedMoment j (bookPivotTransition i j w) X =
      bookProjectiveTorusNormalizedMoment i w X ∧
    fderiv ℝ (bookProjectiveTorusNormalizedMoment i) w =
      (fderiv ℝ (bookProjectiveTorusNormalizedMoment j) (bookPivotTransition i j w)).comp
        (fderiv ℝ (bookPivotTransition i j) w) := by
  exact ⟨bookPivotTransition_torus_group i j g w hw,
    bookPivotTransition_torus_generator i j X w hw,
    congrArg (fun L : B →L[ℝ] ℝ => L X) (bookPivotTransition_torus_moment i j w hw),
    congrArg (fun L : B →L[ℝ] ℝ => L X) (bookPivotTransition_torus_centered_moment i j w hw),
    bookPivotTransition_torus_centered_moment_jet i j w hw⟩

#print axioms literal_ratio_overlap_and_derivative
#print axioms literal_U_flow_generator_and_moment
#print axioms literal_T_action_generator_and_moment
end CannasActualHW20PivotGlueRaw
