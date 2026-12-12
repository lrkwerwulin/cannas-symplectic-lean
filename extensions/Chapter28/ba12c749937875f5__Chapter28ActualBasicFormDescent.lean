import CannasHarness.Chapter28NativeBasicTwoTensors

/-! A native downstairs two-tensor is CONSTRUCTED on the unchanged
actual associated quotient, with literal pullback, uniqueness, and
nondegeneracy exactly modulo ker(dpi). No descended form is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBasicFormDescent
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28NativeBasicTwoTensors
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T)

local instance associatedSourceCharts : ChartedSpace (D×N) (G×normalOpen T) := associatedSourceChartedSpace T

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Actual native projection smoothness in the identical self-tagged product model. -/
theorem native_projection_smooth :
    letI := tubeChartedSpace T
    ContMDiff 𝓘(ℝ,D×N) 𝓘(ℝ,E) ∞ (tubeProjection T) := by
  letI := tubeChartedSpace T
  simpa only [modelWithCornersSelf_prod] using tubeProjection_smooth T

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Literal same native differential, with ModelProd tags normalized. -/
theorem projectionDifferential_self (z : G×normalOpen T) :
    letI := tubeChartedSpace T
    projectionDifferential T z = (mfderiv 𝓘(ℝ,D×N) 𝓘(ℝ,E) (tubeProjection T) z : (D×N) →L[ℝ] E) := by
  letI := tubeChartedSpace T
  simp only [projectionDifferential]
  rfl

/-- An arbitrary representative is used only to define the tensor;
independence is proved, not assumed in this noncanonical choice. -/
def selectedRepresentative (q : TubeQuotient T) : G × normalOpen T := q.out

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem selectedRepresentative_projection (q : TubeQuotient T) :
    tubeProjection T (selectedRepresentative T q) = q := Quotient.out_eq q

/-- Native right inverse of the actual projection derivative, chosen
from the already constructed smooth sections through every source point. -/
def selectedHorizontalLift (q : TubeQuotient T) : E →L[ℝ] (D × N) :=
  Classical.choose (tubeProjection_native_split T R (selectedRepresentative T q))

theorem selectedHorizontalLift_projection (q : TubeQuotient T) :
    (projectionDifferential T (selectedRepresentative T q)).comp (selectedHorizontalLift T R q) =
      ContinuousLinearMap.id ℝ E :=
  Classical.choose_spec (tubeProjection_native_split T R (selectedRepresentative T q))

theorem selectedHorizontalLift_projection_apply (q : TubeQuotient T) (u : E) :
    projectionDifferential T (selectedRepresentative T q) (selectedHorizontalLift T R q u) = u :=
  congrArg (fun A : E →L[ℝ] E ↦ A u) (selectedHorizontalLift_projection T R q)

/-- The actual downstairs tensor. No primitive/model/downstairs-form
witness is input; smoothness of the arbitrary choice is NOT asserted. -/
def descendedTensor (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient T) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  (omega (selectedRepresentative T q)).compContinuousLinearMap (selectedHorizontalLift T R q)

theorem descendedTensor_eval
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (q : TubeQuotient T) (u v : E) :
    descendedTensor T R omega q ![u,v] =
      omega (selectedRepresentative T q) ![selectedHorizontalLift T R q u,selectedHorizontalLift T R q v] := by
  apply congrArg (omega (selectedRepresentative T q))
  funext i
  fin_cases i <;> rfl

/-- Literal native projection pullback evaluation, obtained from true
basicness and the actual H relation, not a descent hypothesis. -/
theorem descendedTensor_pullback_eval
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (z : G × normalOpen T) (u v : D × N) :
    descendedTensor T R omega (tubeProjection T z) ![projectionDifferential T z u,projectionDifferential T z v] = omega z ![u,v] := by
  rw [descendedTensor_eval]
  exact native_basic_fiber_values T omega hBasic (selectedRepresentative T (tubeProjection T z)) z
    (selectedRepresentative_projection T _) _ _ u v
    (selectedHorizontalLift_projection_apply T R _ _) (selectedHorizontalLift_projection_apply T R _ _)

/-- Exact tensor pullback identity on the original smooth source and
unchanged native quotient atlas. -/
theorem descendedTensor_pullback
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega) :
    letI := tubeChartedSpace T
    Form.pullback (E := D × N) (F := E) (tubeProjection T) (descendedTensor T R omega) = omega := by
  letI := tubeChartedSpace T
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : vs = ![vs 0,vs 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  unfold Form.pullback
  rw [← projectionDifferential_self]
  change descendedTensor T R omega (tubeProjection T z)
    ((projectionDifferential T z) ∘ ![vs 0,vs 1]) = omega z ![vs 0,vs 1]
  have he : (projectionDifferential T z) ∘ ![vs 0,vs 1] =
      ![projectionDifferential T z (vs 0),projectionDifferential T z (vs 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact descendedTensor_pullback_eval T R omega hBasic z _ _

include R in
/-- Projection pullback is injective on native two-tensors, because its
native derivative was actually proved split-surjective everywhere. -/
theorem actual_projection_tensor_injective
    (alpha beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (h : letI := tubeChartedSpace T
      Form.pullback (E := D × N) (F := E) (tubeProjection T) alpha =
        Form.pullback (E := D × N) (F := E) (tubeProjection T) beta) : alpha = beta := by
  letI := tubeChartedSpace T
  funext q
  apply ContinuousAlternatingMap.ext
  intro vs
  have hz := congrFun h (selectedRepresentative T q)
  simp only [Form.pullback,← projectionDifferential_self] at hz
  have ha := congrArg (fun A : (D × N) [⋀^Fin 2]→L[ℝ] ℝ ↦
    A (fun i ↦ selectedHorizontalLift T R q (vs i))) hz
  change alpha (tubeProjection T (selectedRepresentative T q))
      (fun i ↦ projectionDifferential T (selectedRepresentative T q) (selectedHorizontalLift T R q (vs i))) =
    beta (tubeProjection T (selectedRepresentative T q))
      (fun i ↦ projectionDifferential T (selectedRepresentative T q) (selectedHorizontalLift T R q (vs i))) at ha
  simpa only [selectedRepresentative_projection,selectedHorizontalLift_projection_apply] using ha

/-- Unique actual descended two-form, not just existence of an arbitrary
choice of quotient-valued coefficients. -/
theorem descendedTensor_unique
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (beta : TubeQuotient T → E [⋀^Fin 2]→L[ℝ] ℝ)
    (h : letI := tubeChartedSpace T
      Form.pullback (E := D × N) (F := E) (tubeProjection T) beta = omega) :
    beta = descendedTensor T R omega :=
  actual_projection_tensor_injective T R beta _ (h.trans (descendedTensor_pullback T R omega hBasic).symm)

/-- A genuine radical=vertical condition on the source gives actual
native downstairs nondegeneracy; it is not assumed downstairs. -/
theorem descendedTensor_nondegenerate
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (hRad : ∀ (z : G × normalOpen T) (u : D × N),
      (∀ v, omega z ![u,v] = 0) → projectionDifferential T z u = 0) :
    letI := tubeChartedSpace T
    Form.IsNondegenerate (descendedTensor T R omega) := by
  letI := tubeChartedSpace T
  intro q u hu
  let z := selectedRepresentative T q
  let a := selectedHorizontalLift T R q u
  have ha : projectionDifferential T z a = u := selectedHorizontalLift_projection_apply T R q u
  have hz : tubeProjection T z = q := selectedRepresentative_projection T q
  have hZero (v : D × N) : omega z ![a,v] = 0 := by
    have hP := (descendedTensor_pullback_eval T R omega hBasic z a v).symm
    rw [hz,ha] at hP
    exact hP.trans (hu (projectionDifferential T z v))
  exact ha.symm.trans (hRad z a hZero)
end CannasHarness.Chapter28ActualBasicFormDescent
