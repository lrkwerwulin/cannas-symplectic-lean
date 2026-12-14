import CannasHarness.Chapter28ActualContinuousOperatorCosets
import CannasHarness.Chapter28ActualClosedFullStabilizerFinitePhase
import CannasHarness.Chapter28ActualOriginalStockAmbientLinearization

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualFullStabilizerMarkFromRange
open CannasHarness.Chapter28ActualOpenStabilizerComponent
open CannasHarness.Chapter28ActualContinuousOperatorCosets
open CannasHarness.Chapter28ActualClosedFullStabilizerFinitePhase
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization

variable {I N E M : Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "T" => (I → Circle)
local notation "Dₜ" => CircleProductModel I
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₜ" => 𝓘(ℝ,Dₜ)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance phaseAtlas : ChartedSpace Dₜ T := standardCircleProductChartedSpace I

omit [Fintype I] in
/-- Genuine native derivative on the full original embedded
stabilizer. The group law is the native chain rule at the fixed point;
there is no integer mark or chart on that subgroup in this definition. -/
def actualUnmarkedStabilizerNativeOperator (ψ : SmoothAction D G E M) (p : M) :
    ψ.stabilizer p →* (E →L[ℝ] E) where
  toFun h := mfderiv Iₘ Iₘ (ψ.action h.val) p
  map_one' := by
    have hId : ψ.action (1:G) = id := funext ψ.one
    change (mfderiv Iₘ Iₘ (ψ.action (1:G)) p : E →L[ℝ] E) = (1 : E →L[ℝ] E)
    rw [hId,mfderiv_id]
    rfl
  map_mul' a b := by
    have hEq : ψ.action (a.val*b.val) = ψ.action a.val ∘ ψ.action b.val :=
      funext (ψ.mul a.val b.val)
    have hS (g : G) : ContMDiff Iₘ Iₘ ∞ (ψ.action g) :=
      ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    change mfderiv Iₘ Iₘ (ψ.action (a.val*b.val)) p =
      (mfderiv Iₘ Iₘ (ψ.action a.val) p).comp (mfderiv Iₘ Iₘ (ψ.action b.val) p)
    rw [hEq,mfderiv_comp p ((hS a.val).mdifferentiableAt (by simp))
      ((hS b.val).mdifferentiableAt (by simp)),
      show ψ.action b.val p = p from b.property]

omit [Fintype I] in
/-- The inverse operator is the literal derivative of the inverse
action. The output is a genuine linear homeomorphism representation. -/
def actualUnmarkedFullStabilizerDerivative (ψ : SmoothAction D G E M) (p : M) :
    ψ.stabilizer p →* (E ≃L[ℝ] E) := by
  let R := actualUnmarkedStabilizerNativeOperator ψ p
  refine
    { toFun := fun h ↦ ContinuousLinearEquiv.ofUnit
        { val := R h
          inv := R h⁻¹
          val_inv := by rw [← map_mul,mul_inv_cancel,map_one]
          inv_val := by rw [← map_mul,inv_mul_cancel,map_one] }
      map_one' := ?_
      map_mul' := ?_ }
  · apply ContinuousLinearEquiv.ext
    funext x
    change R 1 x = x
    rw [map_one]
    rfl
  · intro a b
    apply ContinuousLinearEquiv.ext
    funext x
    change R (a*b) x = R a (R b x)
    rw [map_mul]
    rfl

omit [Fintype I] in
theorem actualUnmarkedFullStabilizerDerivative_apply
    (ψ : SmoothAction D G E M) (p : M) (h : ψ.stabilizer p) (x : E) :
    actualUnmarkedFullStabilizerDerivative ψ p h x = mfderiv Iₘ Iₘ (ψ.action h.val) p x := rfl

/-- Restrict the actual original action along the literal integer
array phase homomorphism. It is not represented using an inverse
phase or an independently supplied smooth action. -/
def actualUnmarkedOriginalPhaseAction (ψ : SmoothAction D G E M) (a : I → N → ℤ) :
    SmoothAction Dₜ T E M where
  action t x := ψ.action (actualIntegerArrayMonomial a t) x
  one x := by rw [map_one,ψ.one]
  mul t u x := by rw [map_mul,ψ.mul]
  smooth := ψ.smooth.comp
    (((integerTorusHom_smooth (fun n i ↦ a i n)).comp contMDiff_fst).prodMk contMDiff_snd)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- On an actual phase torus the full native derivative family is
smooth in the operator norm. Only the literal inclusion formula into
the true stabilizer is used, not injectivity of that phase map. -/
theorem actualUnmarkedStabilizerNativeOperator_smooth_phase
    (ψ : SmoothAction D G E M) (p : M) (a : I → N → ℤ) (f : T →* ψ.stabilizer p)
    (he : ∀ t : T, (f t).val = actualIntegerArrayMonomial a t) :
    ContMDiff Iₜ 𝓘(ℝ,E →L[ℝ] E) ∞ (actualUnmarkedStabilizerNativeOperator ψ p ∘ f) := by
  let θ := actualUnmarkedOriginalPhaseAction ψ a
  have hFix (t : T) : θ.action t p = p := by
    change ψ.action (actualIntegerArrayMonomial a t) p = p
    rw [← he]
    exact (f t).property
  apply (actualStockOriginalTangentHom_contMDiff θ p hFix).congr
  intro t
  change (mfderiv Iₘ Iₘ (ψ.action (f t).val) p : E →L[ℝ] E) =
    mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p
  rw [he]

variable [T2Space M]

omit [Fintype I] in
/-- Operator-norm continuity on the whole real inherited stabilizer.
The supplied phase chart is constructed only for the identity
component and may have finite kernel; all cosets are inside the same
original subgroup. In particular, no connectedness of H is assumed. -/
theorem actualUnmarkedStabilizerNativeOperator_continuous
    (ψ : SmoothAction D G E M) (p : M) :
    Continuous (actualUnmarkedStabilizerNativeOperator ψ p) := by
  obtain ⟨k,a,f,-,-,he,hf,hR,-⟩ := exists_actualOriginalStabilizer_finite_phase ψ p
  have hO : IsOpen (range f) := by
    rw [hR]
    exact actualClosedStockSubgroup_identity_component_open (ψ.stabilizer p)
      (actualSmoothStockStabilizer_isClosed ψ p)
  letI : ChartedSpace (CircleProductModel (Fin k)) (Fin k → Circle) :=
    standardCircleProductChartedSpace (Fin k)
  exact actualContinuousOperatorHom_of_open_compact_phase f hf hO
    (actualUnmarkedStabilizerNativeOperator ψ p)
    (actualUnmarkedStabilizerNativeOperator_smooth_phase ψ p a f he).continuous

omit [Fintype I] in
theorem actualUnmarkedFullStabilizerDerivative_operator_continuous
    (ψ : SmoothAction D G E M) (p : M) :
    Continuous (fun h : ψ.stabilizer p ↦ (actualUnmarkedFullStabilizerDerivative ψ p h).toContinuousLinearMap) :=
  actualUnmarkedStabilizerNativeOperator_continuous ψ p

#print axioms actualUnmarkedFullStabilizerDerivative_apply
#print axioms actualUnmarkedStabilizerNativeOperator_smooth_phase
#print axioms actualUnmarkedStabilizerNativeOperator_continuous
#print axioms actualUnmarkedFullStabilizerDerivative_operator_continuous
end CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
