import CannasHarness.Chapter11HoferNativeFourthMetricVector

/-! The real fourth-power integral of the native vector jet is
controlled by exactly the scalar first family of energies. Every
coordinate is integrated on the same actual open ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1170000
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory Topology
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

def nativeBishopCRVectorFourthIntegral (q : P→F) (p : P) (r : ℝ) : ℝ :=
  ∫ z in ball p r,‖q z‖^4 ∂ν

theorem native_bishop_CR_actual_vector_L4_from_component_caps
    (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (q : P→F) (p : P) (r Z : ℝ)
    (hq : ContinuousOn q (closedBall p r))
    (hComp : ∀ ℓ : F→L[ℝ]ℝ,(∫ z in ball p r,(ℓ (q z))^4 ∂ν)≤(‖ℓ‖^2*Z)^2) :
    nativeBishopCRVectorFourthIntegral q p r≤nativeBishopCRVectorFourthScale b K*Z^2 := by
  classical
  let V := ball p r
  let c := nativeBishopCRVectorFourthFactor b
  let ℓ := nativeBishopCRCoord b
  let k := fun i=>(ℓ i).comp K
  let A : ι→P→ℝ := fun i z=>(ℓ i (q z))^4
  let B : ι→P→ℝ := fun i z=>(k i (q z))^4
  let S : P→ℝ := fun z=>∑ i,(A i z+B i z)
  have hAI (i : ι) : IntegrableOn (A i) V ν :=
    ((((ℓ i).continuous.comp_continuousOn hq).pow 4).integrableOn_compact
      (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hBI (i : ι) : IntegrableOn (B i) V ν :=
    ((((k i).continuous.comp_continuousOn hq).pow 4).integrableOn_compact
      (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hVI : IntegrableOn (fun z=>‖q z‖^4) V ν :=
    ((hq.norm.pow 4).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hSI : IntegrableOn S V ν := integrable_finsetSum _ (fun i _=>(hAI i).add (hBI i))
  have hc : 0≤c := by dsimp [c,nativeBishopCRVectorFourthFactor]; positivity
  have hA (i : ι) : (∫ z in V,A i z ∂ν)≤(‖ℓ i‖^2*Z)^2 := hComp (ℓ i)
  have hB (i : ι) : (∫ z in V,B i z ∂ν)≤(‖k i‖^2*Z)^2 := hComp (k i)
  have hsums : (∑ i,∫ z in V,A i z+B i z ∂ν)≤(∑ i,(‖ℓ i‖^4+‖k i‖^4))*Z^2 := by
    calc
      _≤∑ i,((‖ℓ i‖^2*Z)^2+(‖k i‖^2*Z)^2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_add (hAI i) (hBI i)]
        exact add_le_add (hA i) (hB i)
      _=_ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
  unfold nativeBishopCRVectorFourthIntegral nativeBishopCRVectorFourthScale
  change (∫ z in V,‖q z‖^4 ∂ν)≤(c*∑ i,(‖ℓ i‖^4+‖k i‖^4))*Z^2
  refine (setIntegral_mono_on hVI (hSI.const_mul c) measurableSet_ball
    (fun z _=>native_bishop_CR_frozen_vector_norm_fourth_le_coordinates b K (q z))).trans ?_
  rw [integral_const_mul]
  change c*(∫ z in V,∑ i,(A i z+B i z) ∂ν)≤_
  have hIntSum : (∫ z in V,∑ i,(A i z+B i z) ∂ν)=(∑ i,(∫ z in V,A i z+B i z ∂ν)) :=
    integral_finsetSum (μ:=Measure.restrict ν V) (Finset.univ : Finset ι)
      (f:=fun i z=>A i z+B i z) (fun i _=>(hAI i).add (hBI i))
  rw [hIntSum]
  exact (mul_le_mul_of_nonneg_left hsums hc).trans_eq (by ring)

#print axioms native_bishop_CR_actual_vector_L4_from_component_caps
end CannasHarness.Smooth.Ch11HoferNativeBubble
