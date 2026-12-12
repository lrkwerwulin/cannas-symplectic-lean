import CannasHarness.Chapter26ActualHW20PivotTransition

/-! The actual unitary exponential orbit intertwines the original affine
changes of chart on an interval around time zero. This gives transfer of
its native generator, its scalar moment, and the moment differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Function Set Complex ContinuousLinearMap
open scoped Topology ContDiff Matrix Matrix.Norms.Operator InnerProductSpace ComplexConjugate
open scoped CannasHarness.Smooth.Ch25HW19Unitary
namespace CannasHarness.Smooth.Ch26HW20Hopf
open Ch25HW19Unitary

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix N N ℂ
local notation "K" => UnitaryModel N
local instance : NormedAddCommGroup K := (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))

theorem unitaryRayCurve_complex_scale (X : K) (c : ℂ) (z : E) (t : ℝ) :
    unitaryRayCurve X (c • z) t = c • unitaryRayCurve X z t := by
  unfold unitaryRayCurve
  rw [actualUnitaryNatural_action,actualUnitaryNatural_action]
  let U : M := ↑(unitaryExp (t • X))
  change WithLp.toLp 2 (U *ᵥ (c • WithLp.ofLp z)) =
    WithLp.toLp 2 (c • (U *ᵥ WithLp.ofLp z))
  rw [Matrix.mulVec_smul]

/-- Actual exponential orbit of the original U action on a canonical
homogeneous representative of a specified pivot chart. -/
def bookUnitaryChartOrbit (i : N) (X : K) (w : A) : ℝ → A :=
  bookUnitaryPivotOrbit i X (bookChartRep i w)

theorem bookUnitaryChartOrbit_zero (i : N) (X : K) (w : A) :
    bookUnitaryChartOrbit i X w 0 = w := by
  change bookDehomog i (unitaryRayCurve X (bookChartRep i w) 0) = w
  rw [unitaryRayCurve_zero,bookDehomog_chartRep]

theorem bookUnitaryChartOrbit_hasDerivAt (i : N) (X : K) (w : A) :
    HasDerivAt (bookUnitaryChartOrbit i X w)
      (fderiv ℝ (bookDehomog i) (bookChartRep i w)
        (ambientUnitaryGenerator X (bookChartRep i w))) 0 :=
  bookUnitaryPivotOrbit_hasDerivAt i X (bookChartRep i w) (bookChartRep_pivot_ne i w)

/-- The true exponential flow on the common open set agrees pointwise
near time zero, not merely its infinitesimal symplectic pairing. -/
theorem bookPivotTransition_unitary_chart_flow (i j : N) (X : K) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      bookUnitaryChartOrbit i X w t ∈ bookPivotTransitionDomain i j ∧
      bookPivotTransition i j (bookUnitaryChartOrbit i X w t) =
        bookUnitaryChartOrbit j X (bookPivotTransition i j w) t := by
  let z := bookChartRep i w
  let y := bookChartRep j (bookPivotTransition i j w)
  have hy : y = (z j)⁻¹ • z := by
    change bookChartRep j (bookDehomog j z) = _
    rw [bookChartRep_normalization j z hw]
    rfl
  have hi : z i ≠ 0 := bookChartRep_pivot_ne i w
  have hj : z j ≠ 0 := hw
  filter_upwards [unitaryRayCurve_stays_in_pivot i X z hi,
    unitaryRayCurve_stays_in_pivot j X z hj] with t hit hjt
  constructor
  · exact (bookPivotTransition_mem_on_ray i j _ hit).mpr hjt
  · change bookPivotTransition i j (bookDehomog i (unitaryRayCurve X z t)) =
      bookDehomog j (unitaryRayCurve X y t)
    rw [bookPivotTransition_on_ray i j _ hit hjt,hy,unitaryRayCurve_complex_scale,
      bookDehomog_nonzero_complex_scale j _ _ hjt (inv_ne_zero hj)]

theorem bookPivotTransition_unitary_generator (i j : N) (X : K) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    fderiv ℝ (bookPivotTransition i j) w (deriv (bookUnitaryChartOrbit i X w) 0) =
      deriv (bookUnitaryChartOrbit j X (bookPivotTransition i j w)) 0 := by
  have hT : DifferentiableAt ℝ (bookPivotTransition i j) w :=
    ((bookPivotTransition_hasFDerivAt_complex i j w hw).restrictScalars ℝ).differentiableAt
  have hT' : HasFDerivAt (bookPivotTransition i j) (fderiv ℝ (bookPivotTransition i j) w)
      (bookUnitaryChartOrbit i X w 0) := by
    rw [bookUnitaryChartOrbit_zero]
    exact hT.hasFDerivAt
  have hO : HasDerivAt (bookUnitaryChartOrbit i X w) (deriv (bookUnitaryChartOrbit i X w) 0) 0 :=
    (bookUnitaryChartOrbit_hasDerivAt i X w).differentiableAt.hasDerivAt
  have he : bookUnitaryChartOrbit j X (bookPivotTransition i j w) =ᶠ[𝓝 (0:ℝ)]
      bookPivotTransition i j ∘ bookUnitaryChartOrbit i X w := by
    filter_upwards [bookPivotTransition_unitary_chart_flow i j X w hw] with t h
    exact h.2.symm
  exact (((hT'.comp_hasDerivAt 0 hO).congr_of_eventuallyEq he).deriv).symm

theorem bookAffineUnitaryMoment_differentiableAt (i : N) (X : K) (w : A) :
    DifferentiableAt ℝ (bookAffineUnitaryMoment i X) w :=
  (rayHamiltonian_differentiableAt (ambientUnitaryGenerator X) (bookChartRep i w)
    (pivot_ne_zero_ambient i _ (bookChartRep_pivot_ne i w))).comp w
      (bookChartRep_hasFDerivAt_real i w).differentiableAt

theorem bookPivotTransition_unitary_moment (i j : N) (X : K) (w : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    bookAffineUnitaryMoment j X (bookPivotTransition i j w) = bookAffineUnitaryMoment i X w :=
  bookAffineUnitaryMoment_value_on_ray j X (bookChartRep i w) hw

theorem bookPivotTransition_unitary_moment_jet (i j : N) (X : K) (w u : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    fderiv ℝ (bookAffineUnitaryMoment i X) w u =
      fderiv ℝ (bookAffineUnitaryMoment j X) (bookPivotTransition i j w)
        (fderiv ℝ (bookPivotTransition i j) w u) := by
  have he := bookPivotTransition_fderiv_glue i j w hw (bookAffineUnitaryMoment i X)
    (bookAffineUnitaryMoment j X) (bookAffineUnitaryMoment_differentiableAt j X _)
    (fun v hv => (bookPivotTransition_unitary_moment i j X v hv).symm)
  exact congrArg (fun L : A →L[ℝ] ℝ => L u) he

/-- Both actual chart equations are the same real contraction on any
tangent in the chart overlap, derived using the genuine moment jet. -/
theorem bookPivotTransition_unitary_hamilton_pairing (i j : N) (X : K) (w u : A)
    (hw : w ∈ bookPivotTransitionDomain i j) :
    (bookAffineFSKernel w (deriv (bookUnitaryChartOrbit i X w) 0) u).im =
      (bookAffineFSKernel (bookPivotTransition i j w)
        (deriv (bookUnitaryChartOrbit j X (bookPivotTransition i j w)) 0)
        (fderiv ℝ (bookPivotTransition i j) w u)).im := by
  exact (homework20_3_unitary_affine_hamiltonian_equation i X w u).symm.trans
    ((bookPivotTransition_unitary_moment_jet i j X w u hw).trans
      (homework20_3_unitary_affine_hamiltonian_equation j X (bookPivotTransition i j w)
        (fderiv ℝ (bookPivotTransition i j) w u)))

#print axioms unitaryRayCurve_complex_scale
#print axioms bookPivotTransition_unitary_chart_flow
#print axioms bookPivotTransition_unitary_generator
#print axioms bookPivotTransition_unitary_moment
#print axioms bookPivotTransition_unitary_moment_jet
#print axioms bookPivotTransition_unitary_hamilton_pairing
end CannasHarness.Smooth.Ch26HW20Hopf
