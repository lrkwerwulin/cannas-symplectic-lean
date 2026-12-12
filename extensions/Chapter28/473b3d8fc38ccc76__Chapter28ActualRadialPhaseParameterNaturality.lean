import CannasHarness.Chapter28ActualCircleSingularRadialFactor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
open scoped ContDiff
namespace CannasHarness.Chapter28ActualRadialPhaseParameterNaturality
open CannasHarness.Chapter28ActualClosedStripHadamard
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- Division on the dense positive-radius part and continuity on
the fixed closed squared box uniquely determine the same phase at
radius zero. Equality on the collapsed slice is a conclusion. -/
theorem actualSquaredRadiusFactor_unique (C:Set P) (r:ℝ) (hr:0<r)
    (f:P × Complex→Complex) (a b:P×ℝ→Complex)
    (ha:ContinuousOn a (squaredRadiusBox C r)) (hb:ContinuousOn b (squaredRadiusBox C r))
    (hA:∀x∈complexRadiusBox C r,f x=x.2*a (x.1,‖x.2‖^2))
    (hB:∀x∈complexRadiusBox C r,f x=x.2*b (x.1,‖x.2‖^2)) :
    EqOn a b (squaredRadiusBox C r) := by
  let Q := squaredRadiusBox C r
  let S := C×ˢIoc (0:ℝ) (r^2)
  have hSQ : S⊆Q := fun _ hx↦⟨hx.1,hx.2.1.le,hx.2.2⟩
  have hQS : Q⊆closure S := by
    rw [closure_prod_eq,closure_Ioc (pow_pos hr 2).ne]
    exact fun _ hx↦⟨subset_closure hx.1,hx.2⟩
  have hE : EqOn a b S := by
    rintro ⟨p,s⟩ ⟨hp,hs⟩
    let z : Complex := (Real.sqrt s:Complex)
    have he : ‖z‖=Real.sqrt s := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have he' : ‖z‖^2=s := by rw [he,Real.sq_sqrt hs.1.le]
    have hD : (p,z)∈complexRadiusBox C r := by
      refine ⟨hp,?_⟩
      rw [mem_closedBall_zero_iff,he]
      exact (Real.sqrt_le_left hr.le).mpr hs.2
    have h := (hA (p,z) hD).symm.trans (hB (p,z) hD)
    change z*a (p,‖z‖^2)=z*b (p,‖z‖^2) at h
    rw [he'] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hs.1).ne') h
  exact hE.of_subset_closure ha hb hSQ hQS

/-- An independent actual action on the parameter body under
which the original complex component is invariant also leaves
its radial factor invariant, even where that component vanishes.
This transfers the actual symmetry by the dense-layer uniqueness
rather than assuming a selected extension at the zero stratum. -/
theorem actualCircleRadialFactor_parameterInvariant
    (C:Set P) (r:ℝ) (hr:0<r) (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:P × Complex→Complex) (hf:ContDiffOn ℝ ∞ f (complexRadiusBox C r))
    (hEq:ActualCircleRotationEquivariantOn f (complexRadiusBox C r))
    (T:P→P) (hT:ContinuousOn T C) (hMC:MapsTo T C C)
    (hInv:∀x∈complexRadiusBox C r,f (T x.1,x.2)=f x) :
    ∀x∈squaredRadiusBox C r,actualCircleRadialFactor C r f (T x.1,x.2)=
      actualCircleRadialFactor C r f x := by
  let a := actualCircleRadialFactor C r f
  let U := squaredRadiusBox C r
  let v : P×ℝ→P×ℝ := fun x↦(T x.1,x.2)
  have ha : ContinuousOn a U :=
    (actualCircleRadialFactor_smooth C r hr hCl hCv hInt f hf hEq).continuousOn
  have hP : MapsTo (Prod.fst:P×ℝ→P) U C := fun _ hx↦hx.1
  have hC : ContinuousOn v U := (hT.comp continuous_fst.continuousOn hP).prodMk continuous_snd.continuousOn
  have hQ : MapsTo v U U := fun _ hx↦⟨hMC hx.1,hx.2⟩
  have hRight := actualCircleRadialFactor_factor C r hr hCv hInt f hf hEq
  have hLeft (x:P × Complex) (hx:x∈complexRadiusBox C r) :
      f x=x.2*(a∘v) (x.1,‖x.2‖^2) := by
    have hx' : (T x.1,x.2)∈complexRadiusBox C r := ⟨hMC hx.1,hx.2⟩
    exact (hInv x hx).symm.trans (hRight (T x.1,x.2) hx')
  exact actualSquaredRadiusFactor_unique C r hr f (a∘v) a (ha.comp hC hQ) ha hLeft hRight

/-- The native derivative here is the full within-derivative on
the closed box, including the original independent parameters,
not the singular derivative of the bare square root. -/
theorem actualCircleRadialFactor_hasFDerivWithinAt
    (C:Set P) (r:ℝ) (hr:0<r) (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:P × Complex→Complex) (hf:ContDiffOn ℝ ∞ f (complexRadiusBox C r))
    (hEq:ActualCircleRotationEquivariantOn f (complexRadiusBox C r))
    (x:P×ℝ) (hx:x∈squaredRadiusBox C r) :
    HasFDerivWithinAt (actualCircleRadialFactor C r f)
      (actualEvenSquareLiftJet C r (actualMeridianDivision C r (actualCircleSignedSlice f))
        (actualSquareRootRead x)) (squaredRadiusBox C r) x := by
  let g := actualCircleSignedSlice f
  have hg := actualCircleSignedSlice_smooth C r f hf
  exact actualEvenSquareRead_hasFDerivWithinAt C r hr hCl hCv hInt _
    (actualMeridianDivision_smooth C r hr hCl hCv hInt g hg)
    (actualMeridianDivision_even_of_odd C r hr hCv hInt g hg (actualCircleSignedSlice_odd C r f hEq)) x hx

#print axioms actualSquaredRadiusFactor_unique
#print axioms actualCircleRadialFactor_parameterInvariant
#print axioms actualCircleRadialFactor_hasFDerivWithinAt
end CannasHarness.Chapter28ActualRadialPhaseParameterNaturality
