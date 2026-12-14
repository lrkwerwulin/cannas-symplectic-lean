import CannasHarness.Chapter11HoferNativeLemma20ActualMobiusC0Winding

/-! Literal C⁰ endpoint-lift and genuine analytic winding checks.
The intermediate path has no smoothness or derivative field. -/
set_option autoImplicit false
set_option warningAsError true
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferNativeBubble CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "J" => (Icc (0:ℝ) 1)
local notation "k" => (2*Real.pi)
local notation "e" => Complex.equivRealProdCLM.symm
local notation "orig" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily

theorem rawActualHofer1993RelativeC0BoundaryPhaseContinuation
    (q : ℝ→ℝ→ℂ)
    (hCont : ContinuousOn (fun z : ℝ×ℝ=>q z.1 z.2) (J×ˢJ))
    (hLoop : ∀ s∈J,q s 1=q s 0) (hN : ∀ s∈J,∀ t∈J,q s t≠0)
    (m : ℝ) (θ : ℝ→ℝ) (hθ : ContinuousOn θ J)
    (hPh : ∀ t∈J,q 0 t=(‖q 0 t‖:ℂ)*Complex.exp ((θ t:ℂ)*Complex.I))
    (hStep : θ 1-θ 0=k*m) (s : ℝ) (hs : s∈J) :
    ∃ φ : ℝ→ℝ, ContinuousOn φ J ∧
      (∀ t∈J,q s t=(‖q s t‖:ℂ)*Complex.exp ((φ t:ℂ)*Complex.I)) ∧
      φ 1-φ 0=k*m :=
  (native_hofer_actual_C0_nonzero_boundary_homotopy_preserves_angle_class
    isCompact_Icc isPreconnected_Icc q hCont hLoop hN (left_mem_Icc.mpr zero_le_one) hs m).mp
    ⟨θ,hθ,hPh,hStep⟩

theorem rawActualHofer1993OriginalMobiusBishopIntegralWindingOne (n : ℕ) :
    (∫ t in (0:ℝ)..1,(
      e (fderiv ℝ ((orig).filling n) (nativeHoferCircle 1 t) (nativeHoferCircleVelocity 1 t))/
      e ((orig).filling n (nativeHoferCircle 1 t))).im)=k := by
  have h := native_hofer_S3_original_actual_escaping_Bishop_rows_have_winding_one n
  change (∫ t in (0:ℝ)..1,(
      e (fderiv ℝ ((orig).filling n) (nativeHoferCircle 1 t) (nativeHoferCircleVelocity 1 t))/
      e ((orig).filling n (nativeHoferCircle 1 t))).im)/k=1 at h
  exact ((div_eq_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)).mp h).trans (one_mul _)

#print axioms rawActualHofer1993RelativeC0BoundaryPhaseContinuation
#print axioms rawActualHofer1993OriginalMobiusBishopIntegralWindingOne
#print axioms actual_native_bishop_radial_nonzero_C0_homotopy_from_seed_winding_one
