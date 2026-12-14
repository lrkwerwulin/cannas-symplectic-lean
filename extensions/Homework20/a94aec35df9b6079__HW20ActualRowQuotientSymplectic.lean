import CannasHarness.HW20ActualRowQuotientFormCoordinates
import CannasHarness.HW20ActualRowConstantPullbackCalculus

/-! Smoothness and exact signed exterior zero of the same pointwise
descended HW20(1) field in every genuine native quotient chart.
No alternate form, imported manifold integration, or extra manifold
carrier is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

noncomputable section
open Set Filter Topology ContinuousAlternatingMap
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.HW20ActualRowQuotientSymplectic

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.HW20ActualRowQuotientFormCoordinates
open CannasHarness.Smooth.HW20ActualRowConstantPullbackCalculus

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "R" => Matrix ι κ ℂ
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ

omit [DecidableEq ι] in
private theorem row_ambient_finite : FiniteDimensional ℝ R := by
  change FiniteDimensional ℝ (ι → κ → ℂ)
  infer_instance

omit [DecidableEq ι] in
private theorem row_quotient_model_finite : FiniteDimensional ℝ E := by
  change FiniteDimensional ℝ (ι → ActualRowComplementIndex ι κ → ℂ)
  infer_instance

local instance : FiniteDimensional ℝ R := row_ambient_finite
local instance : FiniteDimensional ℝ E := row_quotient_model_finite
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}

theorem actualRowQuotientFormInWindow_smooth (w : ActualRowSaturatedSliceWindow A d e) :
    ContDiffOn ℝ ∞ (actualRowQuotientFormInChart (actualRowQuotientFixedChart w))
      (actualRowQuotientFixedChart w).target := by
  let C := actualRowQuotientFixedChart w
  let Φ := actualRowQuotientCoordinateMatrix w
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Φ) C.target :=
    (actualRowQuotientCoordinateMatrix_smooth w).fderiv_of_isOpen C.open_target (by simp)
  exact (degreeTwoConstantPullback_smoothOn (actualRectangularStandardForm ι κ) hD).congr
    (fun x hx ↦ actualRowQuotientFormInChart_eq w x hx)

/-- Genuine signed exterior zero of the native chart coefficient,
not a premise or a substitute de Rham differential. -/
theorem actualRowQuotientFormInWindow_exterior_zero (w : ActualRowSaturatedSliceWindow A d e)
    (x : E) (hx : x ∈ (actualRowQuotientFixedChart w).target) :
    alternatizeUncurryFin
      (fderiv ℝ (actualRowQuotientFormInChart (actualRowQuotientFixedChart w)) x) = 0 := by
  let C := actualRowQuotientFixedChart w
  let Φ := actualRowQuotientCoordinateMatrix w
  let a := actualRectangularStandardForm ι κ
  have hN := C.open_target.mem_nhds hx
  have hF : ContDiffAt ℝ ∞ Φ x := (actualRowQuotientCoordinateMatrix_smooth w).contDiffAt hN
  have hEq : actualRowQuotientFormInChart C =ᶠ[𝓝 x]
      (fun y ↦ a.compContinuousLinearMap (fderiv ℝ Φ y)) := by
    filter_upwards [hN] with y hy
    exact actualRowQuotientFormInChart_eq w y hy
  change alternatizeUncurryFin (fderiv ℝ (actualRowQuotientFormInChart C) x) = 0
  rw [hEq.fderiv_eq]
  exact degreeTwoConstantPullback_exterior_eq_zero a hF

/-- The same cancellation in the literal (+,-,+) three-slot order. -/
theorem actualRowQuotientFormInWindow_cyclic_zero (w : ActualRowSaturatedSliceWindow A d e)
    (x u v z : E) (hx : x ∈ (actualRowQuotientFixedChart w).target) :
    let D := fderiv ℝ (actualRowQuotientFormInChart (actualRowQuotientFixedChart w)) x
    D u ![v,z] - D v ![u,z] + D z ![u,v] = 0 := by
  let D := fderiv ℝ (actualRowQuotientFormInChart (actualRowQuotientFixedChart w)) x
  have he : alternatizeUncurryFin D ![u,v,z] = 0 :=
    congrArg (fun a : E [⋀^Fin 3]→L[ℝ] ℝ ↦ a ![u,v,z])
      (actualRowQuotientFormInWindow_exterior_zero w x hx)
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_three] at he
  have h₀ : Fin.removeNth (0 : Fin 3) (![u,v,z] : Fin 3 → E) = ![v,z] := by
    funext j
    fin_cases j
    · exact congrArg (![u,v,z] : Fin 3 → E)
        (show (0 : Fin 3).succAbove (0 : Fin 2) = 1 by decide)
    · exact congrArg (![u,v,z] : Fin 3 → E)
        (show (0 : Fin 3).succAbove (1 : Fin 2) = 2 by decide)
  have h₁ : Fin.removeNth (1 : Fin 3) (![u,v,z] : Fin 3 → E) = ![u,z] := by
    funext j
    fin_cases j
    · exact congrArg (![u,v,z] : Fin 3 → E)
        (show (1 : Fin 3).succAbove (0 : Fin 2) = 0 by decide)
    · exact congrArg (![u,v,z] : Fin 3 → E)
        (show (1 : Fin 3).succAbove (1 : Fin 2) = 2 by decide)
  have h₂ : Fin.removeNth (2 : Fin 3) (![u,v,z] : Fin 3 → E) = ![u,v] := by
    funext j
    fin_cases j
    · exact congrArg (![u,v,z] : Fin 3 → E)
        (show (2 : Fin 3).succAbove (0 : Fin 2) = 0 by decide)
    · exact congrArg (![u,v,z] : Fin 3 → E)
        (show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide)
  rw [h₀,h₁,h₂] at he
  change (-1 : ℤ)^((0 : Fin 3) : ℕ) • D u ![v,z] +
    (-1 : ℤ)^((1 : Fin 3) : ℕ) • D v ![u,z] +
    (-1 : ℤ)^((2 : Fin 3) : ℕ) • D z ![u,v] = 0 at he
  norm_num at he
  linarith

theorem actualRowQuotientForm_nativeAtlas_smooth (C : OpenPartialHomeomorph Q E)
    (hC : C ∈ atlas E Q) :
    ContDiffOn ℝ ∞ (actualRowQuotientFormInChart C) C.target := by
  change C ∈ Set.range actualRowOrbitChartFamily at hC
  obtain ⟨s,rfl⟩ := hC
  exact actualRowQuotientFormInWindow_smooth s.2.2.2

/-- Original locally defined exterior derivative within every native
atlas target. This is the canonical alternatizeUncurryFin formula. -/
theorem actualRowQuotientForm_nativeAtlas_exterior_zero (C : OpenPartialHomeomorph Q E)
    (hC : C ∈ atlas E Q) (x : E) (hx : x ∈ C.target) :
    alternatizeUncurryFin (fderivWithin ℝ (actualRowQuotientFormInChart C) C.target x) = 0 := by
  rw [fderivWithin_of_isOpen C.open_target hx]
  change C ∈ Set.range actualRowOrbitChartFamily at hC
  obtain ⟨s,rfl⟩ := hC
  exact actualRowQuotientFormInWindow_exterior_zero s.2.2.2 x hx

/-- The same descended pointwise tensor is smooth and closed in the
actual native atlas, nondegenerate at every actual quotient point,
and has the same exact original pullback. No different bundled
symplectic form or structure is introduced. -/
theorem actualRowQuotientPointwiseTwoForm_native_symplectic_properties :
    (∀ C : OpenPartialHomeomorph Q E, C ∈ atlas E Q →
      ContDiffOn ℝ ∞ (actualRowQuotientFormInChart C) C.target) ∧
    (∀ C : OpenPartialHomeomorph Q E, C ∈ atlas E Q → ∀ x ∈ C.target,
      alternatizeUncurryFin (fderivWithin ℝ (actualRowQuotientFormInChart C) C.target x) = 0) ∧
    (∀ (q : Q) (u : E), (∀ v : E, actualRowQuotientPointwiseTwoForm q ![u,v] = 0) → u = 0) ∧
    (∀ A : Z, (actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A)).compContinuousLinearMap
      (actualRowQuotientDifferential A) = actualRowRestrictedTwoForm A) :=
  ⟨actualRowQuotientForm_nativeAtlas_smooth,actualRowQuotientForm_nativeAtlas_exterior_zero,
    actualRowQuotientPointwiseTwoForm_nondegenerate,actualRowQuotientPointwiseTwoForm_pullback⟩

#print axioms actualRowQuotientFormInWindow_smooth
#print axioms actualRowQuotientFormInWindow_exterior_zero
#print axioms actualRowQuotientFormInWindow_cyclic_zero
#print axioms actualRowQuotientForm_nativeAtlas_smooth
#print axioms actualRowQuotientForm_nativeAtlas_exterior_zero
#print axioms actualRowQuotientPointwiseTwoForm_native_symplectic_properties
end CannasHarness.Smooth.HW20ActualRowQuotientSymplectic
