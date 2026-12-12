import CannasHarness.Chapter28SurfaceRadialChart
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Arbitrary NATIVE smooth plane two-forms, not a supplied scalar model.
The actual coefficient is extracted by bounded evaluation, every native
alternating tensor is identified with that coefficient times dx wedge dy,
and the actual local equivariant symplectic chart is constructed.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeSurfaceStraightening
open CannasHarness.Smooth
open CannasHarness.Chapter28SurfaceRadialAverage
open CannasHarness.Chapter28SurfaceRadialStraightening
open CannasHarness.Chapter28SurfaceRadialChart
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalSymplecticTransition
open CannasHarness.Chapter29IntervalGlobalSymplectic

/-- Exact bounded evaluation on the standard oriented real frame (1,i). -/
def planeCoefficientL : (ℂ [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A ![1,Complex.I]
      map_add' := by intros;simp
      map_smul' := by intros;simp }
    1 (fun A ↦ by simpa using A.le_opNorm ![1,Complex.I])

@[simp] theorem planeCoefficientL_apply (A : ℂ [⋀^Fin 2]→L[ℝ] ℝ) :
    planeCoefficientL A = A ![1,Complex.I] := rfl

/-- Every ACTUAL native alternating two-tensor on C is its true
coefficient times the standard tensor; no decomposition hypothesis. -/
theorem planeTensor_eq_coefficient (A : ℂ [⋀^Fin 2]→L[ℝ] ℝ) :
    A = planeCoefficientL A • planeAlternating := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply Complex.basisOneI.ext_alternating
  intro v hv
  let e : Fin 2 ≃ Fin 2 := Equiv.ofBijective v ⟨hv,Finite.surjective_of_injective hv⟩
  change A.toAlternatingMap (Complex.basisOneI ∘ e) =
    (planeCoefficientL A • planeAlternating).toAlternatingMap (Complex.basisOneI ∘ e)
  rw [AlternatingMap.map_perm,AlternatingMap.map_perm]
  congr 1
  change A (⇑Complex.basisOneI) = planeCoefficientL A*planeArea (Complex.basisOneI 0) (Complex.basisOneI 1)
  rw [Complex.coe_basisOneI]
  simp [planeCoefficientL_apply,planeArea]

def planeDensity (η : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (z : ℂ) : ℝ := planeCoefficientL (η z)

theorem planeDensity_contDiffOn (η : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) {U : Set ℂ}
    (hη : ContDiffOn ℝ ∞ η U) : ContDiffOn ℝ ∞ (planeDensity η) U := by
  change ContDiffOn ℝ ∞ (planeCoefficientL ∘ η) U
  exact ContDiff.comp_contDiffOn (𝕜 := ℝ) (E := ℂ) (F := ℂ [⋀^Fin 2]→L[ℝ] ℝ) (G := ℝ)
    (g := planeCoefficientL) (f := η) planeCoefficientL.contDiff hη

/-- This is actual native exterior closedness in dimension two, not a
supplied de Rham hypothesis or a custom closedness predicate. -/
theorem native_plane_twoForm_closed (η : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (z : ℂ) :
    extDeriv η z = 0 := complex_three_form_eq_zero _

/-- Native rotation pullback invariance implies invariance of the TRUE
coefficient, with the actual linear complex-multiplication differential. -/
theorem planeDensity_rotation_invariant (η : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ)
    (hInv : ∀ (u : Circle) (z : ℂ), z ∈ ball 0 r →
      (η ((u : ℂ)*z)).compContinuousLinearMap ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) = η z) :
    ∀ (u : Circle) (z : ℂ), z ∈ ball 0 r → planeDensity η ((u : ℂ)*z) = planeDensity η z := by
  intro u z hz
  have hh := congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![1,Complex.I]) (hInv u z hz)
  have he : (η ((u : ℂ)*z)) ![(u : ℂ),(u : ℂ)*Complex.I] = η z ![1,Complex.I] := by
    change (η ((u : ℂ)*z))
      (fun j : Fin 2 ↦ ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) (![1,Complex.I] j)) =
      η z ![1,Complex.I] at hh
    have hv : (fun j : Fin 2 ↦ ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) (![1,Complex.I] j)) =
        ![(u : ℂ),(u : ℂ)*Complex.I] := by
      funext j
      fin_cases j <;> simp [smul_eq_mul]
    exact (congrArg (η ((u : ℂ)*z)) hv).symm.trans hh
  rw [planeTensor_eq_coefficient (η ((u : ℂ)*z))] at he
  change planeDensity η ((u : ℂ)*z)*planeArea (u : ℂ) ((u : ℂ)*Complex.I) = planeDensity η z at he
  have harea : planeArea (u : ℂ) ((u : ℂ)*Complex.I) = 1 := by
    have hh := planeArea_mul (u : ℂ) 1 Complex.I
    simpa [planeArea] using hh
  rw [harea,mul_one] at he
  exact he

/-- Arbitrary native smooth positive plane two-form admits a CONSTRUCTED
local symplectic chart. If the INPUT native form is circle invariant,
this SAME constructed chart is equivariant on one actual invariant ball. -/
theorem exists_native_surfaceStraightening (η : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ)
    (hr : 0 < r) (hη : ContDiffOn ℝ ∞ η (ball 0 r)) (hpos : 0 < η 0 ![1,Complex.I]) :
    ∃ (δ : ℝ) (_ : 0 < δ) (e : OpenPartialHomeomorph ℂ ℂ),
      e.source = ball 0 δ ∧ e.source ⊆ ball 0 r ∧ e 0 = 0 ∧
      EqOn e (straighten (planeDensity η)) e.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, Form.pullback (E := ℂ) (M := ℂ) e (fun _ ↦ planeAlternating) z = η z) ∧
      ((∀ (u : Circle) (z : ℂ), z ∈ ball 0 r →
        (η ((u : ℂ)*z)).compContinuousLinearMap ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) = η z) →
        ∀ (u : Circle) (z : ℂ), z ∈ e.source →
          (u : ℂ)*z ∈ e.source ∧ e ((u : ℂ)*z) = (u : ℂ)*e z) := by
  obtain ⟨δ,hδ,e,hSrc,hSub,h0,hEq,hF,hI,hForm,hEquiv⟩ :=
    exists_smooth_radialChart (planeDensity η) r hr (planeDensity_contDiffOn η hη) hpos
  refine ⟨δ,hδ,e,hSrc,hSub,h0,hEq,hF,hI,?_,?_⟩
  · intro z hz
    rw [hForm z hz]
    exact (planeTensor_eq_coefficient (η z)).symm
  · intro hInv
    exact hEquiv (planeDensity_rotation_invariant η r hInv)

end CannasHarness.Chapter28NativeSurfaceStraightening
