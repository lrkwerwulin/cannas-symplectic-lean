import CannasHarness.Chapter30ActualMarkedChartDefectSolve
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! An injective member of an actual smooth finite-dimensional
family gives a smooth local left inverse and projection. Start
with a genuine left inverse at a single point, shrink to the
open invertible locus of Q₀J(z), and use the existing native
smooth inversion theorem. There is no globally given splitting. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology Filter
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {P Z X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Z] [ChartedSpace P Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
local notation "IZ" => 𝓘(ℝ,P)

/-- A true smooth left inverse on an actual open neighborhood,
with both its left-inverse equation and the original shape of
the open set proved from a pointwise injective jet. -/
theorem exists_actual_smooth_local_leftInverse
    (J : Z→X→L[ℝ]Y) (U : Set Z) (hU : IsOpen U) (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : ContMDiffOn IZ 𝓘(ℝ,X→L[ℝ]Y) ∞ J U) (hInj : Injective (J z₀)) :
    ∃ V : Set Z, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧ ∃ Q : Z→Y→L[ℝ]X,
      ContMDiffOn IZ 𝓘(ℝ,Y→L[ℝ]X) ∞ Q V ∧
      ∀ z ∈ V, (Q z).comp (J z) = ContinuousLinearMap.id ℝ X := by
  obtain ⟨R,hR⟩ := (J z₀).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hInj)
  let Q₀ : Y→L[ℝ]X := LinearMap.toContinuousLinearMap R
  let A : Z→X→L[ℝ]X := fun z ↦ Q₀.comp (J z)
  have hA₀ : A z₀ = ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hR v
  have hQ₀ : ContMDiffOn IZ 𝓘(ℝ,Y→L[ℝ]X) ∞ (fun _ : Z ↦ Q₀) U := contMDiffOn_const
  have hA : ContMDiffOn IZ 𝓘(ℝ,X→L[ℝ]X) ∞ A U := hQ₀.clm_comp hJ
  have hAt : ContinuousAt A z₀ := ((hA z₀ hz₀).contMDiffAt (hU.mem_nhds hz₀)).continuousAt
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  let units : Set (X→L[ℝ]X) := range ((↑) : (X≃L[ℝ]X) → X→L[ℝ]X)
  have hUnits : IsOpen units := ContinuousLinearEquiv.isOpen
  have hA₀u : A z₀ ∈ units := ⟨ContinuousLinearEquiv.refl ℝ X,hA₀.symm⟩
  have hn : A ⁻¹' units ∈ 𝓝 z₀ := hAt (hUnits.mem_nhds hA₀u)
  let V := U ∩ interior (A ⁻¹' units)
  have hv : z₀ ∈ V := ⟨hz₀,mem_interior_iff_mem_nhds.mpr hn⟩
  have hvOpen : IsOpen V := hU.inter isOpen_interior
  have hvU : V ⊆ U := inter_subset_left
  have hAi (z : Z) (hz : z ∈ V) : (A z).IsInvertible := by
    have hi : z ∈ A ⁻¹' units := interior_subset hz.2
    exact hi
  let Q : Z→Y→L[ℝ]X := fun z ↦ (A z).inverse.comp Q₀
  refine ⟨V,hvOpen,hv,hvU,Q,?_,?_⟩
  · exact (actual_contMDiffOn_clmInverse (hA.mono hvU) hAi).clm_comp (hQ₀.mono hvU)
  · intro z hz
    apply ContinuousLinearMap.ext
    intro u
    exact (hAi z hz).inverse_apply_eq.mpr rfl

/-- The actual split projection onto the image of the original
linear map, not just an injective/rank assertion. -/
def actualLocalMarkedProjection (J : Z→X→L[ℝ]Y) (Q : Z→Y→L[ℝ]X) (z : Z) : Y→L[ℝ]Y :=
  (J z).comp (Q z)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [TopologicalSpace Z] in
theorem actual_localMarkedProjection_on_image
    (J : Z→X→L[ℝ]Y) (Q : Z→Y→L[ℝ]X) (z : Z)
    (hQ : (Q z).comp (J z) = ContinuousLinearMap.id ℝ X) (v : X) :
    actualLocalMarkedProjection J Q z (J z v) = J z v := by
  have h := DFunLike.congr_fun hQ v
  exact congrArg (J z) h

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [TopologicalSpace Z] in
theorem actual_localMarkedProjection_range_idempotent
    (J : Z→X→L[ℝ]Y) (Q : Z→Y→L[ℝ]X) (z : Z)
    (hQ : (Q z).comp (J z) = ContinuousLinearMap.id ℝ X) :
    range (actualLocalMarkedProjection J Q z) = range (J z) ∧
      (actualLocalMarkedProjection J Q z).comp (actualLocalMarkedProjection J Q z) =
      actualLocalMarkedProjection J Q z := by
  constructor
  · ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨Q z w,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨J z w,actual_localMarkedProjection_on_image J Q z hQ w⟩
  · apply ContinuousLinearMap.ext
    intro w
    exact actual_localMarkedProjection_on_image J Q z hQ (Q z w)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem actual_localMarkedProjection_contMDiffOn
    (J : Z→X→L[ℝ]Y) (Q : Z→Y→L[ℝ]X) (V : Set Z)
    (hJ : ContMDiffOn IZ 𝓘(ℝ,X→L[ℝ]Y) ∞ J V)
    (hQ : ContMDiffOn IZ 𝓘(ℝ,Y→L[ℝ]X) ∞ Q V) :
    ContMDiffOn IZ 𝓘(ℝ,Y→L[ℝ]Y) ∞ (actualLocalMarkedProjection J Q) V :=
  hJ.clm_comp hQ

#print axioms exists_actual_smooth_local_leftInverse
#print axioms actual_localMarkedProjection_on_image
#print axioms actual_localMarkedProjection_range_idempotent
#print axioms actual_localMarkedProjection_contMDiffOn
end CannasHarness.Smooth.Ch30ActualMarkedBundles
