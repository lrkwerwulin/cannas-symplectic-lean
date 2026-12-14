import CannasHarness.Chapter30ActualProperDHCriticalValues
import CannasHarness.Chapter30ActualLiouvilleLocalFiniteness

/-! Use the actual proper moment and its original Liouville
pushforward in genuine linear dual coordinates. Critical
values transform by the exact derivative chain, and the
original proper pushforward is finite on compact sets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Topology MeasureTheory Manifold
open scoped ContDiff ENNReal Manifold

namespace CannasHarness.Smooth.Ch30ActualRNTest
open Ch30CriticalTarget Ch30DirectRegularSource Ch30IndependentUpstairsDensity
open CannasHarness.Chapter29StandardCircleProductManifold

section FiniteOnCompacts
variable {n : ℕ} {M F : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [TopologicalSpace F] [T2Space F] [MeasurableSpace F] [BorelSpace F]
local notation "ER" => RealCoordinates (2*n)

/-- Exact narrow support for the proper RN construction:
compact preimages have finite mass in the same original eta. -/
theorem actual_native_proper_DH_finite_on_compacts
    (w : SymplecticForm ER M) (η : LiouvilleMeasure w) (f : M→F)
    (hf : IsProperMap f) :
    IsFiniteMeasureOnCompacts (duistermaatHeckmanMeasure η f) := by
  letI : IsLocallyFiniteMeasure η.measure := actual_native_Liouville_locally_finite w η
  refine ⟨fun K hK=>?_⟩
  change Measure.map f η.measure K<⊤
  rw [Measure.map_apply hf.continuous.measurable hK.isClosed.measurableSet]
  exact (hf.isCompact_preimage hK).measure_lt_top

end FiniteOnCompacts

section Coordinates
variable {I M F : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "ER" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ER)
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "IT" => 𝓘(ℝ,TD)
local notation "IF" => 𝓘(ℝ,F)
local instance stockRNCarrierAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

/-- The literal critical VALUE set in the chosen coordinates.
This is an image of critical points, not a level's regular points. -/
def actualOriginalCoordinateCriticalValues (μ : M→TD) (e : TD ≃L[ℝ] F) : Set F :=
  (e ∘ μ) '' (actualNativeRegularSource (E:=ER) (e ∘ μ))ᶜ

omit [IsManifold 𝓘(ℝ,ER) ∞ M] in
theorem actual_original_linear_coordinate_moment_full_rank_iff
    (μ : M→TD) (hm : ContMDiff IE IT ∞ μ) (e : TD ≃L[ℝ] F) (p : M) :
    Surjective (mfderiv IE IF (e ∘ μ) p : ER→L[ℝ]F) ↔
      Surjective (mfderiv IE IT μ p : ER→L[ℝ]TD) := by
  have hμd : MDifferentiableAt IE IT μ p := hm.mdifferentiableAt (by simp)
  have he : HasMFDerivAt IT IF (e : TD→F) (μ p) e.toContinuousLinearMap :=
    e.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  rw [(he.comp p hμd.hasMFDerivAt).mfderiv]
  change Surjective ((e : TD→F) ∘ (mfderiv IE IT μ p : ER→L[ℝ]TD)) ↔ _
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h (e x)
    exact ⟨y,e.injective hy⟩
  · intro h
    exact e.surjective.comp h

omit [IsManifold 𝓘(ℝ,ER) ∞ M] in
theorem actual_original_coordinate_critical_values_eq_image
    (μ : M→TD) (hm : ContMDiff IE IT ∞ μ) (e : TD ≃L[ℝ] F) :
    actualOriginalCoordinateCriticalValues (n:=n) μ e=e '' actualMomentCriticalValueSet (E:=ER) μ := by
  have he : (actualNativeRegularSource (E:=ER) (e ∘ μ))ᶜ=
      {p : M | ¬Surjective (mfderiv IE IT μ p : ER→L[ℝ]TD)} := by
    ext p
    exact not_congr (actual_original_linear_coordinate_moment_full_rank_iff (n:=n) μ hm e p)
  unfold actualOriginalCoordinateCriticalValues actualMomentCriticalValueSet
  rw [he,image_comp]

variable [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]
  [MeasurableSpace F] [BorelSpace F]

/-- The actual critical values are closed and null for the
particular Haar/Lebesgue measure of these coordinates. Its
transport from the dual is by the actual inverse equivalence. -/
theorem actual_original_coordinate_critical_values_closed_haar_null
    (ψ : SmoothAction DD GG ER M) (w : SymplecticForm ER M) (μ : M→TD)
    (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ) (e : TD ≃L[ℝ]F)
    (lam : Measure F) [lam.IsAddHaarMeasure] :
    IsClosed (actualOriginalCoordinateCriticalValues (n:=n) μ e) ∧
      lam (actualOriginalCoordinateCriticalValues (n:=n) μ e)=0 := by
  let C := actualMomentCriticalValueSet (E:=ER) μ
  have hC : IsClosed C := actual_proper_moment_critical_value_set_closed μ hμ.smooth hP
  have heq : actualOriginalCoordinateCriticalValues (n:=n) μ e=e '' C :=
    actual_original_coordinate_critical_values_eq_image (n:=n) μ hμ.smooth e
  rw [heq]
  refine ⟨e.toHomeomorph.isClosedMap _ hC,?_⟩
  let lam₀ : Measure TD := Measure.map e.symm lam
  letI : lam₀.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map _
  have hNull : lam₀ C=0 := actual_original_moment_critical_values_haar_null ψ w μ hμ lam₀
  have he' : (e.symm : F→TD) ⁻¹' C=e '' C := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
    · rintro ⟨x,hx,rfl⟩
      change e.symm (e x)∈C
      rwa [e.symm_apply_apply]
  change Measure.map (e.symm : F→TD) lam C=0 at hNull
  rwa [Measure.map_apply e.symm.continuous.measurable hC.measurableSet,he'] at hNull

end Coordinates
#print axioms actual_native_proper_DH_finite_on_compacts
#print axioms actualOriginalCoordinateCriticalValues
#print axioms actual_original_linear_coordinate_moment_full_rank_iff
#print axioms actual_original_coordinate_critical_values_eq_image
#print axioms actual_original_coordinate_critical_values_closed_haar_null
end CannasHarness.Smooth.Ch30ActualRNTest
