import CannasHarness.Chapter28ActualCompactFullHaarRightInverse
import CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
import CannasHarness.Chapter28ActualOrbitDualSectionAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualCompactFullHaarRightInverse
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
open CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,D)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- The exact original symplectic orthogonal to the previously
constructed actual invariant slice, as a subspace of the same tangent. -/
def actualOriginalFullHaarSliceOrthogonal
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) : Submodule ℝ E :=
  Submodule.orthogonalBilin (actualNativeOrbitBilinear Ω.form p) S.W

theorem actualOriginalFullHaarSliceOrthogonal_invariant
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (h : ψ.stabilizer p) (z : actualOriginalFullHaarSliceOrthogonal ψ p Ω S) :
    actualUnmarkedFullStabilizerDerivative ψ p h z.val ∈ actualOriginalFullHaarSliceOrthogonal ψ p Ω S := by
  let R := actualUnmarkedFullStabilizerDerivative ψ p
  have hInv (x : E) : R h (R h⁻¹ x) = x := by
    change (R h * R h⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  exact actualOrbitOrtho_invariant_of_inverse (actualNativeOrbitBilinear Ω.form p) S.W
    (R h) (R h⁻¹) (actualUnmarkedStabilizerDerivative_preserves_form ψ p Ω hω h) hInv
    (fun w hw ↦ S.slice_invariant h⁻¹ ⟨w,hw⟩) z.property

/-- The native derivative restricted to the same actual orthogonal
subspace, preserving its original normed topology. -/
def actualOriginalFullHaarOrthogonalRep
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω) :
    ψ.stabilizer p →* ((actualOriginalFullHaarSliceOrthogonal ψ p Ω S) ≃L[ℝ]
      (actualOriginalFullHaarSliceOrthogonal ψ p Ω S)) :=
  actualRestrictedLinearNormalRep (actualUnmarkedFullStabilizerDerivative ψ p)
    (actualOriginalFullHaarSliceOrthogonal ψ p Ω S)
    (actualOriginalFullHaarSliceOrthogonal_invariant ψ p Ω S hω)

theorem actualOriginalFullHaarOrthogonalRep_continuous
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω) :
    Continuous (fun h : ψ.stabilizer p ↦
      (actualOriginalFullHaarOrthogonalRep ψ p Ω S hω h).toContinuousLinearMap) :=
  actualRestrictedLinearNormalRep_continuous (actualUnmarkedFullStabilizerDerivative ψ p)
    (actualOriginalFullHaarSliceOrthogonal ψ p Ω S)
    (actualOriginalFullHaarSliceOrthogonal_invariant ψ p Ω S hω)
    (actualUnmarkedFullStabilizerDerivative_operator_continuous ψ p)

/-- Covectors are read in the actual order B(z,u), with z in W^ω
and u in the actual orbital tangent U. -/
def actualOriginalFullHaarOrbitDualReadout
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) :
    (actualOriginalFullHaarSliceOrthogonal ψ p Ω S) →L[ℝ]
      ((actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ) :=
  actualOrbitDualRead (actualNativeOrbitBilinear Ω.form p) (actualOriginalFullHaarOrbitRange ψ p)
    (actualOriginalFullHaarSliceOrthogonal ψ p Ω S)

theorem actualOriginalFullHaarOrbitDualReadout_geometry
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω) :
    let A := actualOriginalFullHaarOrbitDualReadout ψ p Ω S
    let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
    let U := actualOriginalFullHaarOrbitRange ψ p
    let R := actualOriginalFullHaarOrthogonalRep ψ p Ω S hω
    Surjective A ∧ (∀ z : Z, A z = 0 ↔ z.val ∈ U) ∧
      ∀ (h : ψ.stabilizer p) (z : Z), A (R h z) = A z := by
  let U := actualOriginalFullHaarOrbitRange ψ p
  let B := actualNativeOrbitBilinear Ω.form p
  let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
  let A := actualOriginalFullHaarOrbitDualReadout ψ p Ω S
  let R := actualOriginalFullHaarOrthogonalRep ψ p Ω S hω
  have hND : B.Nondegenerate := actualNativeOrbitBilinear_nondegenerate Ω p
  have hRef : B.IsRefl := (actualNativeOrbitBilinear_alt Ω.form p).isRefl
  have hU : U ≤ Submodule.orthogonalBilin B U := by
    rw [← S.orbit_slice_split]
    exact le_sup_left
  have hW : S.W ≤ Submodule.orthogonalBilin B U := by
    rw [← S.orbit_slice_split]
    exact le_sup_right
  have hComp : IsCompl S.W Z := actualSymplecticSummand_isCompl_ortho B hRef S.W S.slice_form_nondegenerate
  refine ⟨actualOrbitDualRead_surjective B hND hRef U S.W hW hComp,
    fun z ↦ actualOrbitDualRead_kernel B hND hRef U S.W hU S.orbit_slice_split z,?_⟩
  intro h z
  apply ContinuousLinearMap.ext
  intro u
  let J := actualUnmarkedFullStabilizerDerivative ψ p
  change B (J h z.val) u.val = B z.val u.val
  calc
    _ = B (J h z.val) (J h u.val) := congrArg (B (J h z.val))
      (actualUnmarkedStabilizerDerivative_fixes_orbit_range ψ p h u.val u.property).symm
    _ = _ := actualUnmarkedStabilizerDerivative_preserves_form ψ p Ω hω h z.val u.val

local instance nativeStabilizerMeasurable (ψ : SmoothAction D G E M) (p : M) :
    MeasurableSpace (ψ.stabilizer p) := borel (ψ.stabilizer p)
local instance nativeStabilizerBorel (ψ : SmoothAction D G E M) (p : M) :
    BorelSpace (ψ.stabilizer p) := ⟨rfl⟩
local instance nativeStabilizerCompact (ψ : SmoothAction D G E M) (p : M) :
    CompactSpace (ψ.stabilizer p) := actualUnmarkedStabilizer_compactSpace ψ p

/-- The actual normalized full-stabilizer integral of the orbit-dual
section, in the original orthogonal subspace. -/
def actualOriginalFullHaarOrbitDualSection
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (s : ((actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ) →ₗ[ℝ]
      actualOriginalFullHaarSliceOrthogonal ψ p Ω S) :
    ((actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ) →ₗ[ℝ] actualOriginalFullHaarSliceOrthogonal ψ p Ω S :=
  actualCompactFullHaarAveragedSection
    (Z := (actualOriginalFullHaarSliceOrthogonal ψ p Ω S : Type))
    (F := (actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ)
    (actualOriginalFullHaarOrthogonalRep ψ p Ω S hω)
    (actualOriginalFullHaarOrthogonalRep_continuous ψ p Ω S hω) s

theorem actualOriginalFullHaarOrbitDualSection_apply
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (s : ((actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ) →ₗ[ℝ]
      actualOriginalFullHaarSliceOrthogonal ψ p Ω S)
    (f : (actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ) :
    actualOriginalFullHaarOrbitDualSection ψ p Ω S hω s f =
      ∫ h : ψ.stabilizer p, actualOriginalFullHaarOrthogonalRep ψ p Ω S hω h (s f)
        ∂actualOriginalFullStabilizerHaar ψ p := rfl

/-- An actual right inverse of the same readout survives averaging;
all section values are fixed by every h in the literal full stabilizer. -/
theorem exists_actualOriginalFullHaarFixedOrbitDualSection
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω) :
    let A := actualOriginalFullHaarOrbitDualReadout ψ p Ω S
    let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
    let F := (actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ
    ∃ s : F →ₗ[ℝ] Z, RightInverse s A ∧
      let C := actualOriginalFullHaarOrbitDualSection ψ p Ω S hω s
      RightInverse C A ∧ ∀ (h : ψ.stabilizer p) (f : F),
        actualUnmarkedFullStabilizerDerivative ψ p h (C f).val = (C f).val := by
  obtain ⟨hSurj,-,hA⟩ := actualOriginalFullHaarOrbitDualReadout_geometry ψ p Ω S hω
  let R := actualOriginalFullHaarOrthogonalRep ψ p Ω S hω
  obtain ⟨s,hs,hC,hFix⟩ := exists_actualCompactFullHaarFixedRightInverse
    (Z := (actualOriginalFullHaarSliceOrthogonal ψ p Ω S : Type))
    (F := (actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ) R
    (actualOriginalFullHaarOrthogonalRep_continuous ψ p Ω S hω)
    (actualOriginalFullHaarOrbitDualReadout ψ p Ω S) hSurj hA
  refine ⟨s,hs,hC,fun h f ↦ ?_⟩
  exact congrArg Subtype.val (hFix h f)

#print axioms actualOriginalFullHaarSliceOrthogonal_invariant
#print axioms actualOriginalFullHaarOrthogonalRep_continuous
#print axioms actualOriginalFullHaarOrbitDualReadout_geometry
#print axioms actualOriginalFullHaarOrbitDualSection_apply
#print axioms exists_actualOriginalFullHaarFixedOrbitDualSection
end CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
