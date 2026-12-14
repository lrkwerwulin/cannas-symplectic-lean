import CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
import CannasHarness.Chapter28ActualOrbitDualLagrangianPair

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalWholeHaarLagrangianDual
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
open CannasHarness.Chapter28ActualOrbitIsotropicDualSection
open CannasHarness.Chapter28ActualOrbitDualLagrangianPair

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

theorem actualOriginalOrbitRange_le_fullHaarSliceOrthogonal
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) :
    actualOriginalFullHaarOrbitRange ψ p ≤ actualOriginalFullHaarSliceOrthogonal ψ p Ω S := by
  intro u hu w hw
  have hW : S.W ≤ Submodule.orthogonalBilin (actualNativeOrbitBilinear Ω.form p)
      (actualOriginalFullHaarOrbitRange ψ p) := by
    rw [← S.orbit_slice_split]
    exact le_sup_right
  exact (actualNativeOrbitBilinear_alt Ω.form p).isRefl u w (hW hw u hu)

/-- Average a true indexed right inverse over the whole original
stabilizer, then correct its image by the signed positive half-slope
in U. The original covector occupies the first form slot. Inside
W^ω, the literal embedded U and the corrected image are genuinely
complementary Lagrangians. No lattice mark, connectedness, or
independently supplied section is used. -/
theorem exists_actualOriginalWholeHaarLagrangianDual
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω) :
    let U := actualOriginalFullHaarOrbitRange ψ p
    let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
    let F := U →L[ℝ] ℝ
    let B := actualNativeOrbitBilinear Ω.form p
    let A := actualOriginalFullHaarOrbitDualReadout ψ p Ω S
    ∃ s : F →ₗ[ℝ] Z, RightInverse s A ∧
      let S₀ := actualOriginalFullHaarOrbitDualSection ψ p Ω S hω s
      let C := actualOrbitIsotropicCorrection B U Z
        (actualOriginalOrbitRange_le_fullHaarSliceOrthogonal ψ p Ω S) S₀
      let Y := (Z.subtype.comp C).range
      let U₀ := U.comap Z.subtype
      let Y₀ := C.range
      RightInverse S₀ A ∧ RightInverse C A ∧
      (∀ (h : ψ.stabilizer p) (f : F),
        actualUnmarkedFullStabilizerDerivative ψ p h (C f).val = (C f).val) ∧
      (∀ f g : F, B (C f).val (C g).val = 0) ∧
      IsCompl U₀ Y₀ ∧ Submodule.orthogonalBilin (B.restrict Z) U₀ = U₀ ∧
      Submodule.orthogonalBilin (B.restrict Z) Y₀ = Y₀ ∧
      U ⊔ Y = Z ∧ IsCompl U (Y ⊔ S.W) ∧
      (∀ (h : ψ.stabilizer p) (z : Z), actualUnmarkedFullStabilizerDerivative ψ p h z.val = z.val) ∧
      ∀ (u v : U) (f g : F) (w z : S.W),
        B (u.val+(C f).val+w.val) (v.val+(C g).val+z.val) =
          f v-g u+(B.restrict S.W) w z := by
  let U := actualOriginalFullHaarOrbitRange ψ p
  let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
  let F := U →L[ℝ] ℝ
  let B := actualNativeOrbitBilinear Ω.form p
  let A := actualOriginalFullHaarOrbitDualReadout ψ p Ω S
  let J := actualUnmarkedFullStabilizerDerivative ψ p
  have hUZ : U ≤ Z := actualOriginalOrbitRange_le_fullHaarSliceOrthogonal ψ p Ω S
  have hB : B.IsAlt := actualNativeOrbitBilinear_alt Ω.form p
  have hU : U ≤ Submodule.orthogonalBilin B U := by
    rw [← S.orbit_slice_split]
    exact le_sup_left
  have hW : S.W ≤ Submodule.orthogonalBilin B U := by
    rw [← S.orbit_slice_split]
    exact le_sup_right
  obtain ⟨-,hKer,-⟩ := actualOriginalFullHaarOrbitDualReadout_geometry ψ p Ω S hω
  obtain ⟨s,hs,hS₀,hFix⟩ := exists_actualOriginalFullHaarFixedOrbitDualSection ψ p Ω S hω
  let S₀ := actualOriginalFullHaarOrbitDualSection ψ p Ω S hω s
  let C := actualOrbitIsotropicCorrection B U Z hUZ S₀
  let Y := (Z.subtype.comp C).range
  obtain ⟨hC,hCY⟩ := actualOrbitIsotropicCorrection_spec B hB U Z hU hUZ S₀ hS₀
  have hCF (h : ψ.stabilizer p) (f : F) : J h (C f).val = (C f).val :=
    actualOrbitIsotropicCorrection_fixed B U Z hUZ S₀ (J h).toContinuousLinearMap.toLinearMap
      (fun u ↦ actualUnmarkedStabilizerDerivative_fixes_orbit_range ψ p h u.val u.property)
      (hFix h) f
  obtain ⟨hCompZ,hLagU,hLagY⟩ :=
    actualOrbitDualSection_lagrangian_pair B hB.isRefl U Z hU hUZ hKer C hC hCY
  have hSplit : U ⊔ Y = Z := actualOrbitSection_sup_eq_originalOrthogonal B U S.W hUZ hKer C hC
  have hWZ : IsCompl S.W Z :=
    actualSymplecticSummand_isCompl_ortho B hB.isRefl S.W S.slice_form_nondegenerate
  obtain ⟨-,-,hSplE⟩ := actualOrbitDualSection_split B U S.W hW hB.isRefl hWZ hKer C hC
  have hZF (h : ψ.stabilizer p) (z : Z) : J h z.val = z.val := by
    have hz : z.val ∈ U ⊔ Y := hSplit.symm ▸ z.property
    obtain ⟨u,hu,y,hy,hyz⟩ := Submodule.mem_sup.mp hz
    obtain ⟨f,hfy⟩ := hy
    have hJY : J h y = y := by
      rw [← hfy]
      exact hCF h f
    rw [← hyz,map_add,actualUnmarkedStabilizerDerivative_fixes_orbit_range ψ p h u hu,hJY]
  exact ⟨s,hs,hS₀,hC,hCF,hCY,hCompZ,hLagU,hLagY,hSplit,hSplE,hZF,
    actualOrbitIsotropicSplit_tensor B hB U S.W hU hW C hC hCY⟩

#print axioms actualOriginalOrbitRange_le_fullHaarSliceOrthogonal
#print axioms exists_actualOriginalWholeHaarLagrangianDual
end CannasHarness.Chapter28ActualOriginalWholeHaarLagrangianDual
