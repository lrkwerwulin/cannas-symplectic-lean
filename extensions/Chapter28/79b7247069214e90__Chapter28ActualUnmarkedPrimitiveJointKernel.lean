import CannasHarness.Chapter28ActualUnmarkedPrimitiveWeightRate
import CannasHarness.Chapter28ActualPrimitiveCommonEqualityChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedPrimitiveJointKernel
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualUnmarkedPrimitiveChartDifferential
open CannasHarness.Chapter28ActualUnmarkedPrimitiveWeightRate
open CannasHarness.Chapter28ActualPrimitiveMovingPlane
open CannasHarness.Chapter28ActualPrimitiveCommonEqualityChart

variable {K N E M : Type} [Fintype K] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- The literal primitive infinitesimals simultaneously vanish
exactly on the original symplectic orthogonal of the whole-H
slice. The coordinates are those of the actual complex weight
basis; no ambient integral mark enters the identification. -/
theorem actualUnmarkedPrimitive_linearization_jointKernel
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (hp : ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) p = p)
    (χ : (ψ.stabilizer p) ≃ₜ* T)
    (hInv : ∀ t : T, (χ.symm t).val = actualIntegerArrayMonomial a t)
    (Ω : SymplecticForm E M) (hω : ψ.IsSymplectic Ω)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ b : Basis K ℂ S.W,
      (∀ (t : T) (j : K), (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E)
        (b j).val = ((t j : ℂ) • b j).val) →
      ∀ x : E, (∀ k : K, actualUnmarkedPrimitiveCircleLinearization ψ p a k x = 0) ↔
        x ∈ actualOriginalFullHaarSliceOrthogonal ψ p Ω S := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro b hb x
  let B := actualNativeOrbitBilinear Ω.form p
  let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
  have hWZ : IsCompl S.W Z := actualSymplecticSummand_isCompl_ortho
    B (actualNativeOrbitBilinear_alt Ω.form p).isRefl S.W S.slice_form_nondegenerate
  have hRates := actualUnmarkedPrimitiveCircleLinearization_weight_lines ψ p a hp χ hInv Ω S P b hb
  have hZ (k : K) (y : E) (hy : y ∈ Z) :
      actualUnmarkedPrimitiveCircleLinearization ψ p a k y = 0 :=
    actualUnmarkedPrimitiveCircleLinearization_zero_on_sliceOrthogonal ψ p a hp Ω S hω k y hy
  constructor
  · intro hx
    apply (Submodule.projectionOnto_apply_eq_zero_iff hWZ).mp
    apply b.repr.injective
    ext k
    rw [map_zero,Finsupp.zero_apply]
    let Y := actualUnmarkedPrimitiveCircleLinearization ψ p a k
    obtain ⟨c,A,hA,hCA,hY⟩ :=
      exists_actualPrimitiveMovingPlane S.W Z hWZ P Y (hZ k) b k (hRates k).1 (hRates k).2
    have hCoord := actualPrimitiveCoordinate_eq_sliceProjection S.W Z hWZ P Y c A hCA hY
      (hZ k) b k hA (hRates k).2 x
    rw [← hCoord]
    have hkill : Y x = 0 := hx k
    rw [hY] at hkill
    have hpi : (2*Real.pi:ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hA0 : A (Complex.I * c x) = 0 := (smul_eq_zero.mp hkill).resolve_left hpi
    have hc0 : Complex.I * c x = 0 := by
      rw [←hCA (Complex.I * c x),hA0,map_zero]
    exact (mul_eq_zero.mp hc0).resolve_left Complex.I_ne_zero
  · intro hx k
    exact hZ k x hx

#print axioms actualUnmarkedPrimitive_linearization_jointKernel
end CannasHarness.Chapter28ActualUnmarkedPrimitiveJointKernel
