import CannasHarness.Chapter28ActualUnmarkedPrimitiveJointKernel
import CannasHarness.Chapter27NativeMomentCriticalComponents

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedCentralFiberFermat
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualUnmarkedPrimitiveChartDifferential
open CannasHarness.Chapter28ActualUnmarkedPrimitiveJointKernel

variable {K N E M : Type} [Fintype K] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- An attained simultaneous primitive level is carried into the
actual fixed complement in any original equivariant chart about p.
At a nearby q on that level, each scalar value is locally maximal
at q itself. Native Fermat kills the actual fields at q, and true
chart equivariance reduces them to the simultaneous primitive kernel.
Only the finitely many genuine local maxima at p were needed. -/
theorem actualUnmarkedPrimitiveLevels_near_lie_in_fixedComplement
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (hp : ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) p = p)
    (χ : (ψ.stabilizer p) ≃ₜ* T)
    (hInv : ∀ t : T, (χ.symm t).val = actualIntegerArrayMonomial a t)
    (Ω : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hω : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W)
    (e : PartialDiffeomorph Iₘ Iₘ M E ∞) (he : p ∈ e.source)
    (hEquiv : ∀ q ∈ e.source, ∀ t : T,
      e (ψ.action (actualIntegerArrayMonomial a t) q) =
        (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E) (e q))
    (hMax : ∀ k : K, IsLocalMax (fun q : M ↦ μ q (actualUnmarkedPrimitiveAmbientVelocity a k)) p) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ b : Basis K ℂ S.W,
      (∀ (t : T) (j : K), (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E)
        (b j).val = ((t j : ℂ) • b j).val) →
      ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧
        ∀ q ∈ V, (∀ k : K, μ q (actualUnmarkedPrimitiveAmbientVelocity a k) =
          μ p (actualUnmarkedPrimitiveAmbientVelocity a k)) →
          e q ∈ actualOriginalFullHaarSliceOrthogonal ψ p Ω S := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro b hb
  let m (k : K) (q : M) := μ q (actualUnmarkedPrimitiveAmbientVelocity a k)
  have hOne (k : K) : ∃ A : Set M, IsOpen A ∧ p ∈ A ∧ ∀ q ∈ A, m k q ≤ m k p := by
    have h : {q : M | m k q ≤ m k p} ∈ 𝓝 p := hMax k
    obtain ⟨A,hA,hAo,hpA⟩ := mem_nhds_iff.mp h
    exact ⟨A,hAo,hpA,hA⟩
  classical
  choose A hAo hpA hBounds using hOne
  let V := e.source ∩ ⋂ k : K, A k
  have hVo : IsOpen V := e.open_source.inter (isOpen_iInter_of_finite hAo)
  have hpV : p ∈ V := ⟨he,mem_iInter.mpr hpA⟩
  refine ⟨V,hVo,hpV,inter_subset_left,?_⟩
  intro q hq hEqual
  apply (actualUnmarkedPrimitive_linearization_jointKernel ψ p a hp χ hInv Ω hω S P b hb (e q)).mp
  intro k
  have hqA : q ∈ A k := mem_iInter.mp hq.2 k
  have hLocal : IsLocalMax (m k) q := by
    filter_upwards [(hAo k).mem_nhds hqA] with z hz
    exact (hBounds k z hz).trans_eq (hEqual k).symm
  have hX : ψ.fundamental (actualUnmarkedPrimitiveAmbientVelocity a k) q = 0 :=
    moment_component_local_max_zero ψ Ω μ hμ _ q hLocal
  have h := actualUnmarkedPrimitive_chart_fundamental ψ p a hp e hEquiv k q hq.1
  rwa [hX,map_zero,eq_comm] at h

#print axioms actualUnmarkedPrimitiveLevels_near_lie_in_fixedComplement
end CannasHarness.Chapter28ActualUnmarkedCentralFiberFermat
