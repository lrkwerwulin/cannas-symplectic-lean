import CannasHarness.Chapter09CompactNearIdentityTopology
import CannasHarness.Chapter09NativeInverseCriterion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Uniformity
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeNearIdentityInverse
open Ch09CompactNearIdentityTopology
variable {E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [UniformSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
  [CompactSpace N] [T2Space N]
local notation "I" => 𝓘(ℝ,E)

omit [CompactSpace N] [T2Space N] in
/-- A true native injective differential in equal finite dimensions gives
an ACTUAL smooth local inverse by the checked native inverse function
theorem. No local inverse or invertible-derivative witness is supplied. -/
theorem native_local_inverse (f : N → N) (hf : ContMDiff I I ∞ f)
    (hD : ∀ p, Function.Injective (mfderiv I I f p)) :
    IsLocalDiffeomorph I I ∞ f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro p
  let D : E →L[ℝ] E := mfderiv I I f p
  have hinj : Function.Injective D.toLinearMap := hD p
  let L : E ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hDL : HasMFDerivAt I I f p (L : E →L[ℝ] E) :=
    (hf.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  exact Ch09NativeInverseCriterion.isLocalDiffeomorphAt_of_hasMFDerivAt
    isOpen_univ f hf.contMDiffOn p (mem_univ p) L hDL

/-- Actual global near-identity diffeomorphism criterion. Local injectivity
on an OPEN COVER and injectivity of the ACTUAL native differential are
explicit analytic inputs to be derived from coordinate estimates, not
an assumed global graph or projection inverse. Global injectivity,
componentwise surjectivity and a genuine native smooth inverse are proved. -/
theorem native_inverse_from_local_estimates {ι : Type*}
    (U : ι → Set N) (hU : ∀ i, IsOpen (U i))
    (hCover : (univ : Set N) ⊆ ⋃ i, U i) :
    ∃ A ∈ 𝓤 N, ∀ f : N → N, ContMDiff I I ∞ f →
      (∀ p, Function.Injective (mfderiv I I f p)) →
      (∀ i, InjOn f (U i)) → (∀ p, (f p,p) ∈ A) →
      ∃ φ : N ≃ₘ⟮I,I⟯ N, (φ : N → N) = f := by
  letI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E N
  obtain ⟨A,hA,hAI⟩ := local_injective_near_identity U hU hCover
  obtain ⟨B,hB,hBS⟩ := open_surjective_near_identity (X := N)
  refine ⟨A ∩ B,inter_mem hA hB,?_⟩
  intro f hf hD hInj hNear
  have hLocal := native_local_inverse f hf hD
  have hBij : Function.Bijective f :=
    ⟨hAI f hInj (fun p => (hNear p).1),
      hBS f hf.continuous hLocal.isOpenMap (fun p => (hNear p).2)⟩
  exact ⟨hLocal.diffeomorphOfBijective hBij,rfl⟩

#print axioms native_local_inverse
#print axioms native_inverse_from_local_estimates
end CannasHarness.Smooth.Ch09NativeNearIdentityInverse
