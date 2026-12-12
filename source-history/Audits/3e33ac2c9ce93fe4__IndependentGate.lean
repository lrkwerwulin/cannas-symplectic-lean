import CannasHarness.Chapter09NativeC1IdentityDiffeomorphism
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology UniformSpace Uniformity Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.NativeC1InverseRawAudit
open Ch09CompactNearIdentityTopology Ch09ConvexNearIdentityEstimate Ch09NativeNearIdentityInverse
open Ch09FiniteNativeChartBalls Ch09NativeCoordinateDerivative Ch09FiniteCoordinateInverse
open Ch09CompactNativeTangentTests Ch09NativeTangentEntourageEstimate Ch09NativeC1IdentityDiffeomorphism
theorem raw_local_injective_near_identity {X ι : Type*} [UniformSpace X] [CompactSpace X]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hCover : (univ : Set X) ⊆ ⋃ i, U i) :
    ∃ A ∈ 𝓤 X, ∀ f : X → X, (∀ i, InjOn f (U i)) →
      (∀ x, (f x,x) ∈ A) → Function.Injective f :=
  local_injective_near_identity U hU hCover

theorem raw_open_surjective_near_identity {X : Type*} [UniformSpace X] [CompactSpace X]
    [T2Space X] [LocallyConnectedSpace X] :
    ∃ A ∈ 𝓤 X, ∀ f : X → X, Continuous f → IsOpenMap f →
      (∀ x, (f x,x) ∈ A) → Function.Surjective f :=
  open_surjective_near_identity 

theorem raw_convex_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (f : E → E) (L : E → E →L[ℝ] E)
    (s : Set E) (hs : Convex ℝ s) (c : ℝ)
    (hD : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x)
    (hBound : ∀ x ∈ s, ‖L x - ContinuousLinearMap.id ℝ E‖ ≤ c)
    (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ s) :
    (1-c) * ‖y-x‖ ≤ ‖f y-f x‖ :=
  convex_lower_bound f L s hs c hD hBound x hx y hy

theorem raw_exists_finite_cover {E N : Type*} [NormedAddCommGroup E] [TopologicalSpace N] [ChartedSpace E N]
 [CompactSpace N] :
    ∃ D : Finset (BallData (E := E) (N := N)), ∀ p : N, ∃ d ∈ D, p ∈ small d :=
  exists_finite_cover (E := E) (N := N)

theorem raw_native_derivative_injective {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
 (d : BallData (E := E) (N := N))
    (f : N → N) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (hImage : ∀ x ∈ coordinateDomain d, f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source)
    (hBound : ∀ x ∈ coordinateDomain d,
      ‖fderiv ℝ (coordinateMap d f) x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2 : ℝ))
    (p : N) (hp : p ∈ small d) : Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p) :=
  native_derivative_injective d f hf hImage hBound p hp

theorem raw_testSet_compact {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
 [FiniteDimensional ℝ E] (d : BallData (E := E) (N := N)) :
    IsCompact (testSet d) :=
  testSet_compact d

theorem raw_coordinate_derivative_test {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
 (d : BallData (E := E) (N := N))
    (f : N → N) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (hImage : ∀ x ∈ coordinateDomain d, f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source)
    (x : E) (hx : x ∈ coordinateDomain d) (v : E) :
    fderiv ℝ (coordinateMap d f) x v =
      tangentCoordinate d (tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) f (testMap d (x,v))) :=
  coordinate_derivative_test d f hf hImage x hx v

theorem raw_tangent_entourage_coordinate_estimate {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
    [FiniteDimensional ℝ E]
 (d : BallData (E := E) (N := N))
    (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) N)) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,E) N))) :
    ∃ W ∈ ut.uniformity, ∀ f : N → N, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f →
      (∀ q ∈ testSet d, (tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) f q,q) ∈ W) →
      (∀ x ∈ coordinateDomain d,
        f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source) ∧
      ∀ x ∈ coordinateDomain d,
        ‖fderiv ℝ (coordinateMap d f) x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2 : ℝ) :=
  tangent_entourage_coordinate_estimate d ut hut

theorem raw_finite_coordinate_inverse {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [UniformSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N] [CompactSpace N] [T2Space N]
 :
    ∃ D : Finset (BallData (E := E) (N := N)),
      (∀ p : N, ∃ d ∈ D, p ∈ small d) ∧
      ∃ A ∈ 𝓤 N, ∀ f : N → N, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f →
        (∀ d ∈ D, ∀ x ∈ coordinateDomain d,
          f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source) →
        (∀ d ∈ D, ∀ x ∈ coordinateDomain d,
          ‖fderiv ℝ (coordinateMap d f) x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2 : ℝ)) →
        (∀ p, (f p,p) ∈ A) →
        ∃ φ : N ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ N, (φ : N → N) = f :=
  finite_coordinate_inverse (E := E) (N := N)

theorem raw_actual_c1_identity_diffeomorphism {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [UniformSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N] [CompactSpace N] [T2Space N]

    (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) N)) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,E) N))) :
    ∃ A ∈ 𝓤 N, ∃ K : Set (TangentBundle 𝓘(ℝ,E) N), IsCompact K ∧ ∃ W ∈ ut.uniformity,
      ∀ f : N → N, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f →
        C1Near (E := E) (F := E) A K W f id →
        ∃ φ : N ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ N, (φ : N → N) = f :=
  actual_c1_identity_diffeomorphism ut hut

#print axioms raw_local_injective_near_identity
#print axioms raw_open_surjective_near_identity
#print axioms raw_convex_lower_bound
#print axioms raw_exists_finite_cover
#print axioms raw_native_derivative_injective
#print axioms raw_testSet_compact
#print axioms raw_coordinate_derivative_test
#print axioms raw_tangent_entourage_coordinate_estimate
#print axioms raw_finite_coordinate_inverse
#print axioms raw_actual_c1_identity_diffeomorphism
end CannasHarness.Smooth.NativeC1InverseRawAudit
