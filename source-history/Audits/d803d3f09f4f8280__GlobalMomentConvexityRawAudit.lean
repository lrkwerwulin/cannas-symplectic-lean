import CannasHarness.Chapter28RawOriginalGlobalMomentConvexity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.GlobalMomentConvexityRawAudit.Book
open CannasHarness.Smooth
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookLocalIntegralMomentCone
open CannasHarness.Chapter28ActualOriginalOrbitTopology
open CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
open CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
open CannasHarness.Chapter28ContinuousIntegralMomentSection
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "ID" => 𝓘(ℝ,D)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)
local notation "B" => ActualOriginalOrbitSpace psi
local notation "pr" => actualOriginalOrbitProjection psi
local notation "f" => actualOriginalOrbitMoment psi mu (originalToric_moment_invariant psi eta mu ht)


open CannasHarness.Chapter28OriginalFiniteConvexImageCover
open CannasHarness.Chapter28CompactConvexChartShrink

open CannasHarness.Chapter28OriginalCompactConvexPatches
open CannasHarness.Chapter28CompactConvexPatchGlobalization


open CannasHarness.Chapter28RawOriginalGlobalMomentConvexity
example : Function.Injective f ∧ Convex ℝ (Set.range mu) :=
  actual_original_global_orbit_moment_injective_convex psi eta mu ht
example (x y : M) : mu x=mu y ↔ ∃g : G,psi.action g x=y :=
  actual_original_global_moment_fiber_iff_G_orbit psi eta mu ht x y
example (lambda : D→L[ℝ]ℝ) : IsPreconnected (mu ⁻¹' {lambda}) :=
  actual_original_global_moment_fiber_preconnected psi eta mu ht lambda
example (lambda : D→L[ℝ]ℝ) (h : lambda∈Set.range mu) : IsConnected (mu ⁻¹' {lambda}) :=
  actual_original_global_moment_fiber_connected psi eta mu ht lambda h
example : Nonempty (B ≃ₜ Set.range mu) := ⟨actualOriginalGlobalMomentHomeomorph psi eta mu ht⟩
example (q : B) : (actualOriginalGlobalMomentHomeomorph psi eta mu ht q).val=f q :=
  actualOriginalGlobalMomentHomeomorph_formula psi eta mu ht q
example (x : M) : (actualOriginalGlobalMomentHomeomorph psi eta mu ht (pr x)).val=mu x := rfl
-- D has only its original arbitrary finite-dimensional norm, not strict convexity.
example : Continuous (nativeMomentEuclideanEquiv (D := D)) := (nativeMomentEuclideanEquiv (D := D)).continuous
end CannasHarness.GlobalMomentConvexityRawAudit.Book
namespace CannasHarness.GlobalMomentConvexityRawAudit.General
open CannasHarness.Chapter28FinitePatchRoutes
open CannasHarness.Chapter28ActualPatchRouteConnectivity
open CannasHarness.Chapter28ActualCompactRouteMinimum
open CannasHarness.Chapter28MinimalRouteSubsegments
open CannasHarness.Chapter28ActualMinimalRouteCorners
open CannasHarness.Chapter28EuclideanRouteStraightness
open CannasHarness.Chapter28CompactConvexPatchGlobalization
open CannasHarness.Chapter28CompactPatchSegmentLift
variable {X I V : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (K : I→Set X) (hK : ∀i,IsCompact (K i))
  (f : X→V) (hf : Continuous f) (hInj : ∀i,Set.InjOn f (K i))
  (hConv : ∀i,Convex ℝ (f '' K i)) (hCover : ∀x : X,∃i,x∈interior (K i))
example (x y : X) : Nonempty (PatchRoute K x y) := exists_actual_finite_patch_route K hCover x y
example {x y : X} (gamma : PatchRoute K x y) : dist (f x) (f y)≤gamma.cost f := PatchRoute.chord_le_cost f gamma
example {x y : X} (gamma : PatchRoute K x y) :
  ∃delta : PatchRoute K x y,delta.labels.Nodup ∧ delta.cost f≤gamma.cost f := PatchRoute.exists_nodup_cost_le f gamma
example {x y : X} (gamma : PatchRoute K x y) :
  ∃delta : PatchRoute K x y,delta.labels.length≤Fintype.card I ∧ delta.cost f≤gamma.cost f :=
  PatchRoute.exists_bounded_cost_le f gamma
example (N : ℕ) (x y : X) : IsCompact (boundedRouteCostSet K f N x y) :=
  boundedRouteCostSet_compact K (fun i ↦ (hK i).isClosed) f hf N x y
example (x y : X) : ∃gamma : PatchRoute K x y,∀delta : PatchRoute K x y,gamma.cost f≤delta.cost f :=
  exists_actual_minimal_patch_route K (fun i ↦ (hK i).isClosed) f hf hCover x y
example (x y : X) : ∃gamma : PatchRoute K x y,
  (∀delta : PatchRoute K x y,gamma.cost f≤delta.cost f) ∧
  (∀delta : PatchRoute K x y,(∀sigma : PatchRoute K x y,delta.cost f≤sigma.cost f)→gamma.labels.length≤delta.labels.length) :=
  exists_actual_minimal_patch_route_minimal_edges K (fun i ↦ (hK i).isClosed) f hf hCover x y
example {x y : X} (gamma : PatchRoute K x y) (hm : IsMinimal f gamma) (he : HasMinimalEdges f gamma) :
  PositiveEdges f gamma := minimal_minimal_edges_positive f hInj gamma hm he
example {x y : X} (gamma : PatchRoute K x y) (hm : IsMinimal f gamma) : LocallyStraight K f gamma :=
  actual_minimal_route_locally_straight K hK f hf hInj hConv hCover gamma hm
example {x y : X} (gamma : PatchRoute K x y) (hp : PositiveEdges f gamma) (hl : LocallyStraight K f gamma) :
  gamma.cost f=dist (f x) (f y) := positive_straight_cost_eq_chord f gamma hp hl
example {x y : X} (u : V) (gamma : PatchRoute K x y) (hd : EdgesDirection f u gamma) :
  f y-f x=gamma.cost f•u := displacement_of_direction f u gamma hd
example (x y : X) : ∃gamma : PatchRoute K x y,PositiveEdges f gamma ∧ LocallyStraight K f gamma ∧ gamma.cost f=dist (f x) (f y) :=
  exists_actual_global_straight_route K hK f hf hInj hConv hCover x y
example : Function.Injective f ∧ Convex ℝ (Set.range f) :=
  actual_global_injective_convex K hK f hf hInj hConv hCover
example (i : I) (x y : X) (hx : x∈K i) (hy : y∈K i) (t : Set.Icc (0 : ℝ) 1) :
  compactPatchSegment f hf (K i) (hK i) (hInj i) (hConv i) x y hx hy t∈K i :=
  compactPatchSegment_mem f hf (K i) (hK i) (hInj i) (hConv i) x y hx hy t
example (i : I) (x y : X) (hx : x∈K i) (hy : y∈K i) (t : Set.Icc (0 : ℝ) 1) :
  f (compactPatchSegment f hf (K i) (hK i) (hInj i) (hConv i) x y hx hy t)=AffineMap.lineMap (f x) (f y) (t : ℝ) :=
  compactPatchSegment_moment f hf (K i) (hK i) (hInj i) (hConv i) x y hx hy t
end CannasHarness.GlobalMomentConvexityRawAudit.General
namespace CannasHarness.GlobalMomentConvexityRawAudit.Calibration
open CannasHarness.Chapter28FinitePatchRoutes
open CannasHarness.Chapter28AffineCornerCost
def detourRoute : PatchRoute (fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) (0 : ℝ) 1 :=
  .cons (y := (2 : ℝ)) 0 (by trivial) (by trivial) (.cons 0 (by trivial) (by trivial) (.nil 1))
def directRoute : PatchRoute (fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) (0 : ℝ) 1 :=
  .cons 0 (by trivial) (by trivial) (.nil 1)
example : detourRoute.cost id=3 := by norm_num [detourRoute,PatchRoute.cost,Real.dist_eq]
example : directRoute.cost id=1 := by norm_num [directRoute,PatchRoute.cost,Real.dist_eq]
example : ∃delta : PatchRoute (fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) (0 : ℝ) 1,
  delta.labels.Nodup ∧ delta.cost id≤3 := by
  obtain ⟨delta,hn,hc⟩ := PatchRoute.exists_nodup_cost_le id detourRoute
  exact ⟨delta,hn,hc.trans_eq (by norm_num [detourRoute,PatchRoute.cost,Real.dist_eq])⟩
example : ∃delta : PatchRoute (fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) (0 : ℝ) 1,
  delta.labels.length≤1 ∧ delta.cost id≤3 := by
  obtain ⟨delta,hn,hc⟩ := PatchRoute.exists_bounded_cost_le id detourRoute
  exact ⟨delta,hn,hc.trans_eq (by norm_num [detourRoute,PatchRoute.cost,Real.dist_eq])⟩
example (gamma : PatchRoute (fun _ : Fin 1 ↦ (Set.univ : Set ℝ)) (0 : ℝ) 1) : 1≤gamma.cost id := by
  simpa only [id_eq,Real.dist_eq,zero_sub,abs_neg,abs_one] using PatchRoute.chord_le_cost id gamma
-- A genuine backtracking corner has strictly cheaper actual replacement.
example : dist (0 : ℝ) (AffineMap.lineMap 1 0 (1/2 : ℝ))+
  dist (AffineMap.lineMap (1 : ℝ) 0 (1/2 : ℝ)) (AffineMap.lineMap 1 0 (1/2 : ℝ))+
  dist (AffineMap.lineMap (1 : ℝ) 0 (1/2 : ℝ)) 0 < dist (0 : ℝ) 1+dist (1 : ℝ) 0 := by
  norm_num [AffineMap.lineMap_apply_module,Real.dist_eq]
example : dist (0 : ℝ) (AffineMap.lineMap 1 0 (1/2 : ℝ))+
  dist (AffineMap.lineMap (1 : ℝ) 0 (1/2 : ℝ)) (AffineMap.lineMap 1 2 (1/2 : ℝ))+
  dist (AffineMap.lineMap (1 : ℝ) 2 (1/2 : ℝ)) 2=2 := by
  norm_num [AffineMap.lineMap_apply_module,Real.dist_eq]
end CannasHarness.GlobalMomentConvexityRawAudit.Calibration

-- ALL_NEW_AXIOM_AUDITS: all explicit new proofs/objects and native route constructors/recursor.
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.admissibleCoordinates_closed
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.coordinateCost_continuous
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.boundedRouteCostSet_compact
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.actual_route_cost_mem_bounded
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.actual_route_of_bounded_cost
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.exists_actual_minimal_patch_route
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.exists_actual_minimal_patch_route_minimal_edges
#print axioms CannasHarness.Chapter28ActualMinimalRouteCorners.actual_minimal_first_corner_triangle
#print axioms CannasHarness.Chapter28ActualMinimalRouteCorners.actual_minimal_route_locally_straight
#print axioms CannasHarness.Chapter28ActualPatchRouteConnectivity.exists_actual_finite_patch_route
#print axioms CannasHarness.Chapter28AffineCornerCost.corner_left_distance
#print axioms CannasHarness.Chapter28AffineCornerCost.corner_middle_distance
#print axioms CannasHarness.Chapter28AffineCornerCost.corner_right_distance
#print axioms CannasHarness.Chapter28AffineCornerCost.corner_replacement_cost
#print axioms CannasHarness.Chapter28CompactConvexPatchGlobalization.exists_actual_global_straight_route
#print axioms CannasHarness.Chapter28CompactConvexPatchGlobalization.actual_global_map_injective
#print axioms CannasHarness.Chapter28CompactConvexPatchGlobalization.actual_global_map_image_convex
#print axioms CannasHarness.Chapter28CompactConvexPatchGlobalization.actual_global_injective_convex
#print axioms CannasHarness.Chapter28CompactPatchSegmentLift.compactPatchMomentHomeomorph_apply
#print axioms CannasHarness.Chapter28CompactPatchSegmentLift.compactPatchMomentHomeomorph_symm_apply
#print axioms CannasHarness.Chapter28CompactPatchSegmentLift.compactPatchSegment_mem
#print axioms CannasHarness.Chapter28CompactPatchSegmentLift.compactPatchSegment_moment
#print axioms CannasHarness.Chapter28CompactPatchSegmentLift.exists_common_positive_path_time
#print axioms CannasHarness.Chapter28EuclideanRouteStraightness.propagate_one_direction
#print axioms CannasHarness.Chapter28EuclideanRouteStraightness.displacement_of_direction
#print axioms CannasHarness.Chapter28EuclideanRouteStraightness.first_unit_direction
#print axioms CannasHarness.Chapter28EuclideanRouteStraightness.positive_straight_cost_eq_chord
#print axioms CannasHarness.Chapter28EuclideanRouteStraightness.directional_ray_interval
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.cost_nonneg
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.cost_append
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.chord_le_cost
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.split_at_label
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.exists_nodup_cost_le
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.exists_bounded_cost_le
#print axioms CannasHarness.Chapter28MinimalRouteSubsegments.minimal_tail
#print axioms CannasHarness.Chapter28MinimalRouteSubsegments.minimal_edges_tail
#print axioms CannasHarness.Chapter28MinimalRouteSubsegments.minimal_minimal_edges_positive
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.routeOfCoordinates_cost
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points_zero
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points_last
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points_coordinateEdges
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points_coordinateCost
#print axioms CannasHarness.Chapter28RawOriginalGlobalMomentConvexity.actual_original_global_orbit_moment_injective_convex
#print axioms CannasHarness.Chapter28RawOriginalGlobalMomentConvexity.actual_original_global_moment_fiber_iff_G_orbit
#print axioms CannasHarness.Chapter28RawOriginalGlobalMomentConvexity.actual_original_global_moment_fiber_preconnected
#print axioms CannasHarness.Chapter28RawOriginalGlobalMomentConvexity.actual_original_global_moment_fiber_connected
#print axioms CannasHarness.Chapter28RawOriginalGlobalMomentConvexity.actualOriginalGlobalMomentHomeomorph_formula
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.admissibleCoordinates
#print axioms CannasHarness.Chapter28ActualCompactRouteMinimum.boundedRouteCostSet
#print axioms CannasHarness.Chapter28ActualMinimalRouteCorners.LocallyStraight
#print axioms CannasHarness.Chapter28CompactPatchSegmentLift.compactPatchMomentHomeomorph
#print axioms CannasHarness.Chapter28CompactPatchSegmentLift.compactPatchSegment
#print axioms CannasHarness.Chapter28EuclideanRouteStraightness.EdgesDirection
#print axioms CannasHarness.Chapter28EuclideanRouteStraightness.FirstDirection
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.labels
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.append
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.cost
#print axioms CannasHarness.Chapter28MinimalRouteSubsegments.IsMinimal
#print axioms CannasHarness.Chapter28MinimalRouteSubsegments.HasMinimalEdges
#print axioms CannasHarness.Chapter28MinimalRouteSubsegments.PositiveEdges
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.coordinateEdges
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.coordinateCost
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.routeOfCoordinates
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.indices
#print axioms CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points
#print axioms CannasHarness.Chapter28RawOriginalGlobalMomentConvexity.nativeMomentEuclideanEquiv
#print axioms CannasHarness.Chapter28RawOriginalGlobalMomentConvexity.actualOriginalGlobalMomentHomeomorph
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.nil
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.cons
#print axioms CannasHarness.Chapter28FinitePatchRoutes.PatchRoute.rec
#print axioms CannasHarness.GlobalMomentConvexityRawAudit.Calibration.detourRoute
#print axioms CannasHarness.GlobalMomentConvexityRawAudit.Calibration.directRoute
