import CannasHarness.Chapter28PatchRouteCoordinates
import CannasHarness.Chapter28ActualPatchRouteConnectivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Basic

/-! Construct a REAL global minimum over all finite patch routes:
loop-erasure bounds the edge count; the actual finite coordinate
parameter sets are closed subsets of compact finite products; their
cost images form a finite union of compact sets. No shortest-route,
length-metric or geodesic provider is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Topology
open scoped BigOperators
namespace CannasHarness.Chapter28ActualCompactRouteMinimum
open CannasHarness.Chapter28FinitePatchRoutes
open CannasHarness.Chapter28PatchRouteCoordinates
open CannasHarness.Chapter28ActualPatchRouteConnectivity
variable {X I V : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [Fintype I] [PseudoMetricSpace V]
  (K : I→Set X) (hK : ∀i : I,IsClosed (K i)) (f : X→V) (hf : Continuous f)

def admissibleCoordinates (x y : X) (n : ℕ) (w : Fin n→I) : Set (Fin (n+1)→X) :=
  {p | p 0=x ∧ p (Fin.last n)=y ∧ coordinateEdges (K := K) n w p}

omit [CompactSpace X] [Fintype I] [PseudoMetricSpace V] in
include hK in
theorem admissibleCoordinates_closed (x y : X) (n : ℕ) (w : Fin n→I) :
    IsClosed (admissibleCoordinates K x y n w) := by
  have h0 : IsClosed {p : Fin (n+1)→X | p 0=x} := isClosed_eq (continuous_apply 0) continuous_const
  have h1 : IsClosed {p : Fin (n+1)→X | p (Fin.last n)=y} :=
    isClosed_eq (continuous_apply (Fin.last n)) continuous_const
  have he : IsClosed {p : Fin (n+1)→X | coordinateEdges (K := K) n w p} := by
    simp only [coordinateEdges,Set.setOf_forall,Set.setOf_and]
    exact isClosed_iInter fun j ↦ ((hK (w j)).preimage (continuous_apply j.castSucc)).inter
      ((hK (w j)).preimage (continuous_apply j.succ))
  exact h0.inter (h1.inter he)

omit [T2Space X] [CompactSpace X] [Fintype I] in
include hf in
theorem coordinateCost_continuous (n : ℕ) : Continuous (coordinateCost f n) :=
  continuous_finsetSum _ fun j _ ↦ (hf.comp (continuous_apply j.castSucc)).dist
    (hf.comp (continuous_apply j.succ))

def boundedRouteCostSet (N : ℕ) (x y : X) : Set ℝ :=
  ⋃n : Fin (N+1),⋃w : Fin n.val→I,coordinateCost f n.val '' admissibleCoordinates K x y n.val w

include hK hf in
theorem boundedRouteCostSet_compact (N : ℕ) (x y : X) : IsCompact (boundedRouteCostSet K f N x y) :=
  isCompact_iUnion fun n ↦ isCompact_iUnion fun w ↦
    (admissibleCoordinates_closed K hK x y n.val w).isCompact.image (coordinateCost_continuous f hf n.val)

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [Fintype I] in
theorem actual_route_cost_mem_bounded (N : ℕ) {x y : X} (gamma : PatchRoute K x y)
    (hN : gamma.labels.length≤N) : gamma.cost f∈boundedRouteCostSet K f N x y := by
  let n : Fin (N+1) := ⟨gamma.labels.length,Nat.lt_succ_iff.mpr hN⟩
  refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨
    CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.indices gamma,?_,?_,?_⟩⟩
  · exact CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points gamma
  · exact ⟨CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points_zero gamma,
      CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points_last gamma,
      CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points_coordinateEdges gamma⟩
  · exact CannasHarness.Chapter28PatchRouteCoordinates.PatchRoute.points_coordinateCost f gamma

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [Fintype I] in
theorem actual_route_of_bounded_cost {N : ℕ} {x y : X} (c : ℝ)
    (hc : c∈boundedRouteCostSet K f N x y) : ∃gamma : PatchRoute K x y,gamma.cost f=c := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hc
  obtain ⟨w,p,hp,hc⟩ := mem_iUnion.mp hn
  obtain ⟨h0,h1,he⟩ := hp
  have hroute : ∃gamma : PatchRoute K (p 0) (p (Fin.last n.val)),gamma.cost f=c :=
    ⟨routeOfCoordinates n.val w p he,(routeOfCoordinates_cost f n.val w p he).trans hc⟩
  subst x
  subst y
  exact hroute

include hK hf in
/-- A genuine global minimum over ALL finite source routes, not merely
one bounded family: normalization explicitly compares every route to
the actual compact bounded parameter set. -/
theorem exists_actual_minimal_patch_route [PreconnectedSpace X]
    (hCover : ∀x : X,∃i : I,x∈interior (K i)) (x y : X) :
    ∃gamma : PatchRoute K x y,∀delta : PatchRoute K x y,gamma.cost f≤delta.cost f := by
  obtain ⟨gamma0⟩ := exists_actual_finite_patch_route K hCover x y
  obtain ⟨delta0,hN0,_hcost0⟩ := PatchRoute.exists_bounded_cost_le f gamma0
  have hne : (boundedRouteCostSet K f (Fintype.card I) x y).Nonempty :=
    ⟨delta0.cost f,actual_route_cost_mem_bounded K f _ delta0 hN0⟩
  obtain ⟨c,hc⟩ := (boundedRouteCostSet_compact K hK f hf (Fintype.card I) x y).exists_isLeast hne
  obtain ⟨gamma,hgamma⟩ := actual_route_of_bounded_cost K f c hc.1
  refine ⟨gamma,?_⟩
  intro delta
  obtain ⟨delta',hN,hcost⟩ := PatchRoute.exists_bounded_cost_le f delta
  rw [hgamma]
  exact (hc.2 (actual_route_cost_mem_bounded K f _ delta' hN)).trans hcost

include hK hf in
theorem exists_actual_minimal_patch_route_minimal_edges [PreconnectedSpace X]
    (hCover : ∀x : X,∃i : I,x∈interior (K i)) (x y : X) :
    ∃gamma : PatchRoute K x y,
      (∀delta : PatchRoute K x y,gamma.cost f≤delta.cost f) ∧
      (∀delta : PatchRoute K x y,(∀sigma : PatchRoute K x y,delta.cost f≤sigma.cost f)→
        gamma.labels.length≤delta.labels.length) := by
  classical
  obtain ⟨gamma0,h0⟩ := exists_actual_minimal_patch_route K hK f hf hCover x y
  have hn : ∃n : ℕ,∃gamma : PatchRoute K x y,
      (∀delta : PatchRoute K x y,gamma.cost f≤delta.cost f) ∧ gamma.labels.length=n :=
    ⟨gamma0.labels.length,gamma0,h0,rfl⟩
  obtain ⟨gamma,hgamma,he⟩ := Nat.find_spec hn
  refine ⟨gamma,hgamma,?_⟩
  intro delta hdelta
  rw [he]
  exact Nat.find_min' hn ⟨delta,hdelta,rfl⟩

end CannasHarness.Chapter28ActualCompactRouteMinimum
