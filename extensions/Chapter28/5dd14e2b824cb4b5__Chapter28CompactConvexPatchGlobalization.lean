import CannasHarness.Chapter28ActualCompactRouteMinimum
import CannasHarness.Chapter28EuclideanRouteStraightness

/-! ACTUAL local-to-global theorem, constructed here: a compact
preconnected Hausdorff source with a finite interior-covering family
of compact moment-injective convex-image patches has an injective map
and convex image in a real inner-product space. Real shortest finite
routes, their lifted corner variations and straightness are internally
constructed; no global convexity/connected-fiber witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28CompactConvexPatchGlobalization
open CannasHarness.Chapter28FinitePatchRoutes
open CannasHarness.Chapter28ActualCompactRouteMinimum
open CannasHarness.Chapter28MinimalRouteSubsegments
open CannasHarness.Chapter28ActualMinimalRouteCorners
open CannasHarness.Chapter28EuclideanRouteStraightness
variable {X I V : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (K : I→Set X) (hK : ∀i,IsCompact (K i))
  (f : X→V) (hf : Continuous f) (hInj : ∀i,Set.InjOn f (K i))
  (hConv : ∀i,Convex ℝ (f '' K i)) (hCover : ∀x : X,∃i,x∈interior (K i))

include hK hf hInj hConv hCover in
theorem exists_actual_global_straight_route (x y : X) :
    ∃gamma : PatchRoute K x y,PositiveEdges f gamma ∧ LocallyStraight K f gamma ∧
      gamma.cost f=dist (f x) (f y) := by
  obtain ⟨gamma,hm,he⟩ := exists_actual_minimal_patch_route_minimal_edges K (fun i ↦ (hK i).isClosed) f hf hCover x y
  have hp := minimal_minimal_edges_positive f hInj gamma hm he
  have hl := actual_minimal_route_locally_straight K hK f hf hInj hConv hCover gamma hm
  exact ⟨gamma,hp,hl,positive_straight_cost_eq_chord f gamma hp hl⟩

include hK hf hInj hConv hCover in
theorem actual_global_map_injective : Function.Injective f := by
  intro x y hxy
  obtain ⟨gamma,hp,_hl,hcost⟩ := exists_actual_global_straight_route K hK f hf hInj hConv hCover x y
  have hc0 : gamma.cost f=0 := hcost.trans (by rw [hxy,dist_self])
  cases gamma with
  | nil => rfl
  | @cons x a y i hx ha tail =>
    have hn := PatchRoute.cost_nonneg f tail
    change dist (f x) (f a)+tail.cost f=0 at hc0
    have hp0 : 0<dist (f x) (f a) := hp.1
    linarith

include hK hf hInj hConv hCover in
theorem actual_global_map_image_convex : Convex ℝ (Set.range f) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ v hv
  obtain ⟨gamma,hp,hl,_hcost⟩ := exists_actual_global_straight_route K hK f hf hInj hConv hCover x y
  have hdir : ∃u : V,EdgesDirection f u gamma := by
    cases gamma with
    | nil => exact ⟨0,trivial⟩
    | @cons x a y i hx ha tail =>
      obtain ⟨u,_hu,hd⟩ := first_unit_direction f i hx ha tail hp hl
      exact ⟨u,hd⟩
  obtain ⟨u,hd⟩ := hdir
  have hdisp := displacement_of_direction f u gamma hd
  have hyEq : f y=f x+gamma.cost f•u := (sub_eq_iff_eq_add.mp hdisp).trans (add_comm _ _)
  rw [segment_eq_image_lineMap] at hv
  obtain ⟨t,ht,rfl⟩ := hv
  have hs0 : 0≤t*gamma.cost f := mul_nonneg ht.1 (PatchRoute.cost_nonneg f gamma)
  have hs1 : t*gamma.cost f≤gamma.cost f := by
    have h := mul_le_mul_of_nonneg_right ht.2 (PatchRoute.cost_nonneg f gamma)
    simpa only [one_mul] using h
  have hmem := directional_ray_interval f hConv u gamma hp hd (t*gamma.cost f) hs0 hs1
  have he : AffineMap.lineMap (f x) (f y) t=f x+(t*gamma.cost f)•u := by
    rw [AffineMap.lineMap_apply_module,hyEq,smul_add,smul_smul]
    simp only [sub_smul,one_smul]
    abel
  rw [he]
  exact hmem

include hK hf hInj hConv hCover in
theorem actual_global_injective_convex : Function.Injective f ∧ Convex ℝ (Set.range f) :=
  ⟨actual_global_map_injective K hK f hf hInj hConv hCover,
    actual_global_map_image_convex K hK f hf hInj hConv hCover⟩

end CannasHarness.Chapter28CompactConvexPatchGlobalization
