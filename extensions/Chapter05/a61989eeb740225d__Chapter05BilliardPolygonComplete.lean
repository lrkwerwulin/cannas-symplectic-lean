import CannasHarness.Chapter05NativePerimeterCritical
import Mathlib.Logic.Equiv.Fin.Rotate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05BilliardPolygonComplete
open Ch05NativePlaneReflection Ch05NativeConvexFlight Ch05NativePerimeterCritical

/-- A genuine closed cyclic billiard polygon: actual specular reflection,
actual physical unit-speed free flights, actual first positive boundary
collisions, and derived strictly nongrazing phase velocities. No abstract
return map, inward normal or next-collision witness is an input. -/
structure NativeBilliardPolygon {ι:Type*} (K:Set ℂ) (succ:Equiv.Perm ι)
    (p:ι→ℂ) (t:ι→ℂ) : Prop where
  reflection : ∀ i,unitDirection (p i) (p (succ i))=
    tangentReflection (t i) (unitDirection (p (succ.symm i)) (p i))
  duration_pos : ∀ i,0<‖p (succ i)-p i‖
  free_derivative : ∀ i τ,HasDerivAt (unitFlight (p i) (p (succ i))) (unitDirection (p i) (p (succ i))) τ
  unit_speed : ∀ i,‖unitDirection (p i) (p (succ i))‖=1
  flight_start : ∀ i,unitFlight (p i) (p (succ i)) 0=p i
  flight_finish : ∀ i,unitFlight (p i) (p (succ i)) ‖p (succ i)-p i‖=p (succ i)
  flight_inside : ∀ i τ,τ∈Ioo 0 ‖p (succ i)-p i‖→unitFlight (p i) (p (succ i)) τ∈interior K
  first_collision : ∀ i τ,τ∈Icc 0 ‖p (succ i)-p i‖→
    (unitFlight (p i) (p (succ i)) τ∈frontier K ↔ τ=0 ∨ τ=‖p (succ i)-p i‖)
  nongrazing : ∀ i,(-1:ℝ) < inner ℝ (unitDirection (p i) (p (succ i))) (t i) ∧
    inner ℝ (unitDirection (p i) (p (succ i))) (t i) < 1

/-- Exact native NEGATIVE-perimeter criticality iff genuine cyclic
billiard geometry on the ACTUAL strictly convex closed plane region.
Straight passage is ruled out by strict convexity, not silently chosen
away from the two algebraic unit-velocity possibilities. -/
theorem critical_iff_genuine_billiard_polygon {ι:Type*} [Fintype ι]
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K) (succ:Equiv.Perm ι)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→ℂ)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (ht:∀ i,‖t i‖=1)
    (hb:∀ i,χ (x i)∈frontier K) (hn:∀ i,χ (x i)≠χ (x (succ i))) :
    fderiv ℝ (ch05NegativePerimeter succ χ) x=0 ↔
      NativeBilliardPolygon K succ (fun i => χ (x i)) t := by
  have hprev (i:ι) : χ (x (succ.symm i))≠χ (x i) := by simpa only [Equiv.apply_symm_apply] using hn (succ.symm i)
  have hstraight (i:ι) : unitDirection (χ (x i)) (χ (x (succ i)))≠
      unitDirection (χ (x (succ.symm i))) (χ (x i)) :=
    Ne.symm (strict_convex_no_straight K hK hs _ _ _ (hb _) (hb _) (hb _) (hprev i) (hn i))
  have hmatch:=negative_perimeter_critical_iff_matching succ χ hχ x t hd hn
  constructor
  · intro hc
    have hm:=hmatch.1 hc
    have hr (i:ι) : unitDirection (χ (x i)) (χ (x (succ i)))=
        tangentReflection (t i) (unitDirection (χ (x (succ.symm i))) (χ (x i))) :=
      (reflection_iff_matching _ _ _ (ht i) (direction_norm_one _ _ (hprev i))
        (direction_norm_one _ _ (hn i)) (hstraight i)).1 (hm i)
    refine {
      reflection := hr
      duration_pos := fun i => norm_pos_iff.mpr (sub_ne_zero.mpr (hn i).symm)
      free_derivative := fun i τ => flight_hasDerivAt _ _ τ
      unit_speed := fun i => direction_norm_one _ _ (hn i)
      flight_start := fun i => flight_start _ _
      flight_finish := fun i => flight_finish _ _ (hn i)
      flight_inside := fun i τ hτ => flight_interior K hK hs _ _ (hb i) (hb (succ i)) (hn i) τ hτ
      first_collision := fun i τ hτ => flight_boundary_iff_endpoints K hK hs _ _ (hb i) (hb (succ i)) (hn i) τ hτ
      nongrazing := ?_ }
    intro i
    rw [hr i,reflection_inner _ _ (ht i)]
    exact reflection_nongrazing _ _ _ (ht i) (direction_norm_one _ _ (hprev i)) (hstraight i) (hr i)
  · intro h
    apply hmatch.2
    intro i
    rw [h.reflection i,reflection_inner _ _ (ht i)]

/-- The actual original cyclic N-gon context, N>1, with the original
smooth unit-speed periodic boundary parameter and the AUTHOR-CORRECTED
negative perimeter. Covers the geometric polygon criterion, NOT a global
annulus return-map smoothness/area theorem and NOT Poincare-Birkhoff5.4. -/
theorem book_cyclic_polygon_criterion (N:ℕ) (_hN:1<N)
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (_hp:Function.Periodic χ 1)
    (hb:range χ=frontier K) (hu:∀ s:ℝ,‖deriv χ s‖=1)
    (x:Fin N→ℝ) (hn:∀ i,χ (x i)≠χ (x (finRotate N i))) :
    fderiv ℝ (ch05NegativePerimeter (finRotate N) χ) x=0 ↔
      NativeBilliardPolygon K (finRotate N) (fun i => χ (x i)) (fun i => deriv χ (x i)) := by
  apply critical_iff_genuine_billiard_polygon K hK hs _ χ hχ x _
    (fun i => (hχ.differentiable (by simp) (x i)).hasDerivAt) (fun i => hu (x i)) _ hn
  intro i
  rw [←hb]
  exact mem_range_self (x i)

#print axioms critical_iff_genuine_billiard_polygon
#print axioms book_cyclic_polygon_criterion
end CannasHarness.Smooth.Ch05BilliardPolygonComplete
