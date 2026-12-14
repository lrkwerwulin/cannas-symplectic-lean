import CannasHarness.Chapter18ActualNativeCotangentClockRepresentatives

set_option autoImplicit false
set_option warningAsError true
open Set Filter Bundle
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch18ActualCotangentLift
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20ActualOpenLegendreOverlap (Overlap)

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem raw_lifted_inverse_slices_in_valid_original_coordinate_overlap
    (c : Overlap E Y)
    {F G : ℝ × E → E} {X : E → E} {U V : Set (ℝ × E)}
    {F' G' : ℝ × Y → Y} {W : Y → Y} {U' V' : Set (ℝ × Y)}
    (C : ActualLocalBaseClock F G X U V) (C' : ActualLocalBaseClock F' G' W U' V')
    (t : ℝ) (x : E) (p : E →L[ℝ] ℝ)
    (hx : x ∈ c.e.source) (hy : F (t,x) ∈ c.e.source)
    (m : (t,x) ∈ U) (m' : (t,c.e x) ∈ U')
    (he : (fun u : E => c.e (F (t,u))) =ᶠ[𝓝 x] fun u => F' (t,c.e u)) :
    let q := c.cotangentPartial (x,p)
    c.cotangentPartial (F (t,x),p.comp (fderiv ℝ (fun y : E => G (t,y)) (F (t,x)))) =
      (F' (t,q.1),q.2.comp (fderiv ℝ (fun y : Y => G' (t,y)) (F' (t,q.1)))) := by
  dsimp only
  have h := actual_cotangent_clock_conjugacy c C C' (z := (x,p)) hx hy m m' he
  rw [actual_lift_eq_literal_inverse_slice C (z := (x,p)) m,
      actual_lift_eq_literal_inverse_slice C' (z := c.cotangentPartial (x,p)) m'] at h
  exact h

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem raw_native_extcharts_decode_same_cotangent_point_of_one_base_slice
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (a b : M) (z : NativeCot (E := E) (M := M)) (f : M → M)
    (ha : z.proj ∈ (chartAt E a).source) (hb : z.proj ∈ (chartAt E b).source)
    (hf : ContinuousAt f z.proj)
    (hwa : f z.proj ∈ (chartAt E a).source) (hwb : f z.proj ∈ (chartAt E b).source)
    {F G F' G' : ℝ × E → E} {X X' : E → E}
    {U V U' V' : Set (ℝ × E)}
    (C : ActualLocalBaseClock F G X U V) (C' : ActualLocalBaseClock F' G' X' U' V')
    (t : ℝ) (hm : (t,(cotExtChart a z).1) ∈ U) (hm' : (t,(cotExtChart b z).1) ∈ U')
    (hFa : (fun y : E => F (t,y)) =ᶠ[𝓝 (chartAt E a z.proj)]
      fun y => chartAt E a (f ((chartAt E a).symm y)))
    (hFb : (fun y : E => F' (t,y)) =ᶠ[𝓝 (chartAt E b z.proj)]
      fun y => chartAt E b (f ((chartAt E b).symm y))) :
    let A := cotExtChart a z
    let B := cotExtChart b z
    (cotExtChart a).symm (F (t,A.1),A.2.comp (fderiv ℝ (fun u : E => G (t,u)) (F (t,A.1)))) =
      (cotExtChart b).symm (F' (t,B.1),B.2.comp (fderiv ℝ (fun u : E => G' (t,u)) (F' (t,B.1)))) := by
  dsimp only
  have h := actual_native_cotangent_clock_same_point_of_common_slice a b z f ha hb hf hwa hwb
    C C' t hm hm' hFa hFb
  rw [actual_lift_eq_literal_inverse_slice C hm, actual_lift_eq_literal_inverse_slice C' hm'] at h
  exact h

#print axioms raw_lifted_inverse_slices_in_valid_original_coordinate_overlap
#print axioms raw_native_extcharts_decode_same_cotangent_point_of_one_base_slice
