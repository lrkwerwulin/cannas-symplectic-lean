import CannasHarness.Chapter18ActualCotangentChartClockSquare
import CannasHarness.Chapter20NativeCotangentExtChartOverlap

/-! Original §18.1: two actual coordinates of the very same stock
cotangent point after lifting a common physical base time slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem native_overlap_coordinate_pair (a b : M) {m : M}
    (ha : m ∈ (chartAt E a).source) (hb : m ∈ (chartAt E b).source) :
    chartAt E a m ∈ (nativeBaseOverlap (E := E) a b).e.source ∧
      (nativeBaseOverlap (E := E) a b).e (chartAt E a m) = chartAt E b m := by
  constructor
  · rw [nativeBaseOverlap_source]
    refine ⟨(chartAt E a).map_source ha,?_⟩
    change (chartAt E a).symm (chartAt E a m) ∈ (chartAt E b).source
    rwa [(chartAt E a).left_inv ha]
  · change chartAt E b ((chartAt E a).symm (chartAt E a m)) = chartAt E b m
    rw [(chartAt E a).left_inv ha]

private theorem native_cotangent_first_coordinate (a : M)
    (z : NativeCot (E := E) (M := M)) (ha : z.proj ∈ (chartAt E a).source) :
    (cotExtChart a z).1 = chartAt E a z.proj :=
  congrArg Prod.fst ((cotExt_apply a z).trans (cotChart_explicit a z ha))

/-- The given chart representatives of the same continuous time slice
have actual conjugate germs; this does not assume compatibility of
the derived covector functions. -/
theorem native_common_base_slice_conjugate_germ (a b : M) (f : M → M) {m : M}
    (ha : m ∈ (chartAt E a).source) (hb : m ∈ (chartAt E b).source)
    (hf : ContinuousAt f m) (hfa : f m ∈ (chartAt E a).source) {A B : E → E}
    (hA : A =ᶠ[𝓝 (chartAt E a m)] fun u => chartAt E a (f ((chartAt E a).symm u)))
    (hB : B =ᶠ[𝓝 (chartAt E b m)] fun u => chartAt E b (f ((chartAt E b).symm u))) :
    let c := nativeBaseOverlap (E := E) a b
    (fun u : E => c.e (A u)) =ᶠ[𝓝 (chartAt E a m)] fun u => B (c.e u) := by
  let p := chartAt E a
  let q := chartAt E b
  let c := nativeBaseOverlap (E := E) a b
  obtain ⟨hx,hcoord⟩ := native_overlap_coordinate_pair (E := E) a b ha hb
  have hp : Tendsto (p.symm : E → M) (𝓝 (p m)) (𝓝 m) := by
    have h := (p.continuousAt_symm (p.map_source ha)).tendsto
    simpa only [p.left_inv ha] using h
  have hc : Tendsto (c.e : E → E) (𝓝 (p m)) (𝓝 (q m)) := by
    have h := (c.forward_at hx).continuousAt
    change Tendsto (c.e : E → E) (𝓝 (p m)) (𝓝 (c.e (p m))) at h
    rwa [hcoord] at h
  have ht := hp.eventually (q.open_source.mem_nhds hb)
  have hft := (hf.tendsto.comp hp).eventually (p.open_source.mem_nhds hfa)
  have hBc := hB.comp_tendsto hc
  change (fun u : E => c.e (A u)) =ᶠ[𝓝 (p m)] fun u => B (c.e u)
  filter_upwards [hA, hBc, ht, hft] with u huA huB hu0 hu1
  have hBu : B (c.e u) = q (f (q.symm (c.e u))) := huB
  have hQu : q.symm (c.e u) = p.symm u := q.left_inv hu0
  change c.e (A u) = B (c.e u)
  rw [huA, hBu, hQu]
  change q (p.symm (p (f (p.symm u)))) = q (f (p.symm u))
  exact congrArg (q : M → E) (p.left_inv (show f (p.symm u) ∈ p.source from hu1))

/-- Decode both lifted clock values with the existing native Hom bundle
ext-charts. The resulting equality is of the same native cotangent point,
not merely of two pairs in abstract coordinate carriers. -/
theorem actual_native_cotangent_clock_same_point_from_germ (a b : M)
    (z : NativeCot (E := E) (M := M))
    (ha : z.proj ∈ (chartAt E a).source) (hb : z.proj ∈ (chartAt E b).source)
    {F G F' G' : ℝ × E → E} {X X' : E → E} {U V U' V' : Set (ℝ × E)}
    (C : ActualLocalBaseClock F G X U V) (C' : ActualLocalBaseClock F' G' X' U' V')
    (t : ℝ) (hm : (t,(cotExtChart a z).1) ∈ U) (hm' : (t,(cotExtChart b z).1) ∈ U')
    (hEnd : F (t,(cotExtChart a z).1) ∈ (nativeBaseOverlap (E := E) a b).e.source)
    (he : (fun u : E => (nativeBaseOverlap (E := E) a b).e (F (t,u))) =ᶠ[𝓝 (cotExtChart a z).1]
      fun u => F' (t,(nativeBaseOverlap (E := E) a b).e u)) :
    (cotExtChart a).symm (liftedCotangentClock F G (cotExtChart a z) t) =
      (cotExtChart b).symm (liftedCotangentClock F' G' (cotExtChart b z) t) := by
  let w := cotExtChart a z
  let w' := cotExtChart b z
  let c := nativeBaseOverlap (E := E) a b
  let L := liftedCotangentClock F G w t
  let L' := liftedCotangentClock F' G' w' t
  have hstart : w.1 ∈ c.e.source := by
    change (cotExtChart a z).1 ∈ c.e.source
    rw [native_cotangent_first_coordinate a z ha]
    exact (native_overlap_coordinate_pair (E := E) a b ha hb).1
  have hsame : c.cotangentPartial w = w' := by
    simpa only [w,w',c,cotExt_apply] using actual_cotangent_atlas_fiber_change a b z ha hb
  have heq := congrArg Prod.fst hsame
  change c.e w.1 = w'.1 at heq
  have hi : (t,c.e w.1) ∈ U' := by rwa [heq]
  have hL := actual_cotangent_clock_conjugacy c C C' (z := w) hstart hEnd hm hi he
  rw [hsame] at hL
  have hdom : L ∈ (nativeCotTransition (E := E) a b).source := by
    rw [nativeCotTransition_source]
    exact ⟨hEnd,mem_univ _⟩
  have hnative : cotExtChart b ((cotExtChart a).symm L) = L' :=
    (actual_ext_cotangent_transition_eqOn (E := E) a b hdom).trans hL
  have hlocal : L ∈ (cotChart (E := E) a).target ∧
      (cotChart a).symm L ∈ (cotChart b).source := hdom
  have hProj : (cotExtChart (E := E) a).symm L ∈ (cotExtChart (E := E) b).source := by
    rw [cotExt_symm_apply a L, cotExt_toPartialEquiv (E := E) b]
    exact hlocal.2
  have hout := (cotExtChart (E := E) b).left_inv hProj
  rw [hnative] at hout
  exact hout.symm

/-- Corollary using literal chart formulas for one physical local
time slice, instead of a supplied conjugacy germ or common covector. -/
theorem actual_native_cotangent_clock_same_point_of_common_slice (a b : M)
    (z : NativeCot (E := E) (M := M)) (f : M → M)
    (ha : z.proj ∈ (chartAt E a).source) (hb : z.proj ∈ (chartAt E b).source)
    (hf : ContinuousAt f z.proj)
    (hfa : f z.proj ∈ (chartAt E a).source) (hfb : f z.proj ∈ (chartAt E b).source)
    {F G F' G' : ℝ × E → E} {X X' : E → E} {U V U' V' : Set (ℝ × E)}
    (C : ActualLocalBaseClock F G X U V) (C' : ActualLocalBaseClock F' G' X' U' V')
    (t : ℝ) (hm : (t,(cotExtChart a z).1) ∈ U) (hm' : (t,(cotExtChart b z).1) ∈ U')
    (hFa : (fun u : E => F (t,u)) =ᶠ[𝓝 (chartAt E a z.proj)]
      fun u => chartAt E a (f ((chartAt E a).symm u)))
    (hFb : (fun u : E => F' (t,u)) =ᶠ[𝓝 (chartAt E b z.proj)]
      fun u => chartAt E b (f ((chartAt E b).symm u))) :
    (cotExtChart a).symm (liftedCotangentClock F G (cotExtChart a z) t) =
      (cotExtChart b).symm (liftedCotangentClock F' G' (cotExtChart b z) t) := by
  have hbase := native_cotangent_first_coordinate a z ha
  have ht := hFa.self_of_nhds
  change F (t,chartAt E a z.proj) = chartAt E a (f ((chartAt E a).symm (chartAt E a z.proj))) at ht
  rw [(chartAt E a).left_inv ha] at ht
  have hEnd : F (t,(cotExtChart a z).1) ∈ (nativeBaseOverlap (E := E) a b).e.source := by
    rw [hbase,ht]
    exact (native_overlap_coordinate_pair (E := E) a b hfa hfb).1
  have hGerm := native_common_base_slice_conjugate_germ a b f ha hb hf hfa hFa hFb
  apply actual_native_cotangent_clock_same_point_from_germ a b z ha hb C C' t hm hm' hEnd
  rw [hbase]
  exact hGerm

#print axioms native_common_base_slice_conjugate_germ
#print axioms actual_native_cotangent_clock_same_point_from_germ
#print axioms actual_native_cotangent_clock_same_point_of_common_slice
end CannasHarness.Smooth.Ch18ActualCotangentLift
