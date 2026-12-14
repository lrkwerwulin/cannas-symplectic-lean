import CannasHarness.Chapter11ActualEarlyRadialBishopBarrier
import CannasHarness.Chapter11ActualS3NativeSurfaceCharacteristicPullback

/-! A narrow genuine supplier for separation from the elliptic point:
a fixed earlier positive radial graph, a connected disjoint late
trace with one exterior anchor, and the literal compact injective
filling map. No Bishop construction or boundary blow-up exclusion
is inferred without these inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch11ActualRadialBishopBarrier

section CompactFilling

variable {E : Type*} [NormedAddCommGroup E] {K : Set E}

def actualBishopLateFillingShell (K : Set E) (m : ℝ) : Set K :=
  {x | m ≤ ‖(x:E)‖}

theorem actual_bishop_late_filling_shell_is_compact (hK : IsCompact K) (m : ℝ) :
    IsCompact (actualBishopLateFillingShell K m) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hN : Continuous (fun x : K => ‖(x:E)‖) := continuous_subtype_val.norm
  have hC : IsClosed (actualBishopLateFillingShell K m) := isClosed_le continuous_const hN
  exact hC.isCompact

/-- Convert a coordinate shell into literal ambient distance, without
assuming a bi-Lipschitz inverse for the original filling. -/
theorem actual_bishop_compact_injective_filling_shell_ambient_separation
    {M : Type*} [MetricSpace M] (F : K → M)
    (hK : IsCompact K) (h0 : (0:E) ∈ K) (hF : Continuous F) (hInj : Injective F)
    {m : ℝ} (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : K, m ≤ ‖(x:E)‖ → δ ≤ dist (F x) (F ⟨0,h0⟩) := by
  let o : K := ⟨0,h0⟩
  have hC : Continuous (fun x : K => dist (F x) (F o)) := hF.dist continuous_const
  have hpos (x : K) (hx : x ∈ actualBishopLateFillingShell K m) :
      0 < dist (F x) (F o) := by
    apply dist_pos.mpr
    intro hEq
    have he : x = o := hInj hEq
    have hnon : m ≤ ‖(o:E)‖ := by simpa only [he] using (show m ≤ ‖(x:E)‖ from hx)
    have hfalse : m ≤ 0 := by simpa only [o,norm_zero] using hnon
    exact (not_le_of_gt hm) hfalse
  obtain ⟨δ,hδ,hSep⟩ := (actual_bishop_late_filling_shell_is_compact hK m).exists_forall_le'
    (a := (0:ℝ)) hC.continuousOn hpos
  exact ⟨δ,hδ,fun x hx => hSep x hx⟩

/-- Any given ambient limit still lies in the true closed shell image.
There is no assumption of convergence in the original coordinates. -/
theorem actual_bishop_compact_filling_limit_in_closed_shell
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {A : Type*} {l : Filter A} [NeBot l]
    (F : K → Y) (hK : IsCompact K) (hF : Continuous F)
    {m : ℝ} (g : A → K) (hg : ∀ a, m ≤ ‖(g a:E)‖) {p : Y}
    (hLim : Tendsto (F ∘ g) l (𝓝 p)) :
    ∃ x : K, F x = p ∧ m ≤ ‖(x:E)‖ := by
  have hC : IsClosed (F '' actualBishopLateFillingShell K m) :=
    ((actual_bishop_late_filling_shell_is_compact hK m).image hF).isClosed
  have hmem : p ∈ F '' actualBishopLateFillingShell K m :=
    hC.mem_of_tendsto hLim (Filter.Eventually.of_forall (fun a => ⟨g a,hg a,rfl⟩))
  obtain ⟨x,hx,he⟩ := hmem
  exact ⟨x,he,hx⟩

end CompactFilling

open CannasHarness.Smooth.Ch11ActualS3Stereo
  CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
  CannasHarness.Smooth.Ch11ActualS3NativeTangent
open CannasHarness.Smooth.Ch11OriginalVolumeContraction

local notation "P" => ActualSurfaceCoord
local notation "I₂" => 𝓘(ℝ,P)
local notation "I₃" => 𝓘(ℝ,X)
@[reducible] local instance instActualS3RadialBishopBarrierChartedSpace :
    ChartedSpace X S3 := actualS3TwoChartedSpace

/-- The earlier boundary is an actual ambient image of the radial graph,
not merely a pointwise radius bound or an assumed separator. The anchor
is only one point of the late connected trace. -/
structure ActualS3EarlierRadialBishopData (I : Type*) [TopologicalSpace I] where
  surface : P → S3
  filling : Set P
  filling_compact : IsCompact filling
  center_mem : (0:P) ∈ filling
  surface_continuousOn_filling : Continuous (fun x : filling => surface x.val)
  surface_injectiveOn_filling : Set.InjOn surface filling
  early_radius : ActualBishopRadialUnit P → ℝ
  early_radius_continuous : Continuous early_radius
  early_radius_positive : ∀ u, 0 < early_radius u
  early_boundary : Set S3
  early_graph_is_in_filling : actualBishopEarlyRadialGraph early_radius ⊆ filling
  early_boundary_exact : early_boundary = surface '' actualBishopEarlyRadialGraph early_radius
  late_trace : I → ActualBishopPuncturedFilling P
  late_trace_continuous : Continuous late_trace
  late_trace_in_filling : ∀ i, (late_trace i : P) ∈ filling
  late_trace_avoids_early_boundary : ∀ i, surface (late_trace i : P) ∉ early_boundary
  late_exterior_anchor : ∃ i, 0 < actualBishopEarlyRadialGap early_radius (late_trace i)

variable {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]

def ActualS3EarlierRadialBishopData.actualLateBoundary
    (D : ActualS3EarlierRadialBishopData I) (i : I) : S3 :=
  D.surface (D.late_trace i : P)

theorem actual_s3_bishop_radial_earlier_boundary_gives_uniform_chart_floor
    (D : ActualS3EarlierRadialBishopData I) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m < ‖(D.late_trace i : P)‖ := by
  refine actual_bishop_earlier_radial_boundary_gives_uniform_exterior
    D.early_radius D.early_radius_continuous D.early_radius_positive
    D.late_trace D.late_trace_continuous ?_ D.late_exterior_anchor
  intro i hi
  apply D.late_trace_avoids_early_boundary i
  rw [D.early_boundary_exact]
  exact ⟨(D.late_trace i : P), hi, rfl⟩

theorem actual_s3_bishop_earlier_radial_boundary_gives_uniform_ambient_separation
    (D : ActualS3EarlierRadialBishopData I) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ dist (D.actualLateBoundary i) (D.surface 0) := by
  let F : D.filling → S3 := fun x => D.surface x.val
  have hInj : Injective F := fun x y h => Subtype.ext (D.surface_injectiveOn_filling x.property y.property h)
  obtain ⟨m,hm,hLate⟩ := actual_s3_bishop_radial_earlier_boundary_gives_uniform_chart_floor D
  obtain ⟨δ,hδ,hSep⟩ := actual_bishop_compact_injective_filling_shell_ambient_separation
    F D.filling_compact D.center_mem D.surface_continuousOn_filling hInj hm
  exact ⟨δ,hδ,fun i => hSep ⟨(D.late_trace i : P),D.late_trace_in_filling i⟩ (hLate i).le⟩

/-- In the original native surface chart, a given ambient limit of a
late trace lies at a nonzero filling parameter and hence is regular if
the center is the only actual characteristic zero. No boundary
differentiability or exclusion of a finite-depth bubble is asserted. -/
theorem actual_s3_bishop_radial_barrier_late_limit_is_characteristically_regular
    (D : ActualS3EarlierRadialBishopData I)
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1)
    (hDer : ∀ x ∈ D.filling, MDifferentiableAt I₂ I₃ D.surface x)
    (hChart : MapsTo D.surface D.filling (actualStereo s hs).source)
    (hCenter : actualS3CharacteristicSurfaceCovector α D.surface s hs 0 = 0)
    (hUnique : ∀ x ∈ D.filling, actualS3CharacteristicSurfaceCovector α D.surface s hs x = 0 → x = 0)
    {A : Type*} {l : Filter A} [NeBot l] (a : A → I) {p : S3}
    (hLim : Tendsto (D.actualLateBoundary ∘ a) l (𝓝 p)) :
    p ≠ D.surface 0 ∧ actualS3CharacteristicSurfaceCovector α D.surface s hs 0 = 0 ∧
    ∃ x ∈ D.filling, D.surface x = p ∧ x ≠ 0 ∧
      ((α (D.surface x)).comp (actualS3CharacteristicSurfaceDerivative D.surface x)) ≠ 0 ∧
      actualS3CharacteristicSurfaceGenerator α D.surface s hs x ≠ 0 := by
  let F : D.filling → S3 := fun x => D.surface x.val
  let g : A → D.filling := fun i => ⟨(D.late_trace (a i) : P),D.late_trace_in_filling (a i)⟩
  obtain ⟨m,hm,hLate⟩ := actual_s3_bishop_radial_earlier_boundary_gives_uniform_chart_floor D
  have hLim' : Tendsto (F ∘ g) l (𝓝 p) := hLim
  obtain ⟨x,hFx,hx⟩ := actual_bishop_compact_filling_limit_in_closed_shell
    F D.filling_compact D.surface_continuousOn_filling g (fun i => (hLate (a i)).le) hLim'
  have hxne : (x:P) ≠ 0 := by
    intro h
    have hzero : m ≤ 0 := by simpa only [h,norm_zero] using hx
    exact (not_le_of_gt hm) hzero
  have hcov : actualS3CharacteristicSurfaceCovector α D.surface s hs x.val ≠ 0 :=
    fun h => hxne (hUnique x.val x.property h)
  refine ⟨?_,hCenter, x.val,x.property,hFx,hxne,?_,?_⟩
  · intro hp
    exact hxne (D.surface_injectiveOn_filling x.property D.center_mem (hFx.trans hp))
  · rw [← actual_s3_characteristic_surface_covector_is_literal_native_pullback
      α (hDer x.val x.property) s hs (hChart x.property)]
    exact hcov
  · exact fun hz => hcov ((actual_surface_characteristic_vector_eq_zero_iff _).mp hz)

#print axioms actual_bishop_late_filling_shell_is_compact
#print axioms actual_bishop_compact_injective_filling_shell_ambient_separation
#print axioms actual_bishop_compact_filling_limit_in_closed_shell
#print axioms actual_s3_bishop_radial_earlier_boundary_gives_uniform_chart_floor
#print axioms actual_s3_bishop_earlier_radial_boundary_gives_uniform_ambient_separation
#print axioms actual_s3_bishop_radial_barrier_late_limit_is_characteristically_regular
end CannasHarness.Ch11ActualRadialBishopBarrier
