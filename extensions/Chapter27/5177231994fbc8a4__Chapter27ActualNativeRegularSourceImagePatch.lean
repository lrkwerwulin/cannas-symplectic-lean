import CannasHarness.Chapter27ActualNativeFullProjectionChart
import CannasHarness.Chapter27ActualIntegerPivotNativeCalibration

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13200000

noncomputable section
open Set Function Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualRegularLeaf Ch27IntegerSubtorus Ch27ActualIntegerLine
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

section Generic
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A genuine ORIGINAL full-rank point yields a true open image patch
inside the image of any chosen open neighborhood of that point.
Constructed by the actual vector-valued inverse chart and the
literal coordinate section at fixed complement zero. -/
theorem actual_open_native_image_patch_at_regular_source
    (f : M → Y) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ f) (p : M)
    (hR : Surjective (show E →L[ℝ] Y from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f p))
    (U : Set M) (hU : IsOpen U) (hp : p∈U) :
    ∃ V : Set Y, IsOpen V ∧ f p∈V ∧ V⊆f '' U := by
  let D : E →L[ℝ] Y := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Y) f p
  let K := LinearMap.ker D.toLinearMap
  let c := chartAt E p
  let φ := extChartAt 𝓘(ℝ,E) p
  let x := φ p
  let g : E → Y := f ∘ φ.symm
  have hpC : p∈φ.source := mem_extChartAt_source p
  have hx : x∈φ.target := φ.map_source hpC
  have hpEq : φ.symm x=p := φ.left_inv hpC
  have hO : IsOpen φ.target := isOpen_extChartAt_target p
  have hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hGC : ContDiffOn ℝ ∞ g φ.target := (hf.comp_contMDiffOn hi).contDiffOn
  obtain ⟨a,ha,ha0,hEq⟩ := actual_full_rank_euclidean_projection_chart g x φ.target hO hx hGC D
    (actual_extChart_inverse_derivative_at_center f hf p) hR
  let e := c.trans a
  have he : p∈e.source := ⟨mem_chart_source E p,ha⟩
  have he0 : e p=0 := ha0
  have hMap (q : M) (hq : q∈e.source) : (e q).1=f q-f p := by
    have hqC : q∈φ.source := by
      rw [show φ.source=c.source from extChartAt_source 𝓘(ℝ,E) p]
      exact hq.1
    have hgq := hEq (φ q)
    change (e q).1 = f (φ.symm (φ q))-f (φ.symm x) at hgq
    rw [φ.left_inv hqC,hpEq] at hgq
    exact hgq
  let W := e.target ∩ e.symm ⁻¹' U
  let V : Set Y := (fun y : Y => (y-f p,(0 : K))) ⁻¹' W
  have hW : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hV : IsOpen V := hW.preimage ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hW0 : (0 : Y × K)∈W := by
    rw [← he0]
    exact ⟨e.map_source he,by show e.symm (e p)∈U; rw [e.left_inv he]; exact hp⟩
  have hpV : f p∈V := by
    change (f p-f p,(0 : K))∈W
    rw [sub_self]
    exact hW0
  refine ⟨V,hV,hpV,?_⟩
  intro y hy
  let z : Y × K := (y-f p,0)
  have hz : z∈W := hy
  refine ⟨e.symm z,hz.2,?_⟩
  have hh := hMap (e.symm z) (e.map_target hz.1)
  rw [e.right_inv hz.1] at hh
  exact sub_left_inj.mp hh.symm

end Generic

section Native
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exact Euclidean-coordinate ORIGINAL native moment map has
an open image patch at an actual full-rank source point. These are
precisely the patches used by the rational-line projection. -/
theorem actual_native_dual_coordinate_open_patch
    (μ : M → CircleProductModel I →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) ∞ μ) (p : M)
    (hR : Surjective (show E →L[ℝ] (CircleProductModel I →L[ℝ] ℝ) from
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p))
    (U : Set M) (hU : IsOpen U) (hp : p∈U) :
    ∃ V : Set (I → ℝ), IsOpen V ∧ nativeCircleDualCoordinates (μ p)∈V ∧
      V⊆(fun q => nativeCircleDualCoordinates (μ q)) '' U := by
  obtain ⟨V,hV,hpV,hVU⟩ := actual_open_native_image_patch_at_regular_source μ hμ p hR U hU hp
  let L := nativeCircleDualCoordinates (I := I)
  refine ⟨L '' V,L.toHomeomorph.isOpenMap _ hV,⟨μ p,hpV,rfl⟩,?_⟩
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨q,hq,rfl⟩ := hVU hx
  exact ⟨q,hq,rfl⟩

end Native

#print axioms actual_open_native_image_patch_at_regular_source
#print axioms actual_native_dual_coordinate_open_patch
end CannasHarness.Smooth.Ch27HigherRank
