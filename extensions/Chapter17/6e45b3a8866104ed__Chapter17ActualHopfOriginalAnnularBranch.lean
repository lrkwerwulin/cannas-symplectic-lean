import CannasHarness.Chapter17ActualHopfOriginalNativeFields

/-! The actual fixed annular inverse branch and derivative on
each overlapping stereographic clock window of the same Hopf quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Chapter23NativeAddCircleAtlas
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "I𝒞" => 𝓘(ℝ,HopfComplexTwo)
local notation "Iₚ" => hopfRealProductModel

theorem hopfOriginalInverseClockChart_matching (a s : ℝ) (hs : s^2=1) (z : HopfClockPlane)
    (hz : z ∈ (hopfRealProductChart a s hs).target) :
    let q := hopfRealProductDiffeomorph.symm (hopfClockSheet s hs z)
    let w := hopfProductInverseExpr s z
    q ∈ (hopfComplexChart a).source ∧ w ∈ (hopfComplexChart a).target ∧
      q = (hopfComplexChart a).symm w := by
  let C := hopfComplexChart a
  let q := hopfRealProductDiffeomorph.symm (hopfClockSheet s hs z)
  let w := hopfProductInverseExpr s z
  let p := actualStereoFrom s hs z.2
  let η := hopfUnitSphereRealHomeomorph.symm p
  let r := hopfFromLogRadius (z.1,η)
  have hZ : z.1 ∈ (actualCircleWindow 1 zero_lt_one (a-1/2)).source := hz.1
  rw [actualCircleWindow_source,show a-1/2+(1:ℝ)=a+1/2 by ring] at hZ
  have hRad : hopfLogRadius r = z.1 :=
    congrArg Prod.fst (hopfPolarHomeomorph.apply_symm_apply (z.1,η))
  have hr : r ∈ hopfLogWindow a := by
    change hopfLogRadius r ∈ Ioo (a-1/2) (a+1/2)
    rw [hRad]
    exact hZ
  have hq : q = hopfProjection r :=
    hopfRealProductHomeomorph_symm_mk z.1 p
  have hSource : q ∈ C.source := by
    rw [hq,show C.source = hopfProjection '' hopfLogWindow a from hopfComplexChart_source a]
    exact mem_image_of_mem _ hr
  have hC : C q = w := hopfProductInverseCoordinates a s hs hz
  refine ⟨hSource,?_,?_⟩
  · change w ∈ C.target
    rw [← hC]
    exact C.map_source hSource
  · change q = C.symm w
    rw [← hC]
    exact (C.left_inv hSource).symm

theorem hopfOriginalChartInverse_native_mdifferentiableAt (a : ℝ) (w : HopfComplexTwo)
    (hw : w ∈ (hopfComplexChart a).target) :
    MDifferentiableAt I𝒞 I𝒞 ((hopfComplexChart a).symm : HopfComplexTwo → ActualHopfSurface) w := by
  let C := hopfComplexChart a
  have hm : C ∈ IsManifold.maximalAtlas I𝒞 ∞ ActualHopfSurface :=
    IsManifold.subset_maximalAtlas (show C ∈ atlas HopfComplexTwo ActualHopfSurface from ⟨a,rfl⟩)
  have h := contMDiffOn_extend_symm hm
  change ContMDiffOn I𝒞 I𝒞 ∞ (C.symm : HopfComplexTwo → ActualHopfSurface)
    (id '' C.target) at h
  rw [Set.image_id] at h
  exact (h.contMDiffAt (C.open_target.mem_nhds hw)).mdifferentiableAt (by simp)

#print axioms hopfOriginalInverseClockChart_matching
#print axioms hopfOriginalChartInverse_native_mdifferentiableAt

end CannasHarness.Ch17ActualHopf
