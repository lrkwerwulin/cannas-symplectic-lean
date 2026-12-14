import CannasHarness.Chapter17ActualHopfRealPolar
import CannasHarness.Chapter17ActualHopfComplexAtlas
import CannasHarness.Chapter11ActualS3StereographicOverlap
import CannasHarness.Chapter23ActualAddCircleAtlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The author's actual complex atlas regarded as a real atlas is smoothly
identified with the actual product of the real period-one circle and
the ordinary stereographic S³. No closed two-form or homology is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 60000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11OriginalHopfPositive (Ambient)
open Smooth.Ch11ActualS3Stereo
open Smooth.Chapter23NativeAddCircleAtlas

theorem hopfComplexTransition_contDiffOn_real (a b : ℝ) :
    ContDiffOn ℝ ∞ (hopfComplexTransition a b) (hopfComplexTransition a b).source := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  obtain ⟨k,U,hU,hzU,_,he⟩ := hopfComplexTransition_locally_originalDilation a b z hz
  have h : ContDiff ℝ ∞ (fun w : HopfComplexTwo => (2:ℝ)^k • w) :=
    contDiff_const_smul ((2:ℝ)^k)
  have hreal : (2:ℂ)^k = Complex.ofReal ((2:ℝ)^k) := by
    rw [Complex.ofReal_zpow]
    norm_num
  refine ⟨U,hU,hzU,h.contDiffOn.congr (fun w hw => (he hw.2).trans ?_)⟩
  change (2:ℂ)^k • w = ((2:ℝ)^k) • w
  rw [hreal,Complex.coe_smul]

/-- The real charts are literally the existing complex charts, not an atlas
defined by transport along the desired product diffeomorphism. -/
instance hopfActualRealManifold : IsManifold (𝓘(ℝ, HopfComplexTwo)) ∞ ActualHopfSurface := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq,hopfComplexTransition] using
    hopfComplexTransition_contDiffOn_real a b

private theorem hopfPeriodPos : 0 < (1 : ℝ) := zero_lt_one

@[reducible] def hopfProductCircleCharts : ChartedSpace ℝ HopfUnitCircle :=
  actualAddCircleChartedSpace 1 hopfPeriodPos

@[reducible] def hopfProductSphereCharts : ChartedSpace X3 S3 := actualS3TwoChartedSpace

attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

local instance : IsManifold (𝓘(ℝ,ℝ)) ∞ HopfUnitCircle := actualAddCircle_isManifold 1 hopfPeriodPos
local instance : IsManifold (𝓘(ℝ,X3)) ∞ S3 := actual_standard_s3_is_manifold_two_stereographic

abbrev HopfRealProduct := HopfUnitCircle × S3

abbrev hopfRealProductModel : ModelWithCorners ℝ (ℝ × X3) (ModelProd ℝ X3) :=
  (𝓘(ℝ,ℝ)).prod (𝓘(ℝ,X3))

theorem hopfRealProduct_isManifold : IsManifold hopfRealProductModel ∞ HopfRealProduct := inferInstance

def hopfRealProductHomeomorph : ActualHopfSurface ≃ₜ HopfRealProduct :=
  hopfSurfaceHomeomorph.trans
    (Homeomorph.prodCongr (Homeomorph.refl HopfUnitCircle) hopfUnitSphereRealHomeomorph)

theorem hopfRealProductHomeomorph_projection (z : HopfPuncture) :
    hopfRealProductHomeomorph (hopfProjection z) =
      ((hopfLogRadius z : HopfUnitCircle), hopfUnitSphereRealHomeomorph (hopfUnitDirection z)) := rfl

theorem hopfRealProductHomeomorph_symm_mk (t : ℝ) (p : S3) :
    hopfRealProductHomeomorph.symm ((t:HopfUnitCircle),p) =
      hopfProjection (hopfFromLogRadius (t,hopfUnitSphereRealHomeomorph.symm p)) := by
  apply hopfRealProductHomeomorph.injective
  rw [Homeomorph.apply_symm_apply,hopfRealProductHomeomorph_projection]
  have h := hopfPolarHomeomorph.apply_symm_apply (t,hopfUnitSphereRealHomeomorph.symm p)
  change (hopfLogRadius (hopfFromLogRadius (t,hopfUnitSphereRealHomeomorph.symm p)),
          hopfUnitDirection (hopfFromLogRadius (t,hopfUnitSphereRealHomeomorph.symm p))) =
    (t,hopfUnitSphereRealHomeomorph.symm p) at h
  let z := hopfFromLogRadius (t,hopfUnitSphereRealHomeomorph.symm p)
  have ht : hopfLogRadius z = t := congrArg Prod.fst h
  have hp : hopfUnitDirection z = hopfUnitSphereRealHomeomorph.symm p := congrArg Prod.snd h
  change ((t:HopfUnitCircle),p) =
    ((hopfLogRadius z:HopfUnitCircle),hopfUnitSphereRealHomeomorph (hopfUnitDirection z))
  rw [ht,hp,Homeomorph.apply_symm_apply]

private def hopfCirclePartial (a : ℝ) : OpenPartialHomeomorph ℝ HopfUnitCircle :=
  actualCircleWindow 1 hopfPeriodPos (a-1/2)

private theorem hopfCirclePartial_source (a : ℝ) :
    (hopfCirclePartial a).source = Ioo (a-1/2) (a+1/2) := by
  rw [hopfCirclePartial,actualCircleWindow_source,show a-1/2+(1:ℝ)=a+1/2 by ring]

def hopfRealProductChart (a s : ℝ) (hs : s^2=1) :
    OpenPartialHomeomorph HopfRealProduct (ModelProd ℝ X3) :=
  (hopfCirclePartial a).symm.prod (actualStereo s hs)

theorem hopfRealProductChart_mem_atlas (a s : ℝ) (hs : s^2=1) :
    hopfRealProductChart a s hs ∈ atlas (ModelProd ℝ X3) HopfRealProduct := by
  refine ⟨(hopfCirclePartial a).symm,?_,actualStereo s hs,⟨s,hs,rfl⟩,rfl⟩
  exact actualAddCircleWindow_mem_atlas 1 hopfPeriodPos (a-1/2)

private theorem hopfComplexChart_mem_atlas (a : ℝ) :
    hopfComplexChart a ∈ atlas HopfComplexTwo ActualHopfSurface := ⟨a,rfl⟩

def hopfProductForwardExpr (s : ℝ) (z : HopfComplexTwo) : ℝ × X3 :=
  (Real.log ‖z‖ / Real.log 2, actualStereoAmbient s (‖z‖⁻¹ • hopfSplitComplex z))

def hopfProductInverseExpr (s : ℝ) (x : ℝ × X3) : HopfComplexTwo :=
  ((Real.exp (x.1 * Real.log 2) : ℝ) : ℂ) • hopfCombineComplex (actualStereoFromAmbient s x.2)

/-- In any matched annular and circle window the forward coordinates are
the original normalized radius, followed by the true real stereographic map. -/
theorem hopfProductForwardCoordinates (a s : ℝ) (hs : s^2=1) {w : HopfComplexTwo}
    (hw : w ∈ (hopfComplexChart a).target) :
    hopfRealProductChart a s hs (hopfRealProductHomeomorph ((hopfComplexChart a).symm w)) =
      hopfProductForwardExpr s w := by
  rw [hopfComplexChart_target] at hw
  obtain ⟨z,hza,rfl⟩ := hw
  rw [hopfComplexChart_symm_of_window a z hza,hopfRealProductHomeomorph_projection]
  apply Prod.ext
  · have hR : hopfLogRadius z ∈ (hopfCirclePartial a).source := by
      rw [hopfCirclePartial_source]
      exact hza
    exact (hopfCirclePartial a).left_inv hR
  · change actualStereoAmbient s (hopfUnitSphereRealHomeomorph (hopfUnitDirection z) : Ambient) = _
    exact congrArg (actualStereoAmbient s) (hopfUnitSphereRealHomeomorph_direction z)

/-- Inverse coordinates use the exact circle lift and stereographic inverse;
there is no choice of a varying branch inside this actual window. -/
theorem hopfProductInverseCoordinates (a s : ℝ) (hs : s^2=1) {x : ℝ × X3}
    (hx : x ∈ (hopfRealProductChart a s hs).target) :
    hopfComplexChart a (hopfRealProductHomeomorph.symm ((hopfRealProductChart a s hs).symm x)) =
      hopfProductInverseExpr s x := by
  have ht : x.1 ∈ (hopfCirclePartial a).source := hx.1
  let p : S3 := actualStereoFrom s hs x.2
  let z : HopfPuncture := hopfFromLogRadius (x.1,hopfUnitSphereRealHomeomorph.symm p)
  have hzs : hopfLogRadius z = x.1 :=
    congrArg Prod.fst (hopfPolarHomeomorph.apply_symm_apply (x.1,hopfUnitSphereRealHomeomorph.symm p))
  have hz : z ∈ hopfLogWindow a := by
    change hopfLogRadius z ∈ Ioo (a-1/2) (a+1/2)
    rwa [hzs,← hopfCirclePartial_source]
  change hopfComplexChart a (hopfRealProductHomeomorph.symm ((x.1:HopfUnitCircle),p)) = _
  rw [hopfRealProductHomeomorph_symm_mk]
  exact (hopfComplexChart_projection_of_window a z hz).trans rfl

private theorem hopfProductForwardExpr_contDiffAt (s : ℝ) {z : HopfComplexTwo} (hz : z ≠ 0)
    (hd : 1 - s * actualHeight (‖z‖⁻¹ • hopfSplitComplex z) ≠ 0) :
    ContDiffAt ℝ ∞ (hopfProductForwardExpr s) z := by
  let v : Ambient := ‖z‖⁻¹ • hopfSplitComplex z
  have hc : ContDiffAt ℝ ∞ (fun p : Ambient => 1 - s * actualHeight p) v :=
    (contDiff_const.sub (contDiff_const.mul actualHeight.contDiff)).contDiffAt
  have hh : ContDiffAt ℝ ∞ (actualStereoAmbient s) v :=
    (hc.inv hd).smul actualHorizontal.contDiff.contDiffAt
  have hv : ContDiffAt ℝ ∞
      (actualStereoAmbient s ∘ (fun w : HopfComplexTwo => ‖w‖⁻¹ • hopfSplitComplex w)) z :=
    hh.comp z (hopfNormalizedRealAmbient_contDiffAt hz)
  exact (hopfLogRadiusAmbient_contDiffAt hz).prodMk hv

private theorem hopfProductInverseExpr_contDiff (s : ℝ) :
    ContDiff ℝ ∞ (hopfProductInverseExpr s) := by
  have he : ContDiff ℝ ∞ (fun x : ℝ × X3 => Real.exp (x.1 * Real.log 2)) :=
    (contDiff_fst.mul contDiff_const).exp
  exact (Complex.ofRealCLM.contDiff.comp he).smul
    (hopfCombineComplex.contDiff.comp ((actual_stereo_from_ambient_smooth s).comp contDiff_snd))

private theorem hopfMatchedCharts (q : ActualHopfSurface) :
    ∃ (a s : ℝ) (hs : s^2=1), q ∈ (hopfComplexChart a).source ∧
      hopfRealProductHomeomorph q ∈ (hopfRealProductChart a s hs).source := by
  obtain ⟨z,rfl⟩ := hopfProjection_surjective q
  let a := hopfLogRadius z
  have hwin : z ∈ hopfLogWindow a := hopfLogWindow_self z
  have hC : hopfProjection z ∈ (hopfComplexChart a).source := by
    rw [hopfComplexChart_source]
    exact mem_image_of_mem _ hwin
  have hcircle : (hopfLogRadius z : HopfUnitCircle) ∈ (hopfCirclePartial a).target :=
    (hopfCirclePartial a).map_source (by rw [hopfCirclePartial_source]; exact hwin)
  have hS : hopfUnitSphereRealHomeomorph (hopfUnitDirection z) ∈
      actualNorth.source ∪ actualSouth.source := by rw [actual_antipodal_stereo_cover]; trivial
  rw [hopfRealProductHomeomorph_projection]
  rcases hS with hN|hS'
  · exact ⟨a,1,actualNorthSign,hC,⟨hcircle,hN⟩⟩
  · exact ⟨a,-1,actualSouthSign,hC,⟨hcircle,hS'⟩⟩

private theorem hopfForwardCoordinate_contDiffAt (a s : ℝ) (hs : s^2=1) {q : ActualHopfSurface}
    (hq : q ∈ (hopfComplexChart a).source)
    (hY : hopfRealProductHomeomorph q ∈ (hopfRealProductChart a s hs).source) :
    ContDiffAt ℝ ∞ (hopfRealProductChart a s hs ∘ hopfRealProductHomeomorph ∘
      (hopfComplexChart a).symm : HopfComplexTwo → (ℝ × X3)) (hopfComplexChart a q) := by
  have h := hq
  rw [hopfComplexChart_source] at h
  obtain ⟨z,hza,rfl⟩ := h
  have he := hopfComplexChart_projection_of_window a z hza
  have hS : (hopfRealProductHomeomorph (hopfProjection z)).2 ∈ (actualStereo s hs).source := hY.2
  rw [hopfRealProductHomeomorph_projection] at hS
  have hn := (actual_pole_domain_characterization s hs _).1 hS
  rw [hopfUnitSphereRealHomeomorph_direction] at hn
  have htarget := (hopfComplexChart a).map_source hq
  rw [he] at htarget ⊢
  apply (hopfProductForwardExpr_contDiffAt s z.2 hn).congr_of_eventuallyEq
  filter_upwards [(hopfComplexChart a).open_target.mem_nhds htarget] with w hw
  exact hopfProductForwardCoordinates a s hs hw

private theorem hopfInverseCoordinate_contDiffAt (a s : ℝ) (hs : s^2=1) {p : HopfRealProduct}
    (hp : p ∈ (hopfRealProductChart a s hs).source) :
    ContDiffAt ℝ ∞ (hopfComplexChart a ∘ hopfRealProductHomeomorph.symm ∘
      (hopfRealProductChart a s hs).symm : (ℝ × X3) → HopfComplexTwo) (hopfRealProductChart a s hs p) := by
  apply (hopfProductInverseExpr_contDiff s).contDiffAt.congr_of_eventuallyEq
  filter_upwards [(hopfRealProductChart a s hs).open_target.mem_nhds
    ((hopfRealProductChart a s hs).map_source hp)] with x hx
  exact hopfProductInverseCoordinates a s hs hx

theorem hopfRealProductHomeomorph_contMDiff :
    ContMDiff (𝓘(ℝ,HopfComplexTwo)) hopfRealProductModel ∞ hopfRealProductHomeomorph := by
  intro q
  obtain ⟨a,s,hs,hq,hy⟩ := hopfMatchedCharts q
  rw [ContMDiffAt,contMDiffWithinAt_iff_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (hopfComplexChart_mem_atlas a))
    (IsManifold.subset_maximalAtlas (hopfRealProductChart_mem_atlas a s hs)) hq hy]
  exact ⟨hopfRealProductHomeomorph.continuous.continuousWithinAt,
    (hopfForwardCoordinate_contDiffAt a s hs hq hy).contDiffWithinAt⟩

theorem hopfRealProductHomeomorph_symm_contMDiff :
    ContMDiff hopfRealProductModel (𝓘(ℝ,HopfComplexTwo)) ∞ hopfRealProductHomeomorph.symm := by
  intro p
  let q := hopfRealProductHomeomorph.symm p
  obtain ⟨a,s,hs,hq,hy⟩ := hopfMatchedCharts q
  have hp : p ∈ (hopfRealProductChart a s hs).source := by
    simpa only [q,Homeomorph.apply_symm_apply] using hy
  rw [ContMDiffAt,contMDiffWithinAt_iff_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (hopfRealProductChart_mem_atlas a s hs))
    (IsManifold.subset_maximalAtlas (hopfComplexChart_mem_atlas a)) hp hq]
  exact ⟨hopfRealProductHomeomorph.symm.continuous.continuousWithinAt,
    (hopfInverseCoordinate_contDiffAt a s hs hp).contDiffWithinAt⟩

/-- The true smooth product of the author's Hopf surface, with the real
structure underlying its genuine complex atlas. -/
def hopfRealProductDiffeomorph :
    Diffeomorph (𝓘(ℝ,HopfComplexTwo)) hopfRealProductModel ActualHopfSurface HopfRealProduct ∞ where
  toEquiv := hopfRealProductHomeomorph.toEquiv
  contMDiff_toFun := hopfRealProductHomeomorph_contMDiff
  contMDiff_invFun := hopfRealProductHomeomorph_symm_contMDiff

theorem hopfRealProductDiffeomorph_projection (z : HopfPuncture) :
    hopfRealProductDiffeomorph (hopfProjection z) =
      ((hopfLogRadius z : HopfUnitCircle), hopfUnitSphereRealHomeomorph (hopfUnitDirection z)) :=
  hopfRealProductHomeomorph_projection z

#print axioms hopfComplexTransition_contDiffOn_real
#print axioms hopfActualRealManifold
#print axioms hopfRealProduct_isManifold
#print axioms hopfRealProductChart_mem_atlas
#print axioms hopfProductForwardCoordinates
#print axioms hopfProductInverseCoordinates
#print axioms hopfRealProductHomeomorph_contMDiff
#print axioms hopfRealProductHomeomorph_symm_contMDiff
#print axioms hopfRealProductDiffeomorph
#print axioms hopfRealProductDiffeomorph_projection

end CannasHarness.Ch17ActualHopf

