import CannasHarness.Chapter25ActualHopfRoundProjection
import CannasHarness.Chapter11ActualS3StereographicOverlap
import CannasHarness.Chapter17ActualHopfRealPolar
import CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

/-! The original Chapter 25 round Hopf map is smooth between the actual
stereographic spheres. Carry the already certified Euclidean S³ charts
to the literal complex unit level by the real/imaginary homeomorphism
induced by the old Euclidean isometry. Use the genuine Chapter 29
*base* round atlas, not its different projection from a different level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeRoundMap
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Ch17ActualHopf (hopfSplitComplex hopfCombineComplex hopfCombine_split
  hopfSplit_combine hopfSplitComplex_norm)
open CannasHarness.Smooth.Ch11OriginalHopfPositive
  (Ambient actual_unit_sphere_norm)

abbrev ComplexPair := Fin 2 → ℂ

/-- Transport the old isometry of Euclidean complex two-space to the
literal finite-product ambient space used by the original Hopf level. -/
private def hopfComplexL2 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)

def hopfRealify : ComplexPair →L[ℝ] Ambient :=
  hopfSplitComplex.comp hopfComplexL2.symm.toContinuousLinearMap

def hopfUnrealify : Ambient →L[ℝ] ComplexPair :=
  hopfComplexL2.toContinuousLinearMap.comp hopfCombineComplex

theorem hopfRealify_coordinates (z : ComplexPair) :
    (hopfRealify z 0, hopfRealify z 1, hopfRealify z 2, hopfRealify z 3) =
      ((z 0).re, (z 0).im, (z 1).re, (z 1).im) := rfl

theorem hopfUnrealify_coordinates (p : Ambient) :
    hopfUnrealify p 0 = ⟨p 0, p 1⟩ ∧ hopfUnrealify p 1 = ⟨p 2, p 3⟩ := ⟨rfl,rfl⟩

private theorem hopfUnrealify_realify (z : ComplexPair) :
    hopfUnrealify (hopfRealify z) = z := by
  change hopfComplexL2 (hopfCombineComplex (hopfSplitComplex (hopfComplexL2.symm z))) = z
  rw [hopfCombine_split, hopfComplexL2.apply_symm_apply]

private theorem hopfRealify_unrealify (p : Ambient) :
    hopfRealify (hopfUnrealify p) = p := by
  change hopfSplitComplex (hopfComplexL2.symm (hopfComplexL2 (hopfCombineComplex p))) = p
  rw [hopfComplexL2.symm_apply_apply, hopfSplit_combine]

theorem hopfRealify_sq_norm (z : ComplexPair) :
    ‖hopfRealify z‖ ^ 2 = Complex.normSq (z 0) + Complex.normSq (z 1) := by
  change ‖hopfSplitComplex (hopfComplexL2.symm z)‖ ^ 2 = _
  rw [hopfSplitComplex_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rfl

private def hopfRealSphere (z : HopfS3) : S3 := by
  refine ⟨hopfRealify z.val, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have h := hopfRealify_sq_norm z.val
  rw [hopfSphere_unit z] at h
  nlinarith [norm_nonneg (hopfRealify z.val)]

private def hopfComplexSphere (p : S3) : HopfS3 := by
  refine ⟨hopfUnrealify p.val, ?_⟩
  change hopfUnrealify p.val ∈ {z : ComplexPair |
    CannasHarness.Chapter24WeightedSupportCircle.momentValue unitWeights z = unitLevel}
  rw [original_unitSphere_eq]
  have h := hopfRealify_sq_norm (hopfUnrealify p.val)
  rw [hopfRealify_unrealify, actual_unit_sphere_norm p, one_pow] at h
  simpa only [Set.mem_setOf_eq] using h.symm

/-- Exactly the real/imaginary coordinate map on the literal original complex level. -/
def hopfRealSphereHomeomorph : HopfS3 ≃ₜ S3 where
  toFun := hopfRealSphere
  invFun := hopfComplexSphere
  left_inv z := Subtype.ext (hopfUnrealify_realify z.val)
  right_inv p := Subtype.ext (hopfRealify_unrealify p.val)
  continuous_toFun := (hopfRealify.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hopfUnrealify.continuous.comp continuous_subtype_val).subtype_mk _

theorem hopfRealSphereHomeomorph_apply (z : HopfS3) :
    (hopfRealSphereHomeomorph z).val = hopfRealify z.val := rfl

theorem hopfRealSphereHomeomorph_symm_apply (p : S3) :
    (hopfRealSphereHomeomorph.symm p).val = hopfUnrealify p.val := rfl

def hopfS3Stereo (s : ℝ) (hs : s^2 = 1) : OpenPartialHomeomorph HopfS3 X3 :=
  hopfRealSphereHomeomorph.transOpenPartialHomeomorph (actualStereo s hs)

@[implicit_reducible]
def hopfS3ChartedSpace : ChartedSpace X3 HopfS3 where
  atlas := {e | ∃ (s : ℝ) (hs : s^2 = 1), e = hopfS3Stereo s hs}
  chartAt z :=
    if hopfRealSphereHomeomorph z = actualPole 1 actualNorthSign then
      hopfS3Stereo (-1) actualSouthSign
    else hopfS3Stereo 1 actualNorthSign
  mem_chart_source z := by
    by_cases h : hopfRealSphereHomeomorph z = actualPole 1 actualNorthSign
    · rw [if_pos h]
      change hopfRealSphereHomeomorph z ∈ (actualStereo (-1) actualSouthSign).source
      rw [actual_stereo_source]
      change hopfRealSphereHomeomorph z ≠ actualPole (-1) actualSouthSign
      rw [h]
      exact actual_opposite_poles_distinct 1 actualNorthSign actualSouthSign
    · rw [if_neg h]
      change hopfRealSphereHomeomorph z ∈ (actualStereo 1 actualNorthSign).source
      rwa [actual_stereo_source]
  chart_mem_atlas z := by
    by_cases h : hopfRealSphereHomeomorph z = actualPole 1 actualNorthSign
    · rw [if_pos h]
      exact ⟨-1, actualSouthSign, rfl⟩
    · rw [if_neg h]
      exact ⟨1, actualNorthSign, rfl⟩

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace

theorem hopfS3Stereo_transition (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1) :
    (hopfS3Stereo s hs).symm.trans (hopfS3Stereo t ht) =
      (actualStereo s hs).symm.trans (actualStereo t ht) := by
  rw [hopfS3Stereo, hopfS3Stereo, Homeomorph.transOpenPartialHomeomorph_eq_trans,
    Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  simp only [OpenPartialHomeomorph.trans_assoc]
  congr 1
  rw [← OpenPartialHomeomorph.trans_assoc]
  rw [← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]

theorem hopfS3_real_isManifold : IsManifold 𝓘(ℝ,X3) ∞ HopfS3 := by
  apply isManifold_of_contDiffOn
  rintro e f ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp,
    preimage_id, range_id, inter_univ, hopfS3Stereo_transition] using
      actual_stereo_all_transitions_smooth s t hs ht

local instance : IsManifold 𝓘(ℝ,X3) ∞ HopfS3 := hopfS3_real_isManifold
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ HopfS2 := bookRoundSphere_real_isManifold

def complexCoordinatesInStereo (s : ℝ) (x : X3) : ComplexPair :=
  hopfUnrealify (actualStereoFromAmbient s x)

theorem hopfS3Stereo_inverse_coordinate (s : ℝ) (hs : s^2 = 1) (x : X3) :
    ((hopfS3Stereo s hs).symm x).val = complexCoordinatesInStereo s x := rfl

private theorem complexCoordinatesInStereo_smooth (s : ℝ) :
    ContDiff ℝ ∞ (complexCoordinatesInStereo s) :=
  hopfUnrealify.contDiff.comp (actual_stereo_from_ambient_smooth s)

private theorem hopf_component_germ (s : ℝ) :
    ContDiff ℝ ∞ (fun x : X3 =>
      2 * (complexCoordinatesInStereo s x 0 * conj (complexCoordinatesInStereo s x 1))) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun x => complexCoordinatesInStereo s x i) :=
    (ContinuousLinearMap.proj i : ComplexPair →L[ℝ] ℂ).contDiff.comp
      (complexCoordinatesInStereo_smooth s)
  exact contDiff_const.mul ((h 0).mul
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (h 1)))

private theorem hopf_height_germ (s : ℝ) :
    ContDiff ℝ ∞ (fun x : X3 =>
      Complex.normSq (complexCoordinatesInStereo s x 0) -
      Complex.normSq (complexCoordinatesInStereo s x 1)) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun x => complexCoordinatesInStereo s x i) :=
    (ContinuousLinearMap.proj i : ComplexPair →L[ℝ] ℂ).contDiff.comp
      (complexCoordinatesInStereo_smooth s)
  have hs : ContDiff ℝ ∞ Complex.normSq := by
    change ContDiff ℝ ∞ (fun c : ℂ => Complex.normSq c)
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (hs.comp (h 0)).sub (hs.comp (h 1))

/-- Simultaneous real-coordinate proof valid on each actual source/target
chart overlap, including points on the exceptional fiber of the other cap. -/
theorem actualHopfRound_contMDiff :
    ContMDiff 𝓘(ℝ,X3) 𝓘(ℝ,ℂ) ∞ actualHopfRound := by
  intro z
  let h := chartAt X3 z
  have hz : z ∈ h.source := mem_chart_source X3 z
  have ha : h ∈ atlas X3 HopfS3 := chart_mem_atlas X3 z
  obtain ⟨s, hs, hh⟩ : ∃ (s : ℝ) (hs : s^2 = 1), h = hopfS3Stereo s hs := ha
  have hz' : z ∈ (hopfS3Stereo s hs).source := hh ▸ hz
  have ha' : hopfS3Stereo s hs ∈ atlas X3 HopfS3 := ⟨s,hs,rfl⟩
  have hleft := (hopfS3Stereo s hs).left_inv hz'
  let c := fun x : X3 => 2 * (complexCoordinatesInStereo s x 0 *
    conj (complexCoordinatesInStereo s x 1))
  let t := fun x : X3 => Complex.normSq (complexCoordinatesInStereo s x 0) -
    Complex.normSq (complexCoordinatesInStereo s x 1)
  have hc : ContDiff ℝ ∞ c := hopf_component_germ s
  have ht : ContDiff ℝ ∞ t := hopf_height_germ s
  have he : t (hopfS3Stereo s hs z) = bookSphereHeight (actualHopfRound z) := by
    change hopfHeight ((hopfS3Stereo s hs).symm (hopfS3Stereo s hs z)) = hopfHeight z
    rw [hleft]
  rcases bookSphere_oppositeCharts_cover (actualHopfRound z) with hn | hsouth
  · have hna : bookNorthSphereChart ∈ atlas ℂ HopfS2 := Or.inl rfl
    rw [ContMDiffAt, contMDiffWithinAt_iff_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas ha') (IsManifold.subset_maximalAtlas hna) hz' hn]
    refine ⟨actualHopfRound_continuous.continuousWithinAt, ?_⟩
    have hd : 0 < 1 + t (hopfS3Stereo s hs z) := by
      rw [he]
      rw [bookNorthSphereChart_source] at hn
      change -1 < bookSphereHeight (actualHopfRound z) at hn
      linarith
    have hi : ContDiffAt ℝ ∞ (fun x : X3 => (1 + t x)⁻¹) (hopfS3Stereo s hs z) :=
      (contDiff_const.add ht).contDiffAt.inv hd.ne'
    have hx : ContDiffAt ℝ ∞ (fun x : X3 => c x / ((1 + t x : ℝ) : ℂ))
        (hopfS3Stereo s hs z) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_inv] using
        hc.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hi)
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id]
    have hread : bookNorthSphereChart ∘ actualHopfRound ∘ (hopfS3Stereo s hs).symm =
        fun x : X3 => c x / ((1 + t x : ℝ) : ℂ) := by
      funext x
      change bookNorthSphereChart (actualHopfRound ((hopfS3Stereo s hs).symm x)) = _
      rw [bookNorthSphereChart_apply]
      rfl
    rw [hread]
    exact hx.contDiffWithinAt
  · have hsa : bookSouthSphereChart ∈ atlas ℂ HopfS2 := Or.inr rfl
    rw [ContMDiffAt, contMDiffWithinAt_iff_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas ha') (IsManifold.subset_maximalAtlas hsa) hz' hsouth]
    refine ⟨actualHopfRound_continuous.continuousWithinAt, ?_⟩
    have hd : 0 < 1 - t (hopfS3Stereo s hs z) := by
      rw [he, sub_pos]
      rwa [bookSouthSphereChart_source] at hsouth
    have hi : ContDiffAt ℝ ∞ (fun x : X3 => (1 - t x)⁻¹) (hopfS3Stereo s hs z) :=
      (contDiff_const.sub ht).contDiffAt.inv hd.ne'
    have hconjc : ContDiff ℝ ∞ (fun x : X3 => conj (c x)) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hc
    have hx : ContDiffAt ℝ ∞ (fun x : X3 => conj (c x) / ((1 - t x : ℝ) : ℂ))
        (hopfS3Stereo s hs z) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_inv] using
        hconjc.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hi)
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id]
    have hread : bookSouthSphereChart ∘ actualHopfRound ∘ (hopfS3Stereo s hs).symm =
        fun x : X3 => conj (c x) / ((1 - t x : ℝ) : ℂ) := by
      funext x
      change bookSouthSphereChart (actualHopfRound ((hopfS3Stereo s hs).symm x)) = _
      rw [bookSouthSphereChart_apply]
      rfl
    rw [hread]
    exact hx.contDiffWithinAt

#print axioms hopfRealify_coordinates
#print axioms hopfRealify_sq_norm
#print axioms hopfRealSphereHomeomorph
#print axioms hopfS3Stereo_transition
#print axioms hopfS3_real_isManifold
#print axioms actualHopfRound_contMDiff
end CannasHarness.Chapter25ActualHopfNativeRoundMap
