import CannasHarness.Chapter11ActualS3NativeStereoTangentChain

/-! Pointwise descent of continuous alternating maps into the actual
dependent fibers of the original unit S³ tangent bundle. Every chart
pullback uses the inverse of its verified native tangent differential.
No smoothness of the total-space section is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4850000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set
open scoped Manifold ContDiff

abbrev StereoAlternating (k : ℕ) := X [⋀^Fin k]→L[ℝ] ℝ
abbrev ActualNativeAlternating (k : ℕ) (p : S3) :=
  (ActualS3Tangent p) [⋀^Fin k]→L[ℝ] ℝ
abbrev ActualNativeAlternatingField (k : ℕ) := ∀ p : S3, ActualNativeAlternating k p

def actualNativeAltFromStereo {k : ℕ}
    (s : ℝ) (hs : s^2 = 1) (Ω : X → StereoAlternating k)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) : ActualNativeAlternating k p :=
  (Ω (actualStereo s hs p)).compContinuousLinearMap
    (actualStereoNativeTangentChart s hs p hp).toContinuousLinearMap

def actualNativeAltInStereoAtPoint {k : ℕ}
    (α : ActualNativeAlternatingField k) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) : StereoAlternating k :=
  (α p).compContinuousLinearMap
    (actualStereoNativeTangentChart s hs p hp).symm.toContinuousLinearMap

def actualNativeAltStereoPullback {k : ℕ}
    (α : ActualNativeAlternatingField k) (s : ℝ) (hs : s^2 = 1)
    (x : X) : StereoAlternating k :=
  let a := actualStereo s hs
  let hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  actualNativeAltInStereoAtPoint α s hs (a.symm x) (a.symm.map_source hx)

theorem actual_native_alt_stereo_pullback_at_covered_point {k : ℕ}
    (α : ActualNativeAlternatingField k) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    actualNativeAltStereoPullback α s hs (actualStereo s hs p) =
      actualNativeAltInStereoAtPoint α s hs p hp := by
  let a := actualStereo s hs
  let q : a.source := ⟨a.symm (a p),a.symm.map_source (a.map_source hp)⟩
  let r : a.source := ⟨p,hp⟩
  have hqr : q = r := Subtype.ext (a.left_inv hp)
  exact congrArg (fun u : a.source => actualNativeAltInStereoAtPoint α s hs u.1 u.2) hqr

theorem actual_native_alt_pullback_recovers_matched_chart {k : ℕ}
    (α : ActualNativeAlternatingField k) (s : ℝ) (hs : s^2 = 1)
    (Ω : X → StereoAlternating k)
    (hα : ∀ p (hp : p ∈ (actualStereo s hs).source),
      α p = actualNativeAltFromStereo s hs Ω p hp) :
    actualNativeAltStereoPullback α s hs = Ω := by
  funext x
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source hx
  have hax : a p = x := a.right_inv hx
  change actualNativeAltStereoPullback α s hs x = Ω x
  rw [← hax, actual_native_alt_stereo_pullback_at_covered_point α s hs p hp]
  unfold actualNativeAltInStereoAtPoint
  rw [hα p hp]
  apply ContinuousAlternatingMap.ext
  intro u
  let e := actualStereoNativeTangentChart s hs p hp
  change Ω (a p) (fun i => e (e.symm (u i))) = Ω (a p) u
  have he : (fun i => e (e.symm (u i))) = u :=
    funext fun i => e.apply_symm_apply (u i)
  rw [he]

theorem actual_native_alt_value_is_recovered_from_its_chart_pullback {k : ℕ}
    (α : ActualNativeAlternatingField k) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    α p = actualNativeAltFromStereo s hs (actualNativeAltStereoPullback α s hs) p hp := by
  unfold actualNativeAltFromStereo
  rw [actual_native_alt_stereo_pullback_at_covered_point α s hs p hp]
  apply ContinuousAlternatingMap.ext
  intro u
  let e := actualStereoNativeTangentChart s hs p hp
  change α p u = α p (fun i => e.symm (e (u i)))
  have he : (fun i => e.symm (e (u i))) = u :=
    funext fun i => e.symm_apply_apply (u i)
  rw [he]

def ActualStereoAlternatingAgreement {k : ℕ}
    (ΩN ΩS : X → StereoAlternating k) : Prop :=
  ∀ p : S3, p ∈ actualNorth.source → p ∈ actualSouth.source →
    ∀ u : Fin k → X, ΩN (actualNorth p) u =
      ΩS (actualSouth p) (fun i => fderiv ℝ
        (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p) (u i))

theorem actual_native_alt_stereo_data_agree_in_same_tangent {k : ℕ}
    {ΩN ΩS : X → StereoAlternating k} (hΩ : ActualStereoAlternatingAgreement ΩN ΩS)
    (p : S3) (hN : p ∈ actualNorth.source) (hS : p ∈ actualSouth.source) :
    actualNativeAltFromStereo 1 actualNorthSign ΩN p hN =
      actualNativeAltFromStereo (-1) actualSouthSign ΩS p hS := by
  apply ContinuousAlternatingMap.ext
  intro w
  let D₁ := actualStereoNativeTangentChart 1 actualNorthSign p hN
  let D₂ := actualStereoNativeTangentChart (-1) actualSouthSign p hS
  have h := hΩ p hN hS (fun i => D₁ (w i))
  have hE : (fun i => fderiv ℝ
      (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p) (D₁ (w i))) =
        (fun i => D₂ (w i)) :=
    funext fun i => actual_stereo_transition_intertwines_one_native_tangent
      1 actualNorthSign actualSouthSign p hN hS (w i)
  change ΩN (actualNorth p) (fun i => D₁ (w i)) = ΩS (actualSouth p) (fun i => D₂ (w i))
  rwa [hE] at h

theorem actual_native_alt_chart_pair_covers_sphere (p : S3) :
    p ∈ actualNorth.source ∨ p ∈ actualSouth.source := by
  change p ∈ actualNorth.source ∪ actualSouth.source
  rw [actual_antipodal_stereo_cover]
  exact mem_univ _

def actualNativeAltFieldFromCharts {k : ℕ}
    (ΩN ΩS : X → StereoAlternating k) : ActualNativeAlternatingField k := by
  classical
  intro p
  exact if hN : p ∈ actualNorth.source then actualNativeAltFromStereo 1 actualNorthSign ΩN p hN
    else actualNativeAltFromStereo (-1) actualSouthSign ΩS p
      ((actual_native_alt_chart_pair_covers_sphere p).resolve_left hN)

theorem actual_native_alt_field_matches_north {k : ℕ}
    (ΩN ΩS : X → StereoAlternating k) (p : S3) (hN : p ∈ actualNorth.source) :
    actualNativeAltFieldFromCharts ΩN ΩS p =
      actualNativeAltFromStereo 1 actualNorthSign ΩN p hN := by
  classical
  simp only [actualNativeAltFieldFromCharts,dif_pos hN]

theorem actual_native_alt_field_matches_south {k : ℕ}
    {ΩN ΩS : X → StereoAlternating k} (hΩ : ActualStereoAlternatingAgreement ΩN ΩS)
    (p : S3) (hS : p ∈ actualSouth.source) :
    actualNativeAltFieldFromCharts ΩN ΩS p =
      actualNativeAltFromStereo (-1) actualSouthSign ΩS p hS := by
  classical
  by_cases hN : p ∈ actualNorth.source
  · rw [actual_native_alt_field_matches_north ΩN ΩS p hN]
    exact actual_native_alt_stereo_data_agree_in_same_tangent hΩ p hN hS
  · simp only [actualNativeAltFieldFromCharts,dif_neg hN]

theorem actual_native_alt_pullbacks_always_agree_across_true_sphere
    {k : ℕ} (α : ActualNativeAlternatingField k) :
    ActualStereoAlternatingAgreement (actualNativeAltStereoPullback α 1 actualNorthSign)
      (actualNativeAltStereoPullback α (-1) actualSouthSign) := by
  intro p hN hS u
  have hpullN : actualNativeAltStereoPullback α 1 actualNorthSign (actualNorth p) =
      actualNativeAltInStereoAtPoint α 1 actualNorthSign p hN :=
    actual_native_alt_stereo_pullback_at_covered_point α 1 actualNorthSign p hN
  have hpullS : actualNativeAltStereoPullback α (-1) actualSouthSign (actualSouth p) =
      actualNativeAltInStereoAtPoint α (-1) actualSouthSign p hS :=
    actual_native_alt_stereo_pullback_at_covered_point α (-1) actualSouthSign p hS
  rw [hpullN,hpullS]
  let D₁ := actualStereoNativeTangentChart 1 actualNorthSign p hN
  let D₂ := actualStereoNativeTangentChart (-1) actualSouthSign p hS
  change α p (fun i => D₁.symm (u i)) = α p
    (fun i => D₂.symm (fderiv ℝ
      (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p) (u i)))
  have hj (v : X) :
      fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p) v =
        D₂ (D₁.symm v) :=
    congrArg (fun L : X →L[ℝ] X => L v)
      (actual_stereo_overlap_native_tangent_equiv_chain 1 actualNorthSign actualSouthSign p hN hS)
  apply congrArg (fun v : Fin k → ActualS3Tangent p => α p v)
  funext i
  rw [hj,ContinuousLinearEquiv.symm_apply_apply]

theorem actual_native_alt_field_unique_from_agreeing_stereo_data
    {k : ℕ} {ΩN ΩS : X → StereoAlternating k} (hΩ : ActualStereoAlternatingAgreement ΩN ΩS) :
    ∃! α : ActualNativeAlternatingField k,
      actualNativeAltStereoPullback α 1 actualNorthSign = ΩN ∧
        actualNativeAltStereoPullback α (-1) actualSouthSign = ΩS := by
  let α := actualNativeAltFieldFromCharts ΩN ΩS
  refine ⟨α,⟨actual_native_alt_pullback_recovers_matched_chart α 1 actualNorthSign ΩN ?_,
    actual_native_alt_pullback_recovers_matched_chart α (-1) actualSouthSign ΩS ?_⟩,?_⟩
  · exact actual_native_alt_field_matches_north ΩN ΩS
  · exact actual_native_alt_field_matches_south hΩ
  · intro β hβ
    funext p
    rcases actual_native_alt_chart_pair_covers_sphere p with hN | hS
    · calc
        β p = actualNativeAltFromStereo 1 actualNorthSign
            (actualNativeAltStereoPullback β 1 actualNorthSign) p hN :=
          actual_native_alt_value_is_recovered_from_its_chart_pullback β 1 actualNorthSign p hN
        _ = actualNativeAltFromStereo 1 actualNorthSign ΩN p hN := by rw [hβ.1]
        _ = α p := (actual_native_alt_field_matches_north ΩN ΩS p hN).symm
    · calc
        β p = actualNativeAltFromStereo (-1) actualSouthSign
            (actualNativeAltStereoPullback β (-1) actualSouthSign) p hS :=
          actual_native_alt_value_is_recovered_from_its_chart_pullback β (-1) actualSouthSign p hS
        _ = actualNativeAltFromStereo (-1) actualSouthSign ΩS p hS := by rw [hβ.2]
        _ = α p := (actual_native_alt_field_matches_south hΩ p hS).symm

#print axioms actual_native_alt_stereo_pullback_at_covered_point
#print axioms actual_native_alt_pullback_recovers_matched_chart
#print axioms actual_native_alt_value_is_recovered_from_its_chart_pullback
#print axioms actual_native_alt_stereo_data_agree_in_same_tangent
#print axioms actual_native_alt_field_matches_north
#print axioms actual_native_alt_field_matches_south
#print axioms actual_native_alt_pullbacks_always_agree_across_true_sphere
#print axioms actual_native_alt_field_unique_from_agreeing_stereo_data
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
