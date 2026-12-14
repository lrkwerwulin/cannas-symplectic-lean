import CannasHarness.Chapter11ActualS3NativeSurfaceCharacteristicPullback

/-! The genuine signed divergence of the actual characteristic field
is the restriction of the same exterior two-form. At an immersed
characteristic singularity the two tangent planes coincide and this
trace is nonzero. The trace alone does not imply that the singularity
is isolated, nor that it is elliptic or hyperbolic. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open Set Function
open scoped Manifold ContDiff

local instance ch11SurfaceCharacteristicTrace_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11SurfaceCharacteristicTrace_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

def actualSurfaceCharacteristicDivergence (W : ActualSurfaceCoord → ActualSurfaceCoord)
    (x : ActualSurfaceCoord) : ℝ :=
  fderiv ℝ W x (actualSurfaceBasis 0) 0 + fderiv ℝ W x (actualSurfaceBasis 1) 1

def actualSurfaceCovectorCurl (A : ActualSurfaceCoord → ActualSurfaceCov) (x : ActualSurfaceCoord) : ℝ :=
  fderiv ℝ A x (actualSurfaceBasis 0) (actualSurfaceBasis 1) -
    fderiv ℝ A x (actualSurfaceBasis 1) (actualSurfaceBasis 0)

theorem actual_surface_characteristic_divergence_eq_covector_curl
    {A : ActualSurfaceCoord → ActualSurfaceCov} {x : ActualSurfaceCoord}
    (hA : DifferentiableAt ℝ A x) :
    actualSurfaceCharacteristicDivergence (fun y => actualSurfaceCharacteristicVector (A y)) x =
      actualSurfaceCovectorCurl A x := by
  let W := fun y => actualSurfaceCharacteristicVector (A y)
  have hDiff (i : Fin 2) : DifferentiableAt ℝ (fun y => W y i) x := by
    fin_cases i
    · exact hA.clm_apply (differentiableAt_const (actualSurfaceBasis 1))
    · exact (hA.clm_apply (differentiableAt_const (actualSurfaceBasis 0))).neg
  have hW : DifferentiableAt ℝ W x := differentiableAt_pi.2 hDiff
  have h₀ := congrArg (fun L : ActualSurfaceCoord →L[ℝ] ℝ => L (actualSurfaceBasis 0))
    (fderiv_apply hW (0 : Fin 2))
  have h₁ := congrArg (fun L : ActualSurfaceCoord →L[ℝ] ℝ => L (actualSurfaceBasis 1))
    (fderiv_apply hW (1 : Fin 2))
  change fderiv ℝ (fun y => A y (actualSurfaceBasis 1)) x (actualSurfaceBasis 0) =
    fderiv ℝ W x (actualSurfaceBasis 0) 0 at h₀
  change fderiv ℝ (fun y => - A y (actualSurfaceBasis 0)) x (actualSurfaceBasis 1) =
    fderiv ℝ W x (actualSurfaceBasis 1) 1 at h₁
  have hEval (i : Fin 2) : fderiv ℝ (fun y => A y (actualSurfaceBasis i)) x =
      (fderiv ℝ A x).flip (actualSurfaceBasis i) := by
    rw [fderiv_clm_apply hA (differentiableAt_const (actualSurfaceBasis i)),fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add]
  change fderiv ℝ W x (actualSurfaceBasis 0) 0 + fderiv ℝ W x (actualSurfaceBasis 1) 1 = _
  rw [← h₀,← h₁,fderiv_fun_neg,hEval 1,hEval 0]
  rfl

theorem actual_surface_true_covector_pullback_fderiv
    {F : ActualSurfaceCoord → X} {A : X → Cov} {x : ActualSurfaceCoord}
    (hF : ContDiffAt ℝ 2 F x) (hA : DifferentiableAt ℝ A (F x)) (v w : ActualSurfaceCoord) :
    fderiv ℝ (actualSurfaceCoordinatePullbackCovector F A) x v w =
      fderiv ℝ A (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) +
        A (F x) (fderiv ℝ (fderiv ℝ F) x v w) := by
  have hdF := hF.differentiableAt two_ne_zero
  have hddF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hA' := hA.hasFDerivAt.comp x hdF.hasFDerivAt
  have h := (hA'.clm_comp hddF.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => ((A ∘ F) y).comp (fderiv ℝ F y)) x v w = _
  rw [h]
  exact add_comm _ _

theorem actual_surface_covector_curl_is_pullback_of_true_exterior
    {F : ActualSurfaceCoord → X} {A : X → Cov} {x : ActualSurfaceCoord}
    (hF : ContDiffAt ℝ 2 F x) (hA : DifferentiableAt ℝ A (F x)) :
    actualSurfaceCovectorCurl (actualSurfaceCoordinatePullbackCovector F A) x =
      actualCoordinateExterior A (F x) ![
        fderiv ℝ F x (actualSurfaceBasis 0),fderiv ℝ F x (actualSurfaceBasis 1)] := by
  have hs : IsSymmSndFDerivAt ℝ F x := hF.isSymmSndFDerivAt (by simp)
  rw [actualSurfaceCovectorCurl,actual_surface_true_covector_pullback_fderiv hF hA,
    actual_surface_true_covector_pullback_fderiv hF hA,actual_coordinate_exterior_on_slots hA]
  let v := actualSurfaceBasis 0
  let w := actualSurfaceBasis 1
  change fderiv ℝ A (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) +
      A (F x) (fderiv ℝ (fderiv ℝ F) x v w) -
    (fderiv ℝ A (F x) (fderiv ℝ F x w) (fderiv ℝ F x v) +
      A (F x) (fderiv ℝ (fderiv ℝ F) x w v)) =
    fderiv ℝ A (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) -
      fderiv ℝ A (F x) (fderiv ℝ F x w) (fderiv ℝ F x v)
  rw [hs.eq v w]
  ring

theorem actual_s3_characteristic_surface_divergence_is_true_native_two_form
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hEq : ActualS3NativeCovectorHasTrueExterior α B)
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (s : ℝ) (hs : s^2 = 1) (hChart : MapsTo ι U (actualStereo s hs).source)
    {x : ActualSurfaceCoord} (hx : x ∈ U) :
    actualSurfaceCharacteristicDivergence (actualS3CharacteristicSurfaceGenerator α ι s hs) x =
      B (ι x) ![actualS3CharacteristicSurfaceDerivative ι x (actualSurfaceBasis 0),
        actualS3CharacteristicSurfaceDerivative ι x (actualSurfaceBasis 1)] := by
  let F := actualS3CharacteristicSurfaceChartMap ι s hs
  let A := actualS3NativeCovectorPullback α s hs
  let D := actualS3CharacteristicSurfaceDerivative ι x
  have hF : ContDiffAt ℝ 2 F x :=
    ((actual_s3_characteristic_surface_chart_map_smooth hι s hs hChart).contDiffAt
      (hU.mem_nhds hx)).of_le ENat.LEInfty.out
  have hA : DifferentiableAt ℝ A (F x) := (hα s hs).differentiable (by simp) _
  have hi : MDifferentiableAt I₂ I₃ ι x :=
    (hι.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hCov : DifferentiableAt ℝ (actualS3CharacteristicSurfaceCovector α ι s hs) x :=
    ((actual_s3_characteristic_surface_covector_smooth hα hU hι s hs hChart).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  change actualSurfaceCharacteristicDivergence
    (fun y => actualSurfaceCharacteristicVector (actualS3CharacteristicSurfaceCovector α ι s hs y)) x = _
  rw [actual_surface_characteristic_divergence_eq_covector_curl hCov]
  change actualSurfaceCovectorCurl (actualSurfaceCoordinatePullbackCovector F A) x =
    B (ι x) ![D (actualSurfaceBasis 0),D (actualSurfaceBasis 1)]
  rw [actual_surface_covector_curl_is_pullback_of_true_exterior hF hA,
    show actualCoordinateExterior A = actualNativeAltStereoPullback B s hs from hEq s hs,
    show F x = actualStereo s hs (ι x) from rfl,
    actual_native_alt_stereo_pullback_at_covered_point B s hs (ι x) (hChart hx)]
  let C := actualStereoNativeTangentChart s hs (ι x) (hChart hx)
  change B (ι x) (fun i => C.symm (![fderiv ℝ F x (actualSurfaceBasis 0),
    fderiv ℝ F x (actualSurfaceBasis 1)] i)) =
    B (ι x) ![D (actualSurfaceBasis 0),D (actualSurfaceBasis 1)]
  apply congrArg (fun w : Fin 2 → ActualS3Tangent (ι x) => B (ι x) w)
  funext i
  fin_cases i
  · change C.symm (fderiv ℝ F x (actualSurfaceBasis 0)) = D (actualSurfaceBasis 0)
    rw [show fderiv ℝ F x (actualSurfaceBasis 0) = C (D (actualSurfaceBasis 0)) from
      actual_s3_characteristic_surface_true_tangent_chart hi s hs (hChart hx) _,
      C.symm_apply_apply]
  · change C.symm (fderiv ℝ F x (actualSurfaceBasis 1)) = D (actualSurfaceBasis 1)
    rw [show fderiv ℝ F x (actualSurfaceBasis 1) = C (D (actualSurfaceBasis 1)) from
      actual_s3_characteristic_surface_true_tangent_chart hi s hs (hChart hx) _,
      C.symm_apply_apply]

theorem actual_s3_immersed_characteristic_singular_plane_and_two_form_nonzero
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ∀ p, α p (R p) = 1)
    {ι : ActualSurfaceCoord → S3} {x : ActualSurfaceCoord} (hι : MDifferentiableAt I₂ I₃ ι x)
    (s : ℝ) (hs : s^2 = 1) (hx : ι x ∈ (actualStereo s hs).source)
    (hI : Function.Injective (actualS3CharacteristicSurfaceDerivative ι x))
    (hSing : actualS3CharacteristicSurfaceCovector α ι s hs x = 0)
    (hRad : ∀ v : actualS3NativeContactPlane α (ι x),
      (∀ w : actualS3NativeContactPlane α (ι x),
        actualS3NativeRestrictedContactTwo α B (ι x) ![v,w] = 0) → v = 0) :
    LinearMap.range (actualS3CharacteristicSurfaceDerivative ι x).toLinearMap =
      actualS3NativeContactPlane α (ι x) ∧
    B (ι x) ![actualS3CharacteristicSurfaceDerivative ι x (actualSurfaceBasis 0),
      actualS3CharacteristicSurfaceDerivative ι x (actualSurfaceBasis 1)] ≠ 0 := by
  let p := ι x
  let D := actualS3CharacteristicSurfaceDerivative ι x
  let ξ := actualS3NativeContactPlane α p
  have hDv (v : ActualSurfaceCoord) : D v ∈ ξ := by
    have h := congrArg (fun L : ActualSurfaceCov => L v)
      (actual_s3_characteristic_surface_covector_is_literal_native_pullback α hι s hs hx)
    rw [hSing] at h
    exact h.symm
  let L : ActualSurfaceCoord →ₗ[ℝ] ξ := D.toLinearMap.codRestrict ξ hDv
  have hLi : Function.Injective L := fun _ _ h => hI (congrArg Subtype.val h)
  obtain ⟨j,hj⟩ := actual_s3_contact_pivots_cover_for_unit_field α R hR s hs ((actualStereo s hs) p)
  let E := actualS3NativeContactPivotBasis α s hs p hx j hj
  letI : FiniteDimensional ℝ ξ := Module.Finite.of_basis E
  have hFin : Module.finrank ℝ ActualSurfaceCoord = Module.finrank ℝ ξ := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2)),Module.finrank_eq_card_basis E]
  have hLs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFin).mp hLi
  refine ⟨?_,?_⟩
  · change LinearMap.range D.toLinearMap = ξ
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact hDv v
    · intro v hv
      obtain ⟨w,hw⟩ := hLs ⟨v,hv⟩
      exact ⟨w,congrArg Subtype.val hw⟩
  · intro hz
    let e₀ := actualSurfaceBasis 0
    let e₁ := actualSurfaceBasis 1
    let beta := actualS3NativeRestrictedContactTwo α B p
    let y := L e₀
    have hy : y ≠ 0 := fun hy₀ => actual_surface_basis_zero_ne (hLi (hy₀.trans L.map_zero.symm))
    have hvec : beta ![y,L e₁] = 0 := by
      rw [actual_s3_native_contact_restriction_on_true_slots]
      exact hz
    have hdiag : beta ![y,L e₀] = 0 :=
      beta.map_eq_zero_of_eq ![y,L e₀] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
    classical
    let T : ξ →ₗ[ℝ] ℝ := beta.toContinuousMultilinearMap.toMultilinearMap.toLinearMap ![y,y] (1 : Fin 2)
    have hT (w : ξ) : T w = beta ![y,w] := by
      change beta (Function.update ![y,y] 1 w) = _
      apply congrArg (fun q : Fin 2 → ξ => beta q)
      funext i
      fin_cases i
      · change Function.update ![y,y] (1 : Fin 2) w 0 = y
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rfl
      · change Function.update ![y,y] (1 : Fin 2) w 1 = w
        rw [Function.update_self]
    have hZ : T.comp L = 0 := by
      apply (Pi.basisFun ℝ (Fin 2)).ext
      intro i
      change T (L (actualSurfaceBasis i)) = 0
      rw [hT]
      fin_cases i
      · exact hdiag
      · exact hvec
    apply hy
    apply hRad y
    intro w
    obtain ⟨v,rfl⟩ := hLs w
    rw [← hT]
    exact congrArg (fun F : ActualSurfaceCoord →ₗ[ℝ] ℝ => F v) hZ

theorem actual_s3_original_characteristic_generator_zero_has_nonzero_trace
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVol : ∀ p, γ p ≠ 0) (hPos : ∀ p, 0 < α p (V p))
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : ActualSurfaceCoord} (hx : x ∈ U)
    (hImm : Function.Injective (actualS3CharacteristicSurfaceDerivative ι x))
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) :
    LinearMap.range (actualS3CharacteristicSurfaceDerivative ι x).toLinearMap =
      actualS3NativeContactPlane α (ι x) ∧
    actualSurfaceCharacteristicDivergence (actualS3CharacteristicSurfaceGenerator α ι s hs) x ≠ 0 := by
  let B := actualS3NativeVolumeContraction γ V
  let R := actualS3NativeNormalizedPositiveField α V
  have hi : MDifferentiableAt I₂ I₃ ι x :=
    (hι.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hSing := (actual_surface_characteristic_vector_eq_zero_iff
    (actualS3CharacteristicSurfaceCovector α ι s hs x)).mp hZero
  obtain ⟨_,hR1,hRB,_,hμ,_,_⟩ :=
    actual_s3_native_positive_primitive_gives_same_normalized_reeb_and_contact_volume α γ V
      hα hγ hV hEq hVol hPos
  have hRad := actual_s3_native_contact_restriction_has_trivial_left_radical α B R
    (ι x) (hμ (ι x)) (hR1 (ι x)) (hRB (ι x))
  obtain ⟨hPlane,hArea⟩ := actual_s3_immersed_characteristic_singular_plane_and_two_form_nonzero
    α B R hR1 hi s hs (hChart hx) hImm hSing hRad
  refine ⟨hPlane,?_⟩
  rwa [actual_s3_characteristic_surface_divergence_is_true_native_two_form α B hα hEq hU hι s hs hChart hx]

#print axioms actual_surface_characteristic_divergence_eq_covector_curl
#print axioms actual_surface_true_covector_pullback_fderiv
#print axioms actual_surface_covector_curl_is_pullback_of_true_exterior
#print axioms actual_s3_characteristic_surface_divergence_is_true_native_two_form
#print axioms actual_s3_immersed_characteristic_singular_plane_and_two_form_nonzero
#print axioms actual_s3_original_characteristic_generator_zero_has_nonzero_trace
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
