import CannasHarness.Chapter11ActualCoordinateHopfOrbits
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The single positive transverse intersection of the actual first
Hopf fiber with the explicit oriented disk spanning the second one.
The signed finite geometric count is literal. No linking-invariance
theorem or assertion about arbitrary pairs is used. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualHopfMeridian
open Ch11OriginalHopfPositive Ch11ActualS3Stereo
open Set Metric
open scoped BigOperators InnerProductSpace

def actualHopfMeridianCrossing : ActualUnitSphere := actualMeridianSurface 0

theorem actual_hopf_meridian_crossing_literal :
    actualHopfMeridianCrossing.1 = !₂[1,0,0,0] := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change actualMeridianAmbient 0 0 = 1
    rw [actual_meridian_ambient_height]
    norm_num [actualMeridianSq]
  · exact actual_meridian_ambient_second_coordinate_zero 0
  · change actualMeridianAmbient 0 2 = 0
    rw [(actual_meridian_ambient_transverse_coordinates 0).1]
    simp
  · change actualMeridianAmbient 0 3 = 0
    rw [(actual_meridian_ambient_transverse_coordinates 0).2]
    simp

def actualHopfMeridianIntersectionSet : Set ActualUnitSphere :=
  (actualMeridianSurface '' actualMeridianDisc) ∩ range (actualCoordinateHopfCurve false)

theorem actual_hopf_meridian_intersection_set_singleton :
    actualHopfMeridianIntersectionSet = {actualHopfMeridianCrossing} := by
  unfold actualHopfMeridianIntersectionSet
  rw [actual_meridian_disc_image_is_original_hemisphere,actual_coordinate_first_hopf_fiber_image]
  ext p
  constructor
  · rintro ⟨⟨h1,h0⟩,⟨h2,h3⟩⟩
    have hR : actualSquaredRadius p.1=1 := by
      rw [actual_radius_squared_is_real_euclidean,actual_unit_sphere_norm,one_pow]
    unfold actualSquaredRadius at hR
    rw [Fin.sum_univ_four,h1,h2,h3] at hR
    have hSq : (p.1 0)^2=1 := by nlinarith only [hR]
    have he : p.1 0=1 := (sq_eq_sq₀ h0 (zero_le_one' ℝ)).1
      (by simpa only [one_pow] using hSq)
    apply mem_singleton_iff.2
    apply Subtype.ext
    rw [actual_hopf_meridian_crossing_literal]
    apply PiLp.ext
    intro i
    fin_cases i
    · exact he
    · exact h1
    · exact h2
    · exact h3
  · rintro rfl
    change (actualHopfMeridianCrossing.1 1=0 ∧ 0≤actualHopfMeridianCrossing.1 0) ∧
      actualHopfMeridianCrossing.1 2=0 ∧ actualHopfMeridianCrossing.1 3=0
    rw [actual_hopf_meridian_crossing_literal]
    exact ⟨⟨rfl,by change (0:ℝ)≤1; norm_num⟩,rfl,rfl⟩

theorem actual_hopf_meridian_crossing_is_from_disc_interior :
    actualHopfMeridianCrossing ∈ actualMeridianSurface '' interior actualMeridianDisc :=
  ⟨0,actual_meridian_origin_interior,rfl⟩

theorem actual_hopf_meridian_sq_scale (t : ℝ) (v : MeridianPlane) :
    actualMeridianSq (t • v) = t^2 * actualMeridianSq v := by
  unfold actualMeridianSq
  change (t*v 0)^2+(t*v 1)^2=t^2*((v 0)^2+(v 1)^2)
  ring

theorem actual_hopf_meridian_center_true_derivative (v : MeridianPlane) :
    fderiv ℝ actualMeridianAmbient 0 v = !₂[0,0,2*v 0,2*v 1] := by
  let s := actualMeridianSq v
  have hLine : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt (x := (0:ℝ))
    have h' := h.hasDerivAt
    change HasDerivAt (fun t : ℝ => t • v) ((1:ℝ) • v) 0 at h'
    rw [one_smul] at h'
    exact h'
  have hSmooth : HasFDerivAt actualMeridianAmbient (fderiv ℝ actualMeridianAmbient 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact (actual_meridian_ambient_smooth.differentiable (by simp) (0:MeridianPlane)).hasFDerivAt
  have hAmb := hSmooth.comp_hasDerivAt (0:ℝ) hLine
  have hCoord (i : Fin 4) : HasDerivAt (fun t : ℝ => actualMeridianAmbient (t • v) i)
      (fderiv ℝ actualMeridianAmbient 0 v i) 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hAmb
    exact h
  have hQ : HasDerivAt (fun t : ℝ => t^2*s) 0 0 := by
    have hId : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
    have h := (hId.mul hId).mul_const s
    change HasDerivAt (fun t : ℝ => t*t*s) ((1*(0:ℝ)+0*1)*s) 0 at h
    simp only [mul_zero,zero_mul,add_zero,←pow_two] at h
    exact h
  have hD : HasDerivAt (fun t : ℝ => 1+t^2*s) 0 0 := hQ.const_add 1
  have hNum : HasDerivAt (fun t : ℝ => 1-t^2*s) 0 0 := by
    have h := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub hQ
    change HasDerivAt (fun t : ℝ => 1-t^2*s) ((0:ℝ)-0) 0 at h
    rw [sub_self] at h
    exact h
  have hHeight : HasDerivAt (fun t : ℝ => (1-t^2*s)/(1+t^2*s)) 0 0 := by
    simpa using hNum.fun_div hD (by norm_num)
  have hScale : HasDerivAt (fun t : ℝ => (2*t)/(1+t^2*s)) 2 0 := by
    have hT : HasDerivAt (fun t : ℝ => 2*t) 2 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul (2:ℝ)
    simpa using hT.fun_div hD (by norm_num)
  have hScalar0 : (fun t : ℝ => actualMeridianAmbient (t • v) 0) =
      fun t : ℝ => (1-t^2*s)/(1+t^2*s) := by
    funext t
    rw [actual_meridian_ambient_height,actual_hopf_meridian_sq_scale]
  have hScalar1 : (fun t : ℝ => actualMeridianAmbient (t • v) 1) = fun _ => (0:ℝ) :=
    funext fun t => actual_meridian_ambient_second_coordinate_zero (t • v)
  have hScalar2 : (fun t : ℝ => actualMeridianAmbient (t • v) 2) =
    fun t : ℝ => (2*t)/(1+t^2*s)*v 0 := by
    funext t
    rw [(actual_meridian_ambient_transverse_coordinates (t • v)).1,actual_hopf_meridian_sq_scale]
    change 2/(1+t^2*s)*(t*v 0) = _
    ring
  have hScalar3 : (fun t : ℝ => actualMeridianAmbient (t • v) 3) =
    fun t : ℝ => (2*t)/(1+t^2*s)*v 1 := by
    funext t
    rw [(actual_meridian_ambient_transverse_coordinates (t • v)).2,actual_hopf_meridian_sq_scale]
    change 2/(1+t^2*s)*(t*v 1) = _
    ring
  apply PiLp.ext
  intro i
  fin_cases i
  · change fderiv ℝ actualMeridianAmbient 0 v 0=0
    have h := hCoord 0
    rw [hScalar0] at h
    exact h.unique hHeight
  · change fderiv ℝ actualMeridianAmbient 0 v 1=0
    have h := hCoord 1
    rw [hScalar1] at h
    exact h.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  · change fderiv ℝ actualMeridianAmbient 0 v 2=2*v 0
    have h := hCoord 2
    rw [hScalar2] at h
    exact h.unique (hScale.mul_const (v 0))
  · change fderiv ℝ actualMeridianAmbient 0 v 3=2*v 1
    have h := hCoord 3
    rw [hScalar3] at h
    exact h.unique (hScale.mul_const (v 1))

theorem actual_hopf_meridian_crossing_true_reeb_velocity :
    originalHopfField actualHopfMeridianCrossing = !₂[0,2,0,0] := by
  unfold originalHopfField originalRotation
  rw [actual_hopf_meridian_crossing_literal]
  apply PiLp.ext
  intro i
  fin_cases i
  · change 2*(-(0:ℝ))=0
    norm_num
  · change (2:ℝ)*1=2
    norm_num
  · change 2*(-(0:ℝ))=0
    norm_num
  · change (2:ℝ)*0=0
    norm_num

theorem actual_hopf_meridian_crossing_genuine_tangent_split (w : Ambient) :
    IsActualSphereTangent actualHopfMeridianCrossing w ↔
    ∃ (v : MeridianPlane) (c : ℝ),
      w = fderiv ℝ actualMeridianAmbient 0 v + c • originalHopfField actualHopfMeridianCrossing := by
  have hi : ⟪actualHopfMeridianCrossing.1,w⟫_ℝ = w 0 := by
    rw [actual_hopf_meridian_crossing_literal,PiLp.inner_apply,Fin.sum_univ_four]
    simp only [Real.inner_apply]
    change (1:ℝ)*w 0+0*w 1+0*w 2+0*w 3=w 0
    ring
  rw [actual_sphere_tangent_iff_orthogonal,hi]
  constructor
  · intro hw
    refine ⟨![w 2/2,w 3/2],w 1/2,?_⟩
    rw [actual_hopf_meridian_center_true_derivative,actual_hopf_meridian_crossing_true_reeb_velocity]
    apply PiLp.ext
    intro i
    fin_cases i
    · change w 0=0+(w 1/2)*0
      linarith only [hw]
    · change w 1=0+(w 1/2)*2
      ring
    · change w 2=2*(w 2/2)+(w 1/2)*0
      ring
    · change w 3=2*(w 3/2)+(w 1/2)*0
      ring
  · rintro ⟨v,c,rfl⟩
    rw [actual_hopf_meridian_center_true_derivative,actual_hopf_meridian_crossing_true_reeb_velocity]
    change (0:ℝ)+c*0=0
    ring

def actualHopfMeridianCrossingFrame (p : ActualUnitSphere) : Matrix (Fin 4) (Fin 4) ℝ :=
  let u := actualMeridianRead (actualStereoAmbient (-1) p.1)
  fun i => ![p.1 i,fderiv ℝ actualMeridianAmbient u ![1,0] i,
    fderiv ℝ actualMeridianAmbient u ![0,1] i,originalHopfField p i]

theorem actual_hopf_meridian_crossing_signed_determinant :
    Matrix.det (actualHopfMeridianCrossingFrame actualHopfMeridianCrossing) = 8 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![1,0,0,0;0,0,0,2;0,2,0,0;0,0,2,0]
  have hu : actualMeridianRead (actualStereoAmbient (-1) actualHopfMeridianCrossing.1)=0 := by
    change actualMeridianRead (actualStereoAmbient (-1)
      (actualStereoFrom (-1) actualMeridianSouthSign (actualMeridianInsert 0)).1)=0
    rw [actual_stereo_to_from (-1) actualMeridianSouthSign,actual_meridian_read_left_inverse]
  have hX : fderiv ℝ actualMeridianAmbient 0 ![1,0] = !₂[0,0,2,0] := by
    rw [actual_hopf_meridian_center_true_derivative]
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · rfl
    · change (2:ℝ)*1=2
      norm_num
    · change (2:ℝ)*0=0
      norm_num
  have hY : fderiv ℝ actualMeridianAmbient 0 ![0,1] = !₂[0,0,0,2] := by
    rw [actual_hopf_meridian_center_true_derivative]
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · rfl
    · change (2:ℝ)*0=0
      norm_num
    · change (2:ℝ)*1=2
      norm_num
  have hF : actualHopfMeridianCrossingFrame actualHopfMeridianCrossing=A := by
    ext i j
    change ![actualHopfMeridianCrossing.1 i,
      fderiv ℝ actualMeridianAmbient (actualMeridianRead (actualStereoAmbient (-1)
        actualHopfMeridianCrossing.1)) ![1,0] i,
      fderiv ℝ actualMeridianAmbient (actualMeridianRead (actualStereoAmbient (-1)
        actualHopfMeridianCrossing.1)) ![0,1] i,originalHopfField actualHopfMeridianCrossing i] j = _
    rw [hu,hX,hY,actual_hopf_meridian_crossing_true_reeb_velocity,actual_hopf_meridian_crossing_literal]
    fin_cases i <;> fin_cases j <;> rfl
  have h0 : A 0 0=1 := rfl
  have h1 : A 0 1=0 := rfl
  have h2 : A 0 2=0 := rfl
  have h3 : A 0 3=0 := rfl
  have hM : A.submatrix Fin.succ (0 : Fin 4).succAbove = !![0,0,2;2,0,0;0,2,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hF,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [h0,h1,h2,h3,Fin.val_zero,pow_zero,mul_one,one_mul,mul_zero,zero_mul,add_zero,hM]
  rw [Matrix.det_fin_three]
  change (0:ℝ)*0*0-0*0*2-0*2*0+0*0*0+2*2*2-2*0*0=8
  norm_num

def actualHopfMeridianSign (p : ActualUnitSphere) : ℤ :=
  if 0 < Matrix.det (actualHopfMeridianCrossingFrame p) then 1
  else if Matrix.det (actualHopfMeridianCrossingFrame p) < 0 then -1 else 0

theorem actual_hopf_meridian_intersection_set_is_finite :
    actualHopfMeridianIntersectionSet.Finite := by
  rw [actual_hopf_meridian_intersection_set_singleton]
  exact finite_singleton _

def actualHopfMeridianSignedIntersectionCount : ℤ :=
  ∑ p ∈ actual_hopf_meridian_intersection_set_is_finite.toFinset, actualHopfMeridianSign p

theorem actual_hopf_meridian_signed_geometric_count_eq_one :
    actualHopfMeridianSignedIntersectionCount = 1 := by
  have hF : actual_hopf_meridian_intersection_set_is_finite.toFinset = {actualHopfMeridianCrossing} := by
    ext p
    rw [Set.Finite.mem_toFinset,actual_hopf_meridian_intersection_set_singleton]
    simp
  unfold actualHopfMeridianSignedIntersectionCount
  rw [hF,Finset.sum_singleton,actualHopfMeridianSign,actual_hopf_meridian_crossing_signed_determinant]
  norm_num

#print axioms actual_hopf_meridian_intersection_set_singleton
#print axioms actual_hopf_meridian_crossing_is_from_disc_interior
#print axioms actual_hopf_meridian_center_true_derivative
#print axioms actual_hopf_meridian_crossing_true_reeb_velocity
#print axioms actual_hopf_meridian_crossing_genuine_tangent_split
#print axioms actual_hopf_meridian_crossing_signed_determinant
#print axioms actual_hopf_meridian_signed_geometric_count_eq_one

end CannasHarness.Smooth.Ch11ActualHopfMeridian
