import CannasHarness.CodexAIGCChapter30NativeHigherWeightRadialTransgression

/-! The literal top angular form equals the signed constant times the
true outward determinant form on the actual unit sphere. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Metric Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

def spherePairDim (m : ℕ) : Fin (2*m+1) ≃ Fin (m*2+1) :=
  finCongr (by omega)

def sphereAmbientPairDim (m : ℕ) : Fin (2*(m+1)) ≃ Fin ((m*2+1)+1) :=
  finCongr (by omega)

theorem orderedPairBasis_reindex_sphere (m : ℕ) :
    (orderedPairBasis (m+1)).reindex (sphereAmbientPairDim m) = sphereAmbientBasis m := by
  let B := (EuclideanSpace.basisFun (Fin (m+1) × Fin 2) ℝ).toBasis
  let e : Fin (m+1) × Fin 2 ≃ Fin ((m+1)*2) := finProdFinEquiv
  let d : Fin ((m+1)*2) ≃ Fin ((m*2+1)+1) := finCongr (by omega)
  have h : (pairIndex (m+1)).trans (sphereAmbientPairDim m) = e.trans d := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rfl
  change (B.reindex (pairIndex (m+1))).reindex (sphereAmbientPairDim m) =
    (B.reindex e).reindex d
  ext i : 1
  simp only [Basis.reindex_apply]
  change B (((pairIndex (m+1)).trans (sphereAmbientPairDim m)).symm i) =
    B ((e.trans d).symm i)
  rw [h]

/-- The verified outward volume in the arity convention 2*m+1. -/
def sphereOutwardPairVolume (m : ℕ) : Form (SphereModel m) (Sphere m) (2*m+1) :=
  fun q => ContinuousAlternatingMap.compContinuousLinearMap
    ((wordTensor (m+1) (id : Fin (m+1) → Fin (m+1))).curryLeft q.val) (spherePush q)

theorem sphereOutwardPairVolume_same (q : Sphere m) (v : Fin (2*m+1) → SphereModel m) :
    (show NativeAlt (SphereModel m) (2*m+1) from sphereOutwardPairVolume m q) v =
      (show NativeAlt (SphereModel m) (m*2+1) from sphereOutwardVolume m q)
        (v ∘ (spherePairDim m).symm) := by
  rw [sphereOutwardVolume_eval_det]
  change wordTensor (m+1) (id : Fin (m+1) → Fin (m+1))
    (Fin.cons q.val (spherePush q ∘ v)) = _
  rw [wordTensor_id_apply_det,← orderedPairBasis_reindex_sphere,Basis.det_reindex]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : sphereAmbientPairDim m 0 = 0 := Fin.ext rfl
    rw [Function.comp_apply,h,Fin.cons_zero,Fin.cons_zero]
  · have h : sphereAmbientPairDim m j.succ = (spherePairDim m j).succ := Fin.ext rfl
    rw [Function.comp_apply,h,Fin.cons_succ,Fin.cons_succ]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem sphereOutwardPairVolume_smooth (m : ℕ) : (sphereOutwardPairVolume m).IsSmooth := by
  let V := (wordTensor (m+1) (id : Fin (m+1) → Fin (m+1))).curryLeft
  let R : Form (Model (m+1)) (Model (m+1)) (2*m+1) := fun z => V z
  have hR : R.IsSmooth := by
    intro p
    have h : Form.inChart R p = V := by
      funext y
      unfold Form.inChart Form.pullback
      rw [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
      change (V y).compContinuousLinearMap
        (mfderiv 𝓘(ℝ,Model (m+1)) 𝓘(ℝ,Model (m+1)) (id : Model (m+1) → Model (m+1)) y) = V y
      rw [mfderiv_id]
      rfl
    rw [h]
    exact V.contDiff.contDiffOn
  change (Form.pullback (E := SphereModel m) (sphereInclusion m) R).IsSmooth
  exact nativePullback_isSmooth R hR (sphereInclusion_smooth m)

/-- The actual primitive wedge in the ambient model is the outward
radial contraction of the true top power divided by 2(m+1). -/
theorem radial_sigma_wedge_eq_contraction (w : Fin (m+1) → ℤ) (z : Model (m+1)) :
    wedgeCovector (sigmaCovector w z) (curvaturePower w z m) =
      (2*((m+1 : ℕ):ℝ))⁻¹ • insertTensor z (curvaturePower w z (m+1)) := by
  let B := curvaturePower w z m
  have h := curvaturePower_insertion w z z m
  rw [curvature_radialCovector] at h
  change insertTensor z (curvaturePower w z (m+1)) =
    ((m+1:ℕ):ℝ) • wedgeCovector_leftLinear B ((2:ℝ) • sigmaCovector w z) at h
  rw [map_smul,smul_smul,mul_comm (((m+1:ℕ):ℝ))] at h
  have hn : (2*((m+1:ℕ):ℝ)) ≠ 0 := by positivity
  rw [h,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rfl

/-- Equality in the actual sphere form type, not merely equality of
expected integrals. It identifies the full higher-dimensional angular
wedge with the genuine outward volume and fixes the signed constant. -/
theorem sphereAngularTop_eq_outwardDensity (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) :
    sphereAngularTop w = boundaryWeightDensity w • sphereOutwardPairVolume m := by
  funext q
  rw [sphereAngularTop_pullback w hw]
  let z := q.val
  let B := curvaturePower w z m
  let D := spherePush q
  let T := wordTensor (m+1) (id : Fin (m+1) → Fin (m+1))
  have hσ : nativeOneCovector (sigmaField w z) = sigmaCovector w z := by
    ext v
    rw [nativeOneCovector_apply,sigmaField_apply]
    rfl
  change (wedgeCovector (nativeOneCovector (sigmaField w z)) B).compContinuousLinearMap D =
    boundaryWeightDensity w • (T.curryLeft z).compContinuousLinearMap D
  rw [hσ,radial_sigma_wedge_eq_contraction]
  have hTop : curvaturePower w z (m+1) =
      (2^(m+1)*(Nat.factorial (m+1):ℝ)/(∏ i, (w i : ℝ))) • T :=
    sigma_curvature_topPower w z
  have hIns : insertTensor z (curvaturePower w z (m+1)) =
      (2^(m+1)*(Nat.factorial (m+1):ℝ)/(∏ i, (w i : ℝ))) • insertTensor z T := by
    rw [hTop,map_smul]
  rw [hIns,smul_smul]
  have hcoeff : (2*((m+1:ℕ):ℝ))⁻¹ *
      (2^(m+1)*(Nat.factorial (m+1):ℝ)/(∏ i, (w i : ℝ))) = boundaryWeightDensity w := by
    unfold boundaryWeightDensity
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    have h : (m:ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hcoeff]
  ext v
  rfl

/-- A fixed genuine coordinate frame on the actual (2m+1)-dimensional
sphere tangent model. Numerator and outward denominator use this same frame. -/
def spherePairTangentBasis (m : ℕ) : Basis (Fin (2*m+1)) ℝ (SphereModel m) :=
  (EuclideanSpace.basisFun (Fin (m*2+1)) ℝ).toBasis.reindex (spherePairDim m).symm

theorem sphereOutwardPairVolume_frame_ne_zero (q : Sphere m) :
    (show NativeAlt (SphereModel m) (2*m+1) from sphereOutwardPairVolume m q)
      (spherePairTangentBasis m) ≠ 0 := by
  rw [sphereOutwardPairVolume_same]
  have he : (spherePairTangentBasis m : Fin (2*m+1) → SphereModel m) ∘
      (spherePairDim m).symm = (EuclideanSpace.basisFun (Fin (m*2+1)) ℝ).toBasis := by
    funext i
    change (spherePairTangentBasis m) ((spherePairDim m).symm i) = _
    rw [spherePairTangentBasis,Basis.reindex_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
  rw [he]
  exact sphereOutwardVolume_basis_ne_zero q _

theorem sphereCone_ratio_frame_independent (A : Form (SphereModel m) (Sphere m) (2*m+1))
    (q : Sphere m) (b : Basis (Fin (2*m+1)) ℝ (SphereModel m)) :
    let P : NativeAlt (SphereModel m) (2*m+1) := A q
    let V : NativeAlt (SphereModel m) (2*m+1) := sphereOutwardPairVolume m q
    P b / V b = P (spherePairTangentBasis m) / V (spherePairTangentBasis m) := by
  let P : NativeAlt (SphereModel m) (2*m+1) := A q
  let V : NativeAlt (SphereModel m) (2*m+1) := sphereOutwardPairVolume m q
  let b₀ := spherePairTangentBasis m
  change P b / V b = P b₀ / V b₀
  have hP := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b₀ P.toAlternatingMap) (b : Fin (2*m+1) → SphereModel m)
  have hV := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b₀ V.toAlternatingMap) (b : Fin (2*m+1) → SphereModel m)
  change P b = P b₀ * b₀.det b at hP
  change V b = V b₀ * b₀.det b at hV
  rw [hP,hV]
  exact mul_div_mul_right _ _ (b₀.isUnit_det b).ne_zero

/-- Actual oriented cone-Haar integral: divide the two genuine top
forms in the same real tangent frame, then integrate the scalar by the
Euclidean cone measure on the actual unit sphere. -/
def sphereConeIntegral (A : Form (SphereModel m) (Sphere m) (2*m+1)) : ℝ :=
  ∫ q : Sphere m,
    (show NativeAlt (SphereModel m) (2*m+1) from A q) (spherePairTangentBasis m) /
      (show NativeAlt (SphereModel m) (2*m+1) from sphereOutwardPairVolume m q) (spherePairTangentBasis m)
    ∂sphereArea m

/-- The actual angular wedge integral in the true oriented cone/Haar
normalization. No numerical local density is assumed. -/
theorem sphereAngularTop_coneIntegral (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) :
    sphereConeIntegral (sphereAngularTop w) = (2*Real.pi)^(m+1) / ∏ i, (w i : ℝ) := by
  rw [sphereAngularTop_eq_outwardDensity w hw]
  have h := sphereArea_integral_weightedConstant w
  unfold sphereConeIntegral
  rw [← h]
  apply integral_congr_ae
  filter_upwards with q
  let D := (show NativeAlt (SphereModel m) (2*m+1) from sphereOutwardPairVolume m q)
    (spherePairTangentBasis m)
  change boundaryWeightDensity w * D / D = boundaryWeightDensity w
  exact mul_div_cancel_right₀ _ (sphereOutwardPairVolume_frame_ne_zero q)

end CannasHarness.Smooth.NativeHigherWeight
