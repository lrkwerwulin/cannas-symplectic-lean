import CannasHarness.Chapter22ActualSO3NativeFreeFlow

/-! A concrete test of the original §21.4 symplectic-action property
on the actual §22.4 cotangent bundle. The original kinetic flow,
tautological form and its literal negative exterior are unchanged;
only actual fixed-time derivatives and pullbacks are new. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section

open Function Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3NativeFreeFlowPullback
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeFreeFlow Chapter22ActualSO3NativeFreeKinetic
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
local notation "W" => Position × Cov
local notation "IW" => 𝓘(ℝ,W)

private def rieszCLM : Cov →L[ℝ] Position :=
  (({ toFun := rieszVector
      map_add' := by
        intro a b
        ext i
        rfl
      map_smul' := by
        intro c a
        ext i
        rfl } : Cov →ₗ[ℝ] Position)).toContinuousLinearMap

/-- The actual fixed-time derivative is a fiberwise native shear:
the cotangent fiber does not move and its variation changes the base. -/
def actualFreeShear (m t : ℝ) : W →L[ℝ] W :=
  let S := ContinuousLinearMap.snd ℝ Position Cov
  (ContinuousLinearMap.fst ℝ Position Cov + t • (m⁻¹ • rieszCLM.comp S)).prod S

theorem actualFreeShear_apply (m t : ℝ) (u : W) :
    actualFreeShear m t u = (u.1 + t • (m⁻¹ • rieszVector u.2),u.2) := rfl

private theorem shear_packDerivative (z : W) :
    mfderiv IW IT cotPack z = ContinuousLinearMap.id ℝ W := by
  have h := mfderivWithin_range_extChartAt_symm (I := IT) (x := cotPack z)
  rw [ModelWithCorners.range_eq_univ IT,mfderivWithin_univ,
    preferredNativeCotangentChart_inverse,cotangent_extChart_coordinates,cotCoords_pack] at h
  exact h

private theorem shear_coordsDerivative (q : NativeCotangent) :
    mfderiv IT IW cotCoords q = ContinuousLinearMap.id ℝ W := by
  have h : ((extChartAt IT q) : NativeCotangent → W) = cotCoords :=
    funext (cotangent_extChart_coordinates q)
  rw [← h]
  exact mfderiv_extChartAt_self

theorem actualFreeFlow_state_mfderiv (m t : ℝ) (q : NativeCotangent) :
    mfderiv IT IT (actualFreeFlow m t) q = actualFreeShear m t := by
  let S := actualFreeShear m t
  let C : NativeCotangent → W := S ∘ cotCoords
  have he : actualFreeFlow m t = cotPack ∘ C := by
    funext x
    change cotPack (x.proj + t • (m⁻¹ • rieszVector x.snd),x.snd) =
      cotPack (actualFreeShear m t (cotCoords x))
    rw [actualFreeShear_apply]
    rfl
  have hcoords : MDifferentiableAt IT IW cotCoords q :=
    (cotCoords_smooth q).mdifferentiableAt (by simp)
  have hlin : HasMFDerivAt IW IW (S : W → W) (cotCoords q) S :=
    S.hasFDerivAt.hasMFDerivAt
  have hC : MDifferentiableAt IT IW C q := hlin.mdifferentiableAt.comp q hcoords
  have hpack : MDifferentiableAt IW IT cotPack (C q) :=
    (cotPack_smooth (C q)).mdifferentiableAt (by simp)
  rw [he,mfderiv_comp q hpack hC,shear_packDerivative]
  change (ContinuousLinearMap.id ℝ W).comp (mfderiv IT IW ((S : W → W) ∘ cotCoords) q) = S
  rw [mfderiv_comp q hlin.mdifferentiableAt hcoords,hlin.mfderiv,shear_coordsDerivative]
  rw [ContinuousLinearMap.id_comp]
  exact ContinuousLinearMap.comp_id S

private theorem shear_dual_riesz (a b : Cov) : a (rieszVector b) = b (rieszVector a) := by
  calc
    a (rieszVector b) = rieszCovector (rieszVector a) (rieszVector b) :=
      (DFunLike.congr_fun (rieszCovector_vector a) (rieszVector b)).symm
    _ = rieszCovector (rieszVector b) (rieszVector a) :=
      real_inner_comm (rieszVector b) (rieszVector a)
    _ = b (rieszVector a) := DFunLike.congr_fun (rieszCovector_vector b) (rieszVector a)

/-- Exact pullback of the already-defined global original tautological
form. The sign is positive for α, not the sign of the canonical −dα. -/
theorem actualFreeFlow_tautological_pullback (m t : ℝ) (q : NativeCotangent) :
    let dK : TangentSpace IT q →L[ℝ] ℝ := mfderiv IT IR (actualFreeKinetic m) q
    (nativeTautological (actualFreeFlow m t q)).comp
        (mfderiv IT IT (actualFreeFlow m t) q) = nativeTautological q + t • dK := by
  let dK : TangentSpace IT q →L[ℝ] ℝ := mfderiv IT IR (actualFreeKinetic m) q
  change (nativeTautological (actualFreeFlow m t q)).comp
    (mfderiv IT IT (actualFreeFlow m t) q) = nativeTautological q + t • dK
  apply ContinuousLinearMap.ext
  intro v
  let u : W := v
  let p : Cov := q.snd
  have h0 : (mfderiv IT IT (actualFreeFlow m t) q u : W) = actualFreeShear m t u :=
    DFunLike.congr_fun (actualFreeFlow_state_mfderiv m t q) u
  have hi : nativeTautological (actualFreeFlow m t q)
      (actualFreeShear m t u) =
      p u.1 + t * u.2 (m⁻¹ • rieszVector p) := by
    rw [nativeTautological,cotProj_mfderiv,actualFreeShear_apply]
    change p (u.1 + t • (m⁻¹ • rieszVector u.2)) =
      p u.1 + t * u.2 (m⁻¹ • rieszVector p)
    simp only [map_add,map_smul,smul_eq_mul]
    rw [shear_dual_riesz p u.2]
  have hdK : dK u = u.2 (m⁻¹ • rieszVector p) := actualFreeKinetic_derivative m q u
  have hj : (nativeTautological q + t • dK) u = p u.1 + t * u.2 (m⁻¹ • rieszVector p) := by
    rw [_root_.add_apply,_root_.smul_apply,smul_eq_mul,hdK,
      nativeTautological,cotProj_mfderiv]
    rfl
  change nativeTautological (actualFreeFlow m t q)
    (mfderiv IT IT (actualFreeFlow m t) q u) = _
  exact (congrArg (fun y : W => (nativeTautological (actualFreeFlow m t q) y : ℝ)) h0).trans
    (hi.trans hj.symm)

private theorem shear_preserves_native_two (m t : ℝ) (p q : NativeCotangent) (u v : W) :
    nativeCanonicalTwo p ![actualFreeShear m t u,actualFreeShear m t v] =
      nativeCanonicalTwo q ![u,v] := by
  rw [nativeCanonicalTwo_eval,nativeCanonicalTwo_eval,actualFreeShear_apply,
    actualFreeShear_apply]
  change v.2 (u.1 + t • (m⁻¹ • rieszVector u.2)) -
    u.2 (v.1 + t • (m⁻¹ • rieszVector v.2)) = v.2 u.1 - u.2 v.1
  simp only [map_add,map_smul,smul_eq_mul,shear_dual_riesz v.2 u.2]
  ring

/-- Bundled pullback equality of the literal native canonical form,
using the actual state derivative of the actual free-flow map. -/
theorem actualFreeFlow_canonical_pullback (m t : ℝ) (q : NativeCotangent) :
    (nativeCanonicalTwo (actualFreeFlow m t q)).compContinuousLinearMap
      (mfderiv IT IT (actualFreeFlow m t) q) = nativeCanonicalTwo q := by
  apply ContinuousAlternatingMap.ext
  intro x
  let u : W := x 0
  let v : W := x 1
  have hx : x = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,hx]
  let D : W →L[ℝ] W := mfderiv IT IT (actualFreeFlow m t) q
  have hpair : D ∘ ![u,v] = ![D u,D v] := by
    funext i
    fin_cases i <;> rfl
  change nativeCanonicalTwo (actualFreeFlow m t q) (D ∘ ![u,v]) =
    nativeCanonicalTwo q ![u,v]
  rw [hpair]
  have hD : D = actualFreeShear m t := actualFreeFlow_state_mfderiv m t q
  have h0 := DFunLike.congr_fun hD u
  have h1 := DFunLike.congr_fun hD v
  exact (congrArg₂ (fun y z : W => nativeCanonicalTwo (actualFreeFlow m t q) ![y,z])
    h0 h1).trans (shear_preserves_native_two m t _ q u v)

#print axioms actualFreeFlow_state_mfderiv
#print axioms actualFreeFlow_tautological_pullback
#print axioms actualFreeFlow_canonical_pullback
end CannasHarness.Chapter22ActualSO3NativeFreeFlowPullback
