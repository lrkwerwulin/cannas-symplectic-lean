import CannasHarness.Chapter22ActualSO3CotangentExterior

/-! Cannas da Silva §22.4 b009. Each original rotation preserves
the same accepted native negative tautological exterior, via the
actual derivative of the native cotangent diffeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Function Matrix
open scoped Matrix ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3CotangentSymplectic

open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior

local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

/-- The actual covector/position blocks for the original simultaneous
rotation. The fiber block uses the inverse base derivative. -/
def cotangentRotationTangentBlock (g : SO3) : W →L[ℝ] W :=
  ((rotationCLM g).comp (ContinuousLinearMap.fst ℝ Position Cov)).prod
    (((ContinuousLinearMap.compL ℝ Position Position ℝ).flip (rotationCLM g⁻¹)).comp
      (ContinuousLinearMap.snd ℝ Position Cov))

theorem cotangentRotationTangentBlock_apply (g : SO3) (v : W) :
    cotangentRotationTangentBlock g v = (rotationCLM g v.1,v.2.comp (rotationCLM g⁻¹)) := rfl

private theorem actualRotation_coordinates (g : SO3) (q : NativeCotangent) :
    nativeCotangentRotation g q = cotPack (cotangentRotationTangentBlock g (cotCoords q)) :=
  nativeCotangentRotation_coordinates g q

/-- Its real manifold derivative is this precise block at every actual
fiber point, using the accepted genuine chart and inverse-chart equations. -/
theorem actualCotangentRotation_hasMFDerivAt (g : SO3) (q : NativeCotangent) :
    HasMFDerivAt IT IT (nativeCotangentRotation g) q (cotangentRotationTangentBlock g) := by
  refine ⟨(nativeCotangentRotation_smooth g).continuous.continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ,cotangent_extChart_coordinates]
  have h : writtenInExtChartAt IT IT q (nativeCotangentRotation g) =
      (cotangentRotationTangentBlock g : W → W) := by
    funext z
    simp only [writtenInExtChartAt,Function.comp_apply,preferredNativeCotangentChart_inverse,
      cotangent_extChart_coordinates,actualRotation_coordinates,cotCoords_pack]
  rw [h]
  exact (cotangentRotationTangentBlock g).hasFDerivAt

theorem actualCotangentRotation_mfderiv (g : SO3) (q : NativeCotangent) :
    mfderiv IT IT (nativeCotangentRotation g) q = cotangentRotationTangentBlock g :=
  (actualCotangentRotation_hasMFDerivAt g q).mfderiv

private theorem inverseBaseRotation_apply (g : SO3) (x : Position) :
    rotationCLM g⁻¹ (rotationCLM g x) = x := (rotationDiffeomorph g).left_inv x

/-- Exact two-form equality on literal tangent vectors and the
very same native negative exterior, not a separate standard form. -/
theorem nativeCanonicalTwo_rotation_pair (g : SO3) (q : NativeCotangent) (u v : W) :
    nativeCanonicalTwo (nativeCotangentRotation g q)
      ![(mfderiv IT IT (nativeCotangentRotation g) q) u,
        (mfderiv IT IT (nativeCotangentRotation g) q) v] =
    nativeCanonicalTwo q ![u,v] := by
  rw [actualCotangentRotation_mfderiv,nativeCanonicalTwo_eval,nativeCanonicalTwo_eval]
  change v.2 (rotationCLM g⁻¹ (rotationCLM g u.1)) -
      u.2 (rotationCLM g⁻¹ (rotationCLM g v.1)) = v.2 u.1-u.2 v.1
  rw [inverseBaseRotation_apply,inverseBaseRotation_apply]

/-- Actual alternating-map pullback along the true mfderiv, including
the dependent tangent carrier. -/
def nativeCanonicalTwo_rotationPullback (g : SO3) (q : NativeCotangent) :
    TangentSpace IT q [⋀^Fin 2]→L[ℝ] ℝ :=
  (nativeCanonicalTwo (nativeCotangentRotation g q)).compContinuousLinearMap
    (mfderiv IT IT (nativeCotangentRotation g) q)

theorem nativeCanonicalTwo_rotation_preserved (g : SO3) (q : NativeCotangent) :
    nativeCanonicalTwo_rotationPullback g q = nativeCanonicalTwo q := by
  apply ContinuousAlternatingMap.ext
  intro V
  have hv : ![V 0,V 1] = V := by
    funext i
    fin_cases i <;> rfl
  have ht : (fun i : Fin 2 ↦ mfderiv IT IT (nativeCotangentRotation g) q (V i)) =
      ![mfderiv IT IT (nativeCotangentRotation g) q (V 0),
        mfderiv IT IT (nativeCotangentRotation g) q (V 1)] := by
    funext i
    fin_cases i <;> rfl
  change nativeCanonicalTwo (nativeCotangentRotation g q)
    (fun i : Fin 2 ↦ mfderiv IT IT (nativeCotangentRotation g) q (V i)) = _
  rw [ht,nativeCanonicalTwo_rotation_pair,hv]

#print axioms cotangentRotationTangentBlock_apply
#print axioms actualCotangentRotation_hasMFDerivAt
#print axioms actualCotangentRotation_mfderiv
#print axioms nativeCanonicalTwo_rotation_pair
#print axioms nativeCanonicalTwo_rotation_preserved
end CannasHarness.Chapter22ActualSO3CotangentSymplectic
