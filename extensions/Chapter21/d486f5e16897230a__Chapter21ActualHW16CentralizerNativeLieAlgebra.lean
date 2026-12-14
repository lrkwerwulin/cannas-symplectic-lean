import CannasHarness.Chapter21ActualHW16CentralizerInclusionTangent
import CannasHarness.Chapter26ActualUIntrinsicTangentBracket

/-! Under the genuine inclusion differential the native intrinsic bracket
of the original stabilizer is the printed AB−BA bracket on Kξ. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology IsManifold VectorField CannasHarness.Smooth.Ch26FullUnitary
  CannasHarness.Smooth.Ch26LieGroupProduct
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeStabilizer

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "S[" ξ "]" => (hw16HermitianStabilizer ξ : Type _)
local notation "K[" ξ "]" => (hw16HermitianStabilizerTangent ξ : Type _)
local notation "I[" ξ "]" => 𝓘(ℝ,K[ξ])
local notation "IU" => 𝓘(ℝ,URealSkew n)
local notation "IM" => 𝓘(ℝ,Mat)
local notation "𝔰[" ξ "]" => GroupLieAlgebra I[ξ] S[ξ]
local notation "𝔲" => GroupLieAlgebra IU G

attribute [local instance] actualStabilizerAtlas actualStabilizerManifold
  actualHermitianStabilizer_native_lieGroup actualUTranslatedNormalAtlas
  actualUTranslatedNormalManifold actualU_native_lieGroup actualURealSkew_complete

local instance stabilizerComplete (ξ : H) : CompleteSpace K[ξ] :=
  FiniteDimensional.complete ℝ K[ξ]

local instance stabilizerNativeThree (ξ : H) : LieGroup I[ξ] (minSmoothness ℝ 3) S[ξ] := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

local instance unitaryNativeThree : LieGroup IU (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

private def Xc (ξ : H) (v : 𝔰[ξ]) : K[ξ] → K[ξ] := groupUnitChartField I[ξ] v

private def derivativeMatrix (ξ : H) (v : K[ξ]) : Mat := (2:ℝ) • v.val

private theorem Xc_at_zero (ξ : H) (v : 𝔰[ξ]) : Xc ξ v 0 = (show K[ξ] from v) := by
  have hq : (extChartAt I[ξ] (1:S[ξ])).symm (0:K[ξ]) = (1:S[ξ]) := by
    rw [← stabilizerNativeUnitChart_one ξ]
    exact extChartAt_to_inv (I := I[ξ]) (x := (1:S[ξ]))
  have hbase : (show K[ξ] from mulInvariantVectorField v (1:S[ξ])) =
      (show K[ξ] from v) := by
    unfold mulInvariantVectorField
    have hone : (fun q : S[ξ] => (1:S[ξ])*q) = id := funext fun q => one_mul q
    rw [hone,mfderiv_id]
    rfl
  have h := mfderivWithin_extChartAt_symm_inverse_apply (I := I[ξ]) (x := (1:S[ξ]))
    (mulInvariantVectorField v (1:S[ξ]))
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ,stabilizerNativeUnitChart_one ξ] at h
  unfold Xc groupUnitChartField
  rw [mpullback_apply]
  change (mfderiv I[ξ] I[ξ] (extChartAt I[ξ] (1:S[ξ])).symm 0).inverse
    (show K[ξ] from mulInvariantVectorField v ((extChartAt I[ξ] (1:S[ξ])).symm 0)) = _
  rw [congrArg (fun q : S[ξ] => (show K[ξ] from mulInvariantVectorField v q)) hq]
  exact h.trans hbase

private theorem Xc_differentiable (ξ : H) (v : 𝔰[ξ]) : DifferentiableAt ℝ (Xc ξ v) 0 := by
  have h := groupUnitChartField_differentiable I[ξ] v
  rwa [stabilizerNativeUnitChart_one ξ] at h

private theorem stabilizerMatrix_pushes_leftInvariant (ξ : H) (A : S[ξ]) (v : 𝔰[ξ]) :
    mfderiv I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) A (mulInvariantVectorField v A) =
      stabilizerMatrix A * derivativeMatrix ξ (show K[ξ] from v) := by
  let J : S[ξ] → Mat := stabilizerMatrix
  let L : S[ξ] → S[ξ] := fun Q => A*Q
  let L' : Mat →L[ℝ] Mat := uAmbientLeftLinear (stabilizerMatrix A)
  have hJ (Q : S[ξ]) : MDifferentiableAt I[ξ] IM J Q :=
    (actualStabilizerMatrix_smooth ξ Q).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt I[ξ] I[ξ] L (1:S[ξ]) :=
    (contMDiff_mul_left (I := I[ξ]) (n := ∞) (a := A)).contMDiffAt.mdifferentiableAt (by simp)
  have hL' : MDifferentiableAt IM IM L' (J (1:S[ξ])) :=
    L'.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have he : J ∘ L = L' ∘ J := rfl
  calc
    _ = mfderiv I[ξ] IM (J ∘ L) (1:S[ξ]) v :=
      (mfderiv_comp_apply_of_eq (1:S[ξ]) (hJ A) hL (mul_one A) v).symm
    _ = mfderiv I[ξ] IM (L' ∘ J) (1:S[ξ]) v := by rw [he]
    _ = mfderiv IM IM L' (J (1:S[ξ])) (mfderiv I[ξ] IM J (1:S[ξ]) v) :=
      mfderiv_comp_apply _ hL' (hJ (1:S[ξ])) v
    _ = _ := by
      rw [show mfderiv IM IM L' (J (1:S[ξ])) = L' from uAmbientLeftLinear_mfderiv _ _,
        show mfderiv I[ξ] IM J 1 = _ from actualStabilizerMatrix_mfderiv_at_one ξ]
      rfl

private theorem Xc_ambient (ξ : H) (v : 𝔰[ξ]) (X : K[ξ])
    (hX : X ∈ (extChartAt I[ξ] (1:S[ξ])).target) :
    fderiv ℝ (stabilizerUnitMatrixRead ξ) X (Xc ξ v X) =
      stabilizerUnitMatrixRead ξ X * derivativeMatrix ξ (show K[ξ] from v) := by
  let c := extChartAt I[ξ] (1:S[ξ])
  let Q := c.symm X
  let J : S[ξ] → Mat := stabilizerMatrix
  have hu : range I[ξ] = Set.univ := ModelWithCorners.range_eq_univ I[ξ]
  have hCw := mdifferentiableWithinAt_extChartAt_symm hX
  rw [hu,mdifferentiableWithinAt_univ] at hCw
  have hC : MDifferentiableAt I[ξ] I[ξ] c.symm X := hCw
  have hi := isInvertible_mfderivWithin_extChartAt_symm hX
  rw [hu,mfderivWithin_univ] at hi
  have hInv : (mfderiv I[ξ] I[ξ] c.symm X) (Xc ξ v X) = mulInvariantVectorField v Q := by
    rw [Xc,groupUnitChartField,mpullback_apply]
    exact hi.self_apply_inverse _
  have hJ : MDifferentiableAt I[ξ] IM J Q :=
    (actualStabilizerMatrix_smooth ξ Q).mdifferentiableAt (by simp)
  calc
    _ = mfderiv I[ξ] IM (J ∘ c.symm) X (Xc ξ v X) := by rw [mfderiv_eq_fderiv]; rfl
    _ = mfderiv I[ξ] IM J Q ((mfderiv I[ξ] I[ξ] c.symm X) (Xc ξ v X)) :=
      mfderiv_comp_apply X hJ hC _
    _ = _ := by rw [hInv]; exact stabilizerMatrix_pushes_leftInvariant ξ Q v

private theorem stabilizerBracket_in_unit_chart (ξ : H) (v w : 𝔰[ξ]) :
    (show K[ξ] from (⁅v,w⁆ : 𝔰[ξ])) =
      VectorField.lieBracket ℝ (Xc ξ v) (Xc ξ w) (0:K[ξ]) := by
  have h := groupTangentBracket_chart_formula I[ξ] v w
  rwa [stabilizerNativeUnitChart_one ξ] at h

/-- The derivative sends the genuine bracket to matrix commutator at
all Hermitian ξ, with no simple-spectrum or genericity assumption. -/
theorem actualStabilizer_native_bracket_matrix (ξ : H) (v w : 𝔰[ξ]) :
    derivativeMatrix ξ (show K[ξ] from (⁅v,w⁆ : 𝔰[ξ])) =
      derivativeMatrix ξ (show K[ξ] from v) * derivativeMatrix ξ (show K[ξ] from w) -
      derivativeMatrix ξ (show K[ξ] from w) * derivativeMatrix ξ (show K[ξ] from v) := by
  let F := stabilizerUnitMatrixRead ξ
  let V := Xc ξ v
  let W := Xc ξ w
  let J := (2:ℝ) • (hw16HermitianStabilizerTangent ξ).subtypeL
  have hF : ContDiffAt ℝ ∞ F (0:K[ξ]) := by
    rw [show F = _ from stabilizerUnitMatrixRead_eq ξ]
    exact actualStabilizerCayley_inverse_smoothAt ξ 0
      ((actualStabilizerIdentityCayley_one ξ).2 ▸
        (actualStabilizerIdentityCayley ξ).map_source (actualStabilizerIdentityCayley_one ξ).1)
  have hF' : HasFDerivAt F J (0:K[ξ]) := stabilizerUnitMatrixRead_hasFDerivAt_zero ξ
  have hV := Xc_differentiable ξ v
  have hW := Xc_differentiable ξ w
  have hp (u : 𝔰[ξ]) :
      (fun x : K[ξ] => fderiv ℝ F x (Xc ξ u x)) =ᶠ[𝓝 (0:K[ξ])]
        (fun x : K[ξ] => F x * derivativeMatrix ξ (show K[ξ] from u)) := by
    have hmem : (extChartAt I[ξ] (1:S[ξ])).target ∈ 𝓝 (0:K[ξ]) := by
      rw [← stabilizerNativeUnitChart_one ξ]
      exact extChartAt_target_mem_nhds (1:S[ξ])
    filter_upwards [hmem] with x hx
    exact Xc_ambient ξ u x hx
  have hcalc := VectorField.fderiv_apply_lieBracket (V := V) (W := W) hF
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) hW hV
  have hQ (u : 𝔰[ξ]) :
      fderiv ℝ (fun x : K[ξ] => F x * derivativeMatrix ξ (show K[ξ] from u)) 0 =
        (uAmbientRightLinear (derivativeMatrix ξ (show K[ξ] from u))).comp J :=
    ((uAmbientRightLinear (derivativeMatrix ξ (show K[ξ] from u))).hasFDerivAt.comp (0:K[ξ]) hF').fderiv
  change fderiv ℝ F 0 (VectorField.lieBracket ℝ V W 0) =
    fderiv ℝ (fun x : K[ξ] => fderiv ℝ F x (Xc ξ w x)) 0 (V 0) -
      fderiv ℝ (fun x : K[ξ] => fderiv ℝ F x (Xc ξ v x)) 0 (W 0) at hcalc
  rw [hF'.fderiv,(hp v).fderiv_eq,(hp w).fderiv_eq,hQ v,hQ w,
    show V 0 = v from Xc_at_zero ξ v,show W 0 = w from Xc_at_zero ξ w] at hcalc
  rw [← stabilizerBracket_in_unit_chart ξ v w] at hcalc
  exact hcalc

/-- The actual tangent map into the already fixed native U(n) Lie
algebra, not into a substitute matrix group. -/
def actualStabilizerNativeLieAlgebraHom (ξ : H) : 𝔰[ξ] →ₗ⁅ℝ⁆ 𝔲 := by
  let d : 𝔰[ξ] →L[ℝ] 𝔲 := mfderiv I[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) (1:S[ξ])
  have hd (v : 𝔰[ξ]) :
      (show URealSkew n from d v).val = derivativeMatrix ξ (show K[ξ] from v) := by
    change ((mfderiv I[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1) v).val = _
    rw [actualStabilizerInclusion_mfderiv_at_one ξ]
    rfl
  refine { toLinearMap := d.toLinearMap, map_lie' := ?_ }
  intro v w
  apply Subtype.ext
  change (show URealSkew n from d (⁅v,w⁆ : 𝔰[ξ])).val =
      (show URealSkew n from (⁅d v,d w⁆ : 𝔲)).val
  rw [actualU_native_tangent_matches_commutator (d v) (d w)]
  simp only [hd]
  exact actualStabilizer_native_bracket_matrix ξ v w

private theorem stabilizerLieHom_matrix_inclusion (ξ : H) (v : 𝔰[ξ]) :
    (show URealSkew n from actualStabilizerNativeLieAlgebraHom ξ v).val =
      mfderiv I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1 v := by
  change ((mfderiv I[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1) v).val = _
  rw [actualStabilizerInclusion_mfderiv_at_one ξ,actualStabilizerMatrix_mfderiv_at_one ξ]
  rfl

/-- HW16(3), literal first clause in native tangent form. Its range is
the true skew-Hermitian centralizer of the same Hermitian matrix. -/
theorem homework16_3_native_stabilizer_lie_algebra (ξ : H) (X : Mat) :
    (∃ v : 𝔰[ξ], (show URealSkew n from actualStabilizerNativeLieAlgebraHom ξ v).val = X) ↔
      Xᴴ = -X ∧ X*ξ.val = ξ.val*X := by
  have hX : X ∈ hw16HermitianStabilizerTangent ξ ↔ Xᴴ = -X ∧ X*ξ.val = ξ.val*X := by
    rw [hw16Mem_stabilizer_tangent_iff ξ X,sub_eq_zero]
  constructor
  · rintro ⟨v,hv⟩
    apply hX.mp
    have hm : X ∈ LinearMap.range (mfderiv I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1).toLinearMap :=
      ⟨v,(stabilizerLieHom_matrix_inclusion ξ v).symm.trans hv⟩
    simpa only [actualStabilizerMatrix_mfderiv_range ξ] using hm
  · intro hv
    have hm : X ∈ LinearMap.range (mfderiv I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1).toLinearMap := by
      rw [actualStabilizerMatrix_mfderiv_range ξ]
      exact hX.mpr hv
    obtain ⟨v,hv⟩ := hm
    exact ⟨v,(stabilizerLieHom_matrix_inclusion ξ v).trans hv⟩

theorem actualStabilizerNativeLieAlgebraHom_injective (ξ : H) :
    Injective (actualStabilizerNativeLieAlgebraHom ξ) := by
  intro v w h
  have e := congrArg (fun U : 𝔲 => (show URealSkew n from U).val) h
  change (show URealSkew n from actualStabilizerNativeLieAlgebraHom ξ v).val =
    (show URealSkew n from actualStabilizerNativeLieAlgebraHom ξ w).val at e
  rw [stabilizerLieHom_matrix_inclusion ξ v,stabilizerLieHom_matrix_inclusion ξ w,
    actualStabilizerMatrix_mfderiv_at_one ξ] at e
  apply Subtype.ext
  exact (smul_right_injective Mat (by norm_num : (2:ℝ) ≠ 0)) e

/-- The explicit linear equivalence to the same literal Kξ, obtained
by corestricting the actual true matrix differential. The bracket
equation above shows its Lie compatibility. -/
def actualStabilizerCentralizerLinearEquiv (ξ : H) : 𝔰[ξ] ≃ₗ[ℝ] K[ξ] :=
  LinearEquiv.smulOfNeZero ℝ K[ξ] (2:ℝ) (by norm_num)

theorem actualStabilizerCentralizerLinearEquiv_derivative (ξ : H) (v : 𝔰[ξ]) :
    (actualStabilizerCentralizerLinearEquiv ξ v).val =
      mfderiv I[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1 v := by
  rw [actualStabilizerMatrix_mfderiv_at_one ξ]
  rfl

#print axioms actualStabilizer_native_bracket_matrix
#print axioms actualStabilizerNativeLieAlgebraHom
#print axioms homework16_3_native_stabilizer_lie_algebra
#print axioms actualStabilizerNativeLieAlgebraHom_injective
#print axioms actualStabilizerCentralizerLinearEquiv
#print axioms actualStabilizerCentralizerLinearEquiv_derivative

end CannasHarness.Smooth.Ch21HW16.NativeStabilizer
