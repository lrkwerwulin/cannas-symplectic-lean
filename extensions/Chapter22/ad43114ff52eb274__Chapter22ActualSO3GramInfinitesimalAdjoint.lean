import CannasHarness.Chapter22ActualSO3AxialRiesz

/-! Cannas da Silva §22.4: group-variable infinitesimal adjoint and
coadjoint on the exact installed Gram atlas. The first derivative
of conjugation in its acted-on variable is a verified dependency;
here it is differentiated in its group parameter at the identity.
No global LieGroup or moment-map instance is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3GramInfinitesimalAdjoint
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IG" => 𝓘(ℝ,Skew)
local notation "ID" => 𝓘(ℝ,NativeSkewDual)
local notation "EndM" => Mat →L[ℝ] Mat

private theorem gramExt_forward :
    (extChartAt IG (1 : SO3) : SO3 → Skew) = actualSO3IdentityGramChart := by
  rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp,actualSO3Gram_chartAt,
    translatedGramChart_at_one]

private theorem gramExt_inverse :
    ((extChartAt IG (1 : SO3)).symm : Skew → SO3) = actualSO3IdentityGramChart.symm := by
  rw [extChartAt_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id,actualSO3Gram_chartAt,
    translatedGramChart_at_one]

private theorem gram_hasMFDerivAt_from_identity_chart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : SO3 → E) (D : Skew →L[ℝ] E)
    (hF : ContinuousAt F (1 : SO3))
    (hD : HasFDerivAt (F ∘ actualSO3IdentityGramChart.symm) D (0 : Skew)) :
    HasMFDerivAt IG 𝓘(ℝ,E) F (1 : SO3) D := by
  refine ⟨hF,?_⟩
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ,gramExt_forward,
    actualSO3IdentityGramChart_at_one.2]
  have he : writtenInExtChartAt IG 𝓘(ℝ,E) (1 : SO3) F =
      F ∘ actualSO3IdentityGramChart.symm := by
    simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp,gramExt_inverse]
  rw [he]
  exact hD

private theorem inverse_val (g : SO3) : (g⁻¹).val = g.valᵀ := by
  change star g.val = g.valᵀ
  ext i j
  simp

/-- The ambient two-sided matrix action as a continuous linear
operator in the acted-on matrix, with the true transpose on the right. -/
private def matSandwich (M : Mat) : EndM :=
  ((ContinuousLinearMap.mul ℝ Mat).flip (transposeCLM M)).comp
    (ContinuousLinearMap.mul ℝ Mat M)

private theorem matSandwich_apply (M V : Mat) : matSandwich M V = (M*V)*Mᵀ := rfl

private theorem matSandwich_smooth : ContDiff ℝ ∞ matSandwich :=
  (((ContinuousLinearMap.mul ℝ Mat).flip).contDiff.comp transposeCLM.contDiff).clm_comp
    (ContinuousLinearMap.mul ℝ Mat).contDiff

private def matSandwichD (M : Mat) : Mat →L[ℝ] EndM :=
  (ContinuousLinearMap.compL ℝ Mat Mat Mat ((ContinuousLinearMap.mul ℝ Mat).flip
    (transposeCLM M))).comp (ContinuousLinearMap.mul ℝ Mat) +
  ((ContinuousLinearMap.compL ℝ Mat Mat Mat).flip (ContinuousLinearMap.mul ℝ Mat M)).comp
    (((ContinuousLinearMap.mul ℝ Mat).flip).comp transposeCLM)

private theorem matSandwich_hasFDerivAt (M : Mat) :
    HasFDerivAt matSandwich (matSandwichD M) M :=
  ((((ContinuousLinearMap.mul ℝ Mat).flip).hasFDerivAt
    (x := transposeCLM M)).comp M (transposeCLM.hasFDerivAt (x := M))).clm_comp
      ((ContinuousLinearMap.mul ℝ Mat).hasFDerivAt (x := M))

private theorem matSandwichD_one (U V : Mat) :
    matSandwichD (1 : Mat) U V = U*V + V*Uᵀ := by
  change (U*V)*(1 : Mat)ᵀ + ((1 : Mat)*V)*Uᵀ = _
  rw [transpose_one,mul_one,one_mul]

/-- Literal matrix commutator in the real skew tangent of the actual
Gram chart, not an independently chosen Lie-algebra model. -/
def actualGramCommutator (A B : Skew) : Skew :=
  ⟨A.val*B.val - B.val*A.val, by
    have ha := (skewModel_mem_iff A.val).mp A.property
    have hb := (skewModel_mem_iff B.val).mp B.property
    rw [skewModel_mem_iff,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,ha,hb]
    simp only [neg_mul_neg,neg_sub]⟩

theorem actualGramCommutator_val (A B : Skew) :
    (actualGramCommutator A B).val = A.val*B.val - B.val*A.val := rfl

private def adjointRead (B : Skew) : EndM →L[ℝ] Skew :=
  skewProjection.comp (ContinuousLinearMap.apply ℝ Mat B.val)

private theorem adjointRead_eq (g : SO3) (B : Skew) :
    adjointRead B (matSandwich g.val) = actualSO3Adjoint g B := by
  have h : matSandwich g.val B.val = (actualSO3Adjoint g B).val := by
    rw [matSandwich_apply,actualSO3Adjoint_matrix,inverse_val]
  apply Subtype.ext
  change skewProjectionAmbient (matSandwich g.val B.val) = _
  exact (congrArg skewProjectionAmbient h).trans
    (skewProjectionAmbient_fixes (actualSO3Adjoint g B).property)

/-- The derivative varies the group parameter of the actual adjoint,
whereas the previous verified adjoint varied the conjugation input. -/
def actualSO3AdjointParameterDeriv (B : Skew) : Skew →L[ℝ] Skew :=
  (adjointRead B).comp ((matSandwichD (1 : Mat)).comp skewModel.subtypeL)

theorem actualSO3AdjointParameter_hasMFDerivAt (B : Skew) :
    HasMFDerivAt IG IG (fun g : SO3 => actualSO3Adjoint g B) (1 : SO3)
      (actualSO3AdjointParameterDeriv B) := by
  let F : SO3 → Skew := fun g => actualSO3Adjoint g B
  let P : Skew → Mat := fun X => (actualSO3IdentityGramChart.symm X).val
  have he : F = (adjointRead B) ∘ matSandwich ∘ (Subtype.val : SO3 → Mat) :=
    funext fun g => (adjointRead_eq g B).symm
  have h0 : P (0 : Skew) = 1 := congrArg Subtype.val actualSO3IdentityGramChart_inverse_at_zero.2
  have hP : HasFDerivAt P skewModel.subtypeL (0 : Skew) :=
    actualSO3IdentityGramChart_inverse_hasFDerivAt_zero
  have hS : HasFDerivAt matSandwich (matSandwichD 1) (P 0) := by
    rw [h0]
    exact matSandwich_hasFDerivAt 1
  have hd := (adjointRead B).hasFDerivAt.comp (0 : Skew) (hS.comp (0 : Skew) hP)
  change HasMFDerivAt IG IG F (1 : SO3) (actualSO3AdjointParameterDeriv B)
  refine gram_hasMFDerivAt_from_identity_chart F _ ?_ ?_
  · rw [he]
    exact ((adjointRead B).continuous.comp (matSandwich_smooth.continuous.comp
      continuous_subtype_val)).continuousAt
  · rw [he]
    exact hd

theorem actualSO3AdjointParameterDeriv_apply (A B : Skew) :
    actualSO3AdjointParameterDeriv B A = actualGramCommutator A B := by
  apply Subtype.ext
  change skewProjectionAmbient (matSandwichD (1 : Mat) A.val B.val) = _
  rw [matSandwichD_one,(skewModel_mem_iff A.val).mp A.property,Matrix.mul_neg,← sub_eq_add_neg]
  exact skewProjectionAmbient_fixes (actualGramCommutator A B).property

theorem actualSO3AdjointParameter_mfderiv_bracket (A B : Skew) :
    mfderiv IG IG (fun g : SO3 => actualSO3Adjoint g B) (1 : SO3) A =
      actualGramCommutator A B := by
  rw [(actualSO3AdjointParameter_hasMFDerivAt B).mfderiv]
  exact actualSO3AdjointParameterDeriv_apply A B

private def coadjointRead (ξ : NativeSkewDual) : EndM →L[ℝ] NativeSkewDual :=
  (ContinuousLinearMap.compL ℝ Skew Mat ℝ (ξ.comp skewProjection)).comp
    ((ContinuousLinearMap.compL ℝ Skew Mat Mat).flip skewModel.subtypeL)

private theorem coadjointRead_eq (g : SO3) (ξ : NativeSkewDual) :
    coadjointRead ξ (matSandwich (transposeCLM g.val)) = actualSO3Coadjoint g ξ := by
  apply ContinuousLinearMap.ext
  intro B
  change ξ (adjointRead B (matSandwich (transposeCLM g.val))) =
    ξ (actualSO3Adjoint g⁻¹ B)
  have he : transposeCLM g.val = (g⁻¹).val := (inverse_val g).symm
  rw [he,adjointRead_eq g⁻¹ B]

/-- The derivative takes values in the actual normed continuous dual,
not merely a derivative of a family of unrelated scalar probes. -/
def actualSO3CoadjointParameterDeriv (ξ : NativeSkewDual) : Skew →L[ℝ] NativeSkewDual :=
  (coadjointRead ξ).comp ((matSandwichD (1 : Mat)).comp
    (transposeCLM.comp skewModel.subtypeL))

theorem actualSO3CoadjointParameter_hasMFDerivAt (ξ : NativeSkewDual) :
    HasMFDerivAt IG ID (fun g : SO3 => actualSO3Coadjoint g ξ) (1 : SO3)
      (actualSO3CoadjointParameterDeriv ξ) := by
  let F : SO3 → NativeSkewDual := fun g => actualSO3Coadjoint g ξ
  let P : Skew → Mat := fun X => transposeCLM (actualSO3IdentityGramChart.symm X).val
  have he : F = (coadjointRead ξ) ∘ (matSandwich ∘ transposeCLM) ∘
      (Subtype.val : SO3 → Mat) :=
    funext fun g => (coadjointRead_eq g ξ).symm
  have h0 : P (0 : Skew) = 1 := by
    change transposeCLM (actualSO3IdentityGramChart.symm (0 : Skew)).val = 1
    rw [actualSO3IdentityGramChart_inverse_at_zero.2]
    exact Matrix.transpose_one
  have hP : HasFDerivAt P (transposeCLM.comp skewModel.subtypeL) (0 : Skew) :=
    transposeCLM.hasFDerivAt.comp (0 : Skew) actualSO3IdentityGramChart_inverse_hasFDerivAt_zero
  have hS : HasFDerivAt matSandwich (matSandwichD 1) (P 0) := by
    rw [h0]
    exact matSandwich_hasFDerivAt 1
  have hRead : HasFDerivAt (coadjointRead ξ : EndM → NativeSkewDual) (coadjointRead ξ)
      (matSandwich (P 0)) :=
    ContinuousLinearMap.hasFDerivAt (E := EndM) (F := NativeSkewDual)
      (x := matSandwich (P 0)) (coadjointRead ξ)
  have hm : HasFDerivAt (matSandwich ∘ P)
      ((matSandwichD (1 : Mat)).comp (transposeCLM.comp skewModel.subtypeL)) (0 : Skew) :=
    hS.comp (0 : Skew) hP
  have hd : HasFDerivAt ((coadjointRead ξ) ∘ (matSandwich ∘ P))
      (actualSO3CoadjointParameterDeriv ξ) (0 : Skew) :=
    HasFDerivAt.comp (E := Skew) (F := EndM) (G := NativeSkewDual) (0 : Skew) hRead hm
  change HasMFDerivAt IG ID F (1 : SO3) (actualSO3CoadjointParameterDeriv ξ)
  refine gram_hasMFDerivAt_from_identity_chart F _ ?_ ?_
  · rw [he]
    exact ((coadjointRead ξ).continuous.comp ((matSandwich_smooth.continuous.comp
      transposeCLM.continuous).comp continuous_subtype_val)).continuousAt
  · rw [he]
    exact hd

theorem actualSO3CoadjointParameterDeriv_signed (ξ : NativeSkewDual) (A B : Skew) :
    actualSO3CoadjointParameterDeriv ξ A B = -ξ (actualGramCommutator A B) := by
  have hM : matSandwichD (1 : Mat) (transposeCLM A.val) B.val =
      -(actualGramCommutator A B).val := by
    rw [matSandwichD_one,transposeCLM_apply,Matrix.transpose_transpose,
      (skewModel_mem_iff A.val).mp A.property,actualGramCommutator_val]
    noncomm_ring
  have hS : skewProjection (matSandwichD (1 : Mat) (transposeCLM A.val) B.val) =
      -actualGramCommutator A B := by
    apply Subtype.ext
    change skewProjectionAmbient (matSandwichD (1 : Mat) (transposeCLM A.val) B.val) =
      (-actualGramCommutator A B).val
    rw [hM]
    exact skewProjectionAmbient_fixes (-actualGramCommutator A B).property
  change ξ (skewProjection (matSandwichD (1 : Mat) (transposeCLM A.val) B.val)) = _
  rw [hS,map_neg]

theorem actualSO3CoadjointParameter_mfderiv_signed (ξ : NativeSkewDual) (A B : Skew) :
    (let L : NativeSkewDual := mfderiv IG ID (fun g : SO3 => actualSO3Coadjoint g ξ) (1 : SO3) A
     L B) = -ξ (actualGramCommutator A B) := by
  let D : Skew →L[ℝ] NativeSkewDual := mfderiv IG ID
    (fun g : SO3 => actualSO3Coadjoint g ξ) (1 : SO3)
  change D A B = _
  have hD : D = actualSO3CoadjointParameterDeriv ξ :=
    (actualSO3CoadjointParameter_hasMFDerivAt ξ).mfderiv
  exact (congrArg (fun L : Skew →L[ℝ] NativeSkewDual => L A B) hD).trans
    (actualSO3CoadjointParameterDeriv_signed ξ A B)

#print axioms actualGramCommutator_val
#print axioms actualSO3AdjointParameter_hasMFDerivAt
#print axioms actualSO3AdjointParameter_mfderiv_bracket
#print axioms actualSO3CoadjointParameter_hasMFDerivAt
#print axioms actualSO3CoadjointParameter_mfderiv_signed
end CannasHarness.Chapter22ActualSO3GramInfinitesimalAdjoint
