import CannasHarness.Chapter24ActualSO3NativeShiftOrbitKernel
import CannasHarness.Chapter22ActualSO3CotangentSymplectic

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
Fixed rotations of the actual shifted zero level preserve the restriction
of the literal signed cotangent-minus-KKS product form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftFormInvariance

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3CotangentSymplectic Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3CoadjointOrbitAction Chapter24ActualSO3SmoothKks Chapter24ActualSO3NativeKksMoment
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeOrbitTopology Chapter24ActualSO3NativeShiftLevelAtlas
  Chapter24ActualSO3NativeShiftSmoothQuotient Chapter24ActualSO3NativeShiftGlobalInclusion
  Chapter24ActualSO3NativeShiftOrbitKernel

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))

/-- Evaluation of a genuine continuous-alternating-map pullback on two
explicit vectors. -/
theorem actualAlternatingTwo_pullback_eval
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] F) (v w : E) :
    a.compContinuousLinearMap L ![v,w] = a ![L v,L w] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg a
  funext i
  fin_cases i <;> rfl

private theorem actualNativeOrbit_fixed_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff IO IO ∞ (actualOrbitRotation x g : ActualAxialOrbit x → ActualAxialOrbit x) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualCoadjointRotated_isManifold A
  let F := actualOrbitRotation x g
  let incl : ActualAxialOrbit x → Position := Subtype.val
  intro p
  let r := actualOrbitRepresentative (F p)
  let L : Position →L[ℝ] OrthogonalPlane x :=
    (axialPlaneProjection x hx).comp ((rotationCLM r⁻¹).comp (rotationCLM g))
  have he : extChartAt IO (F p) ∘ F = L ∘ incl := by
    rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
    funext y
    exact rotatedNativeOrbitChart_apply A r (F y)
  have h := L.contDiff.contMDiff.comp (actualCoadjointRotated_inclusion_smooth A)
  apply contMDiffAt_iff_target.mpr
  exact ⟨F.continuous.continuousAt,by rw [he]; exact h.contMDiffAt⟩

/-- Fixed original rotation of the actual ambient signed product. -/
def actualNativeShiftFixedRotation (g : G) : ActualShiftSpace x → ActualShiftSpace x :=
  Prod.map (nativeCotangentRotation g) (actualOrbitRotation x g)

theorem actualNativeShiftFixedRotation_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff IS IS ∞ (actualNativeShiftFixedRotation (x := x) g) := by
  letI := actualCoadjointRotatedChartedSpace A
  exact (nativeCotangentRotation_smooth g).prodMap (actualNativeOrbit_fixed_smooth A g)

/-- Actual ambient signed product evaluation, transported by the true native
derivative of this fixed diagonal rotation. The negative orbit sign stays. -/
theorem actualNativeShiftForm_fixedRotation_eval
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) (z : ActualShiftSpace x)
    (v w : ActualShiftTangent x) :
    letI := actualCoadjointRotatedChartedSpace A
    let f := actualNativeShiftFixedRotation (x := x) g
    let d := mfderiv IS IS f z
    actualNativeShiftForm A (f z) ![d v,d w] = actualNativeShiftForm A z ![v,w] := by
  letI := actualCoadjointRotatedChartedSpace A
  let F := nativeCotangentRotation g
  let R := actualOrbitRotation x g
  let dF : W →L[ℝ] W := mfderiv IC IC F z.1
  let dR : OrthogonalPlane x →L[ℝ] OrthogonalPlane x := mfderiv IO IO R z.2
  let P := actualNativeShiftFixedRotation (x := x) g z
  let D : ActualShiftTangent x →L[ℝ] ActualShiftTangent x :=
    mfderiv IS IS (actualNativeShiftFixedRotation (x := x) g) z
  have hF : MDifferentiableAt IC IC F z.1 :=
    (nativeCotangentRotation_smooth g).mdifferentiableAt (by simp)
  have hR : MDifferentiableAt IO IO R z.2 :=
    (actualNativeOrbit_fixed_smooth A g).mdifferentiableAt (by simp)
  have hD : D = dF.prodMap dR := mfderiv_prodMap hF hR
  have hv : D v = (dF v.1,dR v.2) :=
    congrArg (fun L : ActualShiftTangent x →L[ℝ] ActualShiftTangent x => L v) hD
  have hw : D w = (dF w.1,dR w.2) :=
    congrArg (fun L : ActualShiftTangent x →L[ℝ] ActualShiftTangent x => L w) hD
  have hCot := nativeCanonicalTwo_rotation_pair g z.1 v.1 w.1
  have hK : (actualNativeOrbitKks A (R z.2)).compContinuousLinearMap dR =
      actualNativeOrbitKks A z.2 := actualNativeOrbitKks_preserved A g z.2
  have hK' : actualNativeOrbitKks A (R z.2) ![dR v.2,dR w.2] =
      actualNativeOrbitKks A z.2 ![v.2,w.2] := by
    have hE := congrArg (fun t : OrthogonalPlane x [⋀^Fin 2]→L[ℝ] ℝ => t ![v.2,w.2]) hK
    change ((actualNativeOrbitKks A (R z.2)).compContinuousLinearMap dR) ![v.2,w.2] =
      actualNativeOrbitKks A z.2 ![v.2,w.2] at hE
    exact (actualAlternatingTwo_pullback_eval (actualNativeOrbitKks A (R z.2))
      dR v.2 w.2).symm.trans hE
  change actualNativeShiftForm A P ![D v,D w] = actualNativeShiftForm A z ![v,w]
  rw [hv,hw]
  exact (actualNativeShiftForm_eval A P _ _).trans
    ((congrArg₂ (· - ·) hCot hK').trans (actualNativeShiftForm_eval A z v w).symm)

/-- The same fixed rotation restricted to the literal original zero subtype. -/
def actualShiftLevelFixedRotation (g : G) : ActualShiftedZero x → ActualShiftedZero x :=
  fun z => actualShiftLevelJointAction (g,z)

theorem actualShiftLevelFixedRotation_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    letI := actualShiftLevelChartedSpace A
    ContMDiff IL IL ∞ (actualShiftLevelFixedRotation (x := x) g) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  have hI : ContMDiff IL IS ∞ (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) :=
    actualShiftLevelSubtype_smooth A
  have hA : ContMDiff IL IS ∞
      (actualNativeShiftFixedRotation (x := x) g ∘ Subtype.val) :=
    (actualNativeShiftFixedRotation_smooth A g).comp hI
  exact actualShiftLevel_contMDiff_of_subtype A IL (actualShiftLevelFixedRotation (x := x) g) hA

def actualShiftLevelFixedRotationDerivative
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) (z : ActualShiftedZero x) :
    ActualShiftLevelModel →L[ℝ] ActualShiftLevelModel :=
  letI := actualShiftLevelChartedSpace A
  mfderiv IL IL (actualShiftLevelFixedRotation (x := x) g) z

theorem actualShiftLevelFixedRotationDerivative_included
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) (z : ActualShiftedZero x) :
    letI := actualCoadjointRotatedChartedSpace A
    let f := actualShiftLevelFixedRotation (x := x) g
    let F := actualNativeShiftFixedRotation (x := x) g
    (actualShiftLevelSubtypeDerivative A (f z)).comp (actualShiftLevelFixedRotationDerivative A g z) =
      (mfderiv IS IS F z.val).comp (actualShiftLevelSubtypeDerivative A z) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftLevelChartedSpace A
  let f := actualShiftLevelFixedRotation (x := x) g
  let F := actualNativeShiftFixedRotation (x := x) g
  let i : ActualShiftedZero x → ActualShiftSpace x := Subtype.val
  have hf : MDifferentiableAt IL IL f z :=
    (actualShiftLevelFixedRotation_smooth A g).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt IS IS F (i z) :=
    (actualNativeShiftFixedRotation_smooth A g).mdifferentiableAt (by simp)
  have hi : MDifferentiable IL IS i :=
    (actualShiftLevelSubtype_smooth A).mdifferentiable (by simp)
  have h₁ := mfderiv_comp (I := IL) (I' := IL) (I'' := IS) (f := f) (g := i)
    z (hi (f z)) hf
  have h₂ := mfderiv_comp (I := IL) (I' := IS) (I'' := IS) (f := i) (g := F)
    z hF (hi z)
  have hE : i ∘ f = F ∘ i := rfl
  rw [hE] at h₁
  exact h₁.symm.trans h₂

theorem actualShiftLevelProjection_fixedRotation (g : G) :
    actualShiftQuotientProjection x ∘ actualShiftLevelFixedRotation (x := x) g =
      actualShiftQuotientProjection x := by
  letI := actualShiftedZeroMulAction x
  funext z
  apply Quotient.sound
  change ∃ h : G, h • z = g • z
  exact ⟨g,rfl⟩

/-- True native invariance on the original regular level, not just an
equivariant assertion about the ambient pointwise tangent quotient. -/
theorem actualShiftLevelNativeForm_fixedRotation_eval
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) (z : ActualShiftedZero x)
    (v w : ActualShiftLevelModel) :
    let Z := actualShiftLevelFixedRotation (x := x) g z
    let T := actualShiftLevelFixedRotationDerivative A g z
    actualShiftLevelNativeForm A Z ![T v,T w] = actualShiftLevelNativeForm A z ![v,w] := by
  letI := actualCoadjointRotatedChartedSpace A
  let f := actualShiftLevelFixedRotation (x := x) g
  let d := actualShiftLevelFixedRotationDerivative A g z
  let D := mfderiv IS IS (actualNativeShiftFixedRotation (x := x) g) z.val
  have he := actualShiftLevelFixedRotationDerivative_included A g z
  have hV : actualShiftLevelSubtypeDerivative A (f z) (d v) =
      D (actualShiftLevelSubtypeDerivative A z v) :=
    congrArg (fun L : ActualShiftLevelModel →L[ℝ] ActualShiftTangent x => L v) he
  have hW : actualShiftLevelSubtypeDerivative A (f z) (d w) =
      D (actualShiftLevelSubtypeDerivative A z w) :=
    congrArg (fun L : ActualShiftLevelModel →L[ℝ] ActualShiftTangent x => L w) he
  change actualShiftLevelNativeForm A (f z) ![d v,d w] = _
  rw [actualShiftLevelNativeForm_eval,actualShiftLevelNativeForm_eval,hV,hW]
  exact actualNativeShiftForm_fixedRotation_eval A g z.val
    (actualShiftLevelSubtypeDerivative A z v) (actualShiftLevelSubtypeDerivative A z w)

#print axioms actualNativeShiftForm_fixedRotation_eval
#print axioms actualShiftLevelFixedRotation_smooth
#print axioms actualShiftLevelFixedRotationDerivative_included
#print axioms actualShiftLevelProjection_fixedRotation
#print axioms actualShiftLevelNativeForm_fixedRotation_eval

end CannasHarness.Chapter24ActualSO3NativeShiftFormInvariance
