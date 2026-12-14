import CannasHarness.Chapter24ActualSO3NativeFixedQuotientSmooth
import CannasHarness.Chapter24ActualSO3NativeShiftSectionDescent

/-! Cannas da Silva §24.4, printed p. 150. Pull back the actual signed
product restriction along the actual original fixed-level inclusion.
The coadjoint component is genuinely constant and its derivative vanishes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 135000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeFixedFormRestriction

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3SmoothKks
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftLevelAtlas Chapter24ActualSO3NativeShiftGlobalInclusion
  Chapter24ActualSO3NativeShiftOrbitKernel Chapter24ActualSO3NativeShiftFormInvariance
  Chapter24ActualSO3NativeFixedCoadjointLevel Chapter24ActualSO3NativeFixedLevelAtlas
  Chapter24ActualSO3NativeFixedSmoothInclusion Chapter24ActualSO3NativeFixedQuotientSmooth

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "IP" => (𝓘(ℝ,Position))
local notation "IC" => (ModelWithCorners.prod IP (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IL" => (𝓘(ℝ,ActualShiftLevelModel))

/-- The native differential of the original fixed level in the cotangent space. -/
def actualSO3NativeFixedCotangentInclusionDerivative (hx : x ≠ 0)
    (p : ActualSO3NativeFixedLevel x) : Position →L[ℝ] W :=
  letI := actualSO3NativeFixedLevelChartedSpace hx
  mfderiv IP IC (Subtype.val : ActualSO3NativeFixedLevel x → NativeCotangent) p

/-- The native differential of the actual earlier fixed-to-shifted inclusion. -/
def actualSO3NativeFixedLevelEmbedDerivative (A : NativeSO3CoadjointSpherePatch x hx)
    (p : ActualSO3NativeFixedLevel x) : Position →L[ℝ] ActualShiftLevelModel :=
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualShiftLevelChartedSpace A
  mfderiv IP IL (actualSO3NativeFixedLevelEmbed x) p

/-- Independent original-side form: the cotangent restriction, not a
definition by the shifted-level form. -/
def actualSO3NativeFixedLevelTensor (hx : x ≠ 0) (p : ActualSO3NativeFixedLevel x) :
    Position [⋀^Fin 2]→L[ℝ] ℝ :=
  (nativeCanonicalTwo p.val).compContinuousLinearMap
    (actualSO3NativeFixedCotangentInclusionDerivative hx p)

theorem actualSO3NativeFixedLevelEmbedDerivative_ambient
    (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualSO3NativeFixedLevel x) :
    (actualShiftLevelSubtypeDerivative A (actualSO3NativeFixedLevelEmbed x p)).comp
        (actualSO3NativeFixedLevelEmbedDerivative A p) =
      (actualSO3NativeFixedCotangentInclusionDerivative hx p).prod
        (0 : Position →L[ℝ] OrthogonalPlane x) := by
  letI := actualSO3NativeFixedLevelChartedSpace hx
  letI := actualShiftLevelChartedSpace A
  letI := actualCoadjointRotatedChartedSpace A
  let j := actualSO3NativeFixedLevelEmbed x
  let i : ActualShiftedZero x → ActualShiftSpace x := Subtype.val
  let v : ActualSO3NativeFixedLevel x → NativeCotangent := Subtype.val
  let b : ActualSO3NativeFixedLevel x → ActualAxialOrbit x := fun _ => actualOrbitBase x
  have hc := mfderiv_comp p
    ((actualShiftLevelSubtype_smooth A).mdifferentiable (by simp) (j p))
    ((actualSO3NativeFixedLevelEmbed_smooth A).mdifferentiable (by simp) p)
  change mfderiv IP IS (i ∘ j) p =
    (actualShiftLevelSubtypeDerivative A (j p)).comp (actualSO3NativeFixedLevelEmbedDerivative A p) at hc
  have hp := mfderiv_prodMk
    ((actualSO3NativeFixedSubtypeVal_smooth hx).mdifferentiable (by simp) p)
    ((mdifferentiableAt_const : MDifferentiableAt IP IO b p))
  change mfderiv IP IS (fun q => (v q,b q)) p =
    (actualSO3NativeFixedCotangentInclusionDerivative hx p).prod (mfderiv IP IO b p) at hp
  have hz : mfderiv IP IO b p = (0 : Position →L[ℝ] OrthogonalPlane x) := mfderiv_const
  have hf : i ∘ j = fun q => (v q,b q) := rfl
  rw [hf] at hc
  rw [hz] at hp
  exact hc.symm.trans hp

theorem actualSO3NativeFixedLevelEmbed_signed_eval
    (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualSO3NativeFixedLevel x)
    (u v : Position) :
    let d := actualSO3NativeFixedLevelEmbedDerivative A p
    actualShiftLevelNativeForm A (actualSO3NativeFixedLevelEmbed x p) ![d u,d v] =
      actualSO3NativeFixedLevelTensor hx p ![u,v] := by
  let d := actualSO3NativeFixedLevelEmbedDerivative A p
  let e := actualSO3NativeFixedLevelEmbed x p
  let D := actualShiftLevelSubtypeDerivative A e
  let L := actualSO3NativeFixedCotangentInclusionDerivative hx p
  have h (w : Position) : D (d w) = (L w,0) :=
    congrArg (fun T : Position →L[ℝ] ActualShiftTangent x => T w)
      (actualSO3NativeFixedLevelEmbedDerivative_ambient A p)
  change actualShiftLevelNativeForm A e ![d u,d v] =
    (nativeCanonicalTwo p.val).compContinuousLinearMap L ![u,v]
  rw [actualShiftLevelNativeForm_eval, h u, h v, actualNativeShiftForm_eval]
  have hz : actualNativeOrbitKks A e.val.2 ![(0 : OrthogonalPlane x),0] = 0 := by
    exact (actualNativeOrbitKks A e.val.2).map_eq_zero_of_eq _ (by rfl) Fin.zero_ne_one
  change nativeCanonicalTwo p.val ![L u,L v] -
    actualNativeOrbitKks A e.val.2 ![(0 : OrthogonalPlane x),0] =
      (nativeCanonicalTwo p.val).compContinuousLinearMap L ![u,v]
  calc
    _ = nativeCanonicalTwo p.val ![L u,L v] :=
      (congrArg (fun t : ℝ => nativeCanonicalTwo p.val ![L u,L v] - t) hz).trans (sub_zero _)
    _ = _ := (actualAlternatingTwo_pullback_eval (nativeCanonicalTwo p.val) L u v).symm

/-- Literal identity of truthfully pulled-back continuous alternating maps
on the two independently verified level atlases. -/
theorem actualSO3NativeFixedLevelEmbed_signed_pullback
    (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualSO3NativeFixedLevel x) :
    (actualShiftLevelNativeForm A (actualSO3NativeFixedLevelEmbed x p)).compContinuousLinearMap
      (actualSO3NativeFixedLevelEmbedDerivative A p) = actualSO3NativeFixedLevelTensor hx p := by
  apply ContinuousAlternatingMap.ext
  intro m
  have hm : ![m 0,m 1] = m := by
    funext i
    fin_cases i <;> rfl
  rw [← hm, actualAlternatingTwo_pullback_eval]
  exact actualSO3NativeFixedLevelEmbed_signed_eval A p (m 0) (m 1)

#print axioms actualSO3NativeFixedLevelEmbedDerivative_ambient
#print axioms actualSO3NativeFixedLevelEmbed_signed_eval
#print axioms actualSO3NativeFixedLevelEmbed_signed_pullback

end CannasHarness.Chapter24ActualSO3NativeFixedFormRestriction
