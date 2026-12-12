import CannasHarness.Chapter08RelativeSymplecticFrames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08RelativeFrameCovariance
open Ch13RawTwoFormPairing Ch09NormalNativeSolver Ch08RelativeSymplecticFrames
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local instance dualNorm : NormedAddCommGroup (StrongDual ℝ W) := inferInstance
local instance dualSpace : NormedSpace ℝ (StrongDual ℝ W) := inferInstance
local instance bidualNorm : NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ W)) := inferInstance
local instance bidualSpace : NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ W)) := inferInstance

def dualBack (d : W≃L[ℝ]W) : (StrongDual ℝ W)≃L[ℝ]StrongDual ℝ W :=
  d.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

def parameterChange (d : W≃L[ℝ]W) : (W×StrongDual ℝ W)≃L[ℝ](W×StrongDual ℝ W) :=
  d.prodCongr (dualBack d)

def frameB (e : V≃L[ℝ]V) (d : W≃L[ℝ]W) (B : StrongDual ℝ W→L[ℝ]V) :
    StrongDual ℝ W→L[ℝ]V :=
  e.symm.toContinuousLinearMap.comp (B.comp (dualBack d).toContinuousLinearMap)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem dualBack_apply (d : W≃L[ℝ]W) (ξ : StrongDual ℝ W) (u : W) :
    dualBack d ξ u=ξ (d.symm u) := rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem dualBack_comp (d : W≃L[ℝ]W) (η : StrongDual ℝ W) :
    dualBack d (η.comp d.toContinuousLinearMap)=η := by
  ext u
  change η (d (d.symm u))=η u
  rw [d.apply_symm_apply]

omit [FiniteDimensional ℝ V] in
/-- The canonical half-skew correction is NATURAL under simultaneous
actual tangent and ambient chart changes. Dual coordinate changes
are the genuine contravariant ones, not an arbitrary fibre choice. -/
theorem correction_covariance (e : V≃L[ℝ]V) (d : W≃L[ℝ]W) (w : TwoForm V)
    (B : StrongDual ℝ W→L[ℝ]V) (ξ : StrongDual ℝ W) :
    d (correction (w.compContinuousLinearMap e.toContinuousLinearMap) (frameB e d B) ξ)=
      correction w B (dualBack d ξ) := by
  apply (dualEvaluation (W := W)).injective
  apply ContinuousLinearMap.ext
  intro η
  simp only [dualEvaluation_apply]
  let η' := η.comp d.toContinuousLinearMap
  have h₀:=correction_eval (w.compContinuousLinearMap e.toContinuousLinearMap) (frameB e d B) ξ η'
  have h₁:=correction_eval w B (dualBack d ξ) η
  have hW : asBilinear (w.compContinuousLinearMap e.toContinuousLinearMap)
      (frameB e d B ξ) (frameB e d B η')=
      asBilinear w (B (dualBack d ξ)) (B η) := by
    rw [frame_twoForm]
    change asBilinear w (e (e.symm (B (dualBack d ξ)))) (e (e.symm (B (dualBack d η'))))=_
    rw [e.apply_symm_apply,e.apply_symm_apply,dualBack_comp]
  change η (d (correction (w.compContinuousLinearMap e.toContinuousLinearMap) (frameB e d B) ξ))=_
  exact h₀.trans ((congrArg (fun a : ℝ=>(1/2 : ℝ)*a) hW).trans h₁.symm)

omit [FiniteDimensional ℝ V] in
theorem corrected_covariance (e : V≃L[ℝ]V) (d : W≃L[ℝ]W)
    (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V) (ξ : StrongDual ℝ W) :
    e (corrected (frameA e d D) (w.compContinuousLinearMap e.toContinuousLinearMap) (frameB e d B) ξ)=
      corrected D w B (dualBack d ξ) := by
  change e (e.symm (B (dualBack d ξ))+
    e.symm (D (d (correction (w.compContinuousLinearMap e.toContinuousLinearMap) (frameB e d B) ξ))))=
    B (dualBack d ξ)+D (correction w B (dualBack d ξ))
  rw [map_add,e.apply_symm_apply,e.apply_symm_apply,correction_covariance]

omit [FiniteDimensional ℝ V] in
theorem frameMap_covariance (e : V≃L[ℝ]V) (d : W≃L[ℝ]W)
    (D : W→L[ℝ]V) (w : TwoForm V) (B : StrongDual ℝ W→L[ℝ]V) (z : W×StrongDual ℝ W) :
    e (frameMap (frameA e d D) (w.compContinuousLinearMap e.toContinuousLinearMap) (frameB e d B) z)=
      frameMap D w B (parameterChange d z) := by
  change e (frameA e d D z.1+
    corrected (frameA e d D) (w.compContinuousLinearMap e.toContinuousLinearMap) (frameB e d B) z.2)=
    D (d z.1)+corrected D w B (dualBack d z.2)
  rw [map_add,corrected_covariance]
  change e (e.symm (D (d z.1)))+_=_
  rw [e.apply_symm_apply]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The ACTUAL coordinate representative of the relative symplectic
linear equivalence is the smooth fixed-frame matrix B1 times B0 inverse.
No chart formula for the ambient relative operator is assumed. -/
theorem relative_matrix_covariance
    (A₀ A₁ : (W×StrongDual ℝ W)≃L[ℝ]V)
    (B₀ B₁ : (W×StrongDual ℝ W)→L[ℝ]V)
    (hB₀ : B₀.IsInvertible) (e : V≃L[ℝ]V)
    (C : (W×StrongDual ℝ W)≃L[ℝ](W×StrongDual ℝ W))
    (h₀ : ∀ z,e (B₀ z)=A₀ (C z)) (h₁ : ∀ z,e (B₁ z)=A₁ (C z)) :
    e.symm.toContinuousLinearMap.comp
      ((A₀.symm.trans A₁).toContinuousLinearMap.comp e.toContinuousLinearMap)=
      B₁.comp B₀.inverse := by
  apply ContinuousLinearMap.ext
  intro v
  let z := B₀.inverse v
  have hz : B₀ z=v := hB₀.self_apply_inverse v
  have hA : A₀.symm (e v)=C z := by
    rw [←hz,h₀,A₀.symm_apply_apply]
  change e.symm (A₁ (A₀.symm (e v)))=B₁ z
  rw [hA,←h₁,e.symm_apply_apply]

#print axioms dualBack_apply
#print axioms dualBack_comp
#print axioms correction_covariance
#print axioms corrected_covariance
#print axioms frameMap_covariance
#print axioms relative_matrix_covariance
end CannasHarness.Smooth.Ch08RelativeFrameCovariance
