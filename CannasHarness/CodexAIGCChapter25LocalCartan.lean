import CannasHarness.CodexAIGCChapter25IntegratedCurvatureVariation

/-! Cannas §25.2 PDF165:b005 and §25.4 PDF167:b002–004:
the Lie-valued one-form pullback derivative in Euclidean coordinates. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Topology
open Set Function Filter
namespace CannasHarness.Smooth.Ch25Curvature

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def localFlowVelocity (h : ℝ × E → E) (x : E) : E :=
  fderiv ℝ h (0,x) (1,0)

/-- Interchange of the mixed derivatives of the actual smooth family. -/
theorem localFlow_spatialDerivative_hasDerivAt (h : ℝ × E → E) (x v : E)
    (hh : ContDiffAt ℝ ∞ h (0,x)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ h (t,x) (0,v))
      (fderiv ℝ (localFlowVelocity h) x v) 0 := by
  let y : ℝ × E := (0,x)
  let U : ℝ × E →L[ℝ] (ℝ × E →L[ℝ] E) := fderiv ℝ (fderiv ℝ h) y
  let p : ℝ → ℝ × E := fun t => (t,x)
  let q : E → ℝ × E := fun z => (0,z)
  have hF : HasFDerivAt (fderiv ℝ h) U y :=
    ((hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hp : HasDerivAt p ((1,0) : ℝ × E) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ x)
  have hq : HasFDerivAt q (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
  let evv : ((ℝ × E) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((0,v) : ℝ × E)
  let evt : ((ℝ × E) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × E)
  have hf₁ : HasDerivAt (fun t : ℝ => fderiv ℝ h (t,x)) (U (1,0)) 0 :=
    hF.comp_hasDerivAt 0 hp
  have h₁ : HasDerivAt (fun t : ℝ => fderiv ℝ h (t,x) (0,v)) (U (1,0) (0,v)) 0 :=
    evv.hasFDerivAt.comp_hasDerivAt 0 hf₁
  have hf₂ : HasFDerivAt (fun z : E => fderiv ℝ h (0,z))
      (U.comp (ContinuousLinearMap.inr ℝ ℝ E)) x := hF.comp x hq
  have h₂ : HasFDerivAt (localFlowVelocity h)
      (evt.comp (U.comp (ContinuousLinearMap.inr ℝ ℝ E))) x :=
    evt.hasFDerivAt.comp x hf₂
  have hsym := (hh.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq (1,0) (0,v)
  have hz : fderiv ℝ (localFlowVelocity h) x v = U (0,v) (1,0) :=
    DFunLike.congr_fun h₂.fderiv v
  rw [hz, ← hsym]
  exact h₁

/-- The evaluated local pullback derivative, with the exterior derivative
form of Cartan's formula expressed separately below. -/
theorem localFlow_pullbackOneForm_hasDerivAt
    (h : ℝ × E → E) (x v : E) (hh : ContDiffAt ℝ ∞ h (0,x))
    (h0 : (fun z => h (0,z)) =ᶠ[𝓝 x] id)
    (A : E → E →L[ℝ] D) (hA : DifferentiableAt ℝ A x) :
    HasDerivAt (fun t : ℝ => A (h (t,x)) (fderiv ℝ h (t,x) (0,v)))
      (fderiv ℝ A x (localFlowVelocity h x) v +
        A x (fderiv ℝ (localFlowVelocity h) x v)) 0 := by
  have hx : h (0,x) = x := h0.eq_of_nhds
  have hp : HasDerivAt (fun t : ℝ => (t,x)) ((1,0) : ℝ × E) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ x)
  have hh' : HasDerivAt (fun t : ℝ => h (t,x)) (localFlowVelocity h x) 0 :=
    (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hhA : HasDerivAt (fun t : ℝ => A (h (t,x)))
      (fderiv ℝ A x (localFlowVelocity h x)) 0 := by
    have hAx : HasFDerivAt A (fderiv ℝ A x) (h (0,x)) := by rw [hx]; exact hA.hasFDerivAt
    exact hAx.comp_hasDerivAt 0 hh'
  have hslice : HasFDerivAt (fun z => h (0,z))
      ((fderiv ℝ h (0,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    (hh.differentiableAt (by simp)).hasFDerivAt.comp x (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
  have hd0 : fderiv ℝ h (0,x) (0,v) = v := by
    have hF := (hslice.congr_of_eventuallyEq h0.symm).unique (hasFDerivAt_id x)
    exact DFunLike.congr_fun hF v
  have hprod := hhA.clm_apply (localFlow_spatialDerivative_hasDerivAt h x v hh)
  convert hprod using 1
  simp [hx,hd0]

/-- Exterior derivative of a genuine Lie-valued coordinate one-form
evaluated on two vectors. -/
theorem extDeriv_lieOneForm_eval (A : E → E →L[ℝ] D) (x u v : E)
    (hA : DifferentiableAt ℝ A x) :
    extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1) (A y))
      x ![u,v] = fderiv ℝ A x u v - fderiv ℝ A x v u := by
  let Q : (E →L[ℝ] D) →L[ℝ] E [⋀^Fin 1]→L[ℝ] D :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := D)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hQ : DifferentiableAt ℝ (fun y => Q (A y)) x :=
    Q.differentiableAt.comp x hA
  change extDeriv (fun y => Q (A y)) x ![u,v] = _
  rw [extDeriv_apply hQ, Fin.sum_univ_two]
  have hu : Fin.removeNth (1 : Fin 2) (![u,v] : Fin 2 → E) = ![u] := by
    funext i
    fin_cases i
    rfl
  have hv : Fin.removeNth (0 : Fin 2) (![u,v] : Fin 2 → E) = ![v] := by
    funext i
    fin_cases i
    rfl
  rw [hu,hv]
  let ev (w : E) : (E →L[ℝ] D) →L[ℝ] D := ContinuousLinearMap.apply ℝ D w
  have he (w z : E) : fderiv ℝ (fun y => A y w) x z = fderiv ℝ A x z w :=
    DFunLike.congr_fun ((ev w).hasFDerivAt.comp x hA.hasFDerivAt).fderiv z
  change (-1 : ℤ) ^ 0 • fderiv ℝ (fun y => A y v) x u +
    (-1 : ℤ) ^ 1 • fderiv ℝ (fun y => A y u) x v = _
  rw [he,he]
  simp [sub_eq_add_neg]

/-- The actual evaluated Cartan identity for an arbitrary smooth
coordinate family through identity. No group flow law is needed. -/
theorem localFlow_pullbackOneForm_Cartan_hasDerivAt
    (h : ℝ × E → E) (x v : E) (hh : ContDiffAt ℝ ∞ h (0,x))
    (h0 : (fun z => h (0,z)) =ᶠ[𝓝 x] id)
    (A : E → E →L[ℝ] D) (hA : DifferentiableAt ℝ A x) :
    HasDerivAt (fun t : ℝ => A (h (t,x)) (fderiv ℝ h (t,x) (0,v)))
      (extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1) (A y))
          x ![localFlowVelocity h x,v] +
        fderiv ℝ (fun z => A z (localFlowVelocity h z)) x v) 0 := by
  have hX : DifferentiableAt ℝ (localFlowVelocity h) x := by
    let ev : ((ℝ × E) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × E)
    have hs : DifferentiableAt ℝ (fun z : E => fderiv ℝ h (0,z)) x :=
      ((hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp x
        (ContinuousLinearMap.inr ℝ ℝ E).differentiableAt
    exact ev.differentiableAt.comp x hs
  have hC := fderiv_clm_apply hA hX
  have he := DFunLike.congr_fun hC v
  change fderiv ℝ (fun z => A z (localFlowVelocity h z)) x v =
    A x (fderiv ℝ (localFlowVelocity h) x v) + fderiv ℝ A x v (localFlowVelocity h x) at he
  rw [extDeriv_lieOneForm_eval A x _ _ hA, he]
  have hr := localFlow_pullbackOneForm_hasDerivAt h x v hh h0 A hA
  convert hr using 1
  abel

#print axioms extDeriv_lieOneForm_eval
#print axioms localFlow_pullbackOneForm_Cartan_hasDerivAt
#print axioms localFlow_spatialDerivative_hasDerivAt
#print axioms localFlow_pullbackOneForm_hasDerivAt
end CannasHarness.Smooth.Ch25Curvature
