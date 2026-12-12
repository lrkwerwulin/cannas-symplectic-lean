import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Invert the actual native alternating tensor pointwise. This is
not a postulated vector field or a bundle smoothness assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpret an actual one-slot alternating continuous map as its
genuine continuous covector. -/
def nativeOneCovector (a : E [⋀^Fin 1]→L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm a

theorem nativeOneCovector_eval (a : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) :
    nativeOneCovector a v=a ![v] := by
  change a (fun _ => v)=a ![v]
  congr 1
  funext i
  fin_cases i
  rfl

/-- Actual native two-tensor contraction, linear in its first argument
with genuine continuous one-form values. -/
def nativePairContraction (ω : E [⋀^Fin 2]→L[ℝ] ℝ) : E →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun u := nativeOneCovector (ω.curryLeft u)
  map_add' u v := by
    apply ContinuousLinearMap.ext
    intro x
    simp [nativeOneCovector_eval]
  map_smul' a u := by
    apply ContinuousLinearMap.ext
    intro x
    simp [nativeOneCovector_eval]

theorem nativePairContraction_eval (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    nativePairContraction ω u v=ω ![u,v] := by
  change nativeOneCovector (ω.curryLeft u) v=_
  rw [nativeOneCovector_eval,ContinuousAlternatingMap.curryLeft_apply_apply]

theorem nativePairContraction_self (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (v : E) :
    nativePairContraction ω v v=0 := by
  rw [nativePairContraction_eval]
  exact ω.map_eq_zero_of_eq ![v,v] (i:=0) (j:=1) rfl (by decide)

theorem nativePairContraction_swap (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    nativePairContraction ω u v = -nativePairContraction ω v u := by
  let B := nativePairContraction ω
  have h := nativePairContraction_self ω (u+v)
  change B (u+v) (u+v)=0 at h
  have hu : B u u=0 := nativePairContraction_self ω u
  have hv : B v v=0 := nativePairContraction_self ω v
  simp only [map_add,add_apply,hu,hv,zero_add,add_zero] at h
  change B u v=-B v u
  linarith

/-- Actual finite-dimensional native nondegeneracy supplies a solution
to contraction against every genuine continuous covector. -/
theorem nativePairContraction_surjective [FiniteDimensional ℝ E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hω : ∀ u : E, (∀ v : E, ω ![u,v]=0) → u=0) :
    Surjective (nativePairContraction ω) := by
  let B := nativePairContraction ω
  let J : (E →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ E :=
    {toFun := ContinuousLinearMap.toLinearMap
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl}
  let C := J.comp B
  have hCJ : Injective C := by
    intro u v h
    have hd : C (u-v)=0 := by rw [map_sub,h,sub_self]
    have hu : u-v=0 := hω (u-v) fun x => by
      have he := congrArg (fun f : Module.Dual ℝ E => f x) hd
      change B (u-v) x=0 at he
      exact (nativePairContraction_eval ω (u-v) x).symm.trans he
    exact sub_eq_zero.mp hu
  have hdim : Module.finrank ℝ E=Module.finrank ℝ (Module.Dual ℝ E) :=
    (Subspace.dual_finrank_eq : Module.finrank ℝ (Module.Dual ℝ E)=Module.finrank ℝ E).symm
  have hCS : Surjective C := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=C) hdim).mp hCJ
  intro y
  obtain ⟨u,hu⟩ := hCS (J y)
  exact ⟨u,ContinuousLinearMap.ext (fun v => congrArg (fun f : Module.Dual ℝ E => f v) hu)⟩

#print axioms nativeOneCovector_eval
#print axioms nativePairContraction_eval
#print axioms nativePairContraction_swap
#print axioms nativePairContraction_surjective
end CannasHarness.Smooth.Ch30ActualCircleCoupling
