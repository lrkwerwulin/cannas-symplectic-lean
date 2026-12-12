import CannasHarness.Chapter21ActualHW16UnitaryOrbitLocalFactor
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! The native real degree-one trace potential on the whole matrix space and
its exact exterior derivative. No inversion or Maurer--Cartan theorem is
needed for the later restriction to actual unitary lifts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16MatrixFiniteDimensional_real

omit [DecidableEq ι] in
def hw16TracePrimitiveCoeff (ξ : H) : M →L[ℝ] ℝ :=
  -((hw16ActualTracePairing (Complex.I • (ξ : M))).toContinuousLinearMap)

omit [DecidableEq ι] in
theorem hw16TracePrimitiveCoeff_apply (ξ : H) (Z : M) :
    hw16TracePrimitiveCoeff ξ Z = -(Complex.I * Matrix.trace ((ξ:M)*Z)).re := by
  change -(Matrix.trace ((Complex.I • (ξ:M))*Z)).re = _
  rw [Matrix.smul_mul,Matrix.trace_smul]
  rfl

def hw16TracePrimitiveCovector (ξ : H) : M →L[ℝ] M →L[ℝ] ℝ :=
  ({ toFun := fun A => (hw16TracePrimitiveCoeff ξ).comp (ContinuousLinearMap.mul ℝ M (star A))
     map_add' := by
       intro A B
       apply ContinuousLinearMap.ext
       intro V
       change hw16TracePrimitiveCoeff ξ (star (A+B)*V) =
         hw16TracePrimitiveCoeff ξ (star A*V) + hw16TracePrimitiveCoeff ξ (star B*V)
       rw [star_add,Matrix.add_mul,map_add]
     map_smul' := by
       intro r A
       apply ContinuousLinearMap.ext
       intro V
       change hw16TracePrimitiveCoeff ξ (star (r • A)*V) = r • hw16TracePrimitiveCoeff ξ (star A*V)
       rw [star_smul,star_trivial,Matrix.smul_mul,map_smul] } : M →ₗ[ℝ] M →L[ℝ] ℝ).toContinuousLinearMap

def hw16AmbientTracePotential (ξ : H) : M →L[ℝ] (M [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := M) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (hw16TracePrimitiveCovector ξ)

theorem hw16AmbientTracePotential_apply (ξ : H) (A : M) (v : Fin 1 → M) :
    hw16AmbientTracePotential ξ A v = -(Complex.I * Matrix.trace ((ξ:M)*(star A * v 0))).re :=
  hw16TracePrimitiveCoeff_apply ξ (star A * v 0)

theorem hw16AmbientTracePotential_extDeriv (ξ : H) (A V W : M) :
    extDeriv (hw16AmbientTracePotential ξ) A ![V,W] =
      -(Complex.I * Matrix.trace ((ξ:M)*(star V*W - star W*V))).re := by
  rw [extDeriv,(hw16AmbientTracePotential ξ).fderiv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth (![V,W] : Fin 2 → M) (0 : Fin 1) = W := rfl
  have h1 : (1 : Fin 2).removeNth (![V,W] : Fin 2 → M) (0 : Fin 1) = V := rfl
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_smul,
    hw16AmbientTracePotential_apply,h0,h1,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [Matrix.mul_sub,Matrix.trace_sub,mul_sub,Complex.sub_re]
  abel

theorem hw16Real_minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def hw16TraceLiftPotential (ξ : H) (A : E → M) (x : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  (hw16AmbientTracePotential ξ (A x)).compContinuousLinearMap (fderiv ℝ A x)

theorem hw16TraceLiftPotential_apply (ξ : H) (A : E → M) (x : E) (v : Fin 1 → E) :
    hw16TraceLiftPotential ξ A x v =
      -(Complex.I * Matrix.trace ((ξ:M)*(star (A x) * fderiv ℝ A x (v 0)))).re :=
  hw16AmbientTracePotential_apply ξ (A x) (fun i => fderiv ℝ A x (v i))

theorem hw16TraceLiftPotential_smooth (ξ : H) {A : E → M} {S : Set E}
    (hS : IsOpen S) (hA : ContDiffOn ℝ ∞ A S) :
    ContDiffOn ℝ ∞ (hw16TraceLiftPotential ξ A) S := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have he : hw16TraceLiftPotential ξ A =
      fun x => L ((hw16TracePrimitiveCovector ξ (A x)).comp (fderiv ℝ A x)) := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [he]
  have h1 := (hw16TracePrimitiveCovector ξ).contDiff.comp_contDiffOn hA
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ A) S := hA.fderiv_of_isOpen hS (by simp)
  exact L.contDiff.comp_contDiffOn (h1.clm_comp h2)

theorem hw16TraceLiftPotential_d_smooth (ξ : H) {A : E → M} {S : Set E}
    (hS : IsOpen S) (hA : ContDiffOn ℝ ∞ A S) :
    ContDiffOn ℝ ∞ (extDeriv (hw16TraceLiftPotential ξ A)) S := by
  have h1 := hw16TraceLiftPotential_smooth ξ hS hA
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (hw16TraceLiftPotential ξ A)) S :=
    h1.fderiv_of_isOpen hS (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffOn h2

theorem hw16TraceLiftPotential_d_closed (ξ : H) {A : E → M} {S : Set E}
    (hS : IsOpen S) (hA : ContDiffOn ℝ ∞ A S) :
    ∀ x ∈ S, extDeriv (extDeriv (hw16TraceLiftPotential ξ A)) x = 0 := by
  intro x hx
  exact extDeriv_extDeriv_apply
    ((hw16TraceLiftPotential_smooth ξ hS hA).contDiffAt (hS.mem_nhds hx))
    hw16Real_minSmoothness_two_le_infty

theorem hw16TraceLiftPotential_d_apply (ξ : H) {A : E → M} {x : E}
    (hA : ContDiffAt ℝ ∞ A x) (v w : E) :
    extDeriv (hw16TraceLiftPotential ξ A) x ![v,w] =
      -(Complex.I * Matrix.trace ((ξ:M)*
        (star (fderiv ℝ A x v)* fderiv ℝ A x w -
          star (fderiv ℝ A x w)* fderiv ℝ A x v))).re := by
  have h := extDeriv_pullback (x := x) ((hw16AmbientTracePotential ξ).differentiableAt)
    hA hw16Real_minSmoothness_two_le_infty
  change extDeriv (hw16TraceLiftPotential ξ A) x =
    (extDeriv (hw16AmbientTracePotential ξ) (A x)).compContinuousLinearMap (fderiv ℝ A x) at h
  rw [h]
  have he : (fun i : Fin 2 => fderiv ℝ A x (![v,w] i)) =
      ![fderiv ℝ A x v, fderiv ℝ A x w] := by
    funext i
    fin_cases i <;> rfl
  change extDeriv (hw16AmbientTracePotential ξ) (A x)
    (fun i : Fin 2 => fderiv ℝ A x (![v,w] i)) = _
  rw [he,hw16AmbientTracePotential_extDeriv]

end Pullback

#print axioms hw16AmbientTracePotential_apply
#print axioms hw16AmbientTracePotential_extDeriv
#print axioms hw16TraceLiftPotential_smooth
#print axioms hw16TraceLiftPotential_d_smooth
#print axioms hw16TraceLiftPotential_d_closed
#print axioms hw16TraceLiftPotential_d_apply
end CannasHarness.Smooth.Ch21HW16
