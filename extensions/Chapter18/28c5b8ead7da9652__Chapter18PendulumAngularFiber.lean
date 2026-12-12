import CannasHarness.CodexAIGCChapter18SimpleExamples
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumAngularFiber
open Ch26TorusTranslation
abbrev C := Ch18Simple.C
abbrev P := Ch18Simple.Pendulum
abbrev Q := Circle × ℝ
abbrev QM := C × ℝ
instance pendulumManifold : IsManifold 𝓘(ℝ,CotangentModel C) ∞ P :=
  Ch02Cotangent.cotangent_manifold
instance cylinderCharts : ChartedSpace QM Q := prodChartedSpace C Circle ℝ ℝ
instance cylinderManifold : IsManifold 𝓘(ℝ,QM) ∞ Q := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod Circle ℝ

def angularCovector (z : Circle) : C →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := C) (F := ℝ) (0 : Fin 1)).symm (angleForm z)

theorem angularCovector_eval (z : Circle) (v : C) :
    angularCovector z v = Form.eval₁ angleForm z v := by
  have h := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := C) (F := ℝ) (0 : Fin 1)).apply_symm_apply (angleForm z)
  exact congrArg (fun a : C [⋀^Fin 1]→L[ℝ] ℝ => a ![v]) h

def angularVelocity (z : Circle) : C :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) (fun t : ℝ => z * Circle.exp t) 0 (1 : ℝ)

theorem angularVelocity_exp (θ : ℝ) :
    angularVelocity (Circle.exp θ) =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) Circle.exp θ (1 : ℝ) := by
  unfold angularVelocity
  have heq : (fun t : ℝ => Circle.exp θ * Circle.exp t) =
      Circle.exp ∘ (fun t : ℝ => θ+t) := by
    funext t
    exact (Circle.exp_add θ t).symm
  rw [heq]
  have hE : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,C) Circle.exp (θ+0) :=
    (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
  have hAs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => θ+t) :=
    contMDiff_const.add contMDiff_id
  have hA : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => θ+t) 0 :=
    hAs.mdifferentiableAt (by simp)
  have hD : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => θ+t) 0 =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id (0 : ℝ)).const_add θ).fderiv
  have hD1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => θ+t) 0 (1 : ℝ) = (1 : ℝ) :=
    congrArg (fun A : ℝ →L[ℝ] ℝ => A (1 : ℝ)) hD
  calc
    _ = mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,C) Circle.exp (θ+0)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => θ+t) 0 (1 : ℝ)) :=
      mfderiv_comp_apply 0 hE hA (1 : ℝ)
    _ = _ := by rw [hD1,add_zero]

theorem angularCovector_velocity (z : Circle) :
    angularCovector z (angularVelocity z) = 1 := by
  obtain ⟨θ,rfl⟩ := Circle.exp_surjective z
  rw [angularVelocity_exp,angularCovector_eval]
  exact angleForm_exp_velocity θ

theorem angularCovector_surjective (z : Circle) :
    Function.Surjective (angularCovector z) := by
  intro r
  refine ⟨r • angularVelocity z,?_⟩
  rw [map_smul,angularCovector_velocity,smul_eq_mul,mul_one]

theorem angularCovector_injective (z : Circle) :
    Function.Injective (angularCovector z) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_euclideanSpace_fin,Module.finrank_self])).2 (angularCovector_surjective z)

theorem angularCovector_ne_zero (z : Circle) : angularCovector z ≠ 0 := by
  intro hz
  have h := angularCovector_velocity z
  rw [hz] at h
  norm_num at h

theorem covector_decomposition (z : Circle) (β : C →L[ℝ] ℝ) :
    β = β (angularVelocity z) • angularCovector z := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : angularCovector z v • angularVelocity z = v := by
    apply angularCovector_injective z
    rw [map_smul,angularCovector_velocity,smul_eq_mul,mul_one]
  change β v = β (angularVelocity z) * angularCovector z v
  calc
    β v = β (angularCovector z v • angularVelocity z) := congrArg β hv.symm
    _ = angularCovector z v * β (angularVelocity z) := by rw [map_smul]; rfl
    _ = β (angularVelocity z) * angularCovector z v := mul_comm _ _

def toCylinder (p : P) : Q := (p.proj,Ch18Simple.angularCovectorValue p)
def fromCylinder (q : Q) : P := ⟨q.1,q.2 • angularCovector q.1⟩

theorem toCylinder_fromCylinder (q : Q) : toCylinder (fromCylinder q) = q := by
  apply Prod.ext
  · rfl
  · change (q.2 • angularCovector q.1) (angularVelocity q.1) = q.2
    simp only [smul_apply,smul_eq_mul,angularCovector_velocity,mul_one]

theorem fromCylinder_toCylinder (p : P) : fromCylinder (toCylinder p) = p := by
  obtain ⟨z,β⟩ := p
  exact congrArg (fun η : CotangentFiber C Circle z => (⟨z,η⟩ : P))
    (covector_decomposition z β).symm

def angularCylinderEquiv : P ≃ Q where
  toFun := toCylinder
  invFun := fromCylinder
  left_inv := fromCylinder_toCylinder
  right_inv := toCylinder_fromCylinder

theorem original_energy_fromCylinder (mass length : ℝ) (q : Q) :
    Ch18Simple.pendulumEnergy mass length (fromCylinder q) =
      q.2^2/(2*mass*length^2) + mass*length*(1-(q.1:ℂ).re) := by
  have hv := congrArg Prod.snd (toCylinder_fromCylinder q)
  change Ch18Simple.angularCovectorValue (fromCylinder q) = q.2 at hv
  unfold Ch18Simple.pendulumEnergy
  rw [hv]
  rfl

#print axioms angularVelocity_exp
#print axioms angularCovector_velocity
#print axioms angularCovector_injective
#print axioms covector_decomposition
#print axioms toCylinder_fromCylinder
#print axioms fromCylinder_toCylinder
#print axioms angularCylinderEquiv
#print axioms original_energy_fromCylinder
end CannasHarness.Smooth.Ch18PendulumAngularFiber
