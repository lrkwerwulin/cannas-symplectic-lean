import CannasHarness.Chapter24ActualHW18SphericalCotangentMomentum

/-! Actual cotangent lifts, not a supplied action. The derivative of the
inverse rotation on the sphere is exactly the linear map precomposed
with the cotangent vector. The lifted action preserves the literal J. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Bundle Function
namespace CannasHarness.Smooth.Ch24HW18

local instance liftSphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)

def sphereTurnDerivative (g : Circle) (q : Sphere) : Model →L[ℝ] Model :=
  mfderiv I I (sphereTurn g) q

theorem sphereTurnDerivative_one (q : Sphere) :
    sphereTurnDerivative 1 q = ContinuousLinearMap.id ℝ Model := by
  unfold sphereTurnDerivative
  have h : sphereTurn 1 = id := funext sphereTurn_one
  rw [h,mfderiv_id]
  rfl

theorem sphereTurnDerivative_mul (g h : Circle) (q : Sphere) :
    sphereTurnDerivative (g*h) q =
      (sphereTurnDerivative g (sphereTurn h q)).comp (sphereTurnDerivative h q) := by
  have h₁ : MDifferentiableAt I I (sphereTurn g) (sphereTurn h q) :=
    (sphereTurn_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt I I (sphereTurn h) q :=
    (sphereTurn_smooth h).contMDiffAt.mdifferentiableAt (by simp)
  have he : sphereTurn (g*h) = sphereTurn g ∘ sphereTurn h :=
    funext (sphereTurn_mul g h)
  unfold sphereTurnDerivative
  rw [he,mfderiv_comp q h₁ h₂]

theorem sphereTurn_inv_apply (g : Circle) (q : Sphere) :
    sphereTurn g⁻¹ (sphereTurn g q) = q := by
  rw [← sphereTurn_mul,inv_mul_cancel,sphereTurn_one]

theorem sphereTurnDerivative_axial (g : Circle) (q : Sphere) :
    sphereTurnDerivative g q (nativeAxialVelocity q) = nativeAxialVelocity (sphereTurn g q) := by
  have he : sphereTurn g ∘ sphereRealOrbit q = sphereRealOrbit (sphereTurn g q) := by
    funext t
    change sphereTurn g (sphereTurn (Circle.exp t) q) = sphereTurn (Circle.exp t) (sphereTurn g q)
    rw [← sphereTurn_mul,← sphereTurn_mul,mul_comm]
  have hG : MDifferentiableAt I I (sphereTurn g) q :=
    (sphereTurn_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hR : MDifferentiableAt JR I (sphereRealOrbit q) (0 : ℝ) :=
    (sphereRealOrbit_smooth q).contMDiffAt.mdifferentiableAt (by simp)
  let V : ℝ →L[ℝ] Model := mfderiv JR I (sphereRealOrbit q) 0
  have hh : (show ℝ →L[ℝ] Model from mfderiv JR I (sphereRealOrbit (sphereTurn g q)) 0) =
      (sphereTurnDerivative g (sphereRealOrbit q 0)).comp V := by
    have h := mfderiv_comp_of_eq hG hR (sphereRealOrbit_zero q)
    rw [he] at h
    exact h
  have hD := congrArg (sphereTurnDerivative g) (sphereRealOrbit_zero q)
  rw [hD] at hh
  exact (congrArg (fun A : ℝ →L[ℝ] Model => A 1) hh).symm

def cotangentTurn (g : Circle) (p : Phase) : Phase :=
  Bundle.TotalSpace.mk' DualModel (sphereTurn g p.proj)
    (p.snd.comp (sphereTurnDerivative g⁻¹ (sphereTurn g p.proj)))

@[simp] theorem cotangentTurn_proj (g : Circle) (p : Phase) :
    (cotangentTurn g p).proj = sphereTurn g p.proj := rfl

@[simp] theorem cotangentTurn_one (p : Phase) : cotangentTurn 1 p = p := by
  refine Bundle.TotalSpace.ext (sphereTurn_one p.proj) ?_
  have h :
      p.snd.comp (sphereTurnDerivative (1 : Circle)⁻¹ (sphereTurn 1 p.proj)) = p.snd := by
    rw [inv_one,sphereTurnDerivative_one,ContinuousLinearMap.comp_id]
  exact heq_of_eq h

theorem cotangentTurn_mul (g h : Circle) (p : Phase) :
    cotangentTurn (g*h) p = cotangentTurn g (cotangentTurn h p) := by
  refine Bundle.TotalSpace.ext (sphereTurn_mul g h p.proj) ?_
  let q := p.proj
  let α : DualModel := p.snd
  have hbase : sphereTurn g⁻¹ (sphereTurn g (sphereTurn h q)) = sphereTurn h q :=
    sphereTurn_inv_apply g (sphereTurn h q)
  have hh : α.comp (sphereTurnDerivative (g*h)⁻¹ (sphereTurn (g*h) q)) =
      (α.comp (sphereTurnDerivative h⁻¹ (sphereTurn h q))).comp
        (sphereTurnDerivative g⁻¹ (sphereTurn g (sphereTurn h q))) := by
    rw [mul_inv_rev,sphereTurn_mul g h q,sphereTurnDerivative_mul,hbase,ContinuousLinearMap.comp_assoc]
  exact heq_of_eq hh

abbrev actualCotangentCircleAction : MulAction Circle Phase where
  smul := cotangentTurn
  one_smul := cotangentTurn_one
  mul_smul := cotangentTurn_mul

theorem nativeAngularMomentum_turn (g : Circle) (p : Phase) :
    nativeAngularMomentum (cotangentTurn g p) = nativeAngularMomentum p := by
  change p.snd (sphereTurnDerivative g⁻¹ (sphereTurn g p.proj)
    (nativeAxialVelocity (sphereTurn g p.proj))) = p.snd (nativeAxialVelocity p.proj)
  rw [sphereTurnDerivative_axial,sphereTurn_inv_apply]

theorem nativeAxialVelocity_eq_zero_on_axis (q : Sphere) (hq : horizontal q = 0) :
    nativeAxialVelocity q = 0 := by
  have he : sphereRealOrbit q = fun _ : ℝ => q :=
    funext fun _ => sphereTurn_fixes_axial q hq _
  rw [nativeAxialVelocity,he,mfderiv_const]
  rfl

theorem nativeAngularMomentum_eq_zero_on_axis (p : Phase) (hp : horizontal p.proj = 0) :
    nativeAngularMomentum p = 0 := by
  rw [nativeAngularMomentum,nativeAxialVelocity_eq_zero_on_axis p.proj hp,p.snd.map_zero]

abbrev MomentumLevel (j : ℝ) := {p : Phase // nativeAngularMomentum p = j}

abbrev actualMomentumLevelCircleAction (j : ℝ) : MulAction Circle (MomentumLevel j) where
  smul g p := ⟨cotangentTurn g p.val,(nativeAngularMomentum_turn g p.val).trans p.property⟩
  one_smul p := Subtype.ext (cotangentTurn_one p.val)
  mul_smul g h p := Subtype.ext (cotangentTurn_mul g h p.val)

theorem nativeMomentumLevel_free (j : ℝ) (hj : j ≠ 0) (p : MomentumLevel j) (g : Circle)
    (hg : (actualMomentumLevelCircleAction j).smul g p = p) : g = 1 := by
  have hp : horizontal p.val.proj ≠ 0 := by
    intro hz
    exact hj (p.property.symm.trans (nativeAngularMomentum_eq_zero_on_axis p.val hz))
  have hf := congrArg (fun x : MomentumLevel j => x.val.proj) hg
  exact sphereTurn_free_off_axis p.val.proj hp g hf

#print axioms sphereTurnDerivative_axial
#print axioms cotangentTurn_mul
#print axioms nativeAngularMomentum_turn
#print axioms nativeMomentumLevel_free
end CannasHarness.Smooth.Ch24HW18
