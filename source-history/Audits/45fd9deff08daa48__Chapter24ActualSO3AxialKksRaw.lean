import CannasHarness.Chapter24ActualSO3AxialKks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace CannasHarness.Chapter24ActualSO3AxialKksRaw
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3AxialKks

local notation "IG" => (𝓘(ℝ,Skew))
local notation "IP" => (𝓘(ℝ,Position))
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem original_so3_orbit_kks_normalization_raw (x : Position) (hx : x ≠ 0) (a b : Position) :
    let F : G → Position := fun g =>
      actualDualAxialIdentification.symm
        (actualSO3Coadjoint g (actualDualAxialIdentification x))
    let u : Position := mfderiv IG IP F 1 (bookAxialSkew a)
    let v : Position := mfderiv IG IP F 1 (bookAxialSkew b)
    let C : Skew := mfderiv IG IG (fun g : G => actualSO3Adjoint g (bookAxialSkew b))
      1 (bookAxialSkew a)
    inner ℝ x (bookCross u v) / inner ℝ x x = actualDualAxialIdentification x C ∧
      C.val = (bookAxialSkew a).val * (bookAxialSkew b).val -
        (bookAxialSkew b).val * (bookAxialSkew a).val := by
  refine ⟨actualAxialKksArea_original_generators x hx (bookAxialSkew a) (bookAxialSkew b),?_⟩
  exact congrArg (fun C : Skew => C.val)
    (actualAdjoint_native_mfderiv_commutator (bookAxialSkew a) (bookAxialSkew b))

theorem original_so3_native_orbit_image_nondegenerate_raw (x : Position) (hx : x ≠ 0)
    (u : Position) (hu : u ∈ Set.range (fun A : Skew => (show Position from
      mfderiv IG IP (fun g : G => actualDualAxialIdentification.symm
        (actualSO3Coadjoint g (actualDualAxialIdentification x))) 1 A)))
    (h : ∀ v ∈ Set.range (fun A : Skew => (show Position from
      mfderiv IG IP (fun g : G => actualDualAxialIdentification.symm
        (actualSO3Coadjoint g (actualDualAxialIdentification x))) 1 A)),
      inner ℝ x (bookCross u v) / inner ℝ x x = 0) :
    u = 0 :=
  actualAxialKksArea_nondegenerate_on_true_image x hx u hu h

#print axioms original_so3_orbit_kks_normalization_raw
#print axioms original_so3_native_orbit_image_nondegenerate_raw
end CannasHarness.Chapter24ActualSO3AxialKksRaw
