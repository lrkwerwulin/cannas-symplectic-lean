import CannasHarness.Chapter24ActualSO3CoadjointShiftRank

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3CoadjointShiftRankRaw
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter24ActualSO3CoadjointShiftRank

local notation "IG" => (𝓘(ℝ,Skew))
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IV" => (𝓘(ℝ,NativeSkewDual))
local notation "ITG" => (ModelWithCorners.prod IT IG)
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem original_so3_parameterized_coadjoint_shift_rank_raw
    (ξ : NativeSkewDual) (q : NativeCotangent) (g : G)
    (h : actualSO3AngularDual q = actualSO3Coadjoint g ξ) :
    Surjective (mfderiv ITG IV
      (fun z : NativeCotangent × G => actualSO3AngularDual z.1 - actualSO3Coadjoint z.2 ξ) (q,g)) ↔
      Surjective (mfderiv IT IV actualSO3AngularDual q) :=
  actualSO3Shift_surjective_mfderiv_iff ξ q g (sub_eq_zero.mpr h)

theorem original_so3_parameterized_coadjoint_shift_jet_raw
    (ξ : NativeSkewDual) (q : NativeCotangent) (g : G)
    (h : actualSO3AngularDual q = actualSO3Coadjoint g ξ) (u : W) (A : Skew) :
    mfderiv ITG IV
      (fun z : NativeCotangent × G => actualSO3AngularDual z.1 - actualSO3Coadjoint z.2 ξ) (q,g)
      (u,A) =
    mfderiv IT IV actualSO3AngularDual q
      (u - (show W from mfderiv IG IT (actualSO3Orbit (nativeCotangentRotation g⁻¹ q)) g A)) := by
  change mfderiv ITG IV (actualSO3ParameterizedShift ξ) (q,g) (u,A) = _
  rw [(actualSO3ParameterizedShift_hasMFDerivAt ξ q g (sub_eq_zero.mpr h)).mfderiv,map_sub]
  rfl

#print axioms original_so3_parameterized_coadjoint_shift_rank_raw
#print axioms original_so3_parameterized_coadjoint_shift_jet_raw
end CannasHarness.Chapter24ActualSO3CoadjointShiftRankRaw
