import CannasHarness.Chapter22ActualSO3CotangentExterior

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Manifold Matrix
namespace CannasHarness.RAW.Chapter22ActualSO3CotangentExterior
open CannasHarness.Chapter22ActualSO3CotangentLift
open CannasHarness.Chapter22ActualSO3CotangentExterior

local notation "IB" => (𝓘(ℝ,Position))
local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IT" => (ModelWithCorners.prod IB 𝓘(ℝ,Cov))

private def e₀ : Position := EuclideanSpace.basisFun (Fin 3) ℝ 0
private def e₂ : Position := EuclideanSpace.basisFun (Fin 3) ℝ 2

/-- On a literal unit position/momentum pair the native exterior gives
-1 while the canonical negative exterior gives +1. -/
theorem raw_actual_cotangent_exterior_sign (q : NativeCotangent) :
    chartTautologicalExterior q (cotCoords q) ![(e₀,(0 : Cov)),(0,rieszCovector e₀)] = -1 ∧
    nativeCanonicalTwo q ![(e₀,(0 : Cov)),(0,rieszCovector e₀)] = 1 := by
  constructor
  · rw [chartTautologicalExterior_eval]
    change 0-inner ℝ e₀ (EuclideanSpace.basisFun (Fin 3) ℝ 0) = -1
    rw [EuclideanSpace.inner_basisFun_real]
    norm_num [e₀,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  · rw [nativeCanonicalTwo_eval]
    change inner ℝ e₀ (EuclideanSpace.basisFun (Fin 3) ℝ 0)-0 = 1
    rw [EuclideanSpace.inner_basisFun_real]
    norm_num [e₀,EuclideanSpace.basisFun_apply,PiLp.single_apply]

theorem raw_actual_axis_cartan (q : NativeCotangent) (v : W) :
    nativeTautologicalExterior q ![nativeAngularTangent e₂ q,v] +
      nativeAngularDerivativeScalar e₂ q v = 0 :=
  nativeAngular_Cartan_sum_zero e₂ q v

#print axioms raw_actual_cotangent_exterior_sign
#print axioms raw_actual_axis_cartan
end CannasHarness.RAW.Chapter22ActualSO3CotangentExterior
