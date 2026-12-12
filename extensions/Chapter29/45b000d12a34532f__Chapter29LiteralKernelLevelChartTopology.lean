import CannasHarness.Chapter29OriginalKernelLevelLocalCharts

/-! Literal algebraic nu=0, with its ORIGINAL inherited topology.
The chart is not on a newly topologized replacement level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter29LiteralKernelLevelChartTopology
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29ActualZeroFiberSliceChart
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)
  (z : s→ℂ)
  (C : SmoothAmbientSubmersionChart (actualContinuousKernelMoment Gamma normal bounds s)
    (actualKernelMomentDifferential Gamma normal s z) z)

/-- Identity on the underlying complex coordinate vector. Both sides
carry exactly the inherited subtype topology; only the equal zero
predicate changes between literal and continuous-dual realizations. -/
def literalZeroFiberHomeomorph :
    {x : s→ℂ // actualRestrictedKernelMoment Gamma normal bounds s x=0} ≃ₜ
      {x : s→ℂ // actualContinuousKernelMoment Gamma normal bounds s x=0} :=
  Homeomorph.setCongr (by ext x;exact (actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)

/-- A genuinely open subset of the unchanged literal algebraic level. -/
def literalZeroChartSource : TopologicalSpace.Opens
    {x : s→ℂ // actualRestrictedKernelMoment Gamma normal bounds s x=0} :=
  ⟨Subtype.val ⁻¹' C.coordinates.source,C.coordinates.open_source.preimage continuous_subtype_val⟩

/-- Identity on the actual open level-patches, not a choice of any
alternative manifold or topology. -/
def literalZeroPatchHomeomorph :
    literalZeroChartSource Gamma normal bounds s z C ≃ₜ zeroFiberChartSource C where
  toFun x := ⟨literalZeroFiberHomeomorph Gamma normal bounds s x.val,x.property⟩
  invFun x := ⟨(literalZeroFiberHomeomorph Gamma normal bounds s).symm x.val,x.property⟩
  left_inv x := by apply Subtype.ext;exact (literalZeroFiberHomeomorph Gamma normal bounds s).left_inv x.val
  right_inv x := by apply Subtype.ext;exact (literalZeroFiberHomeomorph Gamma normal bounds s).right_inv x.val
  continuous_toFun := Continuous.subtype_mk
    ((literalZeroFiberHomeomorph Gamma normal bounds s).continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((literalZeroFiberHomeomorph Gamma normal bounds s).symm.continuous.comp continuous_subtype_val) _

/-- The native homeomorphism from an open subset of the ORIGINAL
literal level to an actual open subset of ker(d nu_z). -/
def literalZeroLocalHomeomorph :
    literalZeroChartSource Gamma normal bounds s z C ≃ₜ zeroFiberChartTarget C :=
  (literalZeroPatchHomeomorph Gamma normal bounds s z C).trans (zeroFiberLocalHomeomorph C)

theorem literalZeroLocalHomeomorph_value
    (x : literalZeroChartSource Gamma normal bounds s z C) :
    (literalZeroLocalHomeomorph Gamma normal bounds s z C x).val=(C.coordinates x.val.val).2 := rfl

theorem literalZeroLocalHomeomorph_inverse_value (y : zeroFiberChartTarget C) :
    ((literalZeroLocalHomeomorph Gamma normal bounds s z C).symm y).val.val=zeroFiberParam C y.val := rfl

theorem literalZeroParam_level {y : (actualKernelMomentDifferential Gamma normal s z).ker}
    (hy : y∈zeroFiberChartTarget C) :
    actualRestrictedKernelMoment Gamma normal bounds s (zeroFiberParam C y)=0 :=
  (actualContinuousKernelMoment_zero_iff Gamma normal bounds s _).mp (zeroFiberParam_level C hy)

theorem literalZero_center_mem (hz : actualRestrictedKernelMoment Gamma normal bounds s z=0) :
    (⟨z,hz⟩ : {x : s→ℂ // actualRestrictedKernelMoment Gamma normal bounds s x=0})∈
      literalZeroChartSource Gamma normal bounds s z C := C.center_mem

end CannasHarness.Chapter29LiteralKernelLevelChartTopology
