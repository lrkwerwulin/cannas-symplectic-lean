import CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 360000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookNativeRealPeriod

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod

variable {K F : Type} [hK : Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q

/-- The standard stock quotient seminorm uses the literal previous
quotient topology, not the topology of a new space with the same fibers. -/
theorem literalBookRealFaceQuotient_normTopology :
    QuotientModule.Quotient.topologicalSpace (W) =
      (Submodule.Quotient.seminormedAddCommGroup (W)).toUniformSpace.toTopologicalSpace := rfl

#print axioms literalBookRealFaceQuotient_normTopology

omit hK in
theorem literalBookActiveRealSpace_closed :
    IsClosed ((W) : Set (K → ℝ)) :=
  Submodule.closed_of_finiteDimensional (W)

#print axioms literalBookActiveRealSpace_closed

theorem literalBookRealFaceQuotient_normed_uses_stock_seminorm :
    letI : IsClosed ((W) : Set (K → ℝ)) := literalBookActiveRealSpace_closed normal bound rows q
    (Submodule.Quotient.normedAddCommGroup (W)).toSeminormedAddCommGroup =
      Submodule.Quotient.seminormedAddCommGroup (W) := rfl

#print axioms literalBookRealFaceQuotient_normed_uses_stock_seminorm

local notation "hW" => literalBookActiveRealSpace_closed normal bound rows q
local notation "IQ" => modelWithCornersSelf ℝ Qr

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "E" => (J → ℝ)
local notation "IE" => modelWithCornersSelf ℝ E
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "π" => literalBookNativeCoordinatePeriod normal bound rows q B idx hIdx hRow hActive hCover
local notation "Atlas" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hIdx hRow hActive hCover

/-- The same literal ρ is native smooth: the source uses the
standard normed structure on its actual quotient, and the target
uses the earlier actual cube atlas. -/
theorem literalBookRealFacePeriodization_native_contMDiff :
    letI := hW
    letI := Atlas
    ContMDiff IQ IE ∞ (ρ : Qr → Qt) := by
  letI := hW
  letI := Atlas
  have hg := literalBookNativeCoordinatePeriod_contMDiff normal bound rows q B idx hIdx hRow hActive hCover
  have hf : ContMDiff IQ IE ∞ (EH : Qr → E) := (EH).toContinuousLinearMap.contMDiff
  have h : (π : E → Qt) ∘ (EH : Qr → E) = (ρ : Qr → Qt) :=
    funext (literalBookNativeCoordinatePeriod_on_original normal bound rows q B idx hIdx hRow hActive hCover)
  exact h ▸ hg.comp hf

set_option backward.isDefEq.respectTransparency false in
/-- In the actual normed quotient source and actual fixed-mark
target atlas, the native derivative of literal ρ is the original
continuous linear complement readout itself. -/
theorem literalBookRealFacePeriodization_native_hasMFDerivAt (x : Qr) :
    letI := hW
    letI := Atlas
    HasMFDerivAt IQ IE (ρ : Qr → Qt) x (EH).toContinuousLinearMap := by
  letI := hW
  letI := Atlas
  letI := literalBookAdditiveNative_isManifold normal bound rows q B idx hIdx hRow hActive hCover
  have hg := literalBookNativeCoordinatePeriod_hasMFDerivAt normal bound rows q B idx hIdx hRow hActive hCover (EH x)
  have hf : HasMFDerivAt IQ IE (EH : Qr → E) x (EH).toContinuousLinearMap :=
    ((EH).toContinuousLinearMap.hasFDerivAt (x := x)).hasMFDerivAt
  have hh := HasMFDerivAt.comp x hg hf
  have h : (π : E → Qt) ∘ (EH : Qr → E) = (ρ : Qr → Qt) :=
    funext (literalBookNativeCoordinatePeriod_on_original normal bound rows q B idx hIdx hRow hActive hCover)
  rw [h] at hh
  change HasMFDerivAt IQ IE (ρ : Qr → Qt) x
    ((ContinuousLinearMap.id ℝ E).comp (EH).toContinuousLinearMap) at hh
  simpa only [ContinuousLinearMap.id_comp] using hh

theorem literalBookRealFacePeriodization_native_mfderiv (x : Qr) :
    letI := hW
    letI := Atlas
    mfderiv IQ IE (ρ : Qr → Qt) x = (EH).toContinuousLinearMap := by
  letI := hW
  letI := Atlas
  exact (literalBookRealFacePeriodization_native_hasMFDerivAt normal bound rows q B idx hIdx hRow hActive hCover x).mfderiv

#print axioms literalBookRealFacePeriodization_native_contMDiff
#print axioms literalBookRealFacePeriodization_native_hasMFDerivAt
#print axioms literalBookRealFacePeriodization_native_mfderiv
end CannasHarness.Chapter29LiteralBookNativeRealPeriod
