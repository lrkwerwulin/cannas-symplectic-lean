import CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
import CannasHarness.Chapter28ActualStockStabilizerNativeKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeFullLineMarkedPhase
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28StockConnectedStabilizerExponential
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis
open CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} (H : Subgroup (Fin n→Circle))
local notation "P" => fullRealLineSpace (actualTorusClosedLift H)
local notation "W" => stockProperPeriodSubmodule P

/-- For an arbitrary original closed stock subgroup, construct a
marked left torus of the exact full real line-space rank, inside
the actual full subgroup. No assertion of equality with H is
made here, and no connectedness is assumed. -/
theorem exists_actualFullLineMarkedPhase (hH : IsClosed (H:Set (Fin n→Circle))) :
    ∃ (k : ℕ) (J : Type) (B : Basis (Fin k⊕J) ℤ (Fin n→ℤ)) (_j : Fintype J)
      (_dj : DecidableEq (Fin k⊕J)),
      stockLeftColumnSpan B=P ∧
      k=finrank ℝ P ∧
      range (actualOriginalStockLeftMark B)⊆(H:Set (Fin n→Circle)) := by
  classical
  letI : Module.Free ℤ W := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ W
  let k := finrank ℤ W
  obtain ⟨J,B,hB,hComp⟩ := actualClosedStabilizer_prescribed_period_basis_complement H hH b
  letI : Finite (Fin k⊕J) := Module.Finite.finite_basis B
  letI : Finite J := Finite.of_injective (@Sum.inr (Fin k) J) Sum.inr_injective
  letI : Fintype J := Fintype.ofFinite _
  letI : DecidableEq (Fin k⊕J) := Classical.decEq _
  have hL : stockLeftColumnSpan B=P :=
    (stockLeftColumnSpan_of_prescribed_basis P b B hB).trans
      (actualClosedStabilizer_prescribed_period_basis_spans H hH b).symm
  have hlin : LinearIndependent ℝ (fun i : Fin k↦stockIntegralPeriodCast (B (Sum.inl i))) := by
    simpa only [Function.comp_def,actualStockBasisRealification_apply] using
      (actualStockBasisRealification B).linearIndependent.comp (Sum.inl : Fin k→Fin k⊕J) Sum.inl_injective
  have hK : k=finrank ℝ P := by
    have hf : finrank ℝ (stockLeftColumnSpan B)=Fintype.card (Fin k) := finrank_span_eq_card hlin
    rw [hL,Fintype.card_fin] at hf
    exact hf.symm
  refine ⟨k,J,B,inferInstance,inferInstance,hL,hK,?_⟩
  change range (fun z : Fin k→Circle↦actualStockBasisTorusIso B (stockLeftCirclePart z)) ⊆ _
  rw [stockBasisTorusIso_left_range,hL]
  exact stockLineSpaceExponential_le H

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq (I⊕J)]
variable (B : Basis (I⊕J) ℤ (Fin n→ℤ))
  (hσ : range (actualOriginalStockLeftMark B)⊆(H:Set (Fin n→Circle)))

/-- The SAME stock marked subgroup with native marks, as a genuine
monoid hom into the literal full original stabilizer subtype. -/
def actualNativeFullLinePhaseInclusion : (I→Circle)→*H :=
  (actualOriginalStockLeftMark B).codRestrict H (fun g↦hσ (mem_range_self g))

theorem actualNativeFullLinePhaseInclusion_injective :
    Injective (actualNativeFullLinePhaseInclusion H B hσ) := by
  intro g h he
  exact (actualOriginalStockLeftMark_injective B) (congrArg Subtype.val he)

theorem actualNativeFullLinePhaseInclusion_continuous :
    Continuous (actualNativeFullLinePhaseInclusion H B hσ) := by
  letI := standardCircleProductChartedSpace I
  letI := standardCircleProductChartedSpace (Fin n)
  exact (actualOriginalStockLeftMark_smooth B).continuous.subtype_mk (fun g↦hσ (mem_range_self g))

end CannasHarness.Chapter28ActualNativeFullLineMarkedPhase
