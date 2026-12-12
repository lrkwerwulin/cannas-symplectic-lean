import CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
import CannasHarness.Chapter28ActualStockStabilizerNativeKernel
import CannasHarness.Chapter27NativeMomentCriticalComponents

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualActiveMarkStabilizerInclusion
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28StockConnectedStabilizerExponential
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J E M : Type} {n : ℕ} [Fintype I] [Fintype J] [DecidableEq (I⊕J)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Bₙ" => CircleProductModel (Fin n)
local notation "Gₙ" => (Fin n→Circle)
local notation "Vₙ" => (Fin n→ℝ)
local instance activeAmbientCharts : ChartedSpace Bₙ Gₙ :=
  standardCircleProductChartedSpace (Fin n)

variable (b : Basis (I⊕J) ℤ (Fin n→ℤ))
  (ψ : SmoothAction (CircleProductModel (Fin n)) (Fin n→Circle) E M)
  (Ω : SymplecticForm E M) (μ : M→(CircleProductModel (Fin n))→L[ℝ]ℝ) (hμ : IsMomentMap ψ Ω μ) (p : M)
local notation "H" => ψ.stabilizer p
local notation "P" => fullRealLineSpace (actualTorusClosedLift (H))
local notation "jet" => actualStockPeriodExponentialJet (K:=Fin n)
local notation "v" => (fun i:I↦stockIntegralPeriodCast (b (Sum.inl i)))
local notation "leftMark" => actualOriginalStockLeftMark b

include Ω hμ

omit [Fintype I] [Fintype J] [DecidableEq (I⊕J)] in
/-- At a maximum of each actual marked integral scalar height, the
entire left marked subtorus lies inside the actual original
stabilizer. Vanishing differential gives vanishing fundamental
vector, and the literal period-one line fixes at ALL real times.
This does not assume a connected stabilizer. -/
theorem actualActiveMarkedMaximum_span_le_stabilizer
    (hmax : ∀ (i:I)(z:M),μ z (jet (v i))≤μ p (jet (v i))) :
    stockLeftColumnSpan b≤P := by
  rw [actualOriginalStockStabilizer_fullLine_eq_comap_ker ψ p]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change ψ.fundamental (jet (v i)) p=0
  exact moment_component_local_max_zero ψ Ω μ hμ (jet (v i)) p
    (Filter.Eventually.of_forall (hmax i))

theorem actualActiveMarkedMaximum_leftMark_subset_stabilizer
    (hmax : ∀ (i:I)(z:M),μ z (jet (v i))≤μ p (jet (v i))) :
    range (leftMark)⊆(H:Set Gₙ) := by
  change range (fun z:I→Circle↦actualStockBasisTorusIso b (stockLeftCirclePart z)) ⊆ _
  rw [stockBasisTorusIso_left_range]
  rintro _ ⟨x,hx,rfl⟩
  have hp := actualActiveMarkedMaximum_span_le_stabilizer b ψ Ω μ hμ p hmax hx
  rw [mem_fullRealLineSpace] at hp
  have hv := hp (1:ℝ)
  change actualTorusPeriodization ((1:ℝ)•x)∈H at hv
  rwa [one_smul] at hv

/-- If the original stabilizer is connected and the true native
line space has at most the active rank, the reverse inclusion
follows. The active rank upper bound and connectedness remain
explicit: neither follows from the maximum identity alone. -/
theorem actualActiveMarkedMaximum_leftMark_eq_stabilizer_of_line_rank [T2Space M]
    (hmax : ∀ (i:I)(z:M),μ z (jet (v i))≤μ p (jet (v i)))
    (hconn : IsConnected (H:Set Gₙ)) (hRank : Module.finrank ℝ P≤Fintype.card I) :
    range (leftMark)=(H:Set Gₙ) := by
  have hi : LinearIndependent ℝ v := by
    simpa only [Function.comp_def,actualStockBasisRealification_apply] using
      (actualStockBasisRealification b).linearIndependent.comp
        (Sum.inl:I→I⊕J) Sum.inl_injective
  have hr : Module.finrank ℝ (stockLeftColumnSpan b)=Fintype.card I :=
    finrank_span_eq_card hi
  have hP : stockLeftColumnSpan b=P :=
    Submodule.eq_of_le_of_finrank_le
      (actualActiveMarkedMaximum_span_le_stabilizer b ψ Ω μ hμ p hmax) (hr.symm ▸ hRank)
  have hclosed : IsClosed (H:Set Gₙ) :=
    isClosed_eq ((ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous) continuous_const
  have hf := congrArg SetLike.coe (stockConnectedStabilizer_eq_line_exponential H hclosed hconn)
  change (H:Set Gₙ)=actualTorusPeriodization '' (P:Set Vₙ) at hf
  change range (fun z:I→Circle↦actualStockBasisTorusIso b (stockLeftCirclePart z)) = _
  rw [stockBasisTorusIso_left_range,hP,←hf]

end CannasHarness.Chapter28ActualActiveMarkStabilizerInclusion
