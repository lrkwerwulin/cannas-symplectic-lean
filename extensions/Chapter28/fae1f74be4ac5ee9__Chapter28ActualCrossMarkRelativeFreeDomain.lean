import CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow

variable {I J I' J' N E M:Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "D'" => CircleProductModel J'
local notation "L" => (J→Circle)
local notation "L'" => (J'→Circle)
local notation "F" => (J→ℝ)
local notation "F'" => (J'→ℝ)
local notation "W" => (I→Complex)
local notation "W'" => (I'→Complex)
local notation "X" => ActualGaugeStockSpace I J
local notation "X'" => ActualGaugeStockSpace I' J'
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "Iₓ'" => 𝓘(ℝ,D'×(F'×W'))
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local notation "Aₓ" => PartialDiffeomorph Iₓ Iₘ X M ∞
local notation "Aₓ'" => PartialDiffeomorph Iₓ' Iₘ X' M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance angleAtlas' : ChartedSpace D' L' := standardCircleProductChartedSpace J'
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)
local instance stockAtlas' : ChartedSpace (D'×(F'×W')) X' := prodChartedSpace D' L' (F'×W') (F'×W')

/-- Both charts must see the same original point and its image
under the same original partial map, not just a shared moment. -/
def actualOriginalCrossMarkWindow (e:Aₓ) (e':Aₓ') (b:T) : Set M :=
  actualOriginalGaugeChartWindow e b∩actualOriginalGaugeChartWindow e' b

/-- Both source charts and both image charts are simultaneously
on their own genuine positive complex-axis strata. -/
def actualOriginalCrossMarkBothPositive (e:Aₓ) (e':Aₓ') (b:T) : Set M :=
  {q | q∈actualOriginalCrossMarkWindow e e' b ∧
    e.symm q∈ActualStockPositiveAxes I J ∧ e'.symm q∈ActualStockPositiveAxes I' J' ∧
    e.symm (b q)∈ActualStockPositiveAxes I J ∧ e'.symm (b q)∈ActualStockPositiveAxes I' J'}

omit [Fintype N] in
theorem actualOriginalCrossMarkWindow_isOpen (e:Aₓ) (e':Aₓ') (b:T) :
    IsOpen (actualOriginalCrossMarkWindow e e' b) :=
  (actualOriginalGaugeChartWindow_isOpen e b).inter (actualOriginalGaugeChartWindow_isOpen e' b)

variable [DecidableEq I] [DecidableEq I']

/-- Simultaneous free/positive density is *derived* on the actual
common original window. Positivity from either chart is exactly
original freeness there, which the actual comparison preserves
and reflects. Nonemptiness only follows from an actual common point. -/
theorem actualOriginalCrossMarkBothPositive_density
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (A:ActualOriginalFullMarkedStockGaugeChart I J ψ μ)
    (A':ActualOriginalFullMarkedStockGaugeChart I' J' ψ μ)
    (b:T) (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q)) :
    let e := A.affine.nativeChart
    let e' := A'.affine.nativeChart
    let U := actualOriginalCrossMarkWindow e e' b
    let P := actualOriginalCrossMarkBothPositive e e' b
    IsOpen U ∧ IsOpen P ∧ U⊆closure P ∧ (U.Nonempty↔P.Nonempty) ∧
    ∀q∈U,q∈P↔ActualGaugeOriginalPointFree ψ.action q := by
  intro e e' U P
  have hf (q:M) (hq:q∈e.target) :
      ActualGaugeOriginalPointFree ψ.action q↔e.symm q∈ActualStockPositiveAxes I J := by
    have h := actualOriginalStockGaugeChart_free_iff_positive ψ μ A (e.symm q) (e.map_target hq)
    change ActualGaugeOriginalPointFree ψ.action (e (e.symm q))↔e.symm q∈ActualStockPositiveAxes I J at h
    exact (iff_of_eq (congrArg (ActualGaugeOriginalPointFree ψ.action) (e.right_inv hq))).symm.trans h
  have hf' (q:M) (hq:q∈e'.target) :
      ActualGaugeOriginalPointFree ψ.action q↔e'.symm q∈ActualStockPositiveAxes I' J' := by
    have h := actualOriginalStockGaugeChart_free_iff_positive ψ μ A' (e'.symm q) (e'.map_target hq)
    change ActualGaugeOriginalPointFree ψ.action (e' (e'.symm q))↔e'.symm q∈ActualStockPositiveAxes I' J' at h
    exact (iff_of_eq (congrArg (ActualGaugeOriginalPointFree ψ.action) (e'.right_inv hq))).symm.trans h
  have hP (q:M) (hq:q∈U) : q∈P↔ActualGaugeOriginalPointFree ψ.action q := by
    constructor
    · exact fun h↦(hf q hq.1.1).mpr h.2.1
    · intro h
      have hB := (actualOriginalGaugeComparison_free_iff ψ.action b hb q hq.1.2.1).mpr h
      exact ⟨hq,(hf q hq.1.1).mp h,(hf' q hq.2.1).mp h,
        (hf (b q) hq.1.2.2).mp hB,(hf' (b q) hq.2.2.2).mp hB⟩
  have hU : IsOpen U := actualOriginalCrossMarkWindow_isOpen e e' b
  have hEq : P=U∩e.symm ⁻¹' ActualStockPositiveAxes I J := by
    ext q
    constructor
    · exact fun h↦⟨h.1,h.2.1⟩
    · intro h
      exact (hP q h.1).mpr ((hf q h.1.1.1).mpr h.2)
  have h := actualOriginalGaugePositive_subset_closure e U hU (fun _ hx↦hx.1.1)
  have hOpen : IsOpen P := hEq.symm ▸ h.1
  have hDense : U⊆closure P := hEq.symm ▸ h.2
  have hN : U.Nonempty↔P.Nonempty := by
    constructor
    · intro hu
      exact (closure_nonempty_iff.mp (hu.mono hDense))
    · exact fun hp↦hp.mono (fun _ hq↦hq.1)
  exact ⟨hU,hOpen,hDense,hN,hP⟩

omit [Fintype N] [DecidableEq I] [DecidableEq I'] in
/-- Use the actual relative topology of the common original
window for Hausdorff continuous extension at its zero faces. -/
theorem actualOriginalCrossMarkBothPositive_relativeDense
    (e:Aₓ) (e':Aₓ') (b:T)
    (hD:actualOriginalCrossMarkWindow e e' b⊆closure (actualOriginalCrossMarkBothPositive e e' b)) :
    Dense {q : actualOriginalCrossMarkWindow e e' b | q.val∈actualOriginalCrossMarkBothPositive e e' b} := by
  let U := actualOriginalCrossMarkWindow e e' b
  let P := actualOriginalCrossMarkBothPositive e e' b
  let s : Set U := {q:U | q.val∈P}
  have hI : Topology.IsInducing (Subtype.val:U→M) := ⟨rfl⟩
  have him : (Subtype.val:U→M) '' s=P := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · intro h
      exact ⟨⟨x,h.1⟩,h,rfl⟩
  exact hI.dense_iff.mpr (fun q↦him.symm ▸ hD q.property)

#print axioms actualOriginalCrossMarkWindow_isOpen
#print axioms actualOriginalCrossMarkBothPositive_density
#print axioms actualOriginalCrossMarkBothPositive_relativeDense
end CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
