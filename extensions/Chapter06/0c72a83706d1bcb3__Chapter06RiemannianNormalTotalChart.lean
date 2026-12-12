import CannasHarness.Chapter06LiteralNormalVectorBundle

/-! The actual full chart of the old native normal quotient has the
base coordinates and the true quotient coordinates on the same
open domain. This is the chart used for the normal exponential. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IF" => 𝓘(ℝ,F)
local notation "Q" => QuotientModel E F
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i

def literalNormalZero (p : X) : NB := ⟨p,0⟩

def literalNormalPhaseChart (p : X) : PartialEquiv NB (F × Q) :=
  let A := actualNormalPrebundle h
  letI := A.totalSpaceTopology
  letI := A.toFiberBundle
  extChartAt IN (literalNormalZero (F := F) (E := E) (i := i) p)

/-- The true quotient total-space chart has exactly the normal
quotient patch as its base domain; its fiber projection is the
native linear quotient chart at each base. -/
theorem literalNormalPhaseChart_source_apply (p : X) :
    (∀ z : NB, z ∈ (literalNormalPhaseChart h p).source ↔ z.proj ∈ normalQuotientPatch h p) ∧
    ∀ z : NB, ∀ hz : z.proj ∈ normalQuotientPatch h p,
      literalNormalPhaseChart h p z = (extChartAt IF p z.proj,actualNormalFiberChart h p z.proj hz z.snd) := by
  let A := actualNormalPrebundle h
  letI := A.totalSpaceTopology
  letI := A.toFiberBundle
  let C := trivializationAt Q NF p
  let c := extChartAt IF p
  have hC : ∀ z : NB, z ∈ C.source ↔ z.proj ∈ normalQuotientPatch h p := by
    intro z
    rw [C.source_eq]
    rfl
  have hChart : literalNormalPhaseChart h p = C.toPartialEquiv ≫ c.prod (PartialEquiv.refl Q) := by
    exact FiberBundle.extChartAt (IB := IF) (literalNormalZero (F := F) (E := E) (i := i) p)
  constructor
  · intro z
    rw [hChart,PartialEquiv.trans_source]
    constructor
    · exact fun hz => (hC z).1 hz.1
    · intro hz
      have hzC : z ∈ C.source := (hC z).2 hz
      refine ⟨hzC,?_⟩
      change (C z).1 ∈ c.source ∧ (C z).2 ∈ (PartialEquiv.refl Q).source
      rw [C.coe_fst hzC]
      have hX : z.proj ∈ c.source := by
        change z.proj ∈ (extChartAt IF p).source
        rw [extChartAt_source]
        exact hz.1.1
      exact ⟨hX,by simp⟩
  · intro z hz
    have hzC : z ∈ C.source := (hC z).2 hz
    rw [hChart]
    change (c (C z).1,(C z).2) = (c z.proj,actualNormalFiberChart h p z.proj hz z.snd)
    rw [C.coe_fst hzC]
    exact Prod.ext rfl (normalPretrivialization_fiber h p z.proj hz z.snd)

theorem literalNormalPhaseChart_zero (p : X) :
    literalNormalPhaseChart h p (literalNormalZero p) = (extChartAt IF p p,0) := by
  rw [(literalNormalPhaseChart_source_apply h p).2 _ (normalQuotientPatch_center h p)]
  change (extChartAt IF p p,actualNormalFiberChart h p p _ 0) = (extChartAt IF p p,0)
  rw [map_zero]

#print axioms literalNormalPhaseChart_source_apply
#print axioms literalNormalPhaseChart_zero
end CannasHarness.Smooth.Ch06RiemannianCoordinates
