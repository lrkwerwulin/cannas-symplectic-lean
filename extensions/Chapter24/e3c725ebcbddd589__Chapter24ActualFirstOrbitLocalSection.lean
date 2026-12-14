import CannasHarness.Chapter24ActualOrbitFixedProductSection

/-! Smooth sections over the complete sources of the unchanged
native first orbit charts, through every original representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitLocalSection

open Ch24ActualFirstOrbitProjectionSmooth Ch24ActualOrbitFixedProductSection
open Ch24ActualOrbitCommonRecharted

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualFirstLevelOrbitChart
open Ch24ActualFirstOrbitSmoothAtlas Ch24ActualOrbitProjectionCoordinates Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))
  (hN : IsClosed (N : Set G))

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "π₀" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "F" => NativeFirstOrbitModel C E
local notation "IF" => 𝓘(ℝ,F)
local notation "c" => actualFirstOrbitCommonChart ψ w μ hm N hi hN
local notation "AP" => actualFirstOrbitAtlasPatch ψ w μ hm N hi hN
local notation "Euc" => actualFirstOrbitEuclideanEquiv ψ w μ hm N hi
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN

/-- The exact open source of the existing common-model orbit chart. -/
def actualFirstOrbitSectionDomain (p : L) : Opens Q := ⟨(c p).source,(c p).open_source⟩

local notation "O" => actualFirstOrbitSectionDomain ψ w μ hm N hi hN

/-- Read the original transverse parameter on the entire chart source. -/
def actualFirstOrbitSectionParameter (p : L) (y : O p) :
    letI := A
    letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
    (AP p).val.B := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  let e := Euc p
  have hh := (c p).map_source y.property
  have ht : e.symm (c p y.val) ∈ s.patch.chart.target := hh
  rw [s.patch.target_eq] at ht
  exact ⟨e.symm (c p y.val),ht⟩

local notation "par" => actualFirstOrbitSectionParameter ψ w μ hm N hi hN

/-- On actual representatives, the inverse coordinate equivalence
recovers the genuine second coordinate of the product inverse. -/
theorem actual_firstOrbitSectionParameter_rep (p : L) :
    letI := A
    letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
    let s := (AP p).val
    ∀ (x : s.R) (y : O p), y.val = π₀ x.val →
      (par p y).val = (s.product.symm x).val.2 := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  change ∀ (x : s.R) (y : O p), y.val = π₀ x.val → (par p y).val = (s.product.symm x).val.2
  intro x y hy
  change (Euc p).symm (c p y.val) = _
  rw [hy,(actual_firstOrbitProjection_patch ψ w μ hm N hi hN p).2 x]
  exact (Euc p).symm_apply_apply _

theorem actual_firstOrbitSectionParameter_smooth (p : L) :
    letI := A
    letI := AQ
    letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
    ContMDiff IF 𝓘(ℝ,actualSliceComplement (S p)) ∞ (par p) := by
  letI := A
  letI := AQ
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  let V := actualSliceComplement (S p)
  have hc := actual_firstOrbitCommonChart_mem_maximalAtlas ψ w μ hm N hi hN p
  have hchart : ContMDiff IF IF ∞ ((c p : Q → F) ∘ (Subtype.val : O p → Q)) := by
    intro y
    exact contMDiffAt_subtype_iff.mpr (contMDiffAt_of_mem_maximalAtlas hc y.property)
  apply (ContMDiff.subtypeVal_comp_iff s.B (par p)).mp
  change ContMDiff IF 𝓘(ℝ,V) ∞ ((Euc p).symm ∘ (c p : Q → F) ∘ (Subtype.val : O p → Q))
  exact (Euc p).symm.contDiff.contMDiff.comp hchart

/-- Take the same saturated diffeomorphism at a fixed genuine first
coordinate and the readout of the original chart. -/
def actualFirstOrbitChartLift (p : L) (g : N) (y : O p) :
    letI := A
    letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
    (AP p).val.R := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  exact s.product (nativeOrbitFixedFactor s.B g (par p y))

def actualFirstOrbitChartSection (p : L) (g : N) (y : O p) : L :=
  (actualFirstOrbitChartLift ψ w μ hm N hi hN p g y).val

local notation "σ" => actualFirstOrbitChartSection ψ w μ hm N hi hN

theorem actual_firstOrbitChartSection_smooth (p : L) (g : N) :
    letI := A
    letI := AQ
    ContMDiff IF IK ∞ (σ p g) := by
  letI := A
  letI := AQ
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  let V := actualSliceComplement (S p)
  have hP : ContMDiff IF 𝓘(ℝ,V) ∞ (par p) :=
    actual_firstOrbitSectionParameter_smooth ψ w μ hm N hi hN p
  have hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,C × V) ∞ (nativeOrbitFixedFactor s.B g) :=
    native_orbitFixedFactor_smooth s.B g
  have hiR : ContMDiff IK IK ∞ (Subtype.val : s.R → L) := contMDiff_subtype_val
  exact hiR.comp (s.product.contMDiff.comp (hg.comp hP))

theorem actual_firstOrbitChartSection_rightInverse (p : L) (g : N) (y : O p) :
    π₀ (σ p g y) = y.val := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  let z := nativeOrbitFixedFactor s.B g (par p y)
  let x : s.R := s.product z
  have hP := (actual_firstOrbitProjection_patch ψ w μ hm N hi hN p).1
  have hx : x.val ∈ π₀ ⁻¹' (c p).source := hP.symm ▸ x.property
  apply (c p).injOn hx y.property
  rw [(actual_firstOrbitProjection_patch ψ w μ hm N hi hN p).2 x]
  change Euc p (s.product.symm (s.product z)).val.2 = c p y.val
  rw [s.product.symm_apply_apply]
  exact (Euc p).apply_symm_apply _

/-- Each original representative in the original saturated patch
can be met by retaining its actual first coordinate. -/
theorem actual_firstOrbitChartSection_through (p : L) :
    letI := A
    letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
    let s := (AP p).val
    ∀ (x : s.R) (y : O p), y.val = π₀ x.val →
      σ p (s.product.symm x).val.1 y = x.val := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  change ∀ (x : s.R) (y : O p), y.val = π₀ x.val → σ p (s.product.symm x).val.1 y = x.val
  intro x y hy
  let z := s.product.symm x
  have hh : nativeOrbitFixedFactor s.B z.val.1 (par p y) = z := by
    have hv := actual_firstOrbitSectionParameter_rep ψ w μ hm N hi hN p x y hy
    exact Subtype.ext (Prod.ext rfl hv)
  change (s.product (nativeOrbitFixedFactor s.B z.val.1 (par p y))).val = x.val
  rw [hh,s.product.apply_symm_apply]

/-- Genuine quotient-local smooth section through every given point
of the original L, on the original quotient chart source. -/
theorem actual_firstOrbitProjection_localSectionThrough (p : L) :
    letI := A
    letI := AQ
    ∃ (y : O p) (σp : O p → L), y.val = π₀ p ∧
      σp y = p ∧ (∀ z : O p, π₀ (σp z) = z.val) ∧ ContMDiff IF IK ∞ σp := by
  letI := A
  letI := AQ
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p))
  let s := (AP p).val
  have hy : π₀ p ∈ (c p).source := actual_firstOrbitCommonChart_contains ψ w μ hm N hi hN p
  have hp : p ∈ (s.R : Set L) :=
    (actual_firstOrbitProjection_patch ψ w μ hm N hi hN p).1 ▸ hy
  let x : s.R := ⟨p,hp⟩
  let y : O p := ⟨π₀ p,hy⟩
  let g := (s.product.symm x).val.1
  exact ⟨y, σ p g, rfl, actual_firstOrbitChartSection_through ψ w μ hm N hi hN p x y rfl,
    actual_firstOrbitChartSection_rightInverse ψ w μ hm N hi hN p g,
    actual_firstOrbitChartSection_smooth ψ w μ hm N hi hN p g⟩

#print axioms actual_firstOrbitSectionParameter_rep
#print axioms actual_firstOrbitSectionParameter_smooth
#print axioms actual_firstOrbitChartSection_smooth
#print axioms actual_firstOrbitChartSection_rightInverse
#print axioms actual_firstOrbitChartSection_through
#print axioms actual_firstOrbitProjection_localSectionThrough
end CannasHarness.Smooth.Ch24ActualFirstOrbitLocalSection
