import CannasHarness.Chapter29OriginalKernelZeroManifold
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff Topology
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29ActualZeroFiberSliceChart
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29FixedPredicateLevelCharts
open CannasHarness.Chapter29PredicateLevelGlobalAtlas
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
namespace CannasHarness.KernelZeroManifoldRaw.GenericCharts
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E→F} {p : E→Prop} {L L' : E→L[ℝ]F} {a a' : E}
  (C : SmoothAmbientSubmersionChart f L a) (A : L.ker≃L[ℝ]H)
  (C' : SmoothAmbientSubmersionChart f L' a') (A' : L'.ker≃L[ℝ]H)
  (hp : ∀x,p x↔f x=0) (ha : p a) (ha' : p a')
example : (⟨a,ha⟩ : {x : E // p x})∈(fixedPredicateLevelChart C A hp ha).source :=
  fixedPredicateLevelChart_center_mem C A hp ha
example : fixedPredicateLevelChart C A hp ha ⟨a,ha⟩=0 := fixedPredicateLevelChart_center_value C A hp ha
example (x : {x : E // p x}) : fixedPredicateLevelChart C A hp ha x=A (C.coordinates x.val).2 := fixedPredicateLevelChart_value C A hp ha x
example (y : H) (hy : y∈(fixedPredicateLevelChart C A hp ha).target) :
    ((fixedPredicateLevelChart C A hp ha).symm y).val=zeroFiberParam C (A.symm y) :=
  fixedPredicateLevelChart_inverse_value C A hp ha hy
example : ContDiffOn ℝ ∞ ((fixedPredicateLevelChart C A hp ha).symm.trans (fixedPredicateLevelChart C' A' hp ha'))
    ((fixedPredicateLevelChart C A hp ha).symm.trans (fixedPredicateLevelChart C' A' hp ha')).source :=
  fixedPredicateLevelChart_transition_smooth C A hp ha C' A' ha'
end CannasHarness.KernelZeroManifoldRaw.GenericCharts
namespace CannasHarness.KernelZeroManifoldRaw.Original
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
include h0 hCompact hPrim hCharts in
example (z : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Module.finrank ℝ (actualKernelMomentDifferential Gamma normal S.indices z).ker=actualKernelLevelModelDimension Gamma normal S.indices :=
  actual_original_kernel_tangent_fixed_finrank Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
example (z : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    Nonempty ((actualKernelMomentDifferential Gamma normal S.indices z).ker≃L[ℝ]ActualKernelLevelModel Gamma normal S.indices) :=
  ⟨actualOriginalKernelTangentCoordinates Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz⟩
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
example : ChartedSpace (ActualKernelLevelModel Gamma normal S.indices) (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) := (B0).chartedSpace
example : letI := (B0).chartedSpace
    IsManifold 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) ∞ (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) := (B0).isManifold
example : letI := actualOriginalKernelZeroChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    IsManifold 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) ∞ (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :=
  actualOriginalKernelZeroIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
example : letI := (B0).chartedSpace
    Continuous (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→(S.indices→ℂ)) := continuous_subtype_val
example : letI := (B0).chartedSpace
    T2Space (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) := inferInstance
example : letI := (B0).chartedSpace
    SecondCountableTopology (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) := inferInstance
example : letI := (B0).chartedSpace
    (inferInstance : TopologicalSpace (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices))=
      TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace (S.indices→ℂ)) := rfl
example (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) : letI := (B0).chartedSpace
    z∈(chartAt (ActualKernelLevelModel Gamma normal S.indices) z).source := by
  letI := (B0).chartedSpace
  exact mem_chart_source _ z
example [Fintype I] (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    let B := actualRawFiniteHalfspaceKernelZeroManifold Gamma normal bounds Z0 R0 h0 P hCompact hCharts hP hPrimitive
    letI := B.chartedSpace
    IsManifold 𝓘(ℝ,ActualKernelLevelModel Gamma normal S0.indices) ∞ (ActualOriginalKernelZeroLevel Gamma normal bounds S0.indices) := by
  dsimp only
  exact (actualRawFiniteHalfspaceKernelZeroManifold Gamma normal bounds Z0 R0 h0 P hCompact hCharts hP hPrimitive).isManifold
example : letI := (B0).chartedSpace
    letI := (B0).isManifold
    IsManifold 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) ∞ (ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) := by
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  infer_instance
example : letI := (B0).chartedSpace
    letI := (B0).isManifold
    ContMDiff 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) ∞
      (id : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices→ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) := by
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  exact contMDiff_id
end CannasHarness.KernelZeroManifoldRaw.Original
namespace CannasHarness.KernelZeroManifoldRaw.ZeroDimensional
abbrev K0 := (ContinuousLinearMap.id ℝ ℝ).ker
def singletonC (z : {x : ℝ // x=0}) : SmoothAmbientSubmersionChart (fun x : ℝ ↦ x) (ContinuousLinearMap.id ℝ ℝ) z.val :=
  smoothAmbientSubmersionChart _ _ z.val contDiff_id (hasFDerivAt_id z.val) Function.surjective_id
def singletonA (_ : {x : ℝ // x=0}) : K0≃L[ℝ]K0 := ContinuousLinearEquiv.refl ℝ K0
def singletonManifold : PredicateLevelManifold (p := fun x : ℝ ↦ x=0) (H := K0) :=
  predicateLevelManifold (fun _↦Iff.rfl) (fun _↦ContinuousLinearMap.id ℝ ℝ) singletonC singletonA
example : letI := singletonManifold.chartedSpace
    IsManifold 𝓘(ℝ,K0) ∞ {x : ℝ // x=0} := singletonManifold.isManifold
example : letI := singletonManifold.chartedSpace
    Subsingleton K0 := by
  constructor
  intro a b
  apply Subtype.ext
  have ha : a.val=0 := a.property
  have hb : b.val=0 := b.property
  exact ha.trans hb.symm
example (z : {x : ℝ // x=0}) : letI := singletonManifold.chartedSpace
    z∈(chartAt K0 z).source := by
  letI := singletonManifold.chartedSpace
  exact mem_chart_source _ z
end CannasHarness.KernelZeroManifoldRaw.ZeroDimensional
namespace CannasHarness.KernelZeroManifoldRaw.EmptyLevel
def emptyC (z : {_x : ℝ // False}) : SmoothAmbientSubmersionChart (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ→L[ℝ]ℝ) z.val := False.elim z.property
def emptyA (z : {_x : ℝ // False}) : (0 : ℝ→L[ℝ]ℝ).ker≃L[ℝ]ℝ := False.elim z.property
def emptyManifold : PredicateLevelManifold (p := fun _ : ℝ ↦ False) (H := ℝ) :=
  predicateLevelManifold (fun _↦by norm_num) (fun _↦(0 : ℝ→L[ℝ]ℝ)) emptyC emptyA
example : letI := emptyManifold.chartedSpace
    IsManifold 𝓘(ℝ,ℝ) ∞ {_x : ℝ // False} := emptyManifold.isManifold
example : IsEmpty {_x : ℝ // False} := inferInstance
end CannasHarness.KernelZeroManifoldRaw.EmptyLevel

#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedSliceInverse
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedSliceInverse_value
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedPredicateLevelChart
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedPredicateLevelChart_value
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedPredicateLevelChart_source
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedPredicateLevelChart_target
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedPredicateLevelChart_inverse_value
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedPredicateLevelChart_center_mem
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedPredicateLevelChart_center_value
#print axioms CannasHarness.Chapter29FixedPredicateLevelCharts.fixedPredicateLevelChart_transition_smooth
#print axioms CannasHarness.Chapter29OriginalKernelZeroManifold.actualKernelZeroManifoldOfRegularity
#print axioms CannasHarness.Chapter29OriginalKernelZeroManifold.actualOriginalKernelZeroManifold
#print axioms CannasHarness.Chapter29OriginalKernelZeroManifold.actualOriginalKernelZeroChartedSpace
#print axioms CannasHarness.Chapter29OriginalKernelZeroManifold.actualOriginalKernelZeroIsManifold
#print axioms CannasHarness.Chapter29OriginalKernelZeroManifold.actualRawFiniteHalfspaceKernelZeroManifold
#print axioms CannasHarness.Chapter29OriginalLevelFixedModel.actualKernelLevelModelDimension
#print axioms CannasHarness.Chapter29OriginalLevelFixedModel.actual_kernel_tangent_fixed_finrank_of_surjective
#print axioms CannasHarness.Chapter29OriginalLevelFixedModel.actualKernelTangentFixedCoordinates
#print axioms CannasHarness.Chapter29OriginalLevelFixedModel.actual_original_kernel_tangent_fixed_finrank
#print axioms CannasHarness.Chapter29OriginalLevelFixedModel.actualOriginalKernelTangentCoordinates
#print axioms CannasHarness.Chapter29PredicateLevelGlobalAtlas.predicateLevelChartedSpace
#print axioms CannasHarness.Chapter29PredicateLevelGlobalAtlas.predicateLevelIsManifold
#print axioms CannasHarness.Chapter29PredicateLevelGlobalAtlas.PredicateLevelManifold
#print axioms CannasHarness.Chapter29PredicateLevelGlobalAtlas.predicateLevelManifold
#print axioms CannasHarness.KernelZeroManifoldRaw.ZeroDimensional.singletonC
#print axioms CannasHarness.KernelZeroManifoldRaw.ZeroDimensional.singletonA
#print axioms CannasHarness.KernelZeroManifoldRaw.ZeroDimensional.singletonManifold
#print axioms CannasHarness.KernelZeroManifoldRaw.EmptyLevel.emptyC
#print axioms CannasHarness.KernelZeroManifoldRaw.EmptyLevel.emptyA
#print axioms CannasHarness.KernelZeroManifoldRaw.EmptyLevel.emptyManifold
