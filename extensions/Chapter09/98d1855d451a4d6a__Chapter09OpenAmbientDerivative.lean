import CannasHarness.Chapter09EmbeddedLocallyClosed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09OpenAmbientDerivative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The true native tangent map of open-submanifold inclusion is the
identity on the actual tangent model. It is derived from the genuine
restricted native charts, not postulated as a transport equation. -/
theorem subtype_hasMFDerivAt (W : TopologicalSpace.Opens M) (p : W) :
    HasMFDerivAt IE IE (Subtype.val : W→M) p (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  change HasFDerivWithinAt (𝕜 := ℝ) (E := E) (F := E)
    (writtenInExtChartAt IE IE p (Subtype.val : W→M)) (ContinuousLinearMap.id ℝ E)
      (range (IE : E→E)) ((extChartAt IE p) p)
  have hchart := W.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := p)
  have htarget := (chartAt E (p:M)).open_target.mem_nhds (mem_chart_target E (p:M))
  have hcoord : (fun y : E=>(chartAt E (p:M)) ((chartAt E p).symm y : M))=ᶠ[𝓝 ((chartAt E (p:M)) (p:M))] id := by
    filter_upwards [hchart,htarget] with y hy ht
    change (chartAt E (p:M)) ((chartAt E p).symm y : M)=y
    change (chartAt E (p:M)).symm y=((chartAt E p).symm y : M) at hy
    rw [← hy]
    exact (chartAt E (p:M)).right_inv ht
  have hd := (hasFDerivAt_id (𝕜 := ℝ) ((chartAt E (p:M)) (p:M))).congr_of_eventuallyEq hcoord
  have hcenter : (chartAt E p) p=(chartAt E (p:M)) (p:M) := by
    rw [TopologicalSpace.Opens.chartAt_eq]
    rfl
  simpa only [writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,range_id,
    Function.comp_id,Function.id_comp,Function.comp_def,id_eq,hasFDerivWithinAt_univ,hcenter] using hd

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem subtype_mfderiv (W : TopologicalSpace.Opens M) (p : W) :
    (mfderiv IE IE (Subtype.val : W→M) p : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E :=
  (subtype_hasMFDerivAt W p).mfderiv

def lift (W : TopologicalSpace.Opens M) (i : N→M) (h : ∀ p,i p∈W) : N→W :=
  fun p=>⟨i p,h p⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem lift_smooth (W : TopologicalSpace.Opens M) (i : N→M) (h : ∀ p,i p∈W)
    (hi : ContMDiff IF IE ∞ i) : ContMDiff IF IE ∞ (lift W i h) :=
  (ContMDiff.subtypeVal_comp_iff W (lift W i h)).mp hi

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- Passing into a genuine ambient open preserves the literal ORIGINAL
immersion derivative, including its original tangent image. -/
theorem lift_mfderiv_eq (W : TopologicalSpace.Opens M) (i : N→M) (h : ∀ p,i p∈W)
    (hi : ContMDiff IF IE ∞ i) (p : N) :
    (mfderiv IF IE (lift W i h) p : F→L[ℝ]E)=mfderiv IF IE i p := by
  have hL := (lift_smooth W i h hi).mdifferentiableAt (x := p) (by simp)
  have hV := (subtype_hasMFDerivAt (E := E) W (lift W i h p)).mdifferentiableAt
  have hd := mfderiv_comp p hV hL
  have hd' : (mfderiv IF IE i p : F→L[ℝ]E)=
      (mfderiv IE IE (Subtype.val : W→M) (lift W i h p) : E→L[ℝ]E).comp
        (mfderiv IF IE (lift W i h) p : F→L[ℝ]E) := hd
  rw [subtype_mfderiv (E := E)] at hd'
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L : F→L[ℝ]E=>L v) hd').symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem lift_isImmersion [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (W : TopologicalSpace.Opens M) (i : N→M) (h : ∀ p,i p∈W)
    (hi : IsImmersion (E := E) (F := F) i) :
    IsImmersion (E := E) (F := F) (lift W i h) :=
  ⟨lift_smooth W i h hi.1,fun p=>by
    rw [lift_mfderiv_eq W i h hi.1 p]
    exact hi.2 p⟩

#print axioms subtype_hasMFDerivAt
#print axioms subtype_mfderiv
#print axioms lift_smooth
#print axioms lift_mfderiv_eq
#print axioms lift_isImmersion
end CannasHarness.Smooth.Ch09OpenAmbientDerivative
