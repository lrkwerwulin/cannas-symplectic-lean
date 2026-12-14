import CannasHarness.Chapter30ActualFreeNativePrincipalLevel

/-! Re-express the same native smooth manifold in a continuously
linearly equivalent model. The atlas is literally the old atlas
postcomposed by the chosen continuous linear equivalence; the
identity and its inverse are smooth and the real jet is exact. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4050000
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRankOneRechart
open IsManifold

variable {E F X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable (a : E≃L[ℝ]F)

@[reducible]
def actualLinearRechartedSpace : ChartedSpace F X where
  atlas := (fun c : OpenPartialHomeomorph X E=>c.trans a.toHomeomorph.toOpenPartialHomeomorph) '' atlas E X
  chartAt x := (chartAt E x).trans a.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source E x,mem_univ _⟩
  chart_mem_atlas x := ⟨chartAt E x,chart_mem_atlas E x,rfl⟩

theorem actual_linear_recharted_isManifold [IsManifold 𝓘(ℝ,E) ∞ X] :
    letI := actualLinearRechartedSpace (X:=X) a
    IsManifold IF ∞ X := by
  letI := actualLinearRechartedSpace (X:=X) a
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
  let e := a.toHomeomorph.toOpenPartialHomeomorph
  let U := ((u.trans e).symm.trans (v.trans e)).source
  have hMap : MapsTo (a.symm : F→E) U (u.symm.trans v).source := fun _ hy=>⟨hy.1.2,hy.2.1⟩
  have h := IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I:=IE) (n:=∞) hu)
    (IsManifold.subset_maximalAtlas (I:=IE) (n:=∞) hv)
  have hNative : ContDiffOn ℝ ∞ (u.symm.trans v) (u.symm.trans v).source := by
    simpa only [contDiffPregroupoid,mfld_simps] using h.1
  change ContDiffOn ℝ ∞ ((u.trans e).symm.trans (v.trans e)) (U∩range (id : F→F))
  rw [range_id,inter_univ]
  exact a.contDiff.comp_contDiffOn (hNative.comp a.symm.contDiff.contDiffOn hMap)

theorem actual_linear_rechart_id_coords (x : X) :
    letI := actualLinearRechartedSpace (X:=X) a
    writtenInExtChartAt IE IF x (id : X→X) =ᶠ[𝓝 (chartAt E x x)] (a:E→F) := by
  letI := actualLinearRechartedSpace (X:=X) a
  filter_upwards [chart_target_mem_nhds E x] with y hy
  change a (chartAt E x ((chartAt E x).symm y))=a y
  exact congrArg a ((chartAt E x).right_inv hy)

theorem actual_linear_rechart_inv_coords (x : X) :
    letI := actualLinearRechartedSpace (X:=X) a
    writtenInExtChartAt IF IE x (id : X→X) =ᶠ[𝓝 (chartAt F x x)] (a.symm:F→E) := by
  letI := actualLinearRechartedSpace (X:=X) a
  let q := chartAt F x
  filter_upwards [chart_target_mem_nhds F x] with y hy
  change chartAt E x (q.symm y)=a.symm y
  exact a.injective ((q.right_inv hy).trans (a.apply_symm_apply y).symm)

theorem actual_linear_rechart_id_smooth :
    letI := actualLinearRechartedSpace (X:=X) a
    ContMDiff IE IF ∞ (id : X→X) := by
  letI := actualLinearRechartedSpace (X:=X) a
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id,?_⟩
  have h := (a.contDiff (n:=∞)).contDiffAt.congr_of_eventuallyEq (actual_linear_rechart_id_coords a x)
  change ContDiffWithinAt ℝ ∞ (writtenInExtChartAt IE IF x (id : X→X))
    (range (id : E→E)) (chartAt E x x)
  rw [range_id]
  exact h.contDiffWithinAt

theorem actual_linear_rechart_inv_smooth :
    letI := actualLinearRechartedSpace (X:=X) a
    ContMDiff IF IE ∞ (id : X→X) := by
  letI := actualLinearRechartedSpace (X:=X) a
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id,?_⟩
  have h := (a.symm.contDiff (n:=∞)).contDiffAt.congr_of_eventuallyEq (actual_linear_rechart_inv_coords a x)
  change ContDiffWithinAt ℝ ∞ (writtenInExtChartAt IF IE x (id : X→X))
    (range (id : F→F)) (chartAt F x x)
  rw [range_id]
  exact h.contDiffWithinAt

def actualLinearRechartDiffeomorph :
    letI := actualLinearRechartedSpace (X:=X) a
    Diffeomorph IE IF X X ∞ := by
  letI := actualLinearRechartedSpace (X:=X) a
  exact { toEquiv := Equiv.refl X
          contMDiff_toFun := actual_linear_rechart_id_smooth (X:=X) a
          contMDiff_invFun := actual_linear_rechart_inv_smooth (X:=X) a }

theorem actual_linear_rechart_mfderiv (x : X) :
    letI := actualLinearRechartedSpace (X:=X) a
    (mfderiv IE IF (actualLinearRechartDiffeomorph (X:=X) a) x : E→L[ℝ]F)=a.toContinuousLinearMap := by
  letI := actualLinearRechartedSpace (X:=X) a
  change (mfderiv IE IF (id : X→X) x : E→L[ℝ]F)=_
  have h : HasMFDerivAt IE IF (id : X→X) x a.toContinuousLinearMap := by
    refine ⟨continuousAt_id,?_⟩
    have hD := a.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      (actual_linear_rechart_id_coords a x)
    change HasFDerivWithinAt (writtenInExtChartAt IE IF x (id : X→X) : E→F)
      (a.toContinuousLinearMap : E→L[ℝ]F) (range (id : E→E)) (chartAt E x x)
    rw [range_id]
    exact hD.hasFDerivWithinAt
  exact h.mfderiv

#print axioms actualLinearRechartedSpace
#print axioms actual_linear_recharted_isManifold
#print axioms actualLinearRechartDiffeomorph
#print axioms actual_linear_rechart_mfderiv
end CannasHarness.Smooth.Ch30ActualRankOneRechart
