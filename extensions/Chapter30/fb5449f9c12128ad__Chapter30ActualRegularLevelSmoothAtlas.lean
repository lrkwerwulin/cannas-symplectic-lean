import CannasHarness.Chapter30ActualRegularLevelInheritedCharts

/-! The genuine smooth structure on the original regular level.
Actual transitions are coordinate-insertion, ambient smooth inverse,
ambient smooth map, and coordinate projection. Empty levels are included. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "Kmod" => ActualNativeRegularLevelModel E F
local notation "IK" => 𝓘(ℝ,Kmod)
variable (f : M→F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) (∞ : ℕ∞ω) f) (a : F)
variable (hr : ∀ p : ActualNativeRegularLevel f a, Surjective (nativeRegularLevelDerivative (E:=E) f p))

theorem actualNativeRegularLevel_transition_contDiffAt
    (p q : ActualNativeRegularLevel f a) (x : Kmod)
    (hx : x∈((actualNativeRegularLevelChart (E:=E) f hf a hr p).symm.trans
      (actualNativeRegularLevelChart (E:=E) f hf a hr q)).source) :
    ContDiffAt ℝ ∞ (fun y => actualNativeRegularLevelChart (E:=E) f hf a hr q
      ((actualNativeRegularLevelChart (E:=E) f hf a hr p).symm y)) x := by
  let A := levelAmbient (E:=E) f hf a hr p
  let B := levelAmbient (E:=E) f hf a hr q
  let J := actualLevelCoordinateInsert (E:=E) f a hr p
  let P : F×nativeRegularLevelKernel (E:=E) f q→L[ℝ]Kmod :=
    (actualRegularLevelModelEquiv (E:=E) f q (hr q)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ F (nativeRegularLevelKernel (E:=E) f q))
  let cp := actualNativeRegularLevelChart (E:=E) f hf a hr p
  let cq := actualNativeRegularLevelChart (E:=E) f hf a hr q
  have ht : J x∈A.ambient.target := by
    have ht' : x∈cp.target := hx.1
    rwa [actualNativeRegularLevelChart_target] at ht'
  have hfwd : A.ambient.symm (J x)∈B.ambient.source := by
    have hs : cp.symm x∈cq.source := hx.2
    rw [actualNativeRegularLevelChart_source] at hs
    rw [←actualNativeRegularLevelChart_inverse (E:=E) f hf a hr p x hx.1]
    exact hs
  have hA := (A.smoothInverse _ ht).contMDiffAt (A.ambient.open_target.mem_nhds ht)
  have hB := (B.smooth _ hfwd).contMDiffAt (B.ambient.open_source.mem_nhds hfwd)
  have hJ : ContMDiff IK 𝓘(ℝ,F×nativeRegularLevelKernel (E:=E) f p) ∞ J := J.contDiff.contMDiff
  have hP : ContMDiff 𝓘(ℝ,F×nativeRegularLevelKernel (E:=E) f q) IK ∞ P := P.contDiff.contMDiff
  have hFormula : ContMDiffAt IK IK ∞
      (fun y => P (B.ambient (A.ambient.symm (J y)))) x :=
    hP.contMDiffAt.comp x (hB.comp x (hA.comp x hJ.contMDiffAt))
  apply hFormula.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(cp.symm.trans cq).open_source.mem_nhds hx] with y hy
  have hYt : y∈cp.target := hy.1
  have hYs : cp.symm y∈cq.source := hy.2
  have hC := actualNativeRegularLevelChart_forward (E:=E) f hf a hr q (cp.symm y) hYs
  have hInv := actualNativeRegularLevelChart_inverse (E:=E) f hf a hr p y hYt
  change cq (cp.symm y)=P (B.ambient (A.ambient.symm (J y)))
  exact hC.trans (congrArg (fun z : M => P (B.ambient z)) hInv)

theorem actualNativeRegularLevel_isManifold :
    letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
    IsManifold IK ∞ (ActualNativeRegularLevel f a) := by
  letI := actualNativeRegularLevelChartedSpace (E:=E) f hf a hr
  apply isManifold_of_contDiffOn
  intro c d hc hd
  change c∈range (actualNativeRegularLevelChart (E:=E) f hf a hr) at hc
  change d∈range (actualNativeRegularLevelChart (E:=E) f hf a hr) at hd
  obtain ⟨p,rfl⟩ := hc
  obtain ⟨q,rfl⟩ := hd
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_def,id_eq,
    preimage_id,range_id,inter_univ]
  intro x hx
  exact (actualNativeRegularLevel_transition_contDiffAt (E:=E) f hf a hr p q x hx).contDiffWithinAt

#print axioms actualNativeRegularLevel_transition_contDiffAt
#print axioms actualNativeRegularLevel_isManifold
end CannasHarness.Smooth.Ch30BookCircle
