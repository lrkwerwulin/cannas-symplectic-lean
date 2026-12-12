import CannasHarness.Chapter30ActualLiteralPhaseProductLevel

/-! The product model is the actual normed self model. Its true
inclusion jet on a pure first or second vector is the jet of the
literal corresponding coordinate slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualProductLevelForm
open Ch30ActualCoverLiouville Ch30ActualSliceLevelAtlas

variable {G D B K X E N Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IT" => 𝓘(ℝ,D×K)
local notation "IE" => 𝓘(ℝ,E)

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ N] in
theorem actual_phase_product_level_snd_jet
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (p : G×ActualNativeFixedLevel m c) :
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    (mfderiv IT IK (Prod.snd : G×ActualNativeFixedLevel m c→ActualNativeFixedLevel m c) p :
      (D×K)→L[ℝ]K)=ContinuousLinearMap.snd ℝ D K := by
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  rw [modelWithCornersSelf_prod]
  exact (hasMFDerivAt_snd (I:=ID) (I':=IK) p).mfderiv

theorem actual_phase_product_level_inclusion_coordinate_jets
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (g : G) (x : ActualNativeFixedLevel m c) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    let a := actualPhaseProductLevelInclusion (G:=G) m c
    let L : (D×K)→L[ℝ]E := mfderiv IT IE a (g,x)
    (∀ u : D,L (u,0)=(mfderiv ID IE (fun t : G=>a (t,x)) g : D→L[ℝ]E) u) ∧
    (∀ v : K,L (0,v)=(mfderiv IK IE (fun y : ActualNativeFixedLevel m c=>a (g,y)) x : K→L[ℝ]E) v) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  let a := actualPhaseProductLevelInclusion (G:=G) m c
  let L : (D×K)→L[ℝ]E := mfderiv IT IE a (g,x)
  have hA : HasMFDerivAt IT IE a (g,x) L :=
    ((actual_product_level_inclusion_smooth m c hi q hq).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁ : HasMFDerivAt ID IT (fun t : G=>(t,x)) g
      ((ContinuousLinearMap.id ℝ D).prod (0:D→L[ℝ]K)) := by
    rw [modelWithCornersSelf_prod]
    exact (hasMFDerivAt_id (I:=ID) g).prodMk (hasMFDerivAt_const (I:=ID) (I':=IK) x g)
  have h₂ : HasMFDerivAt IK IT (fun y : ActualNativeFixedLevel m c=>(g,y)) x
      ((0:K→L[ℝ]D).prod (ContinuousLinearMap.id ℝ K)) := by
    rw [modelWithCornersSelf_prod]
    exact (hasMFDerivAt_const (I:=IK) (I':=ID) g x).prodMk (hasMFDerivAt_id (I:=IK) x)
  exact ⟨fun u=>(DFunLike.congr_fun (hA.comp g h₁).mfderiv u).symm,
    fun v=>(DFunLike.congr_fun (hA.comp x h₂).mfderiv v).symm⟩

#print axioms actual_phase_product_level_snd_jet
#print axioms actual_phase_product_level_inclusion_coordinate_jets
end CannasHarness.Smooth.Ch30ActualProductLevelForm
