import CannasHarness.Chapter30ActualNativeSliceLevelAtlas

/-! A genuine map taking values in the literal regular level lifts
smoothly to its actual native atlas. The proof uses the actual split
ambient chart at each target point, not an assumed smooth embedding
characterization or a choice of a different manifold structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
noncomputable section
open Function Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
open Ch30ActualSliceLevelAtlas

def actualNativeFixedLevelLift {P X Y : Type*} (m : X→Y) (c : Y)
    (j : P→X) (h : ∀ x,m (j x)=c) : P→ActualNativeFixedLevel m c :=
  fun x=>⟨j x,h x⟩

theorem actual_native_fixed_level_lift_coe {P X Y : Type*} (m : X→Y) (c : Y)
    (j : P→X) (h : ∀ x,m (j x)=c) :
    (Subtype.val : ActualNativeFixedLevel m c→X)∘actualNativeFixedLevelLift m c j h=j :=
  rfl

variable {B F K X P T : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [TopologicalSpace P] [ChartedSpace T P]
local notation "IB" => 𝓘(ℝ,B)
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "IT" => 𝓘(ℝ,T)

theorem actual_native_fixed_level_smooth_lift
    (m : X→F) (hm : ContMDiff IB IF ∞ m) (c : F)
    (hRank : ∀ x : ActualNativeFixedLevel m c,Surjective (mfderiv IB IF m x.val : B→L[ℝ]F))
    (hDim : ∀ _x : ActualNativeFixedLevel m c,
      Module.finrank ℝ B=Module.finrank ℝ F+Module.finrank ℝ K)
    (j : P→X) (hj : ContMDiff IT IB ∞ j) (h : ∀ x,m (j x)=c) :
    letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
    ContMDiff IT IK ∞ (actualNativeFixedLevelLift m c j h) := by
  letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
  letI : IsManifold IK ∞ (ActualNativeFixedLevel m c) :=
    actual_native_fixed_level_isManifold m hm c hRank hDim
  let l := actualNativeFixedLevelLift m c j h
  change ContMDiff IT IK ∞ l
  intro x
  let p := l x
  let a := actualNativeFixedLevelAmbientSplit m hm c hRank hDim p
  let b := chartAt K p
  have hp : p∈b.source := mem_chart_source K p
  have hx : j x∈a.source := (actual_native_fixed_level_ambient_split_spec m hm c hRank hDim p).1
  have hb : (a (j x)).2∈b.target := b.map_source hp
  have h₁ : ContMDiffAt IT IK ∞ (((Prod.snd : F×K→K)∘a)∘j) x :=
    ((actual_fixed_level_ambient_forward_smooth a).contMDiffAt (a.open_source.mem_nhds hx))
      |>.comp x (hj x)
  have h₂ : ContMDiffAt IK IK ∞ (b.symm : K→ActualNativeFixedLevel m c) (a (j x)).2 :=
    (contMDiffOn_chart_symm (I:=IK) (n:=∞)).contMDiffAt (b.open_target.mem_nhds hb)
  have hC : Continuous l := hj.continuous.subtype_mk h
  have hN : ∀ᶠ y in 𝓝 x,l y∈b.source :=
    hC.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds hp)
  exact (h₂.comp x h₁).congr_of_eventuallyEq (hN.mono fun y hy=>(b.left_inv hy).symm)

#print axioms actual_native_fixed_level_lift_coe
#print axioms actual_native_fixed_level_smooth_lift
end CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
