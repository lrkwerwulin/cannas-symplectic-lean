import CannasHarness.Chapter30ActualNativeFixedLevelSmoothLift

/-! Restrict the same action, by its actual moment invariance, to
the literal smooth fixed level. Each restricted element and the
element of the inverse group are genuine native smooth maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
open Ch30ActualSliceLevelAtlas

section Action
variable {H X F : Type*} [Group H] [MulAction H X]

@[reducible]
def actualNativeFixedLevelMulAction (m : X→F) (c : F)
    (hInv : ∀ (a : H) (x : X),m (a•x)=m x) :
    MulAction H (ActualNativeFixedLevel m c) where
  smul a x := ⟨a•x.val,(hInv a x.val).trans x.property⟩
  one_smul x := Subtype.ext (one_smul H x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)

theorem actual_native_fixed_level_action_val (m : X→F) (c : F)
    (hInv : ∀ (a : H) (x : X),m (a•x)=m x) (a : H) (x : ActualNativeFixedLevel m c) :
    letI := actualNativeFixedLevelMulAction m c hInv
    (a•x).val=a•x.val := rfl
end Action

variable {H B F K X : Type*} [Group H] [MulAction H X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
local notation "IB" => 𝓘(ℝ,B)
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)

theorem actual_native_fixed_level_action_smooth
    (m : X→F) (hm : ContMDiff IB IF ∞ m) (c : F)
    (hRank : ∀ x : ActualNativeFixedLevel m c,Surjective (mfderiv IB IF m x.val : B→L[ℝ]F))
    (hDim : ∀ _x : ActualNativeFixedLevel m c,
      Module.finrank ℝ B=Module.finrank ℝ F+Module.finrank ℝ K)
    (hInv : ∀ (a : H) (x : X),m (a•x)=m x)
    (hSm : ∀ a : H,ContMDiff IB IB ∞ (fun x : X=>a•x)) (a : H) :
    letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
    letI := actualNativeFixedLevelMulAction m c hInv
    ContMDiff IK IK ∞ (fun x : ActualNativeFixedLevel m c=>a•x) := by
  letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
  letI := actualNativeFixedLevelMulAction m c hInv
  let j : ActualNativeFixedLevel m c→X := fun x=>a•x.val
  have hj : ContMDiff IK IB ∞ j :=
    (hSm a).comp (actual_native_fixed_level_inclusion_smooth m hm c hRank hDim)
  have h (x : ActualNativeFixedLevel m c) : m (j x)=c := (hInv a x.val).trans x.property
  exact actual_native_fixed_level_smooth_lift m hm c hRank hDim j hj h

def actualNativeFixedLevelActionDiffeomorph
    (m : X→F) (hm : ContMDiff IB IF ∞ m) (c : F)
    (hRank : ∀ x : ActualNativeFixedLevel m c,Surjective (mfderiv IB IF m x.val : B→L[ℝ]F))
    (hDim : ∀ _x : ActualNativeFixedLevel m c,
      Module.finrank ℝ B=Module.finrank ℝ F+Module.finrank ℝ K)
    (hInv : ∀ (a : H) (x : X),m (a•x)=m x)
    (hSm : ∀ a : H,ContMDiff IB IB ∞ (fun x : X=>a•x)) (a : H) :
    letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
    Diffeomorph IK IK (ActualNativeFixedLevel m c) (ActualNativeFixedLevel m c) ∞ := by
  letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
  letI := actualNativeFixedLevelMulAction m c hInv
  exact
    { toEquiv := MulAction.toPerm a
      contMDiff_toFun := actual_native_fixed_level_action_smooth m hm c hRank hDim hInv hSm a
      contMDiff_invFun := actual_native_fixed_level_action_smooth m hm c hRank hDim hInv hSm a⁻¹ }

#print axioms actual_native_fixed_level_action_val
#print axioms actual_native_fixed_level_action_smooth
#print axioms actualNativeFixedLevelActionDiffeomorph
end CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
