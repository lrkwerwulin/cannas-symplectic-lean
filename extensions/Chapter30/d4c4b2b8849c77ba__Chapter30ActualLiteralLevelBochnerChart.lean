import CannasHarness.Chapter30ActualSeparatedIsotropyBochnerChart
import CannasHarness.Chapter30ActualOriginalPhaseSliceActionPreservesForm

/-! Apply the finite-isotropy linearization to the literal moment
level with its existing native smooth atlas and same inherited
action. Smoothness of the action and the actual signed slice form
are taken from the verified original level supplier, not assumed
as new inputs to the original-window conclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLevelIsotropyLinearization
open Ch30ActualSliceLevelAtlas Ch30ActualFiniteLevelSliceAction

variable {H K E X M V : Type*} [Group H] [MulAction H X]
  [TopologicalSpace X] [TopologicalSpace M]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
local notation "IK" => 𝓘(ℝ,K)

def ActualLiteralLevelSeparatedIsotropyChart (m : X→V) (c : V) (s : X→M) (η : Form E M 2) : Prop :=
  ∃ (hInv : ∀ (a : H) (x : X),m (a•x)=m x)
    (A : ChartedSpace K (ActualNativeFixedLevel m c)),
    letI := A
    letI := actualNativeFixedLevelMulAction m c hInv
    ∃ hA : IsManifold IK ∞ (ActualNativeFixedLevel m c),
      letI := hA
      ∃ β : SymplecticForm K (ActualNativeFixedLevel m c),
        β.form=Form.pullback (E:=K) (s∘(Subtype.val : ActualNativeFixedLevel m c→X)) η ∧
        (∀ a : H,ContMDiff IK IK ∞ (fun u : ActualNativeFixedLevel m c=>a•u)) ∧
        ∀ x : ActualNativeFixedLevel m c,Nonempty (ActualSeparatedIsotropyLinearization H K x)

theorem actual_literal_level_separated_isotropy_chart [T2Space X] [Finite H]
    (m : X→V) (c : V) (s : X→M) (η : Form E M 2)
    (hL : ActualNativeLevelSlicePreservingForm (H:=H) (K:=K) m c s η) :
    ActualLiteralLevelSeparatedIsotropyChart (H:=H) (K:=K) m c s η := by
  obtain ⟨hInv,A,hA,β,hβ,hT⟩ := hL
  letI := A
  letI := hA
  letI := actualNativeFixedLevelMulAction m c hInv
  have hs (a : H) : ContMDiff IK IK ∞ (fun u : ActualNativeFixedLevel m c=>a•u) := by
    obtain ⟨T,hEq,_⟩ := hT a
    exact hEq ▸ T.contMDiff
  letI : ContinuousConstSMul H (ActualNativeFixedLevel m c) := ⟨fun a=>(hs a).continuous⟩
  exact ⟨hInv,A,hA,β,hβ,hs,fun x=>exists_actual_separated_isotropy_linearization x (fun a=>hs a.val)⟩

#print axioms actual_literal_level_separated_isotropy_chart
end CannasHarness.Smooth.Ch30ActualLevelIsotropyLinearization
