import CannasHarness.Chapter30ActualFiniteNativeWindowSliceActionSmooth

/-! For the actual original finite-transverse chart, the doubly
restricted stabilizer action is genuinely native smooth and its
physical slice map is equivariant for the same stabilizer element. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
open Ch30FiniteStabilizerChart Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow

variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]

theorem actual_original_window_finite_slice_action_data
    {p : M} (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p)
    (hS : ∀ a : MulAction.stabilizer G p,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : M=>a.val•x)) :
    letI := A.nativeAction hS
    ∀ (V : Opens A.slice) (hV : ∀ (a : MulAction.stabilizer G p) x,a•x∈V ↔ x∈V),
      letI := actualRestrictedSliceAction (MulAction.stabilizer G p) (V:Set A.slice) hV
      ∀ (W : Opens V) (hW : ∀ (a : MulAction.stabilizer G p) (x : V),a•x∈W ↔ x∈W),
        letI := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
        letI := actualRestrictedSliceAction (MulAction.stabilizer G p) (W:Set V) hW
        (∀ a : MulAction.stabilizer G p,ContMDiff 𝓘(ℝ,A.normal) 𝓘(ℝ,A.normal) ∞ (fun x : W=>a•x)) ∧
          ∀ (a : MulAction.stabilizer G p) (x : W),A.inclusion (a•x).val.val=a.val•A.inclusion x.val.val := by
  let H := MulAction.stabilizer G p
  letI := A.nativeAction hS
  have hK (a : H) : ContMDiff 𝓘(ℝ,A.normal) 𝓘(ℝ,A.normal) ∞ (fun x : A.slice=>a•x) :=
    actual_finite_transverse_action_point_native_smooth A a
  change ∀ (V : Opens A.slice) (hV : ∀ (a : H) x,a•x∈V ↔ x∈V),
    letI := actualRestrictedSliceAction H (V:Set A.slice) hV
    ∀ (W : Opens V) (hW : ∀ (a : H) (x : V),a•x∈W ↔ x∈W),
      letI := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
      letI := actualRestrictedSliceAction H (W:Set V) hW
      (∀ a : H,ContMDiff 𝓘(ℝ,A.normal) 𝓘(ℝ,A.normal) ∞ (fun x : W=>a•x)) ∧
        ∀ (a : H) (x : W),A.inclusion (a•x).val.val=a.val•A.inclusion x.val.val
  intro V hV
  letI := actualRestrictedSliceAction H (V:Set A.slice) hV
  change ∀ (W : Opens V) (hW : ∀ (a : H) (x : V),a•x∈W ↔ x∈W),
    letI := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
    letI := actualRestrictedSliceAction H (W:Set V) hW
    (∀ a : H,ContMDiff 𝓘(ℝ,A.normal) 𝓘(ℝ,A.normal) ∞ (fun x : W=>a•x)) ∧
      ∀ (a : H) (x : W),A.inclusion (a•x).val.val=a.val•A.inclusion x.val.val
  intro W hW
  exact ⟨actual_two_invariant_open_slice_actions_native_smooth H hK V hV W hW,
    fun a x=>A.inclusion_equivariant a x.val.val⟩

#print axioms actual_original_window_finite_slice_action_data
end CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
