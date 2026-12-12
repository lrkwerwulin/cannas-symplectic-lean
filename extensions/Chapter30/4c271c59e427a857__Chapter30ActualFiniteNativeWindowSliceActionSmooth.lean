import CannasHarness.Chapter30ActualRegularBookNativeFiniteOrbitWindow

/-! The actual finite stabilizer action from the equivariant
transverse chart acts smoothly on the genuine transverse kernel
slice, and on the two actual invariant open restrictions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
open Ch30FiniteStabilizerChart Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow

section KernelSlice

variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]

theorem actual_finite_transverse_action_point_native_smooth
    {p : M} (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p)
    (h : MulAction.stabilizer G p) :
    ContMDiff 𝓘(ℝ,A.normal) 𝓘(ℝ,A.normal) ∞ (A.actionPoint h) := by
  let P : A.normal→L[ℝ]E := (actualStabilizerNativeJet p h).comp A.normal.subtypeL
  let L : A.normal→L[ℝ]A.normal := P.codRestrict A.normal (fun x=>by
    change A.projection (actualStabilizerNativeJet p h (x:E))=0
    exact (DFunLike.congr_fun (A.projection_invariant h) (x:E)).trans x.property)
  apply (ContMDiff.subtypeVal_comp_iff A.slice (A.actionPoint h)).mp
  change ContMDiff 𝓘(ℝ,A.normal) 𝓘(ℝ,A.normal) ∞ (L∘(Subtype.val : A.slice→A.normal))
  exact L.contMDiff.comp contMDiff_subtype_val

end KernelSlice

section Restrict
variable {G B X : Type*} [Group G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
local notation "IB" => 𝓘(ℝ,B)

theorem actual_invariant_open_slice_action_native_smooth
    (H : Subgroup G) [MulAction H X]
    (hS : ∀ a : H,ContMDiff IB IB ∞ (fun x : X=>a•x))
    (V : Opens X) (hV : ∀ (a : H) x,a•x∈V ↔ x∈V) :
    letI := actualRestrictedSliceAction H (V:Set X) hV
    ∀ a : H,ContMDiff IB IB ∞ (fun x : V=>a•x) := by
  letI := actualRestrictedSliceAction H (V:Set X) hV
  change ∀ a : H,ContMDiff IB IB ∞ (fun x : V=>a•x)
  intro a
  apply (ContMDiff.subtypeVal_comp_iff V (fun x : V=>a•x)).mp
  exact (hS a).comp contMDiff_subtype_val

theorem actual_two_invariant_open_slice_actions_native_smooth
    (H : Subgroup G) [MulAction H X]
    (hS : ∀ a : H,ContMDiff IB IB ∞ (fun x : X=>a•x))
    (V : Opens X) (hV : ∀ (a : H) x,a•x∈V ↔ x∈V) :
    letI := actualRestrictedSliceAction H (V:Set X) hV
    ∀ (W : Opens V) (hW : ∀ (a : H) (x : V),a•x∈W ↔ x∈W),
      letI : ChartedSpace B W := actualNativeTwoOpenLevelsChart (E:=B) V W
      letI := actualRestrictedSliceAction H (W:Set V) hW
      ∀ a : H,ContMDiff IB IB ∞ (fun x : W=>a•x) := by
  letI := actualRestrictedSliceAction H (V:Set X) hV
  change ∀ (W : Opens V) (hW : ∀ (a : H) (x : V),a•x∈W ↔ x∈W),
    letI : ChartedSpace B W := actualNativeTwoOpenLevelsChart (E:=B) V W
    letI := actualRestrictedSliceAction H (W:Set V) hW
    ∀ a : H,ContMDiff IB IB ∞ (fun x : W=>a•x)
  intro W hW
  exact actual_invariant_open_slice_action_native_smooth H
    (actual_invariant_open_slice_action_native_smooth H hS V hV) W hW

end Restrict
#print axioms actual_finite_transverse_action_point_native_smooth
#print axioms actual_invariant_open_slice_action_native_smooth
#print axioms actual_two_invariant_open_slice_actions_native_smooth
end CannasHarness.Smooth.Ch30ActualFiniteLevelSliceAction
