import CannasHarness.NativeComponentCover

noncomputable section
open Set Topology
namespace CannasHarness.NativeOneSheet
open NativeRefinedPatches NativeComponentSheets NativeComponentCover
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A based continuous section of a covering with connected total space
is also a left inverse, by uniqueness of lifts. -/
theorem leftInverse_of_based_section [PreconnectedSpace X]
    {p : X → Y} (hp : IsCoveringMap p) {s : Y → X} (hs : Continuous s)
    (hr : Function.RightInverse s p) (x₀ : X) (h₀ : s (p x₀) = x₀) :
    Function.LeftInverse s p := by
  have he : p ∘ (s ∘ p) = p ∘ id := funext fun x => hr (p x)
  have h := hp.eq_of_comp_eq (hs.comp hp.continuous) continuous_id he x₀ h₀
  exact congr_fun h

/-- For the actual quotient by connected components of fibers, a based
section therefore yields connectedness of every nonempty fiber. -/
theorem connected_fiber_of_based_section
    [CompactSpace X] [T2Space X] [ConnectedSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f) (hB : HasFiberChartBasis f)
    {s : Y → Components f} (hs : Continuous s)
    (hr : Function.RightInverse s (base f)) (a : Components f) (ha : s (base f a) = a)
    (y : Y) (hy : (f ⁻¹' {y}).Nonempty) : IsConnected (f ⁻¹' {y}) := by
  letI := connectedSpace_components f
  exact isConnected_fiber_of_injective_base
    (leftInverse_of_based_section (base_isCoveringMap hf ho hB) hs hr a ha).injective y hy

end CannasHarness.NativeOneSheet
