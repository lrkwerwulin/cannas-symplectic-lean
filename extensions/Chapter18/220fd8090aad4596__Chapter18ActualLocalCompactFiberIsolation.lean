import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Localize a single compact relatively open component of one fibre
without requiring global properness or compactness of any other
component. A true compact neighbourhood in the original ambient
space is chosen, and the image of its compact frontier misses the
central value, giving a common open value ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Topology TopologicalSpace Function
namespace CannasHarness.Smooth.Ch18JointRegular

variable {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X] [PseudoMetricSpace Y] [T2Space Y]

/-- All compact inverse images over the value ball are compact in the
actual isolated neighbourhood. Properness is therefore local to the
selected branch. The compact frontier is proved to avoid the ball. -/
theorem actualLocalCompactFiberIsolation
    (f : X→Y) (hf : Continuous f) (c : Y) (K V : Set X)
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K⊆V)
    (hRel : ∃ S : Set X, IsOpen S ∧ S ∩ f ⁻¹' ({c}:Set Y)=K) :
    ∃ O : Set X, IsOpen O ∧ K⊆O ∧ closure O⊆V ∧ IsCompact (closure O) ∧
      O ∩ f ⁻¹' ({c}:Set Y)=K ∧
      ∃ ε > (0:ℝ), Disjoint (Metric.ball c ε) (f '' frontier O) ∧
        (∀ L ⊆ Metric.ball c ε, O ∩ f ⁻¹' L=closure O ∩ f ⁻¹' L) ∧
        ∀ L ⊆ Metric.ball c ε, IsCompact L → IsCompact (O ∩ f ⁻¹' L) := by
  obtain ⟨S,hS,hS₀⟩ := hRel
  have hKS : K⊆S := fun x hx => (show x∈S ∩ f ⁻¹' ({c}:Set Y) by rw [hS₀]; exact hx).1
  have hKf : K⊆f ⁻¹' ({c}:Set Y) := fun x hx =>
    (show x∈S ∩ f ⁻¹' ({c}:Set Y) by rw [hS₀]; exact hx).2
  obtain ⟨O,hO,hKO,hOcl,hC⟩ :=
    exists_open_between_and_isCompact_closure hK (hV.inter hS) (fun _ hx => ⟨hKV hx,hKS hx⟩)
  have hO₀ : O ∩ f ⁻¹' ({c}:Set Y)=K := by
    apply Subset.antisymm
    · intro x hx
      rw [←hS₀]
      exact ⟨(hOcl (subset_closure hx.1)).2,hx.2⟩
    · exact fun _ hx => ⟨hKO hx,hKf hx⟩
  have hBc : IsCompact (frontier O) := hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hBC : c∉f '' frontier O := by
    rintro ⟨x,hx,hfx⟩
    have hcl : x∈closure O := frontier_subset_closure hx
    have hSx := (hOcl hcl).2
    have hKx : x∈K := by
      rw [←hS₀]
      exact ⟨hSx,Set.mem_singleton_iff.mpr hfx⟩
    apply hx.2
    rw [hO.interior_eq]
    exact hKO hKx
  obtain ⟨ε,hε,hεB⟩ := Metric.isOpen_iff.mp ((hBc.image hf).isClosed.isOpen_compl) c hBC
  have hDis : Disjoint (Metric.ball c ε) (f '' frontier O) :=
    Set.disjoint_left.mpr fun _ hx => hεB hx
  have hL (L : Set Y) (hL : L⊆Metric.ball c ε) : O ∩ f ⁻¹' L=closure O ∩ f ⁻¹' L := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨subset_closure hx.1,hx.2⟩
    · intro x hx
      refine ⟨?_,hx.2⟩
      by_contra hnx
      have hfr : x∈frontier O := ⟨hx.1,by rw [hO.interior_eq]; exact hnx⟩
      exact (hεB (hL hx.2)) ⟨x,hfr,rfl⟩
  exact ⟨O,hO,hKO,fun _ hx => (hOcl hx).1,hC,hO₀,ε,hε,hDis,hL,fun L hL' hc => by
    rw [hL L hL']
    exact hC.inter_right (hc.isClosed.preimage hf)⟩

#print axioms actualLocalCompactFiberIsolation
end CannasHarness.Smooth.Ch18JointRegular
