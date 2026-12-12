import CannasHarness.CodexAIGCMomentMaps

/-! The literal common kernel of the original action, as a closed
subgroup with the unchanged subspace topology. Individual stabilizers
are not substituted for the global kernel. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualAffineSupport

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def actualGlobalSmoothActionKernel (ψ : SmoothAction D G E M) : Subgroup G :=
  ⨅ p : M, ψ.stabilizer p

@[simp] theorem actual_mem_global_smooth_action_kernel (ψ : SmoothAction D G E M) (g : G) :
    g ∈ actualGlobalSmoothActionKernel ψ ↔ ∀ p, ψ.action g p = p := by
  rw [actualGlobalSmoothActionKernel, Subgroup.mem_iInf]
  rfl

theorem actual_global_smooth_action_kernel_carrier (ψ : SmoothAction D G E M) :
    (actualGlobalSmoothActionKernel ψ : Set G) = {g | ∀ p, ψ.action g p = p} :=
  Set.ext (actual_mem_global_smooth_action_kernel ψ)

theorem actual_global_smooth_action_kernel_closed [T2Space M] (ψ : SmoothAction D G E M) :
    IsClosed (actualGlobalSmoothActionKernel ψ : Set G) := by
  rw [actualGlobalSmoothActionKernel, Subgroup.coe_iInf]
  apply isClosed_iInter
  intro p
  change IsClosed {g : G | ψ.action g p = p}
  exact isClosed_eq (ψ.smooth.continuous.comp (continuous_id.prodMk continuous_const))
    continuous_const

theorem actual_global_smooth_action_kernel_finite_iff_discrete
    [T1Space G] [CompactSpace G] [T2Space M] (ψ : SmoothAction D G E M) :
    Finite (actualGlobalSmoothActionKernel ψ) ↔ DiscreteTopology (actualGlobalSmoothActionKernel ψ) := by
  constructor
  · intro hf
    letI : Finite (actualGlobalSmoothActionKernel ψ) := hf
    infer_instance
  · intro hd
    letI : DiscreteTopology (actualGlobalSmoothActionKernel ψ) := hd
    letI : CompactSpace (actualGlobalSmoothActionKernel ψ) :=
      isCompact_iff_compactSpace.mp (actual_global_smooth_action_kernel_closed ψ).isCompact
    exact finite_of_compact_of_discrete

#print axioms actual_mem_global_smooth_action_kernel
#print axioms actual_global_smooth_action_kernel_carrier
#print axioms actual_global_smooth_action_kernel_closed
#print axioms actual_global_smooth_action_kernel_finite_iff_discrete
end CannasHarness.Smooth.Ch30ActualAffineSupport
