import CannasHarness.Chapter30ActualCrossWindowFiniteInvariantShrink

/-! The actual derivative of each action element at a common
fixed point gives the group law and a literal kernel subgroup.
Nothing presumes faithfulness of the stabilizer action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow

variable {H V L : Type*} [Group H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace L] [ChartedSpace V L]
  [MulAction H L]
local notation "IV" => 𝓘(ℝ,V)

def actualCrossWindowPointJet (u : L) (k : H) : V→L[ℝ]V :=
  mfderiv IV IV (fun x : L=>k•x) u

theorem actual_cross_window_pointJet_one (u : L) :
    actualCrossWindowPointJet (V:=V) u (1:H)=ContinuousLinearMap.id ℝ V := by
  have he : (fun x : L=>(1:H)•x)=(id : L→L) := funext (one_smul H)
  unfold actualCrossWindowPointJet
  rw [he,mfderiv_id]
  rfl

theorem actual_cross_window_pointJet_mul (u : L)
    (hs : ∀ k : H,ContMDiff IV IV ∞ (fun x : L=>k•x)) (hu : ∀ k : H,k•u=u)
    (k l : H) :
    actualCrossWindowPointJet (V:=V) u (k*l)=
      (actualCrossWindowPointJet (V:=V) u k).comp (actualCrossWindowPointJet (V:=V) u l) := by
  have he : (fun x : L=>(k*l)•x)=(fun x : L=>k•x)∘(fun x : L=>l•x) :=
    funext (mul_smul k l)
  unfold actualCrossWindowPointJet
  rw [he,mfderiv_comp u ((hs k).mdifferentiableAt (by simp))
    ((hs l).mdifferentiableAt (by simp)),hu l]

/-- The actual kernel, not a quotient of H by a presumed
ineffectivity subgroup. -/
def actualCrossWindowPointJetKernel (u : L)
    (hs : ∀ k : H,ContMDiff IV IV ∞ (fun x : L=>k•x)) (hu : ∀ k : H,k•u=u) :
    Subgroup H where
  carrier := {k | actualCrossWindowPointJet (V:=V) u k=ContinuousLinearMap.id ℝ V}
  one_mem' := actual_cross_window_pointJet_one u
  mul_mem' := by
    intro k l hk hl
    change actualCrossWindowPointJet (V:=V) u (k*l)=ContinuousLinearMap.id ℝ V
    change actualCrossWindowPointJet (V:=V) u k=ContinuousLinearMap.id ℝ V at hk
    change actualCrossWindowPointJet (V:=V) u l=ContinuousLinearMap.id ℝ V at hl
    rw [actual_cross_window_pointJet_mul u hs hu,hk,hl,ContinuousLinearMap.comp_id]
  inv_mem' := by
    intro k hk
    change actualCrossWindowPointJet (V:=V) u k=ContinuousLinearMap.id ℝ V at hk
    change actualCrossWindowPointJet (V:=V) u k⁻¹=ContinuousLinearMap.id ℝ V
    have h := actual_cross_window_pointJet_mul u hs hu k⁻¹ k
    rw [inv_mul_cancel,actual_cross_window_pointJet_one,hk,ContinuousLinearMap.comp_id] at h
    exact h.symm

theorem mem_actualCrossWindowPointJetKernel (u : L)
    (hs : ∀ k : H,ContMDiff IV IV ∞ (fun x : L=>k•x)) (hu : ∀ k : H,k•u=u) (k : H) :
    k∈actualCrossWindowPointJetKernel u hs hu ↔
      actualCrossWindowPointJet (V:=V) u k=ContinuousLinearMap.id ℝ V :=
  Iff.rfl

#print axioms actual_cross_window_pointJet_mul
#print axioms actualCrossWindowPointJetKernel
#print axioms mem_actualCrossWindowPointJetKernel
end CannasHarness.Smooth.Ch30ActualCrossWindow
