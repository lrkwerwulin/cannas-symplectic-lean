import CannasHarness.Chapter30ActualFiniteStabilizerNativeChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold BigOperators
namespace CannasActualFiniteStabilizerAudit
open CannasHarness.Smooth.Ch30FiniteStabilizerChart
open CannasHarness.Smooth.Ch30NativeOpenInverse

section Finite
variable {G E M : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction G M]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_literal_weighted_average_native_chart
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (ha : ∀ a : MulAction.stabilizer G p,ContMDiff IE IE ∞ (fun x : M=>a.val • x)) :
    ∃ C : PartialDiffeomorph IE IE M E ∞,p∈C.source ∧ C p=0 ∧
      HasMFDerivAt IE IE C p (ContinuousLinearMap.id ℝ E) ∧
      ∀ x∈C.source,C x=(Fintype.card (MulAction.stabilizer G p):ℝ)⁻¹ •
        ∑ a : MulAction.stabilizer G p,
          (mfderiv IE IE (fun z : M=>(a⁻¹).val • z) p : E→L[ℝ]E)
            (extChartAt IE p (a.val • x)-extChartAt IE p p) := by
  obtain ⟨C,hp,h0,hL,hJ,_,_⟩ := exists_actual_finite_stabilizer_native_chart p ha
  exact ⟨C,hp,h0,hJ,fun _ hx=>hL hx⟩

theorem raw_original_fixed_points_are_linear_in_this_chart
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (ha : ∀ a : MulAction.stabilizer G p,ContMDiff IE IE ∞ (fun x : M=>a.val • x)) :
    ∃ C : PartialDiffeomorph IE IE M E ∞,p∈C.source ∧
      ∀ (a : MulAction.stabilizer G p) x, x∈C.source →
        (a.val • x=x ↔ (mfderiv IE IE (fun z : M=>a.val • z) p : E→L[ℝ]E) (C x)=C x) := by
  obtain ⟨C,hp,_,_,_,hC,_⟩ := exists_actual_finite_stabilizer_native_chart p ha
  refine ⟨C,hp,fun a x hx=>?_⟩
  have h := hC a x hx
  change a.val • x=x ↔ actualStabilizerNativeJet p a (C x)=C x
  rw [←h.2]
  exact ⟨congrArg (fun y : M=>C y),fun he=>C.toPartialEquiv.injOn h.1 hx he⟩

theorem raw_actual_inverse_is_equivariant_together_with_target
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (ha : ∀ a : MulAction.stabilizer G p,ContMDiff IE IE ∞ (fun x : M=>a.val • x)) :
    ∃ C : PartialDiffeomorph IE IE M E ∞,p∈C.source ∧ 0∈C.target ∧
      ∀ (a : MulAction.stabilizer G p) v, v∈C.target →
        let w := (mfderiv IE IE (fun z : M=>a.val • z) p : E→L[ℝ]E) v
        w∈C.target ∧ C.symm w=a.val • C.symm v := by
  obtain ⟨C,hp,h0,_,_,_,hInv⟩ := exists_actual_finite_stabilizer_native_chart p ha
  exact ⟨C,hp,h0 ▸ C.map_source hp,hInv⟩
end Finite

section GeneralOpen
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem raw_native_open_neighborhood_of_genuinely_invertible_jet
    (f : M→N) (U : Set M) (hU : IsOpen U) (p : M) (hp : p∈U)
    (hS : ContMDiffOn IE IF ∞ f U) (L : E≃L[ℝ]F)
    (hD : HasMFDerivAt IE IF f p L.toContinuousLinearMap) :
    IsLocalDiffeomorphAt IE IF ∞ f p := by
  obtain ⟨C,hC,_,hEq⟩ := exists_actual_native_open_partial_inverse f hU hp hS L hD
  exact ⟨C,hC,hEq.symm⟩
end GeneralOpen

#print axioms raw_literal_weighted_average_native_chart
#print axioms raw_original_fixed_points_are_linear_in_this_chart
#print axioms raw_actual_inverse_is_equivariant_together_with_target
#print axioms raw_native_open_neighborhood_of_genuinely_invertible_jet
end CannasActualFiniteStabilizerAudit
