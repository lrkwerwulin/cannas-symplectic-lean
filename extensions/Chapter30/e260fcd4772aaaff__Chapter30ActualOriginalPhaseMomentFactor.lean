import CannasHarness.Chapter30ActualFreePhaseProductAction
import CannasHarness.CodexAIGCMomentMaps

/-! The original book Hamiltonian really factors through the slice.
Invariance follows from the actual adjoint derivative for the
commutative group, not from an assumed invariant model moment. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreePhaseReduction

variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)

theorem actual_phase_commutative_adjoint_id (a : G) (X : D) :
    adjointAtOne (D:=D) a X=X := by
  have h : (fun g : G=>a*g*a⁻¹)=(id : G→G) := by
    funext g
    exact (congrArg (fun z : G=>z*a⁻¹) (mul_comm a g)).trans (mul_inv_cancel_right g a)
  change (mfderiv ID ID (fun g : G=>a*g*a⁻¹) (1:G) : D→L[ℝ]D) X=X
  rw [h,mfderiv_id]
  rfl

section Factor

variable [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_original_phase_moment_action_invariant
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (a : G) (p : M) :
    μ (ψ.action a p)=μ p := by
  ext X
  have h := hμ.equivariant a p X
  rw [actual_phase_commutative_adjoint_id a⁻¹ X] at h
  exact h

variable {X : Type*}

theorem actual_original_phase_moment_factors
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (s : X→M) (F : G×X→M)
    (hPhase : F=fun t=>ψ.action t.1 (s t.2)) :
    μ∘F=(μ∘s)∘(Prod.snd : G×X→X) := by
  funext p
  exact (congrArg μ (congrFun hPhase p)).trans
    (actual_original_phase_moment_action_invariant ψ w μ hμ p.1 (s p.2))
end Factor

section Geometry

variable {B X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace X] [ChartedSpace B X]
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB

omit [TopologicalSpace X] in
theorem actual_original_phase_projection_equivariant
    (ψ : SmoothAction D G E M) (s : X→M) (F : G×X→M)
    (hPhase : F=fun t=>ψ.action t.1 (s t.2)) (a : G) (p : G×X) :
    F (actualPhaseLeft a p)=ψ.action a (F p) := by
  rw [hPhase]
  exact ψ.mul a p.1 (s p.2)

theorem actual_original_phase_slice_inclusion_smooth
    (ψ : SmoothAction D G E M) (s : X→M) (F : G×X→M)
    (hPhase : F=fun t=>ψ.action t.1 (s t.2)) (hF : ContMDiff IP IE ∞ F) :
    ContMDiff IB IE ∞ s := by
  let i : X→G×X := fun x=>((1:G),x)
  have hi : ContMDiff IB IP ∞ i := contMDiff_const.prodMk contMDiff_id
  have h : F∘i=s := by
    funext x
    exact (congrFun hPhase (i x)).trans (ψ.one (s x))
  rw [←h]
  exact hF.comp hi
end Geometry

#print axioms actual_phase_commutative_adjoint_id
#print axioms actual_original_phase_moment_action_invariant
#print axioms actual_original_phase_moment_factors
#print axioms actual_original_phase_projection_equivariant
#print axioms actual_original_phase_slice_inclusion_smooth
end CannasHarness.Smooth.Ch30ActualFreePhaseReduction
