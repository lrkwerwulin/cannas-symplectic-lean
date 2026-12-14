import CannasHarness.Chapter24ActualNormalizedNoetherCorrespondence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch21RealAction
  CannasHarness.Smooth.Ch24ActualNoetherFiber

namespace CannasChapter24NoetherRaw
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem literal_potential_fiber_for_actual_complete_flows [T2Space M]
    (w : SymplecticForm E M) (A B : RealActions E M)
    (f g : M → ℝ) (hf : ContMDiff IM IR ∞ f) (hg : ContMDiff IM IR ∞ g)
    (hA : ∀ p v, Form.eval₂ w.form p (mfderiv IR IM (fun t : ℝ => atTime A t p) 0 (1:ℝ)) v =
      mfderiv IM IR f p v)
    (hB : ∀ p v, Form.eval₂ w.form p (mfderiv IR IM (fun t : ℝ => atTime B t p) 0 (1:ℝ)) v =
      mfderiv IM IR g p v) :
    A = B ↔ IsLocallyConstant (fun p => f p - g p) :=
  sameNativeCompleteFlow_iff_locallyConstant hf hg hA hB

theorem literal_normalized_complete_noether_correspondence [T2Space M] [PreconnectedSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (b : M) :
    let R := fun (A : RealActions E M) (f : M → ℝ) =>
      ContMDiff IM IR ∞ f ∧ (∀ (g : G) (x : M), f (ψ.action g x) = f x) ∧
      ∀ p v, Form.eval₂ w.form p (mfderiv IR IM (fun t : ℝ => atTime A t p) 0 (1:ℝ)) v =
        mfderiv IM IR f p v
    let P := fun (A : RealActions E M) => ∀ t x, μ (atTime A t x) = μ x
    ∃ e : {f : M → ℝ // f b = 0 ∧ ∃ A : RealActions E M, P A ∧ R A f} ≃
      {A : RealActions E M // P A ∧ ∃ f, R A f},
      ∀ f, R (e f).val f.val := by
  refine ⟨normalizedPotential_actualSymmetryEquiv ψ w μ b,?_⟩
  exact actualSymmetry_spec_of_potential ψ w μ b

theorem literal_unnormalized_noether_identity_counterexample
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (b : M) :
    ∃ A : RealActions E M, (∀ t x, atTime A t x = x) ∧
      InvariantPotential ψ w A (fun _ => 0) ∧ InvariantPotential ψ w A (fun _ => 1) ∧
      (fun _ : M => (0:ℝ)) ≠ fun _ : M => 1 :=
  ⟨identityRealAction E M,identityRealAction_atTime,
    identityRealAction_has_every_constant_potential ψ w 0,
    identityRealAction_has_every_constant_potential ψ w 1,fun h => zero_ne_one (congrFun h b)⟩

#print axioms literal_potential_fiber_for_actual_complete_flows
#print axioms literal_normalized_complete_noether_correspondence
#print axioms literal_unnormalized_noether_identity_counterexample
end CannasChapter24NoetherRaw
