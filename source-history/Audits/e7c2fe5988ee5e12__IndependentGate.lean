import CannasHarness.Chapter30ActualSignedCoverReducedTangentForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualPhaseTangentReduction
open CannasHarness.Smooth.Ch30ActualFreePhaseReduction
open CannasHarness.Smooth.Ch30ActualCoverLiouville
open CannasHarness.Smooth.Ch30FiniteCoverVolume
namespace CannasNativePhaseTangentAudit

section OriginalJet
variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem raw_actual_orthogonal_of_moment_kernel_is_the_original_orbit_jet
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M)
    (hR : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD)) (u : E) :
    (∀ v : E,(mfderiv IE Iμ μ p : E→L[ℝ]TD) v=0 → Form.eval₂ w.form p u v=0) ↔
      ∃ a : D,(mfderiv ID IE (fun g : G=>ψ.action g p) (1:G) : D→L[ℝ]E) a=u :=
  actual_native_phase_moment_kernel_orthogonal_eq_orbit ψ w μ hμ p hR u

theorem raw_actual_reduced_tangent_pairing_keeps_signed_representatives_and_is_nd
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M)
    (hR : Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD)) :
    ∃ β : LinearMap.BilinForm ℝ (ActualNativePhaseReducedTangent ψ w μ hμ p),
      β.IsAlt ∧ (∀ x, (∀ y,β x y=0) → x=0) ∧
      ∀ u v : actualNativePhaseLevelJetModule (E:=E) μ p,
        β (Submodule.Quotient.mk u) (Submodule.Quotient.mk v)=
          Form.eval₂ w.form p u.val v.val :=
  ⟨actualNativePhaseReducedTangentForm ψ w μ hμ p,
    actual_native_phase_reduced_tangent_form_alternating ψ w μ hμ p,
    actual_native_phase_reduced_tangent_form_nondegenerate ψ w μ hμ p hR,
    actual_native_phase_reduced_tangent_form_on_representatives ψ w μ hμ p⟩
end OriginalJet

#print axioms raw_actual_orthogonal_of_moment_kernel_is_the_original_orbit_jet
#print axioms raw_actual_reduced_tangent_pairing_keeps_signed_representatives_and_is_nd
end CannasNativePhaseTangentAudit
