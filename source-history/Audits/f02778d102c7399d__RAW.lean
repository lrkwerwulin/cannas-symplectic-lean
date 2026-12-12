import CannasHarness.Chapter25ActualHW19DiagonalMoment

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff CannasHarness.Smooth.Ch25HW19
open CannasHarness.Smooth CannasHarness.Smooth.Ch25HW19
namespace CannasHW19OriginalGate

variable {D G E M F N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem actual_book_diagonal_action_and_sum
    (ψ : SmoothAction D G E M) (φ : SmoothAction D G F N)
    (w : SymplecticForm E M) (η : SymplecticForm F N)
    (μ : M → D →L[ℝ] ℝ) (ν : N → D →L[ℝ] ℝ)
    (hs : ψ.IsSymplectic w) (ht : φ.IsSymplectic η)
    (hμ : IsMomentMap ψ w μ) (hν : IsMomentMap φ η ν) :
    let A := actualDiagonalAction ψ φ
    let W := actualProductSymplectic w η
    (∀ (g : G) (p : M × N), A.action g p = (ψ.action g p.1, φ.action g p.2)) ∧
    W.form = (Form.pullback (E := E × F) (@Prod.fst M N) w.form +
      Form.pullback (E := E × F) (@Prod.snd M N) η.form) ∧
    W.form.IsSymplectic ∧ A.IsHamiltonian W ∧
    IsMomentMap A W (fun p : M × N => μ p.1 + ν p.2) := by
  obtain ⟨hA,hM⟩ := actualDiagonalHamiltonianWithSum hs ht hμ hν
  exact ⟨fun _ _ => rfl,rfl,(actualProductSymplectic w η).isSymplectic,⟨hA,_,hM⟩,hM⟩

theorem actual_book_signed_differential_on_each_product_tangent
    {ψ : SmoothAction D G E M} {φ : SmoothAction D G F N}
    {w : SymplecticForm E M} {η : SymplecticForm F N}
    {μ : M → D →L[ℝ] ℝ} {ν : N → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) (hν : IsMomentMap φ η ν)
    (X : TangentSpace 𝓘(ℝ,D) (1 : G)) (p : M × N) (v : E × F) :
    mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,ℝ) (fun q : M × N => μ q.1 X + ν q.2 X) p v =
    Form.eval₂ (actualProductSymplectic w η).form p
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E × F)
        (fun g : G => (ψ.action g p.1, φ.action g p.2)) 1 X) v :=
  (actualDiagonalSum_isMomentMap hμ hν).hamiltonian X p v

theorem actual_book_diagonal_dual_equivariance
    {ψ : SmoothAction D G E M} {φ : SmoothAction D G F N}
    {w : SymplecticForm E M} {η : SymplecticForm F N}
    {μ : M → D →L[ℝ] ℝ} {ν : N → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) (hν : IsMomentMap φ η ν)
    (g : G) (p : M × N) (X : TangentSpace 𝓘(ℝ,D) (1 : G)) :
    μ (ψ.action g p.1) X + ν (φ.action g p.2) X =
    (μ p.1 + ν p.2) (adjointAtOne g⁻¹ X) :=
  (actualDiagonalSum_isMomentMap hμ hν).equivariant g p X

#print axioms actual_book_diagonal_action_and_sum
#print axioms actual_book_signed_differential_on_each_product_tangent
#print axioms actual_book_diagonal_dual_equivariance
end CannasHW19OriginalGate
