import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.CodexAIGCMomentMaps

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29NonzeroSymplecticScale
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual constant rescaling of a native symplectic form, with
nondegeneracy derived from the literal nonzero scalar. -/
def nonzeroSymplecticScale (a : ℝ) (ha : a≠0) (w : SymplecticForm E M) : SymplecticForm E M := by
  have hs := smul_smooth_closed a w.form w.isSymplectic.1 w.isSymplectic.2.1
  refine ⟨a•w.form,hs.1,hs.2,?_⟩
  intro p u hu
  apply w.isSymplectic.2.2 p u
  intro v
  have h : a*Form.eval₂ w.form p u v=0 := hu v
  exact (mul_eq_zero.mp h).resolve_left ha

theorem nonzeroSymplecticScale_form (a : ℝ) (ha : a≠0) (w : SymplecticForm E M) :
    (nonzeroSymplecticScale a ha w).form=a•w.form := rfl

theorem nonzeroSymplecticScale_eval (a : ℝ) (ha : a≠0) (w : SymplecticForm E M)
    (p : M) (u v : E) :
    Form.eval₂ (nonzeroSymplecticScale a ha w).form p u v=a*Form.eval₂ w.form p u v := rfl

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G] in
/-- The SAME actual group action preserves the explicitly scaled form. -/
theorem actualSymplecticAction_nonzeroScale (a : ℝ) (ha : a≠0) (w : SymplecticForm E M)
    (psi : SmoothAction D G E M) (hpsi : psi.IsSymplectic w) :
    psi.IsSymplectic (nonzeroSymplecticScale a ha w) := by
  intro g
  have h := congrArg (fun A : Form E M 2↦a•A) (hpsi g)
  exact h

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G] in
/-- FULL native moment-map package for simultaneous true form/moment
rescaling. In particular the native dual is not left uncalibrated. -/
theorem actualMomentMap_nonzeroScale (a : ℝ) (ha : a≠0) (w : SymplecticForm E M)
    (psi : SmoothAction D G E M) (mu : M→D→L[ℝ]ℝ) (hmu : IsMomentMap psi w mu) :
    IsMomentMap psi (nonzeroSymplecticScale a ha w) (fun p↦a•mu p) := by
  refine ⟨((a•ContinuousLinearMap.id ℝ (D→L[ℝ]ℝ)).contDiff.contMDiff.comp hmu.smooth),?_,?_⟩
  · intro X p v
    change D at X
    change E at v
    have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q : M↦mu q X) :=
      (ContinuousLinearMap.apply ℝ ℝ X).contDiff.contMDiff.comp hmu.smooth
    have hm : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M↦mu q X) p
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M↦mu q X) p) :=
      (hH.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    have hs : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M↦a*mu q X) p
        (a•mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M↦mu q X) p) := hm.const_smul a
    have hd := congrArg (fun L : E→L[ℝ]ℝ↦L v) hs.mfderiv
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M↦a*mu q X) p v=
      a*(show ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M↦mu q X) p v) at hd
    exact hd.trans (congrArg (fun r : ℝ↦a*r) (hmu.hamiltonian X p v))
  · intro g p X
    change a*mu (psi.action g p) X=a*mu p (adjointAtOne (D := D) g⁻¹ X)
    rw [hmu.equivariant]

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G] in
/-- Genuine canonical Hamiltonian action after simultaneous rescaling. -/
theorem actualHamiltonianAction_nonzeroScale (a : ℝ) (ha : a≠0) (w : SymplecticForm E M)
    (psi : SmoothAction D G E M) (hpsi : psi.IsHamiltonian w) :
    psi.IsHamiltonian (nonzeroSymplecticScale a ha w) := by
  obtain ⟨hSym,mu,hMu⟩ := hpsi
  exact ⟨actualSymplecticAction_nonzeroScale a ha w psi hSym,
    (fun p↦a•mu p),actualMomentMap_nonzeroScale a ha w psi mu hMu⟩

end CannasHarness.Chapter29NonzeroSymplecticScale
