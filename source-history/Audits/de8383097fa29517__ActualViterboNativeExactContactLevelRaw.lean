import CannasHarness.Chapter11ViterboActualContactLevelHamiltonian

open Set Metric Module
open scoped ContDiff Manifold NNReal RealInnerProductSpace
open CannasHarness.Smooth.Ch11ActualPositiveSphereRadialGraph
open CannasHarness.Smooth.Ch11ViterboActualContactLevelHamiltonian

theorem auditActualNativeExactContactLevel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (finrank ℝ E=n+1)] (r : Metric.sphere (0:E) 1→ℝ)
    (hr : ∀p,0<r p) (hR : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) (𝓘(ℝ,ℝ)) ∞ r)
    (T : ℝ) (hT : 0<T) :
    ∃ (H : E→ℝ) (p : E→E) (ell L k : ℝ≥0) (B : ℝ),
      {x : E | H x=1}=range (actualWeinsteinSphereRadialGraph r) ∧
      ContDiff ℝ ∞ H ∧ H 0=0 ∧ p 0=0 ∧
      (∀ x,HasFDerivAt H (innerSL ℝ (p x)) x) ∧
      (∀ x : E,H x=1→inner ℝ (p x) x=2) ∧
      LipschitzWith L p ∧ L<k ∧ ((k:ℝ)+(ell:ℝ)≠0) ∧
      (∀ x,‖p x-(ell:ℝ)•x‖≤B) ∧
      (∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T) ∧
      (∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(ell:ℝ)*T) := by
  obtain ⟨_,H,p,ell,L,k,B,_,_,_,h⟩ := actual_viterbo_exact_contact_level_hamiltonian r hr hR T hT
  exact ⟨H,p,ell,L,k,B,h⟩

#print axioms auditActualNativeExactContactLevel
