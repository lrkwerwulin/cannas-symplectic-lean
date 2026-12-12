import CannasHarness.Chapter11ViterboActualHarmonicEigenmode

/-! An actual positive-frequency periodic resolvent eigenvector in
the strict spectral window used for the linking cylinder. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
open Set Function Filter Topology
open scoped RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualLinkingSpectralWindow
open Ch11ViterboActualHarmonicEigenmode Ch11ViterboActualPeriodicLpRepresentative
  Ch11ViterboActualLpEndomorphism
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_first_positive_mode_in_linking_window
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v)
    (k T : ℝ) (hk : 0<k) (hT : 0<T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (s : ℝ) (hs : (2*Real.pi)/T<2*s) (v : E) (hv : v≠0) :
    let ellOne := (k+(2*Real.pi)/T)⁻¹
    ∃ u : ActualViterboLpForcing E T,u≠0 ∧
      actualViterboLpEndomorphism J k T hT.le u=ellOne•u ∧ 1/(k+2*s)<ellOne ∧ ellOne<1/k := by
  let wFreq := (2*Real.pi)/T
  have hwFreq : 0<wFreq := div_pos (mul_pos (by norm_num) Real.pi_pos) hT
  have hA : 0<k+wFreq := add_pos hk hwFreq
  obtain ⟨u,hu,_,hK⟩ := actual_viterbo_harmonic_trace_native_eigenmode J hJ k T hT hn 1 v hv
  have hEig : actualViterboLpEndomorphism J k T hT.le u=(k+wFreq)⁻¹•u := by
    simpa only [Int.cast_one,one_mul] using hK
  have hilo : 1/(k+2*s)<(k+wFreq)⁻¹ := by
    rw [←one_div]
    exact one_div_lt_one_div_of_lt hA (by dsimp [wFreq]; linarith only [hs])
  have hihi : (k+wFreq)⁻¹<1/k := by
    rw [←one_div]
    exact one_div_lt_one_div_of_lt hk (lt_add_of_pos_right k hwFreq)
  exact ⟨u,hu,hEig,hilo,hihi⟩

#print axioms actual_viterbo_first_positive_mode_in_linking_window
end CannasHarness.Smooth.Ch11ViterboActualLinkingSpectralWindow
