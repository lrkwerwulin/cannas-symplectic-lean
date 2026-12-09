import CannasHarness.CodexAIGCUnnumbered16ProjectiveOverlap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Homework 12 item 3, PDF104:b005, local holomorphic logarithm gauge.
Normalize the coordinate by its value at the basepoint before choosing
the principal branch, so negative-real coordinate values cause no gap. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
open Set

namespace CannasHarness.Smooth.Ch16ProjectiveOverlap

/-- The logarithm of the ratio of the two local potentials is locally a
holomorphic function plus its complex conjugate, at every overlap point. -/
theorem logGauge_locally_holomorphic_add_conj {n : ℕ}
    (p : AffineChart n) (hp : p ∈ overlap n) :
    ∃ U : Set (AffineChart n), IsOpen U ∧ p ∈ U ∧ U ⊆ overlap n ∧
      ∃ g : AffineChart n → ℂ, ContDiffOn ℂ ∞ g U ∧
        ∀ z ∈ U, (Real.log (1 / ‖z 0‖^2) : ℂ) = g z + conj (g z) := by
  let ρ : AffineChart n → ℂ := fun z => z 0 / p 0
  let U := overlap n ∩ ρ ⁻¹' Complex.slitPlane
  let g : AffineChart n → ℂ := fun z => -(Complex.log (ρ z) + (Real.log ‖p 0‖ : ℂ))
  have hc (z : AffineChart n) : ContDiffAt ℂ ∞ ρ z := by
    unfold ρ
    let L : AffineChart n →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin (n+1))
    exact L.contDiff.contDiffAt.div_const _
  have hc' : Continuous ρ := continuous_iff_continuousAt.mpr fun z => (hc z).continuousAt
  have ho : IsOpen U := (overlap_isOpen n).inter (Complex.isOpen_slitPlane.preimage hc')
  have hp0 : p 0 ≠ 0 := hp
  have hm : p ∈ U := by
    refine ⟨hp, ?_⟩
    change p 0 / p 0 ∈ Complex.slitPlane
    simpa only [div_self hp0] using Complex.one_mem_slitPlane
  refine ⟨U, ho, hm, inter_subset_left, g, ?_, ?_⟩
  · intro z hz
    have h : ContDiffAt ℂ ∞ (Complex.log ∘ ρ) z :=
      (Complex.contDiffAt_log hz.2).comp z (hc z)
    exact ((h.add contDiffAt_const).neg).contDiffWithinAt
  · intro z hz
    have hz0 : z 0 ≠ 0 := hz.1
    have hpN : ‖p 0‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
    have hzN : ‖z 0‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hg : (g z).re = -Real.log ‖z 0‖ := by
      simp only [g, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.log_re, ρ, norm_div]
      rw [Real.log_div hzN hpN]
      ring
    rw [Complex.add_conj, hg, one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring

#print axioms logGauge_locally_holomorphic_add_conj

end CannasHarness.Smooth.Ch16ProjectiveOverlap
