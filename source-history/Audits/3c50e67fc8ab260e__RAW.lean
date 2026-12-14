import CannasHarness.Chapter16ActualHW12LogPotentialContrast

/-! Literal original chart, log correction, native local derivative,
and genuine mixed derivative of the composed scalar potential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function
open scoped ContDiff ComplexConjugate Topology BigOperators
open CannasHarness.Ch16HW12Log CannasHarness.Ch16ActualPotential

variable {n : ℕ}
local notation "V" => Fin (n+1) → ℂ

theorem raw_HW12_3_literal_log_correction (p : V) (hp : p 0 ≠ 0) :
    let U := {z : V | z 0 ≠ 0}
    let Ô : V → V := fun z j => if j=0 then (z 0)⁻¹ else z j / z 0
    let ρ : V → ℝ := fun z => Real.log ((∑ j, Complex.normSq (z j)) + 1)
    let B : Set V := {z | z 0 / p 0 ∈ Complex.slitPlane}
    IsOpen B ∧ p ∈ B ∧ B ⊆ U ∧
    (∀ z ∈ B,
      HasFDerivAt (hw12LocalLog p) ((z 0)⁻¹ • hw12Coordinate 0) z ∧
      Complex.exp (hw12LocalLog p z) = z 0 ∧
      ((Real.log (1 / ‖z 0‖^2)) : ℂ) = -hw12LocalLog p z + conj (-hw12LocalLog p z)) ∧
    (∀ z ∈ U, ∀ v : V,
      fderiv ℝ (fun w : V => Real.log (1 / ‖w 0‖^2)) z v = -2 * (v 0 / z 0).re) ∧
    (∀ z ∈ U, ∀ u v : V,
      potentialTruePartialDbarValue (ρ ∘ Ô) z u v = potentialTruePartialDbarValue ρ z u v) := by
  dsimp only
  have hb : ({z : V | z 0 / p 0 ∈ Complex.slitPlane} : Set V) = hw12LocalLogDomain p := by
    ext z
    change z 0 / p 0 ∈ Complex.slitPlane ↔ hw12NormalizedRatio p z ∈ Complex.slitPlane
    rw [hw12NormalizedRatio_eval]
  rw [hb]
  exact ⟨hw12LocalLogDomain_open p,hw12LocalLogDomain_center p hp,
    fun z hz => hw12LocalLogDomain_nonzero p z hz,
    fun z hz => ⟨hw12LocalLog_hasFDerivAt p z hp hz,hw12LocalLog_exp p z hp hz,
      hw12LiteralHolomorphicAndConjugate p z hp hz⟩,
    fun z hz v => hw12RealLogCorrection_fderiv_value z v hz,
    fun z hz u v => hw12OriginalAffinePartialDbar_equal z u v hz⟩

#print axioms raw_HW12_3_literal_log_correction
