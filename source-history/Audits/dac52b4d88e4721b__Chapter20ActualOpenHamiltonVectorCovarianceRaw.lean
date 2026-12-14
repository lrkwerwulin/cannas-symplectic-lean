import CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance

/- Literal audits for the same restricted H and actual canonical sign. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualOpenHamiltonVectorCovariance

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualOpenLegendreOverlap
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20ActualOpenHamiltonianCovariance
open CannasHarness.Chapter20ActualOpenHamiltonVectorCovariance

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem raw_literal_signed_pair_on_genuine_open_overlap
    (c : Overlap X Y) {p : X × (X →L[ℝ] ℝ)} (hp : p.1 ∈ c.e.source)
    (u v : X × (X →L[ℝ] ℝ)) :
    let K : X × (X →L[ℝ] ℝ) → Y × (Y →L[ℝ] ℝ) := fun t =>
      (c.e t.1, t.2.comp (fderiv ℝ (c.e.symm : Y → X) (c.e t.1)))
    let du := fderiv ℝ K p u
    let dv := fderiv ℝ K p v
    dv.2 du.1 - du.2 dv.1 = v.2 u.1 - u.2 v.1 :=
  actual_canonical_pullback_source c (⟨hp,trivial⟩ : p ∈ c.cotangentPartial.source) u v

theorem raw_actual_open_native_hamilton_vector
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) (hnd : FibersRegular c.e.source F)
    {p : X × (X →L[ℝ] ℝ)} (hp : p.1 ∈ c.e.source) :
    let K : X × (X →L[ℝ] ℝ) → Y × (Y →L[ℝ] ℝ) := fun t =>
      (c.e t.1, t.2.comp (fderiv ℝ (c.e.symm : Y → X) (c.e t.1)))
    let H₀ := hamiltonianOn c.e.source F hb
    let H₁ := hamiltonianOn c.e.target (recharted c F) (fibersBijective_recharted c F hf hb)
    fderiv ℝ K p (nativeHamiltonVector (fderiv ℝ H₀ p)) =
      nativeHamiltonVector (fderiv ℝ H₁ (K p)) :=
  actual_signed_hamilton_vector_covariance c F hf hb hnd
    (⟨hp,trivial⟩ : p ∈ c.cotangentPartial.source)

#print axioms raw_literal_signed_pair_on_genuine_open_overlap
#print axioms raw_actual_open_native_hamilton_vector

end CannasHarness.RAW.Chapter20ActualOpenHamiltonVectorCovariance
