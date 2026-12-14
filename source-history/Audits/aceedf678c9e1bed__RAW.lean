import CannasHarness.HW23ActualBorelEndpointZero

set_option autoImplicit false
set_option warningAsError true
open Set Topology

namespace CannasHarness.Raw
open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelEndpointZero

theorem literal_radian_borel_endpoint_zero {ι P E : Type*}
    [TopologicalSpace P] [TopologicalSpace E] [PathConnectedSpace E]
    [AddAction (AddCircle (2 * Real.pi)) P] [ContinuousVAdd (AddCircle (2 * Real.pi)) P]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    (U : ι → Set (Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P)))
    (c : ∀ i, PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P (U i))
    (covers : ∀ b, ∃ i, b ∈ U i) :
    let G := AddCircle (2 * Real.pi)
    let B := Quotient (AddAction.orbitRel G P)
    let Q := Quotient (AddAction.orbitRel G (P × E))
    let proj : Q → B := borelProjection G P E
    (∀ q q' : Q, Nonempty (Path (proj q) (proj q')) ↔ Nonempty (Path q q')) ∧
    (∃ H : ZerothHomotopy Q ≃ₜ ZerothHomotopy B,
      ∀ q, H (ZerothHomotopy.mk q) = ZerothHomotopy.mk (proj q)) ∧
    ∃ K : {a : B → ℂ // ∀ ⦃x y : B⦄, Path x y → a x = a y} ≃
      {a : Q → ℂ // ∀ ⦃x y : Q⦄, Path x y → a x = a y},
      ∀ a q, (K a).1 q = a.1 (proj q) := by
  let G := AddCircle (2 * Real.pi)
  exact ⟨actualBorelProjection_joined_iff G P E U c covers,
    ⟨actualBorelPathComponentHomeo G P E U c covers,
      actualBorelPathComponentHomeo_mk G P E U c covers⟩,
    actualBorelEndpointZeroEquiv G P E U c covers ℂ,
    actualBorelEndpointZeroEquiv_apply G P E U c covers ℂ⟩

#print axioms literal_radian_borel_endpoint_zero
end CannasHarness.Raw
