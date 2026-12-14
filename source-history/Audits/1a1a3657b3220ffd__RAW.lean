import CannasHarness.Chapter17ActualFlatComplexTorusTranslationAtlas

/-! Direct audit of the genuine quotient, integer translation stabilizers,
period projection, and the actual original complex quotient charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

noncomputable section
open Set Function
open scoped Manifold ContDiff
open CannasHarness.Ch17ActualFlatComplexTorus

namespace Audit.FlatComplexFullLatticeTorus

theorem raw_flat_complex_torus_literal_period_relation (n : ℕ)
    (L : (Fin n → ℂ) ≃L[ℝ] (Fin (2*n) → ℝ)) (x y : Fin n → ℂ) :
    (QuotientAddGroup.mk x : ActualFlatComplexTorus L) = QuotientAddGroup.mk y ↔
      ∃ k : Fin (2*n) → ℤ, x-y = L.symm (fun i => (k i:ℝ)) :=
  (flatTorusProjection_eq_iff L x y).trans (flatTorusLattice_is_literal_integer_span L (x-y))

theorem raw_flat_complex_torus_true_compact_complex_structure (n : ℕ)
    (L : (Fin n → ℂ) ≃L[ℝ] (Fin (2*n) → ℝ)) :
    let Q := ((Fin n → ℂ) ⧸ flatTorusLattice L)
    CompactSpace Q ∧ T2Space Q ∧ SecondCountableTopology Q ∧
      IsManifold (𝓘(ℂ,Fin n → ℂ)) ω Q ∧ IsManifold (𝓘(ℝ,Fin n → ℂ)) ∞ Q :=
  ⟨flatTorus_native_compactSpace L,flatTorus_native_t2Space L,flatTorus_native_secondCountable L,
    flatTorusActualComplexManifold L,flatTorusActualRealManifold L⟩

theorem raw_flat_complex_torus_local_transition_actual_period (n : ℕ)
    (L : (Fin n → ℂ) ≃L[ℝ] (Fin (2*n) → ℝ)) (a b z : Fin n → ℂ)
    (hz : z ∈ ((flatTorusBoxChart L a).symm.trans (flatTorusBoxChart L b)).source) :
    ∃ k : Fin (2*n) → ℤ, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, flatTorusBoxChart L b ((flatTorusBoxChart L a).symm w) =
        w+L.symm (fun i => (k i:ℝ)) := by
  obtain ⟨v,hv,U,hU,hzU,_,he⟩ := flatTorusTransition_locally_literal_lattice_translation L a b z hz
  obtain ⟨k,hk⟩ := (flatTorusLattice_is_literal_integer_span L v).1 hv
  exact ⟨k,U,hU,hzU,fun w hw => (he hw).trans (congrArg (fun t => w+t) hk)⟩

#print axioms raw_flat_complex_torus_literal_period_relation
#print axioms raw_flat_complex_torus_true_compact_complex_structure
#print axioms raw_flat_complex_torus_local_transition_actual_period

end Audit.FlatComplexFullLatticeTorus
