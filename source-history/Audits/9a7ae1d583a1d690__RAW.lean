import CannasHarness.Chapter23ActualCompactOrbitCosets

/-! Audit the book's pointwise equations and exact quotient, not
a substituted homogeneous-space model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set CannasHarness.Smooth CannasHarness.Smooth.Ch22OrbitStabilizer
namespace RawCannasStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M)

theorem original_exercise_conjugate_stabilizers (p q : M) (h : ∃ k : G, ψ.action k p = q) :
    ∃ k : G, ψ.action k p = q ∧
      ∀ g : G, ψ.action g q = q ↔ ψ.action (k⁻¹*g*k) p = p := by
  obtain ⟨k,hk,hs⟩ := stabilizer_conjugate_of_mem_orbit ψ p q h
  refine ⟨k,hk,fun g => ?_⟩
  change g ∈ ψ.stabilizer q ↔ k⁻¹ * g * k ∈ ψ.stabilizer p
  rw [hs,Subgroup.mem_map_equiv,MulAut.conj_symm_apply]

variable [CompactSpace G] [T2Space M]

theorem original_compact_orbit_homogeneous_topology (p : M) :
    IsCompact (Set.range fun k : G => ψ.action k p) ∧
    IsClosed {k : G | ψ.action k p = p} ∧
    ∃ h : (G ⧸ ψ.stabilizer p) ≃ₜ ↥(Set.range fun k : G => ψ.action k p),
      (∀ k : G, (h (QuotientGroup.mk k)).val = ψ.action k p) ∧
      (∀ g : G, ∀ u : G ⧸ ψ.stabilizer p, (h (g • u)).val = ψ.action g (h u).val) :=
  ⟨compact_actual_orbit ψ p,stabilizer_isClosed ψ p,compactOrbitHomeomorph ψ p,
    compactOrbitHomeomorph_apply_mk ψ p,compactOrbitHomeomorph_equivariant ψ p⟩

#print axioms original_exercise_conjugate_stabilizers
#print axioms original_compact_orbit_homogeneous_topology
end RawCannasStabilizer
