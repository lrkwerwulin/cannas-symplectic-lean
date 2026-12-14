import CannasHarness.Chapter18ActualHamiltonianLatticeSmoothCoordinates

/-! Independent end-to-end statement, with the literal complete original
Hamiltonian fields, native common regular level, and actual orbit quotient
projection. The algebra statement is also checked on an arbitrary finite-
dimensional real space, not just fully spanning subgroups. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
noncomputable section
open Set Function Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace RawOriginalHamiltonianRealPeriodLattice
open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular CannasHarness.Smooth.Ch18NativePeriodLattice

theorem raw_arbitrary_rank_original_closed_discrete_add_subgroup
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : AddSubgroup V) (hΓ : IsClosed (Γ : Set V)) [DiscreteTopology Γ] :
    ∃ k l : ℕ, k+l = Module.finrank ℝ V ∧
      ∃ L : V ≃ₗ[ℝ] ((Fin k → ℝ) × (Fin l → ℝ)),
        ∀ x : V, x ∈ Γ ↔ ∃ z : Fin k → ℤ, L x = (fun i => (z i:ℝ),0) :=
  exists_real_period_lattice_coordinates V Γ hΓ

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

theorem raw_exact_integral_coordinates_of_native_hamiltonian_periods
    (H : ActualJointHamiltonianData n E M) (c : Y)
    (hc : ∀ (i : Fin n) (p : JointLevel (actualJointIntegralMap H.f) c),
      ∃ γ : ℝ → M, γ 0=p.val ∧ IsMIntegralCurve (I := IM) γ (H.field i).atPoint)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : JointLevel (actualJointIntegralMap H.f) c,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : JointLevel (actualJointIntegralMap H.f) c) :
    ∃ k l : ℕ, k+l = n ∧ ∃ A : Y ≃ₗ[ℝ] ((Fin k → ℝ) × (Fin l → ℝ)),
      (∀ x : Y, H.flowOrbit hc p x = p ↔ ∃ z : Fin k → ℤ, A x = (fun i => (z i:ℝ),0)) ∧
      (∀ s t : (Fin k→ℝ) × (Fin l→ℝ), H.flowOrbit hc p (A.symm s) = H.flowOrbit hc p (A.symm t) ↔
        ∃ z : Fin k → ℤ, s-t = (fun i => (z i:ℝ),0)) ∧
      ∃ C' : ChartedSpace Y (Y ⧸ H.periodGroup hc p),
        letI := C'
        IsManifold IY ∞ (Y ⧸ H.periodGroup hc p) ∧
          IsLocalDiffeomorph 𝓘(ℝ,(Fin k→ℝ) × (Fin l→ℝ)) IY ∞
            (fun x => (QuotientAddGroup.mk (A.symm x) : Y ⧸ H.periodGroup hc p)) := by
  let ℱ := actualJointIntegralMap H.f
  have hY : Module.finrank ℝ Y = n := by simp
  have hD : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    rw [hdim,hY,two_mul]
  let D := actualJointRegularAtlas (Q := Y) ℱ c (actualJointIntegralMap_smooth H.f
    (fun i => (H.hamiltonian i).1)) hreg hD
  letI := H.periodQuotientCharted hc D hdim hreg p
  obtain ⟨k,l,hkl,A,hA,hOrbit,hLocal⟩ := H.actual_period_lattice_native_coordinates hc D hdim hreg p
  refine ⟨k,l,hkl,A,?_,hOrbit,H.periodQuotientCharted hc D hdim hreg p,
    H.periodQuotient_isManifold hc D hdim hreg p,hLocal⟩
  intro x
  exact (H.mem_periodGroup hc p x).symm.trans (hA x)

#print axioms raw_arbitrary_rank_original_closed_discrete_add_subgroup
#print axioms raw_exact_integral_coordinates_of_native_hamiltonian_periods
end RawOriginalHamiltonianRealPeriodLattice
