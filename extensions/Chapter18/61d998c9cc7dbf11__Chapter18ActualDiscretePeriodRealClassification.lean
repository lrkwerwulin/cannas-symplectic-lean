import CannasHarness.Chapter18ActualDiscretePeriodIntegralLift
import Mathlib.LinearAlgebra.Dimension.Free

/-! A closed discrete additive subgroup of any finite-dimensional
real normed space is, in actual real linear coordinates, the
integer block times zero. Induct on the dimension of the actual
transverse projection, using the shortest vector and original lifts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch18NativePeriodLattice

theorem trivial_group_coordinates (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ L : V ≃ₗ[ℝ] box 0 (Module.finrank ℝ V), RealPeriodCoordinates (⊥ : AddSubgroup V) L := by
  let k := Module.finrank ℝ V
  let L : V ≃ₗ[ℝ] RealPeriodBlock k :=
    LinearEquiv.ofFinrankEq V (RealPeriodBlock k) (by simp only [RealPeriodBlock, Module.finrank_fin_fun, k])
  let A : V ≃ₗ[ℝ] box 0 k :=
    L.trans (LinearEquiv.uniqueProd (R := ℝ) (M := RealPeriodBlock k)
      (M₂ := RealPeriodBlock 0)).symm
  refine ⟨A,fun x => ?_⟩
  constructor
  · intro hx
    have h0 : x=0 := AddSubgroup.mem_bot.mp hx
    subst x
    refine ⟨0,?_⟩
    rw [map_zero]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  · rintro ⟨z,hz⟩
    have hBlock : castBlock z = (0 : RealPeriodBlock 0) := Subsingleton.elim _ _
    rw [hBlock] at hz
    have h0 : A x = 0 := hz
    exact AddSubgroup.mem_bot.mpr (A.injective (h0.trans A.map_zero.symm))

private theorem real_lattice_coordinates_aux (d : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (Γ : AddSubgroup V), IsClosed (Γ : Set V) → DiscreteTopology Γ →
      Module.finrank ℝ V = d →
      ∃ k l : ℕ, k+l = Module.finrank ℝ V ∧
        ∃ L : V ≃ₗ[ℝ] box k l, RealPeriodCoordinates Γ L := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ Γ hΓ hdisc hdim
    letI := hdisc
    by_cases hB : Γ = ⊥
    · exact ⟨0,Module.finrank ℝ V,zero_add _, hB.symm ▸ trivial_group_coordinates V⟩
    have h₀ : ∃ x : V, x ∈ Γ ∧ x ≠ 0 := by
      by_contra hx
      apply hB
      apply le_antisymm ?_ bot_le
      intro x hxΓ
      apply AddSubgroup.mem_bot.mpr
      by_contra hNe
      exact hx ⟨x,hxΓ,hNe⟩
    obtain ⟨γ,hγ,hγ0,hs⟩ := exists_shortest_nonzero Γ hΓ h₀
    obtain ⟨ℓ,hℓ⟩ := exists_normalized_functional hγ0
    let W := ℓ.ker
    let Δ := projectedGroup γ ℓ hℓ Γ
    have hW : Module.finrank ℝ W + 1 = Module.finrank ℝ V :=
      transverseProj_dim γ ℓ hℓ
    have hwlt : Module.finrank ℝ W < d := by omega
    have hΔ := projectedGroup_closed_discrete γ ℓ hℓ Γ hΓ hγ
    obtain ⟨k,l,hkl,L,hL⟩ := ih (Module.finrank ℝ W) hwlt W Δ hΔ.1 hΔ.2 rfl
    obtain ⟨A,hA⟩ := classify_from_transverse γ ℓ hℓ Γ hγ hγ0 hs L hL
    exact ⟨k+1,l, by omega, A,hA⟩

/-- Exact arithmetic classification, including rank zero and all
non-full-rank cases. The coordinate change is a real linear equivalence
and the first block is exactly Z^k, not merely containing it. -/
theorem exists_real_period_lattice_coordinates (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : AddSubgroup V) (hΓ : IsClosed (Γ : Set V)) [DiscreteTopology Γ] :
    ∃ k l : ℕ, k+l = Module.finrank ℝ V ∧
      ∃ L : V ≃ₗ[ℝ] box k l,
        ∀ x : V, x ∈ Γ ↔ ∃ z : Fin k → ℤ, L x = (fun i => (z i : ℝ),0) :=
  real_lattice_coordinates_aux (Module.finrank ℝ V) V Γ hΓ inferInstance rfl

#print axioms trivial_group_coordinates
#print axioms exists_real_period_lattice_coordinates
end CannasHarness.Smooth.Ch18NativePeriodLattice
