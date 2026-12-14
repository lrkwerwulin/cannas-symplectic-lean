import CannasHarness.Chapter18ActualHamiltonianPeriodQuotientDiffeomorph

/-! Independent check against the original regular level, actual
Hamiltonian data and all-real native trajectories. The component
and quotient are the genuine original subtype and additive quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace RawOriginalHamiltonianPeriodQuotient
open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

/-- The period subgroup is exactly the true flow stabilizer, not
something conjugate to it supplied independently. The quotient to
component comparison is a native diffeomorphism. -/
theorem raw_closed_discrete_period_actual_quotient
    (H : ActualJointHamiltonianData n E M) (c : Y)
    (hc : ∀ (i : Fin n) (p : JointLevel (actualJointIntegralMap H.f) c),
      ∃ γ : ℝ → M, γ 0=p.val ∧ IsMIntegralCurve (I := IM) γ (H.field i).atPoint)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : JointLevel (actualJointIntegralMap H.f) c,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : JointLevel (actualJointIntegralMap H.f) c) :
    let L := JointLevel (actualJointIntegralMap H.f) c
    let Q := H.flowOrbit hc p
    ∃ Γ : AddSubgroup Y,
      IsClosed (Γ : Set Y) ∧ DiscreteTopology Γ ∧ (∀ t : Y, t ∈ Γ ↔ Q t = p) ∧
      ∃ C : ChartedSpace Y L,
        letI := C
        ∃ (_ : IsManifold IY ∞ L) (O : Opens L),
          (O : Set L) = connectedComponent p ∧
          ∃ C' : ChartedSpace Y (Y ⧸ Γ),
            letI := C'
            ∃ (_ : IsManifold IY ∞ (Y ⧸ Γ)) (e : (Y ⧸ Γ) ≃ₘ^∞⟮IY,IY⟯ O),
              IsLocalDiffeomorph IY IY ∞ e ∧
              (∀ t : Y, (e (QuotientAddGroup.mk t)).val = Q t) ∧
              IsLocalDiffeomorph IY IY ∞ (QuotientAddGroup.mk : Y → Y ⧸ Γ) := by
  let ℱ := actualJointIntegralMap H.f
  have hY : Module.finrank ℝ Y = n := by simp
  have hD : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    rw [hdim,hY,two_mul]
  let D := actualJointRegularAtlas (Q := Y) ℱ c (actualJointIntegralMap_smooth H.f
    (fun i => (H.hamiltonian i).1)) hreg hD
  letI := D.chartedSpace
  letI := D.isManifold
  let O := H.actualComponentOpen hc D hdim hreg p
  letI := H.periodQuotientCharted hc D hdim hreg p
  letI := H.periodQuotient_isManifold hc D hdim hreg p
  let e := H.periodQuotientDiffeomorph hc D hdim hreg p
  refine ⟨H.periodGroup hc p,H.periodGroup_closed hc D p,
    H.periodGroup_discrete hc D hdim hreg p,H.mem_periodGroup hc p,D.chartedSpace,D.isManifold,
    O,rfl,H.periodQuotientCharted hc D hdim hreg p,H.periodQuotient_isManifold hc D hdim hreg p,
    e,e.isLocalDiffeomorph,H.periodQuotientDiffeomorph_mk hc D hdim hreg p,
    H.periodProj_isLocalDiffeomorph hc D hdim hreg p⟩

#print axioms raw_closed_discrete_period_actual_quotient
end RawOriginalHamiltonianPeriodQuotient
