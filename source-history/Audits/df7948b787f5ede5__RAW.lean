import CannasHarness.Chapter18ActualPointLocalClockLinearization

/-! Independent pointwise original Darboux statement, with the
printed action integrals and actual short-time angular dynamics.
There is no global regular-value, compactness, or completeness
assumption; the chart is not claimed to saturate an entire leaf. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace RawOriginalPointLocalActionAngle

open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "Z" => ((Fin n→ℝ)×(Fin n→ℝ))
local notation "IZ" => 𝓘(ℝ,((Fin n→ℝ)×(Fin n→ℝ)))

theorem raw_point_darboux_original_actions_and_actual_angles
    (H : ActualJointHamiltonianData n E M) (p : M)
    (hdim : Module.finrank ℝ E=2*n)
    (hRank : Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p)) :
    ∃ e : PartialDiffeomorph IZ IM Z M ∞,
      (actualJointIntegralMap H.f p,0)∈e.source ∧
      e (actualJointIntegralMap H.f p,0)=p ∧
      (∀ z∈e.source, ∀ i : Fin n, H.f i (e z)=z.1 i) ∧
      (∀ z∈e.source, ∀ u v : Z,
        Form.eval₂ (Form.pullback (E:=Z) (F:=E) (e : Z→M) H.form.form) z u v =
          ∑ i : Fin n, (u.2 i*v.1 i-v.2 i*u.1 i)) ∧
      ∀ (i : Fin n) (z : Z) (J : Set ℝ), IsOpen J → OrdConnected J → (0:ℝ)∈J →
        (∀ t∈J, (z.1,z.2+Pi.single i t)∈e.source) →
        ∀ t∈J, t∈H.domain i (e z) ∧ H.clock i t (e z)=e (z.1,z.2+Pi.single i t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,e,h₀,h₁,_,hE,hΩ⟩ :=
    H.actual_regular_point_darboux_original_integrals p hdim hRank
  have hF (z : Z) (hz : z∈e.source) : actualJointIntegralMap H.f (e z)=z.1 := (hE z hz).2.2
  refine ⟨e,h₀,h₁,fun z hz i => congrFun (hF z hz) i,?_,?_⟩
  · intro z hz u v
    have h := DFunLike.congr_fun (hΩ z hz) (![u,v] : Fin 2→Z)
    change Form.eval₂ (Form.pullback (E:=Z) (F:=E) (e : Z→M) H.form.form) z u v = _ at h
    rw [ContinuousAlternatingMap.sum_apply] at h
    simp only [realCovectorWedge_eval] at h
    exact h
  · intro i z J hJ hC h0 hStay
    exact H.actualOriginalPointDarboux_linear_clock_segment e hF hΩ i z J hJ hC h0 hStay

#print axioms raw_point_darboux_original_actions_and_actual_angles
end RawOriginalPointLocalActionAngle
