import CannasHarness.Chapter18ActualCompactBandNormalizedAnglePullback

/-! Independent client starts with the original actual Hamiltonian data
and the compact regular band. It unfolds the original ordered clocks
and tests the full tensors on arbitrary pairs before and after the
true period-frame substitution. No periodicity or canonical tensor
is supplied as a hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace RawCorrectedCompactRegularFullAnglePullback

open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular CannasHarness.Smooth.Ch18NativePeriodLattice
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n → ℝ) × (Fin n → ℝ))

theorem raw_corrected_compact_band_actual_full_angle_pullback
    (H : ActualJointHamiltonianData n E M) (c : Y) (C : Opens Y) (hc : c∈C)
    (hC : ∀ b∈C, CompactSpace (JointLevel (actualJointIntegralMap H.f) b))
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ q : JointLevel (actualJointIntegralMap H.f) b,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (p : JointLevel (actualJointIntegralMap H.f) c) :
    ∃ ε > (0:ℝ), Metric.ball c ε ⊆ C ∧
      ∃ σ : Y → M, ContMDiffOn IY IM ∞ σ (Metric.ball c ε) ∧ σ c=p.val ∧
      ∃ v : Y → Fin n → Y, normalizedActualAction v c c=0 ∧
        let F : Y×Y→M := fun z => orderedNativeClocks H.clock z.2 (σ z.1)
        let G : Y×Y→M := fun z => orderedNativeClocks H.clock (∑ i : Fin n,z.2 i • v z.1 i) (σ z.1)
        let B : Form Y Y 2 := Form.pullback (E := Y) (F := E) σ H.form.form
        ContMDiffOn IYY IM ∞ G (Prod.fst ⁻¹' Metric.ball c ε) ∧
          ∀ z : Y×Y, z.1∈Metric.ball c ε → ∀ u w : Y×Y,
            Form.eval₂ (Form.pullback (E := Y×Y) (F := E) F H.form.form) z u w =
              Form.eval₂ B z.1 u.1 w.1 + ∑ i : Fin n,(u.2 i * w.1 i - w.2 i * u.1 i) ∧
            Form.eval₂ (Form.pullback (E := Y×Y) (F := E) G H.form.form) z u w =
              Form.eval₂ B z.1 u.1 w.1 +
                ∑ i : Fin n, (u.2 i * fderiv ℝ (fun b => normalizedActualAction v c b i) z.1 w.1 -
                  w.2 i * fderiv ℝ (fun b => normalizedActualAction v c b i) z.1 u.1) := by
  let f := actualJointIntegralMap H.f
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    simp [hdim,two_mul]
  let D := actualJointRegularAtlas (Q := Y) f c
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) (hReg c hc) hdim'
  let σ := D.actualNearbyLevelSection p
  have hSec := D.actualNearbyLevelSection_smooth_section p
  obtain ⟨ε,hε,v,hεC,hεS,hvs,_,_,_,hI,h0,hDer,_⟩ :=
    H.actual_compact_regular_band_normalized_action_coordinates D p C hc hC hdim hReg
  let F : Y×Y→M := fun z => orderedNativeClocks H.clock z.2 (σ z.1)
  let G : Y×Y→M := fun z => orderedNativeClocks H.clock (∑ i : Fin n,z.2 i • v z.1 i) (σ z.1)
  have hF : F = H.actualBaseTimeEndpoint D p := rfl
  have hG : G = H.actualPeriodAngleEndpoint D p v := by
    funext z
    change orderedNativeClocks H.clock (∑ i : Fin n,z.2 i • v z.1 i) (σ z.1) =
      orderedNativeClocks H.clock (periodFrameCLM (v z.1) z.2) (σ z.1)
    rw [periodFrameCLM_apply]
  have hGs : ContMDiffOn IYY IM ∞ G (Prod.fst ⁻¹' Metric.ball c ε) := by
    rw [hG]
    exact (H.actualPeriodAngleEndpoint_smooth_and_integral_law D p C hC hεC hεS v hvs).1
  refine ⟨ε,hε,hεC,σ,hSec.1.mono hεS,(D.actualNearbyLevelSection_at_center p).2,v,h0,hGs,?_⟩
  intro z hz u w
  have hTime := H.actualBaseTimeSymplecticPullback_full_eval D p C hC z ⟨hεS hz,hεC hz⟩ u w
  have hAngle := H.actualPeriodAngleSymplecticPullback_normalized_eval D p C hC Metric.isOpen_ball
    hεC hεS v hvs (normalizedActualAction v c) hI hDer z hz u w
  change Form.eval₂ (Form.pullback (E := Y×Y) (F := E) F H.form.form) z u w = _ ∧
    Form.eval₂ (Form.pullback (E := Y×Y) (F := E) G H.form.form) z u w = _
  rw [hF,hG]
  exact ⟨hTime,hAngle⟩

#print axioms raw_corrected_compact_band_actual_full_angle_pullback
end RawCorrectedCompactRegularFullAnglePullback
