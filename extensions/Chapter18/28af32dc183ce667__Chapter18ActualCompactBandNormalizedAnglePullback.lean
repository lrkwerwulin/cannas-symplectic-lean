import CannasHarness.Chapter18ActualCompactBandPeriodFrameSubstitution

/-! Full original symplectic pullback on the true ordered endpoint with
real, normalized period angles. This is still on the real cover; the
quotient smooth atlas and the removal of the section term are separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))

def actualBaseActionCoordinateCLM (I : Y→Y) (b : Y) (i : Fin n) : (Y×Y)→L[ℝ]ℝ :=
  (fderiv ℝ (fun x => I x i) b).comp (ContinuousLinearMap.fst ℝ Y Y)

namespace ActualJointHamiltonianData

variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

def actualPeriodAngleEndpoint (p : H.level c) (v : Y → Fin n → Y) : Y×Y→M :=
  H.actualBaseTimeEndpoint D p ∘ actualPeriodFrameSubstitution v

def actualPeriodAngleSymplecticPullback (p : H.level c) (v : Y → Fin n → Y) :
    Form (Y×Y) (Y×Y) 2 :=
  Form.pullback (E := Y×Y) (F := E) (H.actualPeriodAngleEndpoint D p v) H.form.form

theorem actualPeriodAngleEndpoint_smooth_and_integral_law (p : H.level c)
    (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b)) {U : Set Y}
    (hUC : U ⊆ C) (hUS : U ⊆ D.actualNearbyLevelSectionDomain p)
    (v : Y → Fin n → Y) (hV : ∀ i, ContDiffOn ℝ ∞ (fun b => v b i) U) :
    ContMDiffOn IYY IM ∞ (H.actualPeriodAngleEndpoint D p v) (Prod.fst ⁻¹' U) ∧
      ∀ z : Y×Y, z.1∈U → actualJointIntegralMap H.f (H.actualPeriodAngleEndpoint D p v z)=z.1 := by
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hM : MapsTo (actualPeriodFrameSubstitution v) (Prod.fst ⁻¹' U) (H.actualBaseTimeDomain D p C) :=
    fun _ hz => ⟨hUS hz,hUC hz⟩
  have hJ : ContMDiffOn IYY IYY ∞ (actualPeriodFrameSubstitution v) (Prod.fst ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mpr (actualPeriodFrameSubstitution_smoothOn v hV)
  exact ⟨hMain.2.1.comp hJ hM,fun z hz => hMain.2.2 (hM hz)⟩

theorem actualPeriodAngleSymplecticPullback_normalized_eval (p : H.level c)
    (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    {U : Set Y} (hU : IsOpen U) (hUC : U ⊆ C) (hUS : U ⊆ D.actualNearbyLevelSectionDomain p)
    (v : Y → Fin n → Y) (hV : ∀ i, ContDiffOn ℝ ∞ (fun b => v b i) U)
    (I : Y→Y) (hIs : ContDiffOn ℝ ∞ I U)
    (hI : ∀ b∈U, HasFDerivAt I (actualActionJacobian (v b)) b)
    (z : Y×Y) (hz : z.1∈U) (u w : Y×Y) :
    Form.eval₂ (H.actualPeriodAngleSymplecticPullback D p v) z u w =
      Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u.1 w.1 +
        ∑ i : Fin n, (u.2 i * fderiv ℝ (fun b => I b i) z.1 w.1 -
          w.2 i * fderiv ℝ (fun b => I b i) z.1 u.1) := by
  let F := H.actualBaseTimeEndpoint D p
  let J := actualPeriodFrameSubstitution v
  let L := actualPeriodFrameSubstitutionDerivative v z
  have hVd (i : Fin n) : DifferentiableAt ℝ (fun b=>v b i) z.1 :=
    ((hV i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hJ := (actualPeriodFrameSubstitution_hasFDerivAt v z hVd).hasMFDerivAt
  have hZ : J z∈H.actualBaseTimeDomain D p C := ⟨hUS hz,hUC hz⟩
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hF := (hMain.2.1.contMDiffAt (hMain.1.mem_nhds hZ)).mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  change Form.eval₂ (Form.pullback (E := Y×Y) (F := E) (F ∘ J) H.form.form) z u w = _
  rw [actualCompactPeriod_pullback_eval₂,mfderiv_comp z hF hJ.mdifferentiableAt,hJ.mfderiv]
  change Form.eval₂ H.form.form (F (J z)) (mfderiv IYY IM F (J z) (L u))
    (mfderiv IYY IM F (J z) (L w)) = _
  rw [← actualCompactPeriod_pullback_eval₂]
  change Form.eval₂ (H.actualBaseTimeSymplecticPullback D p) (J z) (L u) (L w) = _
  rw [H.actualBaseTimeSymplecticPullback_full_eval D p C hC (J z) hZ]
  change Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u.1 w.1 +
      (∑ j : Fin n, ((L u).2 j * w.1 j - (L w).2 j * u.1 j)) = _
  rw [actualPeriodFrameSubstitution_canonical_wedge_eval v I hU hIs hI z hz hVd u w]

theorem actualPeriodAngleSymplecticPullback_normalized_tensor (p : H.level c)
    (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    {U : Set Y} (hU : IsOpen U) (hUC : U ⊆ C) (hUS : U ⊆ D.actualNearbyLevelSectionDomain p)
    (v : Y → Fin n → Y) (hV : ∀ i, ContDiffOn ℝ ∞ (fun b => v b i) U)
    (I : Y→Y) (hIs : ContDiffOn ℝ ∞ I U)
    (hI : ∀ b∈U, HasFDerivAt I (actualActionJacobian (v b)) b)
    (z : Y×Y) (hz : z.1∈U) :
    (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from H.actualPeriodAngleSymplecticPullback D p v z) =
      (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := Y)
        (Prod.fst : Y×Y→Y) (H.actualRegularSectionSymplecticPullback D p) z) +
        ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseActionCoordinateCLM I z.1 i) := by
  apply realTwoTensor_ext_pair (V := Y×Y)
  intro u w
  change Form.eval₂ (H.actualPeriodAngleSymplecticPullback D p v) z u w = _
  rw [H.actualPeriodAngleSymplecticPullback_normalized_eval D p C hC hU hUC hUS v hV I hIs hI z hz u w]
  have hH : Form.eval₂
      (Form.pullback (E := Y×Y) (F := Y) (Prod.fst : Y×Y→Y) (H.actualRegularSectionSymplecticPullback D p)) z u w =
      Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u.1 w.1 := by
    rw [actualCompactPeriod_pullback_eval₂]
    have hD := (ContinuousLinearMap.fst ℝ Y Y).hasFDerivAt (x := z)
    change HasFDerivAt (Prod.fst : Y×Y→Y) (ContinuousLinearMap.fst ℝ Y Y) z at hD
    rw [hD.hasMFDerivAt.mfderiv]
    rfl
  change _ = Form.eval₂
      (Form.pullback (E := Y×Y) (F := Y) (Prod.fst : Y×Y→Y) (H.actualRegularSectionSymplecticPullback D p)) z u w +
    (∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i) (actualBaseActionCoordinateCLM I z.1 i)) ![u,w]
  rw [hH]
  apply congrArg (fun t : ℝ => Form.eval₂ (H.actualRegularSectionSymplecticPullback D p) z.1 u.1 w.1 + t)
  rw [ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (realCovectorWedge_eval (actualTimeCoordinateCLM i) (actualBaseActionCoordinateCLM I z.1 i) u w).symm)

/-- Actual two-form upstairs for the genuine integral periods and
normalized true action, without assuming the section is Lagrangian. -/
theorem actual_compact_regular_band_full_normalized_angle_pullback {c : Y}
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) (C : Opens Y) (hc : c∈C)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ q : H.level b, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val)) :
    ∃ ε > (0:ℝ), ∃ v : Y → Fin n → Y,
      Metric.ball c ε ⊆ C ∧ Metric.ball c ε ⊆ D.actualNearbyLevelSectionDomain p ∧
      (∀ i, ContDiffOn ℝ ∞ (fun b => v b i) (Metric.ball c ε)) ∧
      (∀ b ∈ Metric.ball c ε, ∀ (q r : H.level b) (hb : H.CompleteOnLevel b),
        q.val = D.actualNearbyLevelSection p b → r ∈ connectedComponent q →
        ∀ t : Y, t ∈ H.periodGroup hb r ↔ ∃ z : IntPeriodBlock n, t=periodFrameCLM (v b) (castBlock z)) ∧
      ContMDiffOn IYY IM ∞ (H.actualPeriodAngleEndpoint D p v) (Prod.fst ⁻¹' Metric.ball c ε) ∧
      normalizedActualAction v c c=0 ∧
      ∀ z : Y×Y, z.1∈Metric.ball c ε →
        (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from H.actualPeriodAngleSymplecticPullback D p v z) =
          (show (Y×Y)[⋀^Fin 2]→L[ℝ]ℝ from Form.pullback (E := Y×Y) (F := Y)
        (Prod.fst : Y×Y→Y) (H.actualRegularSectionSymplecticPullback D p) z) +
            ∑ i : Fin n, realCovectorWedge (actualTimeCoordinateCLM i)
              (actualBaseActionCoordinateCLM (normalizedActualAction v c) z.1 i) := by
  obtain ⟨ε,hε,v,hCε,hSε,hV,_,hExact,_,hIs,hIc,hI,_⟩ :=
    H.actual_compact_regular_band_normalized_action_coordinates D p C hc hC hdim hReg
  exact ⟨ε,hε,v,hCε,hSε,hV,hExact,
    (H.actualPeriodAngleEndpoint_smooth_and_integral_law D p C hC hCε hSε v hV).1,hIc,
    H.actualPeriodAngleSymplecticPullback_normalized_tensor D p C hC Metric.isOpen_ball hCε hSε v hV
      (normalizedActualAction v c) hIs hI⟩

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualPeriodAngleEndpoint_smooth_and_integral_law
#print axioms ActualJointHamiltonianData.actualPeriodAngleSymplecticPullback_normalized_eval
#print axioms ActualJointHamiltonianData.actualPeriodAngleSymplecticPullback_normalized_tensor
#print axioms ActualJointHamiltonianData.actual_compact_regular_band_full_normalized_angle_pullback
end CannasHarness.Smooth.Ch18JointRegular
