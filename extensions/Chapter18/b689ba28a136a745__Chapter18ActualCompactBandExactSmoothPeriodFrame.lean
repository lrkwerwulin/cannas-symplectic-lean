import CannasHarness.Chapter18ActualCompactCenterIntegralPeriodBasis
import CannasHarness.Chapter18ActualCompactBandContinuedIntegralFrame
import CannasHarness.Chapter18CompactCenteredReturnUniformIsolation

/-! All nearby actual periods are captured by the continued frame.
The conclusion concerns the true original connected component
containing the section, not all possibly unrelated fiber components. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

private theorem real_cast_integer_unit (i : Fin n) :
    castBlock (Pi.single i (1:ℤ) : IntPeriodBlock n) = standardPeriodCoordinateVector i := by
  funext j
  by_cases h : j=i
  · subst j
    simp [castBlock,standardPeriodCoordinateVector]
  · simp only [castBlock,standardPeriodCoordinateVector,Pi.single_eq_of_ne h,Int.cast_zero]

private theorem continued_frame_evaluation_unit (v : Fin n→Y) (i : Fin n) :
    periodFrameCLM v (standardPeriodCoordinateVector i) = v i := by
  rw [periodFrameCLM_apply,Finset.sum_eq_single i]
  · simp [standardPeriodCoordinateVector]
  · intro j _ hj
    simp only [standardPeriodCoordinateVector,Pi.single_eq_of_ne hj,zero_smul]
  · simp

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

/-- Under true compactness and regularity on an open band, continue
a full central period basis to a smooth exact integer frame for each
nearby original component selected by the actual regular section. -/
theorem actual_compact_regular_band_exact_smooth_period_frame {c : Y}
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) (C : Opens Y) (hc₀ : c∈C)
    (hC : ∀ b ∈ C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E = 2*n)
    (hReg : ∀ b ∈ C, ∀ q : H.level b, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val)) :
    ∃ O : Opens Y, c∈O ∧ (O : Set Y) ⊆ C ∧ (O : Set Y) ⊆ D.actualNearbyLevelSectionDomain p ∧
      ∃ v : Y → Fin n → Y, (∀ i, ContMDiffOn IY IY ∞ (fun b => v b i) (O : Set Y)) ∧
        (∀ b ∈ O, (periodFrameCLM (v b)).IsInvertible) ∧
        ∀ b ∈ O, ∀ (q r : H.level b) (hcb : H.CompleteOnLevel b),
          q.val = D.actualNearbyLevelSection p b → r ∈ connectedComponent q →
          ∀ t : Y, t ∈ H.periodGroup hcb r ↔
            ∃ z : IntPeriodBlock n, t = periodFrameCLM (v b) (castBlock z) := by
  letI := hC c hc₀
  let hc := H.compact_whole_level_original_complete (c := c)
  have hreg := hReg c hc₀
  obtain ⟨L,hL⟩ := H.actual_compact_component_exact_integer_period_basis hc D hdim hreg p
    isClosed_connectedComponent.isCompact
  obtain ⟨S,hcS,hSC,hSS,v,hvs,hA₀,hInv,hInt⟩ :=
    H.actual_compact_band_continued_integral_frame D p C hc₀ hC hdim hreg hc L hL
  let A : Y → Y→L[ℝ]Y := fun b => periodFrameCLM (v b)
  let F := H.actualBaseTimeEndpoint D p
  let σ := D.actualNearbyLevelSection p
  have hA : ContinuousOn A (S : Set Y) :=
    periodFrameCLM_continuousOn v (fun j => (hvs j).continuousOn)
  have hF : ContinuousOn F (Prod.fst ⁻¹' (S : Set Y)) :=
    (H.actualBaseTimeEndpoint_smooth_integral_law D p C hC).2.1.continuousOn.mono
      (fun _ hz => ⟨hSS hz,hSC hz⟩)
  have hσ : ContinuousOn σ (S : Set Y) := (D.actualNearbyLevelSection_smooth_section p).1.continuousOn.mono hSS
  have hz : ∀ b∈S, F (b,0) = σ b := by
    intro b _
    exact orderedNativeClocks_apply_zero H.clock H.clock_zero (σ b)
  obtain ⟨e,he₀,he⟩ := H.actualBaseTimeEndpoint_localDiffeomorph D p C hc₀ hC hdim hreg 0
  have hInj : Set.InjOn F e.source := by
    intro x hx y hy h
    apply e.toPartialEquiv.injOn hx hy
    exact (he hx).symm.trans (h.trans (he hy))
  have hCent (u : Y) (hu : u∈centeredPeriodCube n) (hRet : F (c,A c u)=σ c) : u=0 := by
    have hMem : A c u ∈ H.periodGroup hc p := by
      apply (H.mem_periodGroup hc p (A c u)).mpr
      apply Subtype.ext
      exact (H.actualBaseTimeEndpoint_on_centerLevel D p hc (A c u)).symm.trans
        (hRet.trans (D.actualNearbyLevelSection_at_center p).2)
    obtain ⟨z,hz'⟩ := (hL (A c u)).mp hMem
    have hLau : A c u = L u := congrArg (fun G : Y→L[ℝ]Y => G u) hA₀
    have hu' : u = castBlock z := L.injective (hLau.symm.trans hz')
    exact hu'.trans (castBlock_mem_centeredPeriodCube_eq_zero z (hu' ▸ hu))
  obtain ⟨O,hcO,hOS,hIso⟩ := compact_uniform_normalized_return_isolation (S : Set Y)
    S.isOpen c hcS A hA (fun b hb => (hInv b hb).injective) F hF σ hσ hz
    e.open_source he₀ hInj (centeredPeriodCube n) (centeredPeriodCube_compact n) hCent
  refine ⟨O,hcO,(fun _ hb => hSC (hOS hb)),(fun _ hb => hSS (hOS hb)),v,(fun i => (hvs i).mono hOS),
    (fun b hb => hInv b (hOS hb)),?_⟩
  intro b hb q r hcb hq hr t
  have hbS := hOS hb
  let f := actualJointIntegralMap H.f
  have hDim : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    simp [hdim,two_mul]
  let Db := actualJointRegularAtlas (Q := Y) f b
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) (hReg b (hSC hbS)) hDim
  rw [H.periodGroup_eq_of_component hcb Db hdim (hReg b (hSC hbS)) q r hr]
  let Γ := H.periodGroup hcb q
  have hCols (i : Fin n) : v b i ∈ Γ := by
    have h := hInt b hbS q hcb hq (Pi.single i (1:ℤ))
    rw [real_cast_integer_unit,continued_frame_evaluation_unit] at h
    exact h
  have hSmall (u : Y) (hu : u∈centeredPeriodCube n) (hΓ : A b u ∈ Γ) : u=0 := by
    have hq' : q.val = σ b := hq
    have hRet : F (b,A b u) = σ b := by
      change H.actualAmbientJointEndpoint (A b u) (σ b) = σ b
      calc
        _ = H.actualAmbientJointEndpoint (A b u) q.val :=
          congrArg (H.actualAmbientJointEndpoint (A b u)) hq'.symm
        _ = (H.flowOrbit hcb q (A b u)).val := H.actualAmbientJointEndpoint_agrees_levelOrbit hcb q (A b u)
        _ = q.val := congrArg Subtype.val ((H.mem_periodGroup hcb q (A b u)).mp hΓ)
        _ = σ b := hq'
    exact hIso b hb u hu hRet
  exact periodFrameCLM_exact_of_centered_cube Γ (v b) hCols (hInv b hbS).surjective hSmall t

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.actual_compact_regular_band_exact_smooth_period_frame
end CannasHarness.Smooth.Ch18JointRegular
