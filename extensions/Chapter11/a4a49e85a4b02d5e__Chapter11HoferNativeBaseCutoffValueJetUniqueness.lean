import CannasHarness.Chapter11HoferNativeOriginalBaseCountableRefinementJets

/-! True local C¹ cutoff energy is determined by the common native
chart value and the actual first derivative. Agreement is termwise
for every admissible cutoff, before the original supremum. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped ContDiff Topology ENNReal Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem native_hofer_C1_genuine_cutoff_density_determined_by_value_and_true_jet
    (α : Form E M 1) (u₀ : W→M) (a₀ : W→ℝ) (g G : P→W)
    (c : AdmissibleHoferCutoff) (z : P)
    (hValue : g z=G z) (hJet : fderiv ℝ g z=fderiv ℝ G z) :
    nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z=
      nativeHoferC1TargetPullbackDensity α u₀ a₀ G c z := by
  unfold nativeHoferC1TargetPullbackDensity Form.eval₂ Form.pullback
  rw [hValue,mfderiv_eq_fderiv,mfderiv_eq_fderiv,hJet]

theorem native_hofer_C1_base_exact_cutoff_integral_and_energy_from_shared_jets
    (α : Form E M 1) (u₀ : W→M) (a₀ : W→ℝ) (g G : P→W) {A : Set P}
    (hA : MeasurableSet A) (hValue : EqOn g G A) (hJet : EqOn (fderiv ℝ g) (fderiv ℝ G) A) :
    (∀ c : AdmissibleHoferCutoff,
      (∫⁻ z in A,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z) ∂volume)=
      ∫⁻ z in A,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ G c z) ∂volume) ∧
    nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A=nativeHoferC1TargetPullbackEnergy α u₀ a₀ G A := by
  have hc (c : AdmissibleHoferCutoff) :
      (∫⁻ z in A,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z) ∂volume)=
      ∫⁻ z in A,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ G c z) ∂volume :=
    setLIntegral_congr_fun hA (fun z hz=>congrArg ENNReal.ofReal
      (native_hofer_C1_genuine_cutoff_density_determined_by_value_and_true_jet α u₀ a₀ g G c
        z (hValue hz) (hJet hz)))
  exact ⟨hc,iSup_congr hc⟩

#print axioms native_hofer_C1_genuine_cutoff_density_determined_by_value_and_true_jet
#print axioms native_hofer_C1_base_exact_cutoff_integral_and_energy_from_shared_jets
end CannasHarness.Smooth.Ch11HoferNativeBoundary
