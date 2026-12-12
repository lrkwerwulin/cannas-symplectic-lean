import CannasHarness.Chapter11HoferNativeBubbleFirstJets
import CannasHarness.Chapter11HoferNativePositiveLocalEnergy
import CannasHarness.Chapter11HoferNativeAffineBubbleCutoffTransport

/-! Actual Cartesian Hofer energy is lower semicontinuous for
native first jets on eventually exhausting open blow-up domains.
There is no prior convergence of energies and no CR assumption
needed for this inequality. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
open Set Filter Function Manifold Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_bubble_hofer_energy_liminf
    (α : Form E M 1) (hα : α.IsSmooth) (U : ℕ→Set P) (hU : ∀ n, IsOpen (U n))
    (hEx : ∀ z : P, ∀ᶠ n : ℕ in atTop,z∈U n)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) (U n)) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) (U n))
    (hu : ContMDiff IP IE ∞ u) (ha : ContDiff ℝ ∞ a)
    (hJ : NativeBubbleFirstJets (E:=E) uₙ aₙ u a) :
    actualOpenDomainHoferEnergy α u a (univ:Set P)≤
      liminf (fun n=>actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n)) atTop := by
  classical
  apply iSup_le
  intro c
  let G (n : ℕ) : P→ℝ := actualHoferDensity α (uₙ n) (aₙ n) c.toFun
  let F (n : ℕ) : P→ℝ≥0∞ := (U n).indicator (fun z=>ENNReal.ofReal (G n z))
  let L : P→ℝ≥0∞ := fun z=>ENNReal.ofReal (actualHoferDensity α u a c.toFun z)
  have hG (n : ℕ) : ContinuousOn (G n) (U n) := by
    intro z hz
    exact (actual_hofer_density_continuousAt α hα (uₙ n) (hU n) (huₙ n) (aₙ n) c.toFun z hz
      ((haₙ n z hz).contDiffAt ((hU n).mem_nhds hz)) c.smooth.contDiffAt).continuousWithinAt
  have hFm (n : ℕ) : Measurable (F n) := by
    change Measurable ((U n).piecewise (fun z=>ENNReal.ofReal (G n z)) (fun _=>0))
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hG n)).measurable_piecewise
      continuous_const.continuousOn (hU n).measurableSet
  have hLim (z : P) : Tendsto (fun n=>F n z) atTop (𝓝 (L z)) := by
    have hLim0 := ENNReal.tendsto_ofReal (native_bubble_cutoff_jet_tendsto α hα hJ c z)
    have hL : L z=ENNReal.ofReal (nativeBubbleCutoffJet α u a c z) :=
      congrArg ENNReal.ofReal (native_bubble_cutoff_jet_is_actual α hα u a isOpen_univ
        hu.contMDiffOn ha.contDiffOn c z (mem_univ z))
    rw [hL]
    refine hLim0.congr' ((hEx z).mono fun n hn=>?_ )
    change _=(U n).indicator (fun q=>ENNReal.ofReal (G n q)) z
    rw [indicator_of_mem hn]
    exact congrArg ENNReal.ofReal
      (native_bubble_cutoff_jet_is_actual α hα (uₙ n) (aₙ n) (hU n) (huₙ n) (haₙ n) c z hn).symm
  have hMass (n : ℕ) : (∫⁻ z,F n z ∂volume)≤actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n) := by
    unfold F
    rw [lintegral_indicator (hU n).measurableSet]
    exact le_iSup (fun d : AdmissibleHoferCutoff=>∫⁻ z in U n,ENNReal.ofReal
      (actualHoferDensity α (uₙ n) (aₙ n) d.toFun z) ∂volume) c
  change (∫⁻ z in (univ:Set P),L z ∂volume)≤_
  rw [setLIntegral_univ]
  calc
    _ = ∫⁻ z,liminf (fun n=>F n z) atTop ∂volume :=
      lintegral_congr (fun z=>(hLim z).liminf_eq.symm)
    _ ≤ liminf (fun n=>∫⁻ z,F n z ∂volume) atTop := lintegral_liminf_le hFm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall hMass)

theorem actual_native_affine_bubble_energy_liminf
    (α : Form E M 1) (hα : α.IsSmooth) (U : ℕ→Set P) (hU : ∀ n, IsOpen (U n))
    (b : ℕ→P) (r shift : ℕ→ℝ) (hr : ∀ n,0<r n)
    (hEx : ∀ z : P,∀ᶠ n : ℕ in atTop,nativeBubbleAffine (b n) (r n) z∈U n)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) (U n)) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) (U n))
    (hu : ContMDiff IP IE ∞ u) (ha : ContDiff ℝ ∞ a)
    (hJ : NativeBubbleFirstJets (E:=E) (fun n=>nativeBubbleProjection (uₙ n) (b n) (r n))
      (fun n=>nativeBubbleHeight (aₙ n) (b n) (r n) (shift n)) u a) :
    actualOpenDomainHoferEnergy α u a (univ:Set P)≤
      liminf (fun n=>actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n)) atTop := by
  let V (n : ℕ) := nativeBubbleAffine (b n) (r n) ⁻¹' U n
  have h := actual_native_bubble_hofer_energy_liminf α hα V
    (fun n=>native_bubble_open_preimage (b n) (r n) (hU n)) hEx
    (fun n=>native_bubble_projection_smoothOn (uₙ n) (huₙ n) (b n) (r n))
    (fun n=>native_bubble_height_smoothOn (aₙ n) (haₙ n) (b n) (r n) (shift n)) hu ha hJ
  have hEq (n : ℕ) : actualOpenDomainHoferEnergy α (nativeBubbleProjection (uₙ n) (b n) (r n))
      (nativeBubbleHeight (aₙ n) (b n) (r n) (shift n)) (V n)=
      actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n) :=
    actual_native_bubble_affine_hofer_energy_eq α hα (uₙ n) (aₙ n) (hU n) (huₙ n) (haₙ n)
      (b n) (r n) (shift n) (hr n)
  rwa [show (fun n=>actualOpenDomainHoferEnergy α (nativeBubbleProjection (uₙ n) (b n) (r n))
    (nativeBubbleHeight (aₙ n) (b n) (r n) (shift n)) (V n)) =
      (fun n=>actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n)) from funext hEq] at h

#print axioms actual_native_bubble_hofer_energy_liminf
#print axioms actual_native_affine_bubble_energy_liminf
end CannasHarness.Smooth.Ch11HoferNativeBubble
