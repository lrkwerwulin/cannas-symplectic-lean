import CannasHarness.Chapter18ActualCompactBandExactSmoothPeriodFrame

/-! Independent end-to-end check of the exact nearby primary period
lattice using only actual original ordered maximal Hamiltonian clocks.
No period basis, section, family flow or Poincaré map is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11300000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace RawCorrectedCompactRegularExactPeriodLattice

open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular CannasHarness.Smooth.Ch18NativePeriodLattice
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

theorem raw_corrected_compact_band_complete_original_period_lattice
    (H : ActualJointHamiltonianData n E M) (c : Y) (C : Opens Y) (hc : c∈C)
    (hC : ∀ b∈C, CompactSpace (JointLevel (actualJointIntegralMap H.f) b))
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ q : JointLevel (actualJointIntegralMap H.f) b,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (p : JointLevel (actualJointIntegralMap H.f) c) :
    ∃ O : Opens Y, c∈O ∧ (O : Set Y) ⊆ C ∧
      ∃ σ : Y → M, ContMDiffOn IY IM ∞ σ (O : Set Y) ∧ σ c=p.val ∧
      ∃ v : Y → Fin n → Y, (∀ i, ContMDiffOn IY IY ∞ (fun b => v b i) (O : Set Y)) ∧
        (∀ b∈O, Function.Bijective (fun x : Y => ∑ i : Fin n, x i • v b i)) ∧
        ∀ b∈O, ∃ q : JointLevel (actualJointIntegralMap H.f) b, q.val=σ b ∧
          ∀ r : JointLevel (actualJointIntegralMap H.f) b, r∈connectedComponent q →
            ∀ t : Y, orderedNativeClocks H.clock t r.val = r.val ↔
              ∃ z : Fin n → ℤ, t = ∑ i : Fin n, (z i:ℝ) • v b i := by
  let f := actualJointIntegralMap H.f
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    simp [hdim,two_mul]
  let D := actualJointRegularAtlas (Q := Y) f c
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) (hReg c hc) hdim'
  let σ := D.actualNearbyLevelSection p
  have hSec := D.actualNearbyLevelSection_smooth_section p
  obtain ⟨O,hcO,hOC,hOS,v,hvs,hInv,hExact⟩ :=
    H.actual_compact_regular_band_exact_smooth_period_frame D p C hc hC hdim hReg
  refine ⟨O,hcO,hOC,σ,hSec.1.mono hOS,(D.actualNearbyLevelSection_at_center p).2,v,hvs,?_,?_⟩
  · intro b hb
    have h : (fun x : Y => ∑ i : Fin n, x i • v b i) = periodFrameCLM (v b) :=
      funext (periodFrameCLM_apply (v b)) |>.symm
    rw [h]
    exact (hInv b hb).bijective
  · intro b hb
    let q : H.level b := ⟨σ b,hSec.2 _ (hOS hb)⟩
    refine ⟨q,rfl,?_⟩
    intro r hr t
    letI := hC b (hOC hb)
    let hcb : H.CompleteOnLevel b := H.compact_whole_level_original_complete
    have hfixed : orderedNativeClocks H.clock t r.val = r.val ↔ (H.flowOrbit hcb r t).val = r.val := by
      change H.actualAmbientJointEndpoint t r.val = r.val ↔ _
      rw [H.actualAmbientJointEndpoint_agrees_levelOrbit hcb r t]
    have hmemb : (H.flowOrbit hcb r t).val = r.val ↔ t ∈ H.periodGroup hcb r :=
      ⟨fun he => (H.mem_periodGroup hcb r t).mpr (Subtype.ext he),
       fun he => congrArg Subtype.val ((H.mem_periodGroup hcb r t).mp he)⟩
    have hComb := hExact b hb q r hcb rfl hr t
    have h𝕀 : (∃ z : IntPeriodBlock n, t = periodFrameCLM (v b) (castBlock z)) ↔
        (∃ z : Fin n → ℤ, t = ∑ i : Fin n, (z i:ℝ) • v b i) := by
      simp only [periodFrameCLM_apply,castBlock]
    exact hfixed.trans (hmemb.trans (hComb.trans h𝕀))

#print axioms raw_corrected_compact_band_complete_original_period_lattice
end RawCorrectedCompactRegularExactPeriodLattice
