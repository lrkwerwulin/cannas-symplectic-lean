import CannasHarness.Chapter18ActualCompactBandNormalizedActionCoordinates

/-! Original regular-value base, actual native Hamiltonian times and
the normalized radial action coordinates. This client supplies no
period, section, common clock extension, angle chart or model form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace RawCorrectedCompactRegularActionCoordinates

open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular CannasHarness.Smooth.Ch18NativePeriodLattice
open CannasHarness.Smooth.Ch18RadialPrimitive
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

theorem raw_corrected_compact_band_normalized_actual_action
    (H : ActualJointHamiltonianData n E M) (c : Y) (C : Opens Y) (hc : c∈C)
    (hC : ∀ b∈C, CompactSpace (JointLevel (actualJointIntegralMap H.f) b))
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ q : JointLevel (actualJointIntegralMap H.f) b,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (p : JointLevel (actualJointIntegralMap H.f) c) :
    ∃ ε > (0:ℝ), Metric.ball c ε ⊆ C ∧
      ∃ σ : Y → M, ContMDiffOn IY IM ∞ σ (Metric.ball c ε) ∧ σ c=p.val ∧
      ∃ v : Y → Fin n → Y,
        (∀ i, ContDiffOn ℝ ∞ (fun b => v b i) (Metric.ball c ε)) ∧
        (∀ b∈Metric.ball c ε, ∃ q : JointLevel (actualJointIntegralMap H.f) b, q.val=σ b ∧
          ∀ r : JointLevel (actualJointIntegralMap H.f) b, r∈connectedComponent q →
            ∀ t : Y, orderedNativeClocks H.clock t r.val = r.val ↔
              ∃ z : Fin n → ℤ, t = ∑ i : Fin n, (z i:ℝ) • v b i) ∧
        (∀ i b, b ∈ Metric.ball c ε → extDeriv (originalPeriodPoincareOneForm (fun x => v x i)) b=0) ∧
        ∃ I : Y → Y, ContDiffOn ℝ ∞ I (Metric.ball c ε) ∧ I c=0 ∧
          (∀ b i, I b i = ∫ t in (0:ℝ)..1, ∑ j : Fin n, v (c+t • (b-c)) i j * (b-c) j) ∧
          (∀ b ∈ Metric.ball c ε, ∀ u i, fderiv ℝ I b u i = ∑ j : Fin n, v b i j * u j) ∧
          ∃ e : PartialDiffeomorph IY IY Y Y ∞,
            c ∈ e.source ∧ e.source ⊆ Metric.ball c ε ∧ e.toFun=I ∧ 0 ∈ e.target := by
  let f := actualJointIntegralMap H.f
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    simp [hdim,two_mul]
  let D := actualJointRegularAtlas (Q := Y) f c
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) (hReg c hc) hdim'
  let σ := D.actualNearbyLevelSection p
  have hSec := D.actualNearbyLevelSection_smooth_section p
  obtain ⟨ε,hε,v,hεC,hεS,hvs,_,hExact,hClose,hI,h0,hDer,e,he,hsub,hval,htgt⟩ :=
    H.actual_compact_regular_band_normalized_action_coordinates D p C hc hC hdim hReg
  refine ⟨ε,hε,hεC,σ,hSec.1.mono hεS,(D.actualNearbyLevelSection_at_center p).2,v,hvs,?_,
    hClose,normalizedActualAction v c,hI,h0,?_,?_,e,he,hsub,hval,htgt⟩
  · intro b hb
    let q : H.level b := ⟨σ b,hSec.2 _ (hεS hb)⟩
    refine ⟨q,rfl,?_⟩
    intro r hr t
    letI := hC b (hεC hb)
    let hcb : H.CompleteOnLevel b := H.compact_whole_level_original_complete
    have hfixed : orderedNativeClocks H.clock t r.val = r.val ↔ (H.flowOrbit hcb r t).val = r.val := by
      change H.actualAmbientJointEndpoint t r.val = r.val ↔ _
      rw [H.actualAmbientJointEndpoint_agrees_levelOrbit hcb r t]
    have hmemb : (H.flowOrbit hcb r t).val = r.val ↔ t ∈ H.periodGroup hcb r :=
      ⟨fun heq => (H.mem_periodGroup hcb r t).mpr (Subtype.ext heq),
       fun heq => congrArg Subtype.val ((H.mem_periodGroup hcb r t).mp heq)⟩
    have hComb := hExact b hb q r hcb rfl hr t
    have hCast : (∃ z : IntPeriodBlock n, t = periodFrameCLM (v b) (castBlock z)) ↔
        (∃ z : Fin n → ℤ, t = ∑ i : Fin n, (z i:ℝ) • v b i) := by
      simp only [periodFrameCLM_apply,castBlock]
    exact hfixed.trans (hmemb.trans (hComb.trans hCast))
  · intro b i
    unfold normalizedActualAction starRadialPotential starRadialIntegrand starRadialPoint originalPeriodPoincareCovector
    simp only [originalPeriodPoincareCovectorMap_eval]
  · intro b hb u i
    rw [(hDer b hb).fderiv,actualActionJacobian_apply]

#print axioms raw_corrected_compact_band_normalized_actual_action
end RawCorrectedCompactRegularActionCoordinates
