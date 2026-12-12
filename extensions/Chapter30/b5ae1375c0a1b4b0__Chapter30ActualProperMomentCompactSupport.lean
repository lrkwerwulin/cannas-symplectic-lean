import CannasHarness.Chapter30ActualCompactNormalizedMomentField
import Mathlib.Topology.Maps.Proper.Basic

/-! At the original proper scalar moment map, actual compactly
supported global smooth normal section. Its derivative is exactly a
scalar bump of the actual moment; the support is trapped in the
preimage of the closed moment band, ready for later Haar averaging. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section
open Set Function Filter Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Construct an actual globally smooth compactly supported section
with differential exactly the native positive-width scalar bump of μ.
The original μ is proper and actually regular at all points of its
zero level. The field is not yet claimed invariant. -/
theorem actual_proper_moment_compact_supported_transverse_field
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hReg : ∀ p, μ p=0 → Surjective (show E →L[ℝ] ℝ from mfderiv IE IR μ p)) :
    ∃ (c : ContDiffBump (0:ℝ)) (V : SmoothVectorField E M),
      (∀ p, (show E →L[ℝ] ℝ from mfderiv IE IR μ p) (V.atPoint p)=c (μ p)) ∧
      closure {p | V.atPoint p≠0} ⊆ μ ⁻¹' Metric.closedBall 0 c.rOut ∧
      IsCompact (closure {p | V.atPoint p≠0}) := by
  let K := μ ⁻¹' ({0} : Set ℝ)
  have hK : IsCompact K := hProper.isCompact_preimage isCompact_singleton
  obtain ⟨W,N,hW,hKW,hN,hDer⟩ := actual_native_compact_regular_set_moment_field
    μ hμ K hK (fun p hp => hReg p (Set.mem_singleton_iff.mp hp))
  let bad : Set ℝ := μ '' Wᶜ
  have hBad : IsClosed bad := hProper.isClosedMap _ hW.isClosed_compl
  have h0 : (0:ℝ)∈badᶜ := by
    rintro ⟨q,hq,hμq⟩
    have hqK : q∈K := Set.mem_singleton_iff.mpr hμq
    exact hq (hKW hqK)
  obtain ⟨r,hr,hClean⟩ := Metric.mem_nhds_iff.mp (hBad.isOpen_compl.mem_nhds h0)
  let c : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by linarith,by linarith⟩
  let b : M → ℝ := c ∘ μ
  have hbb : ContMDiff IE IR ∞ b := c.contDiff.contMDiff.comp hμ
  have hBand : IsClosed (μ ⁻¹' Metric.closedBall 0 c.rOut) :=
    Metric.isClosed_closedBall.preimage hμ.continuous
  have hsuppBand : tsupport b ⊆ μ ⁻¹' Metric.closedBall 0 c.rOut := by
    apply closure_minimal _ hBand
    intro p hp
    have hpc : μ p∈support c := hp
    have hpts : μ p∈tsupport c := subset_closure hpc
    rwa [c.tsupport_eq] at hpts
  have hBandW : μ ⁻¹' Metric.closedBall 0 c.rOut ⊆ W := by
    intro p hp
    have hl : c.rOut<r := by change r/2<r; linarith
    have hCleanP : μ p∈badᶜ := hClean (Metric.closedBall_subset_ball hl hp)
    by_contra hn
    exact hCleanP ⟨p,hn,rfl⟩
  have hSuppW : tsupport b ⊆ W := hsuppBand.trans hBandW
  let V : SmoothVectorField E M :=
    ⟨fun p => b p • N p, (hbb.contMDiffOn (s:=W)).smul_section_of_tsupport hW hSuppW hN⟩
  have hd (p : M) : (show E →L[ℝ] ℝ from mfderiv IE IR μ p) (V.atPoint p)=c (μ p) := by
    let D : E →L[ℝ] ℝ := mfderiv IE IR μ p
    let Np : E := N p
    change D (b p • Np)=b p
    rw [map_smul]
    by_cases h : p∈W
    · have hv : D Np=1 := hDer p h
      rw [hv,smul_eq_mul,mul_one]
    · have hb0 : b p=0 := by
        by_contra hnonzero
        exact h (hSuppW (subset_closure hnonzero))
      rw [hb0,zero_smul]
  have hVS : closure {p | V.atPoint p≠0} ⊆ μ ⁻¹' Metric.closedBall 0 c.rOut := by
    apply closure_minimal _ hBand
    intro p hp
    apply hsuppBand
    apply subset_closure
    change b p≠0
    intro h
    exact hp (show V.atPoint p=0 by change b p • N p=0; rw [h,zero_smul])
  exact ⟨c,V,hd,hVS,
    (hProper.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hVS⟩

#print axioms actual_proper_moment_compact_supported_transverse_field
end CannasHarness.Smooth.Ch30ActualCircleCoupling
