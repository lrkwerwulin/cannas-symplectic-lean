import CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
import CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalOverlapGaugePhase
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph

variable {N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

theorem actualPhysicalPotentialPhase_continuousOn (Q:Set V) (f:V→ℝ) (C:G)
    (hQ:UniqueDiffOn ℝ Q) (hf:ContDiffOn ℝ ∞ f Q) :
    ContinuousOn (actualPhysicalPotentialPhase Q f C) Q :=
  continuousOn_const.mul ((actualStockPeriodExp_native_smooth (K:=N)).continuous.comp_continuousOn
    (actualPhysicalGaugeAngle_contDiffOn Q f hQ hf).continuousOn)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- True native gauge equality gives literal torus phase equality
at the actual free witnesses. Continuity extends it across the
whole genuine overlap if those witnessed values are dense. The
free witness requirement is not replaced by effectivity alone. -/
theorem actualOriginalOverlapGaugePhase_eq_of_free_dense
    (ψ:SmoothAction D G E M) (ν:M→V)
    (hP:Convex ℝ (range ν)) (hi:(interior (range ν)).Nonempty)
    (U₀ U₁:Set V) (ho₀:IsOpen U₀) (ho₁:IsOpen U₁)
    (f₀ f₁:V→ℝ) (C₀ C₁:G)
    (hf₀:ContDiffOn ℝ ∞ f₀ (range ν∩U₀)) (hf₁:ContDiffOn ℝ ∞ f₁ (range ν∩U₁))
    (hSame:EqOn (actualNativePhysicalGaugeMap ψ ν (range ν∩U₀) f₀ C₀)
      (actualNativePhysicalGaugeMap ψ ν (range ν∩U₁) f₁ C₁) (ν ⁻¹' (U₀∩U₁)))
    (J:Set V) (hJ:J⊆range ν∩(U₀∩U₁)) (hDense:range ν∩(U₀∩U₁)⊆closure J)
    (hFree:∀v∈J,∃x:M,ν x=v ∧ Injective (fun g:G↦ψ.action g x)) :
    EqOn (actualPhysicalPotentialPhase (range ν∩U₀) f₀ C₀)
      (actualPhysicalPotentialPhase (range ν∩U₁) f₁ C₁) (range ν∩(U₀∩U₁)) := by
  have he : EqOn (actualPhysicalPotentialPhase (range ν∩U₀) f₀ C₀)
      (actualPhysicalPotentialPhase (range ν∩U₁) f₁ C₁) J := by
    intro v hv
    obtain ⟨x,hx,hinj⟩ := hFree v hv
    have hx' : ν x∈U₀∩U₁ := hx.symm ▸ (hJ hv).2
    have h := hSame (show x∈ν ⁻¹' (U₀∩U₁) from hx')
    change ψ.action (actualPhysicalPotentialPhase (range ν∩U₀) f₀ C₀ (ν x)) x=
      ψ.action (actualPhysicalPotentialPhase (range ν∩U₁) f₁ C₁ (ν x)) x at h
    rw [hx] at h
    exact hinj h
  have hu := uniqueDiffOn_convex hP hi
  exact he.of_subset_closure
    ((actualPhysicalPotentialPhase_continuousOn _ f₀ C₀ (hu.inter ho₀) hf₀).mono (fun _ hv↦⟨hv.1,hv.2.1⟩))
    ((actualPhysicalPotentialPhase_continuousOn _ f₁ C₁ (hu.inter ho₁) hf₁).mono (fun _ hv↦⟨hv.1,hv.2.2⟩))
    hJ hDense

#print axioms actualOriginalOverlapGaugePhase_eq_of_free_dense
end CannasHarness.Chapter28ActualOriginalOverlapGaugePhase
