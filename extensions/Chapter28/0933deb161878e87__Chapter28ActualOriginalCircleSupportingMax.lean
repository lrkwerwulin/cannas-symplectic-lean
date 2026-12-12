import CannasHarness.Chapter28ActualLocalMaximumConnectedMoment
import CannasHarness.Chapter27OriginalCircleA1ConnectedMomentFibers

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalCircleSupportingMax
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27OriginalLevelGerms
open CannasHarness.Smooth.Ch27ActualFiniteLevelStack
open CannasHarness.Chapter28ActualLocalMaximumConnectedMoment

variable {D E G M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- A true local maximum of an ORIGINAL compact circle moment
component is global. Original §27.1 supplies the whole genuine
preconnected level; the actual original regular/Morse–Bott local
germs supply constancy of its literal upper-approach flag. No
critical component, compact local maximum set, or numerical
spectral assumption is supplied. -/
theorem actualOriginalCircle_local_max_global
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap ψ Ω μ)
    (hdim : finrank ℝ D=1) (v:D) (hv:v≠0)
    (p:M) (hp:IsLocalMax (fun q : M↦μ q v) p) :
    ∀ q : M,μ q v≤μ p v := by
  let f : M→ℝ := fun x↦μ x v
  let c := f p
  let K := {x:M | f x=c}
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp
    (actual_original_circle_scalar_levels_preconnected ψ Ω μ hμ hdim v hv c)
  let p₀ : K := ⟨p,rfl⟩
  have hProfile := actual_original_circle_level_profile_locallyConstant ψ Ω μ hμ hdim v hv c
  have hSame (q:M)(hq:f q=c) :
      (q∈closure {x | f p<f x}↔p∈closure {x | f p<f x}) := by
    let q₀ : K := ⟨q,hq⟩
    have he := hProfile.apply_eq_of_preconnectedSpace q₀ p₀
    exact Iff.of_eq (congrArg Prod.snd he)
  exact actual_local_maximum_global_of_upper_profile f
    (hμ.smooth.clm_apply contMDiff_const).continuous p hp hSame

end CannasHarness.Chapter28ActualOriginalCircleSupportingMax
