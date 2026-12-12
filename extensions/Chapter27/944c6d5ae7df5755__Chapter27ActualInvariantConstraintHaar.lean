import CannasHarness.Chapter27HaarFixedSymplecticTangent
import Mathlib.Analysis.Calculus.FDeriv.Comp

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf
open Ch27HaarFixedTangent Ch27MorseFixed
open CannasHarness.Chapter28CompactFixedTangentAverage

variable {G E : Type} {Y : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace E] [CompleteSpace Y] in
/-- Differentiating a genuine original local invariance gives an invariant
constraint derivative at the fixed coordinate center. -/
theorem actual_invariant_fderiv_center (R : G →* (E ≃L[ℝ] E))
    (f : E → Y) (D : E →L[ℝ] Y) (hD : HasFDerivAt f D 0)
    (U : Set E) (hU : IsOpen U) (h0 : (0 : E)∈U)
    (hInv : ∀ a y, y∈U → f (R a y)=f y) (a : G) (u : E) :
    D (R a u) = D u := by
  have hE : f ∘ R a =ᶠ[𝓝 (0 : E)] f := by
    filter_upwards [hU.mem_nhds h0] with y hy
    exact hInv a y hy
  have hP : HasFDerivAt f D (R a 0) := by simpa only [map_zero] using hD
  have hComp := hP.comp (0 : E) (R a).toContinuousLinearMap.hasFDerivAt
  have h := hComp.fderiv.symm.trans (hE.fderiv_eq.trans hD.fderiv)
  exact congrArg (fun A : E →L[ℝ] Y => A u) h

local instance parameterMeasurable : MeasurableSpace G := borel G
local instance parameterBorel : BorelSpace G := ⟨rfl⟩

/-- The actual invariant derivative takes exactly the same value on the
genuine normalized Haar projection, not a chosen invariant complement. -/
theorem actual_invariant_clm_haar_projection
    (R : G →* (E ≃L[ℝ] E)) (hR : Continuous (fun a => (R a).toContinuousLinearMap))
    (D : E →L[ℝ] Y) (hD : ∀ a u, D (R a u)=D u) (v : E) :
    D (haarFixedProjection R v) = D v := by
  have hi : Integrable (fun a : G => R a v) (compactProbabilityHaar (G := G)) :=
    (hR.clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change D (∫ a, R a v ∂(compactProbabilityHaar (G := G))) = D v
  rw [← D.integral_comp_comm hi]
  have hv : (fun a : G => D (R a v)) = fun _ : G => D v := funext fun a => hD a v
  rw [hv]
  simp

/-- Surjectivity of the ORIGINAL invariant derivative already holds on
the exact genuine fixed tangent subspace. -/
theorem actual_invariant_clm_surj_on_fixed_tangent
    (R : G →* (E ≃L[ℝ] E)) (hR : Continuous (fun a => (R a).toContinuousLinearMap))
    (D : E →L[ℝ] Y) (hD : ∀ a u, D (R a u)=D u) (hSurj : Surjective D) :
    Surjective (D.comp (fixedVectorSubspace R).subtypeL) := by
  intro y
  obtain ⟨v,hv⟩ := hSurj y
  exact ⟨⟨haarFixedProjection R v,haarFixedProjection_mem R v⟩,
    (actual_invariant_clm_haar_projection R hR D hD v).trans hv⟩

#print axioms actual_invariant_fderiv_center
#print axioms actual_invariant_clm_haar_projection
#print axioms actual_invariant_clm_surj_on_fixed_tangent
end CannasHarness.Smooth.Ch27ActualRegularLeaf
