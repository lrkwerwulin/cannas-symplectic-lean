import CannasHarness.Chapter28ActualRadialMomentNeighborhood

/-! Actual native zero differential implies equality along the
CONSTRUCTED radial path in the SAME achieved domain. No connectedness
of an arbitrary open set, unproved path or constant-of-motion witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeRadialMomentConstancy
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28ActualRadialMomentNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N} (P : ActualRadialOrbitTube ψ p C)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => TubeQuotient P.tube
local instance quotientCharts : ChartedSpace E Q := tubeChartedSpace P.tube

/-- The ordinary real derivative/mean-value theorem is applied to an
ACTUAL all-time smooth radial path staying inside the smaller core. -/
theorem native_radial_scalar_constant
    (V : Set Q) (hV : IsOpen V) (f : Q→ℝ) (hf : ContMDiffOn IE IR ∞ f V)
    (hd : ∀ x∈V,∀ v : E,mfderiv IE IR f x v=0)
    (q : Q) (hq : q∈actualRadialCore P V) : f q=f (radialMap P.tube 0 q) := by
  let gamma : ℝ→Q := fun t ↦ actualMomentRadialPath P (q,t)
  have hg : ContMDiff IR IE ∞ gamma :=
    (actualMomentRadialPath_smooth P).comp (contMDiff_const.prodMk contMDiff_id)
  have hStay (t : ℝ) : gamma t∈V := actualRadialCore_subset P V (actualMomentRadialPath_stays P V q hq t)
  have hfg : ContMDiff IR IR ∞ (f ∘ gamma) := hf.comp_contMDiff hg hStay
  have hDer (t : ℝ) : deriv (f ∘ gamma) t=0 := by
    have hF := ((hf (gamma t) (hStay t)).contMDiffAt (hV.mem_nhds (hStay t))).mdifferentiableAt (by simp)
    have hComp := mfderiv_comp t hF (hg.mdifferentiableAt (x := t) (by simp))
    have hVal := congrArg (fun A : ℝ→L[ℝ]ℝ ↦ A (1 : ℝ)) hComp
    have hZero : (show ℝ from mfderiv IR IR (f ∘ gamma) t (1 : ℝ))=0 :=
      hVal.trans (hd (gamma t) (hStay t) (mfderiv IR IE gamma t (1 : ℝ)))
    rw [mfderiv_eq_fderiv] at hZero
    exact hZero
  have h := is_const_of_deriv_eq_zero (hfg.contDiff.differentiable (by simp)) hDer (1 : ℝ) 0
  change f (actualMomentRadialPath P (q,1))=f (actualMomentRadialPath P (q,0)) at h
  rw [actualMomentRadialPath_one,actualMomentRadialPath_zero] at h
  exact h.symm

/-- SAME full-zero-orbit normalization removes constants on EVERY
actual radial component, without assuming connectedness of V. -/
theorem native_radial_scalar_zero
    (V : Set Q) (hV : IsOpen V) (f : Q→ℝ) (hf : ContMDiffOn IE IR ∞ f V)
    (hd : ∀ x∈V,∀ v : E,mfderiv IE IR f x v=0)
    (hz : ∀ x∈zeroOrbit P.tube,f x=0)
    (q : Q) (hq : q∈actualRadialCore P V) : f q=0 := by
  have he := native_radial_scalar_constant P V hV f hf hd q hq
  have hr : radialMap P.tube 0 q∈zeroOrbit P.tube := by
    have h := actualMomentRadialPath_endpoint P q
    rwa [actualMomentRadialPath_one] at h
  exact he.trans (hz _ hr)

end CannasHarness.Chapter28NativeRadialMomentConstancy
