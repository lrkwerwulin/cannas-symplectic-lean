import CannasHarness.Chapter23ActualStabilizerGraphFiber

/-! Literal orbit and stabilizer graph statements for the actual action.
No provided constant rank, nonzero moments, freeness, group slices, or
ambient orbit chart appears in the premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set ChartedSpace Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch23ActualOrbit
open CannasHarness.Smooth.Ch22HW17.ConstantRank
namespace RawNonfreeOrbitGraph
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
variable (ψ : SmoothAction D G E M) (p : M)
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)

theorem original_compact_orbit_ambient_graph [CompactSpace G] [T2Space M] :
    ∃ (U : Set M) (R N : Submodule ℝ E) (L : E ≃L[ℝ] (R×N))
      (W : Set R) (γ : R → N),
      IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt E p).source ∧ IsOpen W ∧
      ContDiffOn ℝ ∞ γ W ∧
      Module.finrank ℝ R =
        Module.finrank ℝ (mfderiv IG IM (fun g => ψ.action g p) (1:G)).range ∧
      (chartAt E p) '' (U ∩ Set.range (fun g => ψ.action g p)) =
        (fun w : R => L.symm (w,γ w)) '' W := by
  obtain ⟨H⟩ := actual_orbit_chart_graph ψ p
  obtain ⟨W,hW,hp,hs,hg⟩ := actualOrbit_representedByGraph ψ p H
  exact ⟨W,_,H.complement,H.targetLinear,H.V,H.graph,hW,hp,hs,H.openV,H.graphSmooth,
    orbitCoord_fderiv_rank ψ p _ (orbitCoordDomain_base ψ p),hg⟩

theorem original_actual_stabilizer_fiber :
    ∃ (K : Submodule ℝ D) (L : D ≃L[ℝ] D) (U : Set K) (W : Set G) (j : K → G),
      L.toContinuousLinearMap = mfderiv IG IG (chartAt D (1:G)).symm (chartAt D (1:G) 1) ∧
      K = ((mfderiv IG IM (fun g => ψ.action g p) (1:G)) : D →L[ℝ] E).ker.comap
        L.toLinearEquiv.toLinearMap ∧
      IsOpen U ∧ IsOpen W ∧ (1:G) ∈ W ∧ ContMDiffOn 𝓘(ℝ,K) IG ∞ j U ∧
      W ∩ {g : G | ψ.action g p = p} = j '' U := by
  obtain ⟨H⟩ := actual_orbit_chart_graph ψ p
  obtain ⟨L,hL,hK⟩ := orbitCoord_kernel_at_unit ψ p
  exact ⟨_,L,H.U,orbitGraphWindow ψ p H,verticalStabilizerParam ψ p H,hL,hK,H.openU,
    orbitGraphWindow_open ψ p H,orbitGraphWindow_one ψ p H,
    verticalStabilizerParam_smooth ψ p H,actual_local_stabilizer_exact ψ p H⟩

#print axioms original_compact_orbit_ambient_graph
#print axioms original_actual_stabilizer_fiber
end RawNonfreeOrbitGraph
