import CannasHarness.CodexAIGCToric
import CannasHarness.CodexAIGCChapter23MomentImage
import CannasHarness.CodexAIGCUnnumbered27RegularMomentKernel
import CannasHarness.NativeInjectiveDifferentialLocal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Actual general-dimensional regular toric orbit geometry

No finite-stabilizer or Lagrangian-orbit assumption is supplied.
For a regular Hamiltonian moment point with compact acting group, the actual
stabilizer is proved discrete and finite via an actual local injection of
the orbit map. For a toric action, the actual infinitesimal orbit equals
the actual moment kernel and is Lagrangian. Historical native regularity and
kernel theorems are reused, not re-proved. This is not Delzant classification.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RegularToricOrbitGeometry
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch27RegularMomentKernel
open CannasHarness.NativeInjectiveDifferentialLocal

section FiniteStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

omit [CompactSpace G] [T2Space M] in
/-- An actual open identity neighborhood meets the actual stabilizer only in 1. -/
theorem stabilizer_identity_isolated_of_injective_orbit
    (ψ : SmoothAction D G E M) (p : M)
    (hinj : Function.Injective (orbitLinear ψ p)) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧
      ∀ g ∈ W, ψ.action g p = p → g = 1 := by
  have ho : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (fun g : G ↦ ψ.action g p) :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨W,hW,h1,hj⟩ := exists_open_injOn_of_injective_mfderiv
    (fun g : G ↦ ψ.action g p) 1 ho hinj
  refine ⟨W,hW,h1,fun g hg hgp ↦ ?_⟩
  exact hj hg h1 (hgp.trans (ψ.one p).symm)

omit [CompactSpace G] [T2Space M] in
/-- The stabilizer has its actual subgroup topology, not a transported discrete one. -/
theorem stabilizer_discrete_of_injective_orbit
    (ψ : SmoothAction D G E M) (p : M)
    (hinj : Function.Injective (orbitLinear ψ p)) :
    DiscreteTopology ↥(ψ.stabilizer p) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ,D) ∞
  obtain ⟨W,hW,h1,hWstab⟩ := stabilizer_identity_isolated_of_injective_orbit ψ p hinj
  apply discreteTopology_of_isOpen_singleton_one
  have he : ((↑) : ↥(ψ.stabilizer p) → G) ⁻¹' W = {1} := by
    ext g
    constructor
    · intro hg
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      exact hWstab g.val hg g.property
    · intro hg
      rw [Set.mem_singleton_iff.mp hg]
      exact h1
  rw [← he]
  exact hW.preimage continuous_subtype_val

/-- Compactness of the acting group plus native regular orbit differential
makes the ACTUAL stabilizer a finite group. No effectivity is assumed. -/
theorem stabilizer_finite_of_injective_orbit
    (ψ : SmoothAction D G E M) (p : M)
    (hinj : Function.Injective (orbitLinear ψ p)) :
    Finite ↥(ψ.stabilizer p) := by
  letI := stabilizer_discrete_of_injective_orbit ψ p hinj
  have ho : Continuous (fun g : G ↦ ψ.action g p) :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  have hc : IsClosed (ψ.stabilizer p : Set G) :=
    isClosed_singleton.preimage ho
  letI : CompactSpace ↥(ψ.stabilizer p) :=
    (isCompact_iff_compactSpace).mp hc.isCompact
  exact finite_of_compact_of_discrete

/-- Regularity alone supplies injectivity via the already accepted native
moment image theorem; the stabilizer is not assumed finite. -/
theorem regular_hamiltonian_stabilizer_finite
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    Finite ↥(ψ.stabilizer p) :=
  stabilizer_finite_of_injective_orbit ψ p
    ((moment_surjective_iff_orbit_injective ψ w μ hm p).mp hreg)
end FiniteStabilizer

section Toric
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [CompactSpace G] [T2Space M] in
/-- At any regular toric point the ACTUAL infinitesimal orbit is EXACTLY
the kernel of the ACTUAL moment differential. -/
theorem regular_toric_orbit_eq_momentKernel
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    ch27InfinitesimalOrbit ψ p = (momentLinear (E := E) μ p).ker := by
  let O : Submodule ℝ E := ch27InfinitesimalOrbit ψ p
  let K : Submodule ℝ E := (momentLinear (E := E) μ p).ker
  have hle : O ≤ K := ch27InfinitesimalOrbit_le_momentKernel ψ w μ ht.moment_map p
  have hj := (moment_surjective_iff_orbit_injective ψ w μ ht.moment_map p).mp hreg
  have hO : Module.finrank ℝ O = Module.finrank ℝ D := LinearMap.finrank_range_of_inj hj
  have hK := LinearMap.finrank_range_add_finrank_ker (momentLinear (E := E) μ p).toLinearMap
  rw [LinearMap.range_eq_top.mpr hreg,finrank_top] at hK
  have hdual : Module.finrank ℝ (D →L[ℝ] ℝ) = Module.finrank ℝ D := by
    rw [← (LinearMap.toContinuousLinearMap : Module.Dual ℝ D ≃ₗ[ℝ] (D →L[ℝ] ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  have hK' : Module.finrank ℝ (D →L[ℝ] ℝ) + Module.finrank ℝ K = Module.finrank ℝ E := hK
  rw [hdual] at hK'
  have hd := ht.half_dimension
  have hKd : Module.finrank ℝ K = Module.finrank ℝ D := by omega
  have heq : O = K := Submodule.eq_of_le_of_finrank_eq hle (hO.trans hKd.symm)
  exact heq

omit [CompactSpace G] [T2Space M] in
/-- Native self-orthogonality/Lagrangian conclusion on the actual orbit tangent. -/
theorem regular_toric_orbit_lagrangian
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    CannasHarness.Linear.IsLagrangian (nativeBilin w p) (ch27InfinitesimalOrbit ψ p) := by
  rw [regular_toric_orbit_eq_momentKernel ψ w μ ht p hreg]
  exact ker_lagrangian_of_regular_halfDimensional ψ w μ ht.moment_map p hreg ht.half_dimension

omit [CompactSpace G] [T2Space M] in
/-- The precise native RIGHT-orthogonal equality required by the frozen
finite-isotropy lemma; no Lagrangian input is supplied. -/
theorem regular_toric_orbit_right_selfOrthogonal
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    (nativeBilin w p).orthogonal (ch27InfinitesimalOrbit ψ p) = ch27InfinitesimalOrbit ψ p := by
  have hk : (nativeBilin w p).orthogonal (ch27InfinitesimalOrbit ψ p) =
      (momentLinear (E := E) μ p).ker := by
    ext U
    have h := ch27MomentKernel_iff_orbitOrthogonal ψ w μ ht.moment_map p U
    constructor
    · intro hU
      apply h.mpr
      intro V hV
      exact (nativeBilin_apply w p (V : E) U).symm.trans (hU V hV)
    · intro hU V hV
      exact (nativeBilin_apply w p (V : E) U).trans (h.mp hU V hV)
  exact hk.trans (regular_toric_orbit_eq_momentKernel ψ w μ ht p hreg).symm

/-- The actual general-dimensional regular toric package, BEFORE any
faithful-derivative or free-action conclusion. -/
theorem regular_toric_lagrangian_and_finite_stabilizer
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    CannasHarness.Linear.IsLagrangian (nativeBilin w p) (ch27InfinitesimalOrbit ψ p) ∧
      Finite ↥(ψ.stabilizer p) :=
  ⟨regular_toric_orbit_lagrangian ψ w μ ht p hreg,
    regular_hamiltonian_stabilizer_finite ψ w μ ht.moment_map p hreg⟩
end Toric
end CannasHarness.Chapter28RegularToricOrbitGeometry
