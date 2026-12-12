import CannasHarness.Chapter30ActualInjectiveOrbitDerivativeLocalEmbedding
import CannasHarness.Chapter30ActualRegularBookFiniteOrbitGerm

/-! For the original moment map, use the signed Hamiltonian
equation and nondegeneracy in the verified original native
orbit-jet proof. The resulting orbit map is locally injective
at the identity. An actual compact closed subgroup with its
identity isolated is discrete and hence finite. No closed
subgroup theorem or finite stabilizer is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRegularStabilizerFinite
open Ch30FiniteStabilizerChart

variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem actual_original_regular_fundamental_eq_zero_iff
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (p : M)
    (hR : Surjective (mfderiv IS Iμ μ p : E→L[ℝ]TD)) (x : D) :
    ψ.fundamental x p=0 ↔ x=0 := by
  letI := actualBookRegularAction ψ
  have hJ := actual_book_regular_moment_has_injective_original_orbit_jet ψ η μ hμ p hR
  let J : D→L[ℝ]E := actualNativeOrbitJet (G:=G) (D:=D) p
  change J x=0 ↔ x=0
  exact ⟨fun h=>hJ (h.trans (J.map_zero).symm),fun h=>(congrArg J h).trans J.map_zero⟩

theorem actual_original_regular_stabilizer_path_jet_zero
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (p : M)
    (hR : Surjective (mfderiv IS Iμ μ p : E→L[ℝ]TD))
    (u : ℝ→G) (t : ℝ) (h1 : u t=1)
    (hu : MDifferentiableAt 𝓘(ℝ,ℝ) ID u t)
    (hK : ∀ᶠ s in 𝓝 t,u s∈ψ.stabilizer p) :
    mfderiv 𝓘(ℝ,ℝ) ID u t=0 := by
  letI := actualBookRegularAction ψ
  let f : G→M := fun g=>ψ.action g p
  have hs : ContMDiff ID IS ∞ f := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have he : (f∘u)=ᶠ[𝓝 t](fun _ : ℝ=>p) := hK.mono fun _ ht=>ht
  have hz : mfderiv 𝓘(ℝ,ℝ) IS (f∘u) t=0 := by rw [he.mfderiv_eq,mfderiv_const]
  have hc := mfderiv_comp t (hs.mdifferentiableAt (by simp)) hu
  rw [h1,hz] at hc
  let J : D→L[ℝ]E := actualNativeOrbitJet (G:=G) (D:=D) p
  have hJ := actual_book_regular_moment_has_injective_original_orbit_jet ψ η μ hμ p hR
  have hc' : 0=J.comp (mfderiv 𝓘(ℝ,ℝ) ID u t) := hc
  apply ContinuousLinearMap.ext
  intro r
  apply hJ
  change J ((mfderiv 𝓘(ℝ,ℝ) ID u t) r)=J 0
  rw [J.map_zero]
  exact (congrArg (fun A : ℝ→L[ℝ]E=>A r) hc').symm

theorem actual_original_regular_stabilizer_identity_isolated [IsManifold 𝓘(ℝ,D) ∞ G]
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (p : M)
    (hR : Surjective (mfderiv IS Iμ μ p : E→L[ℝ]TD)) :
    ∃ U : Opens G,(1:G)∈U ∧ ∀ g∈U,g∈ψ.stabilizer p → g=1 := by
  letI := actualBookRegularAction ψ
  let f : G→M := fun g=>ψ.action g p
  have hf : ContMDiff ID IS ∞ f := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hJ := actual_book_regular_moment_has_injective_original_orbit_jet ψ η μ hμ p hR
  obtain ⟨U,hU,hInj⟩ := exists_actual_native_locally_injective_of_injective_jet f 1 hf hJ
  refine ⟨U,hU,fun g hg h=>?_⟩
  have he : f g=p := h
  exact hInj hg hU (he.trans (ψ.one p).symm)

theorem actual_original_regular_stabilizer_is_finite [IsManifold 𝓘(ℝ,D) ∞ G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space M]
    {ψ : SmoothAction D G E M} {η : SymplecticForm E M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (p : M)
    (hR : Surjective (mfderiv IS Iμ μ p : E→L[ℝ]TD)) : Finite (ψ.stabilizer p) := by
  let H := ψ.stabilizer p
  let f : G→M := fun g=>ψ.action g p
  have hfc : Continuous f := ψ.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hClosed : IsClosed (H:Set G) := isClosed_eq hfc continuous_const
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hClosed.isCompact
  obtain ⟨U,hU,hIso⟩ := actual_original_regular_stabilizer_identity_isolated μ hμ p hR
  have hSingle : (Subtype.val : H→G)⁻¹'(U:Set G)=({1}:Set H) := by
    ext k
    constructor
    · intro hk
      exact mem_singleton_iff.mpr (Subtype.ext (hIso k.val hk k.property))
    · intro hk
      rw [mem_singleton_iff.mp hk]
      exact hU
  have hOpen : IsOpen ({1}:Set H) := by
    rw [←hSingle]
    exact U.isOpen.preimage continuous_subtype_val
  letI : DiscreteTopology H := discreteTopology_of_isOpen_singleton_one hOpen
  exact finite_of_compact_of_discrete

#print axioms actual_original_regular_fundamental_eq_zero_iff
#print axioms actual_original_regular_stabilizer_path_jet_zero
#print axioms actual_original_regular_stabilizer_identity_isolated
#print axioms actual_original_regular_stabilizer_is_finite
end CannasHarness.Smooth.Ch30ActualRegularStabilizerFinite
