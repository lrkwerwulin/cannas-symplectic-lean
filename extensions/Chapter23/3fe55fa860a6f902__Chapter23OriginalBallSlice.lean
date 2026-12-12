import CannasHarness.Chapter23OriginalFreeCompactQuotient
import CannasHarness.CodexAIGCFlow
import CannasHarness.CodexAIGCSlices
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23FreeBallSlice
open Ch23FreeCompact Ch23ProperSlice Ch23MomentImage
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G]
  [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "k" => Module.finrank ℝ E - Module.finrank ℝ D
local notation "H" => EuclideanSpace ℝ (Fin k)

/-- ORIGINAL23.5, with a literal Euclidean ball and ALL sufficiently
small positive radii, not merely an unspecified open slice parameter set.
No slice, orbit immersion or local product witness is supplied. -/
theorem freeSlice_all_small_radii (ψ : SmoothAction D G E M) (p : M)
    (hfree : ψ.stabilizer p = ⊥) :
    ∃ δ : ℝ, 0 < δ ∧ k + Module.finrank ℝ D = Module.finrank ℝ E ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ → Nonempty (SliceChart ψ p k ε) := by
  have hf : ∀ g : G, ψ.action g p = p → g = 1 := by
    intro g hg
    have hm : g ∈ ψ.stabilizer p := hg
    rwa [hfree] at hm
  obtain ⟨K,W,d,_c,hK,hW,h0,hd,_hp,he,hF,hI,_rest⟩ :=
    (exists_free_native_quotient_chart ψ p hf).2.2
  have ho := nativeOrbitDifferential_injective_of_free ψ p hf
  let A : H ≃L[ℝ] K := orbitComplementModel (orbitLinear ψ p) ho K hK
  have hdim : k + Module.finrank ℝ D = Module.finrank ℝ E := by
    have h1 := (LinearEquiv.ofInjective (orbitLinear ψ p) ho).finrank_eq
    have h2 := (Submodule.prodEquivOfIsCompl _ _ hK).finrank_eq
    rw [Module.finrank_prod, ← h1] at h2
    omega
  have hAW : IsOpen (A ⁻¹' W) := hW.preimage A.continuous
  have hA0 : (0 : H) ∈ A ⁻¹' W := by simpa only [mem_preimage, map_zero] using h0
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hAW 0 hA0
  refine ⟨δ,hδ,hdim,?_⟩
  intro ε hε hεδ
  have hb : ∀ u ∈ Metric.ball (0 : H) ε, A u ∈ W := by
    intro u hu
    exact hball (lt_of_lt_of_le hu hεδ)
  let L := (Homeomorph.prodCongr (Homeomorph.refl G) A.toHomeomorph).toOpenPartialHomeomorph
  let e0 := L.trans d
  let U : Set (G × H) := univ ×ˢ Metric.ball 0 ε
  let e := e0.restrOpen U (isOpen_univ.prod Metric.isOpen_ball)
  have hsrc0 (z : G × H) : z ∈ e0.source ↔ A z.2 ∈ W := by
    change (z ∈ (univ : Set (G × H)) ∧ (z.1,A z.2) ∈ d.source) ↔ _
    rw [hd]
    simp only [mem_univ, mem_prod, true_and]
  have hsub : U ⊆ e0.source := by
    intro z hz
    exact (hsrc0 z).mpr (hb z.2 hz.2)
  have hsrc : e.source = U := by
    ext z
    change (z ∈ e0.source ∧ z ∈ U) ↔ z ∈ U
    exact ⟨fun hz => hz.2, fun hz => ⟨hsub hz,hz⟩⟩
  have hmap : MapsTo (fun z : G × H => (z.1,A z.2)) e.source d.source := by
    intro z hz
    rw [hsrc] at hz
    rw [hd]
    exact ⟨mem_univ _,hb z.2 hz.2⟩
  have hL : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,H)) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞
      (fun z : G × H => (z.1,A z.2)) :=
    contMDiff_fst.prodMk (A.contDiff.contMDiff.comp contMDiff_snd)
  have heF : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,H)) 𝓘(ℝ,E) ∞ e e.source :=
    hF.comp hL.contMDiffOn hmap
  have ht : e.target ⊆ d.target := fun _ hq => hq.1.1
  have hLI : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,K)) (𝓘(ℝ,D).prod 𝓘(ℝ,H)) ∞
      (fun z : G × K => (z.1,A.symm z.2)) :=
    contMDiff_fst.prodMk (A.symm.contDiff.contMDiff.comp contMDiff_snd)
  have heI : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,H)) ∞ e.symm e.target :=
    hLI.comp_contMDiffOn (hI.mono ht)
  have hcenter : e (1,0) = p := by
    change d (1,A 0) = p
    rw [map_zero, he (hd.symm ▸ ⟨mem_univ _,h0⟩)]
    change ψ.action 1 (chartSlice p K 0) = p
    rw [ψ.one,chartSlice_zero]
  refine ⟨{
    chart := e
    source_eq := hsrc
    centered := hcenter
    smooth := heF
    smooth_inverse := heI
    action_formula := ?_ }⟩
  intro g u hu
  have hg : (g,A u) ∈ d.source := hd.symm ▸ ⟨mem_univ _,hb u hu⟩
  have h1 : ((1 : G),A u) ∈ d.source := hd.symm ▸ ⟨mem_univ _,hb u hu⟩
  change d (g,A u) = ψ.action g (d (1,A u))
  rw [he hg,he h1]
  change ψ.action g (chartSlice p K (A u)) = ψ.action g (ψ.action 1 (chartSlice p K (A u)))
  rw [ψ.one]

/-- Exact unchanged historical ball-parametrized Theorem23.5. -/
theorem freeSlice [T2Space G] (ψ : SmoothAction D G E M) : freeSliceStatement ψ := by
  intro p hp
  obtain ⟨δ,hδ,hdim,hs⟩ := freeSlice_all_small_radii ψ p hp
  exact ⟨k,δ,hδ,hdim,hs δ hδ le_rfl⟩

#print axioms freeSlice_all_small_radii
#print axioms freeSlice
end CannasHarness.Smooth.Ch23FreeBallSlice
