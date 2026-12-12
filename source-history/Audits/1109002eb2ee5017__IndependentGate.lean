import CannasHarness.Chapter23OriginalFreeCompactQuotient
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Ch23FreeCompactRaw
open Smooth Smooth.Ch23FreeCompact Smooth.Ch23ProperSlice Smooth.Ch23MomentImage
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ D))

theorem raw01_LITERAL_original23_4 (ψ : SmoothAction D G E M) :
    freeCompactQuotientStatement ψ := freeCompactQuotient ψ

theorem raw02_unfolded_original_no_geometric_witness (ψ : SmoothAction D G E M)
    (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    let B := Quotient (MulAction.orbitRel G M)
    ∃ (n : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) B),
      letI := cs
      IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ B ∧
        IsPrincipalBundle (F := EuclideanSpace ℝ (Fin n)) ψ (Quotient.mk (MulAction.orbitRel G M)) :=
  freeCompactQuotient ψ hf

omit [T2Space G] in
theorem raw03_FIXED_native_model (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    letI := freeCompactQuotientChartedSpace ψ hf
    IsManifold 𝓘(ℝ,H) ∞ (Quotient (MulAction.orbitRel G M)) ∧
      IsPrincipalBundle (F := H) ψ (Quotient.mk (MulAction.orbitRel G M)) :=
  ⟨freeCompactQuotientIsManifold ψ hf, freeCompactQuotient_isPrincipalBundle ψ hf⟩

omit [T2Space G] in
theorem raw04_ACTUAL_original_projection (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    letI := freeCompactQuotientChartedSpace ψ hf
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (Quotient.mk (MulAction.orbitRel G M)) :=
  freeCompactQuotientProjection_contMDiff ψ hf

omit [CompactSpace G] [T2Space G] [T2Space M] in
theorem raw05_no_supplied_immersion (ψ : SmoothAction D G E M) (p : M)
    (hfree : ∀ g : G, ψ.action g p = p → g = 1) :
    Function.Injective (orbitLinear ψ p) := nativeOrbitDifferential_injective_of_free ψ p hfree

omit [T2Space G] in
theorem raw06_ACTUAL_full_group_saturated_product (ψ : SmoothAction D G E M) (p : M)
    (hfree : ∀ g : G, ψ.action g p = p → g = 1) :
    ∃ (K : Submodule ℝ E) (W : Set K) (d : OpenPartialHomeomorph (G × K) M),
      IsOpen W ∧ 0 ∈ W ∧ d.source = univ ×ˢ W ∧ p ∈ d.target ∧
      EqOn d (chartSliceProduct ψ p K) d.source ∧
      ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ d.symm d.target := by
  obtain ⟨K,W,d,_c,_hK,hW,h0,hd,hp,he,hF,hI,_rest⟩ :=
    (exists_free_native_quotient_chart ψ p hfree).2.2
  exact ⟨K,W,d,hW,h0,hd,hp,he,hF,hI⟩

omit [T2Space G] in
theorem raw07_NATIVE_chart_formula (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    let B := Quotient (MulAction.orbitRel G M)
    letI := freeCompactQuotientChartedSpace ψ hf
    ∀ (b : B) (x : M), x ∈ (nativeFreeOrbitData ψ hf b).product.target →
      chartAt H b (Quotient.mk (MulAction.orbitRel G M) x) =
        (nativeFreeOrbitData ψ hf b).A.symm (((nativeFreeOrbitData ψ hf b).product.symm x).2) := by
  letI : MulAction G M := ψ.toMulAction
  exact nativeOrbitQuotientChartAt_apply (nativeFreeOrbitData ψ hf)

omit [T2Space G] in
theorem raw08_REAL_local_equivariant_trivialization (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    let B := Quotient (MulAction.orbitRel G M)
    letI := freeCompactQuotientChartedSpace ψ hf
    ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : OpenPartialHomeomorph M (B × G),
        e.source = (Quotient.mk (MulAction.orbitRel G M)) ⁻¹' U ∧ e.target = U ×ˢ (univ : Set G) ∧
        ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,H).prod 𝓘(ℝ,D)) ∞ e e.source ∧
        ContMDiffOn (𝓘(ℝ,H).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ e.symm e.target ∧
        (∀ p ∈ e.source, (e p).1 = Quotient.mk (MulAction.orbitRel G M) p) ∧
        ∀ p, p ∈ e.source → ∀ g, (e (ψ.action g p)).2 = g * (e p).2 :=
  by
    letI : MulAction G M := ψ.toMulAction
    letI := freeCompactQuotientChartedSpace ψ hf
    exact (freeCompactQuotient_isPrincipalBundle ψ hf).locally_trivial

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [T2Space G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw09_original_quotient_topology_T2 (ψ : SmoothAction D G E M) :
    letI : MulAction G M := ψ.toMulAction
    T2Space (Quotient (MulAction.orbitRel G M)) := freeCompactQuotient_T2 ψ

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw10_original_quotient_secondCountable [SecondCountableTopology M]
    (ψ : SmoothAction D G E M) :
    letI : MulAction G M := ψ.toMulAction
    SecondCountableTopology (Quotient (MulAction.orbitRel G M)) :=
  freeCompactQuotient_secondCountable ψ

omit [T2Space G] in
theorem raw11_REAL_smooth_surjective_projection (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    letI := freeCompactQuotientChartedSpace ψ hf
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (Quotient.mk (MulAction.orbitRel G M)) ∧
      Function.Surjective (Quotient.mk (MulAction.orbitRel G M)) := by
  letI : MulAction G M := ψ.toMulAction
  exact ⟨freeCompactQuotientProjection_contMDiff ψ hf, Quotient.mk_surjective⟩

omit [T2Space G] in
theorem raw12_EXACT_original_orbit_fibers (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    ∀ p : M, (Quotient.mk (MulAction.orbitRel G M)) ⁻¹' {Quotient.mk (MulAction.orbitRel G M) p} = ψ.orbit p :=
  by
    letI : MulAction G M := ψ.toMulAction
    letI := freeCompactQuotientChartedSpace ψ hf
    exact (freeCompactQuotient_isPrincipalBundle ψ hf).fibers

#print axioms raw01_LITERAL_original23_4
#print axioms raw02_unfolded_original_no_geometric_witness
#print axioms raw03_FIXED_native_model
#print axioms raw04_ACTUAL_original_projection
#print axioms raw05_no_supplied_immersion
#print axioms raw06_ACTUAL_full_group_saturated_product
#print axioms raw07_NATIVE_chart_formula
#print axioms raw08_REAL_local_equivariant_trivialization
#print axioms raw09_original_quotient_topology_T2
#print axioms raw10_original_quotient_secondCountable
#print axioms raw11_REAL_smooth_surjective_projection
#print axioms raw12_EXACT_original_orbit_fibers
end CannasHarness.Ch23FreeCompactRaw
