import CannasHarness.Chapter28ActualAttainedFiniteVertexFixed

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualAttainedFiniteVertexFixed
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart

theorem raw_original_entire_attained_vertex_fiber_fixed {D E G M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [MulAction G M] [TopologicalSpace G] [ChartedSpace D G]
    [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (μ : M → D →L[ℝ] ℝ) (hInv : ∀ (g : G) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ)
    (hConv : Convex ℝ (range μ))
    (hCharts : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun gp : G×M ↦ gp.1 • gp.2))
    (wForm : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hNondeg : ∀ (p : M) (v : E), (∀ u : E, wForm p v u = 0) → v = 0)
    (hHam : ∀ (p : M) (X : D) (u : E), wForm p
        ((show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ g • p) 1) X) u =
      (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p) u)
    (v : originalRangeExtremePoints (range μ)) :
    (μ ⁻¹' {v.val}).Nonempty ∧
      ∀ p ∈ μ ⁻¹' {v.val},
        (∀ g : G, g • p = p) ∧
        (show E →L[ℝ] (D →L[ℝ] ℝ) from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p) = 0 := by
  obtain ⟨p,hp⟩ := v.property.1
  refine ⟨⟨p,hp⟩,fun x hx ↦ ?_⟩
  have hv : μ x = v.val := hx
  have he : μ x ∈ originalRangeExtremePoints (range μ) := hv.symm ▸ v.property
  exact actualOriginalMoment_all_attained_extreme_representatives_fixed μ hInv hμ hConv
    hCharts hAct wForm hNondeg hHam x he

local notation "V" => (ℝ →L[ℝ] ℝ)
local notation "e" => (ContinuousLinearMap.id ℝ ℝ)
local notation "P" => (convexHull ℝ ({0,e} : Set V))

private theorem id_ne_zero_as_physical_covector : (e : V) ≠ 0 := by
  intro h
  have hz : (1 : ℝ) = 0 := congrArg (fun f : V ↦ f 1) h
  exact one_ne_zero hz

theorem raw_literal_segment_has_two_opposite_strict_lie_chambers :
    actualStrictVertexLieDirections P (0 : V) = Ioi (0 : ℝ) ∧
      actualStrictVertexLieDirections P e = Iio (0 : ℝ) := by
  let A : Set V := {0,e}
  have h0 : A \ {(0 : V)} = {e} := by
    ext q
    simp only [A,mem_sdiff,mem_insert_iff,mem_singleton_iff]
    exact ⟨fun h ↦ h.1.resolve_left h.2,
      fun h ↦ ⟨Or.inr h,fun hz ↦ id_ne_zero_as_physical_covector (h.symm.trans hz)⟩⟩
  have h1 : A \ {e} = {(0 : V)} := by
    ext q
    simp only [A,mem_sdiff,mem_insert_iff,mem_singleton_iff]
    exact ⟨fun h ↦ h.1.resolve_right h.2,
      fun h ↦ ⟨Or.inl h,fun hz ↦ id_ne_zero_as_physical_covector (hz.symm.trans h)⟩⟩
  change actualStrictVertexLieDirections (convexHull ℝ A) (0 : V) = Ioi 0 ∧
    actualStrictVertexLieDirections (convexHull ℝ A) e = Iio 0
  rw [actualStrictVertexLieDirections_eq_finite_probe,actualStrictVertexLieDirections_eq_finite_probe,h0,h1]
  simp [Set.Ioi,Set.Iio]

theorem raw_literal_segment_midpoint_cannot_strictly_expose :
    actualStrictVertexLieDirections P ((1/2 : ℝ) • e) = ∅ := by
  ext r
  simp only [mem_empty_iff_false,iff_false]
  intro h
  have h0 : (0 : V) ≠ (1/2 : ℝ) • e := by
    intro hf
    have hf' := congrArg (fun g : V ↦ g 1) hf
    change (0 : ℝ) = (1/2 : ℝ) * 1 at hf'
    norm_num at hf'
  have h1 : (e : V) ≠ (1/2 : ℝ) • e := by
    intro hf
    have hf' := congrArg (fun g : V ↦ g 1) hf
    change (1 : ℝ) = (1/2 : ℝ) * 1 at hf'
    norm_num at hf'
  have ha := h 0 (subset_convexHull ℝ _ (by simp)) h0
  have hb := h e (subset_convexHull ℝ _ (by simp)) h1
  change (1/2 : ℝ) * r < 0 at ha
  change (1/2 : ℝ) * r < r at hb
  linarith only [ha,hb]

#print axioms raw_original_entire_attained_vertex_fiber_fixed
#print axioms raw_literal_segment_has_two_opposite_strict_lie_chambers
#print axioms raw_literal_segment_midpoint_cannot_strictly_expose
