import CannasHarness.CodexAIGCChapter24NativeOverlapEquivariantEquivalence

/-! Restrict genuine centered disks and actual overlap inverse maps.
No new chart topology or orbit relation is supplied. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Set
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p₀ p₁ : M}
  {P₀ : E →L[ℝ] (orbitLinear ψ p₀).range} {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range}
  {K₀ K₁ : Type*} [NormedAddCommGroup K₀] [NormedSpace ℝ K₀]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]

theorem NativeSmoothOverlapDisk.param_zero (S : NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀) :
    S.param 0 = p₀ := by
  change S.cut.symm ((μ p₀,0),0) = p₀
  rw [← S.center,S.cut.left_inv S.at_base]

/-- Restrict a genuine chart to an invariant open subdisk; the
parametrization, coordinates, stabilizer action, and gauge are unchanged. -/
def NativeSmoothOverlapDisk.restrictInvariant
    (S : NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀)
    (B : Set K₀) (hBo : IsOpen B) (hB0 : (0 : K₀) ∈ B) (hBS : B ⊆ S.disk)
    (hBI : ∀ h : ψ.stabilizer p₀, MapsTo (S.linear h) B B) :
    NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀ :=
  { S with
    disk := B
    disk_open := hBo
    zero_in := hB0
    in_target := fun u hu ↦ S.in_target u (hBS hu)
    in_gauge := fun u hu ↦ S.in_gauge u (hBS hu)
    invariant := hBI
    inverse_equivariant := fun h u hu ↦ S.inverse_equivariant h u (hBS hu)
    transports_only := fun u hu v hv g hg ↦ S.transports_only u (hBS hu) v (hBS hv) g hg }

/-- One centered chart embeds into another on its whole refined disk
by a genuine equivariant smooth open embedding with smooth inverse
onto its image, moving each representative along the actual orbit. -/
structure NativeDiskRefinementEmbedding
    (S₀ : NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀)
    (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁) where
  includeGroup : ψ.stabilizer p₀ →* ψ.stabilizer p₁
  group_injective : Function.Injective includeGroup
  transporter : G
  conjugation : ∀ h : ψ.stabilizer p₀,
    (includeGroup h).val = transporter * h.val * transporter⁻¹
  map : OpenPartialHomeomorph K₀ K₁
  source_eq : map.source = S₀.disk
  target_in : map.target ⊆ S₁.disk
  smooth_map : ContMDiffOn 𝓘(ℝ,K₀) 𝓘(ℝ,K₁) ∞ map map.source
  smooth_inv : ContMDiffOn 𝓘(ℝ,K₁) 𝓘(ℝ,K₀) ∞ map.symm map.target
  equivariant : ∀ h : ψ.stabilizer p₀, ∀ u ∈ S₀.disk,
    map (S₀.linear h u) = S₁.linear (includeGroup h) (map u)
  orbit_preserving : ∀ u ∈ S₀.disk, ∃ g : G, ψ.action g (S₀.param u) = S₁.param (map u)

/-- Before taking a common restriction, one actual inverse overlap
gives a centered refinement candidate; its source is only a neighborhood
inside the new disk. -/
structure NativeDiskRefinementCandidate
    (S₀ : NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀)
    (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁) (g : G) (v : K₁) where
  includeGroup : ψ.stabilizer p₀ →* ψ.stabilizer p₁
  group_injective : Function.Injective includeGroup
  conjugation : ∀ h : ψ.stabilizer p₀, (includeGroup h).val = g * h.val * g⁻¹
  overlap : NativeOverlapSmoothEquivalence S₀ S₁ g 0 v
  equivariant : ∀ h : ψ.stabilizer p₀, ∀ u ∈ overlap.map.source,
    overlap.map (S₀.linear h u) = S₁.linear (includeGroup h) (overlap.map u)
  orbit_preserving : ∀ u ∈ overlap.map.source, ∃ k : G,
    ψ.action k (S₀.param u) = S₁.param (overlap.map u)

/-- Restrict a candidate to any genuinely invariant open common disk
contained in its source. -/
def NativeDiskRefinementCandidate.restrict
    {S₀ : NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀} {S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁}
    {g : G} {v : K₁} (T : NativeDiskRefinementCandidate S₀ S₁ g v)
    (B : Set K₀) (hBo : IsOpen B) (hB0 : (0 : K₀) ∈ B) (hBS : B ⊆ T.overlap.map.source)
    (hBI : ∀ h : ψ.stabilizer p₀, MapsTo (S₀.linear h) B B) :
    NativeDiskRefinementEmbedding
      (S₀.restrictInvariant B hBo hB0 (hBS.trans T.overlap.in_source) hBI) S₁ := by
  let e := T.overlap.map.restrOpen B hBo
  have heS : e.source = B := inter_eq_right.mpr hBS
  have heT : e.target ⊆ T.overlap.map.target := inter_subset_left
  have hcut : e.source ⊆ T.overlap.map.source := inter_subset_left
  exact ⟨T.includeGroup,T.group_injective,g,T.conjugation,e,heS,
    heT.trans T.overlap.in_target,T.overlap.smooth_map.mono hcut,T.overlap.smooth_inv.mono heT,
    fun h u hu ↦ T.equivariant h u (hBS hu), fun u hu ↦ T.orbit_preserving u (hBS hu)⟩

end CannasHarness.Smooth.Ch24FiniteSlice
