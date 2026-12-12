import CannasHarness.Chapter30ActualSmoothImmersionLeftInverseGerm

/-! Any genuine smooth map into the exact image of a compact embedded
submanifold lifts through the actual original inclusion as a genuine
smooth map. This is a local chart proof, not an assumption about the
smoothness of the set-theoretic inverse of the inclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

noncomputable section
open Set Function Filter Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {H X F E Z M : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- A genuine lift into the original compact embedded presentation
inherits native smoothness from its smooth original ambient composite.
Compactness excludes all other branches outside the actual local
immersion inverse neighborhood. -/
theorem actual_compact_embedded_native_lift_contMDiff
    (i : ClosedSubmanifold F Z E M) (f : X → M) (g : X → Z)
    (hf : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ f)
    (hg : ∀ p : X, i.inclusion (g p)=f p) :
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,F) ∞ g := by
  intro p
  let z := g p
  have hI : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i.inclusion := i.closedEmbedding.1.1
  obtain ⟨r,_hr0,hrSmooth,hrEq⟩ := actual_native_immersion_has_smooth_left_inverse_germ
    i.inclusion hI z (i.closedEmbedding.1.2 z)
  obtain ⟨U,hU,hOpen,hzU⟩ := mem_nhds_iff.mp hrEq
  have hComp : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,F) ∞ (r ∘ f) p :=
    hrSmooth.comp_of_eq hf.contMDiffAt (hg p).symm
  have hBad : IsCompact (i.inclusion '' Uᶜ) := (hOpen.isClosed_compl.isCompact).image hI.continuous
  have hp : f p∈(i.inclusion '' Uᶜ)ᶜ := by
    rintro ⟨q,hq,he⟩
    have hqz : q=z := i.closedEmbedding.2.1 (he.trans (hg p).symm)
    rw [hqz] at hq
    exact hq hzU
  have hNear : ∀ᶠ q in 𝓝 p, f q∈(i.inclusion '' Uᶜ)ᶜ :=
    hf.continuous.continuousAt (hBad.isClosed.isOpen_compl.mem_nhds hp)
  refine hComp.congr_of_eventuallyEq ?_
  filter_upwards [hNear] with q hq
  have hgU : g q∈U := by
    by_contra hn
    exact hq ⟨g q,hn,hg q⟩
  have hEq : r (i.inclusion (g q))=g q := hU hgU
  change g q=r (f q)
  rw [← hg q,hEq]

/-- Produce the actual smooth embedded lift, using only membership
in the true image and original compact embedded data. No default
point of Z is required. -/
theorem actual_compact_embedded_native_smooth_lift_exists
    (i : ClosedSubmanifold F Z E M) (f : X → M)
    (hf : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ f)
    (hImage : range f⊆range i.inclusion) :
    ∃ g : X → Z, ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,F) ∞ g ∧ i.inclusion ∘ g=f := by
  let g : X → Z := fun x => (hImage (mem_range_self x)).choose
  have hg (x : X) : i.inclusion (g x)=f x := (hImage (mem_range_self x)).choose_spec
  exact ⟨g,actual_compact_embedded_native_lift_contMDiff i f g hf hg,funext hg⟩

#print axioms actual_compact_embedded_native_lift_contMDiff
#print axioms actual_compact_embedded_native_smooth_lift_exists
end CannasHarness.Smooth.Ch30ActualCircleCoupling
