import CannasHarness.NativeLocalConeGlobal

open Set Filter Topology

namespace CannasHarness.NativeGlobalScalarMinimum

variable {X : Type*} [TopologicalSpace X]

def minLocusOnLevel (f : X → ℝ) (a : ℝ) : Set (f ⁻¹' ({a} : Set ℝ)) :=
  Subtype.val ⁻¹' interior (f ⁻¹' Ici a)

theorem isOpen_minLocusOnLevel (f : X → ℝ) (a : ℝ) :
    IsOpen (minLocusOnLevel f a) :=
  isOpen_interior.preimage continuous_subtype_val

/-- Connected fibers and closedness of the local minimum locus within each
fiber force every scalar local minimum to be global. Compactness is unnecessary:
the upper level is both open and closed in the connected source. -/
theorem global_min_of_fibers [PreconnectedSpace X] (f : X → ℝ) (hf : Continuous f)
    (hconn : ∀ a, IsPreconnected (f ⁻¹' ({a} : Set ℝ)))
    (hc : ∀ a, IsClosed (minLocusOnLevel f a))
    (x : X) (hx : ∀ᶠ y in 𝓝 x, f x ≤ f y) :
    ∀ y, f x ≤ f y := by
  let a := f x
  let L : Set X := f ⁻¹' ({a} : Set ℝ)
  let S : Set X := f ⁻¹' Ici a
  have hxS : x ∈ interior S := mem_interior_iff_mem_nhds.mpr hx
  letI : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp (hconn a)
  have hfull : minLocusOnLevel f a = univ :=
    (show IsClopen (minLocusOnLevel f a) from ⟨hc a, isOpen_minLocusOnLevel f a⟩).eq_univ ⟨⟨x,rfl⟩,hxS⟩
  have hSopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    rcases eq_or_lt_of_le (show a ≤ f y from hy) with he | hl
    · have hmem : (⟨y,he.symm⟩ : L) ∈ minLocusOnLevel f a := by rw [hfull]; trivial
      exact mem_interior_iff_mem_nhds.mp hmem
    · exact mem_of_superset ((isOpen_Ioi.preimage hf).mem_nhds hl)
        (preimage_mono Ioi_subset_Ici_self)
  have hSuniv := (show IsClopen S from ⟨isClosed_Ici.preimage hf, hSopen⟩).eq_univ ⟨x,interior_subset hxS⟩
  intro y
  have hmem : y ∈ S := hSuniv.symm ▸ mem_univ y
  exact hmem

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- Discharge the no-nonglobal-minimum hypothesis in the cone theorem using
only connected scalar fibers and relative closedness at each scalar level. -/
theorem localMinimumGlobal_of_connected_levels [PreconnectedSpace X]
    (μ : X → E) (hμ : Continuous μ)
    (hconn : ∀ (l : E →L[ℝ] ℝ) a, IsPreconnected ((l ∘ μ) ⁻¹' ({a} : Set ℝ)))
    (hclosed : ∀ (l : E →L[ℝ] ℝ) a, IsClosed (minLocusOnLevel (l ∘ μ) a)) :
    NativeLocalConeGlobal.localMinimumGlobal μ :=
  fun l x hx => global_min_of_fibers (l ∘ μ) (l.continuous.comp hμ) (hconn l) (hclosed l) x hx

end CannasHarness.NativeGlobalScalarMinimum
