import CannasHarness.CodexAIGCChapter29NativeHirzebruchRegularReduction
import CannasHarness.CodexAIGCChapter24NativeReducedFormDescentUnique
import CannasHarness.CodexAIGCChapter24NativeRegularAtlasDimension

/-! Actual regular quotient atlas and compatible descended form
of the same Hirzebruch orbit carrier, not an assumed smooth or
symplectic comparison to a differently constructed surface. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

abbrev HirzReducedChart (n : ℕ) :=
  NativeRegularDiskChart (hirzNative_isMomentMap n) (0:HirzLieDual) (hirzNativeMoment_regular n)

abbrev HirzReducedFamily (n : ℕ) :=
  NativeRegularAtlasSymplecticFamily (hirzNative_isMomentMap n) (0:HirzLieDual)
    (hirzNativeMoment_regular n)

open Module

theorem hirzAmbient_finrank : finrank ℝ HirzAmbient = 8 := by
  change finrank ℝ ((Fin 2 → ℂ) × (Fin 2 → ℂ)) = 8
  rw [Module.finrank_prod]
  simp [Module.finrank_pi_fintype]

theorem hirzLieModel_finrank : finrank ℝ HirzLieModel = 2 := by
  change finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2
  rw [Module.finrank_prod]
  simp

theorem hirzReducedChart_finrank (n : ℕ) (c : HirzReducedChart n) :
    finrank ℝ c.modelSpace = 4 := by
  change finrank ℝ (momentCutKernel (hirzNativeMoment n) c.base.val c.P) = 4
  rw [c.finrank_model,hirzAmbient_finrank,hirzLieModel_finrank]

def hirzNativeReducedAtlas (n : ℕ) :
    NativeRegularDiskAtlas (hirzNative_isMomentMap n) (0:HirzLieDual)
      (hirzNativeMoment_regular n) :=
  nativeRegularDiskAtlas_of_regular (hirzNative_isMomentMap n) 0 (hirzNativeMoment_regular n)

def hirzNativeReducedFamily (n : ℕ) : HirzReducedFamily n :=
  nativeRegularAtlasReducedForm (hirzNative_isMomentMap n) 0 (hirzNativeMoment_regular n)
    (hirzNativeAction_symplectic n)

def hirzReducedChartTarget (n : ℕ) (c : HirzReducedChart n) : Set (HirzQuotient n) :=
  (hirzNativeQuotientHomeomorph n) ⁻¹' c.chart.target

theorem hirzReducedChartTarget_open (n : ℕ) (c : HirzReducedChart n) :
    IsOpen (hirzReducedChartTarget n c) :=
  c.chart.open_target.preimage (hirzNativeQuotientHomeomorph n).continuous

/-- The genuine charts land in the original quotient. Their map is
the previous literal projection, never a chosen representative map. -/
def hirzReducedChartHomeomorph (n : ℕ) (c : HirzReducedChart n) :
    c.model.modelQuotient ≃ₜ hirzReducedChartTarget n c :=
  c.chart.homeo.trans
    ((hirzNativeQuotientHomeomorph n).subtype (fun _ ↦ Iff.rfl)).symm

theorem hirzReducedChartHomeomorph_class (n : ℕ) (c : HirzReducedChart n)
    (u : c.model.disk) :
    (hirzReducedChartHomeomorph n c (c.model.modelClass u)).val =
      Quotient.mk (hirzOrbitRel n) ((hirzLevelNativeHomeomorph n).symm
        (c.model.toLevel c.base.property u)) := by
  apply (hirzNativeQuotientHomeomorph n).injective
  have h := c.chart.project u
  change (hirzNativeQuotientHomeomorph n)
      ((hirzNativeQuotientHomeomorph n).symm (c.chart.homeo (c.model.modelClass u)).val) = _
  rw [Homeomorph.apply_symm_apply,hirzNativeQuotientHomeomorph_class,Homeomorph.apply_symm_apply]
  exact h

theorem hirzReducedChartTargets_cover (n : ℕ) :
    (⋃ c : HirzReducedChart n, hirzReducedChartTarget n c) = univ := by
  apply eq_univ_of_forall
  intro q
  have h := nativeRegularDiskChart_covers (hirzNative_isMomentMap n)
    (0:HirzLieDual) (hirzNativeMoment_regular n)
  have hq : hirzNativeQuotientHomeomorph n q ∈ ⋃ c : HirzReducedChart n, c.chart.target := by
    rw [h]
    exact mem_univ _
  obtain ⟨c,hc⟩ := mem_iUnion.mp hq
  exact mem_iUnion.mpr ⟨c,hc⟩

/-- The coefficients on every chart are the pullback of the actual
ambient form and form the accepted smooth, closed, nondegenerate
and compatible regular-atlas family. -/
theorem hirzNativeReducedFamily_coefficients (n : ℕ) (c : HirzReducedChart n)
    (u : c.model.disk) :
    (hirzNativeReducedFamily n).coefficients c u = c.inducedTwoCoefficients u := rfl

/-- At an overlap in the original quotient, the two actual
pullbacks agree on a genuine common smooth refinement. -/
theorem hirzNativeReducedFamily_common (n : ℕ) (c d : HirzReducedChart n)
    (q : HirzQuotient n) (hq : q ∈ hirzReducedChartTarget n c ∩ hirzReducedChartTarget n d) :
    ∃ R : NativeRegularDiskCommonRefinement c d (hirzNativeQuotientHomeomorph n q),
      (hirzNativeReducedFamily n).pullbackRefinement R.first =
        (hirzNativeReducedFamily n).coefficients R.refined ∧
      (hirzNativeReducedFamily n).pullbackRefinement R.second =
        (hirzNativeReducedFamily n).coefficients R.refined := by
  obtain ⟨R⟩ := (hirzNativeReducedAtlas n).common c d (hirzNativeQuotientHomeomorph n q) hq
  exact ⟨R,(hirzNativeReducedFamily n).pullbackRefinement_eq R.first,
    (hirzNativeReducedFamily n).pullbackRefinement_eq R.second⟩

end CannasHarness.Delzant.Ch29Hirzebruch
