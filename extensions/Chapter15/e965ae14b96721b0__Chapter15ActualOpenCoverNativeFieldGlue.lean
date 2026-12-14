import CannasHarness.Chapter15ActualOpenNativeRestriction
import CannasHarness.Chapter14ActualComplexOverlapRegularity

/-! Genuine smooth native alternating coefficients glue on arbitrary
open covers. Smoothness is verified via exact matched open-subtype
charts and the existing transition to an arbitrary true chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1720000
noncomputable section

open Set Function Filter ChartedSpace TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter14ActualComplexification

section Field
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {ι : Type*} {k : ℕ}

def cxActualOpenCoverFieldCompatible (U : ι → Opens M)
    (w : (i : ι) → cxNativeAltField E (U i) k) : Prop :=
  ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j), w i ⟨x,hi⟩ = w j ⟨x,hj⟩

def cxActualOpenCoverGlueField (U : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ U i)
    (w : (i : ι) → cxNativeAltField E (U i) k) : cxNativeAltField E M k :=
  fun x => w (Classical.choose (hc x)) ⟨x,Classical.choose_spec (hc x)⟩

theorem cx_actual_open_cover_glue_field_point (U : ι → Opens M)
    (hc : ∀ x : M, ∃ i, x ∈ U i) (w : (i : ι) → cxNativeAltField E (U i) k)
    (hw : cxActualOpenCoverFieldCompatible E M U w) (i : ι) (x : U i) :
    cxActualOpenCoverGlueField E M U hc w x.val = w i x :=
  hw (Classical.choose (hc x.val)) i x.val (Classical.choose_spec (hc x.val)) x.property

theorem cx_actual_open_cover_glue_field_unique (U : ι → Opens M)
    (hc : ∀ x : M, ∃ i, x ∈ U i) (w₁ w₂ : cxNativeAltField E M k)
    (h : ∀ (i : ι) (x : U i), w₁ x.val = w₂ x.val) : w₁ = w₂ := by
  funext x
  obtain ⟨i,hi⟩ := hc x
  exact h i ⟨x,hi⟩

end Field

section Smooth
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {ι : Type*} {k : ℕ}

theorem cx_actual_open_cover_glue_field_smooth (U : ι → Opens M)
    (hc : ∀ x : M, ∃ i, x ∈ U i) (w : (i : ι) → cxNativeAltField E (U i) k)
    (hw : cxActualOpenCoverFieldCompatible E M U w)
    (hsm : ∀ i, cxNativeAtlasCoeffRegular E (U i) ∞ (w i)) :
    cxNativeAtlasCoeffRegular E M ∞ (cxActualOpenCoverGlueField E M U hc w) := by
  let W := cxActualOpenCoverGlueField E M U hc w
  intro a v y hy
  let x := (chartAt E a).symm y
  obtain ⟨i,hi⟩ := hc x
  let p : U i := ⟨x,hi⟩
  let G := cxActualAtlasOverlap E M a x
  let t := (chartAt E p).target
  let s := G.source ∩ (G : E → E) ⁻¹' t
  have hsO : IsOpen s := G.isOpen_inter_preimage (chartAt E p).open_target
  have hs : s ⊆ G.source := fun _ h => h.1
  have hys : y ∈ s := by
    constructor
    · exact ⟨hy,mem_chart_source E x⟩
    · change chartAt E p p ∈ t
      exact (chartAt E p).map_source (mem_chart_source E p)
  have hst : (G : E → E) '' s ⊆ t := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  have hEq : (fun q : U i => W q.val) = w i :=
    funext fun q => cx_actual_open_cover_glue_field_point E M U hc w hw i q
  have hloc (u : Fin k → Cx E) :
      ContDiffOn ℝ ∞ (fun z => cxActualAtlasFormInChart E M x W z u) t := by
    apply (hsm i p u).congr
    intro z hz
    have h := cx_open_subtype_native_chart_readout_eq E M (U i) p W z hz
    rw [hEq] at h
    exact DFunLike.congr_fun h.symm u
  have horig := (cx_actual_overlap_native_fixed_argument_smooth_iff E M a x W hs).mpr
    (fun u => (hloc u).mono hst)
  exact ((horig v).contDiffAt (hsO.mem_nhds hys)).contDiffWithinAt

end Smooth

#print axioms cxActualOpenCoverGlueField
#print axioms cx_actual_open_cover_glue_field_point
#print axioms cx_actual_open_cover_glue_field_unique
#print axioms cx_actual_open_cover_glue_field_smooth

end CannasHarness.Chapter14ActualComplexification
