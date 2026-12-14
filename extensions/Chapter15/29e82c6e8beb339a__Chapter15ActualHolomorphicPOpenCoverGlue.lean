import CannasHarness.Chapter15ActualHolomorphicPOpenRestriction
import CannasHarness.Chapter15ActualOpenCoverNativeFieldGlue

/-! Compatible genuine (p,0) kernel sections glue on any actual
open cover. Type and closedness are local on the literal same smooth
field. Compatibility is equality on literal intersection opens. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1730000
noncomputable section

open Set ChartedSpace TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {ι : Type*}

local notation "Z" => cxActualNativeHolomorphicPSections E

def cxActualNativeHolomorphicPCoverCompatible (p : ℕ) (U : ι → Opens M)
    (w : (i : ι) → Z (U i) p) : Prop :=
  ∀ i j, cxActualNativeHolomorphicPOpenRestrict E M p (inf_le_left : U i ⊓ U j ≤ U i) (w i) =
    cxActualNativeHolomorphicPOpenRestrict E M p (inf_le_right : U i ⊓ U j ≤ U j) (w j)

theorem cx_actual_native_holomorphic_p_cover_compatible_iff (p : ℕ) (U : ι → Opens M)
    (w : (i : ι) → Z (U i) p) :
    cxActualNativeHolomorphicPCoverCompatible E M p U w ↔
      cxActualOpenCoverFieldCompatible E M U (fun i => (w i).val.val) := by
  constructor
  · intro h i j x hi hj
    let R : Opens M := U i ⊓ U j
    let q : R := ⟨x,⟨hi,hj⟩⟩
    exact congrArg (fun v : Z R p => v.val.val q) (h i j)
  · intro h i j
    apply Subtype.ext
    apply Subtype.ext
    funext q
    exact h i j q.val q.property.1 q.property.2

theorem cx_actual_native_holomorphic_p_open_cover_unique_glue (p : ℕ) (U : ι → Opens M)
    (hc : ∀ x : M, ∃ i, x ∈ U i) (w : (i : ι) → Z (U i) p)
    (hw : cxActualNativeHolomorphicPCoverCompatible E M p U w) :
    ∃! u : Z M p, ∀ i, cxActualNativeHolomorphicPToOpen E M p (U i) u = w i := by
  let fs : (i : ι) → cxNativeAltField E (U i) p := fun i => (w i).val.val
  have hAgree : cxActualOpenCoverFieldCompatible E M U fs :=
    (cx_actual_native_holomorphic_p_cover_compatible_iff E M p U w).mp hw
  let F := cxActualOpenCoverGlueField E M U hc fs
  have hSame (i : ι) (q : U i) : F q.val = fs i q :=
    cx_actual_open_cover_glue_field_point E M U hc fs hAgree i q
  have hSm : cxNativeAtlasCoeffRegular E M ∞ F :=
    cx_actual_open_cover_glue_field_smooth E M U hc fs hAgree (fun i => (w i).val.property.1)
  have hGrade (x : M) : F x ∈ cxNativeExactGrade E
      (cxInducedComplexAtlasJ E M x : E →L[ℝ] E) (cxActualNativeBidegreePositive p 0) := by
    obtain ⟨i,hi⟩ := hc x
    let q : U i := ⟨x,hi⟩
    have ht := (w i).val.property.2 q
    change fs i q ∈ cxNativeExactGrade E (cxInducedComplexAtlasJ E (U i) q : E →L[ℝ] E)
      (cxActualNativeBidegreePositive p 0) at ht
    rw [cx_open_subtype_intrinsic_J_eq E M (U i) q, ← hSame i q] at ht
    exact ht
  let glued : cxActualNativeSmoothBidegree E M p 0 := ⟨F,⟨hSm,hGrade⟩⟩
  have hRes (i : ι) :
      cxActualNativeTypeToOpen E M (cxActualNativeBidegreePositive p 0) (U i) glued = (w i).val :=
    Subtype.ext (funext (hSame i))
  have hClose : cxActualNativeDolbeaultDifferential E M p 0 glued = 0 := by
    apply Subtype.ext
    funext x
    obtain ⟨i,hi⟩ := hc x
    let q : U i := ⟨x,hi⟩
    have hiD := cx_actual_native_dolbeault_to_open_p_zero E M p (U i) glued
    have hWi : cxActualNativeDolbeaultDifferential E (U i) p 0 (w i).val = 0 := (w i).property
    rw [hRes i,hWi] at hiD
    exact congrArg (fun v : cxActualNativeSmoothBidegree E (U i) p 1 => v.val q) hiD.symm
  refine ⟨⟨glued,hClose⟩, fun i => Subtype.ext (hRes i), ?_⟩
  intro u hu
  apply Subtype.ext
  apply Subtype.ext
  change u.val.val = F
  apply cx_actual_open_cover_glue_field_unique E M U hc
  intro i q
  exact (congrArg (fun v : Z (U i) p => v.val.val q) (hu i)).trans (hSame i q).symm

end

#print axioms cx_actual_native_holomorphic_p_cover_compatible_iff
#print axioms cx_actual_native_holomorphic_p_open_cover_unique_glue

end CannasHarness.Chapter14ActualComplexification
