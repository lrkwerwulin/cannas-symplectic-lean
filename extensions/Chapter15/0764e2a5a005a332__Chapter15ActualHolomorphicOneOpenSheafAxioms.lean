import CannasHarness.Chapter15ActualOpenCoverNativeFieldGlue
import CannasHarness.Chapter14ActualNativeHolomorphicH10Pullback
import CannasHarness.Chapter14ActualNativeHolomorphicOneChartKernel

/-! Literal open restrictions and unique cover gluing for native
holomorphic (1,0)-sections. This proves the section-level restriction
and gluing laws, not a categorical sheaf cohomology comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1920000
noncomputable section

open Set Function Filter ChartedSpace TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter14ActualComplexification

section Restrict
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "IC" => 𝓘(ℂ,E)
local notation "IR" => 𝓘(ℝ,E)

abbrev cxActualNativeHolomorphicOneSections :=
  cxActualNativeDolbeaultCycles E M 1 0

def cxActualNativeHolomorphicOneToOpen (U : Opens M) :
    cxActualNativeHolomorphicOneSections E M →ₗ[ℂ] cxActualNativeHolomorphicOneSections E U :=
  cxActualNativeDolbeaultH10CyclePullback E U E M (Subtype.val : U → M) contMDiff_subtype_val

def cxActualNativeHolomorphicOneOpenRestrict {U V : Opens M} (hUV : U ≤ V) :
    cxActualNativeHolomorphicOneSections E V →ₗ[ℂ] cxActualNativeHolomorphicOneSections E U :=
  cxActualNativeDolbeaultH10CyclePullback E U E V (Opens.inclusion hUV : U → V) (contMDiff_inclusion hUV)

theorem cx_actual_native_holomorphic_one_to_open_value (U : Opens M)
    (u : cxActualNativeHolomorphicOneSections E M) (x : U) :
    (cxActualNativeHolomorphicOneToOpen E M U u).val.val x = u.val.val x.val :=
  congrFun (cx_open_subtype_literal_native_pull E M U u.val.val) x

theorem cx_actual_native_holomorphic_one_open_restrict_value {U V : Opens M} (hUV : U ≤ V)
    (u : cxActualNativeHolomorphicOneSections E V) (x : U) :
    (cxActualNativeHolomorphicOneOpenRestrict E M hUV u).val.val x =
      u.val.val (Opens.inclusion hUV x) :=
  congrFun (cx_open_relative_literal_native_pull E M hUV u.val.val) x

theorem cx_actual_native_holomorphic_one_open_restrict_id (U : Opens M)
    (u : cxActualNativeHolomorphicOneSections E U) :
    cxActualNativeHolomorphicOneOpenRestrict E M (le_refl U) u = u := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact cx_actual_native_holomorphic_one_open_restrict_value E M (le_refl U) u x

theorem cx_actual_native_holomorphic_one_open_restrict_comp {U V W : Opens M}
    (hUV : U ≤ V) (hVW : V ≤ W) (u : cxActualNativeHolomorphicOneSections E W) :
    cxActualNativeHolomorphicOneOpenRestrict E M hUV
      (cxActualNativeHolomorphicOneOpenRestrict E M hVW u) =
      cxActualNativeHolomorphicOneOpenRestrict E M (hUV.trans hVW) u := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact (cx_actual_native_holomorphic_one_open_restrict_value E M hUV _ x).trans
    ((cx_actual_native_holomorphic_one_open_restrict_value E M hVW u (Opens.inclusion hUV x)).trans
      (cx_actual_native_holomorphic_one_open_restrict_value E M (hUV.trans hVW) u x).symm)

omit [FiniteDimensional ℝ E] in
theorem cx_open_subtype_intrinsic_J_eq (U : Opens M) (p : U) :
    (cxInducedComplexAtlasJ E U p : E →L[ℝ] E) = (cxInducedComplexAtlasJ E M p.val : E →L[ℝ] E) := by
  apply ContinuousLinearMap.ext
  intro u
  have h := cx_actual_holomorphic_mfderiv_commutes_native_J E U E M
    (Subtype.val : U → M) contMDiff_subtype_val p u
  rw [cx_open_subtype_native_mfderiv_id E M U p] at h
  exact h

end Restrict

section HolomorphicGluing
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {ι : Type*}

local notation "Z" => cxActualNativeHolomorphicOneSections E

def cxActualNativeHolomorphicOneCoverCompatible (U : ι → Opens M) (w : (i : ι) → Z (U i)) : Prop :=
  ∀ i j, cxActualNativeHolomorphicOneOpenRestrict E M (inf_le_left : U i ⊓ U j ≤ U i) (w i) =
    cxActualNativeHolomorphicOneOpenRestrict E M (inf_le_right : U i ⊓ U j ≤ U j) (w j)

theorem cx_actual_native_holomorphic_one_cover_compatible_iff (U : ι → Opens M)
    (w : (i : ι) → Z (U i)) :
    cxActualNativeHolomorphicOneCoverCompatible E M U w ↔
      cxActualOpenCoverFieldCompatible E M U (fun i => (w i).val.val) := by
  constructor
  · intro h i j x hi hj
    let R : Opens M := U i ⊓ U j
    let p : R := ⟨x,⟨hi,hj⟩⟩
    have e := congrArg (fun u : Z R => u.val.val p) (h i j)
    exact (cx_actual_native_holomorphic_one_open_restrict_value E M inf_le_left (w i) p).symm.trans
      (e.trans (cx_actual_native_holomorphic_one_open_restrict_value E M inf_le_right (w j) p))
  · intro h i j
    apply Subtype.ext
    apply Subtype.ext
    funext p
    exact (cx_actual_native_holomorphic_one_open_restrict_value E M inf_le_left (w i) p).trans
      ((h i j p.val p.property.1 p.property.2).trans
        (cx_actual_native_holomorphic_one_open_restrict_value E M inf_le_right (w j) p).symm)

theorem cx_actual_native_holomorphic_one_open_cover_unique_glue (U : ι → Opens M)
    (hc : ∀ x : M, ∃ i, x ∈ U i) (w : (i : ι) → Z (U i))
    (hw : cxActualNativeHolomorphicOneCoverCompatible E M U w) :
    ∃! u : Z M, ∀ i, cxActualNativeHolomorphicOneToOpen E M (U i) u = w i := by
  let fs : (i : ι) → cxNativeAltField E (U i) 1 := fun i => (w i).val.val
  have hAgree : cxActualOpenCoverFieldCompatible E M U fs :=
    (cx_actual_native_holomorphic_one_cover_compatible_iff E M U w).mp hw
  let W := cxActualOpenCoverGlueField E M U hc fs
  have hSame (i : ι) (p : U i) : W p.val = fs i p :=
    cx_actual_open_cover_glue_field_point E M U hc fs hAgree i p
  have hSmooth : cxNativeAtlasCoeffRegular E M ∞ W :=
    cx_actual_open_cover_glue_field_smooth E M U hc fs hAgree (fun i => (w i).val.property.1)
  have hType (x : M) :
      W x ∈ cxNativeExactGrade E (cxInducedComplexAtlasJ E M x : E →L[ℝ] E) (1 : Fin 2) := by
    obtain ⟨i,hi⟩ := hc x
    let p : U i := ⟨x,hi⟩
    have heq := cx_open_subtype_intrinsic_J_eq E M (U i) p
    have ht := (w i).val.property.2 p
    change fs i p ∈ cxNativeExactGrade E (cxInducedComplexAtlasJ E (U i) p : E →L[ℝ] E) (1 : Fin 2) at ht
    rw [heq,← hSame i p] at ht
    exact ht
  let gluedOne : cxActualNativeSmoothBidegree E M 1 0 := ⟨W,⟨hSmooth,hType⟩⟩
  have hRes (i : ι) :
      cxActualNativePullbackOneType E (U i) E M (Subtype.val : U i → M)
        contMDiff_subtype_val (1 : Fin 2) gluedOne = (w i).val := by
    apply Subtype.ext
    change cxNativeFieldPull E (U i) E M (Subtype.val : U i → M) W = fs i
    rw [cx_open_subtype_literal_native_pull]
    exact funext (hSame i)
  have hClose : cxActualNativeDolbeaultDifferential E M 1 0 gluedOne = 0 := by
    apply Subtype.ext
    funext x
    obtain ⟨i,hi⟩ := hc x
    let p : U i := ⟨x,hi⟩
    have h := cx_actual_native_h10_outgoing_pullback E (U i) E M (Subtype.val : U i → M)
      contMDiff_subtype_val gluedOne
    have hz : cxActualNativeDolbeaultDifferential E (U i) 1 0 (w i).val = 0 := (w i).property
    rw [hRes i,hz] at h
    have hp := congrArg (fun q : cxActualNativeSmoothBidegree E (U i) 1 1 => q.val p) h.symm
    change cxNativeFieldPull E (U i) E M (Subtype.val : U i → M)
      (cxActualNativeDolbeaultDifferential E M 1 0 gluedOne).val p = 0 at hp
    rw [cx_open_subtype_literal_native_pull] at hp
    exact hp
  refine ⟨⟨gluedOne,hClose⟩,fun i => Subtype.ext (hRes i),?_⟩
  intro u hu
  apply Subtype.ext
  apply Subtype.ext
  change u.val.val = W
  apply cx_actual_open_cover_glue_field_unique E M U hc
  intro i p
  have he := congrArg (fun z : Z (U i) => z.val.val p) (hu i)
  exact (cx_actual_native_holomorphic_one_to_open_value E M (U i) u p).symm.trans
    (he.trans (hSame i p).symm)

end HolomorphicGluing

#print axioms cxActualNativeHolomorphicOneToOpen
#print axioms cxActualNativeHolomorphicOneOpenRestrict
#print axioms cx_actual_native_holomorphic_one_open_restrict_id
#print axioms cx_actual_native_holomorphic_one_open_restrict_comp
#print axioms cx_open_subtype_intrinsic_J_eq
#print axioms cx_actual_native_holomorphic_one_cover_compatible_iff
#print axioms cx_actual_native_holomorphic_one_open_cover_unique_glue

end CannasHarness.Chapter14ActualComplexification
