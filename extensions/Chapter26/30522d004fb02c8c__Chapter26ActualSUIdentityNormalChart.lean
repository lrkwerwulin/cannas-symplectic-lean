import CannasHarness.Chapter26ActualSUCorrectedAmbientIFT

/-! Restrict the actual ambient IFT homeomorphism to the original group
and the original traceless skew-Hermitian submodule. These are an open
neighborhood of the identity in the group and an open neighborhood of
zero in the model, not open sets in the entire ambient matrix space. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Set Filter Matrix
open scoped Matrix.Norms.Operator ContDiff
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => ActualSU n

def suIdentityGroupSource (j : n) : Set G := Subtype.val ⁻¹' suAmbientChartSource j

def suIdentityModelTarget (j : n) : Set K := Subtype.val ⁻¹' suAmbientChartTarget j

theorem suIdentityGroupSource_open (j : n) : IsOpen (suIdentityGroupSource j) :=
  (suAmbientChartSource_open j).preimage continuous_subtype_val

theorem suIdentityModelTarget_open (j : n) : IsOpen (suIdentityModelTarget j) :=
  (suAmbientChartTarget_open j).preimage continuous_subtype_val

def suIdentityGroupToModel (j : n) (Q : G) : K := by
  classical
  exact if h : Q ∈ suIdentityGroupSource j then
    ⟨suCorrectedPhi j Q.val, (suCorrectedPhi_mem_iff j Q.val h.2.1).mpr Q.property⟩ else 0

def suIdentityModelToGroup (j : n) (X : K) : G := by
  classical
  if h : X ∈ suIdentityModelTarget j then
    refine ⟨(suAmbientIFT j).symm X.val, ?_⟩
    apply (suCorrectedPhi_mem_iff j ((suAmbientIFT j).symm X.val) h.2.2.1).mp
    rw [suAmbientChart_inverse_right j h]
    exact X.property
  else exact 1

theorem suIdentityGroupToModel_val (j : n) (Q : G) (h : Q ∈ suIdentityGroupSource j) :
    (suIdentityGroupToModel j Q).val = suCorrectedPhi j Q.val := by
  simp only [suIdentityGroupToModel, dif_pos h]

theorem suIdentityModelToGroup_val (j : n) (X : K) (h : X ∈ suIdentityModelTarget j) :
    (suIdentityModelToGroup j X).val = (suAmbientIFT j).symm X.val := by
  simp only [suIdentityModelToGroup, dif_pos h]

theorem suIdentityGroupToModel_maps (j : n) :
    MapsTo (suIdentityGroupToModel j) (suIdentityGroupSource j) (suIdentityModelTarget j) := by
  intro Q hQ
  change (suIdentityGroupToModel j Q).val ∈ suAmbientChartTarget j
  rw [suIdentityGroupToModel_val j Q hQ]
  exact suAmbientChart_forward_maps j hQ

theorem suIdentityModelToGroup_maps (j : n) :
    MapsTo (suIdentityModelToGroup j) (suIdentityModelTarget j) (suIdentityGroupSource j) := by
  intro X hX
  change (suIdentityModelToGroup j X).val ∈ suAmbientChartSource j
  rw [suIdentityModelToGroup_val j X hX]
  exact hX.2

theorem suIdentityChart_leftInv (j : n) :
    LeftInvOn (suIdentityModelToGroup j) (suIdentityGroupToModel j) (suIdentityGroupSource j) := by
  intro Q hQ
  apply Subtype.ext
  rw [suIdentityModelToGroup_val j _ (suIdentityGroupToModel_maps j hQ),
    suIdentityGroupToModel_val j Q hQ]
  exact suAmbientChart_inverse_left j hQ

theorem suIdentityChart_rightInv (j : n) :
    LeftInvOn (suIdentityGroupToModel j) (suIdentityModelToGroup j) (suIdentityModelTarget j) := by
  intro X hX
  apply Subtype.ext
  rw [suIdentityGroupToModel_val j _ (suIdentityModelToGroup_maps j hX),
    suIdentityModelToGroup_val j X hX]
  exact suAmbientChart_inverse_right j hX

theorem suIdentityGroupToModel_continuousOn (j : n) :
    ContinuousOn (suIdentityGroupToModel j) (suIdentityGroupSource j) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have h : Continuous (fun Q : G => suCorrectedPhi j Q.val) :=
    (suCorrectedPhi_contDiff j).continuous.comp continuous_subtype_val
  exact h.continuousOn.congr (fun Q hQ => suIdentityGroupToModel_val j Q hQ)

theorem suIdentityModelToGroup_continuousOn (j : n) :
    ContinuousOn (suIdentityModelToGroup j) (suIdentityModelTarget j) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have h : ContinuousOn (fun X : K => (suAmbientIFT j).symm X.val) (suIdentityModelTarget j) :=
    (suAmbientChartInverse_contDiffOn j).continuousOn.comp continuous_subtype_val.continuousOn
      (fun _ hX => hX)
  exact h.congr (fun X hX => suIdentityModelToGroup_val j X hX)

/-- The genuine identity chart of the original SU subtype, with its
inherited matrix topology and the original real traceless skew model. -/
def actualSUIdentityNormalChart (j : n) : OpenPartialHomeomorph G K where
  toPartialEquiv := {
    toFun := suIdentityGroupToModel j
    invFun := suIdentityModelToGroup j
    source := suIdentityGroupSource j
    target := suIdentityModelTarget j
    map_source' := suIdentityGroupToModel_maps j
    map_target' := suIdentityModelToGroup_maps j
    left_inv' := suIdentityChart_leftInv j
    right_inv' := suIdentityChart_rightInv j }
  open_source := suIdentityGroupSource_open j
  open_target := suIdentityModelTarget_open j
  continuousOn_toFun := suIdentityGroupToModel_continuousOn j
  continuousOn_invFun := suIdentityModelToGroup_continuousOn j

theorem actualSUIdentityNormalChart_one (j : n) :
    (1:G) ∈ (actualSUIdentityNormalChart j).source ∧ actualSUIdentityNormalChart j (1:G) = 0 := by
  have h : (1:G) ∈ suIdentityGroupSource j := suAmbientChartSource_one j
  refine ⟨h,?_⟩
  apply Subtype.ext
  exact (suIdentityGroupToModel_val j 1 h).trans (suCorrectedPhi_one j)

theorem actualSUIdentityNormalChart_zero (j : n) :
    (0:K) ∈ (actualSUIdentityNormalChart j).target ∧ (actualSUIdentityNormalChart j).symm (0:K) = 1 := by
  have h : (0:K) ∈ suIdentityModelTarget j := suAmbientChartTarget_zero j
  refine ⟨h,?_⟩
  apply Subtype.ext
  exact (suIdentityModelToGroup_val j 0 h).trans (suAmbientIFT_symm_zero j)

theorem actualSUIdentityNormalChart_positive (j : n) {Q : G}
    (hQ : Q ∈ (actualSUIdentityNormalChart j).source) : 0 < Q.val.det.re :=
  hQ.2.1

/-- A smooth ambient extension of the true forward chart. -/
def suIdentityChartForwardExtension (j : n) (A : Mat) : K :=
  suTangentModelProjectionCLM j (suCorrectedPhi j A)

theorem suIdentityChartForwardExtension_contDiff (j : n) :
    ContDiff ℝ ∞ (suIdentityChartForwardExtension j) :=
  (suTangentModelProjectionCLM j).contDiff.comp (suCorrectedPhi_contDiff j)

theorem actualSUIdentityNormalChart_eq_extension (j : n) (Q : G)
    (hQ : Q ∈ (actualSUIdentityNormalChart j).source) :
    actualSUIdentityNormalChart j Q = suIdentityChartForwardExtension j Q.val := by
  apply Subtype.ext
  change (suIdentityGroupToModel j Q).val = suTangentProjectionCLM j (suCorrectedPhi j Q.val)
  rw [suIdentityGroupToModel_val j Q hQ]
  exact (suTangentProjection_fixes_model j
    ((suCorrectedPhi_mem_iff j Q.val hQ.2.1).mpr Q.property)).symm

theorem actualSUIdentityNormalChart_inverse_contDiffOn (j : n) :
    ContDiffOn ℝ ∞ (fun X : K => ((actualSUIdentityNormalChart j).symm X).val)
      (actualSUIdentityNormalChart j).target := by
  have h : ContDiffOn ℝ ∞ (fun X : K => (suAmbientIFT j).symm X.val) (suIdentityModelTarget j) :=
    (suAmbientChartInverse_contDiffOn j).comp
      ((suSubmodule n).subtypeL.contDiff.contDiffOn) (fun _ hX => hX)
  exact h.congr (fun X hX => suIdentityModelToGroup_val j X hX)

theorem actualSUIdentityNormalChart_inverse_hasFDerivAt_zero (j : n) :
    HasFDerivAt (fun X : K => ((actualSUIdentityNormalChart j).symm X).val)
      (suSubmodule n).subtypeL (0:K) := by
  have hs : HasFDerivAt (fun X : K => X.val) (suSubmodule n).subtypeL (0:K) :=
    (suSubmodule n).subtypeL.hasFDerivAt
  have ha : HasFDerivAt (suAmbientIFT j).symm (ContinuousLinearMap.id ℝ Mat) ((0:K).val) :=
    suAmbientChartInverse_hasFDerivAt_zero j
  have h := (ha.comp (0:K) hs).congr_fderiv (ContinuousLinearMap.id_comp _)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(actualSUIdentityNormalChart j).open_target.mem_nhds
      (actualSUIdentityNormalChart_zero j).1] with X hX
  exact suIdentityModelToGroup_val j X hX

#print axioms actualSUIdentityNormalChart
#print axioms actualSUIdentityNormalChart_one
#print axioms actualSUIdentityNormalChart_zero
#print axioms actualSUIdentityNormalChart_positive
#print axioms suIdentityChartForwardExtension_contDiff
#print axioms actualSUIdentityNormalChart_eq_extension
#print axioms actualSUIdentityNormalChart_inverse_contDiffOn
#print axioms actualSUIdentityNormalChart_inverse_hasFDerivAt_zero

end
end CannasHarness.Smooth.Ch26SpecialUnitary
