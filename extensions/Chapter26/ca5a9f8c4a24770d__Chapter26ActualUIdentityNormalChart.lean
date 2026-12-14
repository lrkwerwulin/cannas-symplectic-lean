import CannasHarness.Chapter26ActualUAmbientGramIFT

/-! A true identity chart on the original U(n) subtype with inherited
matrix topology. Its model is all skew-Hermitian matrices, and the
matrix derivative of the true inverse at zero is their inclusion. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Set Filter Matrix
open scoped Matrix.Norms.Operator ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n

def uIdentityGroupSource : Set G := Subtype.val ⁻¹' uAmbientSource

def uIdentityModelTarget : Set K := Subtype.val ⁻¹' uAmbientTarget

def uIdentityForwardExtension (A : Mat) : K := uSkewProjection (uNormalPhi A)

theorem uIdentityForwardExtension_smooth : ContDiff ℝ ∞ (uIdentityForwardExtension (n:=n)) := by
  let L : Mat →L[ℝ] K := uSkewProjection (n:=n)
  have hL : ContDiff ℝ ∞ (fun A : Mat => L A) := L.contDiff
  exact hL.comp (uNormalPhi_contDiff (n:=n))

def uIdentityGroupToModel (Q : G) : K := uIdentityForwardExtension Q.val

def uIdentityModelToGroup (X : K) : G := by
  classical
  if h : X ∈ uIdentityModelTarget then
    refine ⟨uAmbientIFT.symm X.val,?_⟩
    apply (uNormalPhi_mem_iff _).mp
    rw [uAmbient_inverse_right h]
    exact X.property
  else exact 1

theorem uIdentityGroupToModel_val (Q : G) : (uIdentityGroupToModel Q).val = uNormalPhi Q.val :=
  uSkewProjectionAmbient_fixes ((uNormalPhi_mem_iff _).mpr Q.property)

theorem uIdentityModelToGroup_val (X : K) (h : X ∈ uIdentityModelTarget) :
    (uIdentityModelToGroup X).val = uAmbientIFT.symm X.val := by
  simp only [uIdentityModelToGroup,dif_pos h]

theorem uIdentityGroupToModel_maps :
    MapsTo (uIdentityGroupToModel (n:=n)) uIdentityGroupSource uIdentityModelTarget := by
  intro Q hQ
  change (uIdentityGroupToModel Q).val ∈ uAmbientTarget
  rw [uIdentityGroupToModel_val]
  exact uAmbient_forward_maps hQ

theorem uIdentityModelToGroup_maps :
    MapsTo (uIdentityModelToGroup (n:=n)) uIdentityModelTarget uIdentityGroupSource := by
  intro X hX
  change (uIdentityModelToGroup X).val ∈ uAmbientSource
  rw [uIdentityModelToGroup_val X hX]
  exact hX.2

theorem actualUIdentityNormalChartInverse_contDiffAux :
    ContDiffOn ℝ ∞ (fun X : K => (uIdentityModelToGroup X).val) uIdentityModelTarget := by
  have h : ContDiffOn ℝ ∞ (fun X : K => uAmbientIFT.symm X.val) uIdentityModelTarget :=
    uAmbientInverse_contDiffOn.comp (uSkewModel n).subtypeL.contDiff.contDiffOn (fun _ hX => hX)
  exact h.congr uIdentityModelToGroup_val

/-- The genuine local homeomorphism on the actual unitary carrier. -/
def actualUIdentityNormalChart : OpenPartialHomeomorph G K where
  toPartialEquiv :=
    { toFun := uIdentityGroupToModel
      invFun := uIdentityModelToGroup
      source := uIdentityGroupSource
      target := uIdentityModelTarget
      map_source' := uIdentityGroupToModel_maps
      map_target' := uIdentityModelToGroup_maps
      left_inv' := by
        intro Q hQ
        apply Subtype.ext
        rw [uIdentityModelToGroup_val _ (uIdentityGroupToModel_maps hQ),uIdentityGroupToModel_val]
        exact uAmbient_inverse_left hQ
      right_inv' := by
        intro X hX
        apply Subtype.ext
        rw [uIdentityGroupToModel_val,uIdentityModelToGroup_val _ hX]
        exact uAmbient_inverse_right hX }
  open_source := uAmbientSource_open.preimage continuous_subtype_val
  open_target := uAmbientTarget_open.preimage continuous_subtype_val
  continuousOn_toFun :=
    (uIdentityForwardExtension_smooth.continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr actualUIdentityNormalChartInverse_contDiffAux.continuousOn

theorem actualUIdentityNormalChart_one :
    (1:G) ∈ actualUIdentityNormalChart.source ∧ actualUIdentityNormalChart (1:G) = 0 := by
  refine ⟨uAmbientSource_one,?_⟩
  apply Subtype.ext
  exact (uIdentityGroupToModel_val 1).trans uNormalPhi_one

theorem actualUIdentityNormalChart_zero :
    (0:K) ∈ actualUIdentityNormalChart.target ∧ actualUIdentityNormalChart.symm (0:K) = 1 := by
  refine ⟨uAmbientTarget_zero,?_⟩
  apply Subtype.ext
  exact (uIdentityModelToGroup_val 0 uAmbientTarget_zero).trans uAmbientIFT_symm_zero

theorem actualUIdentityNormalChart_eq_extension (Q : G) :
    actualUIdentityNormalChart Q = uIdentityForwardExtension Q.val := rfl

theorem actualUIdentityNormalChart_inverse_contDiffOn :
    ContDiffOn ℝ ∞ (fun X : K => (actualUIdentityNormalChart.symm X).val)
      actualUIdentityNormalChart.target :=
  actualUIdentityNormalChartInverse_contDiffAux

theorem actualUIdentityNormalChart_inverse_hasFDerivAt_zero :
    HasFDerivAt (fun X : K => (actualUIdentityNormalChart.symm X).val)
      (uSkewModel n).subtypeL (0:K) := by
  have hs : HasFDerivAt (fun X : K => X.val) (uSkewModel n).subtypeL (0:K) :=
    (uSkewModel n).subtypeL.hasFDerivAt
  have ha : HasFDerivAt (uAmbientIFT (n:=n)).symm (ContinuousLinearMap.id ℝ Mat) ((0:K).val) :=
    uAmbientInverse_hasFDerivAt_zero
  have h := (ha.comp (0:K) hs).congr_fderiv (ContinuousLinearMap.id_comp _)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(actualUIdentityNormalChart (n:=n)).open_target.mem_nhds
      actualUIdentityNormalChart_zero.1] with X hX
  exact uIdentityModelToGroup_val X hX

#print axioms actualUIdentityNormalChart
#print axioms actualUIdentityNormalChart_one
#print axioms actualUIdentityNormalChart_zero
#print axioms actualUIdentityNormalChart_inverse_contDiffOn
#print axioms actualUIdentityNormalChart_inverse_hasFDerivAt_zero

end
end CannasHarness.Smooth.Ch26FullUnitary
