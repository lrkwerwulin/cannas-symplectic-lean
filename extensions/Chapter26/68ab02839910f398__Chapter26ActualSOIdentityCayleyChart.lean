import CannasHarness.Chapter26ActualSOIdentityCayleyAlgebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-! A genuine identity chart on the original group with its matrix subtype
topology, not an atlas imported by fiat. Its value and inverse use the
actual Cayley formulas on their exact invertible open domains. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Matrix Set Function
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

def soCayleyGroupPatch (n : Type*) [Fintype n] [DecidableEq n] : Set (ActualSO n) :=
  {Q | IsUnit (Q.val+1).det}

def soCayleySkewPatch (n : Type*) [Fintype n] [DecidableEq n] : Set (ActualSkew n) :=
  {A | IsUnit (1-A.val).det}

theorem soCayleyGroupPatch_open : IsOpen (soCayleyGroupPatch n) := by
  unfold soCayleyGroupPatch
  have hc : Continuous (fun Q : ActualSO n => Q.val+(1:Mat)) :=
    continuous_subtype_val.add continuous_const
  simpa only [isUnit_iff_ne_zero] using isOpen_ne_fun hc.matrix_det continuous_const

theorem soCayleySkewPatch_open : IsOpen (soCayleySkewPatch n) := by
  unfold soCayleySkewPatch
  have hc : Continuous (fun A : ActualSkew n => (1:Mat)-A.val) :=
    continuous_const.sub continuous_subtype_val
  simpa only [isUnit_iff_ne_zero] using isOpen_ne_fun hc.matrix_det continuous_const

theorem soCayley_one_mem : (1 : ActualSO n) ∈ soCayleyGroupPatch n := by
  change IsUnit (1+1 : Mat).det
  exact det_two_ones_unit

theorem soCayley_zero_mem : (0 : ActualSkew n) ∈ soCayleySkewPatch n := by
  change IsUnit (1-0 : Mat).det
  simp

def soCayleyToSkew (Q : ActualSO n) : ActualSkew n := by
  classical
  exact if h : Q ∈ soCayleyGroupPatch n then ⟨cayleyMinus Q.val,cayleyMinus_mem_actualSkew Q h⟩
    else 0

def soCayleyFromSkew (A : ActualSkew n) : ActualSO n := by
  classical
  exact if h : A ∈ soCayleySkewPatch n then ⟨cayleyPlus A.val,cayleyPlus_mem_actualSO A h⟩
    else 1

theorem soCayleyToSkew_val (Q : ActualSO n) (h : Q ∈ soCayleyGroupPatch n) :
    (soCayleyToSkew Q).val = cayleyMinus Q.val := by simp [soCayleyToSkew,h]

theorem soCayleyFromSkew_val (A : ActualSkew n) (h : A ∈ soCayleySkewPatch n) :
    (soCayleyFromSkew A).val = cayleyPlus A.val := by simp [soCayleyFromSkew,h]

theorem soCayleyToSkew_maps : MapsTo (soCayleyToSkew (n := n))
    (soCayleyGroupPatch n) (soCayleySkewPatch n) := by
  intro Q h
  change IsUnit (1-(soCayleyToSkew Q).val).det
  rw [soCayleyToSkew_val Q h]
  exact cayleyMinus_domain_to_inverse Q.val h

theorem soCayleyFromSkew_maps : MapsTo (soCayleyFromSkew (n := n))
    (soCayleySkewPatch n) (soCayleyGroupPatch n) := by
  intro A h
  change IsUnit ((soCayleyFromSkew A).val+1).det
  rw [soCayleyFromSkew_val A h]
  exact cayleyPlus_domain_to_inverse A.val h

theorem soCayleyLeftInv : LeftInvOn (soCayleyFromSkew (n := n)) soCayleyToSkew (soCayleyGroupPatch n) := by
  intro Q hQ
  apply Subtype.ext
  rw [soCayleyFromSkew_val _ (soCayleyToSkew_maps hQ),soCayleyToSkew_val Q hQ]
  exact cayleyPlus_cayleyMinus Q.val hQ

theorem soCayleyRightInv : LeftInvOn (soCayleyToSkew (n := n)) soCayleyFromSkew (soCayleySkewPatch n) := by
  intro A hA
  apply Subtype.ext
  rw [soCayleyToSkew_val _ (soCayleyFromSkew_maps hA),soCayleyFromSkew_val A hA]
  exact cayleyMinus_cayleyPlus A.val hA

private theorem soCayley_continuous_inv_at (B : Mat) (h : IsUnit B.det) :
    ContinuousAt (Inv.inv : Mat → Mat) B := by
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ h.ne_zero :
    ContinuousAt (Inv.inv : ℝ → ℝ) B.det)

theorem soCayleyToSkew_continuous :
    ContinuousOn (soCayleyToSkew (n := n)) (soCayleyGroupPatch n) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have hd : ContinuousOn (fun Q : ActualSO n => cayleyMinus Q.val) (soCayleyGroupPatch n) := by
    intro Q hQ
    have hp : Continuous (fun P : ActualSO n => P.val+(1:Mat)) :=
      continuous_subtype_val.add continuous_const
    have hm : Continuous (fun P : ActualSO n => P.val-(1:Mat)) :=
      continuous_subtype_val.sub continuous_const
    have hi : ContinuousAt (fun P : ActualSO n => (P.val+1)⁻¹) Q :=
      ContinuousAt.comp (f := fun P : ActualSO n => P.val+(1:Mat))
        (soCayley_continuous_inv_at (Q.val+1) hQ) hp.continuousAt
    exact (hm.continuousAt.mul hi).continuousWithinAt
  exact hd.congr fun Q hQ => soCayleyToSkew_val Q hQ

theorem soCayleyFromSkew_continuous :
    ContinuousOn (soCayleyFromSkew (n := n)) (soCayleySkewPatch n) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have hd : ContinuousOn (fun A : ActualSkew n => cayleyPlus A.val) (soCayleySkewPatch n) := by
    intro A hA
    have hp : Continuous (fun B : ActualSkew n => (1:Mat)+B.val) :=
      continuous_const.add continuous_subtype_val
    have hm : Continuous (fun B : ActualSkew n => (1:Mat)-B.val) :=
      continuous_const.sub continuous_subtype_val
    have hi : ContinuousAt (fun B : ActualSkew n => (1-B.val)⁻¹) A :=
      ContinuousAt.comp (f := fun B : ActualSkew n => (1:Mat)-B.val)
        (soCayley_continuous_inv_at (1-A.val) hA) hm.continuousAt
    exact (hp.continuousAt.mul hi).continuousWithinAt
  exact hd.congr fun A hA => soCayleyFromSkew_val A hA

/-- Open chart on the actual determinant-one orthogonal group at I. -/
def actualSOIdentityCayleyChart (n : Type*) [Fintype n] [DecidableEq n] :
    OpenPartialHomeomorph (ActualSO n) (ActualSkew n) where
  toPartialEquiv := {
    toFun := soCayleyToSkew
    invFun := soCayleyFromSkew
    source := soCayleyGroupPatch n
    target := soCayleySkewPatch n
    map_source' := soCayleyToSkew_maps
    map_target' := soCayleyFromSkew_maps
    left_inv' := soCayleyLeftInv
    right_inv' := soCayleyRightInv }
  open_source := soCayleyGroupPatch_open
  open_target := soCayleySkewPatch_open
  continuousOn_toFun := soCayleyToSkew_continuous
  continuousOn_invFun := soCayleyFromSkew_continuous

theorem actualSOIdentityCayleyChart_at_one :
    (1 : ActualSO n) ∈ (actualSOIdentityCayleyChart n).source ∧
      actualSOIdentityCayleyChart n (1 : ActualSO n) = 0 := by
  refine ⟨soCayley_one_mem,?_⟩
  apply Subtype.ext
  change (soCayleyToSkew (1 : ActualSO n)).val = 0
  rw [soCayleyToSkew_val _ soCayley_one_mem]
  change cayleyMinus (1 : Mat) = 0
  simp [cayleyMinus]

#print axioms actualSOIdentityCayleyChart
#print axioms actualSOIdentityCayleyChart_at_one

end
end CannasHarness.Smooth.Ch26Orthogonal
