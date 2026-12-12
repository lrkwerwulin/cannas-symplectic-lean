import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module
namespace CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (U P : Submodule ℝ E)

def actualOrbitQuotientSubmodule : Submodule ℝ P := U.comap P.subtype
local notation "R" => actualOrbitQuotientSubmodule U P

variable (W : Submodule ℝ E) (hW : U⊔W=P)

/-- The exact map of the actual chosen complement into the actual
quotient P/U. No choice of another projection occurs in the map. -/
def actualTransverseSliceQuotientMap : W→ₗ[ℝ](P⧸R) :=
  (R).mkQ.comp (Submodule.inclusion (hW ▸ le_sup_right))

theorem actualTransverseSliceQuotientMap_bijective (hD : Disjoint U W) :
    Bijective (actualTransverseSliceQuotientMap U P W hW) := by
  let L := actualTransverseSliceQuotientMap U P W hW
  let Q := (R).mkQ
  constructor
  · intro x y he
    have hz : L (x-y)=0 := by rw [map_sub,he,sub_self]
    have hf : (Submodule.inclusion (hW ▸ le_sup_right) (x-y:W) : P)∈R :=
      (Submodule.Quotient.mk_eq_zero _).1 hz
    have hU : x.val-y.val∈U := hf
    have hW' : x.val-y.val∈W := W.sub_mem x.property y.property
    have hZ : x.val-y.val∈U⊓W := ⟨hU,hW'⟩
    rw [hD.eq_bot,Submodule.mem_bot] at hZ
    exact Subtype.ext (sub_eq_zero.mp hZ)
  · intro a
    obtain ⟨z,hz⟩ := (R).mkQ_surjective a
    have hZ : z.val∈U⊔W := by
      rw [hW]
      exact z.property
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp hZ
    let aU : P := ⟨u,(hW ▸ le_sup_left : U≤P) hu⟩
    let aW : P := ⟨w,(hW ▸ le_sup_right : W≤P) hw⟩
    have he' : aU+aW=z := Subtype.ext he
    have hQ0 : Q aU=0 := (Submodule.Quotient.mk_eq_zero _).2 hu
    refine ⟨⟨w,hw⟩,?_⟩
    change Q aW=a
    calc
      _=Q aU+Q aW := by rw [hQ0,zero_add]
      _=Q z := by rw [←map_add,he']
      _=a := hz

def actualTransverseSliceQuotientEquiv (hD : Disjoint U W) : W≃ₗ[ℝ](P⧸R) :=
  LinearEquiv.ofBijective (actualTransverseSliceQuotientMap U P W hW)
    (actualTransverseSliceQuotientMap_bijective U P W hW hD)

theorem actualTransverseSliceQuotientEquiv_apply (hD : Disjoint U W) (w : W) :
    actualTransverseSliceQuotientEquiv U P W hW hD w=
      actualTransverseSliceQuotientMap U P W hW w := rfl

variable {W' : Submodule ℝ E} (hW' : U⊔W'=P)
  (hD : Disjoint U W) (hD' : Disjoint U W')

/-- Comparison of the TWO actual complements, through the SAME
ambient quotient. It does not equate the original subtypes. -/
def actualSameOrbitTransverseSliceEquiv [FiniteDimensional ℝ E] : W≃L[ℝ]W' :=
  ((actualTransverseSliceQuotientEquiv U P W hW hD).trans
    (actualTransverseSliceQuotientEquiv U P W' hW' hD').symm).toContinuousLinearEquiv

variable [FiniteDimensional ℝ E]
local notation "C" => actualSameOrbitTransverseSliceEquiv U P W hW hW' hD hD'

theorem actualSameOrbitTransverseSliceEquiv_sameQuotient (w : W) :
    actualTransverseSliceQuotientMap U P W' hW' (C w)=
    actualTransverseSliceQuotientMap U P W hW w :=
  (actualTransverseSliceQuotientEquiv U P W' hW' hD').apply_symm_apply _

/-- The actual compared original ambient vectors differ only by
an actual orbit tangent, not by an arbitrary transverse vector. -/
theorem actualSameOrbitTransverseSliceEquiv_diff_mem (w : W) :
    (C w).val-w.val∈U := by
  let a : P := Submodule.inclusion (hW' ▸ le_sup_right) (C w)
  let b : P := Submodule.inclusion (hW ▸ le_sup_right) w
  have he : (R).mkQ a=(R).mkQ b :=
    actualSameOrbitTransverseSliceEquiv_sameQuotient U P W hW hW' hD hD' w
  have hz : (R).mkQ (a-b)=0 := by rw [map_sub,he,sub_self]
  have hu : a-b∈R := (Submodule.Quotient.mk_eq_zero (R)).mp hz
  exact hu

theorem actualSameOrbitTransverseSliceEquiv_unique (w : W) (v : W')
    (h : v.val-w.val∈U) : v=C w := by
  have he : v.val-(C w).val=(v.val-w.val)-((C w).val-w.val) := by abel
  have hU : v.val-(C w).val∈U := by
    rw [he]
    exact U.sub_mem h (actualSameOrbitTransverseSliceEquiv_diff_mem U P W hW hW' hD hD' w)
  have hz : v.val-(C w).val∈U⊓W' :=
    ⟨hU,W'.sub_mem v.property (C w).property⟩
  rw [hD'.eq_bot,Submodule.mem_bot] at hz
  exact Subtype.ext (sub_eq_zero.mp hz)

end CannasHarness.Chapter28ActualTransverseSliceQuotientEquiv
