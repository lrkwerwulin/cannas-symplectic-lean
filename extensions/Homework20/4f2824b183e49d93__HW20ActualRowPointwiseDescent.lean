import CannasHarness.HW20ActualRowRestrictedInvariant

/-! Literal pointwise descent of the original HW20(1) restricted
alternating tensor to the same native stock quotient. Independence of
all representative and tangent-lift choices is checked before using a
classical choice of right inverse. No smoothness or closedness claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowPointwiseDescent

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowOrbitWindow
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowRestrictedRadical
open CannasHarness.Smooth.HW20ActualRowRestrictedInvariant

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ

private theorem equal_lift_first (A : Z) (u u' v : M)
    (h : actualRowQuotientDifferential A u = actualRowQuotientDifferential A u') :
    actualRowRestrictedTwoForm A ![u,v] = actualRowRestrictedTwoForm A ![u',v] := by
  have hker : u-u' ∈ (actualRowQuotientDifferential A).ker := by
    change actualRowQuotientDifferential A (u-u') = 0
    rw [map_sub,h,sub_self]
  have hrad : u-u' ∈ actualRowRestrictedRadical A :=
    (actualRowRestrictedRadical_quotient A).symm ▸ hker
  calc
    _ = actualRowRestrictedTwoForm A ![(u-u')+u',v] := by rw [sub_add_cancel]
    _ = _ := by rw [actualRowRestrictedTwoForm_add_left,hrad v,zero_add]

/-- Independence of both actual tangent lifts at a given original row. -/
theorem actualRowRestrictedTwoForm_equal_lifts (A : Z) (u v u' v' : M)
    (hu : actualRowQuotientDifferential A u = actualRowQuotientDifferential A u')
    (hv : actualRowQuotientDifferential A v = actualRowQuotientDifferential A v') :
    actualRowRestrictedTwoForm A ![u,v] = actualRowRestrictedTwoForm A ![u',v'] := by
  calc
    _ = actualRowRestrictedTwoForm A ![u',v] := equal_lift_first A u u' v hu
    _ = -actualRowRestrictedTwoForm A ![v,u'] := actualRowRestrictedTwoForm_swap A v u'
    _ = -actualRowRestrictedTwoForm A ![v',u'] := congrArg Neg.neg (equal_lift_first A v v' u' hv)
    _ = _ := (actualRowRestrictedTwoForm_swap A v' u').symm

/-- Actual independence of the representative row as well as of both
tangent lifts, proved on the literal stock quotient fiber. -/
theorem actualRowRestrictedTwoForm_equal_orbit_lifts (A B : Z)
    (h : actualRowOrbitProject A = actualRowOrbitProject B) (u v u' v' : M)
    (hu : actualRowQuotientDifferential A u = actualRowQuotientDifferential B u')
    (hv : actualRowQuotientDifferential A v = actualRowQuotientDifferential B v') :
    actualRowRestrictedTwoForm A ![u,v] = actualRowRestrictedTwoForm B ![u',v'] := by
  obtain ⟨g,hg⟩ := (actualRowOrbitProject_eq_iff A B).mp h
  change actualRowTranslate g A = B at hg
  subst B
  let T := actualRowTranslateDifferential g A
  have hD := actualRowQuotientDifferential_translate g A
  have hu' : actualRowQuotientDifferential (actualRowTranslate g A) (T u) =
      actualRowQuotientDifferential (actualRowTranslate g A) u' :=
    (congrArg (fun D : M →L[ℝ] E ↦ D u) hD).trans hu
  have hv' : actualRowQuotientDifferential (actualRowTranslate g A) (T v) =
      actualRowQuotientDifferential (actualRowTranslate g A) v' :=
    (congrArg (fun D : M →L[ℝ] E ↦ D v) hD).trans hv
  exact (actualRowRestrictedTwoForm_translate g A u v).symm.trans
    (actualRowRestrictedTwoForm_equal_lifts (actualRowTranslate g A) (T u) (T v) u' v' hu' hv')

/-- Any actual two representative lifts give exactly the same bundled
alternating pairing on the same true quotient tangent space. -/
theorem actualRowRestrictedTwoForm_split_compare (A B : Z)
    (h : actualRowOrbitProject A = actualRowOrbitProject B) (K J : E →L[ℝ] M)
    (hK : (actualRowQuotientDifferential A).comp K = ContinuousLinearMap.id ℝ E)
    (hJ : (actualRowQuotientDifferential B).comp J = ContinuousLinearMap.id ℝ E) :
    (actualRowRestrictedTwoForm A).compContinuousLinearMap K =
      (actualRowRestrictedTwoForm B).compContinuousLinearMap J := by
  apply nativeRowTwoForm_ext
  intro u v
  rw [nativeRowTwoForm_comp_eval,nativeRowTwoForm_comp_eval]
  exact actualRowRestrictedTwoForm_equal_orbit_lifts A B h (K u) (K v) (J u) (J v)
    ((congrArg (fun D : E →L[ℝ] E ↦ D u) hK).trans (congrArg (fun D : E →L[ℝ] E ↦ D u) hJ).symm)
    ((congrArg (fun D : E →L[ℝ] E ↦ D v) hK).trans (congrArg (fun D : E →L[ℝ] E ↦ D v) hJ).symm)

/-- At each actual quotient point, a real continuous alternating
two-form on its actual native tangent (represented by the fixed model).
No continuity of the choices or of this field is presumed. -/
def actualRowQuotientPointwiseTwoForm (q : Q) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  let A := Classical.choose ((actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective q)
  let K := Classical.choose (actualRowQuotientDifferential_split A)
  (actualRowRestrictedTwoForm A).compContinuousLinearMap K

theorem actualRowQuotientPointwiseTwoForm_eq_of_split (A : Z) (K : E →L[ℝ] M)
    (hK : (actualRowQuotientDifferential A).comp K = ContinuousLinearMap.id ℝ E) :
    actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A) =
      (actualRowRestrictedTwoForm A).compContinuousLinearMap K := by
  let q := actualRowOrbitProject A
  let hq := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective q
  let B := Classical.choose hq
  let J := Classical.choose (actualRowQuotientDifferential_split B)
  change (actualRowRestrictedTwoForm B).compContinuousLinearMap J = _
  exact actualRowRestrictedTwoForm_split_compare B A (Classical.choose_spec hq) J K
    (Classical.choose_spec (actualRowQuotientDifferential_split B)) hK

/-- Actual pullback identity through the genuine original differential,
as a bundled equality, not only a definition at some convenient row. -/
theorem actualRowQuotientPointwiseTwoForm_pullback (A : Z) :
    (actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A)).compContinuousLinearMap
      (actualRowQuotientDifferential A) = actualRowRestrictedTwoForm A := by
  obtain ⟨K,hK⟩ := actualRowQuotientDifferential_split A
  let D := actualRowQuotientDifferential A
  apply nativeRowTwoForm_ext
  intro u v
  rw [nativeRowTwoForm_comp_eval,actualRowQuotientPointwiseTwoForm_eq_of_split A K hK,
    nativeRowTwoForm_comp_eval]
  exact actualRowRestrictedTwoForm_equal_lifts A (K (D u)) (K (D v)) u v
    (congrArg (fun F : E →L[ℝ] E ↦ F (D u)) hK)
    (congrArg (fun F : E →L[ℝ] E ↦ F (D v)) hK)

theorem actualRowQuotientPointwiseTwoForm_pullback_eval (A : Z) (u v : M) :
    actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A)
      ![actualRowQuotientDifferential A u,actualRowQuotientDifferential A v] =
      actualRowRestrictedTwoForm A ![u,v] := by
  rw [← nativeRowTwoForm_comp_eval (actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A))
    (actualRowQuotientDifferential A) u v,actualRowQuotientPointwiseTwoForm_pullback]

theorem actualRowQuotientPointwiseTwoForm_unique
    (β : Q → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hβ : ∀ A : Z, (β (actualRowOrbitProject A)).compContinuousLinearMap
      (actualRowQuotientDifferential A) = actualRowRestrictedTwoForm A) :
    β = actualRowQuotientPointwiseTwoForm := by
  funext q
  obtain ⟨A,rfl⟩ := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective q
  apply nativeRowTwoForm_ext
  intro u v
  obtain ⟨x,hx⟩ := actualRowQuotientDifferential_surjective A u
  obtain ⟨y,hy⟩ := actualRowQuotientDifferential_surjective A v
  calc
    _ = β (actualRowOrbitProject A)
        ![actualRowQuotientDifferential A x,actualRowQuotientDifferential A y] := by rw [hx,hy]
    _ = actualRowRestrictedTwoForm A ![x,y] := by
      rw [← nativeRowTwoForm_comp_eval (β (actualRowOrbitProject A))
        (actualRowQuotientDifferential A) x y,hβ]
    _ = _ := by rw [← actualRowQuotientPointwiseTwoForm_pullback_eval A x y,hx,hy]

/-- Genuine pointwise nondegeneracy on the actual quotient tangent,
by native surjectivity and the already exact actual radical. -/
theorem actualRowQuotientPointwiseTwoForm_nondegenerate (q : Q) (u : E)
    (h : ∀ v : E, actualRowQuotientPointwiseTwoForm q ![u,v] = 0) : u = 0 := by
  obtain ⟨A,rfl⟩ := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective q
  obtain ⟨x,hx⟩ := actualRowQuotientDifferential_surjective A u
  have hrad : x ∈ actualRowRestrictedRadical A := by
    intro y
    rw [← actualRowQuotientPointwiseTwoForm_pullback_eval A x y,hx]
    exact h _
  rw [actualRowRestrictedRadical_quotient A] at hrad
  exact hx.symm.trans hrad

#print axioms actualRowRestrictedTwoForm_equal_lifts
#print axioms actualRowRestrictedTwoForm_equal_orbit_lifts
#print axioms actualRowRestrictedTwoForm_split_compare
#print axioms actualRowQuotientPointwiseTwoForm
#print axioms actualRowQuotientPointwiseTwoForm_eq_of_split
#print axioms actualRowQuotientPointwiseTwoForm_pullback
#print axioms actualRowQuotientPointwiseTwoForm_pullback_eval
#print axioms actualRowQuotientPointwiseTwoForm_unique
#print axioms actualRowQuotientPointwiseTwoForm_nondegenerate
end CannasHarness.Smooth.HW20ActualRowPointwiseDescent
