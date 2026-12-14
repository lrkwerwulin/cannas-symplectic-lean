import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-! Cannas §25.2, p.157 b003: literal directness of the vertical, mixed
and horizontal two-form components of a given tangent-space splitting.
The three maps act on actual continuous alternating two forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Function
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "Two" => E [⋀^Fin 2]→L[ℝ] W
local notation "End" => E →L[ℝ] E

def horizontalComplement (P : End) : End := ContinuousLinearMap.id ℝ E - P

def vertTwoProjection (P : End) : Two →ₗ[ℝ] Two :=
  ContinuousAlternatingMap.compContinuousLinearMapₗ P

def horizTwoProjection (P : End) : Two →ₗ[ℝ] Two :=
  vertTwoProjection (horizontalComplement P)

def mixedTwoProjection (P : End) : Two →ₗ[ℝ] Two :=
  LinearMap.id - vertTwoProjection P - horizTwoProjection P

private theorem projectors_apply_split (P : End) (hp : P.comp P = P) (v : E) :
    P (P v) = P v ∧
    P (horizontalComplement P v) = 0 ∧
    horizontalComplement P (P v) = 0 ∧
    horizontalComplement P (horizontalComplement P v) = horizontalComplement P v := by
  have hv : P (P v) = P v := DFunLike.congr_fun hp v
  have hh : P (v-P v) = 0 := by rw [map_sub,hv,sub_self]
  exact ⟨hv,hh,sub_eq_zero.mpr hv.symm,by
    change (v-P v)-P (v-P v) = v-P v
    rw [hh,sub_zero]⟩

theorem vertTwoProjection_idempotent (P : End) (hp : P.comp P = P) (a : Two) :
    vertTwoProjection P (vertTwoProjection P a) = vertTwoProjection P a := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => P (P (v i))) = a (fun i => P (v i))
  exact congrArg a (funext fun i => (projectors_apply_split P hp (v i)).1)

theorem horizTwoProjection_idempotent (P : End) (hp : P.comp P = P) (a : Two) :
    horizTwoProjection P (horizTwoProjection P a) = horizTwoProjection P a := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => horizontalComplement P (horizontalComplement P (v i))) =
    a (fun i => horizontalComplement P (v i))
  exact congrArg a (funext fun i => (projectors_apply_split P hp (v i)).2.2.2)

theorem vertTwoProjection_horiz_zero (P : End) (hp : P.comp P = P) (a : Two) :
    vertTwoProjection P (horizTwoProjection P a) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => horizontalComplement P (P (v i))) = 0
  apply a.map_coord_zero (0 : Fin 2)
  exact (projectors_apply_split P hp _).2.2.1

theorem horizTwoProjection_vert_zero (P : End) (hp : P.comp P = P) (a : Two) :
    horizTwoProjection P (vertTwoProjection P a) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => P (horizontalComplement P (v i))) = 0
  apply a.map_coord_zero (0 : Fin 2)
  exact (projectors_apply_split P hp _).2.1

theorem vertTwoProjection_mixed_zero (P : End) (hp : P.comp P = P) (a : Two) :
    vertTwoProjection P (mixedTwoProjection P a) = 0 := by
  change vertTwoProjection P (a - vertTwoProjection P a - horizTwoProjection P a) = 0
  rw [map_sub,map_sub,vertTwoProjection_idempotent P hp,vertTwoProjection_horiz_zero P hp,
    sub_self,sub_zero]

theorem horizTwoProjection_mixed_zero (P : End) (hp : P.comp P = P) (a : Two) :
    horizTwoProjection P (mixedTwoProjection P a) = 0 := by
  change horizTwoProjection P (a - vertTwoProjection P a - horizTwoProjection P a) = 0
  rw [map_sub,map_sub,horizTwoProjection_idempotent P hp,horizTwoProjection_vert_zero P hp,
    sub_zero,sub_self]

theorem mixedTwoProjection_eq_self_iff (P : End) (hp : P.comp P = P) (a : Two) :
    mixedTwoProjection P a = a ↔ vertTwoProjection P a = 0 ∧ horizTwoProjection P a = 0 := by
  constructor
  · intro ha
    exact ⟨(congrArg (vertTwoProjection P) ha).symm.trans (vertTwoProjection_mixed_zero P hp a),
      (congrArg (horizTwoProjection P) ha).symm.trans (horizTwoProjection_mixed_zero P hp a)⟩
  · rintro ⟨hv,hh⟩
    change a - vertTwoProjection P a - horizTwoProjection P a = a
    rw [hv,hh,sub_zero,sub_zero]

theorem mixedTwoProjection_vert_zero (P : End) (hp : P.comp P = P) (a : Two) :
    mixedTwoProjection P (vertTwoProjection P a) = 0 := by
  change vertTwoProjection P a - vertTwoProjection P (vertTwoProjection P a) -
    horizTwoProjection P (vertTwoProjection P a) = 0
  rw [vertTwoProjection_idempotent P hp,horizTwoProjection_vert_zero P hp,sub_self,sub_zero]

theorem mixedTwoProjection_horiz_zero (P : End) (hp : P.comp P = P) (a : Two) :
    mixedTwoProjection P (horizTwoProjection P a) = 0 := by
  change horizTwoProjection P a - vertTwoProjection P (horizTwoProjection P a) -
    horizTwoProjection P (horizTwoProjection P a) = 0
  rw [vertTwoProjection_horiz_zero P hp,horizTwoProjection_idempotent P hp,sub_zero,sub_self]

theorem mixedTwoProjection_idempotent (P : End) (hp : P.comp P = P) (a : Two) :
    mixedTwoProjection P (mixedTwoProjection P a) = mixedTwoProjection P a :=
  (mixedTwoProjection_eq_self_iff P hp _).2
    ⟨vertTwoProjection_mixed_zero P hp a,horizTwoProjection_mixed_zero P hp a⟩

def nativeTwoFormThreeWayEquiv (P : End) (hp : P.comp P = P) :
    Two ≃ₗ[ℝ] (LinearMap.range (vertTwoProjection (W:=W) P) ×
      LinearMap.range (mixedTwoProjection (W:=W) P) × LinearMap.range (horizTwoProjection (W:=W) P)) where
  toFun a := (⟨vertTwoProjection P a,⟨a,rfl⟩⟩,⟨mixedTwoProjection P a,⟨a,rfl⟩⟩,
     ⟨horizTwoProjection P a,⟨a,rfl⟩⟩)
  invFun abc := abc.1.val + abc.2.1.val + abc.2.2.val
  left_inv a := by
    change vertTwoProjection P a + mixedTwoProjection P a + horizTwoProjection P a = a
    change vertTwoProjection P a + (a-vertTwoProjection P a-horizTwoProjection P a) +
      horizTwoProjection P a = a
    abel
  right_inv := by
    rintro ⟨⟨a,⟨x,rfl⟩⟩,⟨b,⟨y,rfl⟩⟩,⟨c,⟨z,rfl⟩⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      change vertTwoProjection P (vertTwoProjection P x+mixedTwoProjection P y+horizTwoProjection P z) =
        vertTwoProjection P x
      rw [map_add,map_add,vertTwoProjection_idempotent P hp,vertTwoProjection_mixed_zero P hp,
        vertTwoProjection_horiz_zero P hp,add_zero,add_zero]
    · apply Prod.ext
      · apply Subtype.ext
        change mixedTwoProjection P (vertTwoProjection P x+mixedTwoProjection P y+horizTwoProjection P z) =
          mixedTwoProjection P y
        rw [map_add,map_add,mixedTwoProjection_vert_zero P hp,mixedTwoProjection_idempotent P hp,
          mixedTwoProjection_horiz_zero P hp,zero_add,add_zero]
      · apply Subtype.ext
        change horizTwoProjection P (vertTwoProjection P x+mixedTwoProjection P y+horizTwoProjection P z) =
          horizTwoProjection P z
        rw [map_add,map_add,horizTwoProjection_vert_zero P hp,horizTwoProjection_mixed_zero P hp,
          horizTwoProjection_idempotent P hp,zero_add,zero_add]
  map_add' a b := Prod.ext (Subtype.ext (map_add (vertTwoProjection P) a b))
    (Prod.ext (Subtype.ext (map_add (mixedTwoProjection P) a b))
      (Subtype.ext (map_add (horizTwoProjection P) a b)))
  map_smul' r a := Prod.ext (Subtype.ext (map_smul (vertTwoProjection P) r a))
    (Prod.ext (Subtype.ext (map_smul (mixedTwoProjection P) r a))
      (Subtype.ext (map_smul (horizTwoProjection P) r a)))

theorem nativeTwoFormThreeWay_sum_unique (P : End) (hp : P.comp P = P) (a : Two) :
    ∃! (t : (LinearMap.range (vertTwoProjection (W:=W) P) ×
      LinearMap.range (mixedTwoProjection (W:=W) P) × LinearMap.range (horizTwoProjection (W:=W) P))),
      t.1.val+t.2.1.val+t.2.2.val = a := by
  let e : Two ≃ₗ[ℝ] _ := nativeTwoFormThreeWayEquiv P hp
  refine ⟨e a,e.symm_apply_apply a,?_⟩
  intro x hx
  exact e.symm.injective (hx.trans (e.symm_apply_apply a).symm)

#print axioms vertTwoProjection_idempotent
#print axioms horizTwoProjection_idempotent
#print axioms vertTwoProjection_horiz_zero
#print axioms horizTwoProjection_vert_zero
#print axioms vertTwoProjection_mixed_zero
#print axioms horizTwoProjection_mixed_zero
#print axioms mixedTwoProjection_eq_self_iff
#print axioms mixedTwoProjection_vert_zero
#print axioms mixedTwoProjection_horiz_zero
#print axioms mixedTwoProjection_idempotent
#print axioms nativeTwoFormThreeWay_sum_unique
end CannasHarness.Smooth.Ch25NativeDirectSum
