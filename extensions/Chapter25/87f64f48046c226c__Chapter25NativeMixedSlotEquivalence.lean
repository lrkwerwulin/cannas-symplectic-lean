import CannasHarness.Chapter25NativeTwoFormThreeWayNaturality
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! The actual mixed alternating two-forms are precisely the actual
continuous bilinear maps on the vertical and horizontal tangent ranges.
The inverse extends a bilinear map by the literal signed cross formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Function ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch25NativeDirectSum

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "One" => E [⋀^Fin 1]→L[ℝ] W
local notation "Two" => E [⋀^Fin 2]→L[ℝ] W
local notation "End" => E →L[ℝ] E

def nativeVertical (P : End) : Submodule ℝ E := LinearMap.range P.toLinearMap
def nativeHorizontal (P : End) : Submodule ℝ E := nativeVertical (horizontalComplement P)
def nativeVertArg (P : End) : E →L[ℝ] nativeVertical P :=
  P.codRestrict _ (fun x => ⟨x,rfl⟩)
def nativeHorizArg (P : End) : E →L[ℝ] nativeHorizontal P :=
  nativeVertArg (horizontalComplement P)

private def ordinaryPair (a : Two) : E →L[ℝ] E →L[ℝ] W :=
  ((ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=W) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    a.curryLeft

def nativePairTuple (u v : E) : Fin 2 → E := Fin.cons u (fun _ => v)

private theorem ordinaryPair_apply (a : Two) (u v : E) :
    ordinaryPair a u v = a (nativePairTuple u v) := by
  change a (Matrix.vecCons u (fun _ : Fin 1 => v)) = a (nativePairTuple u v)
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem nativePairTuple_eta (v : Fin 2 → E) :
    nativePairTuple (v 0) (v 1) = v := by
  funext i
  fin_cases i <;> rfl

private theorem nativeTwo_ext_pair {a b : Two} (h : ∀ u v, ordinaryPair a u v = ordinaryPair b u v) :
    a = b := by
  apply ContinuousAlternatingMap.ext
  intro v
  simpa only [ordinaryPair_apply,nativePairTuple_eta] using h (v 0) (v 1)

private theorem ordinaryPair_swap (a : Two) (u v : E) :
    ordinaryPair a v u = - ordinaryPair a u v := by
  have he : nativePairTuple u v ∘ Equiv.swap (0 : Fin 2) 1 = nativePairTuple v u := by
    funext i
    fin_cases i <;> simp [nativePairTuple]
  have h := a.toAlternatingMap.map_swap (v := nativePairTuple u v) Fin.zero_ne_one
  rw [he] at h
  rw [ordinaryPair_apply,ordinaryPair_apply]
  exact h

def nativeMixedSlotRestrict (P : End) (a : Two) :
    nativeVertical P →L[ℝ] nativeHorizontal P →L[ℝ] W :=
  (ordinaryPair a).bilinearComp (nativeVertical P).subtypeL (nativeHorizontal P).subtypeL

def nativeMixedSlotExtend (P : End)
    (b : nativeVertical P →L[ℝ] nativeHorizontal P →L[ℝ] W) : Two :=
  alternatizeUncurryFin
    ((ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=W) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (b.bilinearComp (nativeVertArg P) (nativeHorizArg P)))

theorem nativeMixedSlotExtend_eval (P : End)
    (b : nativeVertical P →L[ℝ] nativeHorizontal P →L[ℝ] W) (v : Fin 2 → E) :
    nativeMixedSlotExtend P b v =
      b (nativeVertArg P (v 0)) (nativeHorizArg P (v 1)) -
      b (nativeVertArg P (v 1)) (nativeHorizArg P (v 0)) := by
  let f : E →L[ℝ] One :=
    (ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=W) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (b.bilinearComp (nativeVertArg P) (nativeHorizArg P))
  change alternatizeUncurryFin f v = _
  have h₀ : f (v 0) ((0 : Fin 2).removeNth v) =
      b (nativeVertArg P (v 0)) (nativeHorizArg P (v 1)) := by
    change b (nativeVertArg P (v 0))
      (nativeHorizArg P (v ((0 : Fin 2).succAbove (0 : Fin 1)))) = _
    rw [Fin.succAbove_zero,Fin.succ_zero_eq_one]
  have h₁ : f (v 1) ((1 : Fin 2).removeNth v) =
      b (nativeVertArg P (v 1)) (nativeHorizArg P (v 0)) := by
    change b (nativeVertArg P (v 1))
      (nativeHorizArg P (v ((1 : Fin 2).succAbove (0 : Fin 1)))) = _
    rw [Fin.one_succAbove_zero]
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_two,h₀,h₁]
  simp [sub_eq_add_neg]

private theorem nativeProjectorRelations (P : End) (hp : P.comp P = P) :
    (∀ x, P (P x) = P x) ∧ (∀ x, P (horizontalComplement P x) = 0) ∧
    (∀ x, horizontalComplement P (P x) = 0) ∧
    (∀ x, horizontalComplement P (horizontalComplement P x) = horizontalComplement P x) := by
  have v (x : E) : P (P x) = P x := DFunLike.congr_fun hp x
  have vh (x : E) : P (horizontalComplement P x) = 0 := by
    change P (x-P x) = 0
    rw [map_sub,v,sub_self]
  have hv (x : E) : horizontalComplement P (P x) = 0 := by
    change P x-P (P x)=0
    rw [v,sub_self]
  refine ⟨v,vh,hv,fun x => ?_⟩
  change horizontalComplement P x-P (horizontalComplement P x)=horizontalComplement P x
  rw [vh,sub_zero]

private theorem nativeMixedSlotExtend_isMixed (P : End) (hp : P.comp P = P)
    (b : nativeVertical P →L[ℝ] nativeHorizontal P →L[ℝ] W) :
    mixedTwoProjection P (nativeMixedSlotExtend P b) = nativeMixedSlotExtend P b := by
  rw [mixedTwoProjection_geometry P hp]
  constructor
  · intro v hv
    have hz (i : Fin 2) : nativeHorizArg P (v i) = 0 := by
      apply Subtype.ext
      change v i - P (v i) = 0
      rw [hv i,sub_self]
    rw [nativeMixedSlotExtend_eval,hz,hz,_root_.map_zero,_root_.map_zero,sub_self]
  · intro v hh
    have hz (i : Fin 2) : nativeVertArg P (v i) = 0 := by
      apply Subtype.ext
      change P (v i) = 0
      rw [← hh i,(nativeProjectorRelations P hp).2.1]
    rw [nativeMixedSlotExtend_eval,hz,hz,_root_.map_zero,_root_.zero_apply,
      _root_.zero_apply,sub_self]

private theorem nativeMixedSlot_restrict_extend (P : End) (hp : P.comp P = P)
    (b : nativeVertical P →L[ℝ] nativeHorizontal P →L[ℝ] W) :
    nativeMixedSlotRestrict P (nativeMixedSlotExtend P b) = b := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hu : P u.val = u.val := by
    obtain ⟨x,hx⟩ := u.property
    change P x = u.val at hx
    rw [← hx,(nativeProjectorRelations P hp).1]
  have hv : horizontalComplement P v.val = v.val := by
    obtain ⟨x,hx⟩ := v.property
    change horizontalComplement P x = v.val at hx
    rw [← hx,(nativeProjectorRelations P hp).2.2.2]
  change ordinaryPair (nativeMixedSlotExtend P b) u.val v.val = b u v
  rw [ordinaryPair_apply,nativeMixedSlotExtend_eval]
  change b (nativeVertArg P u.val) (nativeHorizArg P v.val) -
    b (nativeVertArg P v.val) (nativeHorizArg P u.val) = b u v
  have eu : nativeVertArg P u.val = u := Subtype.ext hu
  have ev : nativeHorizArg P v.val = v := Subtype.ext hv
  have ez : nativeHorizArg P u.val = 0 := Subtype.ext (sub_eq_zero.mpr hu.symm)
  rw [eu,ev,ez,_root_.map_zero,sub_zero]

private theorem nativeMixedSlot_extend_restrict (P : End) (hp : P.comp P = P) (a : Two)
    (ha : mixedTwoProjection P a = a) :
    nativeMixedSlotExtend P (nativeMixedSlotRestrict P a) = a := by
  obtain ⟨hv,hh⟩ := (mixedTwoProjection_eq_self_iff P hp a).mp ha
  apply nativeTwo_ext_pair
  intro u v
  rw [ordinaryPair_apply,nativeMixedSlotExtend_eval]
  change ordinaryPair a (P u) (horizontalComplement P v) -
    ordinaryPair a (P v) (horizontalComplement P u) = ordinaryPair a u v
  have hvert : ordinaryPair a (P u) (P v) = 0 := by
    have h := congrArg (fun b : Two => b (nativePairTuple u v)) hv
    change a ((fun i => P (nativePairTuple u v i))) = 0 at h
    rw [ordinaryPair_apply]
    refine (congrArg a ?_).trans h
    funext i
    fin_cases i <;> rfl
  have hhoriz : ordinaryPair a (horizontalComplement P u) (horizontalComplement P v) = 0 := by
    have h := congrArg (fun b : Two => b (nativePairTuple u v)) hh
    change a (fun i => horizontalComplement P (nativePairTuple u v i)) = 0 at h
    rw [ordinaryPair_apply]
    refine (congrArg a ?_).trans h
    funext i
    fin_cases i <;> rfl
  have hs (w : E) : P w + horizontalComplement P w = w := by
    change P w + (w-P w) = w
    abel
  have hflip := ordinaryPair_swap a (horizontalComplement P u) (P v)
  have hz := (ordinaryPair a).map_add_add (P u) (horizontalComplement P u)
    (P v) (horizontalComplement P v)
  -- Expand entirely in the genuine continuous bilinear map.
  have hz' :
      ordinaryPair a u v = ordinaryPair a (P u) (P v) +
        (ordinaryPair a (P u) (horizontalComplement P v) +
         ordinaryPair a (horizontalComplement P u) (P v)) +
        ordinaryPair a (horizontalComplement P u) (horizontalComplement P v) := by
    simpa only [hs,ContinuousLinearMap.coe_deriv₂] using hz
  calc
    ordinaryPair a (P u) (horizontalComplement P v) -
        ordinaryPair a (P v) (horizontalComplement P u) =
      ordinaryPair a (P u) (horizontalComplement P v) +
        ordinaryPair a (horizontalComplement P u) (P v) := by rw [hflip,sub_neg_eq_add]
    _ = ordinaryPair a u v := by rw [hz',hvert,hhoriz,zero_add,add_zero]

def nativeMixedSlotEquiv (P : End) (hp : P.comp P = P) :
    LinearMap.range (mixedTwoProjection (W:=W) P) ≃ₗ[ℝ]
      (nativeVertical P →L[ℝ] nativeHorizontal P →L[ℝ] W) where
  toFun a := nativeMixedSlotRestrict P a.val
  invFun b := ⟨nativeMixedSlotExtend P b,
    ⟨nativeMixedSlotExtend P b,nativeMixedSlotExtend_isMixed P hp b⟩⟩
  left_inv a := by
    apply Subtype.ext
    apply nativeMixedSlot_extend_restrict P hp
    obtain ⟨q,hq⟩ := a.property
    rw [← hq,mixedTwoProjection_idempotent P hp]
  right_inv b := nativeMixedSlot_restrict_extend P hp b
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change ordinaryPair (a.val+b.val) u.val v.val =
      ordinaryPair a.val u.val v.val + ordinaryPair b.val u.val v.val
    simp only [ordinaryPair_apply,ContinuousAlternatingMap.add_apply]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change ordinaryPair (c • a.val) u.val v.val = c • ordinaryPair a.val u.val v.val
    simp only [ordinaryPair_apply,ContinuousAlternatingMap.smul_apply]

theorem nativeMixedSlotEquiv_literal (P : End) (hp : P.comp P = P)
    (a : LinearMap.range (mixedTwoProjection (W:=W) P))
    (b : nativeVertical P →L[ℝ] nativeHorizontal P →L[ℝ] W)
    (u : nativeVertical P) (v : nativeHorizontal P) (t : Fin 2 → E) :
    nativeMixedSlotEquiv P hp a u v = a.val (nativePairTuple u.val v.val) ∧
    ((nativeMixedSlotEquiv P hp).symm b).val t =
      b (nativeVertArg P (t 0)) (nativeHorizArg P (t 1)) -
      b (nativeVertArg P (t 1)) (nativeHorizArg P (t 0)) :=
  ⟨ordinaryPair_apply a.val u.val v.val,nativeMixedSlotExtend_eval P b t⟩

#print axioms nativeMixedSlotExtend_eval
#print axioms nativeMixedSlotEquiv_literal
end CannasHarness.Smooth.Ch25NativeDirectSum
