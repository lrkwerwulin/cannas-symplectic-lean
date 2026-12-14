import CannasHarness.Chapter30ActualFixedOrbitTensorRightLift
import CannasHarness.Chapter30ActualMarkedHamiltonianRadicalAlgebra

/-! Pointwise two-tensor descent on a literal native orbit quotient.
Independence is proved on both actual representatives and lifts,
using the actual differential of translation and its radical. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology
open scoped ContDiff Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Apply a true continuous tangent map to both entries, preserving their order. -/
theorem book_actual_two_tensor_comp_pair (β : E [⋀^Fin 2]→L[ℝ] ℝ)
    (L : H →L[ℝ] E) (v w : H) :
    β.compContinuousLinearMap L ![v,w] = β ![L v,L w] := by
  apply congrArg β
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

private theorem pair_flip (β : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    β ![v,u] = -β ![u,v] := by
  have h : (![v,u] : Fin 2 → E) = ![u,v] ∘ Equiv.swap 0 1 := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change u = (![u,v] : Fin 2 → E) (Equiv.swap 0 1 1)
      rw [Equiv.swap_apply_right]
      rfl
  rw [h]
  exact β.toAlternatingMap.map_swap ![u,v] (by decide : (0:Fin 2) ≠ 1)

private theorem pair_sub_left (β : E [⋀^Fin 2]→L[ℝ] ℝ) (u v w : E) :
    β ![u-v,w] = β ![u,w] - β ![v,w] := by
  have hsub := congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ => A ![w]) ((β.curryLeft (n:=1)).map_sub u v)
  change β ![u-v,w] = β ![u,w] - β ![v,w] at hsub
  exact hsub

private theorem pair_eq_of_radical_differences (β : E [⋀^Fin 2]→L[ℝ] ℝ)
    {u v u' v' : E} (hu : ∀ w, β ![u-u',w] = 0) (hv : ∀ w, β ![v-v',w] = 0) :
    β ![u,v] = β ![u',v'] := by
  have hh := hu v
  have hk := hv u'
  rw [pair_sub_left,sub_eq_zero] at hh hk
  exact hh.trans ((pair_flip β v u').trans ((congrArg Neg.neg hk).trans (pair_flip β v' u').symm))

variable {G X : Type*} [Group G] [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "Dp" => (mfderiv IX IQ p)
variable (A : BookFixedOrbitProjection (E:=E) (F:=H) G (X:=X)) (β : BookNativeTwoForm E X)

/-- The output tensor is constructed by actual smooth-section right
lifts chosen separately at each orbit class. There is no field
regularity implied by that choice or by this definition. -/
def bookActualFixedOrbitReducedTwoTensor : BookNativeTwoForm H Q := fun b =>
  let L := bookActualFixedOrbitChosenTangentLift A b
  (β L.point).compContinuousLinearMap L.lift

include A in
/-- All actual lifted pairs, at any representative of the same
class, give the same value. The translated lifts differ from
the given tangent vectors by the exact radical of this tensor. -/
theorem book_actual_fixed_orbit_pair_transport
    (hT : ∀ g : G, ContMDiff IX IX ∞ (fun x : X => g • x))
    (hInv : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : X => g • x) β = β)
    (hRad : ∀ (x : X) (u : E), (∀ w : E, β x ![u,w] = 0) ↔ Dp x u = 0)
    {b : Q} (L : BookActualOrbitTangentLift (E:=E) (H:=H) G b)
    (y : X) (hy : p y = b) (v w : E) :
    β y ![v,w] = β L.point ![L.lift (Dp y v),L.lift (Dp y w)] := by
  obtain ⟨g,hg⟩ := (book_band_orbit_class_eq_iff G y L.point).mp (hy.trans L.class_eq.symm)
  let J : E →L[ℝ] E := mfderiv IX IX (fun z : X => g • z) L.point
  have hD : (Dp y).comp J = Dp L.point := by
    rw [← hg]
    exact book_actual_fixed_orbit_projection_translation_jet A g (hT g) L.point
  have hLift (a : E) : Dp y (a-J (L.lift (Dp y a))) = 0 := by
    have hD' := DFunLike.congr_fun hD (L.lift (Dp y a))
    change Dp y (J (L.lift (Dp y a))) = Dp L.point (L.lift (Dp y a)) at hD'
    rw [map_sub,hD',L.right_apply,sub_self]
  have hB (s t : E) : β y ![J s,J t] = β L.point ![s,t] := by
    have ht := congrArg (fun Z : BookNativeTwoForm E X => Z L.point ![s,t]) (hInv g)
    change (β (g • L.point)).compContinuousLinearMap J ![s,t] = β L.point ![s,t] at ht
    rw [book_actual_two_tensor_comp_pair,hg] at ht
    exact ht
  let a : E := J (L.lift (Dp y v))
  let d : E := J (L.lift (Dp y w))
  have hv : ∀ z : E, β y ![v-a,z] = 0 := (hRad y (v-a)).mpr (hLift v)
  have hw : ∀ z : E, β y ![w-d,z] = 0 := (hRad y (w-d)).mpr (hLift w)
  exact (pair_eq_of_radical_differences (β y) hv hw).trans (hB (L.lift (Dp y v)) (L.lift (Dp y w)))

/-- The actual tensor pulls back to the given tensor on the entire
literal fixed level, with no sign change. -/
theorem book_actual_fixed_orbit_reduced_two_pullback
    (hT : ∀ g : G, ContMDiff IX IX ∞ (fun x : X => g • x))
    (hInv : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : X => g • x) β = β)
    (hRad : ∀ (x : X) (u : E), (∀ w : E, β x ![u,w] = 0) ↔ Dp x u = 0) :
    bookNativeTwoPullback (E:=E) (F:=H) p (bookActualFixedOrbitReducedTwoTensor A β) = β := by
  funext x
  ext u
  have hu : (![u 0,u 1] : Fin 2 → E) = u := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have h : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  rw [← hu]
  let L := bookActualFixedOrbitChosenTangentLift A (p x)
  let D : E →L[ℝ] H := Dp x
  change (((β L.point).compContinuousLinearMap L.lift).compContinuousLinearMap
    D) ![u 0,u 1] = β x ![u 0,u 1]
  rw [book_actual_two_tensor_comp_pair,book_actual_two_tensor_comp_pair]
  exact (book_actual_fixed_orbit_pair_transport A β hT hInv hRad L x rfl (u 0) (u 1)).symm

/-- Any pointwise tensor with this pullback is the actual constructed
one, on precisely the same quotient atlas. -/
theorem book_actual_fixed_orbit_reduced_two_unique
    (hT : ∀ g : G, ContMDiff IX IX ∞ (fun x : X => g • x))
    (hInv : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : X => g • x) β = β)
    (hRad : ∀ (x : X) (u : E), (∀ w : E, β x ![u,w] = 0) ↔ Dp x u = 0)
    (γ : BookNativeTwoForm H Q)
    (hγ : bookNativeTwoPullback (E:=E) (F:=H) p γ = β) :
    γ = bookActualFixedOrbitReducedTwoTensor A β :=
  book_actual_fixed_orbit_two_pullback_injective A
    (hγ.trans (book_actual_fixed_orbit_reduced_two_pullback A β hT hInv hRad).symm)

/-- Genuine pointwise nondegeneracy from the exact radical equality
and a chosen right lift; unlike a smooth symplectic form no field
smoothness or closedness occurs in the assertion. -/
theorem book_actual_fixed_orbit_reduced_two_nondegenerate
    (hT : ∀ g : G, ContMDiff IX IX ∞ (fun x : X => g • x))
    (hInv : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : X => g • x) β = β)
    (hRad : ∀ (x : X) (u : E), (∀ w : E, β x ![u,w] = 0) ↔ Dp x u = 0)
    (b : Q) (v : H) (hv : ∀ w : H, bookActualFixedOrbitReducedTwoTensor A β b ![v,w] = 0) :
    v = 0 := by
  let L := bookActualFixedOrbitChosenTangentLift A b
  let D : E →L[ℝ] H := Dp L.point
  have hβ : ∀ w : E, β L.point ![L.lift v,w] = 0 := by
    intro w
    have h := congrArg (fun Z : BookNativeTwoForm E X => Z L.point ![L.lift v,w])
      (book_actual_fixed_orbit_reduced_two_pullback A β hT hInv hRad)
    change (bookActualFixedOrbitReducedTwoTensor A β (p L.point)).compContinuousLinearMap
      D ![L.lift v,w] = β L.point ![L.lift v,w] at h
    rw [book_actual_two_tensor_comp_pair] at h
    change bookActualFixedOrbitReducedTwoTensor A β (p L.point) ![Dp L.point (L.lift v),Dp L.point w] = _ at h
    rw [L.right_apply,L.class_eq,hv] at h
    exact h.symm
  exact (L.right_apply v).symm.trans ((hRad _ _).mp hβ)

/-- Any pair of genuine right lifts at any actual representative
can be used to evaluate the constructed tensor, with exactly the
original ordering. -/
theorem book_actual_fixed_orbit_reduced_pair_of_lift
    (hT : ∀ g : G, ContMDiff IX IX ∞ (fun x : X => g • x))
    (hInv : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : X => g • x) β = β)
    (hRad : ∀ (x : X) (u : E), (∀ w : E, β x ![u,w] = 0) ↔ Dp x u = 0)
    {b : Q} (L : BookActualOrbitTangentLift (E:=E) (H:=H) G b) (v w : H) :
    bookActualFixedOrbitReducedTwoTensor A β b ![v,w] =
    β L.point ![L.lift v,L.lift w] := by
  let D : E →L[ℝ] H := Dp L.point
  have h := congrArg (fun Z : BookNativeTwoForm E X => Z L.point ![L.lift v,L.lift w])
    (book_actual_fixed_orbit_reduced_two_pullback A β hT hInv hRad)
  change (bookActualFixedOrbitReducedTwoTensor A β (p L.point)).compContinuousLinearMap
    D ![L.lift v,L.lift w] = β L.point ![L.lift v,L.lift w] at h
  rw [book_actual_two_tensor_comp_pair] at h
  change bookActualFixedOrbitReducedTwoTensor A β (p L.point)
    ![Dp L.point (L.lift v),Dp L.point (L.lift w)] = _ at h
  simpa only [L.right_apply,L.class_eq] using h

end Cannas.ActualBookNearbyFree
