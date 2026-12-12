import CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualMarkedTorusFactorProjections
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
variable {n : ℕ} {I J : Type}
variable (H : Subgroup (Fin n→Circle)) (F : ((I⊕J)→Circle)≃*(Fin n→Circle))
variable (hF : range (fun z : I→Circle=>F (stockLeftCirclePart z))=(H : Set (Fin n→Circle)))

/-- True first factor as an element of the original subgroup H. -/
def stockLeftFactor (z : Fin n→Circle) : H := ⟨
  F (stockLeftCirclePart fun i=>F.symm z (Sum.inl i)),by
    change F (stockLeftCirclePart fun i=>F.symm z (Sum.inl i))∈(H : Set (Fin n→Circle))
    rw [←hF]
    exact mem_range_self _⟩

/-- Literal complementary torus coordinates from the true inverse. -/
def stockRightFactor (z : Fin n→Circle) : J→Circle :=
  fun j=>F.symm z (Sum.inr j)

/-- The complementary inclusion keeps the exact prescribed marking. -/
def stockRightInclude (w : J→Circle) : Fin n→Circle := F (stockRightCirclePart w)

theorem stockLeftCirclePart_mul (z w : I→Circle) :
    stockLeftCirclePart (J:=J) (z*w)=stockLeftCirclePart z*stockLeftCirclePart w := by
  funext k
  cases k <;> simp [stockLeftCirclePart,Pi.mul_apply]

theorem stockRightFactor_mul (a b : Fin n→Circle) :
    stockRightFactor F (a*b)=stockRightFactor F a*stockRightFactor F b := by
  funext j
  change F.symm (a*b) (Sum.inr j)=_
  rw [map_mul]
  rfl

theorem stockLeftFactor_mul (a b : Fin n→Circle) :
    stockLeftFactor H F hF (a*b)=stockLeftFactor H F hF a*stockLeftFactor H F hF b := by
  apply Subtype.ext
  change F (stockLeftCirclePart (fun i=>F.symm (a*b) (Sum.inl i)))=
    F (stockLeftCirclePart (fun i=>F.symm a (Sum.inl i))) *
    F (stockLeftCirclePart (fun i=>F.symm b (Sum.inl i)))
  rw [←map_mul,←stockLeftCirclePart_mul]
  congr 2
  funext i
  rw [map_mul]
  rfl

include hF in
theorem stockRightFactor_subgroup (h : H) :
    stockRightFactor F (h : Fin n→Circle)=1 := by
  have hh : (h : Fin n→Circle)∈range (fun z : I→Circle=>F (stockLeftCirclePart z)) := by
    rw [hF]
    exact h.property
  obtain ⟨w,hw⟩ := hh
  change (fun j=>F.symm (h : Fin n→Circle) (Sum.inr j))=1
  have hw' : F (stockLeftCirclePart w)=(h:Fin n→Circle) := hw
  rw [←hw',F.symm_apply_apply]
  rfl

theorem stockLeftFactor_subgroup (h : H) :
    stockLeftFactor H F hF (h : Fin n→Circle)=h := by
  have hh : (h : Fin n→Circle)∈range (fun z : I→Circle=>F (stockLeftCirclePart z)) := by
    rw [hF]
    exact h.property
  obtain ⟨w,hw⟩ := hh
  have hw' : F (stockLeftCirclePart w)=(h:Fin n→Circle) := hw
  apply Subtype.ext
  change F (stockLeftCirclePart (fun i=>F.symm (h : Fin n→Circle) (Sum.inl i)))=(h:Fin n→Circle)
  nth_rw 1 [←hw']
  rw [F.symm_apply_apply]
  exact hw'

theorem stockRightFactor_rightInclude (w : J→Circle) :
    stockRightFactor F (stockRightInclude F w)=w := by
  unfold stockRightFactor stockRightInclude
  rw [F.symm_apply_apply]
  rfl

theorem stockLeftFactor_rightInclude (w : J→Circle) :
    stockLeftFactor H F hF (stockRightInclude F w)=1 := by
  apply Subtype.ext
  change F (stockLeftCirclePart (fun i=>F.symm (F (stockRightCirclePart w)) (Sum.inl i)))=1
  rw [F.symm_apply_apply]
  rw [←F.map_one]
  exact congrArg F (show stockLeftCirclePart
      (fun i=>stockRightCirclePart w (Sum.inl i))=(1:(I⊕J)→Circle) by
    funext k
    cases k <;> rfl)

theorem stockRightInclude_mul_leftFactor (z : Fin n→Circle) :
    stockRightInclude F (stockRightFactor F z)*(stockLeftFactor H F hF z : Fin n→Circle)=z := by
  change F (stockRightCirclePart (stockRightFactor F z)) *
    F (stockLeftCirclePart (fun i=>F.symm z (Sum.inl i)))=z
  rw [mul_comm,←map_mul,stockLeft_mul_right_parts]
  have h : Sum.elim (fun i=>F.symm z (Sum.inl i)) (stockRightFactor F z)=F.symm z := by
    funext k
    cases k <;> rfl
  rw [h,F.apply_symm_apply]

variable (E : ((I⊕J)→Circle)≃ₜ(Fin n→Circle)) (hE : ∀ z,E z=F z)

include hE

theorem stockMarkedFactor_backward_continuous : Continuous F.symm := by
  have h : (⇑F.symm : (Fin n→Circle)→(I⊕J)→Circle)=⇑E.symm := by
    funext z
    apply F.injective
    rw [F.apply_symm_apply,←hE,E.apply_symm_apply]
  rw [h]
  exact E.symm.continuous

theorem stockMarkedFactor_forward_continuous : Continuous F := by
  have h : (⇑F : ((I⊕J)→Circle)→(Fin n→Circle))=⇑E := funext fun z=>(hE z).symm
  rw [h]
  exact E.continuous

theorem stockRightFactor_continuous : Continuous (stockRightFactor F) :=
  continuous_pi (fun j=>(continuous_apply (Sum.inr j)).comp
    (stockMarkedFactor_backward_continuous F E hE))

theorem stockLeftFactor_continuous : Continuous (stockLeftFactor H F hF) := by
  have hon : Continuous (stockLeftCirclePart (J:=J) : (I→Circle)→(I⊕J)→Circle) := by
    apply continuous_pi
    intro k
    cases k
    · exact continuous_apply _
    · exact continuous_const
  exact ((stockMarkedFactor_forward_continuous F E hE).comp (hon.comp (continuous_pi
    fun i=>(continuous_apply (Sum.inl i)).comp (stockMarkedFactor_backward_continuous F E hE)))).subtype_mk _

theorem stockRightInclude_continuous : Continuous (stockRightInclude F) := by
  apply (stockMarkedFactor_forward_continuous F E hE).comp
  apply continuous_pi
  intro k
  cases k
  · exact continuous_const
  · exact continuous_apply _

end CannasHarness.Chapter28ActualMarkedTorusFactorProjections
