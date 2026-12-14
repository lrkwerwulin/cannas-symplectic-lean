import CannasHarness.Chapter11HoferNativeActualCompactOffDiagonalPairLocus

/-! Actual unordered colliding parameters and their image values.
Pairwise transversality is not used as a substitute for the
at-most-two-preimages profile. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
variable {X Y : Type*} {K : Set X} {f : X→Y}

abbrev NativeHoferOrderedDistinctCollision (K : Set X) (f : X→Y) :=
  ↥(nativeHoferOffDiagonalEqualPairs K f)

def nativeHoferActualDoubleValues (K : Set X) (f : X→Y) : Set Y :=
  {w|∃ x∈K,∃ y∈K,x≠y ∧ f x=w ∧ f y=w}

def nativeHoferPreimageMultiplicityAtMostTwo (K : Set X) (f : X→Y) : Prop :=
  ∀ x∈K,∀ y∈K,∀ z∈K,x≠y→f x=f y→f x=f z→z=x ∨ z=y

def nativeHoferSwapActualOrderedPair (p : NativeHoferOrderedDistinctCollision K f) :
    NativeHoferOrderedDistinctCollision K f :=
  ⟨(p.val.2,p.val.1),p.prop.2.1,p.prop.1,p.prop.2.2.1.symm,p.prop.2.2.2.symm⟩

theorem native_hofer_actual_ordered_pair_swap_involutive :
    Involutive (nativeHoferSwapActualOrderedPair (K:=K) (f:=f)) := by
  intro p
  apply Subtype.ext
  exact Prod.eta _

theorem native_hofer_actual_ordered_pair_swap_ne_self
    (p : NativeHoferOrderedDistinctCollision K f) : nativeHoferSwapActualOrderedPair p≠p := by
  intro h
  exact p.prop.2.2.1 (congrArg (fun q : NativeHoferOrderedDistinctCollision K f=>q.val.1) h).symm

def nativeHoferActualPairSwapSetoid (K : Set X) (f : X→Y) :
    Setoid (NativeHoferOrderedDistinctCollision K f) where
  r p q := p=q ∨ nativeHoferSwapActualOrderedPair p=q
  iseqv := {
    refl := fun p=>Or.inl rfl
    symm := by
      intro p q hpq
      rcases hpq with hpq|hpq
      · exact Or.inl hpq.symm
      · exact Or.inr (hpq ▸ native_hofer_actual_ordered_pair_swap_involutive (K:=K) (f:=f) p)
    trans := by
      intro p q z hpq hqz
      rcases hpq with rfl|hpq
      · exact hqz
      · rcases hqz with rfl|hqz
        · exact Or.inr hpq
        · exact Or.inl ((native_hofer_actual_ordered_pair_swap_involutive (K:=K) (f:=f) p).symm.trans
            ((congrArg nativeHoferSwapActualOrderedPair hpq).trans hqz)) }

abbrev NativeHoferUnorderedActualPair (K : Set X) (f : X→Y) :=
  Quotient (nativeHoferActualPairSwapSetoid K f)

def nativeHoferActualUnorderedClass (p : NativeHoferOrderedDistinctCollision K f) :
    NativeHoferUnorderedActualPair K f := Quotient.mk _ p

theorem native_hofer_actual_unordered_classes_eq_iff
    (p q : NativeHoferOrderedDistinctCollision K f) :
    nativeHoferActualUnorderedClass p=nativeHoferActualUnorderedClass q ↔
      p=q ∨ nativeHoferSwapActualOrderedPair p=q :=
  ⟨Quotient.exact,@Quotient.sound _ (nativeHoferActualPairSwapSetoid K f) p q⟩

def nativeHoferUnorderedActualPairValue :
    NativeHoferUnorderedActualPair K f → nativeHoferActualDoubleValues K f :=
  Quotient.lift
    (fun p=>⟨f p.val.1,p.val.1,p.prop.1,p.val.2,p.prop.2.1,p.prop.2.2.1,rfl,p.prop.2.2.2.symm⟩)
    (by
      intro p q h
      rcases h with rfl|h
      · rfl
      · cases h
        exact Subtype.ext p.prop.2.2.2)

theorem native_hofer_unordered_actual_pair_class_value (p : NativeHoferOrderedDistinctCollision K f) :
    (nativeHoferUnorderedActualPairValue (nativeHoferActualUnorderedClass p)).val=f p.val.1 := rfl

theorem native_hofer_multiplicity_two_gives_exact_actual_fiber
    (hTwo : nativeHoferPreimageMultiplicityAtMostTwo K f)
    (w : nativeHoferActualDoubleValues K f) :
    ∃ x∈K,∃ y∈K,x≠y ∧ K∩f ⁻¹' {w.val}={x,y} := by
  obtain ⟨x,hx,y,hy,hxy,hxw,hyw⟩ := w.prop
  refine ⟨x,hx,y,hy,hxy,?_⟩
  ext z
  constructor
  · rintro ⟨hz,hzw⟩
    have ez : f z=w.val := mem_singleton_iff.mp hzw
    exact Set.mem_insert_iff.mpr ((hTwo x hx y hy z hz hxy (hxw.trans hyw.symm)
      (hxw.trans ez.symm)).imp id Set.mem_singleton_iff.mpr)
  · intro hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact ⟨hx,mem_singleton_iff.mpr hxw⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨hy,mem_singleton_iff.mpr hyw⟩

theorem native_hofer_unordered_actual_pair_value_bijective
    (hTwo : nativeHoferPreimageMultiplicityAtMostTwo K f) :
    Bijective (nativeHoferUnorderedActualPairValue (K:=K) (f:=f)) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro p q he
    change nativeHoferUnorderedActualPairValue (nativeHoferActualUnorderedClass p)=
      nativeHoferUnorderedActualPairValue (nativeHoferActualUnorderedClass q) at he
    have hev : f p.val.1=f q.val.1 := congrArg Subtype.val he
    have hev' := hev.trans q.prop.2.2.2
    have h₁ := hTwo p.val.1 p.prop.1 p.val.2 p.prop.2.1 q.val.1 q.prop.1
      p.prop.2.2.1 p.prop.2.2.2 hev
    have h₂ := hTwo p.val.1 p.prop.1 p.val.2 p.prop.2.1 q.val.2 q.prop.2.1
      p.prop.2.2.1 p.prop.2.2.2 hev'
    apply (native_hofer_actual_unordered_classes_eq_iff p q).mpr
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · exact False.elim (q.prop.2.2.1 (h₁.trans h₂.symm))
    · exact Or.inl (Subtype.ext (Prod.ext h₁.symm h₂.symm))
    · exact Or.inr (Subtype.ext (Prod.ext h₁.symm h₂.symm))
    · exact False.elim (q.prop.2.2.1 (h₁.trans h₂.symm))
  · intro w
    obtain ⟨x,hx,y,hy,hxy,hxw,hyw⟩ := w.prop
    let p : NativeHoferOrderedDistinctCollision K f := ⟨(x,y),hx,hy,hxy,hxw.trans hyw.symm⟩
    exact ⟨nativeHoferActualUnorderedClass p,Subtype.ext hxw⟩

def nativeHoferUnorderedActualPairEquiv
    (hTwo : nativeHoferPreimageMultiplicityAtMostTwo K f) :
    NativeHoferUnorderedActualPair K f ≃ nativeHoferActualDoubleValues K f :=
  Equiv.ofBijective nativeHoferUnorderedActualPairValue (native_hofer_unordered_actual_pair_value_bijective hTwo)

theorem native_hofer_actual_unordered_equiv_class_value
    (hTwo : nativeHoferPreimageMultiplicityAtMostTwo K f) (p : NativeHoferOrderedDistinctCollision K f) :
    (nativeHoferUnorderedActualPairEquiv hTwo (nativeHoferActualUnorderedClass p)).val=f p.val.1 := rfl

#print axioms native_hofer_actual_unordered_classes_eq_iff
#print axioms native_hofer_actual_ordered_pair_swap_ne_self
#print axioms native_hofer_multiplicity_two_gives_exact_actual_fiber
#print axioms native_hofer_unordered_actual_pair_value_bijective
#print axioms native_hofer_actual_unordered_equiv_class_value
end CannasHarness.Smooth.Ch11HoferNativeIntersection
