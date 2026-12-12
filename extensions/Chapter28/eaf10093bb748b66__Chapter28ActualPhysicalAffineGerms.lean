import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Quot

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
open Set Function
namespace CannasHarness.Chapter28ActualPhysicalAffineGerms

variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A genuine physical scalar affine function, written with its
value at the distinguished physical point and its actual linear covector. -/
def actualPhysicalAffineEval (q:V) (j:ℝ × (V→L[ℝ]ℝ)) (v:V) : ℝ :=
  j.1+j.2 (v-q)

theorem actualPhysicalAffineEval_add (q:V) (a b:ℝ × (V→L[ℝ]ℝ)) (v:V) :
    actualPhysicalAffineEval q (a+b) v=actualPhysicalAffineEval q a v+actualPhysicalAffineEval q b v := by
  simp only [actualPhysicalAffineEval,Prod.fst_add,Prod.snd_add,add_apply,add_assoc,add_left_comm,add_comm]

theorem actualPhysicalAffineEval_neg (q:V) (a:ℝ × (V→L[ℝ]ℝ)) (v:V) :
    actualPhysicalAffineEval q (-a) v= -actualPhysicalAffineEval q a v := by
  simp [actualPhysicalAffineEval,add_comm]

theorem actualPhysicalAffineEval_hasFDerivAt (q:V) (a:ℝ × (V→L[ℝ]ℝ)) (v:V) :
    HasFDerivAt (actualPhysicalAffineEval q a) a.2 v := by
  change HasFDerivAt (fun x↦a.1+a.2 (x-q)) a.2 v
  simpa only [ContinuousLinearMap.comp_id,Function.comp_apply,id_eq] using
    (a.2.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const q)).const_add a.1

/-- The physical coefficients are unique even at the corner
boundary, provided that the same convex comparison set has
ambient interior and contains its physical reference point. -/
theorem actualPhysicalAffineEval_eqOn_injective (q:V) (Q:Set V) (hQ:Convex ℝ Q)
    (hInt:(interior Q).Nonempty) (hq:q∈Q) (a b:ℝ × (V→L[ℝ]ℝ))
    (h:EqOn (actualPhysicalAffineEval q a) (actualPhysicalAffineEval q b) Q) : a=b := by
  have hd := uniqueDiffOn_convex hQ hInt q hq
  have h₀ := (actualPhysicalAffineEval_hasFDerivAt q a q).hasFDerivWithinAt.fderivWithin hd
  have h₁ := (actualPhysicalAffineEval_hasFDerivAt q b q).hasFDerivWithinAt.fderivWithin hd
  have h₂ : fderivWithin ℝ (actualPhysicalAffineEval q a) Q q=fderivWithin ℝ (actualPhysicalAffineEval q b) Q q :=
    fderivWithin_congr h (h hq)
  exact Prod.ext (by simpa [actualPhysicalAffineEval] using h hq) (h₀.symm.trans (h₂.trans h₁))

/-- Agreement near a point of the **relative** physical domain,
up to an actual scalar affine function on the ambient dual.
No differentiability of arbitrary representatives is postulated. -/
def ActualPhysicalAffineGermEq (Y:Set V) (q:V) (f g:V→ℝ) : Prop :=
  ∃a:ℝ × (V→L[ℝ]ℝ),∃O:Set V,IsOpen O ∧ q∈O ∧
    EqOn (fun v↦f v-g v) (actualPhysicalAffineEval q a) (O∩Y)

theorem actualPhysicalAffineGermEq_refl (Y:Set V) (q:V) (f:V→ℝ) :
    ActualPhysicalAffineGermEq Y q f f := by
  refine ⟨0,univ,isOpen_univ,mem_univ q,?_⟩
  intro x _
  simp [actualPhysicalAffineEval]

theorem ActualPhysicalAffineGermEq.symm {Y:Set V} {q:V} {f g:V→ℝ}
    (h:ActualPhysicalAffineGermEq Y q f g) : ActualPhysicalAffineGermEq Y q g f := by
  obtain ⟨a,O,ho,hq,he⟩ := h
  refine ⟨-a,O,ho,hq,?_⟩
  intro x hx
  change g x-f x=actualPhysicalAffineEval q (-a) x
  rw [actualPhysicalAffineEval_neg,←he hx]
  exact (neg_sub (f x) (g x)).symm

theorem ActualPhysicalAffineGermEq.trans {Y:Set V} {q:V} {f g h:V→ℝ}
    (h₀:ActualPhysicalAffineGermEq Y q f g) (h₁:ActualPhysicalAffineGermEq Y q g h) :
    ActualPhysicalAffineGermEq Y q f h := by
  obtain ⟨a,O,ho,hq,he⟩ := h₀
  obtain ⟨b,P,hp,hq',hf⟩ := h₁
  refine ⟨a+b,O∩P,ho.inter hp,⟨hq,hq'⟩,?_⟩
  intro x hx
  change f x-h x=actualPhysicalAffineEval q (a+b) x
  rw [actualPhysicalAffineEval_add,←he ⟨hx.1.1,hx.2⟩,←hf ⟨hx.1.2,hx.2⟩]
  exact (sub_add_sub_cancel (f x) (g x) (h x)).symm

theorem ActualPhysicalAffineGermEq.restrict {Y Z:Set V} {q:V} {f g:V→ℝ}
    (h:ActualPhysicalAffineGermEq Y q f g) (hZY:Z⊆Y) : ActualPhysicalAffineGermEq Z q f g := by
  obtain ⟨a,O,ho,hq,he⟩ := h
  exact ⟨a,O,ho,hq,fun _ hx↦he ⟨hx.1,hZY hx.2⟩⟩

def actualPhysicalAffineGermSetoid (Y:Set V) (q:V) : Setoid (V→ℝ) where
  r := ActualPhysicalAffineGermEq Y q
  iseqv := ⟨actualPhysicalAffineGermEq_refl Y q,ActualPhysicalAffineGermEq.symm,ActualPhysicalAffineGermEq.trans⟩

abbrev ActualPhysicalAffineGerm (Y:Set V) (q:V) :=
  Quotient (actualPhysicalAffineGermSetoid Y q)

def actualPhysicalAffineGermClass (Y:Set V) (q:V) (f:V→ℝ) : ActualPhysicalAffineGerm Y q :=
  Quotient.mk (actualPhysicalAffineGermSetoid Y q) f

theorem actualPhysicalAffineGermClass_eq_iff (Y:Set V) (q:V) (f g:V→ℝ) :
    actualPhysicalAffineGermClass Y q f=actualPhysicalAffineGermClass Y q g ↔
      ActualPhysicalAffineGermEq Y q f g :=
  ⟨Quotient.exact,@Quotient.sound (V→ℝ) (actualPhysicalAffineGermSetoid Y q) f g⟩

theorem actualPhysicalAffineGermClass_eq_of_relativeCorner (Y Q:Set V) (q:V) (f g:V→ℝ)
    (a:ℝ × (V→L[ℝ]ℝ)) (h:EqOn (fun v↦f v-g v) (actualPhysicalAffineEval q a) Q)
    (hCov:∃O:Set V,IsOpen O ∧ q∈O ∧ O∩Y⊆Q) :
    actualPhysicalAffineGermClass Y q f=actualPhysicalAffineGermClass Y q g := by
  obtain ⟨O,ho,hq,hs⟩ := hCov
  exact (actualPhysicalAffineGermClass_eq_iff Y q f g).2 ⟨a,O,ho,hq,h.mono hs⟩

def actualPhysicalAffineGermRestriction {Y Z:Set V} (h:Z⊆Y) (q:V) :
    ActualPhysicalAffineGerm Y q→ActualPhysicalAffineGerm Z q :=
  Quotient.lift (actualPhysicalAffineGermClass Z q)
    (fun _ _ hfg↦Quotient.sound (ActualPhysicalAffineGermEq.restrict hfg h))

theorem actualPhysicalAffineGermRestriction_class {Y Z:Set V} (h:Z⊆Y) (q:V) (f:V→ℝ) :
    actualPhysicalAffineGermRestriction h q (actualPhysicalAffineGermClass Y q f)=
      actualPhysicalAffineGermClass Z q f := rfl

theorem actualPhysicalAffineGermRestriction_comp {X Y Z:Set V} (h:Z⊆Y) (k:Y⊆X) (q:V)
    (p:ActualPhysicalAffineGerm X q) :
    actualPhysicalAffineGermRestriction h q (actualPhysicalAffineGermRestriction k q p)=
      actualPhysicalAffineGermRestriction (h.trans k) q p := by
  refine Quotient.inductionOn p ?_
  intro f
  rfl

#print axioms actualPhysicalAffineEval_hasFDerivAt
#print axioms actualPhysicalAffineEval_eqOn_injective
#print axioms actualPhysicalAffineGermClass_eq_iff
#print axioms actualPhysicalAffineGermClass_eq_of_relativeCorner
#print axioms actualPhysicalAffineGermRestriction_comp
end CannasHarness.Chapter28ActualPhysicalAffineGerms
