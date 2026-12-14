import CannasHarness.Chapter17ActualKodairaThurstonBasedLoopMonodromy
import Mathlib.Algebra.Group.Defs

/-! The intrinsic based-loop group of the genuine quotient space.
Its carrier and all three operations are formed from native paths and
literal fixed-endpoint squares, rather than installed on a copy of Gamma. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

noncomputable section
open Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

/-- Both directions concern the original fixed-edge continuous square. -/
theorem ktBasedHomotopy_iff_label {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p r : Path q q) :
    KTFixedEndpointHomotopy p r q q ↔ ktBasedLoopLabel x hx p = ktBasedLoopLabel x hx r := by
  let P := ktBasedLift x hx p
  let R := ktBasedLift x hx r
  have h₀ : P 0 = R 0 := (ktBasedLift_zero x hx p).trans (ktBasedLift_zero x hx r).symm
  have hq₀ : ktProjection (P 0) = q := (ktBasedLift_projection x hx p 0).trans p.source
  have hq₁ : ktProjection (P 1) = q := (ktBasedLift_projection x hx p 1).trans p.target
  have he := ktActualFixedEndpointHomotopy_iff p r P R P.continuous R.continuous
    (ktBasedLift_projection x hx p) (ktBasedLift_projection x hx r) h₀
  rw [hq₀,hq₁] at he
  have hlabel := ktBasedLoopLabel_eq_iff x hx p (ktBasedLoopLabel x hx r)
  rw [ktBasedLoopLabel_smul x hx r] at hlabel
  exact he.trans hlabel.symm

/-- The setoid is defined by existence of a genuine square, not by a
label relation. The latter proves the former is an equivalence. -/
def ktBasedLoopSetoid (q : ActualKTQuotient) : Setoid (Path q q) where
  r p r := KTFixedEndpointHomotopy p r q q
  iseqv := by
    obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
    refine ⟨?_,?_,?_⟩
    · intro p
      exact (ktBasedHomotopy_iff_label x hx p p).2 rfl
    · intro p r h
      exact (ktBasedHomotopy_iff_label x hx r p).2
        ((ktBasedHomotopy_iff_label x hx p r).1 h).symm
    · intro p r s ha hb
      exact (ktBasedHomotopy_iff_label x hx p s).2
        (((ktBasedHomotopy_iff_label x hx p r).1 ha).trans
          ((ktBasedHomotopy_iff_label x hx r s).1 hb))

def KTActualBasedLoopGroup (q : ActualKTQuotient) : Type := Quotient (ktBasedLoopSetoid q)

def ktActualLoopClass {q : ActualKTQuotient} (p : Path q q) : KTActualBasedLoopGroup q :=
  Quotient.mk (ktBasedLoopSetoid q) p

theorem ktActualLoopClass_eq_iff {q : ActualKTQuotient} (p r : Path q q) :
    ktActualLoopClass p = ktActualLoopClass r ↔ KTFixedEndpointHomotopy p r q q :=
  ⟨fun h => Quotient.exact (s := ktBasedLoopSetoid q) h,
    fun h => Quotient.sound (s := ktBasedLoopSetoid q) h⟩

theorem ktActualLoop_trans_congr {q : ActualKTQuotient} {p₁ p₂ r₁ r₂ : Path q q}
    (hp : KTFixedEndpointHomotopy p₁ p₂ q q) (hr : KTFixedEndpointHomotopy r₁ r₂ q q) :
    KTFixedEndpointHomotopy (p₁.trans r₁) (p₂.trans r₂) q q := by
  obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
  apply (ktBasedHomotopy_iff_label x hx _ _).2
  rw [ktBasedLoopLabel_trans,ktBasedLoopLabel_trans,
    (ktBasedHomotopy_iff_label x hx _ _).1 hp,(ktBasedHomotopy_iff_label x hx _ _).1 hr]

theorem ktActualLoop_symm_congr {q : ActualKTQuotient} {p r : Path q q}
    (h : KTFixedEndpointHomotopy p r q q) : KTFixedEndpointHomotopy p.symm r.symm q q := by
  obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
  apply (ktBasedHomotopy_iff_label x hx _ _).2
  rw [ktBasedLoopLabel_symm,ktBasedLoopLabel_symm,(ktBasedHomotopy_iff_label x hx _ _).1 h]

def ktActualLoopMul {q : ActualKTQuotient} (a b : KTActualBasedLoopGroup q) :
    KTActualBasedLoopGroup q :=
  Quotient.liftOn₂ a b (fun p r => ktActualLoopClass (p.trans r))
    (fun _ _ _ _ hp hr => (ktActualLoopClass_eq_iff _ _).2 (ktActualLoop_trans_congr hp hr))

def ktActualLoopInv {q : ActualKTQuotient} (a : KTActualBasedLoopGroup q) :
    KTActualBasedLoopGroup q :=
  Quotient.liftOn a (fun p => ktActualLoopClass p.symm)
    (fun _ _ h => (ktActualLoopClass_eq_iff _ _).2 (ktActualLoop_symm_congr h))

def ktActualLoopOne (q : ActualKTQuotient) : KTActualBasedLoopGroup q :=
  ktActualLoopClass (Path.refl q)

/-- The anchored lift label descends through exactly the actual fixed-square relation. -/
def ktActualLoopLabel {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (a : KTActualBasedLoopGroup q) : PrintedGamma :=
  Quotient.liftOn a (ktBasedLoopLabel x hx)
    (fun p r h => (ktBasedHomotopy_iff_label x hx p r).1 h)

@[simp] theorem ktActualLoopLabel_class {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p : Path q q) :
    ktActualLoopLabel x hx (ktActualLoopClass p) = ktBasedLoopLabel x hx p := rfl

theorem ktActualLoopLabel_injective {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) :
    Injective (ktActualLoopLabel x hx) := by
  intro a b
  induction a,b using Quotient.inductionOn₂ with
  | _ p r =>
    intro h
    exact (ktActualLoopClass_eq_iff p r).2 ((ktBasedHomotopy_iff_label x hx p r).2 h)

theorem ktActualLoopLabel_mul_aux {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (a b : KTActualBasedLoopGroup q) :
    ktActualLoopLabel x hx (ktActualLoopMul a b) = ktActualLoopLabel x hx a * ktActualLoopLabel x hx b := by
  induction a,b using Quotient.inductionOn₂ with
  | _ p r => exact ktBasedLoopLabel_trans x hx p r

theorem ktActualLoopLabel_inv_aux {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (a : KTActualBasedLoopGroup q) :
    ktActualLoopLabel x hx (ktActualLoopInv a) = (ktActualLoopLabel x hx a)⁻¹ := by
  induction a using Quotient.inductionOn with
  | _ p => exact ktBasedLoopLabel_symm x hx p

theorem ktActualLoopLabel_one_aux {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) :
    ktActualLoopLabel x hx (ktActualLoopOne q) = 1 := ktBasedLoopLabel_refl x hx

/-- Group operations really descend from traversing paths, reversing
paths, and the constant loop. Each nondefinitional group law is proved
through the already established injective endpoint invariant. -/
instance (q : ActualKTQuotient) : Group (KTActualBasedLoopGroup q) where
  mul := ktActualLoopMul
  inv := ktActualLoopInv
  one := ktActualLoopOne q
  mul_assoc a b c := by
    obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
    apply ktActualLoopLabel_injective x hx
    change ktActualLoopLabel x hx (ktActualLoopMul (ktActualLoopMul a b) c) =
      ktActualLoopLabel x hx (ktActualLoopMul a (ktActualLoopMul b c))
    simp only [ktActualLoopLabel_mul_aux,mul_assoc]
  one_mul a := by
    obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
    apply ktActualLoopLabel_injective x hx
    change ktActualLoopLabel x hx (ktActualLoopMul (ktActualLoopOne q) a) = ktActualLoopLabel x hx a
    simp only [ktActualLoopLabel_mul_aux,ktActualLoopLabel_one_aux,one_mul]
  mul_one a := by
    obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
    apply ktActualLoopLabel_injective x hx
    change ktActualLoopLabel x hx (ktActualLoopMul a (ktActualLoopOne q)) = ktActualLoopLabel x hx a
    simp only [ktActualLoopLabel_mul_aux,ktActualLoopLabel_one_aux,mul_one]
  inv_mul_cancel a := by
    obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
    apply ktActualLoopLabel_injective x hx
    change ktActualLoopLabel x hx (ktActualLoopMul (ktActualLoopInv a) a) =
      ktActualLoopLabel x hx (ktActualLoopOne q)
    simp only [ktActualLoopLabel_mul_aux,ktActualLoopLabel_inv_aux,ktActualLoopLabel_one_aux,inv_mul_cancel]

theorem ktActualLoopClass_trans {q : ActualKTQuotient} (p r : Path q q) :
    ktActualLoopClass (p.trans r) = ktActualLoopClass p * ktActualLoopClass r := rfl

theorem ktActualLoopClass_symm {q : ActualKTQuotient} (p : Path q q) :
    ktActualLoopClass p.symm = (ktActualLoopClass p)⁻¹ := rfl

theorem ktActualLoopClass_refl (q : ActualKTQuotient) :
    ktActualLoopClass (Path.refl q) = 1 := rfl

#print axioms ktBasedHomotopy_iff_label
#print axioms ktActualLoopClass_eq_iff
#print axioms ktActualLoop_trans_congr
#print axioms ktActualLoop_symm_congr
#print axioms ktActualLoopLabel_injective
#print axioms ktActualLoopLabel_mul_aux
#print axioms ktActualLoopClass_trans

end CannasHarness.Ch17ActualKodairaThurston
