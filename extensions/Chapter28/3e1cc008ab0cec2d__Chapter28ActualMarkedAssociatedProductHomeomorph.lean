import CannasHarness.Chapter28ActualMarkedTorusFactorProjections

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Module
namespace CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28ActualMarkedTorusFactorProjections
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Smooth.Ch27ClosedLiftLattice
variable {n : ℕ} {I J X : Type}
variable (H : Subgroup (Fin n→Circle)) [MulAction H X]

/-- Actual balanced relation with the ORIGINAL H and its actual action:
    (g,x)~(g',x') iff g=g'h and x'=h x.
This is the representative relation of the original associated tube;
no orbit normal-form comparison is used to obtain the quotient. -/
def stockMarkedAssociatedSetoid : Setoid ((Fin n→Circle)×X) where
  r p q := ∃ h : H,p.1=q.1*(h : Fin n→Circle) ∧ q.2=h • p.2
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro p
      exact ⟨1,by simp,by simp⟩
    · intro p q hp
      obtain ⟨h,hg,hx⟩ := hp
      refine ⟨h⁻¹,?_,?_⟩
      · rw [hg,Subgroup.coe_inv,mul_assoc,mul_inv_cancel,mul_one]
      · rw [hx,inv_smul_smul]
    · intro p q r hp hq
      obtain ⟨h,hg,hx⟩ := hp
      obtain ⟨k,kg,kx⟩ := hq
      refine ⟨k*h,?_,?_⟩
      · rw [hg,kg,Subgroup.coe_mul,mul_assoc]
      · rw [kx,hx,mul_smul]

abbrev StockMarkedAssociated := Quotient (stockMarkedAssociatedSetoid (X:=X) H)

def stockAssociatedProjection (p : (Fin n→Circle)×X) : StockMarkedAssociated (X:=X) H :=
  Quotient.mk _ p

variable (F : ((I⊕J)→Circle)≃*(Fin n→Circle))
variable (hF : range (fun z : I→Circle=>F (stockLeftCirclePart z))=(H : Set (Fin n→Circle)))

/-- On raw representatives the actual projection is (free torus
coordinates, H factor acting on the original slice). -/
def rawStockAssociatedProduct (p : (Fin n→Circle)×X) : (J→Circle)×X :=
  (stockRightFactor F p.1,stockLeftFactor H F hF p.1 • p.2)

theorem rawStockAssociatedProduct_equal_of_rel
    (p q : (Fin n→Circle)×X) (hq : (stockMarkedAssociatedSetoid (X:=X) H).r p q) :
    rawStockAssociatedProduct H F hF p=rawStockAssociatedProduct H F hF q := by
  obtain ⟨h,hg,hx⟩ := hq
  apply Prod.ext
  · change stockRightFactor F p.1=stockRightFactor F q.1
    rw [hg,stockRightFactor_mul,stockRightFactor_subgroup H F hF h,mul_one]
  · change stockLeftFactor H F hF p.1 • p.2=stockLeftFactor H F hF q.1 • q.2
    rw [hg,stockLeftFactor_mul,stockLeftFactor_subgroup,mul_smul,hx]

/-- The complete product action formula, before any choice of representative. -/
theorem rawStockAssociatedProduct_ambient_action (a : Fin n→Circle) (g : Fin n→Circle) (x : X) :
    rawStockAssociatedProduct H F hF (a*g,x) =
      (stockRightFactor F a*stockRightFactor F g,stockLeftFactor H F hF a •
        (stockLeftFactor H F hF g • x)) := by
  apply Prod.ext
  · exact stockRightFactor_mul F a g
  · change stockLeftFactor H F hF (a*g) • x=_
    rw [stockLeftFactor_mul,mul_smul]

def stockAssociatedProductForward : StockMarkedAssociated (X:=X) H→(J→Circle)×X :=
  Quotient.lift (rawStockAssociatedProduct H F hF) (rawStockAssociatedProduct_equal_of_rel H F hF)

/-- The true inverse uses the complementary inclusion and the supplied
slice point itself, not an arbitrary choice of lift. -/
def stockAssociatedProductBackward (p : (J→Circle)×X) : StockMarkedAssociated (X:=X) H :=
  stockAssociatedProjection H (stockRightInclude F p.1,p.2)

theorem stockAssociatedProduct_leftInverse :
    LeftInverse (stockAssociatedProductBackward (X:=X) H F) (stockAssociatedProductForward H F hF) := by
  intro q
  induction q using Quotient.inductionOn with
  | h p =>
    change stockAssociatedProjection H (stockRightInclude F (stockRightFactor F p.1),
      stockLeftFactor H F hF p.1 • p.2)=stockAssociatedProjection H p
    symm
    apply Quotient.sound
    exact ⟨stockLeftFactor H F hF p.1,(stockRightInclude_mul_leftFactor H F hF p.1).symm,rfl⟩

theorem stockAssociatedProduct_rightInverse :
    RightInverse (stockAssociatedProductBackward (X:=X) H F) (stockAssociatedProductForward H F hF) := by
  intro p
  change (stockRightFactor F (stockRightInclude F p.1),
    stockLeftFactor H F hF (stockRightInclude F p.1) • p.2)=p
  rw [stockRightFactor_rightInclude,stockLeftFactor_rightInclude,one_smul]

variable [TopologicalSpace X] [ContinuousSMul H X]
variable (E : ((I⊕J)→Circle)≃ₜ(Fin n→Circle)) (hE : ∀ z,E z=F z)

/-- Actual quotient-topology homeomorphism to the mixed product,
with a literal continuous two-sided inverse. -/
def stockAssociatedProductHomeomorph : StockMarkedAssociated (X:=X) H ≃ₜ ((J→Circle)×X) where
  toFun := stockAssociatedProductForward H F hF
  invFun := stockAssociatedProductBackward H F
  left_inv := stockAssociatedProduct_leftInverse H F hF
  right_inv := stockAssociatedProduct_rightInverse H F hF
  continuous_toFun := ((stockRightFactor_continuous F E hE).comp continuous_fst |>.prodMk
    (((stockLeftFactor_continuous H F hF E hE).comp continuous_fst).smul
      continuous_snd)).quotient_lift (rawStockAssociatedProduct_equal_of_rel H F hF)
  continuous_invFun := continuous_quotient_mk'.comp
    (((stockRightInclude_continuous F E hE).comp continuous_fst).prodMk continuous_snd)

include hE in
/-- Exact relation adapter for an existing native orbit tube. Its
already-proved stabilizer relation is sufficient; we do not replace
it by a new topology or assume any chart. -/
theorem stockAssociatedHomeomorphism_existing_relation
    (S : Setoid ((Fin n→Circle)×X))
    (hS : ∀ p q, S.r p q ↔ ∃ h : H,p.1=q.1*(h : Fin n→Circle) ∧ q.2=h • p.2) :
    ∃ e : Quotient S ≃ₜ ((J→Circle)×X),∀ p,
      e (Quotient.mk S p)=rawStockAssociatedProduct H F hF p := by
  have hs : S=stockMarkedAssociatedSetoid (X:=X) H := Setoid.ext hS
  subst S
  exact ⟨stockAssociatedProductHomeomorph H F hF E hE,fun _=>rfl⟩

omit F hF E hE in
/-- Closed connected original H obtains an actual associated product
using the exact native complement proved from its own period basis. -/
theorem exists_original_marked_associated_product
    (hH : IsClosed (H : Set (Fin n→Circle))) (hConn : IsConnected (H : Set (Fin n→Circle)))
    (b : Basis I ℤ (stockProperPeriodSubmodule (fullRealLineSpace (actualTorusClosedLift H)))) :
    ∃ (J : Type) (F : ((I⊕J)→Circle)≃*(Fin n→Circle))
      (hF : range (fun z : I→Circle=>F (stockLeftCirclePart z))=(H : Set (Fin n→Circle)))
      (e : StockMarkedAssociated (X:=X) H≃ₜ((J→Circle)×X)),
      ∀ p,e (stockAssociatedProjection H p)=rawStockAssociatedProduct H F hF p := by
  obtain ⟨J,_B,F,E,_hB,_hc,hE,hF,_hU⟩ :=
    actualConnectedStabilizer_prescribed_marked_split H hH hConn b
  exact ⟨J,F,hF,stockAssociatedProductHomeomorph H F hF E hE,fun _=>rfl⟩

end CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph
