import CannasHarness.Chapter28ActualBookMarkedMomentCoframe

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter28ActualNativeFreeCovectorTransition
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe

variable {N I J I' J' : Type} [Fintype N] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
local notation "D" => CircleProductModel N
local notation "V" => (D→L[ℝ]ℝ)

def actualNativeFreeCovectorLift (R:Basis (I⊕J) ℝ (N→ℝ)) (c:J→ℝ) : V :=
  ((actualBookMarkedNativeBasis R).constr ℝ (Sum.elim (fun _ : I↦0) c)).toContinuousLinearMap

omit [Fintype I] [Fintype J] in
theorem actualNativeFreeCovectorLift_onBasis
    (R:Basis (I⊕J) ℝ (N→ℝ)) (c:J→ℝ) (i:I⊕J) :
    actualNativeFreeCovectorLift R c (actualBookMarkedNativeBasis R i)=Sum.elim (fun _:I↦0) c i := by
  change (actualBookMarkedNativeBasis R).constr ℝ (Sum.elim (fun _:I↦0) c)
    (actualBookMarkedNativeBasis R i)=_
  rw [Basis.constr_basis]

omit [Fintype I] [Fintype J] in
theorem actualNativeFreeCovectorLift_eq
    (R:Basis (I⊕J) ℝ (N→ℝ)) (ν:V)
    (hν:∀i:I,ν (actualBookMarkedNativeBasis R (Sum.inl i))=0) :
    actualNativeFreeCovectorLift R (fun j↦ν (actualBookMarkedNativeBasis R (Sum.inr j)))=ν := by
  let b := actualBookMarkedNativeBasis R
  have h : (actualNativeFreeCovectorLift R (fun j↦ν (b (Sum.inr j)))).toLinearMap=ν.toLinearMap :=
    b.ext (fun i↦by
      change actualNativeFreeCovectorLift R (fun j↦ν (b (Sum.inr j))) (b i)=ν (b i)
      rw [actualNativeFreeCovectorLift_onBasis]
      cases i with
      | inl i => exact (hν i).symm
      | inr _ => rfl)
  apply ContinuousLinearMap.ext
  intro v
  exact LinearMap.congr_fun h v

def actualNativeFreeCovectorRestriction
    (R:Basis (I⊕J) ℝ (N→ℝ)) (R':Basis (I'⊕J') ℝ (N→ℝ)) : (J'→ℝ)→ₗ[ℝ](J→ℝ) where
  toFun c j := actualNativeFreeCovectorLift R' c (actualBookMarkedNativeBasis R (Sum.inr j))
  map_add' a b := by
    let S : Basis (I'⊕J') ℝ D := actualBookMarkedNativeBasis R'
    have h : Sum.elim (fun _ : I'↦0) (a+b)=
        Sum.elim (fun _ : I'↦0) a+Sum.elim (fun _ : I'↦0) b := by
      funext i; cases i <;> simp
    funext j
    change S.constr ℝ (Sum.elim (fun _ : I'↦0) (a+b)) (actualBookMarkedNativeBasis R (Sum.inr j))=_
    rw [h,map_add,LinearMap.add_apply]
    rfl
  map_smul' t a := by
    let S : Basis (I'⊕J') ℝ D := actualBookMarkedNativeBasis R'
    have h : Sum.elim (fun _ : I'↦0) (t•a)=t•Sum.elim (fun _ : I'↦0) a := by
      funext i; cases i <;> simp
    funext j
    change S.constr ℝ (Sum.elim (fun _ : I'↦0) (t•a)) (actualBookMarkedNativeBasis R (Sum.inr j))=_
    rw [h,map_smul,LinearMap.smul_apply]
    rfl

omit [Fintype I] [Fintype I'] [Fintype J] [Fintype J'] in
theorem actualNativeFreeCovectorRestriction_inverse
    (R:Basis (I⊕J) ℝ (N→ℝ)) (R':Basis (I'⊕J') ℝ (N→ℝ))
    (e:I'≃I) (h:∀i':I',R' (Sum.inl i')=R (Sum.inl (e i'))) (b:J'→ℝ) :
    actualNativeFreeCovectorRestriction R' R (actualNativeFreeCovectorRestriction R R' b)=b := by
  let ν := actualNativeFreeCovectorLift R' b
  have hν (i:I) : ν (actualBookMarkedNativeBasis R (Sum.inl i))=0 := by
    have eq₁ : actualBookMarkedNativeBasis R (Sum.inl i)=
        actualBookMarkedNativeBasis R' (Sum.inl (e.symm i)) := by
      rw [actualBookMarkedNativeBasis_apply,actualBookMarkedNativeBasis_apply,h,e.apply_symm_apply]
    rw [eq₁]
    exact actualNativeFreeCovectorLift_onBasis R' b (Sum.inl (e.symm i))
  have hR := actualNativeFreeCovectorLift_eq R ν hν
  funext j'
  change actualNativeFreeCovectorLift R
    (fun j↦ν (actualBookMarkedNativeBasis R (Sum.inr j)))
    (actualBookMarkedNativeBasis R' (Sum.inr j'))=b j'
  rw [hR]
  exact actualNativeFreeCovectorLift_onBasis R' b (Sum.inr j')

/-- Change the actual native free covector values while keeping
all common active values identically zero. Both inverse maps are
constructed; no dimension or new orthogonal complement is chosen. -/
def actualNativeFreeCovectorTransition
    (R:Basis (I⊕J) ℝ (N→ℝ)) (R':Basis (I'⊕J') ℝ (N→ℝ))
    (e:I'≃I) (h:∀i':I',R' (Sum.inl i')=R (Sum.inl (e i'))) : (J'→ℝ)≃L[ℝ](J→ℝ) := by
  let L := actualNativeFreeCovectorRestriction R R'
  let L' := actualNativeFreeCovectorRestriction R' R
  let F : (J'→ℝ)≃ₗ[ℝ](J→ℝ) := {
    toFun := L
    invFun := L'
    left_inv := actualNativeFreeCovectorRestriction_inverse R R' e h
    right_inv := actualNativeFreeCovectorRestriction_inverse R' R e.symm
      (fun i↦by rw [h,e.apply_symm_apply])
    map_add' := L.map_add
    map_smul' := L.map_smul }
  exact F.toContinuousLinearEquiv

omit [Fintype I] [Fintype I'] [Fintype J] in
/-- The change of free readout uses the **same original native
covector**, so it can be applied to the original signed moment
derivative without a new linear moment normalization. -/
theorem actualNativeFreeCovectorTransition_reads
    (R:Basis (I⊕J) ℝ (N→ℝ)) (R':Basis (I'⊕J') ℝ (N→ℝ))
    (e:I'≃I) (h:∀i':I',R' (Sum.inl i')=R (Sum.inl (e i')))
    (ν:V) (hν:∀i':I',ν (actualBookMarkedNativeBasis R' (Sum.inl i'))=0) (j:J) :
    actualNativeFreeCovectorTransition R R' e h
      (fun j'↦ν (actualBookMarkedNativeBasis R' (Sum.inr j'))) j=
      ν (actualBookMarkedNativeBasis R (Sum.inr j)) := by
  change actualNativeFreeCovectorLift R'
    (fun j'↦ν (actualBookMarkedNativeBasis R' (Sum.inr j'))) (actualBookMarkedNativeBasis R (Sum.inr j))=_
  rw [actualNativeFreeCovectorLift_eq R' ν hν]

#print axioms actualNativeFreeCovectorTransition
#print axioms actualNativeFreeCovectorTransition_reads
end CannasHarness.Chapter28ActualNativeFreeCovectorTransition
