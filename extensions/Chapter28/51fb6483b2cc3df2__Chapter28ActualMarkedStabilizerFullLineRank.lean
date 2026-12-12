import CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
import CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
namespace CannasHarness.Chapter28ActualMarkedStabilizerFullLineRank
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice

variable {I J N:Type} [Fintype I] [Fintype N]

/-- The literal (I)-coordinate inclusion in the whole marked
vector space. This is not a dimensional hypothesis about H. -/
def actualMarkedRealLeft (I J:Type) : (I→ℝ)→ₗ[ℝ](I⊕J→ℝ) where
  toFun u := Sum.elim u (fun _↦0)
  map_add' u v := by
    funext i
    cases i <;> simp
  map_smul' a u := by
    funext i
    cases i <;> simp

omit [Fintype I] in
theorem actualMarkedRealLeft_injective : Injective (actualMarkedRealLeft I J) := by
  intro a b h
  funext i
  exact congrFun h (Sum.inl i)

/-- The entire true one-parameter line space of the original H
has the marked dimension. On the same ambient period lattice, the
actual marked real inverse has zero complementary components:
otherwise a literal half-period along that component would not
return to one. This argument does not supply a dimension
hypothesis or an abstract identification of H with a Lie model. -/
theorem actualMarkedStabilizerFullLine_finrank
    (C:Basis (I⊕J) ℤ (N→ℤ)) (H:Subgroup (N→Circle))
    (χ:H≃*(I→Circle))
    (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) :
    finrank ℝ (fullRealLineSpace (actualTorusClosedLift H))=Fintype.card I := by
  classical
  letI : Finite (I⊕J) := Module.Finite.finite_basis C
  letI : Finite J := Finite.of_injective (Sum.inr : J→I⊕J) Sum.inr_injective
  letI : Fintype J := Fintype.ofFinite J
  let li := actualMarkedRealLeft I J
  let A : ((I⊕J)→ℤ)≃ₗ[ℤ](N→ℤ) := C.equivFun.symm
  let F := actualIntegralCoordinateRealEquiv A
  let D := F.toLinearMap.comp li
  have hCols (i:I⊕J) : A (Pi.basisFun ℤ (I⊕J) i)=C i := by
    apply C.equivFun.injective
    change C.equivFun (C.equivFun.symm (Pi.basisFun ℤ (I⊕J) i))=C.equivFun (C i)
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [Pi.basisFun_apply,C.equivFun_self]
    simp [Pi.single_apply,eq_comm]
  have hPeriod (u:I→ℝ) :
      (χ.symm (actualTorusPeriodization u)).val=actualTorusPeriodization (F (li u)) := by
    rw [hMark]
    funext n
    change (∏ i:I,(actualTorusPeriodization u i)^(C (Sum.inl i) n))=
      actualTorusPeriodization (F (li u)) n
    rw [actualIntegralCoordinateRealEquiv_apply,actualIntegralCoordinateRealExtension_period,
      Fintype.prod_sum_type]
    have hColsL (k:I⊕J) : A.toLinearMap (Pi.basisFun ℤ (I⊕J) k)=C k := hCols k
    simp only [hColsL]
    have hz (j:J) : actualTorusPeriodization (li u) (Sum.inr j)=1 := by
      change Circle.exp (2*Real.pi*0)=1
      rw [mul_zero,Circle.exp_zero]
    simp only [hz,one_zpow,Finset.prod_const_one,mul_one]
    rfl
  have hSurj : Surjective (actualTorusPeriodization (I:=I)) := by
    intro c
    choose u hu using fun i:I↦periodOneCircle_surjective_open.1 (c i)
    exact ⟨u,funext hu⟩
  have hSpace : fullRealLineSpace (actualTorusClosedLift H)=D.range := by
    ext x
    rw [mem_fullRealLineSpace]
    change (∀t:ℝ,actualTorusPeriodization (t•x)∈H) ↔ x∈D.range
    constructor
    · intro hx
      let y := F.symm x
      have hRight (j:J) : y (Sum.inr j)=0 := by
        by_contra hn
        let t := (1/2:ℝ)/y (Sum.inr j)
        have htx := hx t
        let h : H := ⟨actualTorusPeriodization (t•x),htx⟩
        obtain ⟨u,hu⟩ := hSurj (χ h)
        have hpx : actualTorusPeriodization (t•x)=actualTorusPeriodization (F (li u)) := by
          have he := hPeriod u
          rw [hu,χ.symm_apply_apply] at he
          exact he
        have he := congrArg (fun z:N→Circle↦∏ n:N,(z n)^(A.symm (Pi.basisFun ℤ N n) (Sum.inr j))) hpx
        have hh := (actualIntegralCoordinateRealExtension_period A.symm.toLinearMap (t•x) (Sum.inr j)).trans
          (he.trans (actualIntegralCoordinateRealExtension_period A.symm.toLinearMap (F (li u)) (Sum.inr j)).symm)
        change actualTorusPeriodization (F.symm (t•x)) (Sum.inr j)=
          actualTorusPeriodization (F.symm (F (li u))) (Sum.inr j) at hh
        rw [map_smul,F.symm_apply_apply] at hh
        change Circle.exp (2*Real.pi*(t*y (Sum.inr j)))=Circle.exp (2*Real.pi*0) at hh
        have hr : 2*Real.pi*(t*y (Sum.inr j))=Real.pi := by
          dsimp only [t]
          rw [div_mul_cancel₀ _ hn]
          ring
        rw [hr,mul_zero,Circle.exp_zero] at hh
        exact Circle.exp_pi_ne_one hh
      let u : I→ℝ := fun i↦y (Sum.inl i)
      have hY : li u=y := by
        funext i
        cases i with
        | inl i => rfl
        | inr j => exact (hRight j).symm
      refine ⟨u,?_⟩
      change F (li u)=x
      rw [hY]
      exact F.apply_symm_apply x
    · rintro ⟨u,rfl⟩ t
      have he := (χ.symm (actualTorusPeriodization (t•u))).property
      rw [hPeriod] at he
      have hD : F (li (t•u))=t•D u := by
        rw [map_smul,map_smul]
        rfl
      rwa [←hD]
  have hDinj : Injective D := F.injective.comp actualMarkedRealLeft_injective
  rw [hSpace,LinearMap.finrank_range_of_inj hDinj]
  exact Module.finrank_pi ℝ

#print axioms actualMarkedStabilizerFullLine_finrank
end CannasHarness.Chapter28ActualMarkedStabilizerFullLineRank
