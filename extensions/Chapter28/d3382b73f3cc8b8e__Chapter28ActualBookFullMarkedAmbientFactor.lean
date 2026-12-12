import CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe

variable {N J I K : Type} [Fintype N] [Fintype J] [Fintype I]
local notation "G" => (N→Circle)
local notation "T" => (J→Circle)

omit [Fintype N] in
/-- Every actual point of the ambient stock torus has the
literal normalized period representative. -/
theorem actualBookAmbientPeriodization_surjective :
    Surjective (actualTorusPeriodization (I:=N)) := by
  intro g
  have h0 : (2*Real.pi:ℝ)≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  refine ⟨fun i↦Complex.arg (g i:ℂ)/(2*Real.pi),?_⟩
  funext i
  change Circle.exp (2*Real.pi*(Complex.arg (g i:ℂ)/(2*Real.pi)))=g i
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ h0]
  exact Circle.exp_arg _

/-- The full actual ambient group factors through the literal
marked free monomial and the same complete stabilizer group.
A real preimage of the original periodization expands in all
marked basis columns; no choice of another torus action is used. -/
theorem actualBookFullAmbientFactorization
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (κ:I≃K)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a) :
    ∀g:G,∃(l:T)(h:H),actualBookStockFreeMonomial B l*h.val=g := by
  intro g
  obtain ⟨x,rfl⟩ := actualBookAmbientPeriodization_surjective g
  let l : J→ℝ := fun j↦R.equivFun x (Sum.inr j)
  let a : I→ℝ := fun i↦R.equivFun x (Sum.inl i)
  let L : T := actualTorusPeriodization l
  let A : I→Circle := actualTorusPeriodization a
  let h : H := χ.symm (fun k↦A (κ.symm k))
  let F := fun n j↦B (Sum.inr j) n
  let M := fun n i↦B (Sum.inl i) n
  have hL : actualBookStockFreeMonomial B L=actualTorusPeriodization (actualRealPeriodMatrix F l) := by
    have he := actualIntegerTorusHom_periodLine F l 1
    change integerTorusHom F (actualTorusPeriodization l)=_
    simpa only [one_smul] using he
  have hA : h.val=actualTorusPeriodization (actualRealPeriodMatrix M a) := by
    have he := actualIntegerTorusHom_periodLine M a 1
    exact (hMark A).trans (by simpa only [one_smul] using he)
  have hSum : actualRealPeriodMatrix F l+actualRealPeriodMatrix M a=x := by
    funext n
    have hh := congrFun (R.sum_equivFun x) n
    simp only [Fintype.sum_sum_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    have hRa (i:I) : R (Sum.inl i) n=(B (Sum.inl i) n:ℝ) :=
      (congrFun (hR (Sum.inl i)) n).symm
    have hRl (j:J) : R (Sum.inr j) n=(B (Sum.inr j) n:ℝ) :=
      (congrFun (hR (Sum.inr j)) n).symm
    change (∑ j:J,(B (Sum.inr j) n:ℝ)*l j)+(∑ i:I,(B (Sum.inl i) n:ℝ)*a i)=x n
    simpa only [hRa,hRl,l,a,mul_comm,add_comm] using hh
  refine ⟨L,h,?_⟩
  calc
    _=actualTorusPeriodization (actualRealPeriodMatrix F l)*actualTorusPeriodization (actualRealPeriodMatrix M a) :=
      congrArg₂ (·*·) hL hA
    _=actualTorusPeriodization (actualRealPeriodMatrix F l+actualRealPeriodMatrix M a) := by
      funext n
      change Circle.exp (2*Real.pi*actualRealPeriodMatrix F l n)*
        Circle.exp (2*Real.pi*actualRealPeriodMatrix M a n)=
          Circle.exp (2*Real.pi*(actualRealPeriodMatrix F l n+actualRealPeriodMatrix M a n))
      rw [mul_add,Circle.exp_add]
    _=_ := congrArg actualTorusPeriodization hSum

end CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
