import CannasHarness.Chapter11HoferNativeBishopActualWordMonomialDerivative
import CannasHarness.Chapter11HoferNativeBishopWordForceOrderSeparation

/-! Pointwise comparison of a true source monomial with the
underlying actual jet factors. Every high derivative remains
one real factor, not an assumed uniform bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18800000
set_option synthInstance.maxHeartbeats 1130000
noncomputable section
open Set Filter Metric Function Topology
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem NativeBishopCRForceTerm.norm_eval_le_actual_product
    (t : NativeBishopCRForceTerm) (A : F→F→L[ℝ]F) (f : P→F) (z : P) :
    ‖t.eval A f z‖≤‖iteratedFDeriv ℝ t.degree A (f z)‖*
      ∏ i,‖nativeBishopCRWordJet f (t.allWords i) z‖ := by
  let D := iteratedFDeriv ℝ t.degree A (f z)
  let a := fun i=>nativeBishopCRWordJet f (t.args i) z
  let v := nativeBishopCRWordJet f t.last z
  have hD : ‖D a‖≤‖D‖*∏ i,‖a i‖ :=
    D.le_opNorm_mul_prod_of_le (fun _=>le_rfl)
  change ‖D a v‖≤‖D‖*∏ i,‖nativeBishopCRWordJet f (t.allWords i) z‖
  refine ((D a).le_opNorm v).trans ((mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans_eq ?_)
  simp only [NativeBishopCRForceTerm.allWords,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  change (‖D‖*∏ i,‖a i‖)*‖v‖=‖D‖*(‖v‖*∏ i,‖a i‖)
  ring

theorem native_bishop_CR_product_with_fixed_exception_bound
    {ι : Type*} [Fintype ι] (p : ι→ℝ) (i : ι) (M : ℝ) (hM : 1≤M) (hp : ∀ j,0≤p j)
    (hCap : ∀ j≠i,p j≤M) :
    (∏ j,p j)≤M^(Fintype.card ι)*p i := by
  classical
  let S := (Finset.univ : Finset ι).erase i
  have hd : S.card≤Fintype.card ι := by
    change S.card≤(Finset.univ : Finset ι).card
    exact Finset.card_le_card (Finset.erase_subset i (Finset.univ : Finset ι))
  have hS : (∏ j∈S,p j)≤M^S.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun j _=>hp j) (fun j hj=>hCap j (Finset.mem_erase.mp hj).1)
  calc
    _=(∏ j∈S,p j)*p i := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    _≤(M^S.card)*p i := mul_le_mul_of_nonneg_right hS (hp i)
    _≤_ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hd) (hp i)

#print axioms NativeBishopCRForceTerm.norm_eval_le_actual_product
#print axioms native_bishop_CR_product_with_fixed_exception_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble
