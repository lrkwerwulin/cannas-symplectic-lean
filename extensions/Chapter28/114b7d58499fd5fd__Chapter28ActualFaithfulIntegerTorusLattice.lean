import CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Matrix BigOperators
namespace CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence

variable {I K : Type} [Fintype I] [Fintype K]

omit [Fintype I] in
theorem actualPeriodization_one_exact_integer_lift (x : I→ℝ) :
    actualTorusPeriodization x=1 ↔ ∃ z : I→ℤ,realIntegerLatticePoint z=x := by
  constructor
  · intro h
    have hx (i : I) : ∃ z : ℤ,(z:ℝ)=x i := by
      have hi : Circle.exp (2*Real.pi*x i)=1 := congrFun h i
      obtain ⟨z,hz⟩ := Circle.exp_eq_one.mp hi
      refine ⟨z,?_⟩
      rw [mul_comm (z:ℝ)] at hz
      exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) hz).symm
    choose z hz using hx
    exact ⟨z,funext hz⟩
  · rintro ⟨z,rfl⟩
    exact actualTorusPeriodization_integer z

def actualCharacterMatrixRealLinear (A : Matrix K I ℤ) : (I→ℝ)→ₗ[ℝ](K→ℝ) :=
  (A.map (Int.castRingHom ℝ)).mulVecLin

omit [Fintype K] in
theorem actualCharacterMatrixRealLinear_cast (A : Matrix K I ℤ) (z : I→ℤ) :
    realIntegerLatticePoint (A.mulVecLin z)=actualCharacterMatrixRealLinear A (realIntegerLatticePoint z) := by
  funext k
  change (((∑ i,A k i*z i):ℤ):ℝ)=∑ i : I,(A k i:ℝ)*(z i:ℝ)
  push_cast
  rfl

theorem actualCharacterMatrix_periodization (A : Matrix K I ℤ) (x : I→ℝ) :
    integerTorusHom A (actualTorusPeriodization x)=
      actualTorusPeriodization (actualCharacterMatrixRealLinear A x) :=
  integerMatrixTorusHom_periodization A x

/-- Injectivity on the WHOLE actual stock torus implies real
linear injectivity of the true integer character matrix. A nonzero
kernel would have a literal half-period coordinate. -/
theorem actualFaithfulIntegerTorus_real_injective (A : Matrix K I ℤ)
    (hA : Injective (integerTorusHom A)) :
    Injective (actualCharacterMatrixRealLinear A) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  funext i
  change x i=0
  by_contra hi
  let a : ℝ := (2*x i)⁻¹
  have hHalf : (a•x) i=1/2 := by
    change (2*x i)⁻¹*x i=1/2
    field_simp [hi]
  have hz : actualCharacterMatrixRealLinear A (a•x)=0 := by rw [map_smul,hx,smul_zero]
  have hP := actualCharacterMatrix_periodization A (a•x)
  rw [hz,actualTorusPeriodization_zero,←map_one (integerTorusHom A)] at hP
  have hE : actualTorusPeriodization (a•x)=1 := hA hP
  have hc : Circle.exp (2*Real.pi*((a•x) i))=1 := congrFun hE i
  rw [hHalf,show 2*Real.pi*(1/2)=Real.pi by ring] at hc
  have hbad : (-1:ℂ)=1 := by
    simpa only [Circle.coe_exp,Complex.exp_pi_mul_I,Circle.coe_one] using congrArg Subtype.val hc
  norm_num at hbad

/-- In equal dimension the genuine faithful integer torus
character map carries the exact original integer lattice
BIJECTIVELY to the standard character lattice. Inverse integrality
is derived from faithfulness and the true period-one kernel. -/
theorem actualFaithfulIntegerTorus_integral_bijective (A : Matrix K I ℤ)
    (hDim : Fintype.card I=Fintype.card K) (hA : Injective (integerTorusHom A)) :
    Bijective (A.mulVecLin : (I→ℤ)→(K→ℤ)) := by
  let L := actualCharacterMatrixRealLinear A
  have hi : Injective L := actualFaithfulIntegerTorus_real_injective A hA
  have hCard : finrank ℝ (I→ℝ)=finrank ℝ (K→ℝ) := by simpa using hDim
  have hs : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hCard).mp hi
  constructor
  · intro a b h
    have h' : L (realIntegerLatticePoint a)=L (realIntegerLatticePoint b) := by
      rw [←actualCharacterMatrixRealLinear_cast,←actualCharacterMatrixRealLinear_cast,h]
    exact funext (fun i↦Int.cast_injective (congrFun (hi h') i))
  · intro b
    obtain ⟨x,hx⟩ := hs (realIntegerLatticePoint b)
    have hP := actualCharacterMatrix_periodization A x
    change integerTorusHom A (actualTorusPeriodization x)=actualTorusPeriodization (L x) at hP
    rw [hx,actualTorusPeriodization_integer,←map_one (integerTorusHom A)] at hP
    obtain ⟨z,hz⟩ := (actualPeriodization_one_exact_integer_lift x).mp (hA hP)
    refine ⟨z,?_⟩
    have hZ : realIntegerLatticePoint (A.mulVecLin z)=realIntegerLatticePoint b := by
      rw [actualCharacterMatrixRealLinear_cast,hz]
      exact hx
    exact funext (fun j↦Int.cast_injective (congrFun hZ j))

/-- Literal recovered integer equivalence and primitive integral
coordinate basis; no assumption that a real inverse is integral. -/
def actualFaithfulCharacterLatticeEquiv (A : Matrix K I ℤ)
    (hDim : Fintype.card I=Fintype.card K) (hA : Injective (integerTorusHom A)) :
    (I→ℤ)≃ₗ[ℤ](K→ℤ) :=
  LinearEquiv.ofBijective A.mulVecLin (actualFaithfulIntegerTorus_integral_bijective A hDim hA)

def actualFaithfulCharacterPrimitiveBasis (A : Matrix K I ℤ)
    (hDim : Fintype.card I=Fintype.card K) (hA : Injective (integerTorusHom A)) :
    Basis K ℤ (I→ℤ) :=
  (Pi.basisFun ℤ K).map (actualFaithfulCharacterLatticeEquiv A hDim hA).symm

/-- The actual primitive P_j has exactly the j-th assigned integer
character; it lies in the original lattice, not just a real space. -/
theorem actualFaithfulCharacterPrimitiveBasis_read (A : Matrix K I ℤ)
    (hDim : Fintype.card I=Fintype.card K) (hA : Injective (integerTorusHom A))
    [DecidableEq K] (j : K) :
    A.mulVecLin (actualFaithfulCharacterPrimitiveBasis A hDim hA j)=Pi.single j (1:ℤ) := by
  let E := actualFaithfulCharacterLatticeEquiv A hDim hA
  change E (E.symm (Pi.basisFun ℤ K j))=_
  rw [E.apply_symm_apply,Pi.basisFun_apply]

/-- Literal periods in the resulting genuine primitive basis:
the actual original embedded phase curve has the standard
single-coordinate rate 2π, for EVERY real parameter. -/
theorem actualFaithfulCharacterPrimitive_normalized (A : Matrix K I ℤ)
    (hDim : Fintype.card I=Fintype.card K) (hA : Injective (integerTorusHom A))
    [DecidableEq K] (j : K) (t : ℝ) :
    integerTorusHom A (actualTorusPeriodization
      (t•realIntegerLatticePoint (actualFaithfulCharacterPrimitiveBasis A hDim hA j)))=
      Pi.mulSingle j (Circle.exp (2*Real.pi*t)) := by
  rw [actualCharacterMatrix_periodization,map_smul,←actualCharacterMatrixRealLinear_cast,
    actualFaithfulCharacterPrimitiveBasis_read]
  funext k
  by_cases h : k=j
  · subst k
    change Circle.exp (2*Real.pi*(t*(((Pi.single j (1:ℤ):K→ℤ) j:ℤ):ℝ)))=_
    simp
  · change Circle.exp (2*Real.pi*(t*(((Pi.single j (1:ℤ):K→ℤ) k:ℤ):ℝ)))=_
    simp [h]


end CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice
