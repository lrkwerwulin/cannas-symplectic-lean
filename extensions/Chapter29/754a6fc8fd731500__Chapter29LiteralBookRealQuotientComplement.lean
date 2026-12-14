import CannasHarness.Chapter29LiteralBookAdditivePeriodKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookRealQuotientComplement

open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookMarkIntegralSplit
open CannasHarness.Chapter29LiteralBookCanonicalActiveLattice
open CannasHarness.Chapter29LiteralBookQuotientLattice
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookFaceIntegralIntersection
open CannasHarness.Chapter29LiteralBookAdditivePeriodKernel

variable {K F : Type}

/-- Calibration on actual integer sample vectors determines a real
linear map, because it includes every literal standard basis vector. -/
private theorem realMap_eq_of_integer_values {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (f g : (I → ℝ) →ₗ[ℝ] E)
    (h : ∀ z : I → ℤ, f (literalBookPeriodCast I z) = g (literalBookPeriodCast I z)) : f = g := by
  classical
  apply (Pi.basisFun ℝ I).ext
  intro i
  have hz : literalBookPeriodCast I (Pi.single i (1 : ℤ)) = Pi.basisFun ℝ I i := by
    rw [Pi.basisFun_apply]
    funext j
    change (((Pi.single i (1 : ℤ) : I → ℤ) j) : ℝ) = (Pi.single i (1 : ℝ) : I → ℝ) j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]
  exact hz ▸ h (Pi.single i (1 : ℤ))

variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "L" => literalBookCanonicalLattice normal bound rows q
local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Ract" => literalBookActiveRealMap normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "C" => literalBookPeriodCast K

variable [Fintype K]
variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "SB" => literalBookMarkCoefficientSplit normal bound rows q B idx hIdx hRow hActive hCover
local notation "CB" => literalBookMarkComplementVector normal bound rows q B idx hIdx hRow hActive hCover
local notation "EB" => literalBookMarkQuotientEquiv normal bound rows q B idx hIdx hRow hActive hCover

/-- Extend the actual original complement readout via its integer
coefficients, not via a newly chosen real complement. -/
def literalBookRealComplementReadout : (K → ℝ) →ₗ[ℝ] (J → ℝ) :=
  LinearMap.pi (fun j => literalBookExtendIntegerCovector (
    (LinearMap.proj j).comp ((LinearMap.snd ℤ (A → ℤ) (J → ℤ)).comp (SB).toLinearMap)))

local notation "P" => literalBookRealComplementReadout normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookRealComplementReadout_cast (z : K → ℤ) :
    P (C z) = literalBookPeriodCast J (SB z).2 := by
  funext j
  exact literalBookExtendIntegerCovector_cast _ z

omit [Fintype K] [Fintype U] in
/-- Real representatives built from the same given complement columns. -/
def literalBookRealComplementVector : (J → ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun v := ∑ j : J, v j • C (B (Sum.inr j))
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' s v := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

local notation "D" => literalBookRealComplementVector B

omit [Fintype K] in
theorem literalBookRealComplementVector_cast (v : J → ℤ) :
    D (literalBookPeriodCast J v) = C (CB v) := by
  rw [literalBookMarkComplementVector_sum,map_sum]
  change (∑ j : J, (v j : ℝ) • C (B (Sum.inr j))) = ∑ j : J, C (v j • B (Sum.inr j))
  apply Finset.sum_congr rfl
  intro j _
  funext k
  change (v j : ℝ) • (B (Sum.inr j) k : ℝ) = (((v j) • B (Sum.inr j) k : ℤ) : ℝ)
  simp only [smul_eq_mul,Int.cast_mul]

theorem literalBookRealComplementReadout_active :
    (P).comp Ract = 0 := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  apply realMap_eq_of_integer_values
  intro f
  change P (Ract (literalBookPeriodCast A f)) = 0
  change P (Ract (fun a => (f a : ℝ))) = 0
  rw [← literalBookIntegralCombination_cast,literalBookRealComplementReadout_cast,
    literalBookMark_canonical_coefficients,map_zero]

theorem literalBookRealComplementReadout_right_inverse :
    (P).comp D = LinearMap.id := by
  apply realMap_eq_of_integer_values
  intro v
  change P (D (literalBookPeriodCast J v)) = literalBookPeriodCast J v
  rw [literalBookRealComplementVector_cast normal bound rows q B idx hIdx hRow hActive hCover v,
    literalBookRealComplementReadout_cast,literalBookMarkComplementVector_coefficients]

private theorem realComplement_recovers_class :
    (W).mkQ.comp ((D).comp (P)) = (W).mkQ := by
  apply realMap_eq_of_integer_values
  intro z
  change (W).mkQ (D (P (C z))) = (W).mkQ (C z)
  rw [literalBookRealComplementReadout_cast,literalBookRealComplementVector_cast]
  have h := (EB).symm_apply_apply ((L).mkQ z)
  rw [literalBookMarkQuotientEquiv_mkQ,literalBookMarkQuotientEquiv_inverse_sum,
    ← literalBookMarkComplementVector_sum normal bound rows q B idx hIdx hRow hActive hCover] at h
  have h' := congrArg (literalBookIntegralFaceIntoReal normal bound rows q) h
  simpa only [literalBookIntegralFaceIntoReal_mkQ] using h'

/-- These real coordinates live on the actual original quotient. Their
inverse is the class of the sum of the original realified complement
columns with the specified real coefficients. -/
def literalBookRealQuotientComplementEquiv : Qr ≃ₗ[ℝ] (J → ℝ) := by
  let f := (W).liftQ (P) (by
    rintro _ ⟨u,rfl⟩
    exact LinearMap.mem_ker.mpr
      (DFunLike.congr_fun (literalBookRealComplementReadout_active normal bound rows q B idx hIdx hRow hActive hCover) u))
  let g := (W).mkQ.comp D
  apply LinearEquiv.ofLinear f g
  · apply LinearMap.ext
    intro v
    change P (D v) = v
    exact DFunLike.congr_fun
      (literalBookRealComplementReadout_right_inverse normal bound rows q B idx hIdx hRow hActive hCover) v
  · apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (W).mkQ_surjective x
    change (W).mkQ (D (P z)) = (W).mkQ z
    exact DFunLike.congr_fun
      (realComplement_recovers_class normal bound rows q B idx hIdx hRow hActive hCover) z

local notation "E" => literalBookRealQuotientComplementEquiv normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookRealQuotientComplementEquiv_mkQ (x : K → ℝ) :
    E ((W).mkQ x) = P x := rfl

theorem literalBookRealQuotientComplementEquiv_symm (v : J → ℝ) :
    (E).symm v = (W).mkQ (∑ j : J, v j • C (B (Sum.inr j))) := rfl

/-- The exact comparison square: applying these real coordinates to
the genuine embedded integer period is the cast of the SAME quotient
readout using the original full integral mark. -/
theorem literalBookRealQuotientComplementEquiv_integral
    (z : literalBookFaceQuotient normal bound rows q) :
    E (literalBookIntegralFaceIntoReal normal bound rows q z) =
      literalBookPeriodCast J (EB z) := by
  obtain ⟨x,rfl⟩ := (L).mkQ_surjective z
  rw [literalBookIntegralFaceIntoReal_mkQ,literalBookRealQuotientComplementEquiv_mkQ,
    literalBookMarkQuotientEquiv_mkQ,literalBookRealComplementReadout_cast]

#print axioms literalBookRealComplementReadout_cast
#print axioms literalBookRealComplementVector_cast
#print axioms literalBookRealComplementReadout_active
#print axioms literalBookRealComplementReadout_right_inverse
#print axioms literalBookRealQuotientComplementEquiv_mkQ
#print axioms literalBookRealQuotientComplementEquiv_symm
#print axioms literalBookRealQuotientComplementEquiv_integral
end CannasHarness.Chapter29LiteralBookRealQuotientComplement
