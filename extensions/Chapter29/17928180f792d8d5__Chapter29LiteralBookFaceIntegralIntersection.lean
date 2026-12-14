import CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
import CannasHarness.Chapter29LiteralBookCanonicalActiveLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookFaceIntegralIntersection

open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookMarkIntegralSplit
open CannasHarness.Chapter29LiteralBookCanonicalActiveLattice
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient

variable {K F : Type}

/-- The real covector with the same actual integer readout coefficients,
not a supplied extension over a possibly different real lattice. -/
def literalBookExtendIntegerCovector [Fintype K] (f : (K → ℤ) →ₗ[ℤ] ℤ) : (K → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact (LinearEquiv.piRing ℝ ℝ K ℝ).symm (fun k => ((LinearEquiv.piRing ℤ ℤ K ℤ f) k : ℝ))

theorem literalBookExtendIntegerCovector_cast [Fintype K] (f : (K → ℤ) →ₗ[ℤ] ℤ) (z : K → ℤ) :
    literalBookExtendIntegerCovector f (literalBookPeriodCast K z) = (f z : ℝ) := by
  classical
  let d := LinearEquiv.piRing ℤ ℤ K ℤ f
  have hd : (LinearEquiv.piRing ℤ ℤ K ℤ).symm d = f :=
    (LinearEquiv.piRing ℤ ℤ K ℤ).symm_apply_apply f
  have hf : f z = ∑ k, z k * d k := by
    rw [← hd,LinearEquiv.piRing_symm_apply]
    simp only [smul_eq_mul]
  change (LinearEquiv.piRing ℝ ℝ K ℝ).symm (fun k => (d k : ℝ))
    (fun k : K => (z k : ℝ)) = (f z : ℝ)
  rw [hf,LinearEquiv.piRing_symm_apply,Int.cast_sum]
  simp only [smul_eq_mul, Int.cast_mul]

variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "L" => literalBookCanonicalLattice normal bound rows q
local notation "N" => literalBookCanonicalInclusion normal bound rows q
local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Breal" => literalBookActiveRealMap normal bound rows q
local notation "C" => literalBookPeriodCast K

theorem literalBookIntegralCombination_cast (f : A → ℤ) :
    C (N f) = Breal (fun a => (f a : ℝ)) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  rw [literalBookCanonicalInclusion_apply,literalBookActiveRealMap_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  funext k
  change (((f a) • (normal a.val.val k) : ℤ) : ℝ) = (f a : ℝ) • (normal a.val.val k : ℝ)
  simp only [smul_eq_mul,Int.cast_mul]

theorem literalBookFaceIntegral_mem_imp_real {z : K → ℤ} (hz : z ∈ L) : C z ∈ W := by
  obtain ⟨f,rfl⟩ := hz
  exact ⟨fun a => (f a : ℝ),(literalBookIntegralCombination_cast normal bound rows q f).symm⟩

variable [Fintype K]
variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "SB" => literalBookMarkCoefficientSplit normal bound rows q B idx hIdx hRow hActive hCover

include B hIdx hRow hActive hCover in
/-- The integral intersection is forced by the original complete
lattice basis. Extend its actual complement readouts over ℝ and use
their vanishing on each exact original active normal. -/
theorem literalBookFaceIntegral_mem_iff_real (z : K → ℤ) :
    z ∈ L ↔ C z ∈ W := by
  constructor
  · exact literalBookFaceIntegral_mem_imp_real normal bound rows q
  · rintro ⟨u,hu⟩
    apply (literalBookMark_mem_canonical_iff normal bound rows q B idx hIdx hRow hActive hCover z).mpr
    funext j
    let p : (K → ℤ) →ₗ[ℤ] (J → ℤ) :=
      (LinearMap.snd ℤ (A → ℤ) (J → ℤ)).comp (SB).toLinearMap
    let f : (K → ℤ) →ₗ[ℤ] ℤ := (LinearMap.proj j).comp p
    let g := literalBookExtendIntegerCovector f
    have hg (v : K → ℤ) : g (C v) = (f v : ℝ) := literalBookExtendIntegerCovector_cast f v
    have hnormal (a : A) : g (fun k : K ↦ (normal a.val.val k : ℝ)) = 0 := by
      change g (C (normal a.val.val)) = 0
      rw [hg]
      change (((SB (normal a.val.val)).2 j : ℤ) : ℝ) = 0
      rw [literalBookMarkCoefficientSplit_normal_complement,Int.cast_zero]
    have hzero : g (Breal u) = 0 := by
      classical
      letI : Fintype A := Fintype.ofFinite A
      rw [literalBookActiveRealMap_apply]
      simp only [map_sum,map_smul,hnormal,smul_zero,Finset.sum_const_zero]
    have hz : (f z : ℝ) = 0 := by rw [← hg,← hu,hzero]
    change f z = 0
    exact_mod_cast hz

#print axioms literalBookExtendIntegerCovector_cast
#print axioms literalBookIntegralCombination_cast
#print axioms literalBookFaceIntegral_mem_imp_real
#print axioms literalBookFaceIntegral_mem_iff_real
end CannasHarness.Chapter29LiteralBookFaceIntegralIntersection
