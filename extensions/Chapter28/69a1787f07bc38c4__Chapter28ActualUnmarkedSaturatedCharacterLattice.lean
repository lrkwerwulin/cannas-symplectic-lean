import CannasHarness.Chapter28ActualUnmarkedFullLineCharacterJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
namespace CannasHarness.Chapter28ActualUnmarkedSaturatedCharacterLattice
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase

/-- Pointwise original integer inclusion, now as a true ℤ-linear map. -/
def actualPeriodIntegerEmbedding (I : Type) : (I → ℤ) →ₗ[ℤ] (I → ℝ) where
  toFun := realIntegerLatticePoint
  map_add' x y := by
    funext i
    exact Int.cast_add (x i) (y i)
  map_smul' n x := by
    funext i
    change (((n • x) i : ℤ) : ℝ) = (n • realIntegerLatticePoint x) i
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_id]
    rfl

theorem actualPeriodIntegerEmbedding_injective (I : Type) :
    Injective (actualPeriodIntegerEmbedding I) :=
  actualWeightIntegerCast_injective (I := I)

variable {N K : Type} [Fintype N]
local notation "G" => (N → Circle)

/-- Literal full-line lattice L ∩ ℤᴺ, not the image of a chosen
integer array and not an abstract lattice with the same rank. -/
def actualUnmarkedSaturatedLattice (H : Subgroup G) : Submodule ℤ (N → ℤ) :=
  ((ActualUnmarkedFullLine H).restrictScalars ℤ).comap (actualPeriodIntegerEmbedding N)

theorem actualUnmarkedSaturatedLattice_mem
    (H : Subgroup G) (z : N → ℤ) :
    z ∈ actualUnmarkedSaturatedLattice H ↔
      realIntegerLatticePoint z ∈ ActualUnmarkedFullLine H := Iff.rfl

/-- In the ambient integer lattice, membership after a nonzero
integer multiple forces actual membership before that multiple. -/
theorem actualUnmarkedSaturatedLattice_is_saturated
    (H : Subgroup G) (z : N → ℤ) (m : ℤ) (hm : m ≠ 0)
    (h : m • z ∈ actualUnmarkedSaturatedLattice H) :
    z ∈ actualUnmarkedSaturatedLattice H := by
  let L := ActualUnmarkedFullLine H
  let j := actualPeriodIntegerEmbedding N
  change j (m • z) ∈ L at h
  change j z ∈ L
  have hh : (m : ℝ) • j z ∈ L := by
    rw [Int.cast_smul_eq_zsmul,← map_smul]
    exact h
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  simpa only [smul_smul,inv_mul_cancel₀ hmR,one_smul] using L.smul_mem (m : ℝ)⁻¹ hh

/-- Canonical inclusion of the actual integral points into the true
real line space. No selection of primitive columns is used. -/
def actualUnmarkedSaturatedLatticeRealInclusion (H : Subgroup G) :
    actualUnmarkedSaturatedLattice H →ₗ[ℤ] ActualUnmarkedFullLine H where
  toFun z := ⟨realIntegerLatticePoint z.val,z.property⟩
  map_add' x y := Subtype.ext ((actualPeriodIntegerEmbedding N).map_add x.val y.val)
  map_smul' m x := Subtype.ext ((actualPeriodIntegerEmbedding N).map_smul m x.val)

theorem actualUnmarkedSaturatedLatticeRealInclusion_injective (H : Subgroup G) :
    Injective (actualUnmarkedSaturatedLatticeRealInclusion H) := by
  intro z w h
  exact Subtype.ext (actualWeightIntegerCast_injective (congrArg Subtype.val h))

/-- Whole-line kernel equals the literal integral intersection;
period one refers to the actual ambient stock torus. -/
theorem actualUnmarkedFullLine_period_eq_one_iff_integral
    (H : Subgroup G) (v : ActualUnmarkedFullLine H) :
    actualUnmarkedFullLinePeriod H v = 1 ↔
      ∃ z : actualUnmarkedSaturatedLattice H, actualUnmarkedSaturatedLatticeRealInclusion H z = v := by
  rw [actualUnmarkedFullLinePeriod_eq_one_iff,actualPeriod_one_iff_integral]
  constructor
  · rintro ⟨z,hz⟩
    have hL : z ∈ actualUnmarkedSaturatedLattice H :=
      (actualUnmarkedSaturatedLattice_mem H z).mpr (hz.symm ▸ v.property)
    exact ⟨⟨z,hL⟩,Subtype.ext hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z.val,congrArg Subtype.val hz⟩

/-- Actual faithful characters make the ambient real coordinate v
integral exactly when its real character coordinate Bv is integral.
This uses the true torus periods in both groups. -/
theorem actualUnmarkedSaturatedCharacterCoords_integral_iff
    (H : Subgroup G) (B : ActualUnmarkedFullLine H ≃ₗ[ℝ] (K → ℝ))
    (φ : K → H →* Circle) (hFaith : Injective (fun (h : H) (j : K) ↦ φ j h))
    (hPort : ∀ (v : ActualUnmarkedFullLine H) (j : K),
      φ j (actualUnmarkedFullLinePeriod H v) = periodOneCircle (B v j))
    (v : ActualUnmarkedFullLine H) :
    (∃ z : actualUnmarkedSaturatedLattice H, actualUnmarkedSaturatedLatticeRealInclusion H z = v)
      ↔ ∃ y : K → ℤ, realIntegerLatticePoint y = B v := by
  let Φ (h : H) (j : K) : Circle := φ j h
  have hΦ : Φ (actualUnmarkedFullLinePeriod H v) = actualTorusPeriodization (B v) := funext (hPort v)
  have h1 : Φ 1 = 1 := funext (fun j ↦ map_one (φ j))
  rw [←actualUnmarkedFullLine_period_eq_one_iff_integral,←actualPeriod_one_iff_integral,←hΦ]
  constructor
  · intro h
    rw [h,h1]
  · intro h
    exact hFaith (h.trans h1.symm)

/-- Restrict the actual real equivalence to the actual saturated
integral lattice. Both forward and inverse lift retain their literal
ambient values; this is not an integer inverse of the finite cover. -/
theorem exists_actualUnmarkedSaturatedCharacterLatticeEquiv
    (H : Subgroup G) (B : ActualUnmarkedFullLine H ≃ₗ[ℝ] (K → ℝ))
    (φ : K → H →* Circle) (hFaith : Injective (fun (h : H) (j : K) ↦ φ j h))
    (hPort : ∀ (v : ActualUnmarkedFullLine H) (j : K),
      φ j (actualUnmarkedFullLinePeriod H v) = periodOneCircle (B v j)) :
    ∃ C : actualUnmarkedSaturatedLattice H ≃ₗ[ℤ] (K → ℤ),
      (∀ z : actualUnmarkedSaturatedLattice H,
        realIntegerLatticePoint (C z) = B (actualUnmarkedSaturatedLatticeRealInclusion H z)) ∧
      ∀ y : K → ℤ,
        actualUnmarkedSaturatedLatticeRealInclusion H (C.symm y) = B.symm (realIntegerLatticePoint y) := by
  let Λ := actualUnmarkedSaturatedLattice H
  let j := actualUnmarkedSaturatedLatticeRealInclusion H
  let e := actualPeriodIntegerEmbedding K
  let R : Λ →ₗ[ℤ] (K → ℝ) := (B.toLinearMap.restrictScalars ℤ).comp j
  have hI (v : ActualUnmarkedFullLine H) :
      (∃ z : Λ,j z = v) ↔ ∃ y : K → ℤ, e y = B v :=
    actualUnmarkedSaturatedCharacterCoords_integral_iff H B φ hFaith hPort v
  have hY (z : Λ) : ∃ y : K → ℤ, e y = R z := (hI (j z)).mp ⟨z,rfl⟩
  choose q hq using hY
  have hEinj : Injective e := actualPeriodIntegerEmbedding_injective K
  let Q : Λ →ₗ[ℤ] (K → ℤ) :=
    { toFun := q
      map_add' := by
        intro x y
        apply hEinj
        rw [e.map_add,hq (x+y),hq x,hq y,R.map_add]
      map_smul' := by
        intro m x
        apply hEinj
        rw [RingHom.id_apply,e.map_smul,hq (m • x),hq x,R.map_smul] }
  have hQ : Injective Q := by
    intro x y h
    apply (actualUnmarkedSaturatedLatticeRealInclusion_injective H)
    apply B.injective
    exact (hq x).symm.trans ((congrArg e h).trans (hq y))
  have hS : Surjective Q := by
    intro y
    let v := B.symm (e y)
    obtain ⟨x,hx⟩ := (hI v).mpr ⟨y,(B.apply_symm_apply (e y)).symm⟩
    refine ⟨x,hEinj ?_⟩
    change e (q x) = e y
    rw [hq]
    change B (j x) = e y
    rw [hx,B.apply_symm_apply]
  let C := LinearEquiv.ofBijective Q ⟨hQ,hS⟩
  have hFor (z : Λ) : e (C z) = B (j z) := hq z
  refine ⟨C,hFor,fun y ↦ B.injective ?_⟩
  rw [← hFor (C.symm y),C.apply_symm_apply,B.apply_symm_apply]
  rfl

#print axioms actualPeriodIntegerEmbedding_injective
#print axioms actualUnmarkedSaturatedLattice_mem
#print axioms actualUnmarkedSaturatedLattice_is_saturated
#print axioms actualUnmarkedFullLine_period_eq_one_iff_integral
#print axioms actualUnmarkedSaturatedCharacterCoords_integral_iff
#print axioms exists_actualUnmarkedSaturatedCharacterLatticeEquiv
end CannasHarness.Chapter28ActualUnmarkedSaturatedCharacterLattice
