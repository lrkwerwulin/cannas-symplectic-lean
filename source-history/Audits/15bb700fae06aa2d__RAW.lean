import CannasHarness.Chapter26AlgebraicH2PrintedQuotient

/-! Independent forms of the author's low-degree descriptions on the quotient
of the literal all-degree Chevalley–Eilenberg complex. -/

open Set
namespace CannasHarness.Chapter26AlgebraicCELowRaw
open Chapter26AlgebraicCE

theorem raw_h1_annihilator (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    Nonempty ((Cohomology 𝔤 1) ≃ₗ[ℝ]
      (Submodule.span ℝ (range (fun p : 𝔤 × 𝔤 => ⁅p.1,p.2⁆))).dualAnnihilator) ∧
    (Subsingleton (Cohomology 𝔤 1) ↔
      Submodule.span ℝ (range (fun p : 𝔤 × 𝔤 => ⁅p.1,p.2⁆)) = ⊤) :=
  ⟨⟨cohomologyOneEquivAnnihilator⟩, cohomologyOne_subsingleton_iff_perfect⟩

theorem raw_h2_book_formulas (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    let v (x y : 𝔤) : Fin 2 → 𝔤 := Fin.cons x (fun _ => y)
    (∀ c : 𝔤 [⋀^Fin 2]→ₗ[ℝ] ℝ, delta 2 c = 0 ↔
      ∀ x y z, -c (v ⁅x,y⁆ z) + c (v ⁅x,z⁆ y) - c (v ⁅y,z⁆ x) = 0) ∧
    (∀ z : LinearMap.ker (delta 2 : (𝔤 [⋀^Fin 2]→ₗ[ℝ] ℝ) →ₗ[ℝ]
        (𝔤 [⋀^Fin 3]→ₗ[ℝ] ℝ)), classOf 2 z = 0 ↔
        ∃ b : 𝔤 →ₗ[ℝ] ℝ, ∀ x y, z.1 (v x y) = -b ⁅x,y⁆) ∧
    Nonempty ((Cohomology 𝔤 2) ≃ₗ[ℝ] PrintedH2 𝔤) := by
  refine ⟨fun c => ?_, cohomologyTwo_class_eq_zero_iff, ⟨cohomologyTwoEquivPrinted⟩⟩
  exact two_cycle_iff_printed c

end CannasHarness.Chapter26AlgebraicCELowRaw

#print axioms CannasHarness.Chapter26AlgebraicCELowRaw.raw_h1_annihilator
#print axioms CannasHarness.Chapter26AlgebraicCELowRaw.raw_h2_book_formulas
