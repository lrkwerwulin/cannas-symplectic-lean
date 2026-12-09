import CannasHarness.CodexAIGCChapter30CylinderSignedCoefficient
import CannasHarness.CodexAIGCUnnumbered17WedgeAssociativity

/-! Cannas da Silva §30.3, author PDF physical 203 / printed 195 b015–017.
The factorial of the native signed-shuffle wedge on the actual cylinder. -/
noncomputable section
open scoped Manifold ContDiff
open Set Equiv Module
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17WedgeCombinatorics

section Assembly
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n k l : ℕ}

private theorem wedge_add_l (b : Basis (Fin n) ℝ E)
    (A B : AlternatingFiber E k) (C : AlternatingFiber E l) :
    wedgeCAM b (A+B) C = wedgeCAM b A C + wedgeCAM b B C :=
  map_add ((wedgeCAMCLM b).flip C) A B

private theorem wedge_add_r (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B C : AlternatingFiber E l) :
    wedgeCAM b A (B+C) = wedgeCAM b A B + wedgeCAM b A C :=
  map_add (wedgeCAMCLM b A) B C

private theorem wedge_smul_l (b : Basis (Fin n) ℝ E) (r : ℝ)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l) :
    wedgeCAM b (r • A) B = r • wedgeCAM b A B :=
  map_smul ((wedgeCAMCLM b).flip B) r A

private theorem wedge_zero_r (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E k) :
    wedgeCAM b A (0 : AlternatingFiber E l) = 0 :=
  map_zero (wedgeCAMCLM b A)

private theorem wedge_two_comm (b : Basis (Fin n) ℝ E) (A B : AlternatingFiber E 2) :
    wedgeCAM b A B = wedgeCAM b B A := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [wedgeCAM_gradedComm_apply]
  have he : v ∘ finCongr (Nat.add_comm 2 2) = v := rfl
  rw [he]
  have hs : ((-1 : ℤˣ) ^ ((2:ℕ)*2)) = 1 := by decide
  rw [hs, one_smul]

private theorem wedge_two_tail_swap (b : Basis (Fin n) ℝ E)
    (P : AlternatingFiber E k) (A B : AlternatingFiber E 2) :
    wedgeCAM b (wedgeCAM b P B) A = wedgeCAM b (wedgeCAM b P A) B := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [wedgeCAM_assoc_apply,wedgeCAM_assoc_apply,wedge_two_comm b B A]

private theorem wedge_two_tail_sqZero (b : Basis (Fin n) ℝ E)
    (P : AlternatingFiber E k) (B : AlternatingFiber E 2) (h : wedgeCAM b B B = 0) :
    wedgeCAM b (wedgeCAM b P B) B = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [wedgeCAM_assoc_apply,h,wedge_zero_r]
  rfl

/-- For the checked native shuffle wedge the coefficient of the
only surviving mixed factor is the number of slots, not a presumed binomial coefficient. -/
theorem fiberWedgePower_add_of_mixed_sqZero (b : Basis (Fin n) ℝ E)
    (A B : AlternatingFiber E 2) (h : wedgeCAM b B B = 0) (m : ℕ) :
    fiberWedgePower b (A+B) (m+1) =
      fiberWedgePower b A (m+1) +
      (↑(m+1) : ℝ) • wedgeCAM b (fiberWedgePower b A m) B := by
  induction m with
  | zero =>
    change wedgeCAM b (fiberWedgePower b (A+B) 0) (A+B) =
      wedgeCAM b (fiberWedgePower b A 0) A +
        (↑(0+1 : ℕ) : ℝ) • wedgeCAM b (fiberWedgePower b A 0) B
    have he : fiberWedgePower b (A+B) 0 = fiberWedgePower b A 0 := rfl
    rw [he,wedge_add_r]
    simp
  | succ m ih =>
    let P := fiberWedgePower b A m
    let Q := fiberWedgePower b A (m+1)
    let K := wedgeCAM b P B
    let t : ℝ := (m+1 : ℕ)
    have hQ : Q = wedgeCAM b P A := rfl
    have hK_A : wedgeCAM b K A = wedgeCAM b Q B := by
      rw [hQ]
      exact wedge_two_tail_swap b P A B
    have hK_B : wedgeCAM b K B = 0 := wedge_two_tail_sqZero b P B h
    change wedgeCAM b (fiberWedgePower b (A+B) (m+1)) (A+B) =
      wedgeCAM b Q A + (↑(m+1+1 : ℕ) : ℝ) • wedgeCAM b Q B
    rw [ih]
    change wedgeCAM b (Q + t • K) (A+B) = _
    rw [wedge_add_r,wedge_add_l,wedge_add_l,wedge_smul_l,wedge_smul_l,hK_A,hK_B,smul_zero,add_zero]
    rw [add_assoc]
    have ht : t + 1 = (↑(m+1+1 : ℕ) : ℝ) := by simp [t, Nat.cast_add]
    rw [← ht,add_smul,one_smul]

private theorem factorial_succ_div (m : ℕ) :
    ((↑(m+1).factorial : ℝ)⁻¹) * (↑(m+1) : ℝ) = (↑m.factorial : ℝ)⁻¹ := by
  have hf : (↑m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  have hs : (↑(m+1) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- Actual factorial cancellation after the base-rank and square-zero
conditions have been checked. This uses the same native wedge as V397. -/
theorem fiberWedgePower_normalized_single_mixed (b : Basis (Fin n) ℝ E)
    (A B : AlternatingFiber E 2) (m : ℕ)
    (hA : fiberWedgePower b A (m+1) = 0) (hB : wedgeCAM b B B = 0) :
    ((↑(m+1).factorial : ℝ)⁻¹) • fiberWedgePower b (A+B) (m+1) =
      ((↑m.factorial : ℝ)⁻¹) • wedgeCAM b (fiberWedgePower b A m) B := by
  rw [fiberWedgePower_add_of_mixed_sqZero b A B hB m,hA,zero_add,smul_smul,factorial_succ_div]

end Assembly

section Cylinder
variable {E F Z B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

local instance (priority := 10) cylFactorialCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  prodChartedSpace E Z ℝ ℝ

/-- Actual native cylinder wedge power divided by (m+1)!; the surviving
mixed term has positive orbit/time orientation and denominator m!. -/
theorem couplingForm_normalized_wedge {n s : ℕ} (b : Basis (Fin n) ℝ (E × ℝ))
    (c : Basis (Fin s) ℝ F) (π : Z → B)
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ π)
    (w : SymplecticForm F B) (α : Form E Z 1) (hα : α.IsSmooth)
    (β : Form F B 2) (hβ : Form.pullback π β = Form.exteriorDerivative α)
    (p : Z × ℝ) (m : ℕ) (hm : Module.finrank ℝ F = 2*m) :
    ((↑(m+1).factorial : ℝ)⁻¹) • fiberWedgePower b (couplingForm π w α p) (m+1) =
      ((↑m.factorial : ℝ)⁻¹) •
        wedgeCAM b (fiberWedgePower b (cylinderReducedFactor π w β p) m)
          (cylinderMixedFactor α p) := by
  obtain ⟨h,hA,hB⟩ := couplingForm_factors_vanish b c π hπ w α hα β hβ p m hm
  rw [h]
  exact fiberWedgePower_normalized_single_mixed b _ _ m hA hB

end Cylinder

#print axioms fiberWedgePower_add_of_mixed_sqZero
#print axioms fiberWedgePower_normalized_single_mixed
#print axioms couplingForm_normalized_wedge
end CannasHarness.Smooth.Ch30LocalDHDensity
