import CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase
import CannasHarness.Chapter28ActualFiniteKernelWeightSurjective

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module BigOperators
namespace CannasHarness.Chapter28ActualUnmarkedFullLineCharacterJet
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
open CannasHarness.Chapter28ActualFiniteKernelWeightSurjective
open CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase

variable {I K N : Type} [Fintype I] [Fintype K] [Fintype N]

/-- Exact real equivalence associated to the literal finite-kernel
square character array. No inverse matrix over ℤ is inferred. -/
def actualFiniteKernelWeightRealEquiv
    (A : Matrix K I ℤ) (hRank : Fintype.card I = Fintype.card K)
    (hFin : ((actualWeightPhaseHom A) ⁻¹' {1}).Finite) :
    (I → ℝ) ≃ₗ[ℝ] (K → ℝ) := by
  let R := actualIntegralCoordinateRealExtension A.mulVecLin
  have hI : Injective R := actualWeightReal_injective_of_finite_kernel A hFin
  have hd : finrank ℝ (I → ℝ) = finrank ℝ (K → ℝ) := by simpa using hRank
  exact LinearEquiv.ofBijective R ⟨hI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hI⟩

theorem actualFiniteKernelWeightRealEquiv_eval
    (A : Matrix K I ℤ) (hRank : Fintype.card I = Fintype.card K)
    (hFin : ((actualWeightPhaseHom A) ⁻¹' {1}).Finite) (x : I → ℝ) :
    actualFiniteKernelWeightRealEquiv A hRank hFin x = actualIntegralCoordinateRealExtension A.mulVecLin x :=
  rfl

omit [Fintype I] [Fintype K] in
/-- The signed native complex derivative along the true full-line
period path. The angular convention contributes exactly 2π i. -/
theorem actualUnmarkedFullLineCharacter_hasDerivAt
    (H : Subgroup (N → Circle)) (B : ActualUnmarkedFullLine H ≃ₗ[ℝ] (K → ℝ))
    (φ : K → H →* Circle)
    (hPort : ∀ (v : ActualUnmarkedFullLine H) (j : K),
      φ j (actualUnmarkedFullLinePeriod H v) = periodOneCircle (B v j))
    (v : ActualUnmarkedFullLine H) (j : K) :
    HasDerivAt (fun t : ℝ ↦ (φ j (actualUnmarkedFullLinePeriod H (t • v)) : ℂ))
      (((2 * Real.pi * B v j : ℝ) : ℂ) * Complex.I) 0 := by
  let d : ℂ := ((2 * Real.pi * B v j : ℝ) : ℂ) * Complex.I
  have hLinear : HasDerivAt (fun t : ℝ ↦ t • d) d 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const d
  have hExp : HasDerivAt (fun t : ℝ ↦ Complex.exp (t • d)) d 0 := by
    simpa only [zero_smul,Complex.exp_zero,one_mul] using hLinear.cexp
  have he : (fun t : ℝ ↦ (φ j (actualUnmarkedFullLinePeriod H (t • v)) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (t • d) := by
    funext t
    rw [hPort]
    change Complex.exp (((2 * Real.pi * B (t • v) j : ℝ) : ℂ) * Complex.I) = Complex.exp (t • d)
    rw [map_smul]
    congr 1
    simp only [d,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Algebra.smul_def]
    rw [show (algebraMap ℝ ℂ) t = (t : ℂ) from rfl]
    ring
  rw [he]
  exact hExp

/-- Transfer the genuine finite phase real map onto the actual
ambient full line. Its character readout is the BEFORE-period real
coordinate, not a reconstructed function of observed positions. -/
theorem exists_actualUnmarkedFullLineCharacterEquiv
    (H : Subgroup (N → Circle)) (a : I → N → ℤ) (f : (I → Circle) →* H)
    (he : ∀ t : I → Circle, (f t).val = actualIntegerArrayMonomial a t)
    (hi : LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i)))
    (hd : Fintype.card I = finrank ℝ (ActualUnmarkedFullLine H))
    (hf : (f ⁻¹' {1}).Finite)
    (φ : K → H →* Circle) (hFaith : Injective (fun (h : H) (j : K) ↦ φ j h))
    (A : Matrix K I ℤ) (hRank : Fintype.card I = Fintype.card K)
    (hRow : ∀ (j : K) (t : I → Circle), φ j (f t) = ∏ i : I, (t i)^(A j i)) :
    ∃ B : ActualUnmarkedFullLine H ≃ₗ[ℝ] (K → ℝ),
      (∀ x : I → ℝ, B (actualUnmarkedLinePhaseEquiv H a f he hi hd x) =
        actualIntegralCoordinateRealExtension A.mulVecLin x) ∧
      (∀ (v : ActualUnmarkedFullLine H) (j : K),
        φ j (actualUnmarkedFullLinePeriod H v) = periodOneCircle (B v j)) ∧
      ∀ (v : ActualUnmarkedFullLine H) (j : K),
        HasDerivAt (fun t : ℝ ↦ (φ j (actualUnmarkedFullLinePeriod H (t • v)) : ℂ))
          (((2 * Real.pi * B v j : ℝ) : ℂ) * Complex.I) 0 := by
  let D := actualUnmarkedLinePhaseEquiv H a f he hi hd
  let F (h : H) (j : K) : Circle := φ j h
  have hF1 : F 1 = 1 := funext (fun j ↦ map_one (φ j))
  have hEq (t : I → Circle) : F (f t) = actualWeightPhaseHom A t := funext (fun j ↦ hRow j t)
  have hFin : ((actualWeightPhaseHom A) ⁻¹' {1}).Finite := hf.subset (by
    intro t ht
    have h1 : actualWeightPhaseHom A t = 1 := ht
    exact hFaith ((hEq t).trans (h1.trans hF1.symm)))
  let R := actualFiniteKernelWeightRealEquiv A hRank hFin
  let B := D.symm.trans R
  have hx (x : I → ℝ) : B (D x) = actualIntegralCoordinateRealExtension A.mulVecLin x := by
    change R (D.symm (D x)) = _
    rw [D.symm_apply_apply,actualFiniteKernelWeightRealEquiv_eval]
  have hPort (v : ActualUnmarkedFullLine H) (j : K) :
      φ j (actualUnmarkedFullLinePeriod H v) = periodOneCircle (B v j) := by
    obtain ⟨x,rfl⟩ := D.surjective v
    rw [hx]
    change φ j (actualUnmarkedFullLinePeriod H (actualUnmarkedLinePhaseEquiv H a f he hi hd x)) = _
    rw [actualUnmarkedLinePhaseEquiv_period]
    exact (congrFun (hEq _) j).trans (congrFun (actualWeightPhaseHom_period A x) j)
  exact ⟨B,hx,hPort,actualUnmarkedFullLineCharacter_hasDerivAt H B φ hPort⟩

#print axioms actualFiniteKernelWeightRealEquiv_eval
#print axioms actualUnmarkedFullLineCharacter_hasDerivAt
#print axioms exists_actualUnmarkedFullLineCharacterEquiv
end CannasHarness.Chapter28ActualUnmarkedFullLineCharacterJet
