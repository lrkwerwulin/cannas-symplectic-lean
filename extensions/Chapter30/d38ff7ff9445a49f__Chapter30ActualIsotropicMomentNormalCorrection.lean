import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Actual finite-coordinate right-inverse correction for a regular
Hamiltonian torus model. The correction is a true continuous linear
map, not a choice of an isotropic complement supplied in the premise.
The theorem is pointwise and does not yet assert a smooth field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
noncomputable section
open Function
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [DecidableEq I]
local notation "V" => (I→ℝ)

/-- Central half-skew correction. In a real Hamiltonian calculation the
coefficient map is the native moment derivative and X is the true
torus generator map; the displayed pairing fixes the sign. The
normal right inverse is constructed, not postulated. -/
theorem actual_isotropic_moment_normal_right_inverse
    (B : E→L[ℝ](E→L[ℝ]ℝ)) (hSkew : ∀ u v : E, B u v= - B v u)
    (P : E→L[ℝ]V) (R X : V→L[ℝ]E)
    (hR : ∀ ξ : V, P (R ξ)=ξ) (hX : ∀ ξ : V, P (X ξ)=0)
    (hHam : ∀ (η : V) (v : E), B (X η) v=∑ i, η i*P v i) :
    ∃ Γ : V→L[ℝ]V,
      let N := R+X.comp Γ
      (∀ ξ : V, P (N ξ)=ξ) ∧
      (∀ ξ η : V, B (N ξ) (N η)=0) ∧
      (∀ ξ η : V, B (X η) (N ξ)=∑ i, η i*ξ i) := by
  let Γ : V→L[ℝ]V := ContinuousLinearMap.pi fun i =>
    (-(1/2) : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ (R (Pi.single i 1))).comp (B.comp R))
  let N := R+X.comp Γ
  have hΓ (ξ : V) (i : I) : Γ ξ i= (-(1/2) : ℝ)*B (R ξ) (R (Pi.single i 1)) := rfl
  have hN (ξ : V) : N ξ=R ξ+X (Γ ξ) := rfl
  have hSpan (η : V) : ∑ i, η i • Pi.single i (1:ℝ)=η := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hSum (ξ η : V) :
      B (R ξ) (R η)=∑ i, η i*B (R ξ) (R (Pi.single i 1)) := by
    calc
      _=B (R ξ) (R (∑ i, η i • Pi.single i (1:ℝ))) :=
        congrArg (fun v => B (R ξ) (R v)) (hSpan η).symm
      _=_ := by simp only [map_sum,map_smul,smul_eq_mul]
  have hPair (ξ η : V) : ∑ i, Γ ξ i*η i= (-(1/2) : ℝ)*B (R ξ) (R η) := by
    rw [hSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [hΓ]
    ring
  have hPN (ξ : V) : P (N ξ)=ξ := by rw [hN,map_add,hR,hX,add_zero]
  have hCross (ξ η : V) : B (X (Γ ξ)) (R η)= (-(1/2) : ℝ)*B (R ξ) (R η) := by
    rw [hHam,hR,hPair]
  have hXX (ξ η : V) : B (X ξ) (X η)=0 := by
    rw [hHam,hX]
    simp
  refine ⟨Γ,hPN,?_,fun ξ η => ?_⟩
  · intro ξ η
    change B (N ξ) (N η)=0
    rw [hN,hN,map_add]
    simp only [add_apply,map_add,hXX,add_zero]
    rw [hSkew (R ξ) (X (Γ η)),hCross,hCross,hSkew (R η) (R ξ)]
    ring
  · change B (X η) (N ξ)=_
    rw [hHam,hPN]

#print axioms actual_isotropic_moment_normal_right_inverse
end CannasHarness.Smooth.Ch30BookCircle
