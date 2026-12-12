import CannasHarness.Chapter26ActualHW20RoundRestriction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Metric Set Module Manifold Complex
open scoped InnerProductSpace ContDiff Manifold
namespace CannasHomework20HopfIndependent
open CannasHarness.Smooth.Ch26HW20Hopf

local instance rawRealInner (n : ℕ) : InnerProductSpace ℝ (RoundC n) :=
  InnerProductSpace.rclikeToReal ℂ (RoundC n)
local instance rawRealDim (n : ℕ) :
    Fact (finrank ℝ (RoundC n) = (2*n+1)+1) := ⟨by
  rw [finrank_real_of_complex,finrank_euclideanSpace,Fintype.card_fin]; omega⟩

theorem raw_book_hw20_2_homogeneous_projected_mixed (n : ℕ) (z u v : RoundC n)
    (hz : z ≠ 0) :
    let g := (fun x : RoundC n => (Real.log (‖x‖^2) : ℂ))
    homogeneousBar z ![u] =
      (fderiv ℝ g z u + Complex.I*fderiv ℝ g z (Complex.I • u))/2 ∧
    homogeneousFS z ![u,v] = (Complex.I/2) *
      ((extDeriv homogeneousBar z ![u,v] +
        extDeriv homogeneousBar z ![Complex.I • u,Complex.I • v])/2) := by
  dsimp only
  refine ⟨homogeneousBar_is_delBar z u hz,?_⟩
  rw [homogeneousBar_extDeriv_type11 z u v hz]
  rw [homogeneousFS,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  ring

theorem raw_book_hw20_2_actual_sphere_form (n : ℕ) (p : BookRoundSphere n)
    (u v : TangentSpace (𝓡 (2*n+1)) p) :
    let D : TangentSpace (𝓡 (2*n+1)) p →L[ℝ] RoundC n := mfderiv (𝓡 (2*n+1)) 𝓘(ℝ,RoundC n)
      ((↑) : sphere (0 : RoundC n) 1 → RoundC n) p
    homogeneousFS (p : RoundC n) ![D u,D v] =
      ((∑ j : Fin (n+1),
        (((D u) j).re*((D v) j).im - ((D u) j).im*((D v) j).re) : ℝ) : ℂ) := by
  dsimp only
  let D := bookSphereInclD n p
  have h : D ∘ ![u,v] = ![D u,D v] := by funext i; fin_cases i <;> rfl
  have hR := homework20_2_actual_ambient_restriction n p u v
  change homogeneousFS (p : RoundC n) (D ∘ ![u,v]) = _ at hR
  rw [h] at hR
  exact hR

theorem raw_book_hw20_2_printed_moment_zero (n : ℕ) (z : RoundC n) :
    (-(1/2:ℝ) * ‖z‖^2 + 1/2 = 0) ↔ z ∈ sphere (0 : RoundC n) 1 :=
  bookRoundMoment_zero_iff n z

#print axioms raw_book_hw20_2_homogeneous_projected_mixed
#print axioms raw_book_hw20_2_actual_sphere_form
#print axioms raw_book_hw20_2_printed_moment_zero
end CannasHomework20HopfIndependent
