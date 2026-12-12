import CannasHarness.Chapter25ActualHW19CoadjointInclusionMoment

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff CannasHarness.Smooth.Ch22HW17.NativeGroup
open Set Function CannasHarness.Smooth CannasHarness.Smooth.Ch22HW17.NativeGroup
namespace CannasHW19CoadjointOriginalGate

section General
variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]
local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" ξ "]" => NativeCoadjointOrbit (G := G) I ξ
local notation "R[" ξ "]" => OrbitHorzAt I ξ (1 : G)
local notation "J[" ξ "]" => 𝓘(ℝ,R[ξ])
local notation "Jᴰ" => 𝓘(ℝ,D)
local notation "Jᴿ" => 𝓘(ℝ,ℝ)
local notation "𝔤" => GroupLieAlgebra I G

omit [FiniteDimensional ℝ E] in
theorem book_hw19_coadjoint_infinitesimal_bracket_order [CompleteSpace E]
    (ξ : D) (X Y : 𝔤) :
    (show D from mfderiv I Jᴰ (fun g : G => actualCoadjoint I g ξ) (1 : G) X) Y =
      ξ (show E from (⁅Y,X⁆ : 𝔤)) :=
  homework17_2_actual_coadjoint_generator I ξ X Y

theorem book_hw19_actual_orbit_all_models (ξ : D) :
    let C := actualBookCoadjointOrbitAct (G := G) I ξ
    let W := (actualBookOrbitKksSymplectic (G := G) I ξ).form
    let j := nativeOrbitValue (G := G) I ξ
    range j = range (fun g : G => actualCoadjoint I g ξ) ∧ Injective j ∧
    W.IsSymplectic ∧ ContMDiff (I.prod J[ξ]) J[ξ] ∞ (fun gp : G × Q[ξ] => C gp.1 gp.2) ∧
    (∀ g, Form.pullback (C g) W = W) ∧
    (∀ (q : Q[ξ]) (X : 𝔤) (u : R[ξ]),
      mfderiv J[ξ] Jᴿ (fun p : Q[ξ] => j p X) q u =
        Form.eval₂ W q (mfderiv I J[ξ] (fun g => C g q) (1 : G) X) u) ∧
    (∀ (g : G) (q : Q[ξ]) (X : 𝔤), j (C g q) X = j q (actualAdjoint I g⁻¹ X)) :=
  ⟨nativeOrbitValue_range (G := G) I ξ,nativeOrbitValue_injective (G := G) I ξ,
    (actualBookOrbitKksSymplectic I ξ).isSymplectic,
    actualBookCoadjointOrbitAct_smooth I ξ,actualBookCoadjointOrbit_preservesKks I ξ,
    actualBookCoadjointInclusion_hamiltonianEquation I ξ,actualBookCoadjointInclusion_equivariant I ξ⟩
end General

section Book
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ,E) ∞ G]

theorem book_hw19_actual_inclusion_is_moment_map (ξ : E →L[ℝ] ℝ) :
    let A := actualBookCoadjointOrbitSmoothAction (G := G) ξ
    let Ω := actualBookOrbitKksSymplectic (G := G) 𝓘(ℝ,E) ξ
    let j := nativeOrbitValue (G := G) 𝓘(ℝ,E) ξ
    (∀ g h : G, j (A.action g (nativeOrbitProjection 𝓘(ℝ,E) ξ h)) =
      actualCoadjoint 𝓘(ℝ,E) (g*h) ξ) ∧
    A.IsHamiltonian Ω ∧ IsMomentMap A Ω j := by
  refine ⟨?_,actualBookCoadjointOrbit_isHamiltonian ξ,actualBookCoadjointOrbitInclusion_isMomentMap ξ⟩
  intro g h
  rfl
end Book

#print axioms book_hw19_coadjoint_infinitesimal_bracket_order
#print axioms book_hw19_actual_orbit_all_models
#print axioms book_hw19_actual_inclusion_is_moment_map
end CannasHW19CoadjointOriginalGate
