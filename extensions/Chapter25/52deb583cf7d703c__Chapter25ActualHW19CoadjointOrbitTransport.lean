import CannasHarness.Chapter25ActualHW19CoadjointOrbitAction

/-! Actual equivariance on the original native orbit and native Lie
algebra. The adjoint preserves the bracket by differentiating the
group-conjugation identity, using the exact HW17 (1) derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff CannasHarness.Smooth.Ch22HW17.NativeGroup
open Function
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]
local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" ξ "]" => NativeCoadjointOrbit (G := G) I ξ
local notation "R[" ξ "]" => OrbitHorzAt I ξ (1 : G)
local notation "J[" ξ "]" => 𝓘(ℝ,R[ξ])
local notation "Jᴱ" => 𝓘(ℝ,E)
local notation "Jᵛ" => 𝓘(ℝ,E →L[ℝ] E)
local notation "𝔤" => GroupLieAlgebra I G

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem actualBookFixedAdjointOrbit_smooth (Y : E) :
    ContMDiff I Jᴱ ∞ (fun b : G => actualAdjoint I b Y) :=
  (actualAdjoint_smooth (G := G) I).clm_apply contMDiff_const

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem actualBookFixedAdjointOrbit_derivative (X Y : 𝔤) :
    (show E from mfderiv I Jᴱ (fun b : G => actualAdjoint I b Y) 1 X) =
      actualAdjointDerivative I X Y := by
  let A := actualAdjoint (G := G) I
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E Y
  have hA := (actualAdjoint_smooth (G := G) I).mdifferentiableAt (x := (1 : G)) (by simp)
  have he := (ev.hasFDerivAt (x := A (1 : G))).hasMFDerivAt
  have h := mfderiv_comp (1 : G) he.mdifferentiableAt hA
  rw [he.mfderiv] at h
  exact congrArg (fun L : E →L[ℝ] E => L X) h

omit [FiniteDimensional ℝ E] in
/-- The actual derivative of conjugation respects the native bracket
for every element of the Lie group, not just its identity component. -/
theorem actualBookAdjoint_preservesBracket (a : G) (X Y : 𝔤) :
    actualAdjoint I a (show E from (⁅X,Y⁆ : 𝔤)) =
      (show E from (⁅(show 𝔤 from actualAdjoint I a X),(show 𝔤 from actualAdjoint I a Y)⁆ : 𝔤)) := by
  let A := actualAdjoint I a
  let f : G → E := fun b => actualAdjoint I b Y
  let t : G → E := fun b => actualAdjoint I b (A Y)
  let C : G → G := actualConjugation a
  have hEq : A ∘ f = t ∘ C := by
    funext b
    have h₀ : C b * a = a*b := by simp [C,actualConjugation,mul_assoc]
    change actualAdjoint I a (actualAdjoint I b Y) =
      actualAdjoint I (C b) (actualAdjoint I a Y)
    calc
      _ = actualAdjoint I (a*b) Y := by rw [actualAdjoint_mul]; rfl
      _ = actualAdjoint I (C b * a) Y := by rw [h₀]
      _ = _ := by rw [actualAdjoint_mul]; rfl
  have hF : MDifferentiableAt I Jᴱ f (1 : G) :=
    (actualBookFixedAdjointOrbit_smooth I Y).mdifferentiableAt (by simp)
  have hA : HasMFDerivAt Jᴱ Jᴱ A (f 1) A := A.hasFDerivAt.hasMFDerivAt
  have hC : MDifferentiableAt I I C (1 : G) :=
    (actualConjugation_smooth I a).mdifferentiableAt (by simp)
  have h₀ : C (1 : G) = 1 := actualConjugation_one a
  have ht : MDifferentiableAt I Jᴱ t (1 : G) :=
    (actualBookFixedAdjointOrbit_smooth I (A Y)).mdifferentiableAt (by simp)
  have hLeft := mfderiv_comp (1 : G) hA.mdifferentiableAt hF
  rw [hA.mfderiv] at hLeft
  have hRight := mfderiv_comp_of_eq ht hC h₀
  rw [h₀] at hRight
  have hD := hLeft.symm.trans
    ((congrArg (fun s : G → E => (show E →L[ℝ] E from mfderiv I Jᴱ s 1)) hEq).trans hRight)
  have h := congrArg (fun L : E →L[ℝ] E => L X) hD
  change A (mfderiv I Jᴱ (fun b : G => actualAdjoint I b Y) 1 X) =
    mfderiv I Jᴱ (fun b : G => actualAdjoint I b (A Y)) 1 (A X) at h
  have hL := actualBookFixedAdjointOrbit_derivative I X Y
  have hR := actualBookFixedAdjointOrbit_derivative I (show 𝔤 from A X) (show 𝔤 from A Y)
  have h' := (congrArg A hL).symm.trans (h.trans hR)
  exact (congrArg A (homework17_1_actual_adjoint_generator I X Y)).symm.trans
    (h'.trans (homework17_1_actual_adjoint_generator I (show 𝔤 from A X) (show 𝔤 from A Y)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem actualBookAdjoint_inv_apply (a : G) (X : E) :
    actualAdjoint I a⁻¹ (actualAdjoint I a X) = X := by
  have h := actualAdjoint_mul I a⁻¹ a
  rw [inv_mul_cancel,actualAdjoint_one] at h
  exact congrArg (fun A : E →L[ℝ] E => A X) h.symm

theorem actualBookCoadjointAct_at_param_smooth (ξ : D) (a : G) :
    ContMDiff J[ξ] J[ξ] ∞ (actualBookCoadjointOrbitAct I ξ a) :=
  (actualBookCoadjointOrbitAct_smooth I ξ).comp (contMDiff_const.prodMk contMDiff_id)

theorem actualBookCoadjointAct_at_point_smooth (ξ : D) (q : Q[ξ]) :
    ContMDiff I J[ξ] ∞ (fun a : G => actualBookCoadjointOrbitAct I ξ a q) :=
  (actualBookCoadjointOrbitAct_smooth I ξ).comp (contMDiff_id.prodMk contMDiff_const)

/-- Each native tangent generator is transported by the derivative of
the literal orbit action, with the exact actual adjoint direction. -/
theorem actualBookCoadjointAct_generator_transport (ξ : D) (a : G) (q : Q[ξ]) (X : 𝔤) :
    mfderiv J[ξ] J[ξ] (actualBookCoadjointOrbitAct I ξ a) q
        (actualBookCoadjointOrbitGenerator I ξ q X) =
      actualBookCoadjointOrbitGenerator I ξ (actualBookCoadjointOrbitAct I ξ a q)
        (actualAdjoint I a X) := by
  let A := actualBookCoadjointOrbitAct I ξ a
  let f : G → Q[ξ] := fun b => actualBookCoadjointOrbitAct I ξ b q
  let t : G → Q[ξ] := fun b => actualBookCoadjointOrbitAct I ξ b (A q)
  let C : G → G := actualConjugation a
  have hEq : A ∘ f = t ∘ C := by
    funext b
    have h₀ : C b * a = a*b := by simp [C,actualConjugation,mul_assoc]
    change actualBookCoadjointOrbitAct I ξ a (actualBookCoadjointOrbitAct I ξ b q) =
      actualBookCoadjointOrbitAct I ξ (C b) (actualBookCoadjointOrbitAct I ξ a q)
    rw [←actualBookCoadjointOrbitAct_mul,←actualBookCoadjointOrbitAct_mul,h₀]
  have hF : MDifferentiableAt I J[ξ] f (1 : G) :=
    (actualBookCoadjointAct_at_point_smooth I ξ q).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt J[ξ] J[ξ] A q :=
    (actualBookCoadjointAct_at_param_smooth I ξ a).mdifferentiableAt (by simp)
  have hF₀ : f (1 : G) = q := actualBookCoadjointOrbitAct_one I ξ q
  have hC : MDifferentiableAt I I C (1 : G) :=
    (actualConjugation_smooth I a).mdifferentiableAt (by simp)
  have hC₀ : C (1 : G) = 1 := actualConjugation_one a
  have ht : MDifferentiableAt I J[ξ] t (1 : G) :=
    (actualBookCoadjointAct_at_point_smooth I ξ (A q)).mdifferentiableAt (by simp)
  have hL := mfderiv_comp_of_eq hA hF hF₀
  rw [hF₀] at hL
  have hR := mfderiv_comp_of_eq ht hC hC₀
  rw [hC₀] at hR
  have hD := hL.symm.trans
    ((congrArg (fun s : G → Q[ξ] => (show E →L[ℝ] R[ξ] from mfderiv I J[ξ] s 1))
      hEq).trans hR)
  exact congrArg (fun L : E →L[ℝ] R[ξ] => L X) hD

#print axioms actualBookFixedAdjointOrbit_derivative
#print axioms actualBookAdjoint_preservesBracket
#print axioms actualBookAdjoint_inv_apply
#print axioms actualBookCoadjointAct_generator_transport
end CannasHarness.Smooth.Ch22HW17.NativeGroup
