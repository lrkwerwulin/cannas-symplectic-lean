import CannasHarness.Chapter25ActualHW19CoadjointKksBundle
import CannasHarness.Chapter25ActualHW19CoadjointOrbitTransport

/-! Cannas Homework 19 (3). The literal dual-valued inclusion is the
positive-convention moment map for the actual smooth coadjoint orbit
action on its actual KKS symplectic manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff CannasHarness.Smooth.Ch22HW17.NativeGroup
open Function ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

section NativeOrbit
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

private theorem nativeOrbitPullback_eval (ξ : D) (f : Q[ξ] → Q[ξ]) (A : Form R[ξ] Q[ξ] 2)
    (q : Q[ξ]) (u v : R[ξ]) :
    Form.eval₂ (Form.pullback f A) q u v =
      Form.eval₂ A (f q) (mfderiv J[ξ] J[ξ] f q u) (mfderiv J[ξ] J[ξ] f q v) := by
  simp only [Form.eval₂,Form.pullback,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (A (f q))
  funext i
  fin_cases i <;> rfl

/-- Full, pointwise preservation of the actual native KKS form for
every group element, including disconnected components. -/
theorem actualBookCoadjointOrbit_preservesKks (ξ : D) (a : G) :
    Form.pullback (actualBookCoadjointOrbitAct I ξ a) (actualBookOrbitKksSymplectic I ξ).form =
      (actualBookOrbitKksSymplectic I ξ).form := by
  let W : Form R[ξ] Q[ξ] 2 := (actualBookOrbitKksSymplectic (G := G) I ξ).form
  let A := actualBookCoadjointOrbitAct I ξ a
  have h (q : Q[ξ]) (u v : R[ξ]) : Form.eval₂ (Form.pullback A W) q u v =
      Form.eval₂ W q u v := by
    obtain ⟨X,rfl⟩ := actualBookCoadjointOrbitGenerator_surjective I ξ q u
    obtain ⟨Y,rfl⟩ := actualBookCoadjointOrbitGenerator_surjective I ξ q v
    let X' : 𝔤 := actualAdjoint I a X
    let Y' : 𝔤 := actualAdjoint I a Y
    have hP := nativeOrbitPullback_eval (G := G) I ξ A W q
      (actualBookCoadjointOrbitGenerator I ξ q X) (actualBookCoadjointOrbitGenerator I ξ q Y)
    have h₁ := congrArg₂ (fun x y : R[ξ] => Form.eval₂ W (A q) x y)
      (actualBookCoadjointAct_generator_transport I ξ a q X)
      (actualBookCoadjointAct_generator_transport I ξ a q Y)
    have h₂ := actualBookOrbitKksSymplectic_generators I ξ (A q) X' Y'
    have h₃ := actualBookOrbitKksSymplectic_generators I ξ q (show 𝔤 from X) (show 𝔤 from Y)
    have hV := congrArg (fun L : D => L (show E from (⁅X',Y'⁆ : 𝔤)))
      (actualBookCoadjointOrbitAct_value I ξ a q)
    have hAd : actualAdjoint I a⁻¹ (show E from (⁅X',Y'⁆ : 𝔤)) =
        (show E from (⁅(show 𝔤 from X),(show 𝔤 from Y)⁆ : 𝔤)) :=
      (congrArg (actualAdjoint I a⁻¹) (actualBookAdjoint_preservesBracket I a X Y).symm).trans
        (actualBookAdjoint_inv_apply I a (show E from (⁅(show 𝔤 from X),(show 𝔤 from Y)⁆ : 𝔤)))
    exact hP.trans (h₁.trans (h₂.trans (hV.trans
      ((congrArg (nativeOrbitValue I ξ q) hAd).trans h₃.symm))))
  funext q
  ext vs
  have hv : ![vs 0,vs 1] = vs := by
    funext i
    fin_cases i <;> rfl
  simpa only [Form.eval₂,hv] using h q (vs 0) (vs 1)

/-- The true scalar derivative of the inclusion is evaluation of the
true dual-valued tangent map, not an assigned momentum covector. -/
theorem actualBookOrbitValue_scalarDeriv (ξ : D) (q : Q[ξ]) (X : 𝔤) (u : R[ξ]) :
    (show ℝ from mfderiv J[ξ] Jᴿ (fun v : Q[ξ] => nativeOrbitValue I ξ v X) q u) =
      actualNativeOrbitValueDerivative I ξ q u X := by
  let μ := nativeOrbitValue (G := G) I ξ
  let ev : D →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hμ := (actualNativeOrbitValue_smooth I ξ).mdifferentiableAt (x := q) (by simp)
  have he := (ev.hasFDerivAt (x := μ q)).hasMFDerivAt
  have h := mfderiv_comp q he.mdifferentiableAt hμ
  rw [he.mfderiv] at h
  exact congrArg (fun A : R[ξ] →L[ℝ] ℝ => A u) h

/-- The printed positive Hamiltonian moment equation on every actual
point and tangent. The bracket has the book's stated order. -/
theorem actualBookCoadjointInclusion_hamiltonianEquation (ξ : D) (q : Q[ξ]) (X : 𝔤) (u : R[ξ]) :
    mfderiv J[ξ] Jᴿ (fun v : Q[ξ] => nativeOrbitValue I ξ v X) q u =
      Form.eval₂ (actualBookOrbitKksSymplectic I ξ).form q
        (actualBookCoadjointOrbitGenerator I ξ q X) u := by
  obtain ⟨Y,rfl⟩ := actualBookCoadjointOrbitGenerator_surjective I ξ q u
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  let q := nativeOrbitProjection (G := G) I ξ g
  let T := actualBookCoadjointOrbitGenerator I ξ q
  have he := actualBookOrbitValue_scalarDeriv I ξ q X (T Y)
  have ht := actualBookCoadjointOrbitGenerator_projection I ξ g
  have hv := congrArg (fun L : E →L[ℝ] R[ξ] => actualNativeOrbitValueDerivative I ξ q (L Y) X) ht
  have hd := congrArg (fun L : E →L[ℝ] D => L Y X)
    (actualNativeOrbitPointDerivative_transport I ξ g)
  have hOld := homework17_2_actual_coadjoint_generator I (actualCoadjoint I g ξ) Y X
  have hK := actualBookOrbitKksSymplectic_generators I ξ q X (show 𝔤 from Y)
  exact he.trans (hv.trans (hd.symm.trans (hOld.trans hK.symm)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem actualBookCoadjointInclusion_equivariant (ξ : D) (a : G) (q : Q[ξ]) (X : 𝔤) :
    nativeOrbitValue I ξ (actualBookCoadjointOrbitAct I ξ a q) X =
      nativeOrbitValue I ξ q (actualAdjoint I a⁻¹ X) :=
  congrArg (fun u : D => u X) (actualBookCoadjointOrbitAct_value I ξ a q)

/-- Homework 19 (3) on any finite-dimensional boundaryless native
real Lie group model, with the literal inclusion as moment map. -/
theorem homework19_3_actualCoadjointOrbitHamiltonian (ξ : D) :
    ContMDiff (I.prod J[ξ]) J[ξ] ∞
      (fun x : G × Q[ξ] => actualBookCoadjointOrbitAct I ξ x.1 x.2) ∧
    (∀ a : G, Form.pullback (actualBookCoadjointOrbitAct I ξ a)
      (actualBookOrbitKksSymplectic I ξ).form = (actualBookOrbitKksSymplectic I ξ).form) ∧
    ContMDiff J[ξ] Jᴰ ∞ (nativeOrbitValue (G := G) I ξ) ∧
    (∀ (q : Q[ξ]) (X : 𝔤) (u : R[ξ]),
      mfderiv J[ξ] Jᴿ (fun v : Q[ξ] => nativeOrbitValue I ξ v X) q u =
        Form.eval₂ (actualBookOrbitKksSymplectic I ξ).form q
          (actualBookCoadjointOrbitGenerator I ξ q X) u) ∧
    (∀ (a : G) (q : Q[ξ]) (X : 𝔤),
      nativeOrbitValue I ξ (actualBookCoadjointOrbitAct I ξ a q) X =
        nativeOrbitValue I ξ q (actualAdjoint I a⁻¹ X)) :=
  ⟨actualBookCoadjointOrbitAct_smooth I ξ,actualBookCoadjointOrbit_preservesKks I ξ,
    actualNativeOrbitValue_smooth I ξ,actualBookCoadjointInclusion_hamiltonianEquation I ξ,
    actualBookCoadjointInclusion_equivariant I ξ⟩
end NativeOrbit

section BookVectorAtlas
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ,E) ∞ G]
local notation "Jᴱ" => 𝓘(ℝ,E)
local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" ξ "]" => NativeCoadjointOrbit (G := G) Jᴱ ξ
local notation "R[" ξ "]" => OrbitHorzAt Jᴱ ξ (1 : G)

/-- For the book's vector atlas, the conclusion is exactly the same
project-wide native SmoothAction/IsMomentMap interface. -/
def actualBookCoadjointOrbitSmoothAction (ξ : D) : SmoothAction E G R[ξ] Q[ξ] where
  action := actualBookCoadjointOrbitAct Jᴱ ξ
  one := actualBookCoadjointOrbitAct_one Jᴱ ξ
  mul := actualBookCoadjointOrbitAct_mul Jᴱ ξ
  smooth := actualBookCoadjointOrbitAct_smooth Jᴱ ξ

theorem actualBookCoadjointOrbitInclusion_isMomentMap (ξ : D) :
    IsMomentMap (actualBookCoadjointOrbitSmoothAction (G := G) ξ)
      (actualBookOrbitKksSymplectic Jᴱ ξ) (nativeOrbitValue Jᴱ ξ) := by
  refine ⟨actualNativeOrbitValue_smooth Jᴱ ξ, ?_, ?_⟩
  · intro X q u
    exact actualBookCoadjointInclusion_hamiltonianEquation Jᴱ ξ q X u
  · intro a q X
    exact actualBookCoadjointInclusion_equivariant Jᴱ ξ a q X

theorem actualBookCoadjointOrbit_isHamiltonian (ξ : D) :
    (actualBookCoadjointOrbitSmoothAction (G := G) ξ).IsHamiltonian
      (actualBookOrbitKksSymplectic Jᴱ ξ) :=
  ⟨actualBookCoadjointOrbit_preservesKks Jᴱ ξ,_,actualBookCoadjointOrbitInclusion_isMomentMap ξ⟩
end BookVectorAtlas

#print axioms actualBookCoadjointOrbit_preservesKks
#print axioms actualBookOrbitValue_scalarDeriv
#print axioms actualBookCoadjointInclusion_hamiltonianEquation
#print axioms homework19_3_actualCoadjointOrbitHamiltonian
#print axioms actualBookCoadjointOrbitInclusion_isMomentMap
#print axioms actualBookCoadjointOrbit_isHamiltonian
end CannasHarness.Smooth.Ch22HW17.NativeGroup
