import CannasHarness.CodexAIGCChapter30CircleLocalCurvature

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open Set

namespace CannasHarness.Smooth.Ch30Chern

variable {E P F B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ B] [IsManifold 𝓘(ℝ,E) ∞ P]
  {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P} {π : P → B}
  {ι : Type*} {C : ι → PrincipalChart (F := F) act π}

/-- The three components of the fixed-cover total cochain equation
\(D(a+f)=\beta+c\), with \(D=\delta+(-1)^p d\).
The component order is bidegrees (0,2), (1,1), (2,0).
Here all identities are restricted to their genuine overlaps. -/
theorem principalConnection_totalDegreeTwo_components
    (h : IsPrincipalBundle (F := F) act π) (f : RealTransitionLifts C)
    (α : Form E P 1) (hα : α.IsSmooth)
    (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : P, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
        (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0 (1 : ℝ)) = 1)
    (β : Form F B 2) (hβ : Form.exteriorDerivative α = Form.pullback π β) :
    let a : ι → Form F B 1 := fun i => Form.pullback (C i).section α
    (∀ i (x : (C i).patch), Form.exteriorDerivative (a i) x = β x) ∧
    (∀ i j (x : ↥((C i).patch ∩ (C j).patch)),
      a j x - a i x - scalarDifferentialForm (f.coeff i j) x = 0) ∧
    (∀ i j k (x : triple (chartPatches C) i j k),
      f.coeff j k x - f.coeff i k x + f.coeff i j x =
        ((principalIntegerCechCocycle h f).coeff i j k x : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i x
    exact principalConnection_localCurvature h (C i) α hα β hβ x x.property
  · intro i j x
    rw [principalConnection_pullbackDifference h f α hi hn i j x x.property, sub_self]
  · intro i j k x
    exact (integerDefect_cast h f i j k x x.property).symm

#print axioms principalConnection_totalDegreeTwo_components

end CannasHarness.Smooth.Ch30Chern
