import CannasHarness.Chapter27ActualToricIntegrableExercise

/-! Independent reading of both original §27.2 and Definition 18.10.
Use the actual moment evaluations and original tangent bundle in an
arbitrary positive rank. In particular no dense locus is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualToricIntegrability
open CannasHarness.Smooth.Ch27HW21Ineffective
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
namespace RawOriginalToricIntegrability
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "N" => Fin (n+1)
local notation "B" => CircleProductModel N
local notation "T" => (N → Circle)
local notation "C" => (B →L[ℝ] ℝ)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace (CircleProductModel (Fin (n+1))) (Fin (n+1) → Circle) :=
  standardCircleProductChartedSpace _

theorem rawOriginalToricSameSystemAndActualIntegrals [T2Space M] [ConnectedSpace M]
    (ψ : SmoothAction B T E M) (w : SymplecticForm E M) (μ : M → C)
    (hμ : IsMomentMap ψ w μ)
    (hEff : ∀ g : T, (∀ p : M, ψ.action g p = p) → g = 1)
    (hdim : 2*(n+1) = Module.finrank ℝ E) :
    let H (i : N) (p : M) := μ p (actualStockPeriodExponentialJet (Pi.single i (1:ℝ)))
    ∃ (S : HamiltonianSystem E M) (U : Set M) (X : N → SmoothVectorField E M),
      S.symplectic = w ∧ S.hamiltonian = H 0 ∧ IsOpen U ∧ Dense U ∧
      (∀ i, IsHamiltonianVectorField w (H i) (X i)) ∧
      (∀ i j p, Form.eval₂ w.form p ((X i).atPoint p) ((X j).atPoint p) = 0) ∧
      (∀ p ∈ U, LinearIndependent (M := E →ₗ[ℝ] ℝ) ℝ (fun i : N => (mfderiv IM IR (H i) p : E →L[ℝ] ℝ).toLinearMap)) ∧
      (∀ (i : N) (γ : ℝ → M) (a b s t : ℝ),
        IsMIntegralCurveOn (I := IM) γ (X 0).atPoint (Icc a b) →
        s ∈ Icc a b → t ∈ Icc a b → H i (γ s) = H i (γ t)) := by
  intro H
  obtain ⟨S,hS⟩ := actual_original_toric_moment_integrable_system ψ w μ hμ hEff hdim
  obtain ⟨U,hU,hD,hI⟩ := hS.independentOnOpenDense
  let X (i : N) := actualToricFundamentalField ψ (actualStockPeriodExponentialJet (Pi.single i (1:ℝ)))
  refine ⟨S,U,X,hS.sameForm,hS.first,hU,hD,hS.hamiltonianFields,hS.involutive,hI,?_⟩
  intro i γ a b s t hγ hs ht
  exact hS.firstIntegrals i γ a b hγ s hs t ht

/-- Independently evaluate the period-one two-coordinate native curve
for both choices of generator, at all times, with original conservation. -/
theorem rawToricRankTwoActualOrbit
    (ψ : SmoothAction (CircleProductModel (Fin 2)) (Fin 2 → Circle) E M)
    (w : SymplecticForm E M) (μ : M → (CircleProductModel (Fin 2) →L[ℝ] ℝ))
    (hμ : IsMomentMap ψ w μ) (i j : Fin 2) (p : M) :
    let x := Pi.single i (1:ℝ)
    let u := actualStockPeriodExponentialJet x
    let f : ℝ → M := fun t => ψ.action (fun k => Circle.exp (2*Real.pi*(t*x k))) p
    f 0 = p ∧ IsMIntegralCurve (I := IM) f (ψ.fundamental u) ∧
      ∀ t : ℝ, μ (f t) (actualStockPeriodExponentialJet (Pi.single j (1:ℝ))) =
        μ p (actualStockPeriodExponentialJet (Pi.single j (1:ℝ))) := by
  intro x u f
  have hf : f = actualToricOrbit ψ x p := rfl
  refine ⟨hf.symm ▸ actualToricOrbit_zero ψ x p,hf.symm ▸ actualToricOrbit_integralCurve ψ x p,?_⟩
  intro t
  exact congrArg (fun L : CircleProductModel (Fin 2) →L[ℝ] ℝ =>
    L (actualStockPeriodExponentialJet (Pi.single j (1:ℝ))))
      (actualToricMoment_constant_on_orbit ψ w μ hμ (fun k => Circle.exp (2*Real.pi*(t*x k))) p)

#print axioms rawOriginalToricSameSystemAndActualIntegrals
#print axioms rawToricRankTwoActualOrbit
end RawOriginalToricIntegrability
