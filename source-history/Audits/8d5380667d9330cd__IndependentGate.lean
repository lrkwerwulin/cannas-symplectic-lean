import CannasHarness.Chapter08DarbouxComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Darboux81RawAudit
open Ch13RawTwoFormPairing Ch08NativeLinearDarboux Ch08PointRelativeMoser
open Ch08NativeConstantDarbouxChart Ch08DarbouxComplete

theorem raw_actual_linear (n : ℕ) (A : TwoForm (DarbouxModel n))
    (hnd : ∀ u,(∀ v,A ![u,v]=0)→u=0) :
    ∃ L : DarbouxModel n≃L[ℝ]DarbouxModel n,
      ∀u v,A ![u,v]=standardFormValue (L u) (L v):=actual_linear_darboux n A hnd

theorem raw_singleton_moser {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (w₀ w₁ : SymplecticForm E M) (p : M)
    (heq:w₀.form p=w₁.form p):
    ∃e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞,
      p∈e.source∩e.target ∧ e p=p ∧
      ∀x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x:=
  actual_point_relative_moser w₀ w₁ p heq

theorem raw_constant_true_symplectic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : TwoForm E) (hnd:∀u,(∀v,A ![u,v]=0)→u=0):
    Form.IsSymplectic (E := E) (M := E) (fun _=>A):=(constantSymplectic A hnd).isSymplectic

theorem raw_constructed_constant_chart {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (w : SymplecticForm E M) (p : M):
    ∃(A : TwoForm E),(∀u,(∀v,A ![u,v]=0)→u=0) ∧
      ∃r : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞,
        (chartAt E p) p∈r.source ∧ r ((chartAt E p) p)=p ∧
        ∀x∈r.source,Form.pullback (E := E) r w.form x=A:=actual_constant_chart w p

theorem raw_inverse_tensor {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (w : SymplecticForm E M) (A : TwoForm E)
    (r : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞)
    (hPB:∀y∈r.source,Form.pullback (E := E) r w.form y=A)
    (x : M) (hx:x∈r.target) (u v : E):
    Form.eval₂ w.form x u v=A ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) r.invFun x u,
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) r.invFun x v]:=inverse_constant_tensor w A r hPB x hx u v

theorem raw_affine_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E≃L[ℝ]E) (q x : E):
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (centeredLinear L q) x : E→L[ℝ]E)=L.toContinuousLinearMap:=
  centeredLinear_derivative L q x

/-- FULL literal historical original statement, expanded, with no
Darboux chart, Moser, basis, global topology or inverse premise. -/
theorem raw_literal_original_8_1 {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (DarbouxModel n) X] [IsManifold 𝓘(ℝ,DarbouxModel n) ∞ X]
    (w : SymplecticForm (DarbouxModel n) X):
    ∀p : X,∃e : OpenPartialHomeomorph X (DarbouxModel n),
      p∈e.source ∧ e p=0 ∧
      ContMDiffOn 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,DarbouxModel n) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,DarbouxModel n) ∞ e.symm e.target ∧
      ∀x∈e.source,∀u v : TangentSpace 𝓘(ℝ,DarbouxModel n) x,
        Form.eval₂ w.form x u v=standardFormValue
          (mfderiv 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,DarbouxModel n) e x u)
          (mfderiv 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,DarbouxModel n) e x v):=darboux_theorem_8_1 w

/-- The zero-dimensional original model is included, not omitted or
made to require a nonexistent positive-dimensional symplectic basis. -/
theorem raw_dimension_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace (DarbouxModel 0) X] [IsManifold 𝓘(ℝ,DarbouxModel 0) ∞ X]
    (w : SymplecticForm (DarbouxModel 0) X):darbouxStatement w:=darboux_theorem_8_1 w

#print axioms raw_actual_linear
#print axioms raw_singleton_moser
#print axioms raw_constant_true_symplectic
#print axioms raw_constructed_constant_chart
#print axioms raw_inverse_tensor
#print axioms raw_affine_derivative
#print axioms raw_literal_original_8_1
#print axioms raw_dimension_zero
end CannasHarness.Smooth.Darboux81RawAudit
