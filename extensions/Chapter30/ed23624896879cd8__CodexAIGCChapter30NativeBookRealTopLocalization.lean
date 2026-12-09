import CannasHarness.CodexAIGCChapter30NativeCompactInvariantMetric
import CannasHarness.CodexAIGCChapter30NativeCartanMovingComplexExact

/-! Public tensor real/imaginary projections of the literal frozen
book's closed Cartan chain. Reuse the actual public closed-coefficient
theorem; no complex Cartan closure is imposed separately on components. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000

noncomputable section
open scoped Manifold ContDiff Polynomial TensorProduct
open TensorProduct Module
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Scalar

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A real linear coordinate of the actual two-dimensional scalar
factor of the complexified form space. -/
def nativeTensorScalarPart (r : ℂ →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (TensorProduct.map r LinearMap.id)

@[simp] theorem nativeTensorScalarPart_tmul (r : ℂ →ₗ[ℝ] ℝ) (c : ℂ) (v : V) :
    nativeTensorScalarPart r (c ⊗ₜ[ℝ] v) = r c • v := by
  change TensorProduct.lid ℝ V (TensorProduct.map r LinearMap.id (c ⊗ₜ[ℝ] v)) = _
  rw [TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lid_tmul]

theorem nativeTensorScalarPart_baseChange (r : ℂ →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] W) (z : ℂ ⊗[ℝ] V) :
    nativeTensorScalarPart r (f.baseChange ℂ z) = f (nativeTensorScalarPart r z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | tmul c v => simp [LinearMap.baseChange_tmul]

/-- Canonical extension of a real scalar functional to the genuine
complex coefficient tensor product. -/
def nativeComplexifyScalar (L : V →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] V) →ₗ[ℂ] ℂ :=
  (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap.comp (L.baseChange ℂ)

@[simp] theorem nativeComplexifyScalar_tmul (L : V →ₗ[ℝ] ℝ) (c : ℂ) (v : V) :
    nativeComplexifyScalar L (c ⊗ₜ[ℝ] v) = L v • c := by
  change TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ (L.baseChange ℂ (c ⊗ₜ[ℝ] v)) = _
  rw [LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.rid_tmul]

theorem nativeComplexifyScalar_part (r : ℂ →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) (z : ℂ ⊗[ℝ] V) :
    r (nativeComplexifyScalar L z) = L (nativeTensorScalarPart r z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | tmul c v =>
      rw [nativeComplexifyScalar_tmul,nativeTensorScalarPart_tmul,map_smul,map_smul]
      exact mul_comm _ _

end Scalar

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {a : NativeCircleAction E M}

private theorem localizationFamilyD_eval (k : ℕ) (v : InvariantRealFormFamily a) :
    invariantFamilyD v (k+1) = invariantSmoothD k (v k) := rfl

private theorem localizationFamilyInsertion_eval (k : ℕ) (v : InvariantRealFormFamily a) :
    invariantFamilyInsertion v k = invariantSmoothInsertion k (v (k+1)) := rfl

private theorem nativeBookCartan_localization_closed_componentPart (r : ℂ →ₗ[ℝ] ℝ)
    (q : NativeBookCartan a) (hq : nativeBookCartanD q = 0) (e k : ℕ) :
    invariantSmoothD k (nativeTensorScalarPart r (nativeBookCartanComponent e.succ k q)) =
      invariantSmoothInsertion (k+1) (nativeTensorScalarPart r (nativeBookCartanComponent e (k+2) q)) := by
  have h := congrArg (fun z : ℂ ⊗[ℝ] InvariantRealFormFamily a =>
    nativeTensorScalarPart r z (k+1)) (nativeBookCartan_closed_coeff q hq e)
  change nativeTensorScalarPart r ((invariantFamilyD (a := a)).baseChange ℂ
      (complexPolynomialFormEquiv q (e+1))) (k+1) =
    nativeTensorScalarPart r ((invariantFamilyInsertion (a := a)).baseChange ℂ
      (complexPolynomialFormEquiv q e)) (k+1) at h
  rw [nativeTensorScalarPart_baseChange, nativeTensorScalarPart_baseChange, localizationFamilyD_eval,
    localizationFamilyInsertion_eval] at h
  unfold nativeBookCartanComponent nativeComplexFormAt
  rw [nativeTensorScalarPart_baseChange, nativeTensorScalarPart_baseChange]
  exact h

def nativeBookCartanLocalizationPart (r : ℂ →ₗ[ℝ] ℝ) (q : NativeBookCartan a) (n : ℕ) :
    NativeEvenInvariantForms a := fun k =>
  nativeTensorScalarPart r (nativeBookCartanComponent (n-k) (2*k) q)

theorem nativeBookCartanLocalizationPart_closed (r : ℂ →ₗ[ℝ] ℝ) (q : NativeBookCartan a)
    (hq : nativeBookCartanD q = 0) (n : ℕ) :
    NativeEvenCartanEquations a n (nativeBookCartanLocalizationPart r q n) := by
  intro k hk
  have h : n-k = (n-(k+1)).succ := by omega
  unfold nativeBookCartanLocalizationPart
  rw [h]
  exact nativeBookCartan_localization_closed_componentPart r q hq (n-(k+1)) (2*k)


end CannasHarness.Smooth.Ch30CartanPrincipal

/-! The exact top-real-input localization problem in Homework 23(4b):
all lower Cartan coefficients can be arbitrary complex scalars. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1800

noncomputable section
open scoped ContDiff Manifold Topology TensorProduct BigOperators
open TensorProduct Set Module MeasureTheory
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  (a : NativeCircleAction E M) {m : ℕ} (b₀ : Basis (Fin (m+1) × Fin 2) ℝ E)

/-- Literal Homework 23(4b): a genuine real top form is the top
coefficient of the given closed complex polynomial Cartan form.
The real part produces exactly the original real top form, so the
left-hand side is its original oriented integral. No reality is
assumed for any lower Cartan coefficient. -/
theorem nativeBookCartan_realTopIntegral_fixedPoints
    (hfixed : a.fixedLocus.Finite)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (q : NativeBookCartan a) (hq : nativeBookCartanD q = 0)
    (α : nativeInvariantSmoothForms a (2*(m+1)))
    (hTop : nativeBookCartanComponent 0 (2*(m+1)) q = (1:ℂ) ⊗ₜ[ℝ] α) :
    letI : Fintype a.fixedLocus := hfixed.fintype
    ∃ C : ∀ x : a.fixedLocus, NativePositiveWeightedIFTChart (n := m+1) a x.val b₀,
      compactTopIntegral (weightedReferenceMeasure (n := m+1) b₀) (b₀.reindex (weightedShellIndex m))
        (regradeForm (by omega : 2*(m+1)=(m*2+1)+1) α.val) =
        ∑ x : a.fixedLocus,
          nativeZeroScalar (nativeTensorScalarPart (V := nativeInvariantSmoothForms a 0)
            Complex.reCLM.toLinearMap (nativeBookCartanComponent (m+1) 0 q)).val x.val *
            ((2*Real.pi)^(m+1) / ∏ j, ((C x).weights j : ℝ)) := by
  letI : Fintype a.fixedLocus := hfixed.fintype
  let r := Complex.reCLM.toLinearMap
  let A := nativeBookCartanLocalizationPart r q (m+1)
  have hA := nativeBookCartanLocalizationPart_closed r q hq (m+1)
  have hAt : A (m+1) = α := by
    let V := nativeInvariantSmoothForms a (2*(m+1))
    let R : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V := nativeTensorScalarPart r
    have H := congrArg R hTop
    calc
      A (m+1) = R (nativeBookCartanComponent 0 (2*(m+1)) q) := by
        unfold A nativeBookCartanLocalizationPart
        rw [Nat.sub_self]
      _ = R ((1:ℂ) ⊗ₜ[ℝ] α) := H
      _ = α := by
        change nativeTensorScalarPart r ((1:ℂ) ⊗ₜ[ℝ] α) = α
        rw [nativeTensorScalarPart_tmul]
        change (1 : ℝ) • α = α
        exact one_smul ℝ α
  obtain ⟨C,H⟩ := genuineWeightedExcision_compactReal a b₀ hfixed ho A hA
  refine ⟨C,?_⟩
  rw [hAt] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro x _
  change nativeZeroScalar (nativeTensorScalarPart (V := nativeInvariantSmoothForms a 0)
    r (nativeBookCartanComponent ((m+1)-0) (2*0) q)).val x.val * _ = _
  rfl

end CannasHarness.Smooth.NativeCartanExcision
