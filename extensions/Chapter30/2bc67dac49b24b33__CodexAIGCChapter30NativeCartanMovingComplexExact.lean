import CannasHarness.CodexAIGCChapter30NativeCartanMovingExact
import CannasHarness.CodexAIGCChapter30NativeCartanComplexPrincipal

/-! The literal complex polynomial Cartan closedness yields the adjacent
equations on the genuine real and imaginary components. Their actual
smooth restricted primitives reassemble into a complexified primitive. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

noncomputable section
open scoped Manifold ContDiff Polynomial TensorProduct
open TensorProduct
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section ComplexParts
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private def complexPart (r : ℂ →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (TensorProduct.map r LinearMap.id)

@[simp] private theorem complexPart_tmul (r : ℂ →ₗ[ℝ] ℝ) (c : ℂ) (v : V) :
    complexPart r (c ⊗ₜ[ℝ] v) = r c • v := by
  change TensorProduct.lid ℝ V (TensorProduct.map r LinearMap.id (c ⊗ₜ[ℝ] v)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]

private theorem complexPart_natural (r : ℂ →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] W)
    (x : ℂ ⊗[ℝ] V) :
    complexPart r (f.baseChange ℂ x) = f (complexPart r x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul c v => simp [LinearMap.baseChange_tmul]

private theorem complex_re_im_tensors (x : ℂ ⊗[ℝ] V) :
    (1 : ℂ) ⊗ₜ[ℝ] complexPart Complex.reCLM.toLinearMap x +
      Complex.I ⊗ₜ[ℝ] complexPart Complex.imCLM.toLinearMap x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, tmul_add, tmul_add]
    calc
      _ = ((1 : ℂ) ⊗ₜ[ℝ] complexPart Complex.reCLM.toLinearMap x +
          Complex.I ⊗ₜ[ℝ] complexPart Complex.imCLM.toLinearMap x) +
        ((1 : ℂ) ⊗ₜ[ℝ] complexPart Complex.reCLM.toLinearMap y +
          Complex.I ⊗ₜ[ℝ] complexPart Complex.imCLM.toLinearMap y) := by abel
      _ = x + y := congrArg₂ (· + ·) hx hy
  | tmul c v =>
    rw [complexPart_tmul, complexPart_tmul]
    change (1 : ℂ) ⊗ₜ[ℝ] (c.re • v) + Complex.I ⊗ₜ[ℝ] (c.im • v) = c ⊗ₜ[ℝ] v
    have hR := TensorProduct.smul_tmul (R := ℝ) c.re (1 : ℂ) v
    have hI := TensorProduct.smul_tmul (R := ℝ) c.im Complex.I v
    rw [← hR, ← hI, ← add_tmul]
    change (((c.re : ℂ) * 1) + (c.im : ℂ) * Complex.I) ⊗ₜ[ℝ] v = _
    rw [mul_one, Complex.re_add_im]

end ComplexParts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {a : NativeCircleAction E M}

/-- Form-degree projection of an actual complexified form family. -/
def nativeComplexFormAt (k : ℕ) :
    (ℂ ⊗[ℝ] InvariantRealFormFamily a) →ₗ[ℂ] (ℂ ⊗[ℝ] nativeInvariantSmoothForms a k) :=
  (LinearMap.proj k).baseChange ℂ

/-- Literal coefficient of X^e and form degree k, not an assumed array. -/
def nativeBookCartanComponent (e k : ℕ) (q : NativeBookCartan a) :
    ℂ ⊗[ℝ] nativeInvariantSmoothForms a k :=
  nativeComplexFormAt k (complexPolynomialFormEquiv q e)

private theorem invariantFamilyD_eval (k : ℕ) (v : InvariantRealFormFamily a) :
    invariantFamilyD v (k+1) = invariantSmoothD k (v k) := rfl

private theorem invariantFamilyInsertion_eval (k : ℕ) (v : InvariantRealFormFamily a) :
    invariantFamilyInsertion v k = invariantSmoothInsertion k (v (k+1)) := rfl

theorem nativeBookCartan_closed_coeff (q : NativeBookCartan a)
    (hq : nativeBookCartanD q = 0) (e : ℕ) :
    ((invariantFamilyD (a := a)).baseChange ℂ) (complexPolynomialFormEquiv q (e+1)) =
      ((invariantFamilyInsertion (a := a)).baseChange ℂ) (complexPolynomialFormEquiv q e) := by
  have h := complexPolynomialFormEquiv_chain (invariantFamilyD (a := a))
    (invariantFamilyInsertion (a := a)) q
  change complexPolynomialFormEquiv (nativeBookCartanD q) = _ at h
  rw [hq, map_zero] at h
  have he := congrArg (fun z : PolyCoeff (ℂ ⊗[ℝ] InvariantRealFormFamily a) => z (e+1)) h
  change 0 = (coeffMap ((invariantFamilyD (a := a)).baseChange ℂ) (complexPolynomialFormEquiv q) -
    mulXL (R := ℂ) (coeffMap ((invariantFamilyInsertion (a := a)).baseChange ℂ)
      (complexPolynomialFormEquiv q))) (e+1) at he
  rw [Finsupp.sub_apply, coeffMap_apply_point, mulXL_apply_succ, coeffMap_apply_point] at he
  exact sub_eq_zero.mp he.symm

private theorem nativeBookCartan_closed_componentPart (r : ℂ →ₗ[ℝ] ℝ)
    (q : NativeBookCartan a) (hq : nativeBookCartanD q = 0) (e k : ℕ) :
    invariantSmoothD k (complexPart r (nativeBookCartanComponent e.succ k q)) =
      invariantSmoothInsertion (k+1) (complexPart r (nativeBookCartanComponent e (k+2) q)) := by
  have h := congrArg (fun z : ℂ ⊗[ℝ] InvariantRealFormFamily a =>
    complexPart r z (k+1)) (nativeBookCartan_closed_coeff q hq e)
  change complexPart r ((invariantFamilyD (a := a)).baseChange ℂ
      (complexPolynomialFormEquiv q (e+1))) (k+1) =
    complexPart r ((invariantFamilyInsertion (a := a)).baseChange ℂ
      (complexPolynomialFormEquiv q e)) (k+1) at h
  rw [complexPart_natural, complexPart_natural, invariantFamilyD_eval,
    invariantFamilyInsertion_eval] at h
  unfold nativeBookCartanComponent nativeComplexFormAt
  rw [complexPart_natural, complexPart_natural]
  exact h

private def nativeBookCartanEvenPart (r : ℂ →ₗ[ℝ] ℝ) (q : NativeBookCartan a) (n : ℕ) :
    NativeEvenInvariantForms a := fun k =>
  complexPart r (nativeBookCartanComponent (n-k) (2*k) q)

private theorem nativeBookCartanEvenPart_equations (r : ℂ →ₗ[ℝ] ℝ) (q : NativeBookCartan a)
    (hq : nativeBookCartanD q = 0) (n : ℕ) :
    NativeEvenCartanEquations a n (nativeBookCartanEvenPart r q n) := by
  intro k hk
  have h : n-k = (n-(k+1)).succ := by omega
  unfold nativeBookCartanEvenPart
  rw [h]
  exact nativeBookCartan_closed_componentPart r q hq (n-(k+1)) (2*k)

variable [T2Space M]

/-- Literal linear pullback to the moving open submanifold. -/
def nativeMovingRestrictLinear (k : ℕ) :
    nativeInvariantSmoothForms a k →ₗ[ℝ] nativeInvariantSmoothForms a.movingAction k where
  toFun := a.movingRestrict
  map_add' α β := Subtype.ext (formPullback_add Subtype.val α.val β.val)
  map_smul' r α := Subtype.ext
    (map_smul (nativeTensorPullbackLinear (E := E) (F := E) (M := a.movingLocus) (B := M)
      Subtype.val) r α.val)

/-- Actual complex-valued version of Homework 23(4a) in positive even
dimension. The top component of a literal closed Cartan tensor restricts
to an exact ordinary smooth form on the open moving locus. -/
theorem nativeBookCartan_movingTop_exact [FiniteDimensional ℝ E]
    (g : NativeInvariantRiemannianMetric a) (n : ℕ) (hdim : Module.finrank ℝ E = 2*(n+1))
    (q : NativeBookCartan a) (hq : nativeBookCartanD q = 0) :
    ∃ β : ℂ ⊗[ℝ] nativeInvariantSmoothForms a.movingAction (2*n+1),
      (invariantSmoothD (a := a.movingAction) (2*n+1)).baseChange ℂ β =
        (nativeMovingRestrictLinear (a := a) (2*(n+1))).baseChange ℂ
          (nativeBookCartanComponent 0 (2*(n+1)) q) := by
  let r := Complex.reCLM.toLinearMap
  let i := Complex.imCLM.toLinearMap
  obtain ⟨βr,hr⟩ := a.movingRealTop_exact g n hdim (nativeBookCartanEvenPart r q (n+1))
    (nativeBookCartanEvenPart_equations r q hq (n+1))
  obtain ⟨βi,hi⟩ := a.movingRealTop_exact g n hdim (nativeBookCartanEvenPart i q (n+1))
    (nativeBookCartanEvenPart_equations i q hq (n+1))
  let z := nativeBookCartanComponent 0 (2*(n+1)) q
  let L := nativeMovingRestrictLinear (a := a) (2*(n+1))
  have hR : invariantSmoothD (2*n+1) βr = L (complexPart r z) := by
    change invariantSmoothD (2*n+1) βr = a.movingRestrict (complexPart r z)
    simpa only [nativeBookCartanEvenPart, Nat.sub_self, z] using hr
  have hI : invariantSmoothD (2*n+1) βi = L (complexPart i z) := by
    change invariantSmoothD (2*n+1) βi = a.movingRestrict (complexPart i z)
    simpa only [nativeBookCartanEvenPart, Nat.sub_self, z] using hi
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] βr + Complex.I ⊗ₜ[ℝ] βi, ?_⟩
  rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hR, hI]
  have H := congrArg (L.baseChange ℂ) (complex_re_im_tensors z)
  rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at H
  exact H

theorem nativeBookCartan_movingDimZero [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 0) (q : NativeBookCartan a) :
    (nativeMovingRestrictLinear (a := a) 0).baseChange ℂ
      (nativeBookCartanComponent 0 0 q) = 0 := by
  have h : nativeMovingRestrictLinear (a := a) 0 = 0 := by
    apply LinearMap.ext
    exact a.movingRestrict_degree_zero_dim_zero hdim
  rw [h, LinearMap.baseChange_zero, LinearMap.zero_apply]

end CannasHarness.Smooth.Ch30CartanPrincipal
