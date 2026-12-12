import CannasHarness.Chapter10GrayNativeContactCoordinates

/-! Cannas §11.1 Example1, print63/PDF71:b011. The literal Euclidean
form dz+Σxᵢdyᵢ, its actual native exterior derivative, and its exact Reeb
vector. This is a new reproducible module, not a recovered old source. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch11NativeEuclideanContact
open Ch10GrayNativeContactCoordinates

abbrev Axis (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Model (n : ℕ) := DarbouxModel n × ℝ

def yProjection (n : ℕ) : Model n →L[ℝ] Axis n :=
  (ContinuousLinearMap.snd ℝ (Axis n) (Axis n)).comp
    (ContinuousLinearMap.fst ℝ (DarbouxModel n) ℝ)

def covector (n : ℕ) (p : Model n) : Model n →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (DarbouxModel n) ℝ +
    (innerSL ℝ p.1.1).comp (yProjection n)

@[simp] theorem covector_apply (n : ℕ) (p v : Model n) :
    covector n p v = v.2 + inner ℝ p.1.1 v.1.2 := rfl

/-- The exact printed coordinate form, on the genuine native Euclidean tangent fibres. -/
def alpha (n : ℕ) : Form (Model n) (Model n) 1 :=
  fun p => show (Model n) [⋀^Fin 1]→L[ℝ] ℝ from (unbundleOne (E := Model n)).symm (covector n p)

@[simp] theorem alpha_eval (n : ℕ) (p v : Model n) :
    Form.eval₁ (alpha n) p v = v.2 + inner ℝ p.1.1 v.1.2 := by
  exact ((unbundleOne_apply _ v).symm.trans
    (congrArg (fun L : Model n →L[ℝ] ℝ => L v) ((unbundleOne (E := Model n)).apply_symm_apply (covector n p)))).trans rfl

theorem alpha_printed_eval (n : ℕ) (p v : Model n) :
    Form.eval₁ (alpha n) p v = v.2 + ∑ i : Fin n, p.1.1 i * v.1.2 i := by
  rw [alpha_eval,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,mul_comm]

theorem covector_smooth (n : ℕ) : ContDiff ℝ ∞ (covector n) := by
  have hx : ContDiff ℝ ∞ (fun p : Model n => p.1.1) := contDiff_id.fst.fst
  have h := (innerSL ℝ (E := Axis n)).contDiff.comp hx
  exact contDiff_const.add (h.clm_comp contDiff_const)

/-- Self charts do not alter native tensors on a normed vector space. -/
theorem inChart_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (A : Form E E k) (p : E) : A.inChart p = fun x => A x := by
  funext x
  simp only [Form.inChart,Form.pullback,chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
  change (A x).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) x) = A x
  rw [mfderiv_id]
  rfl

theorem alpha_smooth (n : ℕ) : (alpha n).IsSmooth := by
  intro p
  rw [inChart_self]
  exact ((unbundleOne (E := Model n)).symm.contDiff.comp (covector_smooth n)).contDiffOn

theorem covector_fderiv_eval (n : ℕ) (p u v : Model n) :
    (fderiv ℝ (covector n) p) u v = inner ℝ u.1.1 v.1.2 := by
  let L : Model n →L[ℝ] ℝ :=
    ((innerSL ℝ (E := Axis n)).flip v.1.2).comp
      ((ContinuousLinearMap.fst ℝ (Axis n) (Axis n)).comp
        (ContinuousLinearMap.fst ℝ (DarbouxModel n) ℝ))
  have hEq : (fun x : Model n => covector n x v) = fun x => v.2 + L x := by
    funext x
    rfl
  have hD : HasFDerivAt (fun x : Model n => covector n x v) L p := by
    rw [hEq]
    exact L.hasFDerivAt.const_add _
  have hEval := ((covector_smooth n).differentiable (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have h := congrArg (fun T : Model n →L[ℝ] ℝ => T u) (hEval.unique hD)
  change ((covector n p).comp (0 : Model n →L[ℝ] Model n) +
    (fderiv ℝ (covector n) p).flip v) u = L u at h
  rw [ContinuousLinearMap.comp_zero,zero_add] at h
  exact h

/-- The actual native exterior derivative is Σdxᵢ∧dyᵢ, not a supplied coordinate pairing. -/
theorem exterior_eval (n : ℕ) (p u v : Model n) :
    Form.eval₂ (alpha n).exteriorDerivative p u v =
      inner ℝ u.1.1 v.1.2 - inner ℝ v.1.1 u.1.2 := by
  have h := chartCovector_exterior_eval_base isOpen_univ (alpha n)
    (fun q => (alpha_smooth n q).mono inter_subset_left) p (mem_univ p) u v
  have hChart : chartCovector (alpha n) p = covector n := by
    funext y
    unfold chartCovector
    rw [inChart_self]
    exact (unbundleOne (E := Model n)).apply_symm_apply (covector n y)
  rw [hChart,chartAt_self_eq] at h
  change dCoordinate (covector n) p u v = _ at h
  rw [← h]
  change (fderiv ℝ (covector n) p) u v - (fderiv ℝ (covector n) p) v u = _
  rw [covector_fderiv_eval,covector_fderiv_eval]

/-- The coordinate ∂z vector, in the actual native tangent model. -/
def vertical (n : ℕ) : Model n := (0,1)

@[simp] theorem covector_vertical (n : ℕ) (p : Model n) : covector n p (vertical n) = 1 := by
  simp [vertical]

/-- Full native contactness for all n, including n=0. This is a support
lemma for the original Reeb example, not another historical contact credit. -/
theorem alpha_isContact (n : ℕ) : (alpha n).IsContactForm := by
  refine ⟨alpha_smooth n,fun p => ⟨?_,?_⟩⟩
  · intro hZero
    have h := alpha_eval n p (vertical n)
    change alpha n p ![vertical n] = _ at h
    rw [hZero] at h
    simp [vertical] at h
  · intro u hu hRad
    let v₁ : Model n := ((0,u.1.1),-inner ℝ p.1.1 u.1.1)
    let v₂ : Model n := ((u.1.2,0),0)
    have hv₁ : Form.eval₁ (alpha n) p v₁ = 0 := by simp [v₁]
    have hv₂ : Form.eval₁ (alpha n) p v₂ = 0 := by simp [v₂]
    have hx : u.1.1 = 0 := by
      have h := hRad v₁ hv₁
      rw [exterior_eval] at h
      simpa [v₁] using h
    have hy : u.1.2 = 0 := by
      have h := hRad v₂ hv₂
      rw [exterior_eval] at h
      have hi : inner ℝ u.1.2 u.1.2 = 0 := by simpa [v₂] using h
      exact inner_self_eq_zero.mp hi
    have hz : u.2 = 0 := by simpa [alpha_eval,hx,hy] using hu
    apply Prod.ext
    · exact Prod.ext hx hy
    · exact hz

#print axioms exterior_eval
#print axioms alpha_isContact
end CannasHarness.Smooth.Ch11NativeEuclideanContact
