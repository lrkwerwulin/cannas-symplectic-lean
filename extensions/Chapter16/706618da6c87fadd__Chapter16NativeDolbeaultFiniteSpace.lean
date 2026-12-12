import CannasHarness.Chapter16NativeDolbeaultOne
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Native local degree-one Dolbeault primitive on arbitrary actual
finite-dimensional complex normed spaces, not only the sup-coordinate model. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16NativeDolbeaultFiniteSpace
open Ch16MixedDbarDerivatives Ch16DolbeaultElimination Ch16CoordinateDbarCalculus
open Ch16DolbeaultFiniteInduction Ch16NativeDbarProjection Ch16NativeDbarDictionary Ch16NativeDolbeaultOne
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- True native degree-one local primitive transported by an actual
complex continuous linear equivalence. All derivative transport is proved. -/
theorem exists_local_covector_primitive_equiv (e : E ≃L[ℂ] CoordSpace ι)
    (a : E → E →L[ℝ] ℂ) {O : Set E} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O)
    (hAnti : ∀ x ∈ O, ∀ v, a x (Complex.I • v) = -Complex.I * a x v)
    (hClosed : ∀ x ∈ O, projection02 standardJ (extDeriv (oneForm a) x) = 0)
    (c : E) (hc : c ∈ O) :
    ∃ V : Set E, IsOpen V ∧ c ∈ V ∧ V ⊆ O ∧ ∃ f : E → ℂ,
      ContDiffOn ℝ ∞ f V ∧ ∀ x ∈ V, scalarBarCovector f x = a x := by
  let L := e.symm.toContinuousLinearMap
  let S := L ⁻¹' O
  have hS : IsOpen S := hO.preimage L.continuous
  let A (j : ι) (x : CoordSpace ι) := a (L x) (L (coordinate j))
  have hA (j : ι) : ContDiffOn ℝ ∞ (A j) S :=
    ((ContinuousLinearMap.apply ℝ ℂ (L (coordinate j))).contDiff.comp_contDiffOn ha).comp
      (L.restrictScalars ℝ).contDiff.contDiffOn (fun _ h => h)
  have hC (i j : ι) (x : CoordSpace ι) (hx : x ∈ S) :
      dbarAlong (A i) (coordinate j) x = dbarAlong (A j) (coordinate i) x := by
    have hdx := (ha.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    have hEval (v : E) : DifferentiableAt ℝ (fun y => a y v) (L x) :=
      ((ContinuousLinearMap.apply ℝ ℂ v).differentiableAt).comp (L x) hdx
    have he := projection02_coefficient_pair a hO ha hAnti (L x) hx
      (L (coordinate i)) (L (coordinate j))
    rw [hClosed (L x) hx] at he
    change (0 : ℂ) = dbarAlong (fun y => a y (L (coordinate j))) (L (coordinate i)) (L x) -
      dbarAlong (fun y => a y (L (coordinate i))) (L (coordinate j)) (L x) at he
    change dbarAlong (fun y => a (L y) (L (coordinate i))) (coordinate j) x =
      dbarAlong (fun y => a (L y) (L (coordinate j))) (coordinate i) x
    rw [dbarAlong_comp_complexLinear _ L _ x (hEval _),
      dbarAlong_comp_complexLinear _ L _ x (hEval _)]
    exact (sub_eq_zero.mp he.symm).symm
  have hec : e c ∈ S := by change L (e c) ∈ O; simpa [L] using hc
  obtain ⟨r,hr,hSub,g,hg,hSolved⟩ := exists_open_closed01_primitive hS (e c) hec A hA hC
  let P := Set.pi univ (fun j => ball (e c j) (r j))
  have hP : IsOpen P := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_ball)
  let V := e ⁻¹' P
  have hV : IsOpen V := hP.preimage e.continuous
  have hcV : c ∈ V := by
    change e c ∈ P
    rw [Set.mem_univ_pi]
    exact fun j => mem_ball_self (hr j)
  have hVO : V ⊆ O := by
    intro x hx
    have h := hSub hx
    change L (e x) ∈ O at h
    simpa [L] using h
  let f (x : E) := g (e x)
  have hf : ContDiffOn ℝ ∞ f V :=
    hg.comp (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn (fun _ h => h)
  refine ⟨V,hV,hcV,hVO,f,hf,?_⟩
  intro x hx
  have hgd := smoothOn_diffAt g hP hg (e x) hx
  have hOn (j : ι) : scalarBarCovector f x (L (coordinate j)) = a x (L (coordinate j)) := by
    rw [scalarBarCovector_pair]
    change dbarAlong (fun y => g (e y)) (L (coordinate j)) x = _
    have hChain : dbarAlong (fun y => g (e y)) (L (coordinate j)) x =
        dbarAlong g (e (L (coordinate j))) (e x) :=
      dbarAlong_comp_complexLinear g e.toContinuousLinearMap (L (coordinate j)) x hgd
    rw [hChain]
    have hEL : e (L (coordinate j)) = coordinate j := e.apply_symm_apply _
    rw [hEL,hSolved j (e x) hx]
    change a (L (e x)) (L (coordinate j)) = _
    rw [show L (e x) = x from e.symm_apply_apply x]
  let D : CoordSpace ι →L[ℝ] ℂ := (scalarBarCovector f x).comp (L.restrictScalars ℝ)
  let B : CoordSpace ι →L[ℝ] ℂ := (a x).comp (L.restrictScalars ℝ)
  have hD (v : CoordSpace ι) : D (Complex.I • v) = -Complex.I * D v := by
    change scalarBarCovector f x (L (Complex.I • v)) = -Complex.I * scalarBarCovector f x (L v)
    rw [map_smul,scalarBarCovector_antilinear]
  have hB (v : CoordSpace ι) : B (Complex.I • v) = -Complex.I * B v := by
    change a x (L (Complex.I • v)) = -Complex.I * a x (L v)
    rw [map_smul,hAnti x (hVO hx)]
  have heq : D = B := antilinear_coordinate_ext D B hD hB hOn
  ext v
  have hv := DFunLike.congr_fun heq (e v)
  change scalarBarCovector f x (L (e v)) = a x (L (e v)) at hv
  simpa [L] using hv

/-- Actual finite-dimensional complex normed spaces require no supplied
coordinate equivalence: the native finite complex basis constructs it. -/
theorem exists_local_covector_primitive_finite [FiniteDimensional ℂ E]
    (a : E → E →L[ℝ] ℂ) {O : Set E} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O)
    (hAnti : ∀ x ∈ O, ∀ v, a x (Complex.I • v) = -Complex.I * a x v)
    (hClosed : ∀ x ∈ O, projection02 standardJ (extDeriv (oneForm a) x) = 0)
    (c : E) (hc : c ∈ O) :
    ∃ V : Set E, IsOpen V ∧ c ∈ V ∧ V ⊆ O ∧ ∃ f : E → ℂ,
      ContDiffOn ℝ ∞ f V ∧ ∀ x ∈ V, scalarBarCovector f x = a x :=
  exists_local_covector_primitive_equiv (Module.finBasis ℂ E).equivFunL a hO ha hAnti hClosed c hc

/-- Genuine alternating-form local Dolbeault in any actual finite
complex normed space, including EuclideanSpace used by integrable charts. -/
theorem exists_local_oneForm_primitive_finite [FiniteDimensional ℂ E]
    (A : E → E [⋀^Fin 1]→L[ℝ] ℂ) {O : Set E} (hO : IsOpen O)
    (hA : ContDiffOn ℝ ∞ A O)
    (hAnti : ∀ x ∈ O, ∀ v, A x ![Complex.I • v] = -Complex.I * A x ![v])
    (hClosed : ∀ x ∈ O, projection02 standardJ (extDeriv A x) = 0)
    (c : E) (hc : c ∈ O) :
    ∃ V : Set E, IsOpen V ∧ c ∈ V ∧ V ⊆ O ∧ ∃ f : E → ℂ,
      ContDiffOn ℝ ∞ f V ∧ ∀ x ∈ V, oneForm (scalarBarCovector f) x = A x := by
  let T := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
  let a (x : E) := T.symm (A x)
  have ha : ContDiffOn ℝ ∞ a O :=
    T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hA
  have hForm : oneForm a = A := by funext x; exact T.apply_symm_apply (A x)
  have hPair (x v : E) : a x v = A x ![v] := congrArg (fun B => B ![v]) (congrFun hForm x)
  have hAntiA (x : E) (hx : x ∈ O) (v : E) : a x (Complex.I • v) = -Complex.I * a x v := by
    rw [hPair,hPair]
    exact hAnti x hx v
  have hCA (x : E) (hx : x ∈ O) : projection02 standardJ (extDeriv (oneForm a) x) = 0 := by
    rw [hForm]
    exact hClosed x hx
  obtain ⟨V,hV,hcV,hVO,f,hf,hSolved⟩ := exists_local_covector_primitive_finite a hO ha hAntiA hCA c hc
  refine ⟨V,hV,hcV,hVO,f,hf,?_⟩
  intro x hx
  have he : oneForm (scalarBarCovector f) x = oneForm a x := by
    change T (scalarBarCovector f x) = T (a x)
    rw [hSolved x hx]
  exact he.trans (congrFun hForm x)

#print axioms exists_local_covector_primitive_equiv
#print axioms exists_local_covector_primitive_finite
#print axioms exists_local_oneForm_primitive_finite
end CannasHarness.Smooth.Ch16NativeDolbeaultFiniteSpace
