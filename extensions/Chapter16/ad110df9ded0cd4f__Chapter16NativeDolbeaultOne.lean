import CannasHarness.Chapter16NativeDbarDictionary

/-! Native alternating degree-one local Dolbeault lemma in arbitrary
finite complex coordinate dimension. Actual projected exterior closedness,
not supplied coefficient closedness, yields an actual scalar primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16NativeDolbeaultOne
open Ch16MixedDbarDerivatives Ch16CoordinateDbarCalculus Ch16DolbeaultFiniteInduction
open Ch16NativeDbarProjection Ch16NativeDbarDictionary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem antilinear_covector_smul (D : E →L[ℝ] ℂ)
    (hD : ∀ v, D (Complex.I • v) = -Complex.I * D v) (z : ℂ) (v : E) :
    D (z • v) = starRingEnd ℂ z * D v := by
  have hsplit : z • v = z.re • v + z.im • (Complex.I • v) := by
    calc
      z • v = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • v :=
        congrArg (fun c : ℂ => c • v) (Complex.re_add_im z).symm
      _ = _ := by rw [add_smul,mul_smul]; rfl
  rw [hsplit,map_add,map_smul,map_smul,hD]
  simp only [Complex.real_smul]
  have hc : starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hc]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual real covectors of type(0,1) are determined on the genuine
complex coordinate vectors, including the zero-dimensional case. -/
theorem antilinear_coordinate_ext (D B : CoordSpace ι →L[ℝ] ℂ)
    (hD : ∀ v, D (Complex.I • v) = -Complex.I * D v)
    (hB : ∀ v, B (Complex.I • v) = -Complex.I * B v)
    (hCoord : ∀ j, D (coordinate j) = B (coordinate j)) : D = B := by
  have hExpand (v : CoordSpace ι) : v = ∑ j, (v j) • coordinate j := by
    ext k
    simp [coordinate,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  ext v
  rw [hExpand v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [antilinear_covector_smul D hD,antilinear_covector_smul B hB,hCoord j]

/-- True local degree-one Dolbeault primitive for genuine smooth
complex-antilinear covector fields with native projected exterior derivative0.
Actual equality of whole covectors is reconstructed from the analytic solver. -/
theorem exists_local_native_covector_primitive
    (a : CoordSpace ι → CoordSpace ι →L[ℝ] ℂ) {O : Set (CoordSpace ι)} (hO : IsOpen O)
    (ha : ContDiffOn ℝ ∞ a O)
    (hAnti : ∀ x ∈ O, ∀ v, a x (Complex.I • v) = -Complex.I * a x v)
    (hClosed : ∀ x ∈ O, projection02 standardJ (extDeriv (oneForm a) x) = 0)
    (c : CoordSpace ι) (hc : c ∈ O) :
    ∃ r : ι → ℝ, (∀ j, 0 < r j) ∧ Set.pi univ (fun j => ball (c j) (r j)) ⊆ O ∧
      ∃ f : CoordSpace ι → ℂ,
        ContDiffOn ℝ ∞ f (Set.pi univ (fun j => ball (c j) (r j))) ∧
        ∀ x ∈ Set.pi univ (fun j => ball (c j) (r j)), scalarBarCovector f x = a x := by
  let A (j : ι) (x : CoordSpace ι) := a x (coordinate j)
  have hA (j : ι) : ContDiffOn ℝ ∞ (A j) O :=
    (ContinuousLinearMap.apply ℝ ℂ (coordinate j)).contDiff.comp_contDiffOn ha
  have hC (i j : ι) (x : CoordSpace ι) (hx : x ∈ O) :
      dbarAlong (A i) (coordinate j) x = dbarAlong (A j) (coordinate i) x := by
    have he := projection02_coefficient_pair a hO ha hAnti x hx (coordinate i) (coordinate j)
    rw [hClosed x hx] at he
    change (0 : ℂ) = dbarAlong (fun y => a y (coordinate j)) (coordinate i) x -
      dbarAlong (fun y => a y (coordinate i)) (coordinate j) x at he
    exact (sub_eq_zero.mp he.symm).symm
  obtain ⟨r,hr,hSub,f,hf,hSolved⟩ := exists_open_closed01_primitive hO c hc A hA hC
  refine ⟨r,hr,hSub,f,hf,?_⟩
  intro x hx
  apply antilinear_coordinate_ext _ _ (scalarBarCovector_antilinear f x) (hAnti x (hSub hx))
  intro j
  rw [scalarBarCovector_pair,hSolved j x hx]

/-- Native alternating-form version: the original input and output are
actual Mathlib continuous alternating one-forms, and closedness is the
actual(0,2) projection of their actual exterior derivative. -/
theorem exists_local_native_oneForm_primitive
    (A : CoordSpace ι → (CoordSpace ι) [⋀^Fin 1]→L[ℝ] ℂ)
    {O : Set (CoordSpace ι)} (hO : IsOpen O) (hA : ContDiffOn ℝ ∞ A O)
    (hAnti : ∀ x ∈ O, ∀ v, A x ![Complex.I • v] = -Complex.I * A x ![v])
    (hClosed : ∀ x ∈ O, projection02 standardJ (extDeriv A x) = 0)
    (c : CoordSpace ι) (hc : c ∈ O) :
    ∃ r : ι → ℝ, (∀ j, 0 < r j) ∧ Set.pi univ (fun j => ball (c j) (r j)) ⊆ O ∧
      ∃ f : CoordSpace ι → ℂ,
        ContDiffOn ℝ ∞ f (Set.pi univ (fun j => ball (c j) (r j))) ∧
        ∀ x ∈ Set.pi univ (fun j => ball (c j) (r j)), oneForm (scalarBarCovector f) x = A x := by
  let T := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := CoordSpace ι) (F := ℂ) (0 : Fin 1)
  let a (x : CoordSpace ι) := T.symm (A x)
  have ha : ContDiffOn ℝ ∞ a O :=
    T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hA
  have hForm : oneForm a = A := by
    funext x
    exact T.apply_symm_apply (A x)
  have hPair (x v : CoordSpace ι) : a x v = A x ![v] :=
    congrArg (fun B => B ![v]) (congrFun hForm x)
  have hAntiA (x : CoordSpace ι) (hx : x ∈ O) (v : CoordSpace ι) :
      a x (Complex.I • v) = -Complex.I * a x v := by
    rw [hPair,hPair]
    exact hAnti x hx v
  have hCA (x : CoordSpace ι) (hx : x ∈ O) : projection02 standardJ (extDeriv (oneForm a) x) = 0 := by
    rw [hForm]
    exact hClosed x hx
  obtain ⟨r,hr,hSub,f,hf,hSolved⟩ := exists_local_native_covector_primitive a hO ha hAntiA hCA c hc
  refine ⟨r,hr,hSub,f,hf,?_⟩
  intro x hx
  have he : oneForm (scalarBarCovector f) x = oneForm a x := by
    change T (scalarBarCovector f x) = T (a x)
    rw [hSolved x hx]
  exact he.trans (congrFun hForm x)

#print axioms antilinear_coordinate_ext
#print axioms exists_local_native_covector_primitive
#print axioms exists_local_native_oneForm_primitive
end CannasHarness.Smooth.Ch16NativeDolbeaultOne
