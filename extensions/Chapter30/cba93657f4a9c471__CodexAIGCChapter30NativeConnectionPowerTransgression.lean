import CannasHarness.CodexAIGCChapter30NativeTwoFormWedgeAlgebra

/-! Actual smooth curvature power telescoping in the bounded ordinary
degrees needed to compare two invariant normalized connections. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeConnectionComparison

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Sum of all ordered mixed powers with total degree 2k. -/
def mixedCurvature (F G : Form E M 2) : (k : ℕ) → Form E M (2*k)
  | 0 => nativeFunctionForm (fun _ => 1)
  | k+1 => formWedgeTwo F (mixedCurvature F G k) + formPower G (k+1)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem curvature_power_difference (F G : Form E M 2) (k : ℕ) :
    formPower F (k+1) - formPower G (k+1) =
      formWedgeTwo (F-G) (mixedCurvature F G k) := by
  induction k with
  | zero =>
    change formWedgeTwo F (nativeFunctionForm (fun _ => 1)) -
      formWedgeTwo G (nativeFunctionForm (fun _ => 1)) =
      formWedgeTwo (F-G) (nativeFunctionForm (fun _ => 1))
    rw [formWedgeTwo_unit,formWedgeTwo_unit,formWedgeTwo_unit]
  | succ k ih =>
    let X := formPower F (k+1)
    let Y := formPower G (k+1)
    let T := mixedCurvature F G k
    change formWedgeTwo F X - formWedgeTwo G Y =
      formWedgeTwo (F-G) (formWedgeTwo F T + Y)
    calc
      _ = formWedgeTwo F (X-Y) + formWedgeTwo (F-G) Y := by
        change _ = formWedgeTwoRight F (X-Y) + formWedgeTwoLeft Y (F-G)
        rw [map_sub,map_sub]
        change formWedgeTwo F X - formWedgeTwo G Y =
          formWedgeTwo F X - formWedgeTwo F Y + (formWedgeTwo F Y - formWedgeTwo G Y)
        abel
      _ = formWedgeTwo F (formWedgeTwo (F-G) T) + formWedgeTwo (F-G) Y := by
        rw [show X-Y = formWedgeTwo (F-G) T from ih]
      _ = _ := by
        rw [formWedgeTwo_commute_two]
        change formWedgeTwoRight (F-G) (formWedgeTwo F T) + formWedgeTwoRight (F-G) Y =
          formWedgeTwoRight (F-G) (formWedgeTwo F T + Y)
        exact (map_add _ _ _).symm

omit [FiniteDimensional ℝ E] in
theorem nativeUnitForm_smooth :
    (nativeFunctionForm (E := E) (fun _ : M => (1:ℝ))).IsSmooth :=
  nativeFunctionForm_isSmooth _ contMDiff_const

omit [FiniteDimensional ℝ E] in
theorem nativeUnitForm_closed :
    (nativeFunctionForm (E := E) (fun _ : M => (1:ℝ))).exteriorDerivative = 0 := by
  funext p
  exact nativeCutoffDifferential_zero_of_eventually_constant contMDiff_const
    (Eventually.of_forall (fun _ : M => rfl))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem formHorizontal_add {k : ℕ} {a : NativeCircleAction E M} {A B : Form E M k}
    (hA : a.Horizontal A) (hB : a.Horizontal B) : a.Horizontal (A+B) := by
  intro p v i hi
  let a' : NativeAlt E k := A p
  let b' : NativeAlt E k := B p
  change (a'+b') v = 0
  rw [ContinuousAlternatingMap.add_apply, hA p v i hi,hB p v i hi,zero_add]

omit [FiniteDimensional ℝ E] in
theorem curvature_formPower_properties {a : NativeCircleAction E M}
    (θ : NativeCircleConnection a) (k : ℕ) :
    (formPower θ.oneForm.exteriorDerivative k).IsSmooth ∧
      (formPower θ.oneForm.exteriorDerivative k).exteriorDerivative = 0 ∧
      a.Horizontal (formPower θ.oneForm.exteriorDerivative k) := by
  induction k with
  | zero =>
    exact ⟨nativeUnitForm_smooth,nativeUnitForm_closed,horizontal_zero_degree _⟩
  | succ k ih =>
    let F := θ.oneForm.exteriorDerivative
    let T := formPower F k
    change (formWedgeTwo F T).IsSmooth ∧
      (formWedgeTwo F T).exteriorDerivative = 0 ∧ a.Horizontal (formWedgeTwo F T)
    refine ⟨nativeWedgeTwo_isSmooth _ _ θ.curvature_smooth ih.1,?_,
      horizontal_formWedgeTwo F T θ.curvature_horizontal ih.2.2⟩
    rw [nativeConnectionCurvatureWedge_d θ.oneForm θ.smooth T ih.1, ih.2.1]
    exact (formWedgeTwoRight F).map_zero

omit [FiniteDimensional ℝ E] in
theorem mixedCurvature_properties {a : NativeCircleAction E M}
    (θ η : NativeCircleConnection a) (k : ℕ) :
    (mixedCurvature θ.oneForm.exteriorDerivative η.oneForm.exteriorDerivative k).IsSmooth ∧
      (mixedCurvature θ.oneForm.exteriorDerivative η.oneForm.exteriorDerivative k).exteriorDerivative = 0 ∧
      a.Horizontal (mixedCurvature θ.oneForm.exteriorDerivative η.oneForm.exteriorDerivative k) := by
  induction k with
  | zero => exact ⟨nativeUnitForm_smooth,nativeUnitForm_closed,horizontal_zero_degree _⟩
  | succ k ih =>
    let F := θ.oneForm.exteriorDerivative
    let G := η.oneForm.exteriorDerivative
    let T := mixedCurvature F G k
    let Y := formPower G (k+1)
    have hY := curvature_formPower_properties η (k+1)
    have hFT : (formWedgeTwo F T).IsSmooth :=
      nativeWedgeTwo_isSmooth _ _ θ.curvature_smooth ih.1
    change (formWedgeTwo F T + Y).IsSmooth ∧ (formWedgeTwo F T + Y).exteriorDerivative = 0 ∧
      a.Horizontal (formWedgeTwo F T + Y)
    refine ⟨nativeFormSmooth_add hFT hY.1,?_,
      formHorizontal_add (horizontal_formWedgeTwo F T θ.curvature_horizontal ih.2.2) hY.2.2⟩
    rw [nativeExteriorDerivative_add _ _ hFT hY.1, hY.2.1, add_zero,
      nativeConnectionCurvatureWedge_d θ.oneForm θ.smooth T ih.1,ih.2.1]
    exact (formWedgeTwoRight F).map_zero

end CannasHarness.Smooth.NativeConnectionComparison
