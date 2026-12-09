import CannasHarness.CodexAIGCChapter30NativeConnectionPowerTransgression

/-! Genuine ordinary de Rham exactness of the angular top-form
difference for any two invariant normalized connections. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeConnectionComparison

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual ordinary angular form of an invariant normalized connection. -/
def connectionAngular {a : NativeCircleAction E M}
    (θ : NativeCircleConnection a) (k : ℕ) : Form E M (2*k+1) :=
  nativeWedgeOne θ.oneForm (formPower θ.oneForm.exteriorDerivative k)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem normalized_connection_sub_horizontal {a : NativeCircleAction E M}
    (θ η : NativeCircleConnection a) : a.Horizontal (θ.oneForm - η.oneForm) := by
  intro p v i hi
  have hv : v = ![a.generator p] := by
    funext j
    have hj : j = i := Subsingleton.elim _ _
    rw [hj,hi]
    have h0 : i = 0 := Subsingleton.elim _ _
    rw [h0]
    rfl
  rw [hv]
  change Form.eval₁ θ.oneForm p (a.generator p) -
    Form.eval₁ η.oneForm p (a.generator p) = 0
  rw [θ.normalized,η.normalized,sub_self]

omit [FiniteDimensional ℝ E] in
theorem normalized_connection_sub_properties {a : NativeCircleAction E M}
    (θ η : NativeCircleConnection a) :
    (θ.oneForm - η.oneForm).IsSmooth ∧
      (θ.oneForm - η.oneForm).exteriorDerivative =
        θ.oneForm.exteriorDerivative - η.oneForm.exteriorDerivative := by
  let P : nativeSmoothForms (E := E) (M := M) 1 := ⟨θ.oneForm,θ.smooth⟩
  let Q : nativeSmoothForms (E := E) (M := M) 1 := ⟨η.oneForm,η.smooth⟩
  let L : nativeSmoothForms (E := E) (M := M) 1 →ₗ[ℝ] nativeSmoothForms (E := E) (M := M) 2 :=
    nativeSmoothD 1
  refine ⟨(P-Q).property,?_⟩
  have h := congrArg (fun x : nativeSmoothForms (E := E) (M := M) 2 => x.val) (L.map_sub P Q)
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem wedgeUnitZero (α : Form E M 1) :
    nativeWedgeOne α (nativeFunctionForm (fun _ : M => 1)) = α := by
  funext p
  let A : NativeAlt E 1 := α p
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeCovector (nativeOneCovector A) (constOfIsEmpty ℝ E (Fin 0) 1) v = A v
  rw [wedgeCovector_apply,Fin.sum_univ_one,nativeOneCovector_apply]
  have hv : (![v 0] : Fin 1 → E) = v := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  change (-1:ℝ)^(0:ℕ) * (A v * 1) = A v
  simp

/-- The normalized connection does not change the ordinary cohomology
class of the true top angular form, with an explicit smooth
transgression. This is an actual de Rham equality on the native manifold. -/
theorem connectionAngular_sub_exact {a : NativeCircleAction E M}
    (θ η : NativeCircleConnection a) (n : ℕ)
    (hdim : finrank ℝ E = 2*n+1) (hne : ∀ p, a.generator p ≠ 0) :
    ∃ P : Form E M (2*n), P.IsSmooth ∧
      P.exteriorDerivative = connectionAngular θ n - connectionAngular η n := by
  let H := θ.oneForm - η.oneForm
  have hHh : a.Horizontal H := normalized_connection_sub_horizontal θ η
  have hH := normalized_connection_sub_properties θ η
  cases n with
  | zero =>
    have hz : H = 0 := nativeHorizontal_top_form_zero hdim hne H hHh
    refine ⟨0,nativeFormSmooth_zero,?_⟩
    change ((0 : Form E M 0)).exteriorDerivative =
      nativeWedgeOne θ.oneForm (nativeFunctionForm (fun _ => 1)) -
        nativeWedgeOne η.oneForm (nativeFunctionForm (fun _ => 1))
    rw [wedgeUnitZero,wedgeUnitZero,show θ.oneForm-η.oneForm = 0 from hz]
    exact (nativeSmoothD (E := E) (M := M) 0).map_zero |> congrArg Subtype.val
  | succ k =>
    let F := θ.oneForm.exteriorDerivative
    let G := η.oneForm.exteriorDerivative
    let T := mixedCurvature F G k
    let P := formPower F (k+1)
    let Q := formPower G (k+1)
    let J := nativeWedgeOne H T
    let W := nativeWedgeOne η.oneForm J
    have hT := mixedCurvature_properties θ η k
    have hP := curvature_formPower_properties θ (k+1)
    have hJ : J.IsSmooth := nativeWedgeOne_isSmooth H T hH.1 hT.1
    have hW : W.IsSmooth := nativeWedgeOne_isSmooth η.oneForm J η.smooth hJ
    have hFirst : nativeWedgeOne H P = 0 :=
      nativeHorizontal_top_form_zero hdim hne _ (nativeWedgeOne_horizontal hHh hP.2.2)
    have hG : formWedgeTwo G J = 0 := by
      apply nativeHorizontal_top_form_zero hdim hne
      exact horizontal_formWedgeTwo G J η.curvature_horizontal (nativeWedgeOne_horizontal hHh hT.2.2)
    have hJd : J.exteriorDerivative = formWedgeTwo (F-G) T := by
      have hd := nativeWedgeOne_exteriorDerivative H T hH.1 hT.1
      change J.exteriorDerivative = formWedgeTwo H.exteriorDerivative T -
        nativeWedgeOne H T.exteriorDerivative at hd
      rw [hH.2,hT.2.1,show nativeWedgeOne H (0 : Form E M (2*k+1)) = 0 from
        (nativeWedgeOneRight H).map_zero,sub_zero] at hd
      exact hd
    have hWd : W.exteriorDerivative = -nativeWedgeOne η.oneForm (formWedgeTwo (F-G) T) := by
      have hd := nativeWedgeOne_exteriorDerivative η.oneForm J η.smooth hJ
      change W.exteriorDerivative = formWedgeTwo G J - nativeWedgeOne η.oneForm J.exteriorDerivative at hd
      rw [hG,hJd,zero_sub] at hd
      exact hd
    have hDiff : connectionAngular θ (k+1) - connectionAngular η (k+1) =
        nativeWedgeOne η.oneForm (formWedgeTwo (F-G) T) := by
      change nativeWedgeOne θ.oneForm P - nativeWedgeOne η.oneForm Q = _
      calc
        _ = nativeWedgeOne H P + nativeWedgeOne η.oneForm (P-Q) := by
          change _ = nativeWedgeOneLeft P (θ.oneForm-η.oneForm) +
            nativeWedgeOneRight η.oneForm (P-Q)
          rw [map_sub,map_sub]
          change _ = nativeWedgeOne θ.oneForm P - nativeWedgeOne η.oneForm P +
            (nativeWedgeOne η.oneForm P - nativeWedgeOne η.oneForm Q)
          abel
        _ = _ := by
          rw [hFirst,zero_add,show P-Q = formWedgeTwo (F-G) T from curvature_power_difference F G k]
    refine ⟨(-1:ℝ) • W,nativeFormSmooth_smul (-1:ℝ) hW,?_⟩
    rw [nativeExteriorDerivative_smul,hWd,hDiff]
    let V := nativeWedgeOne η.oneForm (formWedgeTwo (F-G) T)
    funext p
    ext v
    change (-1:ℝ) * (-(V p v)) = V p v
    ring

end CannasHarness.Smooth.NativeConnectionComparison
