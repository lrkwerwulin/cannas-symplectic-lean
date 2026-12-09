import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizCoordinate
import CannasHarness.CodexAIGCChapter30NativeDeRhamCurvatureDescent

/-! Smooth manifold wedge by a one-form, its exact Leibniz rule, and
installation of all native smooth differential inputs in the Cartan formula. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000

noncomputable section

open scoped ContDiff Manifold Topology
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Fiber

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem nativeOneCovector_comp (α : NativeAlt F 1) (L : E →L[ℝ] F) :
    nativeOneCovector (α.compContinuousLinearMap L) =
      (nativeOneCovector α).comp L := by
  ext1 u
  rw [nativeOneCovector_apply]
  change α (fun i => L (![u] i)) = nativeOneCovector α (L u)
  rw [nativeOneCovector_apply]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

theorem wedgeCovector_comp {k : ℕ} (θ : F →L[ℝ] ℝ) (β : NativeAlt F k) (L : E →L[ℝ] F) :
    (wedgeCovector θ β).compContinuousLinearMap L =
      wedgeCovector (θ.comp L) (β.compContinuousLinearMap L) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeCovector θ β (fun i => L (v i)) = wedgeCovector (θ.comp L) (β.compContinuousLinearMap L) v
  rw [wedgeCovector_apply, wedgeCovector_apply]
  rfl

end Fiber

section Manifold

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B]

/-- The genuine wedge by a one-form on the source's alternating forms. -/
def nativeWedgeOne {k : ℕ} (α : Form E M 1) (β : Form E M k) : Form E M (k+1) :=
  fun p => (show NativeAlt E (k+1) from wedgeCovector (E := E) (nativeOneCovector (α p)) (β p))

theorem nativeWedgeOne_pullback {k : ℕ} (f : M → B) (α : Form F B 1) (β : Form F B k) :
    Form.pullback (E := E) f (nativeWedgeOne α β) =
      nativeWedgeOne (Form.pullback f α) (Form.pullback f β) := by
  funext p
  let L : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p
  let A : NativeAlt F 1 := α (f p)
  let T : NativeAlt F k := β (f p)
  change (wedgeCovector (nativeOneCovector A) T).compContinuousLinearMap L =
    wedgeCovector (nativeOneCovector (A.compContinuousLinearMap L)) (T.compContinuousLinearMap L)
  rw [nativeOneCovector_comp, wedgeCovector_comp]

theorem nativeInChart_wedgeOne {k : ℕ} (α : Form E M 1) (β : Form E M k) (p : M) :
    Form.inChart (nativeWedgeOne α β) p =
      fun y => wedgeCovector (nativeOneCovector (Form.inChart α p y)) (Form.inChart β p y) := by
  exact nativeWedgeOne_pullback (E := E) (M := E) (chartAt E p).symm α β

theorem nativeInChart_wedgeTwo {k : ℕ} (α : Form E M 2) (β : Form E M k) (p : M) :
    Form.inChart (formWedgeTwo α β) p =
      fun y => wedgeTwo (Form.inChart α p y) (Form.inChart β p y) := by
  exact (formWedgeTwo_pullback (E := E) (M := E) (chartAt E p).symm α β).symm

theorem nativeInChart_sub {k : ℕ} (α β : Form E M k) (p : M) :
    Form.inChart (α-β) p = Form.inChart α p - Form.inChart β p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem nativeWedgeOne_isSmooth {k : ℕ} (α : Form E M 1) (β : Form E M k)
    (hα : α.IsSmooth) (hβ : β.IsSmooth) : (nativeWedgeOne α β).IsSmooth := by
  intro p y hy
  rw [nativeInChart_wedgeOne]
  have hn := (chartAt E p).open_target.mem_nhds hy
  have h := ((hα p y hy).contDiffAt hn)
  exact (coordinateWedgeCovector_smoothAt
    (nativeOneCovector.contDiff.contDiffAt.comp y h)
    ((hβ p y hy).contDiffAt hn)).contDiffWithinAt

theorem nativeWedgeTwo_isSmooth {k : ℕ} (α : Form E M 2) (β : Form E M k)
    (hα : α.IsSmooth) (hβ : β.IsSmooth) : (formWedgeTwo α β).IsSmooth := by
  intro p y hy
  rw [nativeInChart_wedgeTwo]
  have hn := (chartAt E p).open_target.mem_nhds hy
  exact (coordinateWedgeTwo_smoothAt ((hα p y hy).contDiffAt hn) ((hβ p y hy).contDiffAt hn)).contDiffWithinAt

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem nativeForm_eq_of_coord_centres {k : ℕ} {α β : Form E M k}
    (h : ∀ p : M, Form.inChart α p (chartAt E p p) = Form.inChart β p (chartAt E p p)) :
    α = β := by
  funext p
  let e := chartAt E p
  let Ip : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e p)
  let Dp : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let A : M → NativeAlt E k := fun q => α q
  let T : M → NativeAlt E k := fun q => β q
  have he : e.symm (e p) = p := e.left_inv (mem_chart_source E p)
  have hi : Ip.comp Dp = ContinuousLinearMap.id ℝ E :=
    chart_inv_comp_deriv p (mem_chart_source E p)
  have hD := h p
  change (A (e.symm (e p))).compContinuousLinearMap Ip =
    (T (e.symm (e p))).compContinuousLinearMap Ip at hD
  rw [he] at hD
  apply ContinuousAlternatingMap.ext
  intro v
  let w : Fin k → E := v
  have H := congrArg (fun C : NativeAlt E k => C (fun i => Dp (w i))) hD
  have hv : (fun i => Ip (Dp (w i))) = w :=
    funext (fun i => DFunLike.congr_fun hi (w i))
  change A p (fun i => Ip (Dp (w i))) = T p (fun i => Ip (Dp (w i))) at H
  rwa [hv] at H

private theorem nativeExtDerivWithin_of_open {k : ℕ} {f : E → NativeAlt E k}
    {U : Set E} (hU : IsOpen U) {y : E} (hy : y ∈ U) :
    extDerivWithin f U y = extDeriv f y := by
  rw [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds (hU.mem_nhds hy)]

/-- Intrinsic exterior derivative of the actual wedge by a one-form. -/
theorem nativeWedgeOne_exteriorDerivative {k : ℕ} (α : Form E M 1) (β : Form E M k)
    (hα : α.IsSmooth) (hβ : β.IsSmooth) :
    (nativeWedgeOne α β).exteriorDerivative =
      formWedgeTwo α.exteriorDerivative β - nativeWedgeOne α β.exteriorDerivative := by
  apply nativeForm_eq_of_coord_centres
  intro p
  let e := chartAt E p
  let y := e p
  have hy : y ∈ e.target := e.map_source (mem_chart_source E p)
  have hn := e.open_target.mem_nhds hy
  rw [nativeExteriorDerivative_inChart _ (nativeWedgeOne_isSmooth α β hα hβ) p hy,
    nativeInChart_wedgeOne, nativeInChart_sub, nativeInChart_wedgeTwo, nativeInChart_wedgeOne,
    Pi.sub_apply, nativeExteriorDerivative_inChart α hα p hy,
    nativeExteriorDerivative_inChart β hβ p hy,
    nativeExtDerivWithin_of_open e.open_target hy,
    nativeExtDerivWithin_of_open e.open_target hy,
    nativeExtDerivWithin_of_open e.open_target hy]
  let C := fun z => nativeOneCovector (Form.inChart α p z)
  have he : (fun z => nativeOneTensor (C z)) = Form.inChart α p :=
    funext (fun z => nativeOneTensor_covector (Form.inChart α p z))
  have hC : DifferentiableAt ℝ C y :=
    nativeOneCovector.differentiableAt.comp y
      (((hα p y hy).contDiffAt hn).differentiableAt (by simp))
  have hB := ((hβ p y hy).contDiffAt hn).differentiableAt (by simp)
  have H := coordinateWedgeCovector_leibniz hC hB
  rwa [he] at H

variable {a : NativeCircleAction E M} [IsManifold 𝓘(ℝ,F) ∞ B]

/-- Every analytic premise in the earlier monomial comparison is now
proved for a genuine supplied principal projection and connection. -/
theorem nativePrincipalSplitDifferential (P : NativeCircleProjection (F := F) a B)
    (θ : NativeCircleConnection a) :
    NativeSplitDifferentialHypotheses P θ (P.descendedCurvature θ) := by
  constructor
  · exact (P.pullback_descendedCurvature θ).symm
  · intro k β hβ
    exact nativeExteriorDerivative_pullback β hβ P.smooth
  · exact fun α β hα hβ => nativeExteriorDerivative_add α β hα hβ
  · exact fun β hβ => nativePullback_isSmooth β hβ P.smooth
  · exact fun β hβ => nativeWedgeOne_isSmooth θ.oneForm β θ.smooth hβ
  · exact fun β hβ => nativeWedgeOne_exteriorDerivative θ.oneForm β θ.smooth hβ

/-- Unconditional in the analytic identities: the actual smooth monomial
Cartan differential is da+(F−X)b, −db for the specified principal bundle. -/
theorem nativePrincipalCartanMonomial {k : ℕ} (P : NativeCircleProjection (F := F) a B)
    (θ : NativeCircleConnection a) (j : ℕ)
    (α : Form F B (k+1)) (β : Form F B k) (hα : α.IsSmooth) (hβ : β.IsSmooth) :
    nativeCartanMonomial (a := a) j
      (Form.pullback (E := E) P.proj α + θ.wedge (Form.pullback P.proj β)) =
    (Finsupp.single j (Form.pullback (E := E) P.proj
      (α.exteriorDerivative + formWedgeTwo (P.descendedCurvature θ) β)
      - θ.wedge (Form.pullback P.proj β.exteriorDerivative)),
      Finsupp.single (j+1) (-Form.pullback (E := E) P.proj β)) :=
  nativeCartanMonomial_split P θ (nativePrincipalSplitDifferential P θ) j α β hα hβ

end Manifold

end CannasHarness.Smooth.Ch30CartanPrincipal
