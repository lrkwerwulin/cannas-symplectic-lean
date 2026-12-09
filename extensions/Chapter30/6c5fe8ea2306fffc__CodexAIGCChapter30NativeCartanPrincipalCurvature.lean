import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalDescent
import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalGrading

/-! Native degree-two wedge and the coefficient-wise Cartan formula.
The differential bridge below explicitly names the smooth geometric
identities required, separately from the proved tensor and homotopy facts. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section

open scoped ContDiff Manifold
open ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Fiber

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def fiberCovector : NativeAlt E 1 →L[ℝ] E →L[ℝ] ℝ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.symm.toContinuousLinearMap

private theorem fiberCovector_apply (A : NativeAlt E 1) (v : E) : fiberCovector A v = A ![v] := by
  let e := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun f : NativeAlt E 1 => f ![v]) (e.apply_symm_apply A)

private def wedgeCovectorRight {k : ℕ} (β : NativeAlt E k) :
    (E →L[ℝ] ℝ) →L[ℝ] NativeAlt E (k+1) :=
  (alternatizeUncurryFinCLM ℝ E ℝ).comp
    ((ContinuousLinearMap.smulRightL ℝ E (NativeAlt E k)).flip β)

private theorem wedgeCovectorRight_apply {k : ℕ} (β : NativeAlt E k) (θ : E →L[ℝ] ℝ) :
    wedgeCovectorRight β θ = wedgeCovector θ β := rfl

/-- The normalized two-form wedge from twice alternating the two
distinct curvature slots; division by 2 removes their internal permutations. -/
def wedgeTwo {k : ℕ} (Ω : NativeAlt E 2) (β : NativeAlt E k) : NativeAlt E (k+2) :=
  (1/2 : ℝ) • alternatizeUncurryFin
    ((wedgeCovectorRight β).comp (fiberCovector.comp Ω.curryLeft))

theorem wedgeTwo_apply {k : ℕ} (Ω : NativeAlt E 2) (β : NativeAlt E k)
    (v : Fin (k+2) → E) :
    wedgeTwo Ω β v = (1/2 : ℝ) *
      (∑ i : Fin (k+2), (-1 : ℝ)^i.val * ∑ j : Fin (k+1), (-1 : ℝ)^j.val *
        (Ω ![v i,i.removeNth v j] * β (j.removeNth (i.removeNth v)))) := by
  rw [wedgeTwo, ContinuousAlternatingMap.smul_apply, smul_eq_mul, alternatizeUncurryFin_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.comp_apply, wedgeCovectorRight_apply, wedgeCovector_apply,
    fiberCovector_apply, curryLeft_apply_apply]
  have h (j : Fin (k+1)) : Matrix.vecCons (v i) ![i.removeNth v j] =
      ![v i,i.removeNth v j] := rfl
  simp [h]

theorem wedgeTwo_comp {k : ℕ} (Ω : NativeAlt F 2) (β : NativeAlt F k)
    (L : E →L[ℝ] F) :
    wedgeTwo (Ω.compContinuousLinearMap L) (β.compContinuousLinearMap L) =
      (wedgeTwo Ω β).compContinuousLinearMap L := by
  ext v
  change wedgeTwo (Ω.compContinuousLinearMap L) (β.compContinuousLinearMap L) v =
    wedgeTwo Ω β (fun i => L (v i))
  rw [wedgeTwo_apply, wedgeTwo_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hv : (fun u => L (![v i,i.removeNth v j] u)) =
      ![L (v i),L (i.removeNth v j)] := by
    funext u
    refine Fin.cases ?_ (fun x => ?_) u
    · rfl
    · have he : x = 0 := Subsingleton.elim _ _
      subst x
      rfl
  change (-1 : ℝ)^j.val * (Ω (fun u => L (![v i,i.removeNth v j] u)) *
      β (fun l => L (j.removeNth (i.removeNth v) l))) = _
  rw [hv]
  rfl

end Fiber

section Manifold

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace F B]

def formWedgeTwo {k : ℕ} (Ω : Form E M 2) (β : Form E M k) : Form E M (k+2) :=
  fun p => (show NativeAlt E (k+2) from wedgeTwo (E := E) (Ω p) (β p))

theorem formWedgeTwo_pullback {k : ℕ} (f : M → B) (Ω : Form F B 2) (β : Form F B k) :
    formWedgeTwo (Form.pullback (E := E) f Ω) (Form.pullback (E := E) f β) =
      Form.pullback (E := E) f (formWedgeTwo Ω β) := by
  funext p
  exact wedgeTwo_comp (E := E) (F := F) (Ω (f p)) (β (f p))
    (show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)

theorem formPullback_add {k : ℕ} (f : M → B) (α β : Form F B k) :
    Form.pullback (E := E) f (α + β) = Form.pullback f α + Form.pullback f β := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

variable {a : NativeCircleAction E M} (P : NativeCircleProjection (F := F) a B)
    (θ : NativeCircleConnection a)

/-- The minimal explicit native geometric differential inputs. They are
separate from the proved basic tensor descent and the polynomial deformation. -/
structure NativeSplitDifferentialHypotheses (Fω : Form F B 2) : Prop where
  curvature_pullback : θ.oneForm.exteriorDerivative = Form.pullback (E := E) P.proj Fω
  natural : ∀ {k : ℕ} (β : Form F B k), β.IsSmooth →
    (Form.pullback (E := E) P.proj β).exteriorDerivative = Form.pullback P.proj β.exteriorDerivative
  add : ∀ {k : ℕ} (α β : Form E M k), α.IsSmooth → β.IsSmooth →
    (α+β).exteriorDerivative = α.exteriorDerivative + β.exteriorDerivative
  smooth_pullback : ∀ {k : ℕ} (β : Form F B k), β.IsSmooth →
    (Form.pullback (E := E) P.proj β).IsSmooth
  smooth_conn_wedge : ∀ {k : ℕ} (β : Form E M k), β.IsSmooth → (θ.wedge β).IsSmooth
  leibniz_one : ∀ {k : ℕ} (β : Form E M k), β.IsSmooth →
    (θ.wedge β).exteriorDerivative =
      formWedgeTwo θ.oneForm.exteriorDerivative β - θ.wedge β.exteriorDerivative

/-- The actual two polynomial terms of d_Cartan applied to β X^j.
The distinct output form degrees retain the differential's genuine bigrading. -/
def nativeCartanMonomial {k : ℕ} (j : ℕ) (β : Form E M (k+1)) :
    PolyCoeff (Form E M (k+2)) × PolyCoeff (Form E M k) :=
  (Finsupp.single j β.exteriorDerivative, Finsupp.single (j+1) (-a.insert β))

/-- Excepting the listed native differential identities, no decomposition or
Cartan comparison is assumed. This proves every monomial of the formula
`d a+(F−X)b, −d b`, with the two polynomial exponents kept distinct. -/
theorem nativeCartanMonomial_split {k : ℕ} {Fω : Form F B 2}
    (H : NativeSplitDifferentialHypotheses P θ Fω) (j : ℕ)
    (α : Form F B (k+1)) (β : Form F B k) (hα : α.IsSmooth) (hβ : β.IsSmooth) :
    nativeCartanMonomial (a := a) j
      (Form.pullback (E := E) P.proj α + θ.wedge (Form.pullback P.proj β)) =
    (Finsupp.single j (Form.pullback (E := E) P.proj (α.exteriorDerivative + formWedgeTwo Fω β)
      - θ.wedge (Form.pullback P.proj β.exteriorDerivative)),
      Finsupp.single (j+1) (-Form.pullback (E := E) P.proj β)) := by
  have hβ' := H.smooth_pullback β hβ
  have hI : a.insert (Form.pullback (E := E) P.proj α) = 0 := by
    funext p
    exact (horizontal_succ_iff _ _).mp ((P.pullback_basic α).2 p)
  have hW := θ.wedge_insert_horizontal (Form.pullback (E := E) P.proj β) (P.pullback_basic β).2
  have hIns : a.insert (Form.pullback (E := E) P.proj α + θ.wedge (Form.pullback P.proj β)) =
      Form.pullback (E := E) P.proj β := by
    have hInsAdd (x y : Form E M (k+1)) : a.insert (x+y) = a.insert x + a.insert y := by
      funext p
      exact DFunLike.congr_fun (curryLeft_add
        (show NativeAlt E _ from x p) (show NativeAlt E _ from y p)) (a.generator p)
    rw [hInsAdd,hI,hW,zero_add]
  apply Prod.ext
  · simp only [nativeCartanMonomial]
    congr 1
    rw [H.add _ _ (H.smooth_pullback α hα) (H.smooth_conn_wedge _ hβ'),
      H.natural α hα, H.leibniz_one _ hβ', H.curvature_pullback,
      formWedgeTwo_pullback, H.natural β hβ, formPullback_add, add_sub_assoc]
  · simp only [nativeCartanMonomial, hIns]

end Manifold

end CannasHarness.Smooth.Ch30CartanPrincipal
