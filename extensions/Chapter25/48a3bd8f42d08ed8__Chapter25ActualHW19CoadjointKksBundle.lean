import CannasHarness.Chapter25ActualHW19CoadjointOrbitAction
import CannasHarness.Chapter22ActualHW17CoadjointOrbitClosedTwoForm

/-! The actual native KKS field packaged as a symplectic form for
Cannas HW19 (3). The chartwise HW17 (5) result is reused, not reproved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff CannasHarness.Smooth.Ch22HW17.NativeGroup
open Set ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]
local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" ξ "]" => NativeCoadjointOrbit (G := G) I ξ
local notation "R[" ξ "]" => OrbitHorzAt I ξ (1 : G)
local notation "J[" ξ "]" => 𝓘(ℝ,R[ξ])
local notation "𝔤" => GroupLieAlgebra I G

def actualBookOrbitKksBilinCLM (ξ : D) (q : Q[ξ]) :
    R[ξ] →L[ℝ] (R[ξ] →L[ℝ] ℝ) :=
  let C : (R[ξ] →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (R[ξ] →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  LinearMap.toContinuousLinearMap (C.toLinearMap.comp (actualNativeOrbitPointKksForm I ξ q))

private theorem actualBookOrbitKksBilinCLM_skew (ξ : D) (q : Q[ξ]) (u v : R[ξ]) :
    actualBookOrbitKksBilinCLM I ξ q u v = -actualBookOrbitKksBilinCLM I ξ q v u := by
  let A := actualBookOrbitKksBilinCLM I ξ q
  have h (w : R[ξ]) : A w w = 0 := actualNativeOrbitPointKksForm_alternating I ξ q w
  have hs := h (u+v)
  simp only [map_add, _root_.add_apply,h u,h v,zero_add,add_zero] at hs
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm (A u v) (A v u)).trans hs)

/-- The same accepted pointwise KKS form, as an honest field of
continuous alternating native tensors. -/
def actualBookOrbitKksTwoForm (ξ : D) : Form R[ξ] Q[ξ] 2 :=
  fun q => actualAltTwoFromBilinear (actualBookOrbitKksBilinCLM I ξ q)

theorem actualBookOrbitKksTwoForm_eval (ξ : D) (q : Q[ξ]) (u v : R[ξ]) :
    Form.eval₂ (actualBookOrbitKksTwoForm I ξ) q u v =
      actualNativeOrbitPointKksForm I ξ q u v :=
  actualAltTwoFromBilinear_apply_skew _ (actualBookOrbitKksBilinCLM_skew I ξ q) u v

/-- The literal chart pullback of the packaged field is the exact
accepted smooth and closed chartwise form. -/
theorem actualBookOrbitKksTwoForm_chart (ξ : D) (g : G) :
    Form.pullback (E := R[ξ]) (nativeTranslatedOrbitChart I ξ g).symm
      (actualBookOrbitKksTwoForm I ξ) = nativeOrbitChartKksTwoForm I ξ g := by
  funext r
  let e := nativeTranslatedOrbitChart I ξ g
  let T := nativeOrbitChartTangentPullback I ξ g r
  ext vs
  have hv : ![vs 0,vs 1] = vs := by
    funext i
    fin_cases i <;> rfl
  have hT : ![T (vs 0),T (vs 1)] = T ∘ vs := by
    funext i
    fin_cases i <;> rfl
  change ((actualBookOrbitKksTwoForm I ξ) (e.symm r)).compContinuousLinearMap T vs = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  calc
    _ = ((actualBookOrbitKksTwoForm I ξ) (e.symm r)) ![T (vs 0),T (vs 1)] :=
      congrArg ((actualBookOrbitKksTwoForm I ξ) (e.symm r)) hT.symm
    _ = actualNativeOrbitPointKksForm I ξ (e.symm r) (T (vs 0)) (T (vs 1)) :=
      actualBookOrbitKksTwoForm_eval I ξ (e.symm r) _ _
    _ = nativeOrbitChartKksTwoForm I ξ g r ![vs 0,vs 1] :=
      (nativeOrbitChartKksTwoForm_literal I ξ g r (vs 0) (vs 1)).symm
    _ = _ := congrArg (nativeOrbitChartKksTwoForm I ξ g r) hv

theorem actualBookOrbitKksTwoForm_inChart (ξ : D) (q : Q[ξ]) :
    Form.inChart (actualBookOrbitKksTwoForm I ξ) q =
      nativeOrbitChartKksTwoForm I ξ
        ((nativeOrbitProjection_surjective (G := G) I ξ q).choose) :=
  actualBookOrbitKksTwoForm_chart I ξ _

/-- Genuine bundled symplectic form on the original homogeneous orbit. -/
def actualBookOrbitKksSymplectic (ξ : D) : SymplecticForm R[ξ] Q[ξ] := by
  refine ⟨actualBookOrbitKksTwoForm I ξ,?_,?_,?_⟩
  · intro q
    let g := (nativeOrbitProjection_surjective (G := G) I ξ q).choose
    rw [actualBookOrbitKksTwoForm_inChart]
    exact (homework17_5_actual_native_orbit_closed_twoForm I ξ g).1
  · intro q r hr
    let g := (nativeOrbitProjection_surjective (G := G) I ξ q).choose
    let e := nativeTranslatedOrbitChart I ξ g
    have hrt : r ∈ e.target := hr
    rw [actualBookOrbitKksTwoForm_inChart]
    change extDerivWithin (nativeOrbitChartKksTwoForm I ξ g) e.target r = 0
    rw [extDerivWithin,fderivWithin_of_isOpen e.open_target hrt]
    exact (homework17_5_actual_native_orbit_closed_twoForm I ξ g).2 r hrt
  · intro q u hu
    apply actualNativeOrbitPointKksForm_nondegenerate I ξ q
    intro v
    exact (actualBookOrbitKksTwoForm_eval I ξ q u v).symm.trans (hu v)

theorem actualBookOrbitKksSymplectic_generators (ξ : D) (q : Q[ξ]) (X Y : 𝔤) :
    Form.eval₂ (actualBookOrbitKksSymplectic I ξ).form q
      (actualBookCoadjointOrbitGenerator I ξ q X)
      (actualBookCoadjointOrbitGenerator I ξ q Y) =
      nativeOrbitValue I ξ q (show E from (⁅X,Y⁆ : 𝔤)) := by
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  change Form.eval₂ (actualBookOrbitKksTwoForm I ξ) (nativeOrbitProjection I ξ g) _ _ = _
  rw [actualBookOrbitKksTwoForm_eval,actualBookCoadjointOrbitGenerator_projection,
    nativeOrbitValue_projection,actualNativeOrbitPointKksForm_generator]

#print axioms actualBookOrbitKksTwoForm_eval
#print axioms actualBookOrbitKksTwoForm_chart
#print axioms actualBookOrbitKksSymplectic
#print axioms actualBookOrbitKksSymplectic_generators
end CannasHarness.Smooth.Ch22HW17.NativeGroup
