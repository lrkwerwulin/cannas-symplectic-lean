import CannasHarness.Chapter22ActualHW17CoadjointOrbitChartTwoForm
import CannasHarness.Chapter22ActualHW17TwoFormCartanThree

/-! Original Homework 17 (5): the KKS tensor on the genuine coadjoint
orbit is closed. Its actual spanning fundamental fields and exact
coadjoint commutator reduce the local exterior derivative to Jacobi. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology CannasHarness.Smooth.Ch22HW17.NativeGroup
open Function Filter Set
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)
local notation "𝔤" => GroupLieAlgebra I G

local instance nativeOrbitClosedE_complete : CompleteSpace E := FiniteDimensional.complete ℝ E

local instance nativeOrbitClosedLieThree : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((3:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)

theorem nativeOrbitChartFundamental_commutator (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) (X Y : 𝔤) :
    let W := nativeOrbitChartGenerator I ξ g
    fderiv ℝ (fun t => W t Y) r (W r X) - fderiv ℝ (fun t => W t X) r (W r Y) =
      -(W r (⁅X,Y⁆ : 𝔤)) := by
  let W := nativeOrbitChartGenerator I ξ g
  let V := nativeOrbitChartValue I ξ g
  let L := nativeOrbitChartValueProjector I ξ g
  let A := actualCoadjointFundamentalOperator (G := G) I
  let d := fderiv ℝ V r
  have hV : DifferentiableAt ℝ V r := (nativeOrbitChartValue_smoothAt I ξ g hr).differentiableAt (by simp)
  have hder (Z : 𝔤) : fderiv ℝ (fun t => W t Z) r = (L.comp (A Z)).comp d :=
    ((L.comp (A Z)).hasFDerivAt.comp r hV.hasFDerivAt).fderiv
  have hD (Z : 𝔤) : d (W r Z) = A Z (V r) :=
    congrArg (fun C : E →L[ℝ] D => C Z) (nativeOrbitChartGenerator_geometry I ξ g hr).2.2
  change fderiv ℝ (fun t => W t Y) r (W r X) - fderiv ℝ (fun t => W t X) r (W r Y) =
    -(W r (⁅X,Y⁆ : 𝔤))
  rw [hder,hder]
  change L (A Y (d (W r X))) - L (A X (d (W r Y))) = -L (A (⁅X,Y⁆ : 𝔤) (V r))
  rw [hD X,hD Y,← L.map_sub]
  rw [actualCoadjointFundamentalOperator_antiBracket (G := G) I (V r) X Y,L.map_neg]

private theorem nativeOrbitChartKks_moving_eval_derivative (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) (X Y Z : 𝔤) :
    let W := nativeOrbitChartGenerator I ξ g
    let form := nativeOrbitChartKksTwoForm I ξ g
    let η := nativeOrbitChartValue I ξ g
    fderiv ℝ (fun t => form t ![W t X,W t Y]) r (W r Z) =
      η r (show E from (⁅⁅X,Y⁆,Z⁆ : 𝔤)) := by
  let W := nativeOrbitChartGenerator I ξ g
  let form := nativeOrbitChartKksTwoForm I ξ g
  let η := nativeOrbitChartValue I ξ g
  let v : 𝔤 := ⁅X,Y⁆
  let L : D →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (show E from v)
  have he : (fun t => form t ![W t X,W t Y]) =ᶠ[𝓝 r] (fun t => L (η t)) := by
    filter_upwards [(nativeTranslatedOrbitChart I ξ g).open_target.mem_nhds hr] with t ht
    exact nativeOrbitChartKksTwoForm_generator I ξ g ht X Y
  have hη : DifferentiableAt ℝ η r := (nativeOrbitChartValue_smoothAt I ξ g hr).differentiableAt (by simp)
  have h := (L.hasFDerivAt.comp r hη.hasFDerivAt).fderiv
  have hD : fderiv ℝ η r (W r Z) = actualCoadjointFundamentalOperator (G := G) I Z (η r) :=
    congrArg (fun C : E →L[ℝ] D => C Z) (nativeOrbitChartGenerator_geometry I ξ g hr).2.2
  change fderiv ℝ (fun t => form t ![W t X,W t Y]) r (W r Z) =
    η r (show E from (⁅v,Z⁆ : 𝔤))
  rw [he.fderiv_eq]
  have hv := congrArg (fun A : R[ξ] →L[ℝ] ℝ => A (W r (show E from Z))) h
  exact hv.trans ((congrArg L hD).trans (actualCoadjointFundamentalOperator_apply I (η r) Z v))

theorem nativeOrbitChartKksTwoForm_closed (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) :
    extDeriv (nativeOrbitChartKksTwoForm I ξ g) r = 0 := by
  let W := nativeOrbitChartGenerator I ξ g
  let form := nativeOrbitChartKksTwoForm I ξ g
  let η := nativeOrbitChartValue I ξ g
  let B := nativeOrbitChartKksBilinCLM I ξ g r
  have hs : Function.Surjective (W r) := (nativeOrbitChartGenerator_geometry I ξ g hr).2.1
  have hω : DifferentiableAt ℝ form r := (nativeOrbitChartKksTwoForm_smoothAt I ξ g hr).differentiableAt (by simp)
  have hW (Z : 𝔤) : DifferentiableAt ℝ (fun t => W t Z) r :=
    ((ContinuousLinearMap.apply ℝ R[ξ] (show E from Z)).hasFDerivAt.comp r
      ((nativeOrbitChartGenerator_smoothAt I ξ g hr).differentiableAt (by simp)).hasFDerivAt).differentiableAt
  have hB (X Y : 𝔤) : B (W r X) (W r Y) = η r (show E from (⁅X,Y⁆ : 𝔤)) :=
    nativeOrbitChartKksBilin_generator I ξ g hr X Y
  ext a : 1
  obtain ⟨X,hX⟩ := hs (a 0)
  obtain ⟨Y,hY⟩ := hs (a 1)
  obtain ⟨Z,hZ⟩ := hs (a 2)
  let X' : 𝔤 := X
  let Y' : 𝔤 := Y
  let Z' : 𝔤 := Z
  have ha : a = ![W r X',W r Y',W r Z'] := by
    funext i
    fin_cases i
    · exact hX.symm
    · exact hY.symm
    · exact hZ.symm
  rw [ha]
  have h := actual_extDeriv_two_apply_three_fields B
    (nativeOrbitChartKksTwoForm_literal I ξ g r)
    (nativeOrbitChartKksBilinCLM_skew I ξ g r)
    hω (hW X') (hW Y') (hW Z')
  rw [nativeOrbitChartKks_moving_eval_derivative I ξ g hr Y' Z' X',
    nativeOrbitChartKks_moving_eval_derivative I ξ g hr X' Z' Y',
    nativeOrbitChartKks_moving_eval_derivative I ξ g hr X' Y' Z',
    nativeOrbitChartFundamental_commutator I ξ g hr X' Y',
    nativeOrbitChartFundamental_commutator I ξ g hr X' Z',
    nativeOrbitChartFundamental_commutator I ξ g hr Y' Z'] at h
  simp only [map_neg,neg_apply] at h
  let s₁ : ℝ := η r (show E from (⁅⁅Y',Z'⁆,X'⁆ : 𝔤))
  let s₂ : ℝ := η r (show E from (⁅⁅X',Z'⁆,Y'⁆ : 𝔤))
  let s₃ : ℝ := η r (show E from (⁅⁅X',Y'⁆,Z'⁆ : 𝔤))
  let b₁ : ℝ := B (W r (⁅X',Y'⁆ : 𝔤)) (W r Z')
  let b₂ : ℝ := B (W r (⁅X',Z'⁆ : 𝔤)) (W r Y')
  let b₃ : ℝ := B (W r (⁅Y',Z'⁆ : 𝔤)) (W r X')
  have h1 : b₁ = s₃ := hB (⁅X',Y'⁆ : 𝔤) Z'
  have h2 : b₂ = s₂ := hB (⁅X',Z'⁆ : 𝔤) Y'
  have h3 : b₃ = s₁ := hB (⁅Y',Z'⁆ : 𝔤) X'
  change extDeriv form r ![W r X',W r Y',W r Z'] =
    s₁ - s₂ + s₃ - (-b₁) + (-b₂) - (-b₃) at h
  rw [h1,h2,h3] at h
  have hj : (⁅⁅Y',Z'⁆,X'⁆ - ⁅⁅X',Z'⁆,Y'⁆ + ⁅⁅X',Y'⁆,Z'⁆ : 𝔤) = 0 := by
    rw [← lie_skew (⁅Y',Z'⁆ : 𝔤) X',leibniz_lie X' Y' Z',
      ← lie_skew (⁅X',Z'⁆ : 𝔤) Y']
    abel
  have hjη := congrArg (fun z : 𝔤 => η r z) hj
  change η r (show E from (⁅⁅Y',Z'⁆,X'⁆ - ⁅⁅X',Z'⁆,Y'⁆ + ⁅⁅X',Y'⁆,Z'⁆ : 𝔤)) = η r 0 at hjη
  rw [(η r).map_add,(η r).map_sub,(η r).map_zero] at hjη
  change extDeriv form r ![W r X',W r Y',W r Z'] = (0 : ℝ)
  have hscalar : s₁ - s₂ + s₃ = 0 := hjη
  rw [h]
  linarith only [hscalar]

/-- The tensor is the same named native one at each actual point. In each
genuine orbit chart its continuous alternating pullback is smooth and
its exterior derivative vanishes identically on the full chart target. -/
theorem homework17_5_actual_native_orbit_closed_twoForm (ξ : D) :
    ∀ g : G, (ContDiffOn ℝ ∞ (nativeOrbitChartKksTwoForm I ξ g)
      (nativeTranslatedOrbitChart I ξ g).target) ∧
      ∀ r ∈ (nativeTranslatedOrbitChart I ξ g).target,
        extDeriv (nativeOrbitChartKksTwoForm I ξ g) r = 0 := by
  intro g
  exact ⟨fun _ hr => (nativeOrbitChartKksTwoForm_smoothAt I ξ g hr).contDiffWithinAt,
    fun _ hr => nativeOrbitChartKksTwoForm_closed I ξ g hr⟩

#print axioms nativeOrbitChartFundamental_commutator
#print axioms nativeOrbitChartKksTwoForm_closed
#print axioms homework17_5_actual_native_orbit_closed_twoForm
end CannasHarness.Smooth.Ch22HW17.NativeGroup
