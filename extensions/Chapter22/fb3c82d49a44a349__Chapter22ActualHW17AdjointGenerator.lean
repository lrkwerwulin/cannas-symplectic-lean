import CannasHarness.Chapter22ActualHW17GroupProductGerm
import CannasHarness.Chapter22ActualHW17MixedPartial
import CannasHarness.Chapter22ActualHW17CoadjointDifferential
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Cannas HW17 (1) and (2): the genuine group Ad/coAd differentials.
The group law in a single chart is differentiated twice; mixed partial
symmetry compares the left and right translational fields. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter VectorField
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "χ" => extChartAt I (1 : G)
local notation "a" => (extChartAt I (1 : G)) (1 : G)
local notation "J" => 𝓘(ℝ,E)
local notation "V" => (E →L[ℝ] E)

theorem actualLeftPartial_smooth_one :
    ContDiffAt ℝ 1 (actualLeftPartial (G := G) I) a := by
  have h : ContDiffAt ℝ 2 (uncurry (fun u v : E => actualProductInChart (G := G) I (u,v))) (a,a) :=
    (actualProductInChart_smoothAtBase (G := G) I).of_le (by
      change ((2:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)
  exact h.fderiv (g := fun _ => a) contDiffAt_const (by norm_num)

theorem actualRightPartial_smooth_one :
    ContDiffAt ℝ 1 (actualRightPartial (G := G) I) a := by
  have hm := actualProductInChart_smoothAtBase (G := G) I
  have hswap : ContDiffAt ℝ ∞ Prod.swap (a,a) :=
    contDiffAt_snd.prodMk contDiffAt_fst
  have h : ContDiffAt ℝ 2 (uncurry (fun u v : E => actualProductInChart (G := G) I (v,u))) (a,a) :=
    (hm.comp (a,a) hswap).of_le (by
      change ((2:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)
  exact h.fderiv (g := fun _ => a) contDiffAt_const (by norm_num)

theorem actualAdjointInChart_smooth :
    ContDiffAt ℝ ∞ (actualAdjointInChart (G := G) I) a := by
  have h := (actualAdjoint_smooth (G := G) I).contMDiffAt (x := (1 : G))
  have hs := actualGroupChartSymm_smoothAtBase (G := G) I
  exact (h.comp_of_eq hs (actualGroupChartBase (G := G) I)).contDiffAt

omit [LieGroup I ∞ G] [I.Boundaryless] in
private theorem opValue_fderiv {A : E → V} (h : DifferentiableAt ℝ A a) (X Y : E) :
    fderiv ℝ (fun u => A u Y) a X = (fderiv ℝ A a X) Y := by
  let ev : V →L[ℝ] E := ContinuousLinearMap.apply ℝ E Y
  have hh := (ev.hasFDerivAt.comp a h.hasFDerivAt).fderiv
  change fderiv ℝ (fun u => A u Y) a = _ at hh
  rw [hh]
  rfl

theorem actualLeftPartial_linear_variation (X Y : GroupLieAlgebra I G) :
    fderiv ℝ (fun u => actualLeftPartial (G := G) I u Y) a X =
      fderiv ℝ (fun u => actualRightPartial (G := G) I u Y) a X +
      (show E from actualAdjointDerivative I X Y) := by
  let A : E → V := actualAdjointInChart (G := G) I
  let R : E → V := actualRightPartial (G := G) I
  let L : E → V := actualLeftPartial (G := G) I
  have hdA : DifferentiableAt ℝ A a :=
    (actualAdjointInChart_smooth (G := G) I).differentiableAt (by simp)
  have hdR : DifferentiableAt ℝ R a :=
    (actualRightPartial_smooth_one (G := G) I).differentiableAt (by norm_num)
  have hdL : DifferentiableAt ℝ L a :=
    (actualLeftPartial_smooth_one (G := G) I).differentiableAt (by norm_num)
  have hL : L =ᶠ[𝓝 a] (fun u => (R u).comp (A u)) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds
      (mem_extChartAt_target (1 : G))] with u hu
    exact actualLeftPartial_eq_right_comp_adjoint I u hu
  have ht := (hdR.hasFDerivAt.clm_comp hdA.hasFDerivAt).fderiv
  have hR0 : R a = ContinuousLinearMap.id ℝ E := actualRightPartial_atBase (G := G) I
  have hA0 : A a = ContinuousLinearMap.id ℝ E := actualAdjointInChart_atBase (G := G) I
  have hder : (fderiv ℝ A a X) Y = (show E from actualAdjointDerivative I X Y) := by
    have h := actualAdjointInChart_fderiv (G := G) I
    change fderiv ℝ A a = _ at h
    rw [h]
    rfl
  change fderiv ℝ (fun u => L u Y) a X = fderiv ℝ (fun u => R u Y) a X + _
  rw [opValue_fderiv I hdL,opValue_fderiv I hdR,hL.fderiv_eq,ht,hR0,hA0,← hder]
  change (fderiv ℝ A a X) Y + (fderiv ℝ R a X) Y =
    (fderiv ℝ R a X) Y + (fderiv ℝ A a X) Y
  exact add_comm _ _

/-- The vector field in the same extended chart as the multiplication germ. -/
def actualChartLeftField (X : GroupLieAlgebra I G) (u : E) : E :=
  mpullbackWithin J I (χ).symm (mulInvariantVectorField X) (range I) u

theorem actualChartLeftField_eventually (X : GroupLieAlgebra I G) :
    actualChartLeftField I X =ᶠ[𝓝 a] (fun u => actualLeftPartial (G := G) I u X) := by
  filter_upwards [(isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds
    (mem_extChartAt_target (1 : G))] with u hu
  have hinv :
      (mfderivWithin J I (χ).symm (range I) u).inverse =
        mfderiv I J χ ((χ).symm u) :=
    ContinuousLinearMap.inverse_eq
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hu)
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hu)
  rw [actualLeftPartial_eq_mfderiv I u hu]
  change (mfderivWithin J I (χ).symm (range I) u).inverse
      (mfderiv I I (fun g : G => (χ).symm u * g) 1 X) = _
  rw [hinv]
  rfl

theorem actualLieBracket_in_chart (X Y : GroupLieAlgebra I G) :
    ⁅X,Y⁆ =
      fderiv ℝ (fun u => actualLeftPartial (G := G) I u Y) a X -
      fderiv ℝ (fun u => actualLeftPartial (G := G) I u X) a Y := by
  rw [GroupLieAlgebra.bracket_def,← mlieBracketWithin_univ,mlieBracketWithin_apply,
    mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  have hh : (χ).symm ⁻¹' (univ : Set G) ∩ range I = univ := by simp [I.range_eq_univ]
  rw [hh,lieBracketWithin_univ]
  change lieBracket ℝ (actualChartLeftField I X) (actualChartLeftField I Y) a = _
  have hX := actualChartLeftField_eventually I X
  have hY := actualChartLeftField_eventually I Y
  unfold lieBracket
  rw [hX.fderiv_eq,hY.fderiv_eq,hX.eq_of_nhds,hY.eq_of_nhds,actualLeftPartial_atBase]
  rfl

/-- Cannas HW17 (1) for the actual adjoint action on the native group Lie
algebra, whose bracket is defined by left-invariant vector fields. -/
theorem homework17_1_actual_adjoint_generator (X Y : GroupLieAlgebra I G) :
    actualAdjointDerivative I X Y = ⁅X,Y⁆ := by
  rw [actualLieBracket_in_chart]
  have hm : ContDiffAt ℝ 2 (actualProductInChart (G := G) I) (a,a) :=
    (actualProductInChart_smoothAtBase (G := G) I).of_le (by
      change ((2:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)
  have hmix := actualMixedPartial_germ hm (show E from Y) (show E from X)
  change fderiv ℝ (fun u => actualLeftPartial (G := G) I u X) a Y =
    fderiv ℝ (fun u => actualRightPartial (G := G) I u Y) a X at hmix
  rw [hmix,actualLeftPartial_linear_variation I X Y,add_sub_cancel_left]

/-- Cannas HW17 (2) with exactly the printed order `ξ([Y,X])`. -/
theorem homework17_2_actual_coadjoint_generator [CompleteSpace E]
    (ξ : E →L[ℝ] ℝ) (X Y : GroupLieAlgebra I G) :
    actualCoadjointOrbitDerivative (G := G) I ξ X Y =
      ξ (show E from (⁅Y,X⁆ : GroupLieAlgebra I G)) := by
  rw [actualCoadjointOrbitDerivative_apply,homework17_1_actual_adjoint_generator,← map_neg]
  letI : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((3:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  exact congrArg (fun z : GroupLieAlgebra I G => ξ z) (lie_skew Y X)

#print axioms actualLeftPartial_linear_variation
#print axioms actualLieBracket_in_chart
#print axioms homework17_1_actual_adjoint_generator
#print axioms homework17_2_actual_coadjoint_generator
end CannasHarness.Smooth.Ch22HW17.NativeGroup
