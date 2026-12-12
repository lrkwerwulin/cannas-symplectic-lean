import CannasHarness.Chapter05SimplePathCutAndJoin
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A simple closed unit-interval path really gives an embedding of
the usual complex unit circle, using the native endpoint quotient. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05SimpleLoopCircleEmbedding
open Set Function Topology unitInterval
variable {X : Type*} [TopologicalSpace X] {x : X}

def circleOfSimpleLoop (γ : Path x x) : C(AddCircle (1 : ℝ), X) where
  toFun := AddCircle.liftIco 1 0 γ.extend
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (γ.extend_zero.trans γ.extend_one.symm) γ.continuous_extend.continuousOn

theorem circleOfSimpleLoop_coe (γ : Path x x) (t : I) :
    circleOfSimpleLoop γ ((t : ℝ) : AddCircle (1 : ℝ)) = γ t := by
  by_cases ht : t = 1
  · subst t
    have h : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period 1
    change AddCircle.liftIco (1 : ℝ) 0 γ.extend ((1 : ℝ) : AddCircle (1 : ℝ)) = γ 1
    rw [h]
    have he := AddCircle.liftIco_zero_coe_apply
      (f := γ.extend) (by norm_num : (0 : ℝ) ∈ Ico 0 1)
    simpa only [AddCircle.coe_zero, γ.extend_zero, γ.target] using he
  · have hp : (t : ℝ) ∈ Ico 0 1 :=
      ⟨t.2.1, lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))⟩
    exact (AddCircle.liftIco_zero_coe_apply hp).trans (γ.extend_extends' t)

theorem circleOfSimpleLoop_range (γ : Path x x) :
    range (circleOfSimpleLoop γ) = range γ := by
  apply Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    let a := AddCircle.equivIco (1 : ℝ) 0 p
    have ha : (a : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have ha' : (a : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using a.2
      exact ⟨ha'.1, ha'.2.le⟩
    let u : I := ⟨a, ha⟩
    have hu : ((u : ℝ) : AddCircle (1 : ℝ)) = p := AddCircle.coe_equivIco
    exact ⟨u, (circleOfSimpleLoop_coe γ u).symm.trans (congrArg (circleOfSimpleLoop γ) hu)⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨((u : ℝ) : AddCircle (1 : ℝ)), circleOfSimpleLoop_coe γ u⟩

theorem circleOfSimpleLoop_injective (γ : Path x x) (hγ : InjOn γ (Iio (1 : I))) :
    Injective (circleOfSimpleLoop γ) := by
  intro p q hpq
  let a := AddCircle.equivIco (1 : ℝ) 0 p
  let b := AddCircle.equivIco (1 : ℝ) 0 q
  have ha : (a : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using a.2
  have hb : (b : ℝ) ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using b.2
  let u : I := ⟨a, ha.1, ha.2.le⟩
  let v : I := ⟨b, hb.1, hb.2.le⟩
  have hu : ((u : ℝ) : AddCircle (1 : ℝ)) = p := AddCircle.coe_equivIco
  have hv : ((v : ℝ) : AddCircle (1 : ℝ)) = q := AddCircle.coe_equivIco
  have he : γ u = γ v := by
    rw [← circleOfSimpleLoop_coe γ u, ← circleOfSimpleLoop_coe γ v, hu, hv]
    exact hpq
  exact hu.symm.trans ((congrArg (fun t : I => ((t : ℝ) : AddCircle (1 : ℝ)))
    (hγ ha.2 hb.2 he)).trans hv)

/-- The genuine Jordan curve of a native simple loop is a closed
embedding of the usual unit circle with exactly the same image. -/
theorem simple_loop_has_actual_jordan_curve [T2Space X] (γ : Path x x)
    (hγ : InjOn γ (Iio (1 : I))) :
    ∃ J : C(Circle, X), IsClosedEmbedding J ∧ range J = range γ := by
  let E := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let J : C(Circle, X) := (circleOfSimpleLoop γ).comp ⟨E.symm, E.symm.continuous⟩
  have hj : Injective J := (circleOfSimpleLoop_injective γ hγ).comp E.symm.injective
  refine ⟨J, J.continuous.isClosedEmbedding hj, ?_⟩
  change range (circleOfSimpleLoop γ ∘ E.symm) = range γ
  rw [range_comp, E.symm.range_coe, image_univ, circleOfSimpleLoop_range γ]

#print axioms circleOfSimpleLoop_range
#print axioms circleOfSimpleLoop_injective
#print axioms simple_loop_has_actual_jordan_curve
end CannasHarness.Ch05SimpleLoopCircleEmbedding
