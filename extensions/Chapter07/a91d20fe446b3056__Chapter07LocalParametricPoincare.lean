import CannasHarness.Chapter07NativeTwoFormVariation
import NativeRelativeFormLocal
import NativeDHSmoothParameterHigher

/-! Genuine local smooth primitive selection for parameter families.
The primitive is an actual radial Bochner integral, smooth in ALL free
parameters and spatial coordinates. Spatial closedness is an input about
the given form, not a primitive or a smooth-selection axiom. This is local
support for Moser II, not a global compact-manifold gluing theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch07ParametricPoincare
open Ch07TwoFormVariation Ch10GrayNativeContactCoordinates
open NativeRelativeFormHomotopy

universe u
variable {D E : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def parameterPrimitive (A : D × E → E [⋀^Fin 2]→L[ℝ] ℝ) (q : D × E) : E →L[ℝ] ℝ :=
  oneForm (fun x : E => twoToBilin (A (q.1,x))) 0 q.2

def parameterPrimitiveAlt (A : D × E → E [⋀^Fin 2]→L[ℝ] ℝ) (q : D × E) :
    E [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1) (parameterPrimitive A q)

private def parameterIntegrand (A : D × E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (z : (D × E) × ℝ) : E →L[ℝ] ℝ :=
  integrand (fun x : E => twoToBilin (A (z.1.1,x))) 0 z.1.2 z.2

private theorem star_stable {V : Set E} (hV : StarConvex ℝ 0 V) :
    HomotopyStable (0 : End E) V := by
  intro x hx t ht
  simpa [pathMap,move] using hV.smul_mem hx ht.1 ht.2

/-- The true radial primitive has jointly smooth dependence on every free
parameter, not just smoothness for each fixed parameter separately. -/
theorem parameterPrimitive_joint_smooth
    (A : D × E → E [⋀^Fin 2]→L[ℝ] ℝ) {U : Set D} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hStar : StarConvex ℝ 0 V)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (parameterPrimitive A) (U ×ˢ V) := by
  letI : NormedAddCommGroup (BilinearForm E) := ContinuousLinearMap.toNormedAddCommGroup
  let R : End E := 0
  have hP : ContDiff ℝ ∞ (fun z : (D × E) × ℝ => pathMap R z.2) :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  have hPx : ContDiff ℝ ∞ (fun z : (D × E) × ℝ => pathMap R z.2 z.1.2) :=
    hP.clm_apply (contDiff_snd.comp contDiff_fst)
  have hM : ContDiff ℝ ∞ (fun z : (D × E) × ℝ => move R z.1.2) :=
    (move R).contDiff.comp (contDiff_snd.comp contDiff_fst)
  have hQ : ContDiff ℝ ∞ (fun z : (D × E) × ℝ => (z.1.1,pathMap R z.2 z.1.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk hPx
  have hMap : MapsTo (fun z : (D × E) × ℝ => (z.1.1,pathMap R z.2 z.1.2))
      ((U ×ˢ V) ×ˢ NativeDHSmoothParameterIntegral.I) (U ×ˢ V) := by
    intro z hz
    exact ⟨hz.1.1,star_stable hStar z.1.2 hz.1.2 z.2 hz.2⟩
  have hT : ContDiff ℝ ∞ (twoToBilin (F := E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := BilinearForm E) (twoToBilin (F := E))
  have hB : ContDiffOn ℝ ∞ (fun z : (D × E) × ℝ =>
      twoToBilin (A (z.1.1,pathMap R z.2 z.1.2)))
      ((U ×ˢ V) ×ˢ NativeDHSmoothParameterIntegral.I) :=
    hT.comp_contDiffOn (hA.comp hQ.contDiffOn hMap)
  have hI : ContDiffOn ℝ ∞ (parameterIntegrand A)
      ((U ×ˢ V) ×ˢ NativeDHSmoothParameterIntegral.I) :=
    (hB.clm_apply hM.contDiffOn).clm_comp hP.contDiffOn
  exact NativeDHSmoothParameterHigher.contDiffOn_parameter_integral (hU.prod hV)
    (parameterIntegrand A) hI

theorem parameterPrimitiveAlt_joint_smooth
    (A : D × E → E [⋀^Fin 2]→L[ℝ] ℝ) {U : Set D} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hStar : StarConvex ℝ 0 V)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (parameterPrimitiveAlt A) (U ×ˢ V) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).contDiff.comp_contDiffOn (parameterPrimitive_joint_smooth A hU hV hStar hA)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem parameterPrimitiveAlt_center
    (A : D × E → E [⋀^Fin 2]→L[ℝ] ℝ) (s : D) :
    parameterPrimitiveAlt A (s,0) = 0 := by
  have H := oneForm_eq_zero_of_fixed (fun x : E => twoToBilin (A (s,x))) (0 : End E) 0 (by simp)
  change (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)) (oneForm (fun x : E => twoToBilin (A (s,x))) 0 0)=0
  rw [H,map_zero]

/-- Actual native spatial exterior equality for each parameter, derived
from closedness by the genuine radial integral, not included as a witness. -/
theorem parameterPrimitiveAlt_exterior
    (A : D × E → E [⋀^Fin 2]→L[ℝ] ℝ) {U : Set D} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hStar : StarConvex ℝ 0 V)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V))
    (hClosed : ∀ s∈U, ∀ x∈V, extDeriv (fun y : E => A (s,y)) x=0)
    (s : D) (hs : s∈U) (x : E) (hx : x∈V) :
    extDeriv (fun y : E => parameterPrimitiveAlt A (s,y)) x=A (s,x) := by
  let B : E → BilinearForm E := fun y => twoToBilin (A (s,y))
  letI : NormedAddCommGroup (BilinearForm E) := ContinuousLinearMap.toNormedAddCommGroup
  have hAs : ContDiffOn ℝ ∞ (fun y : E => A (s,y)) V :=
    hA.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨hs,hy⟩)
  have hT : ContDiff ℝ ∞ (twoToBilin (F := E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := BilinearForm E) (twoToBilin (F := E))
  have hB : ContDiffOn ℝ 1 B V := contDiffOn_infty.mp (hT.comp_contDiffOn hAs) 1
  have hskew : ∀ y∈V, ∀ a b, B y a b= -B y b a := fun y _ a b =>
    twoToBilin_skew (A (s,y)) a b
  have hc : ∀ y∈V, ∀ a b c, fderiv ℝ B y a b c+fderiv ℝ B y b c a+fderiv ℝ B y c a b=0 := by
    intro y hy a b c
    have hD := ((hAs y hy).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
    exact twoToBilin_closed_cyclic (fun z => A (s,z)) hD (hClosed s hs y hy) a b c
  have hAlt : ContDiffOn ℝ ∞ (fun y : E => parameterPrimitiveAlt A (s,y)) V :=
    (parameterPrimitiveAlt_joint_smooth A hU hV hStar hA).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨hs,hy⟩)
  have hDAlt := ((hAlt x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have he : (fun y : E => unbundleOne (parameterPrimitiveAlt A (s,y))) =
      oneForm B 0 := by
    funext y
    exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm_apply_apply (parameterPrimitive A (s,y))
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : vs=![vs 0,vs 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  have H := dCoordinate_unbundleOne_eq_extDeriv
    (fun y : E => parameterPrimitiveAlt A (s,y)) hDAlt (vs 0) (vs 1)
  rw [he] at H
  rw [←H]
  have P := fderiv_oneForm_alternationOn B 0 hV (star_stable hStar) hB hskew hc x hx (vs 0) (vs 1)
  simpa only [dCoordinate,sub_apply,ContinuousLinearMap.flip_apply,zero_apply,map_zero,
    sub_zero,B,twoToBilin_apply] using P

/-- Native LOCAL parameter Poincare2 lemma: an actual jointly smooth family
of primitives with exact exterior derivative, normalized at the center. -/
theorem exists_joint_smooth_spatial_primitives
    (A : D × E → E [⋀^Fin 2]→L[ℝ] ℝ) {U : Set D} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hStar : StarConvex ℝ 0 V)
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V))
    (hClosed : ∀ s∈U, ∀ x∈V, extDeriv (fun y : E => A (s,y)) x=0) :
    ∃ β : D × E → E [⋀^Fin 1]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ β (U ×ˢ V) ∧
      (∀ s∈U, ∀ x∈V, extDeriv (fun y : E => β (s,y)) x=A (s,x)) ∧
      (∀ s, β (s,0)=0) :=
  ⟨parameterPrimitiveAlt A,parameterPrimitiveAlt_joint_smooth A hU hV hStar hA,
    fun s hs x hx => parameterPrimitiveAlt_exterior A hU hV hStar hA hClosed s hs x hx,
    parameterPrimitiveAlt_center A⟩

#print axioms parameterPrimitive_joint_smooth
#print axioms parameterPrimitiveAlt_exterior
#print axioms exists_joint_smooth_spatial_primitives
end CannasHarness.Smooth.Ch07ParametricPoincare
