import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.Linarith

/-! A proved topological bridge from an ACTUAL real Im-coordinate
local inverse to actual Circle-product open/full subgroup image. No
subgroup connectedness, character lattice basis or pre-supplied full
image is an input; the later original application constructs the chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Chapter28CircleProductOpenImage
variable {n : ℕ}

def nativeCircleProductImag (z : Fin n→Circle) : Fin n→ℝ := fun i ↦ (z i : ℂ).im

def nativeCircleProductPositive (z : Fin n→Circle) : Prop := ∀i,0<(z i : ℂ).re

theorem nativeCircleProductImag_continuous : Continuous (nativeCircleProductImag (n := n)) :=
  continuous_pi (fun i ↦ Complex.continuous_im.comp
    ((show Continuous (fun z : Circle ↦ (z : ℂ)) from continuous_subtype_val).comp (continuous_apply i)))

theorem nativeCircleProductPositive_open : IsOpen {z : Fin n→Circle | nativeCircleProductPositive z} := by
  have hEq : {z : Fin n→Circle | nativeCircleProductPositive z}=
      ⋂i : Fin n,{z : Fin n→Circle | 0<(z i : ℂ).re} := by ext z;simp [nativeCircleProductPositive]
  rw [hEq]
  exact isOpen_iInter_of_finite (fun i ↦ isOpen_lt continuous_const
    (Complex.continuous_re.comp
      ((show Continuous (fun z : Circle ↦ (z : ℂ)) from continuous_subtype_val).comp (continuous_apply i))))

/-- Positive-real half-circle has genuinely injective imaginary coordinate. -/
theorem nativeCircle_positive_im_injective (z w : Circle)
    (hz : 0<(z : ℂ).re) (hw : 0<(w : ℂ).re) (hi : (z : ℂ).im=(w : ℂ).im) : z=w := by
  apply Circle.ext
  apply Complex.ext
  · have hZ := Circle.normSq_coe z
    have hW := Circle.normSq_coe w
    simp only [Complex.normSq_apply] at hZ hW
    rw [hi] at hZ
    have hs : (z : ℂ).re^2=(w : ℂ).re^2 := by nlinarith
    exact (sq_eq_sq₀ hz.le hw.le).mp hs
  · exact hi

variable {H V : Type*} [Group H] [TopologicalSpace H] [TopologicalSpace V]
  (phi : H→ₜ*(Fin n→Circle)) (s : V→H)
  (e : OpenPartialHomeomorph V (Fin n→ℝ))
  (hFormula : ∀v ∈ e.source,e v=nativeCircleProductImag (phi (s v)))
  (hPositive : ∀v ∈ e.source,nativeCircleProductPositive (phi (s v)))
  (hTarget : (0 : Fin n→ℝ)∈e.target)

include hFormula hPositive hTarget in
/-- A true unit neighborhood in the ACTUAL subgroup image. The chart
is real Im-coordinates, but Circle positivity/injectivity transports it
back to a genuine OPEN product-circle neighborhood, not just an R-image. -/
theorem nativeCircleProduct_image_contains_unit_neighborhood :
    ∃U : Set (Fin n→Circle),IsOpen U ∧ (1 : Fin n→Circle)∈U ∧ U⊆Set.range phi := by
  let U : Set (Fin n→Circle) := nativeCircleProductImag ⁻¹' e.target ∩
    {z | nativeCircleProductPositive z}
  have hU : IsOpen U := (nativeCircleProductImag_continuous.isOpen_preimage _ e.open_target).inter
    nativeCircleProductPositive_open
  have h1 : (1 : Fin n→Circle)∈U := by
    refine ⟨?_,?_⟩
    · change nativeCircleProductImag (1 : Fin n→Circle)∈e.target
      have hz : nativeCircleProductImag (1 : Fin n→Circle)=0 := by funext i;rfl
      rw [hz]
      exact hTarget
    · intro i
      change (0 : ℝ)<1
      exact zero_lt_one
  refine ⟨U,hU,h1,?_⟩
  intro z hz
  let v := e.symm (nativeCircleProductImag z)
  have hv : v∈e.source := e.map_target hz.1
  have hIm : nativeCircleProductImag (phi (s v))=nativeCircleProductImag z :=
    (hFormula v hv).symm.trans (e.right_inv hz.1)
  refine ⟨s v,?_⟩
  funext i
  exact nativeCircle_positive_im_injective _ _ (hPositive v hv i) (hz.2 i) (congrFun hIm i)

include hFormula hPositive hTarget in
/-- Actual subgroup openness and connected PRODUCT TARGET give full
image. Finite/disconnected source H is not silently discarded. -/
theorem nativeCircleProduct_surjective_of_actual_local_im_chart : Function.Surjective phi := by
  obtain ⟨U,hU,h1,hSub⟩ := nativeCircleProduct_image_contains_unit_neighborhood phi s e hFormula hPositive hTarget
  let S := phi.toMonoidHom.range
  have hN : (S : Set (Fin n→Circle))∈𝓝 (1 : Fin n→Circle) :=
    Filter.mem_of_superset (hU.mem_nhds h1) hSub
  have hOpen := S.isOpen_of_mem_nhds hN
  have hAll : (S : Set (Fin n→Circle))=univ :=
    (IsClopen.eq_univ ⟨S.isClosed_of_isOpen hOpen,hOpen⟩ ⟨1,S.one_mem⟩)
  intro z
  have hz : z∈S := by
    change z∈(S : Set (Fin n→Circle))
    rw [hAll]
    trivial
  exact hz

end CannasHarness.Chapter28CircleProductOpenImage
