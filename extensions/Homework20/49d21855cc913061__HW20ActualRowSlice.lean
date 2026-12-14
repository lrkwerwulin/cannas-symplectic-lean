import CannasHarness.HW20ActualRowLevel

/-! HW20(1), actual local charts on the same literal row zero set, using
the zero slice of the ambient Gram chart and its genuine inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

noncomputable section
open Set Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace CannasHarness.Smooth.HW20ActualRowSlice

open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowLevel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A : Matrix ι κ ℂ} {hA : A * Aᴴ = (1 : Matrix ι ι ℂ)}
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "H" => (selfAdjoint S : Type _)

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

/-- The actual printed row set, with its original subtype topology when used as a space. -/
abbrev ActualRowZero (ι κ : Type*) [DecidableEq ι] [Fintype κ] :=
  {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)}


theorem actualRowAmbientChart_center (c : ActualRowAmbientChart A hA) : c.chart A = 0 :=
  (congrFun c.formula A).trans (actualRowAmbientCoordinates_center A hA)

theorem actualRowAmbientChart_normal_zero_iff (c : ActualRowAmbientChart A hA) (B : R) :
    (c.chart B).2 = 0 ↔ B * Bᴴ = (1 : S) := by
  rw [c.formula]
  change actualRowGram B - actualRowGram A = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    exact (actualRowGram_coe B).symm.trans
      ((congrArg Subtype.val h).trans ((actualRowGram_coe A).trans hA))
  · intro h
    apply Subtype.ext
    rw [actualRowGram_coe,actualRowGram_coe,h,hA]

def rowSliceSource (c : ActualRowAmbientChart A hA) : Set (ActualRowZero ι κ) := Subtype.val ⁻¹' c.chart.source

def rowSliceTarget (c : ActualRowAmbientChart A hA) : Set (ActualRowGramKernel A) :=
  (fun u ↦ (u,(0 : H))) ⁻¹' c.chart.target

theorem rowSliceSource_open (c : ActualRowAmbientChart A hA) : IsOpen (rowSliceSource c) :=
  c.chart.open_source.preimage continuous_subtype_val

theorem rowSliceTarget_open (c : ActualRowAmbientChart A hA) : IsOpen (rowSliceTarget c) :=
  c.chart.open_target.preimage (continuous_id.prodMk continuous_const)

theorem rowSliceTarget_center (c : ActualRowAmbientChart A hA) : (0 : ActualRowGramKernel A) ∈ rowSliceTarget c := by
  change ((0 : ActualRowGramKernel A),(0 : H)) ∈ c.chart.target
  rw [show ((0 : ActualRowGramKernel A),(0 : H)) = (0 : ActualRowGramKernel A × H) from rfl,
    ← actualRowAmbientChart_center c]
  exact c.chart.map_source c.center_source

private theorem rowSliceForward_mem (c : ActualRowAmbientChart A hA) (z : ↥(rowSliceSource c)) :
    (c.chart z.val.val).1 ∈ rowSliceTarget c := by
  have hzero := (actualRowAmbientChart_normal_zero_iff c z.val.val).mpr z.val.property
  change ((c.chart z.val.val).1,0) ∈ c.chart.target
  rw [← hzero]
  exact c.chart.map_source z.property

private theorem rowSliceInverse_level (c : ActualRowAmbientChart A hA) (u : ↥(rowSliceTarget c)) :
    c.chart.symm (u.val,0) * (c.chart.symm (u.val,0))ᴴ = (1 : S) :=
  (actualRowAmbientChart_normal_zero_iff c _).mp
    (congrArg Prod.snd (c.chart.right_inv u.property))

/-- The actual two open sets are homeomorphic, with the exact row-subtype
topology on the source, and the inverse taken from the ambient chart at (u,0). -/
def actualRowZeroSlice (c : ActualRowAmbientChart A hA) :
    ↥(rowSliceSource c) ≃ₜ ↥(rowSliceTarget c) where
  toFun z := ⟨(c.chart z.val.val).1,rowSliceForward_mem c z⟩
  invFun u := ⟨⟨c.chart.symm (u.val,0),rowSliceInverse_level c u⟩,c.chart.map_target u.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    change c.chart.symm ((c.chart z.val.val).1,0) = z.val.val
    rw [← (actualRowAmbientChart_normal_zero_iff c z.val.val).mpr z.val.property]
    exact c.chart.left_inv z.property
  right_inv u := by
    apply Subtype.ext
    exact congrArg Prod.fst (c.chart.right_inv u.property)
  continuous_toFun := by
    let f : ↥(rowSliceSource c) → c.chart.source := fun z ↦ ⟨z.val.val,z.property⟩
    have hf : Continuous f :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (continuous_fst.comp (c.chart.continuousOn.restrict.comp hf)).subtype_mk _
  continuous_invFun := by
    let f : ↥(rowSliceTarget c) → c.chart.target := fun u ↦ ⟨(u.val,0),u.property⟩
    have hf : Continuous f :=
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    exact ((c.chart.continuousOn_invFun.restrict.comp hf).subtype_mk _).subtype_mk _

theorem actualRowZeroSlice_forward (c : ActualRowAmbientChart A hA) (z : ↥(rowSliceSource c)) :
    (actualRowZeroSlice c z).val = actualRowTangentProject A hA (z.val.val - A) := by
  change (c.chart z.val.val).1 = _
  rw [c.formula]
  rfl

theorem actualRowZeroSlice_inverse (c : ActualRowAmbientChart A hA) (u : ↥(rowSliceTarget c)) :
    ((actualRowZeroSlice c).symm u).val.val = c.chart.symm (u.val,0) :=
  rfl

/-- The actual local parameterization into the ambient matrix space is smooth
on the entire open slice. -/
theorem actualRowZeroSlice_ambient_smooth (c : ActualRowAmbientChart A hA) :
    ContDiffOn ℝ ∞ (fun u : ActualRowGramKernel A ↦ c.chart.symm (u,(0 : H)))
      (rowSliceTarget c) := by
  have h : ContDiff ℝ ∞ (fun u : ActualRowGramKernel A ↦ (u,(0 : H))) :=
    contDiff_id.prodMk contDiff_const
  exact c.inverse_smooth.comp h.contDiffOn (fun _ hu ↦ hu)

/-- At the center the derivative of this very local inverse is the genuine
kernel inclusion, not just an abstract equivalence of tangent dimensions. -/
theorem actualRowZeroSlice_ambient_jet (c : ActualRowAmbientChart A hA) :
    HasFDerivAt (fun u : ActualRowGramKernel A ↦ c.chart.symm (u,(0 : H)))
      ((actualRowGramDerivative A).ker.subtypeL) 0 := by
  let J := ContinuousLinearMap.inl ℝ (ActualRowGramKernel A) H
  have hc : HasFDerivAt (c.chart.symm : (ActualRowGramKernel A × H) → R)
      (actualRowAmbientSplit A hA).symm.toContinuousLinearMap (J 0) :=
    (map_zero J).symm ▸ c.inverse_jet
  have he : (actualRowAmbientSplit A hA).symm.toContinuousLinearMap.comp J =
      ((actualRowGramDerivative A).ker.subtypeL) := by
    apply ContinuousLinearMap.ext
    intro u
    change (actualRowAmbientSplit A hA).symm (u,0) = (u : R)
    rw [actualRowAmbientSplit_symm_apply,map_zero,add_zero]
  rw [← he]
  exact hc.comp 0 J.hasFDerivAt

#print axioms actualRowAmbientChart_normal_zero_iff
#print axioms rowSliceSource_open
#print axioms rowSliceTarget_open
#print axioms rowSliceTarget_center
#print axioms actualRowZeroSlice
#print axioms actualRowZeroSlice_forward
#print axioms actualRowZeroSlice_inverse
#print axioms actualRowZeroSlice_ambient_smooth
#print axioms actualRowZeroSlice_ambient_jet
end CannasHarness.Smooth.HW20ActualRowSlice
