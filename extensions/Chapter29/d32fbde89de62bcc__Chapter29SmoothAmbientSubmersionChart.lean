import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Smooth local ambient coordinates from a genuine onto derivative.
The chart is shrunk to an actual open invertible-derivative locus.
This is an ambient/subset chart, not an installed manifold instance. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace CannasHarness.Chapter29SmoothAmbientSubmersionChart
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Ambient coordinates that send the genuine f-level to a coordinate
slice. The forward map is globally smooth; its actual inverse is smooth
on the whole open target, with the native kernel inclusion as slice jet. -/
structure SmoothAmbientSubmersionChart (f : E→F) (L : E→L[ℝ]F) (a : E) where
  coordinates : OpenPartialHomeomorph E (F×L.ker)
  projection : E→L[ℝ]L.ker
  projection_on_kernel : ∀v : L.ker,projection v=v
  coordinates_value : ∀x,coordinates x=(f x,projection (x-a))
  center_mem : a∈coordinates.source
  center_value : coordinates a=(f a,0)
  forward_smooth : ContDiff ℝ ∞ coordinates
  inverse_smooth : ContDiffOn ℝ ∞ coordinates.symm coordinates.target
  slice_jet : HasStrictFDerivAt (fun v : L.ker ↦ coordinates.symm (f a,v)) L.ker.subtypeL 0

/-- No chart, complement or implicit-function witness is an input.
The complement and inverse are constructed by the native IFT. -/
theorem exists_smooth_ambient_submersion_chart (f : E→F) (L : E→L[ℝ]F) (a : E)
    (hf : ContDiff ℝ ∞ f) (hL : HasFDerivAt f L a) (hSurj : Function.Surjective L) :
    Nonempty (SmoothAmbientSubmersionChart f L a) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let hK := L.ker_closedComplemented_of_finiteDimensional_range
  let hs := hf.contDiffAt.hasStrictFDerivAt' hL (by simp)
  let hr : L.range=⊤ := LinearMap.range_eq_top.mpr hSurj
  let phi := hs.implicitFunctionDataOfComplemented f L hr hK
  let H := phi.toOpenPartialHomeomorph
  have hprod : ContDiff ℝ ∞ phi.prodFun := by
    exact hf.prodMk ((Classical.choose hK).contDiff.comp (contDiff_id.sub contDiff_const))
  let U := (fderiv ℝ phi.prodFun) ⁻¹' Set.range
    ((↑) : (E≃L[ℝ](F×L.ker))→(E→L[ℝ](F×L.ker)))
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage (hprod.continuous_fderiv (by simp))
  have haU : a∈U := by
    refine ⟨phi.leftDeriv.equivProdOfSurjectiveOfIsCompl phi.rightDeriv
      phi.range_leftDeriv phi.range_rightDeriv phi.isCompl_ker,?_⟩
    exact phi.hasStrictFDerivAt.hasFDerivAt.fderiv.symm
  let C := H.restrOpen U hU
  have hC : (C : E→F×L.ker)=phi.prodFun := rfl
  have hCsymm : (C.symm : F×L.ker→E)=H.symm := rfl
  refine ⟨{
    coordinates:=C
    projection:=Classical.choose hK
    projection_on_kernel:=Classical.choose_spec hK
    coordinates_value:=fun _↦rfl
    center_mem:=⟨phi.pt_mem_toOpenPartialHomeomorph_source,haU⟩
    center_value:=?_
    forward_smooth:=?_
    inverse_smooth:=?_
    slice_jet:=?_ }⟩
  · change (f a,(Classical.choose hK) (a-a))=(f a,0)
    simp
  · rw [hC]
    exact hprod
  · intro y hy
    obtain ⟨e,he⟩ := (C.map_target hy).2
    have hDer : HasFDerivAt C (e : E→L[ℝ](F×L.ker)) (C.symm y) := by
      rw [hC,he]
      exact hprod.differentiable (by simp) |>.differentiableAt |>.hasFDerivAt
    exact (C.contDiffAt_symm hy hDer (by rw [hC];exact hprod.contDiffAt)).contDiffWithinAt
  · rw [hCsymm]
    exact hs.to_implicitFunctionOfComplemented hr hK

/-- A definite constructed chart; all local topology and smoothness
come from the proof above, not a supplied local normal-form witness. -/
def smoothAmbientSubmersionChart (f : E→F) (L : E→L[ℝ]F) (a : E)
    (hf : ContDiff ℝ ∞ f) (hL : HasFDerivAt f L a) (hSurj : Function.Surjective L) :
    SmoothAmbientSubmersionChart f L a :=
  Classical.choice (exists_smooth_ambient_submersion_chart f L a hf hL hSurj)

end CannasHarness.Chapter29SmoothAmbientSubmersionChart
