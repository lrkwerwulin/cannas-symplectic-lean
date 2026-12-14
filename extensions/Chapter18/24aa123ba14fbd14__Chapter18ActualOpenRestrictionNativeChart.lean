import CannasHarness.Chapter06RiemannianSmoothLocalIFT
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! An actual open submanifold has its genuine inherited chart, and
inclusion into the original ambient manifold has identity tangent
map in the literal shared model. The open inclusion is an actual
partial diffeomorphism onto exactly the chosen open set. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch06RiemannianCoordinates
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem actualOpenInclusion_written_germ (W : Opens M) (x : W) :
    writtenInExtChartAt IM IM x (Subtype.val : W→M) =ᶠ[𝓝 (extChartAt IM x x)] id := by
  have he (y : W) : extChartAt IM (x.val) y.val = extChartAt IM x y := rfl
  filter_upwards [extChartAt_target_mem_nhds (I := IM) x] with y hy
  change extChartAt IM x.val ((extChartAt IM x).symm y).val = y
  rw [he]
  exact (extChartAt IM x).right_inv hy

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem actualOpenInclusion_mfderiv_identity (W : Opens M) (x : W) :
    (show E→L[ℝ]E from mfderiv IM IM (Subtype.val : W→M) x) = ContinuousLinearMap.id ℝ E := by
  have hMD : MDifferentiableAt IM IM (Subtype.val : W→M) x :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hE := (actualOpenInclusion_written_germ (E:=E) W x).fderiv_eq (𝕜 := ℝ)
  have hr : range (IM : E→E) = univ := by simp
  simp only [mfderiv,hMD,if_pos,hr,fderivWithin_univ,hE,fderiv_id]

theorem actualOpenInclusion_isLocalDiffeomorphAt (W : Opens M) (x : W) :
    IsLocalDiffeomorphAt IM IM ∞ (Subtype.val : W→M) x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply real_manifold_localDiffeomorph_from_chart (Subtype.val : W→M) isOpen_univ
    contMDiff_subtype_val.contMDiffOn (mem_univ x)
  change (fderiv ℝ (writtenInExtChartAt IM IM x (Subtype.val : W→M)) (extChartAt IM x x)).IsInvertible
  rw [(actualOpenInclusion_written_germ (E:=E) W x).fderiv_eq (𝕜 := ℝ),fderiv_id]
  exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩

/-- The smooth inverse is the literal open-subtype inverse on the
target. Its smoothness follows locally from the real inclusion chart. -/
def actualOpenInclusion_nativePartialDiffeomorph (W : Opens M) (x₀ : W) :
    PartialDiffeomorph IM IM W M ∞ := by
  classical
  let f : W→M := Subtype.val
  let g : M→W := fun x => if hx:x∈W then ⟨x,hx⟩ else x₀
  have hg (x : M) (hx : x∈W) : (g x).val=x := by
    simp only [g,dif_pos hx]
  have hG : ContMDiffOn IM IM ∞ g (W:Set M) := by
    intro x hx
    let w : W := ⟨x,hx⟩
    let h := actualOpenInclusion_isLocalDiffeomorphAt (E:=E) W w
    have hn : g =ᶠ[𝓝 (f w)] h.localInverse := by
      filter_upwards [W.isOpen.mem_nhds hx,h.localInverse_eventuallyEq_right] with y hy he
      exact Subtype.ext ((hg y hy).trans he.symm)
    exact (h.localInverse_contMDiffAt.congr_of_eventuallyEq hn).contMDiffWithinAt
  exact
    { toPartialEquiv :=
        { toFun := f
          invFun := g
          source := univ
          target := W
          map_source' := fun x _ => x.property
          map_target' := fun _ _ => mem_univ _
          left_inv' := fun x _ => Subtype.ext (hg x.val x.property)
          right_inv' := hg }
      open_source := isOpen_univ
      open_target := W.isOpen
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := hG }

theorem actualOpenInclusion_nativeInverse_mfderiv_identity (W : Opens M) (x₀ x : W) :
    (show E→L[ℝ]E from
      mfderiv IM IM (actualOpenInclusion_nativePartialDiffeomorph (E:=E) W x₀).invFun x.val) =
        ContinuousLinearMap.id ℝ E := by
  let e := actualOpenInclusion_nativePartialDiffeomorph (E:=E) W x₀
  let f : W→M := Subtype.val
  let g := e.invFun
  have he1 : e.source=(univ:Set W) := rfl
  have he2 : e.target=(W:Set M) := rfl
  have hx : x.val∈e.target := x.property
  have hd : MDifferentiableAt IM IM g (f x) :=
    (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IM IM f x :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hE (y : W) : g (f y)=y := e.left_inv (by rw [he1]; exact mem_univ _)
  have hId : g ∘ f=id := funext hE
  let L : E→L[ℝ]E := mfderiv IM IM g (f x)
  have h := mfderiv_comp x hd hf
  change (show E→L[ℝ]E from mfderiv IM IM (g ∘ f) x) =
    L.comp (show E→L[ℝ]E from mfderiv IM IM f x) at h
  rw [hId,mfderiv_id,actualOpenInclusion_mfderiv_identity W x,ContinuousLinearMap.comp_id] at h
  exact h.symm

#print axioms actualOpenInclusion_mfderiv_identity
#print axioms actualOpenInclusion_nativePartialDiffeomorph
#print axioms actualOpenInclusion_nativeInverse_mfderiv_identity
end CannasHarness.Smooth.Ch18JointRegular
