import CannasHarness.Chapter28AlternatingPrimitiveBridge
import NativeDHRelativeSmoothPrimitive

/-!
# True local integral primitive on a smaller open convex base ball

The primitive is the actual checked radial Bochner integral of the
original continuous alternating field. Existing checked homotopy lemmas
are reused; no primitive or closedness equation is supplied for the
actual moment base beyond the already proved original form properties.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28LocalRadialPrimitive
open NativeRelativeFormHomotopy
open CannasHarness.Chapter28AlternatingPrimitiveBridge
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Genuine radial integral primitive, in ORIGINAL base coordinates. -/
def radialPrimitive (A : F → F [⋀^Fin 2]→L[ℝ] ℝ) (p x : F) : F →L[ℝ] ℝ :=
  oneForm (fun y : F ↦ twoToBilin (A (p+y))) 0 (x-p)

theorem radialPrimitive_center (A : F → F [⋀^Fin 2]→L[ℝ] ℝ) (p : F) :
    radialPrimitive A p p = 0 := by
  change oneForm _ 0 (p-p) = 0
  rw [sub_self]
  exact oneForm_eq_zero_of_fixed _ 0 0 (by simp)

private theorem ball_zero_homotopyStable (r : ℝ) : HomotopyStable (0 : End F) (ball 0 r) := by
  intro x hx t ht
  have hn : ‖x‖ < r := mem_ball_zero_iff.mp hx
  have hb : ‖t • x‖ < r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hn
  simpa [pathMap,move,mem_ball_zero_iff] using hb

/-- An explicit smaller convex open ball and a true smooth primitive.
The original coefficient is recovered on every pair of tangent vectors. -/
theorem exists_ball_radialPrimitive (A : F → F [⋀^Fin 2]→L[ℝ] ℝ)
    {U : Set F} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hc : ∀ x ∈ U, extDeriv A x = 0) (p : F) (hp : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U ∧
      ContDiffOn ℝ ∞ (radialPrimitive A p) (ball p r) ∧
      (∀ x ∈ ball p r, ∀ a b : F,
        fderiv ℝ (radialPrimitive A p) x a b - fderiv ℝ (radialPrimitive A p) x b a = A x ![a,b]) ∧
      radialPrimitive A p p = 0 := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU p hp
  let B : F → BilinearForm F := fun y ↦ twoToBilin (A (p+y))
  letI : NormedAddCommGroup (BilinearForm F) := ContinuousLinearMap.toNormedAddCommGroup
  have hmap : MapsTo (fun y : F ↦ p+y) (ball 0 r) U := by
    intro y hy
    apply hsub
    rw [mem_ball,dist_eq_norm]
    simpa only [add_sub_cancel_left] using mem_ball_zero_iff.mp hy
  have hT : ContDiff ℝ ∞ (twoToBilin (F := F)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F [⋀^Fin 2]→L[ℝ] ℝ)
      (F := BilinearForm F) (twoToBilin (F := F))
  have hB : ContDiffOn ℝ ∞ B (ball 0 r) :=
    hT.comp_contDiffOn (hA.comp (contDiff_const.add contDiff_id).contDiffOn hmap)
  have hB1 : ContDiffOn ℝ 1 B (ball 0 r) := contDiffOn_infty.mp hB 1
  have hskew (y : F) (_hy : y ∈ ball 0 r) (a b : F) : B y a b = -B y b a :=
    twoToBilin_skew _ a b
  have hclosed (y : F) (hy : y ∈ ball 0 r) (a b c : F) :
      fderiv ℝ B y a b c + fderiv ℝ B y b c a + fderiv ℝ B y c a b = 0 := by
    have hyU := hmap hy
    have hAt : DifferentiableAt ℝ A (p+y) :=
      ((hA _ hyU).contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
    change fderiv ℝ (fun y : F ↦ twoToBilin (A (p+y))) y a b c +
      fderiv ℝ (fun y : F ↦ twoToBilin (A (p+y))) y b c a +
      fderiv ℝ (fun y : F ↦ twoToBilin (A (p+y))) y c a b = 0
    rw [fderiv_comp_add_left (𝕜 := ℝ) (f := fun z : F ↦ twoToBilin (A z)) p]
    exact twoToBilin_closed_cyclic A hAt (hc _ hyU) a b c
  have hstable := ball_zero_homotopyStable (F := F) r
  have hP : ContDiffOn ℝ ∞ (oneForm B 0) (ball 0 r) :=
    NativeDHRelativeSmoothPrimitive.contDiffOn_smooth_relative_primitive isOpen_ball 0 B hstable hB
  have hshift : MapsTo (fun x : F ↦ x-p) (ball p r) (ball 0 r) := by
    intro x hx
    simpa only [mem_ball_zero_iff,mem_ball,dist_eq_norm,sub_zero] using hx
  refine ⟨r,hr,hsub,?_,?_,radialPrimitive_center A p⟩
  · exact hP.comp (contDiff_id.sub contDiff_const).contDiffOn hshift
  · intro x hx a b
    have H := fderiv_oneForm_alternationOn B 0 isOpen_ball hstable hB1 hskew hclosed
      (x-p) (hshift hx) a b
    change fderiv ℝ (fun x : F ↦ oneForm B 0 (x-p)) x a b -
      fderiv ℝ (fun x : F ↦ oneForm B 0 (x-p)) x b a = _
    rw [fderiv_comp_sub (𝕜 := ℝ) (f := oneForm B 0) p]
    simpa [B,add_sub_cancel_left,twoToBilin_apply] using H

end CannasHarness.Chapter28LocalRadialPrimitive
