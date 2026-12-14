import CannasHarness.Chapter21ActualUnitaryDeterminantKernel

/-!
Cannas §21.2 p136 b003, distinct native local-coordinate derivative
supplement. In the accepted Gram chart of the original U(n), record the
normalized first coordinate and the accepted U(1) cut coordinate of the
original determinant. At an actual special-unitary point the derivative
is the explicit continuous-linear equivalence to ker(d det) × ℝ. The
second differential is literally the original native d det.
This module does not install an SU atlas or claim the full open IFT chart.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitaryDeterminantCoordinates

open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryDeterminantSplit Chapter21ActualUnitaryDeterminantKernel

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,ℝ)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

def nativeDetDeriv (g : UG) : K →L[ℝ] ℝ := mfderiv IK IR (unitaryDet : UG → U1) g

def nativeDetLiftDeriv (j : n) (g : UG) : ℝ →L[ℝ] K :=
  mfderiv IR IK (detSectionThrough j g) (unitaryDet g)

def nativeNormDeriv (j : n) (g : UG) : K →L[ℝ] K :=
  mfderiv IK IK (normalizeToSU j) g

abbrev NativeDetKernel (g : UG) := ↥((nativeDetDeriv g).ker)

theorem nativeDetDeriv_lift (j : n) (g : UG) (t : ℝ) :
    nativeDetDeriv g (nativeDetLiftDeriv j g t) = t :=
  DFunLike.congr_fun (unitaryDet_mfderiv_split j g) t

theorem normalize_detSectionThrough (j : n) (g : UG) (hg : unitaryDet g = 1) (z : U1) :
    normalizeToSU j (detSectionThrough j g z) = g := by
  rw [normalizeToSU, unitaryDet_detSectionThrough, detSectionThrough, hg, inv_one, mul_one,
    ← mul_assoc, ← map_mul]
  simp

theorem nativeNormDeriv_kills_lift (j : n) (g : UG) (hg : unitaryDet g = 1) (t : ℝ) :
    nativeNormDeriv j g (nativeDetLiftDeriv j g t) = 0 := by
  let f := detSectionThrough j g
  let r := normalizeToSU j
  have hf : MDifferentiableAt IR IK f (unitaryDet g) :=
    (detSectionThrough_smooth j g).contMDiffAt.mdifferentiableAt (by simp)
  have hr : MDifferentiableAt IK IK r g :=
    (normalizeToSU_smooth j).contMDiffAt.mdifferentiableAt (by simp)
  have hcenter : f (unitaryDet g) = g := detSectionThrough_at j g
  have he : r ∘ f = fun _ : U1 => g := funext (normalize_detSectionThrough j g hg)
  have h := mfderiv_comp_apply_of_eq (unitaryDet g) hr hf hcenter t
  rw [he, mfderiv_const] at h
  exact h.symm

theorem nativeNormDeriv_mem_kernel (j : n) (g : UG) (hg : unitaryDet g = 1) (v : K) :
    nativeNormDeriv j g v ∈ (nativeDetDeriv g).ker := by
  have h := normalizeToSU_mfderiv_mapsTo_kernel j g v
  rw [normalizeToSU_fixed j g hg] at h
  change nativeDetDeriv g (nativeNormDeriv j g v) = 0
  exact h

theorem nativeNormDeriv_sub_lift (j : n) (g : UG) (hg : unitaryDet g = 1) (v : K) :
    nativeNormDeriv j g v = v - nativeDetLiftDeriv j g (nativeDetDeriv g v) := by
  let L := nativeDetDeriv g
  let R := nativeDetLiftDeriv j g
  let D := nativeNormDeriv j g
  let w := v - R (L v)
  have hw : L w = 0 := by
    change nativeDetDeriv g (v - nativeDetLiftDeriv j g (nativeDetDeriv g v)) = 0
    rw [map_sub, nativeDetDeriv_lift j g, sub_self]
  have hfix : D w = w := normalizeToSU_mfderiv_fixes_kernel j g w hg hw
  change nativeNormDeriv j g (v - nativeDetLiftDeriv j g (nativeDetDeriv g v)) =
    v - nativeDetLiftDeriv j g (nativeDetDeriv g v) at hfix
  rw [map_sub, nativeNormDeriv_kills_lift j g hg, sub_zero] at hfix
  exact hfix

def nativeNormToKernel (j : n) (g : UG) (hg : unitaryDet g = 1) : K →L[ℝ] NativeDetKernel g :=
  (nativeNormDeriv j g).codRestrict _ (nativeNormDeriv_mem_kernel j g hg)

theorem nativeNormToKernel_comp_norm (j : n) (g : UG) (hg : unitaryDet g = 1) :
    (nativeNormToKernel j g hg).comp (nativeNormDeriv j g) = nativeNormToKernel j g hg := by
  ext v : 1
  apply Subtype.ext
  change nativeNormDeriv j g (nativeNormDeriv j g v) = nativeNormDeriv j g v
  exact normalizeToSU_mfderiv_fixes_kernel j g _ hg (nativeNormDeriv_mem_kernel j g hg v)

/-- This is the genuine linear isomorphism of the coordinate derivative,
with inverse given by the original slice vector plus the lifted phase. -/
def nativeDetCoordinateLinearEquiv (j : n) (g : UG) (hg : unitaryDet g = 1) :
    K ≃L[ℝ] (NativeDetKernel g × ℝ) := by
  let L := nativeDetDeriv g
  let R := nativeDetLiftDeriv j g
  let P : K →L[ℝ] NativeDetKernel g := nativeNormToKernel j g hg
  let B : (NativeDetKernel g × ℝ) →L[ℝ] K :=
    ((nativeDetDeriv g).ker.subtypeL).comp (ContinuousLinearMap.fst ℝ _ _) +
      R.comp (ContinuousLinearMap.snd ℝ _ _)
  apply ContinuousLinearEquiv.equivOfInverse (P.prod L) B
  · intro v
    change nativeNormDeriv j g v + nativeDetLiftDeriv j g (nativeDetDeriv g v) = v
    rw [nativeNormDeriv_sub_lift j g hg, sub_add_cancel]
  · rintro ⟨w,t⟩
    apply Prod.ext
    · apply Subtype.ext
      change nativeNormDeriv j g (w.val + nativeDetLiftDeriv j g t) = w.val
      have hw : L w.val = 0 := w.property
      rw [map_add, show nativeNormDeriv j g w.val = w.val from
        normalizeToSU_mfderiv_fixes_kernel j g w.val hg hw,
        nativeNormDeriv_kills_lift j g hg, add_zero]
    · change nativeDetDeriv g (w.val + nativeDetLiftDeriv j g t) = t
      have hw : L w.val = 0 := w.property
      rw [map_add, hw, nativeDetDeriv_lift j g, zero_add]

theorem nativeDetCoordinateLinearEquiv_apply (j : n) (g : UG) (hg : unitaryDet g = 1) (v : K) :
    nativeDetCoordinateLinearEquiv j g hg v =
      (nativeNormToKernel j g hg v, nativeDetDeriv g v) :=
  rfl

theorem nativeDetCoordinateLinearEquiv_symm_apply
    (j : n) (g : UG) (hg : unitaryDet g = 1) (w : NativeDetKernel g) (t : ℝ) :
    (nativeDetCoordinateLinearEquiv j g hg).symm (w,t) =
      w.val + nativeDetLiftDeriv j g t :=
  rfl

private theorem nativeWritten_hasFDerivAt
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {J : ModelWithCorners ℝ E H}
    (g : UG) {f : UG → N} (h : MDifferentiableAt IK J f g) :
    HasFDerivAt (writtenInExtChartAt IK J g f) (mfderiv IK J f g) (extChartAt IK g g) := by
  simpa only [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] using h.hasMFDerivAt.2

private theorem nativeWritten_contDiffAt
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] {J : ModelWithCorners ℝ E H}
    (g : UG) {f : UG → N} (h : ContMDiffAt IK J ∞ f g) :
    ContDiffAt ℝ ∞ (writtenInExtChartAt IK J g f) (extChartAt IK g g) := by
  simpa only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
    using ((contMDiffAt_iff.mp h).2)

/-- The two literal components in the actual Gram and cut charts. At a
special-unitary basepoint the first target chart is again the exact Gram
chart at that basepoint, since the normalization fixes it. -/
def nativeDetCoordinates (j : n) (g : UG) (hg : unitaryDet g = 1) (u : K) :
    NativeDetKernel g × ℝ :=
  (nativeNormToKernel j g hg (writtenInExtChartAt IK IK g (normalizeToSU j) u),
   writtenInExtChartAt IK IR g (unitaryDet : UG → U1) u)

theorem nativeDetCoordinates_contDiffAt (j : n) (g : UG) (hg : unitaryDet g = 1) :
    ContDiffAt ℝ ∞ (nativeDetCoordinates j g hg) (extChartAt IK g g) := by
  have hN := nativeWritten_contDiffAt g (normalizeToSU_smooth j).contMDiffAt
  have hD := nativeWritten_contDiffAt g unitaryDet_smooth.contMDiffAt
  let P : K →L[ℝ] NativeDetKernel g := nativeNormToKernel j g hg
  have hP : ContDiff ℝ ∞ (P : K → NativeDetKernel g) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := K) (F := NativeDetKernel g) P
  exact (hP.contDiffAt.comp _ hN).prodMk hD

/-- In the literal pair of actual coordinates, the true Fréchet derivative
is the explicit split native determinant isomorphism. -/
theorem nativeDetCoordinates_hasFDerivAt (j : n) (g : UG) (hg : unitaryDet g = 1) :
    HasFDerivAt (nativeDetCoordinates j g hg)
      ((nativeDetCoordinateLinearEquiv j g hg : K ≃L[ℝ] _) : K →L[ℝ] _)
      (extChartAt IK g g) := by
  let F : K → K := writtenInExtChartAt IK IK g (normalizeToSU j)
  let C : K → ℝ := writtenInExtChartAt IK IR g (unitaryDet : UG → U1)
  let P : K →L[ℝ] NativeDetKernel g := nativeNormToKernel j g hg
  let x := extChartAt IK g g
  have hN : HasFDerivAt F (nativeNormDeriv j g) x := nativeWritten_hasFDerivAt g
    ((normalizeToSU_smooth j).contMDiffAt.mdifferentiableAt (by simp))
  have hD : HasFDerivAt C (nativeDetDeriv g) x := nativeWritten_hasFDerivAt g
    (unitaryDet_smooth.contMDiffAt.mdifferentiableAt (by simp))
  have hP : HasFDerivAt (P : K → NativeDetKernel g) P (F x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := K) (F := NativeDetKernel g) P
  have hPN' : HasFDerivAt ((P : K → NativeDetKernel g) ∘ F)
      (P.comp (nativeNormDeriv j g)) x :=
    HasFDerivAt.comp (f := F) (g := (P : K → NativeDetKernel g)) x hP hN
  have hEq : P.comp (nativeNormDeriv j g) = P := nativeNormToKernel_comp_norm j g hg
  have hPN : HasFDerivAt (fun u : K => P (F u)) P x := hPN'.congr_fderiv hEq
  change HasFDerivAt (fun u : K => (P (F u), C u)) (P.prod (nativeDetDeriv g)) x
  exact HasFDerivAt.prodMk (𝕜 := ℝ) (E := K) (F := NativeDetKernel g) (G := ℝ)
    (f₁ := fun u : K => P (F u)) (f₂ := C) (f₁' := P) (f₂' := nativeDetDeriv g) hPN hD

/-- Reading the genuine local cut coordinate has the very same derivative
as the original determinant, in the true tangent model identification. -/
theorem nativeDetCutCoordinate_fderiv (g : UG) :
    fderiv ℝ (writtenInExtChartAt IK IR g (unitaryDet : UG → U1)) (extChartAt IK g g) =
      nativeDetDeriv g :=
  (nativeWritten_hasFDerivAt g
    (unitaryDet_smooth.contMDiffAt.mdifferentiableAt (by simp))).fderiv

#print axioms nativeNormDeriv_kills_lift
#print axioms nativeNormDeriv_sub_lift
#print axioms nativeDetCoordinateLinearEquiv
#print axioms nativeDetCoordinateLinearEquiv_symm_apply
#print axioms nativeDetCoordinates_contDiffAt
#print axioms nativeDetCoordinates_hasFDerivAt
#print axioms nativeDetCutCoordinate_fderiv
end CannasHarness.Chapter21ActualUnitaryDeterminantCoordinates
