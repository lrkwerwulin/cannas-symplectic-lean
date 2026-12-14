import CannasHarness.Chapter21ActualUnitaryDeterminantSplit
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
Cannas §21.2 PDF p136 b003, an exact supplement on the existing U(n)
and U(1) atlases and the literal stock special-unitary subset.
The genuine smooth normalization g ↦ s(det(g)⁻¹)g is a retraction onto
this subset. The range of its actual derivative equals the kernel of
the actual determinant derivative there. A curve in the original
unitary manifold staying in the original special-unitary subset is
used to certify the embedded velocities; no substitute SU atlas is
installed and no equality with a separately constructed atlas is assumed.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Set
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitaryDeterminantKernel

open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryOneLieGroup Chapter21ActualUnitaryDeterminantSplit

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IKK" => ModelWithCorners.prod IK IK

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

/-- Actual left correction by the chosen one-coordinate determinant phase. -/
def normalizeToSU (j : n) (g : G) : G :=
  detPivotSection j ((unitaryDet g)⁻¹) * g

theorem normalizeToSU_smooth (j : n) : ContMDiff IK IK ∞ (normalizeToSU j) := by
  have h : ContMDiff IK IK ∞ (fun g : G => detPivotSection j ((unitaryDet g)⁻¹)) :=
    (detPivotSection_smooth j).comp (unitaryOne_inv_contMDiff.comp unitaryDet_smooth)
  exact actualU_native_mul_smooth.comp (h.prodMk contMDiff_id)

theorem det_normalizeToSU (j : n) (g : G) : unitaryDet (normalizeToSU j g) = 1 := by
  rw [normalizeToSU, map_mul, unitaryDet_detPivotSection]
  simp

theorem normalizeToSU_mem (j : n) (g : G) :
    (normalizeToSU j g).val ∈ Matrix.specialUnitaryGroup n ℂ :=
  (unitaryDet_eq_one_iff_special _).mp (det_normalizeToSU j g)

theorem normalizeToSU_fixed (j : n) (g : G) (hg : unitaryDet g = 1) :
    normalizeToSU j g = g := by simp [normalizeToSU, hg]

/-- Its genuine native derivative always lands in the determinant kernel,
measured at its actual value. -/
theorem normalizeToSU_mfderiv_mapsTo_kernel (j : n) (g : G) (v : K) :
    mfderiv IK IR (unitaryDet : G → U1) (normalizeToSU j g)
      (mfderiv IK IK (normalizeToSU j) g v) = 0 := by
  let d : G → U1 := unitaryDet
  let r : G → G := normalizeToSU j
  have hd : MDifferentiableAt IK IR d (r g) :=
    unitaryDet_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hr : MDifferentiableAt IK IK r g :=
    (normalizeToSU_smooth j).contMDiffAt.mdifferentiableAt (by simp)
  change mfderiv IK IR d (r g) (mfderiv IK IK r g v) = (0 : ℝ)
  rw [← mfderiv_comp_apply g hd hr v,
    show d ∘ r = fun _ : G => (1 : U1) from funext (det_normalizeToSU j)]
  simp only [mfderiv_const, zero_apply]

/-- The derivative fixes each vector killed by the native determinant
derivative at an original special-unitary point. Both terms use the
existing unchanged product and tangent models. -/
theorem normalizeToSU_mfderiv_fixes_kernel (j : n) (g : G) (v : K)
    (hg : unitaryDet g = 1) (hv : mfderiv IK IR (unitaryDet : G → U1) g v = 0) :
    mfderiv IK IK (normalizeToSU j) g v = v := by
  let d : G → U1 := unitaryDet
  let e : U1 → G := fun z => detPivotSection j z⁻¹
  let a : G → G := e ∘ d
  let l : G → G × G := fun x => (a x, x)
  let k : G → G × G := fun x => (1, x)
  let m : G × G → G := fun x => x.1 * x.2
  have hds : ContMDiff IK IR ∞ d := unitaryDet_smooth
  have hes : ContMDiff IR IK ∞ e := (detPivotSection_smooth j).comp unitaryOne_inv_contMDiff
  have ha : MDifferentiableAt IK IK a g :=
    (hes.comp hds).contMDiffAt.mdifferentiableAt (by simp)
  have hd : MDifferentiableAt IK IR d g := hds.contMDiffAt.mdifferentiableAt (by simp)
  have he : MDifferentiableAt IR IK e (d g) := hes.contMDiffAt.mdifferentiableAt (by simp)
  have hid : MDifferentiableAt IK IK (@id G) g := mdifferentiableAt_id
  have hc : MDifferentiableAt IK IK (fun _ : G => (1 : G)) g := mdifferentiableAt_const
  have hl : MDifferentiableAt IK IKK l g := ha.prodMk hid
  have hk : MDifferentiableAt IK IKK k g := hc.prodMk hid
  have hm (x : G × G) : MDifferentiableAt IKK IK m x :=
    actualU_native_mul_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h0 : a g = 1 := by simp [a, e, d, hg]
  have hv0 : mfderiv IK IK a g v = 0 := by
    change mfderiv IK IK (e ∘ d) g v = 0
    rw [mfderiv_comp_apply g he hd v, show mfderiv IK IR d g v = 0 from hv, map_zero]
  have hpair : mfderiv IK IKK l g v = mfderiv IK IKK k g v := by
    change mfderiv IK IKK (fun x : G => (a x, id x)) g v =
      mfderiv IK IKK (fun x : G => ((1 : G), id x)) g v
    rw [mfderiv_prodMk ha hid, mfderiv_prodMk hc hid]
    change (mfderiv IK IK a g v, mfderiv IK IK id g v) =
      (mfderiv IK IK (fun _ : G => (1 : G)) g v, mfderiv IK IK id g v)
    simp only [hv0, mfderiv_const, zero_apply]
  have hpt : l g = k g := Prod.ext h0 rfl
  have hmcongr (p q : G × G) (hpq : p = q) (u w : K × K) (huw : u = w) :
      mfderiv IKK IK m p u = mfderiv IKK IK m q w := by
    subst q
    subst w
    rfl
  have hik : m ∘ k = id := by funext x; exact one_mul x
  calc
    mfderiv IK IK (normalizeToSU j) g v = mfderiv IK IK (m ∘ l) g v := rfl
    _ = mfderiv IKK IK m (l g) (mfderiv IK IKK l g v) :=
      mfderiv_comp_apply g (hm (l g)) hl v
    _ = mfderiv IKK IK m (k g) (mfderiv IK IKK k g v) := hmcongr _ _ hpt _ _ hpair
    _ = mfderiv IK IK (m ∘ k) g v := (mfderiv_comp_apply g (hm (k g)) hk v).symm
    _ = mfderiv IK IK (@id G) g v :=
      congrArg (fun f : G → G => mfderiv IK IK f g v) hik
    _ = v := DFunLike.congr_fun (mfderiv_id (I := IK) (x := g)) v

/-- Equality of the native tangent image and determinant kernel at all
literal special-unitary points in the ambient unitary manifold. -/
theorem determinant_kernel_eq_normalization_range (j : n) (g : G) (hg : unitaryDet g = 1) :
    {v : K | mfderiv IK IR (unitaryDet : G → U1) g v = 0} =
      Set.range (mfderiv IK IK (normalizeToSU j) g : K →L[ℝ] K) := by
  ext v
  constructor
  · intro hv
    exact ⟨v, normalizeToSU_mfderiv_fixes_kernel j g v hg hv⟩
  · rintro ⟨w, rfl⟩
    have hh := normalizeToSU_mfderiv_mapsTo_kernel j g w
    rw [normalizeToSU_fixed j g hg] at hh
    exact hh

/-- The local straight-coordinate curve in the actual preferred Gram
chart. Only its germ at t = 0 is needed. -/
private def nativeChartLine (g : G) (v : K) (t : ℝ) : G :=
  (extChartAt IK g).symm (extChartAt IK g g + t • v)

private theorem nativeChartLine_at_zero (g : G) (v : K) :
    nativeChartLine g v 0 = g := by
  simp [nativeChartLine]

private theorem nativeChartLine_smoothAt (g : G) (v : K) :
    ContMDiffAt IR IK ∞ (nativeChartLine g v) 0 := by
  have hC : ContMDiffAt IK IK ∞ (extChartAt IK g).symm (extChartAt IK g g) := by
    simpa only [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] using
      (contMDiffWithinAt_extChartAt_symm_range_self (I := IK) (n := ∞) g)
  have hL : ContMDiffAt IR IK ∞ (fun t : ℝ => extChartAt IK g g + t • v) 0 :=
    (contDiff_const.add (contDiff_id.smul_const v)).contMDiff.contMDiffAt
  exact hC.comp_of_eq hL (by simp)

private theorem nativeChartLine_velocity (g : G) (v : K) :
    mfderiv IR IK (nativeChartLine g v) 0 (1 : ℝ) = v := by
  let L : ℝ →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let f : ℝ → K := fun t => extChartAt IK g g + t • v
  have hf : HasFDerivAt f L (0 : ℝ) := L.hasFDerivAt.const_add (extChartAt IK g g)
  have hd : HasMFDerivAt IR IK f 0 L := hf.hasMFDerivAt
  have hg : MDifferentiableAt IK IK (extChartAt IK g).symm (extChartAt IK g g) := by
    have hs : ContMDiffAt IK IK ∞ (extChartAt IK g).symm (extChartAt IK g g) := by
      simpa only [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] using
        (contMDiffWithinAt_extChartAt_symm_range_self (I := IK) (n := ∞) g)
    exact hs.mdifferentiableAt (by simp)
  have h1 : f 0 = extChartAt IK g g := by simp [f]
  have hmf :
      mfderiv IK IK (extChartAt IK g).symm (extChartAt IK g g) =
        ContinuousLinearMap.id ℝ (TangentSpace IK (extChartAt IK g g)) := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := IK) (x := g))
  change mfderiv IR IK ((extChartAt IK g).symm ∘ f) 0 (1 : ℝ) = v
  rw [mfderiv_comp_apply_of_eq 0 hg hd.mdifferentiableAt h1 (1 : ℝ), hd.mfderiv, hmf]
  change (1 : ℝ) • v = v
  exact one_smul ℝ v

/-- Every native vector in the determinant kernel is the true velocity
of a curve into the original unitary manifold remaining in the literal
special-unitary subset, and conversely. This is an embedded curve
statement, not a derivative through an unprovided intrinsic SU atlas. -/
theorem determinant_kernel_iff_literal_SU_velocity (j : n) (g : G) (v : K)
    (hg : unitaryDet g = 1) :
    mfderiv IK IR (unitaryDet : G → U1) g v = 0 ↔
      ∃ c : ℝ → G, c 0 = g ∧ ContMDiffAt IR IK ∞ c 0 ∧
        (∀ t, (c t).val ∈ Matrix.specialUnitaryGroup n ℂ) ∧ mfderiv IR IK c 0 (1 : ℝ) = v := by
  constructor
  · intro hv
    let f := nativeChartLine g v
    let r := normalizeToSU j
    have h0 : f 0 = g := nativeChartLine_at_zero g v
    have hf : ContMDiffAt IR IK ∞ f 0 := nativeChartLine_smoothAt g v
    have hr : ContMDiffAt IK IK ∞ r g := (normalizeToSU_smooth j).contMDiffAt
    refine ⟨r ∘ f, ?_, hr.comp_of_eq hf h0, fun t => normalizeToSU_mem j (f t), ?_⟩
    · exact (congrArg r h0).trans (normalizeToSU_fixed j g hg)
    · rw [mfderiv_comp_apply_of_eq 0 (hr.mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp)) h0 (1 : ℝ), nativeChartLine_velocity g v]
      exact normalizeToSU_mfderiv_fixes_kernel j g v hg hv
  · rintro ⟨c, h0, hc, hSU, hvel⟩
    have hd : MDifferentiableAt IK IR (unitaryDet : G → U1) g :=
      unitaryDet_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have he : (unitaryDet : G → U1) ∘ c = fun _ => (1 : U1) :=
      funext fun t => (unitaryDet_eq_one_iff_special (c t)).mpr (hSU t)
    have h := mfderiv_comp_apply_of_eq 0 hd (hc.mdifferentiableAt (by simp)) h0 (1 : ℝ)
    rw [he, mfderiv_const, hvel] at h
    exact h.symm

#print axioms normalizeToSU_smooth
#print axioms normalizeToSU_mem
#print axioms normalizeToSU_fixed
#print axioms normalizeToSU_mfderiv_mapsTo_kernel
#print axioms normalizeToSU_mfderiv_fixes_kernel
#print axioms determinant_kernel_eq_normalization_range
#print axioms determinant_kernel_iff_literal_SU_velocity
end CannasHarness.Chapter21ActualUnitaryDeterminantKernel
