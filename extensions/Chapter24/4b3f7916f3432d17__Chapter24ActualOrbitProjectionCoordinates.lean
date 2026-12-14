import CannasHarness.Chapter24ActualFirstOrbitSmoothAtlas

/-! Cannas §24.3 b010. The first-stage projection is literally
the second coordinate of the original saturated product inverse,
followed by the accepted Euclidean coordinate change. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitProjectionCoordinates

open Ch24ActualOpenLevel Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow
open Ch24ActualOrbitPatchProjection Ch24ActualOrbitPatchCoordinates Ch24ActualOrbitCommonRecharted

variable {C K H X V F : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group H] [TopologicalSpace H] [ChartedSpace C H]
  [TopologicalSpace X] [ChartedSpace K X]
  (α : SmoothAction C H K X) (B : Opens V) (R : Opens X)

local instance : ChartedSpace (C × V) (H × V) := nativeActionSliceProductCharts C H V
local notation "T" => nativeSaturatedProductDomain (H := H) B
local notation "IC" => 𝓘(ℝ,C)
local notation "IK" => 𝓘(ℝ,K)
local notation "IV" => 𝓘(ℝ,V)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,C × V)
local notation "i" => (Subtype.val : T → H × V)
local notation "snd" => (Prod.snd : H × V → V)
local notation "π" => nativeActionOrbitProjection α

variable
  (d : Diffeomorph 𝓘(ℝ,C × V) 𝓘(ℝ,K) (nativeSaturatedProductDomain (H := H) B) R ∞)
  (c : NativeOrbitPatchChart α B R d.toHomeomorph) (e : V ≃L[ℝ] F)

/-- The actual readout on the original saturated source. -/
def nativeNormalizedOrbitReadout (x : R) : F := e (d.symm x).val.2

theorem native_normalizedOrbit_coordinate (x : R) :
    nativeOrbitRechart c.chart e (π x.val) = nativeNormalizedOrbitReadout B R d e x := by
  change e (c.chart (π x.val)) = e (d.symm x).val.2
  exact congrArg e (c.coordinate x)

theorem native_normalizedOrbit_source_preimage (hSat : ∀ g : H, α.action g '' (R : Set X) = R) :
    π ⁻¹' (nativeOrbitRechart c.chart e).source = (R : Set X) := by
  rw [nativeOrbitRechart_source,c.source_eq]
  exact nativeOrbitPatch_preimage_eq α R hSat

omit [Group H] in
theorem native_productSnd_smooth : ContMDiff IP IV ∞ snd := by
  have hh : ContMDiff (ModelWithCorners.prod IC IV) IV ∞ snd := contMDiff_snd
  simpa only [modelWithCornersSelf_prod] using hh

omit [Group H] in
theorem native_normalizedOrbitReadout_smooth : ContMDiff IK IF ∞ (nativeNormalizedOrbitReadout B R d e) := by
  have hs : ContMDiff IP IV ∞ snd := native_productSnd_smooth
  exact e.contDiff.contMDiff.comp (hs.comp (contMDiff_subtype_val.comp d.symm.contMDiff))

omit [Group H] in
theorem native_productSnd_mfderiv (z : H × V) :
    (mfderiv IP IV snd z : C × V →L[ℝ] V) = ContinuousLinearMap.snd ℝ C V := by
  have hh : (mfderiv (ModelWithCorners.prod IC IV) IV snd z : C × V →L[ℝ] V) =
      ContinuousLinearMap.snd ℝ C V := mfderiv_snd
  let P (J : ModelWithCorners ℝ (C × V) (C × V)) : Prop :=
    (mfderiv J IV snd z : C × V →L[ℝ] V) = ContinuousLinearMap.snd ℝ C V
  have h := congrArg P (modelWithCornersSelf_prod (𝕜 := ℝ) (E := C) (F := V))
  exact (show P IP from Eq.mp h.symm (show P (ModelWithCorners.prod IC IV) from hh))

omit [Group H] in
/-- Chain rule for the same original product inverse, including the
actual tangent map of its open-domain inclusion. -/
theorem native_normalizedOrbitReadout_mfderiv (x : R) :
    (mfderiv IK IF (nativeNormalizedOrbitReadout B R d e) x : K →L[ℝ] F) =
      (e : V →L[ℝ] F).comp ((ContinuousLinearMap.snd ℝ C V).comp
        ((mfderiv IP IP i (d.symm x)).comp (mfderiv IK IP d.symm x))) := by
  have hi : ContMDiff IP IP ∞ i := contMDiff_subtype_val
  have hs : ContMDiff IP IV ∞ snd := native_productSnd_smooth
  have hd : ContMDiff IK IP ∞ (d.symm : R → T) := d.symm.contMDiff
  have he : ContMDiff IV IF ∞ (e : V → F) := e.contDiff.contMDiff
  change (mfderiv IK IF ((e : V → F) ∘ snd ∘ i ∘ (d.symm : R → T)) x : K →L[ℝ] F) = _
  rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) ((hs.comp (hi.comp hd)).mdifferentiableAt (by simp)),
    mfderiv_comp x (hs.mdifferentiableAt (by simp)) ((hi.comp hd).mdifferentiableAt (by simp)),
    mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp)),
    ContinuousLinearEquiv.mfderiv_eq,native_productSnd_mfderiv]

omit [Group H] in
theorem native_normalizedOrbitReadout_mfderiv_surjective (x : R) :
    Surjective (mfderiv IK IF (nativeNormalizedOrbitReadout B R d e) x) := by
  rw [native_normalizedOrbitReadout_mfderiv]
  have hd : Surjective (mfderiv IK IP d.symm x) :=
    (d.symm.mfderivToContinuousLinearEquiv (by simp) x).surjective
  have hi : Surjective (show C × V →L[ℝ] C × V from mfderiv IP IP i (d.symm x)) :=
    (actual_openInclusion_derivative_bijective (E := C × V) T (d.symm x)).2
  have hs : Surjective (ContinuousLinearMap.snd ℝ C V) := fun v ↦ ⟨(0,v),rfl⟩
  exact e.surjective.comp (hs.comp (hi.comp hd))

#print axioms native_normalizedOrbit_coordinate
#print axioms native_normalizedOrbit_source_preimage
#print axioms native_normalizedOrbitReadout_smooth
#print axioms native_normalizedOrbitReadout_mfderiv
#print axioms native_normalizedOrbitReadout_mfderiv_surjective
end CannasHarness.Smooth.Ch24ActualOrbitProjectionCoordinates

