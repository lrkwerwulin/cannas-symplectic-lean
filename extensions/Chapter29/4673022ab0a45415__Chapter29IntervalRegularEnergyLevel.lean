import CannasHarness.Chapter29IntervalFullProductPullback
import CannasHarness.CodexAIGCChapter23SmoothLevelAction

/-!
# Actual native smooth regular energy level for the interval model

The literal energy equality defines the same original embedded zero set,
with an identity-on-ambient-vectors homeomorphism. Its actual derivative
is computed and shown surjective at every point. The exact accepted
regular-fiber atlas, inclusion and smooth-lifting interface are then
instantiated, not assumed as geometric inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalRegularEnergyLevel
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalFullProductPullback

def radiusSquared (a b : ℝ) : ℝ := (b-a)/Real.pi

abbrev EnergyLevel (a b : ℝ) := {z : C2 // energy z = radiusSquared a b}

abbrev EnergyModel := EuclideanSpace ℝ
  (Fin (Module.finrank ℝ C2 - Module.finrank ℝ ℝ))

theorem radiusSquared_pos {a b : ℝ} (hab : a < b) : 0 < radiusSquared a b :=
  div_pos (sub_pos.mpr hab) Real.pi_pos

theorem mem_originalLevel_iff_energy (a b : ℝ) (z : C2) :
    z ∈ intervalZeroLevel a b ↔ energy z = radiusSquared a b := by
  rw [mem_intervalZeroLevel_iff]
  simp only [energy,radiusSquared,eq_div_iff Real.pi_ne_zero]
  rw [mul_comm Real.pi]

/-- Same literal original embedded set and inherited topology, preserving
ALL ambient complex coordinates; not merely an abstract sphere model. -/
def levelEnergyHomeomorph (a b : ℝ) : Level a b ≃ₜ EnergyLevel a b where
  toFun z := ⟨z.val,(mem_originalLevel_iff_energy a b z.val).mp z.property⟩
  invFun z := ⟨z.val,(mem_originalLevel_iff_energy a b z.val).mpr z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def radiusLinear (z : C2) : C2 →L[ℝ] ℝ :=
  (z 0).re • Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) 0) +
  (z 0).im • Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) 0) +
  ((z 1).re • Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) 1) +
    (z 1).im • Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) 1))

@[simp] theorem radiusLinear_apply (z h : C2) : radiusLinear z h = tangentPair z h := rfl

theorem radiusLinear_self (z : C2) : radiusLinear z z = energy z := by
  simp [radiusLinear_apply,tangentPair,radialDot,energy,Complex.sq_norm,Complex.normSq_apply]

theorem contDiff_energy : ContDiff ℝ ∞ energy := by
  have h0 : ContDiff ℝ ∞ (fun z : C2 ↦ z 0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun z : C2 ↦ z 1) := by fun_prop
  convert! (h0.norm_sq ℂ).add (h1.norm_sq ℂ) using 1

theorem hasFDerivAt_energy (z : C2) : HasFDerivAt energy ((2 : ℝ) • radiusLinear z) z := by
  let P0 : C2 →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) 0
  let P1 : C2 →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) 1
  have h0r : HasFDerivAt (fun q : C2 ↦ (q 0).re) (Complex.reCLM.comp P0) z :=
    Complex.reCLM.hasFDerivAt.comp z P0.hasFDerivAt
  have h0i : HasFDerivAt (fun q : C2 ↦ (q 0).im) (Complex.imCLM.comp P0) z :=
    Complex.imCLM.hasFDerivAt.comp z P0.hasFDerivAt
  have h1r : HasFDerivAt (fun q : C2 ↦ (q 1).re) (Complex.reCLM.comp P1) z :=
    Complex.reCLM.hasFDerivAt.comp z P1.hasFDerivAt
  have h1i : HasFDerivAt (fun q : C2 ↦ (q 1).im) (Complex.imCLM.comp P1) z :=
    Complex.imCLM.hasFDerivAt.comp z P1.hasFDerivAt
  convert! ((h0r.pow 2).add (h0i.pow 2)).add ((h1r.pow 2).add (h1i.pow 2)) using 1
  · funext q
    dsimp [energy]
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply,pow_two]
  · apply ContinuousLinearMap.ext
    intro h
    simp [radiusLinear,P0,P1,smul_eq_mul]
    ring

/-- Actual regularity at every original zero-level point. -/
theorem energy_fderiv_surjective {a b : ℝ} (hab : a < b) (p : EnergyLevel a b) :
    Function.Surjective (fderiv ℝ energy p.val) := by
  intro t
  let c := t/(2*radiusSquared a b)
  refine ⟨c • p.val,?_⟩
  rw [(hasFDerivAt_energy p.val).fderiv]
  change (2 : ℝ)*radiusLinear p.val (c • p.val) = t
  rw [map_smul,radiusLinear_self,p.property]
  simp only [smul_eq_mul]
  dsimp [c]
  field_simp [(radiusSquared_pos hab).ne']

theorem energy_mfderiv_surjective {a b : ℝ} (hab : a < b) (p : EnergyLevel a b) :
    Function.Surjective (mfderiv 𝓘(ℝ,C2) 𝓘(ℝ,ℝ) energy p.val) := by
  rw [mfderiv_eq_fderiv]
  exact energy_fderiv_surjective hab p

@[reducible] def energyLevelChartedSpace {a b : ℝ} (hab : a < b) :
    ChartedSpace EnergyModel (EnergyLevel a b) :=
  regularFiberChartedSpace (E := C2) energy (radiusSquared a b)
    contDiff_energy.contMDiff (energy_mfderiv_surjective hab)

theorem energyLevelIsManifold {a b : ℝ} (hab : a < b) :
    letI := energyLevelChartedSpace hab
    IsManifold 𝓘(ℝ,EnergyModel) ∞ (EnergyLevel a b) :=
  regularFiberIsManifold (E := C2) energy (radiusSquared a b)
    contDiff_energy.contMDiff (energy_mfderiv_surjective hab)

theorem energyLevelInclusion_contMDiff {a b : ℝ} (hab : a < b) :
    letI := energyLevelChartedSpace hab
    ContMDiff 𝓘(ℝ,EnergyModel) 𝓘(ℝ,C2) ∞ (Subtype.val : EnergyLevel a b → C2) :=
  regularFiberInclusion_contMDiff (E := C2) energy (radiusSquared a b)
    contDiff_energy.contMDiff (energy_mfderiv_surjective hab)

theorem energyLevelInclusion_mfderiv_injective {a b : ℝ} (hab : a < b) (p : EnergyLevel a b) :
    letI := energyLevelChartedSpace hab
    Function.Injective (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,C2)
      (Subtype.val : EnergyLevel a b → C2) p) :=
  regularFiberInclusion_mfderiv_injective (E := C2) energy (radiusSquared a b)
    contDiff_energy.contMDiff (energy_mfderiv_surjective hab) p

theorem energyLevelInclusion_mfderiv_range {a b : ℝ} (hab : a < b) (p : EnergyLevel a b) :
    letI := energyLevelChartedSpace hab
    (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,C2) (Subtype.val : EnergyLevel a b → C2) p).range =
      (mfderiv 𝓘(ℝ,C2) 𝓘(ℝ,ℝ) energy p.val).ker :=
  regularFiberInclusion_mfderiv_range (E := C2) energy (radiusSquared a b)
    contDiff_energy.contMDiff (energy_mfderiv_surjective hab) p

end CannasHarness.Chapter29IntervalRegularEnergyLevel
