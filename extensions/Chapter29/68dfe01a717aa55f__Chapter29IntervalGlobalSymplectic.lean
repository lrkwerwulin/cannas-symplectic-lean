import CannasHarness.Chapter29IntervalSymplecticTransition
import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Native differential-form gluing for the actual interval orbit quotient

The local forms are the actual slice pullbacks already computed. The
native two-chart quotient atlas and its actual derivative transitions
are used to glue the tangent-space alternating tensors. The global form
interface is the exact accepted Chapter01Manifold Form/SymplecticForm.
This does not assert a smooth original-level reduction identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveTopology
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalSymplecticTransition

/-- The native continuous alternating plane area tensor. -/
def planeAlternating : ℂ [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := planeArea (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp [planeArea,Complex.add_re,Complex.add_im] <;> ring
  map_update_smul' v i r x := by
    fin_cases i <;> simp [planeArea,smul_eq_mul,Complex.mul_re,Complex.mul_im] <;> ring
  map_eq_zero_of_eq' v i j he hij := by
    fin_cases i <;> fin_cases j <;> simp_all [planeArea] <;> ring
  cont := by
    have h0 : Continuous (fun v : Fin 2 → ℂ ↦ v 0) := continuous_apply 0
    have h1 : Continuous (fun v : Fin 2 → ℂ ↦ v 1) := continuous_apply 1
    exact ((Complex.continuous_re.comp h0).mul (Complex.continuous_im.comp h1)).sub
      ((Complex.continuous_im.comp h0).mul (Complex.continuous_re.comp h1))

def localAlternating (a b : ℝ) (z : ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  localCoefficient a b z • planeAlternating

@[simp] theorem localAlternating_apply (a b : ℝ) (z : ℂ) (v : Fin 2 → ℂ) :
    localAlternating a b z v = localForm a b z (v 0) (v 1) := by
  rfl

theorem contDiff_localAlternating (a b : ℝ) : ContDiff ℝ ∞ (localAlternating a b) := by
  letI : IsBoundedSMul ℝ (ℂ [⋀^Fin 2]→L[ℝ] ℝ) := by
    convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := ℂ [⋀^Fin 2]→L[ℝ] ℝ)) using 1
  exact (contDiff_localCoefficient a b).smul contDiff_const

theorem localAlternating_inversion_pullback (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (localAlternating a b z⁻¹).compContinuousLinearMap (fderiv ℝ (Inv.inv : ℂ → ℂ) z) =
      localAlternating a b z := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,localAlternating_apply,
    Function.comp_apply]
  exact localForm_inversion_pullback a b hz (v 0) (v 1)

/-- Every native real alternating three-tensor on C vanishes, so the
coordinate exterior derivative of any two-form is identically zero. -/
theorem complex_three_form_eq_zero (f : ℂ [⋀^Fin 3]→L[ℝ] ℝ) : f = 0 := by
  ext v
  apply f.toAlternatingMap.map_linearDependent
  intro hv
  have h := hv.fintype_card_le_finrank
  norm_num [Complex.finrank_real_complex] at h

def selectedIndex {a b : ℝ} (hab : a < b) (q : OrbitQuotient a b) : Fin 2 :=
  if orbitToProjective hab q ∈ chartDomain 0 then 0 else 1

theorem fin2_eq_other_of_ne (i j : Fin 2) (h : j ≠ i) : j = other i := by
  fin_cases i <;> fin_cases j <;> simp_all

section Orbit
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => (hFact.out : a < b)

local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab
local instance : IsManifold 𝓘(ℝ,ℂ) 1 (OrbitQuotient a b) :=
  IsManifold.of_le (m := 1) (n := ∞) (by norm_num)

theorem preferredChart (q : OrbitQuotient a b) :
    chartAt ℂ q = orbitChart hab (selectedIndex hab q) := by
  change (if orbitToProjective hab q ∈ chartDomain 0 then orbitChart hab 0 else orbitChart hab 1) = _
  unfold selectedIndex
  split_ifs <;> rfl

/-- The inverse chart's actual native manifold derivative is the ordinary
Frechet derivative of its transition into the preferred target chart. -/
theorem mfderiv_inverse_chart (i : Fin 2) (z : ℂ) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm z =
      fderiv ℝ (fun w : ℂ ↦
        orbitChart hab (selectedIndex hab ((orbitChart hab i).symm z)) ((orbitChart hab i).symm w)) z := by
  have he : orbitChart hab i ∈ atlas ℂ (OrbitQuotient a b) := ⟨i,rfl⟩
  have hd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm z :=
    mdifferentiableAt_atlas_symm he (by simp)
  rw [mfderiv,if_pos hd]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,extChartAt_coe,
    preferredChart,modelWithCornersSelf_coe,PartialEquiv.refl_coe,
    PartialEquiv.refl_symm,Function.id_comp,Function.comp_id,
    range_id,fderivWithin_univ]
  rfl

/-- Global native tangent-space tensor, represented at each point in its
actual preferred quotient chart. Compatibility proves this choice glues. -/
def quotientForm : Form ℂ (OrbitQuotient a b) 2 :=
  fun q ↦ localAlternating a b (chartAt ℂ q q)

/-- Exact gluing: the global native tangent tensor pulls back in either
actual quotient chart to the local alternating tensor computed from the
original moment-level section. -/
theorem quotientForm_pullback_chart (i : Fin 2) (z : ℂ) :
    Form.pullback (E := ℂ) (M := ℂ) (orbitChart hab i).symm
      (quotientForm (a := a) (b := b)) z = localAlternating a b z := by
  unfold Form.pullback quotientForm
  rw [preferredChart,mfderiv_inverse_chart]
  let j : Fin 2 := selectedIndex hab ((orbitChart hab i).symm z)
  change (localAlternating a b (orbitChart hab j ((orbitChart hab i).symm z))).compContinuousLinearMap
    (fderiv ℝ (fun w : ℂ ↦ orbitChart hab j ((orbitChart hab i).symm w)) z) = _
  by_cases h : j = i
  · rw [h]
    have he : (fun w : ℂ ↦ orbitChart hab i ((orbitChart hab i).symm w)) = id :=
      orbitChart_self_transition hab i
    rw [he,congrFun he z]
    simp
    ext v
    rfl
  · have hj : j = other i := fin2_eq_other_of_ne i j h
    have hq : (orbitChart hab i).symm z ∈ (orbitChart hab j).source := by
      change (orbitChart hab i).symm z ∈
        (orbitChart hab (selectedIndex hab ((orbitChart hab i).symm z))).source
      rw [←preferredChart]
      exact mem_chart_source ℂ _
    have ht : z ∈ ((orbitChart hab i).symm ≫ₕ orbitChart hab j).source :=
      ⟨by simp,hq⟩
    rw [hj,orbitChart_other_source] at ht
    have hz : z ≠ 0 := by simpa using ht
    rw [hj]
    have he : (fun w : ℂ ↦ orbitChart hab (other i) ((orbitChart hab i).symm w)) = Inv.inv :=
      orbitChart_other_transition hab i
    rw [he,congrFun he z]
    exact localAlternating_inversion_pullback a b hz

theorem quotientForm_inChart (p : OrbitQuotient a b) :
    Form.inChart (quotientForm (a := a) (b := b)) p = localAlternating a b := by
  funext z
  unfold Form.inChart
  rw [preferredChart]
  exact quotientForm_pullback_chart (selectedIndex hab p) z

theorem quotientForm_smooth : Form.IsSmooth (quotientForm (a := a) (b := b)) := by
  intro p
  rw [quotientForm_inChart]
  exact (contDiff_localAlternating a b).contDiffOn

theorem quotientForm_nondegenerate : Form.IsNondegenerate (quotientForm (a := a) (b := b)) := by
  intro q u hu
  apply localForm_nondegenerate hab (chartAt ℂ q q) u
  intro v
  convert! hu v using 1

theorem quotientForm_closed : Form.IsClosed (quotientForm (a := a) (b := b)) := by
  intro p y hy
  exact complex_three_form_eq_zero _

/-- A genuine native smooth closed nondegenerate two-form on the original
kernel orbit quotient, constructed with the existing accepted global
Form/SymplecticForm interface, not a supplied form hypothesis. -/
def quotientSymplecticForm : SymplecticForm ℂ (OrbitQuotient a b) where
  form := quotientForm
  isSymplectic := ⟨quotientForm_smooth,quotientForm_closed,quotientForm_nondegenerate⟩

end Orbit

/-- Explicit-inequality entry point for the actual interval quotient.
The smooth structure is exactly the earlier proved actual two-chart atlas. -/
def actualQuotientSymplecticForm {a b : ℝ} (hab : a < b) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    SymplecticForm ℂ (OrbitQuotient a b) := by
  letI : Fact (a < b) := ⟨hab⟩
  exact quotientSymplecticForm (a := a) (b := b)

/-- Exact chart coefficient theorem for the explicit global symplectic object. -/
theorem actualQuotientSymplecticForm_pullback_chart {a b : ℝ} (hab : a < b)
    (i : Fin 2) (z : ℂ) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    Form.pullback (E := ℂ) (M := ℂ) (orbitChart hab i).symm
      (actualQuotientSymplecticForm hab).form z = localAlternating a b z := by
  letI : Fact (a < b) := ⟨hab⟩
  exact quotientForm_pullback_chart i z

/-- The glued global form retains the actual ambient slice pullback, not
merely an independently postulated local density. This is a section-level
identity, not yet the full smooth quotient-projection reduction identity. -/
theorem actualQuotientSymplecticForm_section_value {a b : ℝ} (hab : a < b)
    (i : Fin 2) (z h k : ℂ) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    (Form.pullback (E := ℂ) (M := ℂ) (orbitChart hab i).symm
      (actualQuotientSymplecticForm hab).form z) ![h,k] =
    ambientForm
      (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) z h)
      (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) z k) := by
  letI : Fact (a < b) := ⟨hab⟩
  rw [actualQuotientSymplecticForm_pullback_chart hab i z]
  convert! (normalizedSlice_pullback hab i z h k).symm using 1

end CannasHarness.Chapter29IntervalGlobalSymplectic
