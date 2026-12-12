import CannasHarness.Chapter11HoferNativeCutoffEnergyVanishing
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Genuine local Lebesgue energy for already given cylindrical
Cauchy–Riemann data. No finite-energy plane or orbit is constructed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section
open scoped ContDiff Manifold BigOperators ENNReal
open Set Filter Topology MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch16LocalExteriorCalculus Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
abbrev PairTensor := P [⋀^Fin 2]→L[ℝ]ℝ

private def orientedPairEval : PairTensor →L[ℝ]ℝ :=
  let q : Fin 2→P := ![domainS,domainT]
  let L : PairTensor →ₗ[ℝ]ℝ :=
    {toFun := fun T=>T q
     map_add' := fun _ _=>rfl
     map_smul' := fun _ _=>rfl}
  L.mkContinuous (∏ i,‖q i‖) (fun T=>by
    change ‖T q‖≤(∏ i,‖q i‖)*‖T‖
    simpa only [mul_comm] using T.le_opNorm q)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- True smooth native data imply continuity of the evaluated
cutoff exterior density, by its bundled local derivative. -/
theorem actual_hofer_density_continuousAt
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (z : P) (hz : z∈U)
    (ha : ContDiffAt ℝ ∞ a z) (hφ : ContDiffAt ℝ ∞ φ (a z)) :
    ContinuousAt (actualHoferDensity α u a φ) z := by
  let W : P → P [⋀^Fin 1]→L[ℝ]ℝ := actualCutoffPullback α u a φ
  let K : (P →L[ℝ] (P [⋀^Fin 1]→L[ℝ]ℝ)) →L[ℝ] PairTensor :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ
  let L := orientedPairEval.comp K
  have hB := actual_local_pullback_contDiffAt α hα u hU hu z hz
  have hW : ContDiffAt ℝ ∞ W z := (hφ.comp z ha).smul hB
  have hd : ContinuousAt (fderiv ℝ W) z := hW.continuousAt_fderiv (by simp)
  have hc : ContinuousAt (fun x=>L (fderiv ℝ W x)) z :=
    L.continuous.continuousAt.comp hd
  have heq : actualHoferDensity α u a φ = (fun x=>L (fderiv ℝ W x)) := by
    funext x
    exact congrArg orientedPairEval (exteriorDerivative_model (E:=P) W x)
  rw [heq]
  exact hc

/-- Positive native density at any point of the open source produces
strictly positive local lower Lebesgue integral over that source. -/
theorem actual_hofer_cutoff_lintegral_pos_of_density_pos
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (z : P) (hz : z∈U)
    (ha : ContDiffAt ℝ ∞ a z) (hφ : ContDiffAt ℝ ∞ φ (a z))
    (hp : 0<actualHoferDensity α u a φ z) :
    0 < ∫⁻ x in U, ENNReal.ofReal (actualHoferDensity α u a φ x) ∂volume := by
  let F := actualHoferDensity α u a φ
  let r := F z / 2
  have hr : 0<r := half_pos hp
  have hrz : r<F z := half_lt_self hp
  have hc := actual_hofer_density_continuousAt α hα u hU hu a φ z hz ha hφ
  have hpre : F ⁻¹' Ioi r ∈ 𝓝 z := hc.preimage_mem_nhds (Ioi_mem_nhds hrz)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hz) hpre)
  let B := Metric.ball z ε
  have hvol : 0 < (volume : Measure P) B :=
    Metric.isOpen_ball.measure_pos _ ⟨z,Metric.mem_ball_self hε⟩
  have hBN (x : P) (hx : x∈B) : x∈U ∧ r<F x := hball hx
  have hI : (∫⁻ x in B, ENNReal.ofReal r ∂volume) ≤
      ∫⁻ x in B, ENNReal.ofReal (F x) ∂volume :=
    setLIntegral_mono' Metric.isOpen_ball.measurableSet
      (fun x hx=>ENNReal.ofReal_le_ofReal (hBN x hx).2.le)
  rw [setLIntegral_const] at hI
  have hmul := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr).ne' hvol.ne'
  exact (hmul.trans_le hI).trans_le (lintegral_mono_set (fun x hx=>(hBN x hx).1))

/-- With the strict cutoff/tameness conditions of the pointwise
identity, one genuine nonzero derivative forces positive integrated
energy on the open source. The maps themselves are given. -/
theorem actual_hofer_cutoff_positive_integral_of_nonzero_derivative
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : E→E) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (z : P) (hz : z∈U)
    (ha : ContDiffAt ℝ ∞ a z) (hφ : ContDiffAt ℝ ∞ φ (a z))
    (hCR : CylindricalCRAt α R J u a z)
    (hφ0 : 0<φ (a z)) (hφd : 0<deriv φ (a z)) (hJ0 : J 0=0)
    (hJ : ∀ v : E, Form.eval₁ α (u z) v=0 → v≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v))
    (hn : ¬(fderiv ℝ a z=0 ∧ mfderiv IP IE u z=0)) :
    0 < ∫⁻ x in U, ENNReal.ofReal (actualHoferDensity α u a φ x) ∂volume := by
  let hda := ha.differentiableAt (by simp)
  let hdφ := hφ.differentiableAt (by simp)
  have hJ' (v : E) (hv : Form.eval₁ α (u z) v=0) :
      0≤Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v) := by
    by_cases he : v=0
    · rw [he,hJ0]
      let D : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α (u z)
      change 0≤D ![0,0]
      exact (D.map_eq_zero_of_eq ![0,0] (i:=0) (j:=1) rfl (by decide)).ge
    · exact (hJ v hv he).le
  have hs := actual_hofer_density_nonnegative α hα R hR J u hU hu a φ z hz hda hdφ hCR
    hφ0.le hφd.le hJ'
  have hn' : actualHoferDensity α u a φ z≠0 := fun h0=>hn
    (actual_hofer_density_zero_derivatives α hα R hR J u hU hu a φ z hz hda hdφ hCR
      hφ0 hφd hJ0 hJ h0)
  exact actual_hofer_cutoff_lintegral_pos_of_density_pos α hα u hU hu a φ z hz ha hφ
    (lt_of_le_of_ne hs (Ne.symm hn'))

/-- If the genuine cutoff integral over the open source vanishes,
then both derivatives vanish everywhere under strict cylindrical
compatibility assumptions on that source. -/
theorem actual_hofer_zero_cutoff_integral_all_derivatives
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (ha : ContDiffOn ℝ ∞ a U) (hφ : ContDiff ℝ ∞ φ)
    (hCR : ∀ z∈U, CylindricalCRAt α R (J (u z)) u a z)
    (hφ0 : ∀ z∈U, 0<φ (a z)) (hφd : ∀ z∈U, 0<deriv φ (a z))
    (hJ0 : ∀ p, J p 0=0)
    (hJ : ∀ p v, Form.eval₁ α p v=0 → v≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (h0 : (∫⁻ x in U, ENNReal.ofReal (actualHoferDensity α u a φ x) ∂volume)=0) :
    ∀ z∈U, fderiv ℝ a z=0 ∧ mfderiv IP IE u z=0 := by
  intro z hz
  by_contra hn
  have hp := actual_hofer_cutoff_positive_integral_of_nonzero_derivative
    α hα R hR (J (u z)) u hU hu a φ z hz
    ((ha z hz).contDiffAt (hU.mem_nhds hz)) hφ.contDiffAt
    (hCR z hz) (hφ0 z hz) (hφd z hz) (hJ0 (u z)) (hJ (u z)) hn
  exact hp.ne' h0

#print axioms actual_hofer_density_continuousAt
#print axioms actual_hofer_cutoff_lintegral_pos_of_density_pos
#print axioms actual_hofer_cutoff_positive_integral_of_nonzero_derivative
#print axioms actual_hofer_zero_cutoff_integral_all_derivatives
end CannasHarness.Smooth.Ch11HoferEnergy
