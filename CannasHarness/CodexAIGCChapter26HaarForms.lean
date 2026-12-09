import CannasHarness.CodexAIGCChapter26CylinderEndpoint
import CannasHarness.CodexAIGCChapter26HaarAdjoint

/-! §26.2 PDF173:b007: the actual normalized Haar projection onto smooth
left-invariant real forms, in every degree. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open MeasureTheory Set Filter TopologicalSpace
namespace CannasHarness.Smooth.Ch26InvariantExtension

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [hLie : LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,D × D)
local notation "L" => fun (g q : G) => g * q

private theorem smoothLeft (g : G) : ContMDiff ID ID ∞ (L g) :=
  contMDiff_const.mul contMDiff_id

private theorem haarForms_inverseChart_center (p : G) :
    (show D →L[ℝ] D from mfderiv ID ID (chartAt D p).symm (chartAt D p p)) =
      ContinuousLinearMap.id ℝ D := by
  let S : D →L[ℝ] D := mfderiv ID ID (chartAt D p).symm (chartAt D p p)
  let T : D →L[ℝ] D := mfderiv ID ID (chartAt D p) p
  have h := (mdifferentiable_chart (I := ID) p).symm_comp_deriv (mem_chart_source D p)
  change S.comp T = ContinuousLinearMap.id ℝ D at h
  have he : (⇑(extChartAt ID p) : G → D) = chartAt D p := by rw [extChartAt_coe]; rfl
  have hT : T = ContinuousLinearMap.id ℝ D := by
    change (mfderiv ID ID (chartAt D p) p : D →L[ℝ] D) = _
    rw [← he,mfderiv_extChartAt_self]
    rfl
  rwa [hT,ContinuousLinearMap.comp_id] at h

/-- The genuine inverse-translation pullback integrand, with fixed coefficient
space at the base point of integration. -/
def inverseTranslateCoeff {k : ℕ} (α : Form D G k) (p g : G) :
    D [⋀^Fin k]→L[ℝ] ℝ :=
  (Form.pullback (E := D) (L g⁻¹) α) p

set_option backward.isDefEq.respectTransparency false in
theorem inverseTranslateCoeff_continuous {k : ℕ} (α : Form D G k) (hα : α.IsSmooth)
    (p : G) : Continuous (inverseTranslateCoeff α p) := by
  rw [continuous_iff_continuousAt]
  intro g
  let c := chartAt D g
  let e := chartAt D p
  let y := e p
  let x := c g
  let f (z : D × D) : G := (c.symm z.1)⁻¹ * e.symm z.2
  have hx : x ∈ c.target := c.map_source (mem_chart_source D g)
  have hy : y ∈ e.target := e.map_source (mem_chart_source D p)
  have hf (z : D × D) (hz : z ∈ c.target ×ˢ e.target) :
      ContMDiffAt IX ID ∞ f z := by
    have h₁ : ContMDiffAt IX ID ∞ (fun z : D × D => c.symm z.1) z := (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas g) hz.1).comp z
      (ContinuousLinearMap.fst ℝ D D).contDiff.contDiffAt.contMDiffAt
    have h₂ : ContMDiffAt IX ID ∞ (fun z : D × D => e.symm z.2) z := (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz.2).comp z
      (ContinuousLinearMap.snd ℝ D D).contDiff.contDiffAt.contMDiffAt
    exact h₁.inv.mul h₂
  have hf0 := hf (x,y) ⟨hx,hy⟩
  have hn : ∀ᶠ z : D × D in 𝓝 (x,y), ContMDiffAt IX ID ∞ f z :=
    (show ∀ᶠ z : D × D in 𝓝 (x,y), z ∈ c.target ×ˢ e.target from
      (c.open_target.prod e.open_target).mem_nhds ⟨hx,hy⟩).mono fun z hz => hf z hz
  let J := ContinuousLinearMap.inr ℝ D D
  let C : (D × D) [⋀^Fin k]→L[ℝ] ℝ →L[ℝ] D [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM J
  let K (q : G) := C (nativeEuclideanPullback f α (c q,y))
  have hPair : ContinuousAt (fun q : G => (c q,y)) g :=
    (c.continuousAt (mem_chart_source D g)).prodMk continuousAt_const
  have hP : ContinuousAt (nativeEuclideanPullback f α) (x,y) :=
    (euclideanPullback_contDiffAt α hα hf0 hn).continuousAt
  have hC : ContinuousAt (fun q : G => nativeEuclideanPullback f α (c q,y)) g :=
    hP.comp_of_eq hPair rfl
  have hK : ContinuousAt K g := C.continuous.continuousAt.comp hC
  apply hK.congr
  filter_upwards [c.open_source.mem_nhds (mem_chart_source D g)] with q hq
  have hF := hf (c q,y) ⟨c.map_source hq,hy⟩
  let S : D → D × D := fun z => (c q,z)
  have hS : HasFDerivAt S J y := (hasFDerivAt_const (c q) y).prodMk (hasFDerivAt_id y)
  have hd := mfderiv_comp y (hF.mdifferentiableAt (by simp)) hS.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hS.fderiv] at hd
  have heq : f ∘ S = (L q⁻¹) ∘ e.symm := by
    funext z
    change (c.symm (c q))⁻¹ * e.symm z = q⁻¹ * e.symm z
    rw [c.left_inv hq]
  rw [heq, mfderiv_comp y ((smoothLeft (D := D) q⁻¹).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy :
      ContMDiffAt ID ID ∞ e.symm y).mdifferentiableAt (by simp))]
    at hd
  let B : D →L[ℝ] D := mfderiv ID ID e.symm y
  let F : D × D →L[ℝ] D := mfderiv IX ID f (c q,y)
  change (mfderiv ID ID (L q⁻¹) (e.symm y) : D →L[ℝ] D).comp B = F.comp J at hd
  rw [show B = _ from haarForms_inverseChart_center (D := D) p, ContinuousLinearMap.comp_id,
    e.left_inv (mem_chart_source D p)] at hd
  apply ContinuousAlternatingMap.ext
  intro v
  change α (f (c q,y)) (fun i => mfderiv IX ID f (c q,y) (J (v i))) =
    α (q⁻¹*p) (fun i => mfderiv ID ID (L q⁻¹) p (v i))
  have hv : f (c q,y) = q⁻¹*p := by
    change (c.symm (c q))⁻¹ * e.symm y = _
    rw [c.left_inv hq,e.left_inv (mem_chart_source D p)]
  rw [hv]
  exact congrArg (α (q⁻¹*p)) (funext fun i => (DFunLike.congr_fun hd (v i)).symm)


include hLie in
theorem haarFormsTopGroup : IsTopologicalGroup G where
  continuous_mul := by
    have h : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞ (fun p : G × G => p.1 * p.2) :=
      contMDiff_fst.mul contMDiff_snd
    exact h.continuous
  continuous_inv := (contMDiff_id.inv : ContMDiff ID ID ∞ (fun g : G => g⁻¹)).continuous

section Compact
variable [IsTopologicalGroup G] [FiniteDimensional ℝ D] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- A genuine CAM-valued integral of inverse-translation pullbacks. -/
def haarAverageForm {k : ℕ} (α : Form D G k) : Form D G k :=
  fun p => let b : D [⋀^Fin k]→L[ℝ] ℝ :=
      ∫ g, inverseTranslateCoeff α p g ∂Ch26CEH1.whiteheadCompactHaar
    b

omit [FiniteDimensional ℝ D] [T2Space G] in
theorem inverseTranslateCoeff_integrable {k : ℕ} (α : Form D G k) (hα : α.IsSmooth)
    (p : G) : Integrable (inverseTranslateCoeff α p) Ch26CEH1.whiteheadCompactHaar := by
  letI : (Ch26CEH1.whiteheadCompactHaar (G := G)).IsHaarMeasure :=
    Measure.isHaarMeasure_haarMeasure _
  exact (inverseTranslateCoeff_continuous α hα p).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ D] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem inverseTranslateCoeff_shift {k : ℕ} (α : Form D G k) (h p g : G) :
    let B : D →L[ℝ] D := mfderiv ID ID (L h) p
    (inverseTranslateCoeff α (h*p) g).compContinuousLinearMap B =
      inverseTranslateCoeff α p (h⁻¹*g) := by
  let B : D →L[ℝ] D := mfderiv ID ID (L h) p
  let C : D →L[ℝ] D := mfderiv ID ID (L g⁻¹) (h*p)
  let A : D →L[ℝ] D := mfderiv ID ID (L (h⁻¹*g)⁻¹) p
  have he : (L g⁻¹) ∘ (L h) = L (h⁻¹*g)⁻¹ := by
    funext z
    change g⁻¹ * (h*z) = (h⁻¹*g)⁻¹*z
    simp [mul_assoc]
  have hd := mfderiv_comp p ((smoothLeft (D := D) g⁻¹).mdifferentiableAt (by simp))
    ((smoothLeft (D := D) h).mdifferentiableAt (by simp))
  rw [he] at hd
  change A = C.comp B at hd
  have hp := congrFun he p
  apply ContinuousAlternatingMap.ext
  intro v
  change α (g⁻¹*(h*p)) (fun i => C (B (v i))) = α ((h⁻¹*g)⁻¹*p) (fun i => A (v i))
  exact congrArg₂ (fun q : G => fun u : Fin k → D => α q u) hp
    (funext fun i => (DFunLike.congr_fun hd (v i)).symm)

omit [FiniteDimensional ℝ D] [T2Space G] in
/-- Haar average is actually left invariant by change of variables g ↦ h⁻¹g. -/
theorem haarAverageForm_invariant {k : ℕ} (α : Form D G k) (hα : α.IsSmooth) :
    (haarAverageForm α).LeftInvariant := by
  intro h
  funext p
  let B : D →L[ℝ] D := mfderiv ID ID (L h) p
  let C : (D [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (D [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM B
  let μ : Measure G := Ch26CEH1.whiteheadCompactHaar
  letI : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  change C (∫ g, inverseTranslateCoeff α (h*p) g ∂μ) =
    ∫ g, inverseTranslateCoeff α p g ∂μ
  rw [← C.integral_comp_comm (inverseTranslateCoeff_integrable α hα (h*p))]
  have he : (fun g => C (inverseTranslateCoeff α (h*p) g)) =
      fun g => inverseTranslateCoeff α p (h⁻¹*g) :=
    funext fun g => inverseTranslateCoeff_shift α h p g
  rw [he, integral_mul_left_eq_self]

omit [FiniteDimensional ℝ D] [T2Space G] in
/-- Smoothness follows from actual left invariance and the smooth extension
of the coefficient at the identity, without differentiating under Haar. -/
theorem haarAverageForm_smooth {k : ℕ} (α : Form D G k) (hα : α.IsSmooth) :
    (haarAverageForm α).IsSmooth := by
  rw [← extendLeftInvariant_eq_of_invariant _ (haarAverageForm_invariant α hα)]
  exact extendLeftInvariant_smooth _

omit hLie [FiniteDimensional ℝ D] [T2Space G] in
/-- Normalization makes the actual integral fix each invariant form. -/
theorem haarAverageForm_eq_of_invariant {k : ℕ} (α : Form D G k) (hα : α.LeftInvariant) :
    haarAverageForm α = α := by
  funext p
  have he : (fun g => inverseTranslateCoeff α p g) = fun _ : G => α p :=
    funext fun g => congrFun (hα g⁻¹) p
  change (∫ g, inverseTranslateCoeff α p g ∂Ch26CEH1.whiteheadCompactHaar) = _
  let a : D [⋀^Fin k]→L[ℝ] ℝ := α p
  change (∫ g, inverseTranslateCoeff α p g ∂Ch26CEH1.whiteheadCompactHaar) = a
  rw [he, integral_const]
  change (Ch26CEH1.whiteheadCompactHaar (G := G) univ).toReal • a = a
  rw [Ch26CEH1.whiteheadCompactHaar_univ]
  simp
end Compact

#print axioms haarFormsTopGroup
#print axioms inverseTranslateCoeff_continuous
#print axioms inverseTranslateCoeff_integrable
#print axioms haarAverageForm_invariant
#print axioms haarAverageForm_smooth
#print axioms haarAverageForm_eq_of_invariant
end CannasHarness.Smooth.Ch26InvariantExtension
