import CannasHarness.Chapter28OrientedCircleTangent
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The original surface derivative representation and oriented integer
weight are attached to the ACTUALLY CONSTRUCTED original Bochner chart.
No representation or ordinary linearizing chart is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalWeightedCircleChart
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter28OriginalCircleCoordinateWindow
open CannasHarness.Chapter28OriginalCircleTangentAverage
open CannasHarness.Chapter28OriginalCircleBochnerChart
open CannasHarness.Chapter28OrientedCircleTangent
open CannasHarness.Chapter28NativeWeightedCircleBoundary
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
local notation "I" => 𝓘(ℝ,ℂ)

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
/-- Actual inverse differential identity on a genuine original open
partial diffeomorphism, from its two exact native smooth directions. -/
theorem chart_inverse_differential (e : OpenPartialHomeomorph M ℂ)
    (hE : ContMDiffOn I I ∞ e e.source) (hI : ContMDiffOn I I ∞ e.symm e.target)
    {z : ℂ} (hz : z ∈ e.target) :
    (mfderiv I I e (e.symm z)).comp (mfderiv I I e.symm z) = ContinuousLinearMap.id ℝ ℂ := by
  have hf := ((hE (e.symm z) (e.map_target hz)).contMDiffAt (e.open_source.mem_nhds (e.map_target hz))).mdifferentiableAt (by simp)
  have hi := ((hI z hz).contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have he : (e ∘ e.symm) =ᶠ[𝓝 z] id := Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun _ hy ↦ e.right_inv hy)
  have hd := mfderiv_comp z hf hi
  have heD : mfderiv I I (e ∘ e.symm) z = mfderiv I I id z := he.mfderiv_eq
  rw [heD,mfderiv_id] at hd
  exact hd.symm

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem chart_forward_differential (e : OpenPartialHomeomorph M ℂ)
    (hE : ContMDiffOn I I ∞ e e.source) (hI : ContMDiffOn I I ∞ e.symm e.target)
    {q : M} (hq : q ∈ e.source) :
    (mfderiv I I e.symm (e q)).comp (mfderiv I I e q) = ContinuousLinearMap.id ℝ ℂ := by
  have hf := ((hE q hq).contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hi := ((hI (e q) (e.map_source hq)).contMDiffAt (e.open_target.mem_nhds (e.map_source hq))).mdifferentiableAt (by simp)
  have he : (e.symm ∘ e) =ᶠ[𝓝 q] id := Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hq) (fun _ hy ↦ e.left_inv hy)
  have hd := mfderiv_comp q hi hf
  have heD : mfderiv I I (e.symm ∘ e) q = mfderiv I I id q := he.mfderiv_eq
  rw [heD,mfderiv_id] at hd
  exact hd.symm

/-- The native derivative of the original preferred centered chart at
its ORIGINAL center is identity in the actual native tangent model. -/
theorem original_centered_chart_differential (ψ : SmoothAction CircleModel Circle ℂ M) (p : M) :
    mfderiv I I (originalWindowChart ψ p) p = ContinuousLinearMap.id ℝ ℂ := by
  let c := chartAt ℂ p
  have hc : mfderiv I I c p = ContinuousLinearMap.id ℝ ℂ := by
    convert! (show mfderiv I I (extChartAt I p) p = ContinuousLinearMap.id ℝ ℂ from
      mfderiv_extChartAt_self) using 1
  have ht : ContMDiff I I ∞ (fun x : ℂ ↦ x-c p) := (contDiff_id.sub contDiff_const).contMDiff
  have hct : ContMDiffAt I I ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ p)
  have hd := mfderiv_comp p (ht.mdifferentiableAt (by simp)) (hct.mdifferentiableAt (by simp))
  have he : (originalWindowChart ψ p : M → ℂ) = (fun x : ℂ ↦ x-c p) ∘ c := rfl
  have hT : mfderiv I I (fun x : ℂ ↦ x-c p) (c p) = ContinuousLinearMap.id ℝ ℂ := by
    rw [mfderiv_eq_fderiv]
    have hh : HasFDerivAt (fun x : ℂ ↦ x-c p) (ContinuousLinearMap.id ℝ ℂ) (c p) :=
      (hasFDerivAt_id (𝕜 := ℝ) (c p)).sub_const (c p)
    exact hh.fderiv
  rw [he,hd,hT,hc]
  rfl

/-- Native original weighted coordinates. The integer weight and its
orientation are DERIVED from the original invariant symplectic form. -/
theorem exists_original_weighted_chart
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (p : M) (hp : ∀ u : Circle, ψ.action u p = p)
    (hη : ∀ u : Circle, Form.pullback (ψ.action u) η.form = η.form) :
    ∃ (L : ℂ ≃L[ℝ] ℂ) (k : ℤ) (e : OpenPartialHomeomorph M ℂ),
      p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      (∀ (u : Circle) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source) ∧
      (∀ (u : Circle) (q : M), q ∈ e.source →
        e (ψ.action u q) = (weightedCircleAction k).action u (e q)) ∧
      mfderiv I I e p = L.toContinuousLinearMap ∧
      0 < (η.form p).compContinuousLinearMap L.symm.toContinuousLinearMap ![1,Complex.I] := by
  let ρ := fixedTangentRepresentation ψ p hp
  have hc (v : ℂ) : Continuous (fun u : Circle ↦ ρ u v) :=
    continuous_clm_apply.mp (fixedTangentRepresentation_contMDiff ψ p hp).continuous v
  have hA : η.form p ≠ 0 := by
    intro hz
    have he : (1 : ℂ) = 0 := η.isSymplectic.2.2 p (1 : ℂ) (fun v ↦ by rw [Form.eval₂,hz];rfl)
    exact one_ne_zero he
  have hInv (u : Circle) : (η.form p).compContinuousLinearMap (ρ u).toContinuousLinearMap = η.form p := by
    have he := congrFun (hη u) p
    unfold Form.pullback at he
    rw [hp u] at he
    exact he
  obtain ⟨L,k,hPos,hWeight⟩ := exists_oriented_integer_weight_frame ρ hc (η.form p) hA hInv
  obtain ⟨a,hpa,_hSub,ha0,haF,haI,haInv,haEquiv,_hEq,hNorm⟩ :=
    exists_original_smooth_equivariant_chart ψ p hp
  let κ := originalWindowChart ψ p
  have hpκ : p ∈ κ.source := originalWindowChart_mem_source ψ p hp
  have hκ0 : κ p = 0 := originalWindowChart_center ψ p
  have hκInv : mfderiv I I κ.symm 0 = ContinuousLinearMap.id ℝ ℂ := by
    have he := chart_forward_differential κ (originalWindowChart_contMDiffOn ψ p)
      (originalWindowChart_symm_contMDiffOn ψ p) hpκ
    rw [hκ0,original_centered_chart_differential] at he
    have he' : (show ℂ →L[ℝ] ℂ from mfderiv I I κ.symm 0).comp (ContinuousLinearMap.id ℝ ℂ) = ContinuousLinearMap.id ℝ ℂ := by
      convert! he using 1
    simpa only [ContinuousLinearMap.comp_id] using he' 
  have haD : mfderiv I I a p = ContinuousLinearMap.id ℝ ℂ := by
    have h0 : (0 : ℂ) ∈ κ.target := originalWindowChart_zero_target ψ p hp
    have hi := ((originalWindowChart_symm_contMDiffOn ψ p) 0 h0).contMDiffAt (κ.open_target.mem_nhds h0)
    have hf := (haF p hpa).contMDiffAt (a.open_source.mem_nhds hpa)
    have hd := mfderiv_comp 0 (by simpa only [originalWindowChart_symm_zero ψ p hp] using hf.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))
    have hd' : (show ℂ →L[ℝ] ℂ from mfderiv I I (a ∘ κ.symm) 0) =
        (show ℂ →L[ℝ] ℂ from mfderiv I I a (κ.symm 0)).comp (show ℂ →L[ℝ] ℂ from mfderiv I I κ.symm 0) := by
      convert! hd using 1
    have hDnorm : (show ℂ →L[ℝ] ℂ from mfderiv I I (a ∘ κ.symm) 0) = ContinuousLinearMap.id ℝ ℂ := by
      rw [mfderiv_eq_fderiv]
      convert! hNorm.fderiv using 1
    rw [hDnorm,originalWindowChart_symm_zero ψ p hp,hκInv,ContinuousLinearMap.comp_id] at hd'
    exact hd'.symm
  let e := a.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hSrc : e.source = a.source := by simp [e]
  have hep : p ∈ e.source := hSrc ▸ hpa
  have hEF : ContMDiffOn I I ∞ e e.source :=
    L.contDiff.contMDiff.comp_contMDiffOn (haF.mono (fun _ hx ↦ hx.1))
  have hEI : ContMDiffOn I I ∞ e.symm e.target :=
    haI.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hy ↦ hy.2)
  refine ⟨L,k,e,hep,?_,hEF,hEI,?_,?_,?_,hPos⟩
  · change L (a p) = 0
    rw [ha0,map_zero]
  · intro u q
    rw [hSrc]
    exact haInv u q
  · intro u q hq
    change L (a (ψ.action u q)) = ((u^k : Circle) : ℂ)*L (a q)
    rw [haEquiv u q (hSrc ▸ hq)]
    exact hWeight u (a q)
  · have hLF : ContMDiff I I ∞ L := L.contDiff.contMDiff
    have hd := mfderiv_comp p (hLF.mdifferentiableAt (by simp))
      (((haF p hpa).contMDiffAt (a.open_source.mem_nhds hpa)).mdifferentiableAt (by simp))
    change mfderiv I I (L ∘ a) p = L.toContinuousLinearMap
    have hLD : mfderiv I I L (a p) = L.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact L.toContinuousLinearMap.fderiv
    rw [hd,hLD,haD]
    rfl

end CannasHarness.Chapter28OriginalWeightedCircleChart
