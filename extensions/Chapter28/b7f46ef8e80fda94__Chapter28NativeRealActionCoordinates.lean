import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeRealActionCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IRxE" => ModelWithCorners.prod IR IE

/-- One ordinary coordinate map read in the actual original chart
at its original center p. No extension on an open time region is given. -/
def nativeRealActionCoords (φ : ℝ × M → M) (p : M) (x : ℝ × E) : E :=
  chartAt E p (φ (x.1,(chartAt E p).symm x.2))

def nativeRealActionChartDomain (φ : ℝ × M → M) (p : M) : Set (ℝ × E) :=
  {x | x.2 ∈ (chartAt E p).target ∧ φ (x.1,(chartAt E p).symm x.2) ∈ (chartAt E p).source}

def nativeRealActionSpatialJet (φ : ℝ × M → M) (p : M) (x : ℝ × E) : E →L[ℝ] E :=
  (fderiv ℝ (nativeRealActionCoords φ p) x).comp (ContinuousLinearMap.inr ℝ ℝ E)

omit [NormedSpace ℝ E] in
theorem nativeRealActionChartDomain_open (φ : ℝ × M → M) (hφ : Continuous φ) (p : M) :
    IsOpen (nativeRealActionChartDomain (E:=E) φ p) := by
  let b := chartAt E p
  let T : Set (ℝ × E) := Prod.snd ⁻¹' b.target
  have hT : IsOpen T := b.open_target.preimage continuous_snd
  have hS : ContinuousOn (fun w : ℝ × E ↦ b.symm w.2) T :=
    b.continuousOn_symm.comp continuous_snd.continuousOn (fun _ h ↦ h)
  have hP : ContinuousOn (fun w : ℝ × E ↦ (w.1,b.symm w.2)) T := continuous_fst.continuousOn.prodMk hS
  exact (hφ.comp_continuousOn hP).isOpen_inter_preimage hT b.open_source

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

theorem nativeRealActionCoords_contDiffAt (φ : ℝ × M → M) (hφ : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ φ)
    (p : M) (x : ℝ × E) (hx : x ∈ nativeRealActionChartDomain φ p) :
    ContDiffAt ℝ ∞ (nativeRealActionCoords φ p) x := by
  let b := chartAt E p
  have hA : ContMDiffAt IE IE ∞ (b.symm : E → M) x.2 :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=IE) p) hx.1
  have hB : ContMDiffAt IE IE ∞ (b : M → E) (φ (x.1,b.symm x.2)) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=IE) p) hx.2
  have h₀ : ContMDiffAt IRxE IR ∞ (Prod.fst : ℝ × E → ℝ) x := contMDiff_fst.contMDiffAt
  have h₁ : ContMDiffAt IRxE IE ∞ (Prod.snd : ℝ × E → E) x := contMDiff_snd.contMDiffAt
  have hP : ContMDiffAt IRxE (ModelWithCorners.prod IR IE) ∞
      (fun w : ℝ × E ↦ (w.1,b.symm w.2)) x := h₀.prodMk (hA.comp x h₁)
  have hF : ContMDiffAt IRxE IE ∞ (nativeRealActionCoords φ p) x :=
    hB.comp x (hφ.contMDiffAt.comp x hP)
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hF
  exact hF.contDiffAt

omit [NormedSpace ℝ E] [IsManifold (modelWithCornersSelf ℝ E) ∞ M] in
theorem nativeRealActionCoords_zero (φ : ℝ × M → M) (h0 : ∀ q : M, φ (0,q) = q)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) : nativeRealActionCoords φ p (0,y) = y := by
  unfold nativeRealActionCoords
  rw [h0]
  exact (chartAt E p).right_inv hy

theorem nativeRealActionSpatialJet_zero (φ : ℝ × M → M)
    (hφ : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ φ) (h0 : ∀ q : M, φ (0,q) = q)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    nativeRealActionSpatialJet φ p (0,y) = ContinuousLinearMap.id ℝ E := by
  let b := chartAt E p
  have hyy : (0,y) ∈ nativeRealActionChartDomain φ p := by
    refine ⟨hy,?_⟩
    change φ (0,b.symm y) ∈ b.source
    rw [h0]
    exact b.map_target hy
  have hW := ((nativeRealActionCoords_contDiffAt φ hφ p (0,y) hyy).differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (fun z : E ↦ nativeRealActionCoords φ p (0,z))
      (nativeRealActionSpatialJet φ p (0,y)) y :=
    hW.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) 0 y)
  have hEq : (fun z : E ↦ nativeRealActionCoords φ p (0,z)) =ᶠ[𝓝 y] id := by
    filter_upwards [b.open_target.mem_nhds hy] with z hz
    exact nativeRealActionCoords_zero φ h0 p z hz
  exact hD.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hEq)

/-- A single actual product radius at (0, b(p)) works uniformly.
Both chart memberships are real, and the spatial operator differs
from the identity by at most 1/2 throughout that box. -/
theorem exists_nativeRealActionCoords_uniform_half_box (φ : ℝ × M → M)
    (hφ : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ φ) (h0 : ∀ q : M, φ (0,q) = q) (p : M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ) (y : E), |t| < ε → y ∈ Metric.ball (chartAt E p p) ε →
      (t,y) ∈ nativeRealActionChartDomain φ p ∧
      ‖nativeRealActionSpatialJet φ p (t,y) - ContinuousLinearMap.id ℝ E‖ ≤ (1/2:ℝ) := by
  let b := chartAt E p
  let z : ℝ × E := (0,b p)
  let D := nativeRealActionChartDomain (E:=E) φ p
  let K := nativeRealActionSpatialJet (E:=E) φ p
  let I₀ := ContinuousLinearMap.id ℝ E
  have hb := mem_chart_source E p
  have hz : z ∈ D := by
    refine ⟨b.map_source hb,?_⟩
    change φ (0,b.symm (b p)) ∈ b.source
    rw [h0,b.left_inv hb]
    exact hb
  have hD := nativeRealActionChartDomain_open (E:=E) φ hφ.continuous p
  have hF := nativeRealActionCoords_contDiffAt φ hφ p z hz
  let pre := (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hK : ContinuousAt K z := pre.continuous.continuousAt.comp (hF.continuousAt_fderiv (by simp))
  have hK0 : K z = I₀ := nativeRealActionSpatialJet_zero φ hφ h0 p (b p) (b.map_source hb)
  have hq : Metric.ball I₀ (1/2:ℝ) ∈ 𝓝 (K z) := by rw [hK0]; exact Metric.ball_mem_nhds _ (by norm_num)
  have hev : D ∩ K ⁻¹' Metric.ball I₀ (1/2:ℝ) ∈ 𝓝 z :=
    inter_mem (hD.mem_nhds hz) (hK.preimage_mem_nhds hq)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨ε,hε,fun t y ht hy ↦ ?_⟩
  have htz : (t,y) ∈ Metric.ball z ε := by
    change max (dist t (0:ℝ)) (dist y (b p)) < ε
    rw [Real.dist_eq,sub_zero]
    exact max_lt_iff.mpr ⟨ht,hy⟩
  obtain ⟨hu,hk⟩ := hBall htz
  exact ⟨hu,by simpa only [dist_eq_norm] using (show dist (K (t,y)) I₀ < (1/2:ℝ) from hk).le⟩

#print axioms nativeRealActionChartDomain_open
#print axioms nativeRealActionCoords_contDiffAt
#print axioms nativeRealActionSpatialJet_zero
#print axioms exists_nativeRealActionCoords_uniform_half_box
end CannasHarness.Chapter28NativeRealActionCoordinates
