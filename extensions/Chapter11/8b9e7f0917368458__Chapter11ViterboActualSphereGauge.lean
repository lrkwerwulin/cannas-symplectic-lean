import CannasHarness.Chapter11ActualPositiveSphereRadialGraph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! The actual homogeneous squared gauge of a positive radius graph.
Its unit level is exactly the given graph, with nonzero derivative in
the genuine ambient radial direction. Nothing new is assumed about
the gauge or the level hypersurface. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 420000
noncomputable section
open Set Function Filter Topology Metric Module
open scoped RealInnerProductSpace NNReal ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualSphereGauge
open Ch11ActualPositiveSphereRadialGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "S" => Metric.sphere (0:E) 1

def actualViterboUnitDirection (x : E) (hx : x≠0) : S :=
  ⟨‖x‖⁻¹•x,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

def actualViterboSphereGauge (r : S→ℝ) (x : E) : ℝ := by
  classical
  exact if hx : x≠0 then (‖x‖/r (actualViterboUnitDirection x hx))^2 else 0

theorem actual_viterbo_unit_direction_smul (x : E) (hx : x≠0) {a : ℝ} (ha : 0<a) :
    actualViterboUnitDirection (a•x) (smul_ne_zero ha.ne' hx)=actualViterboUnitDirection x hx := by
  apply Subtype.ext
  change ‖a•x‖⁻¹•(a•x)=‖x‖⁻¹•x
  rw [norm_smul,Real.norm_of_nonneg ha.le,smul_smul]
  have he : (a*‖x‖)⁻¹*a=‖x‖⁻¹ := by field_simp [ha.ne',norm_ne_zero_iff.mpr hx]
  rw [he]

theorem actual_viterbo_gauge_homogeneity (r : S→ℝ) (x : E) (hx : x≠0)
    {a : ℝ} (ha : 0<a) :
    actualViterboSphereGauge r (a•x)=a^2*actualViterboSphereGauge r x := by
  rw [actualViterboSphereGauge,dif_pos (smul_ne_zero ha.ne' hx),
    actual_viterbo_unit_direction_smul x hx ha]
  rw [actualViterboSphereGauge,dif_pos hx,norm_smul,Real.norm_of_nonneg ha.le,mul_div_assoc,mul_pow]

theorem actual_viterbo_gauge_radial_graph_one (r : S→ℝ) (hr : ∀p,0<r p) (p : S) :
    actualViterboSphereGauge r (actualWeinsteinSphereRadialGraph r p)=1 := by
  let x := actualWeinsteinSphereRadialGraph r p
  have hNorm : ‖x‖=r p := actual_weinstein_radial_graph_norm r hr p
  have hx : x≠0 := norm_ne_zero_iff.mp (hNorm.trans_ne (hr p).ne')
  have hd : actualViterboUnitDirection x hx=p := by
    apply Subtype.ext
    change ‖x‖⁻¹•(r p•p.val)=p.val
    rw [hNorm,smul_smul,inv_mul_cancel₀ (hr p).ne',one_smul]
  change actualViterboSphereGauge r x=1
  rw [actualViterboSphereGauge,dif_pos hx,hd,hNorm,div_self (hr p).ne',one_pow]

theorem actual_viterbo_gauge_one_level_eq_graph (r : S→ℝ) (hr : ∀p,0<r p) :
    {x : E | actualViterboSphereGauge r x=1}=range (actualWeinsteinSphereRadialGraph r) := by
  ext x
  constructor
  · intro he
    change actualViterboSphereGauge r x=1 at he
    have hx : x≠0 := by rintro rfl; simp [actualViterboSphereGauge] at he
    let p := actualViterboUnitDirection x hx
    have hpos : 0<‖x‖/r p := div_pos (norm_pos_iff.mpr hx) (hr p)
    rw [actualViterboSphereGauge,dif_pos hx] at he
    change (‖x‖/r p)^2=1 at he
    have heq : ‖x‖/r p=1 := by nlinarith only [he,hpos,sq_nonneg (‖x‖/r p-1)]
    have hNorm : ‖x‖=r p := (div_eq_iff (hr p).ne').mp heq |>.trans (one_mul _)
    refine ⟨p,?_⟩
    change r p•(‖x‖⁻¹•x)=x
    rw [←hNorm,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  · rintro ⟨p,rfl⟩
    exact actual_viterbo_gauge_radial_graph_one r hr p

variable {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
local notation "IH" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

def actualViterboPunctured (E : Type*) [NormedAddCommGroup E] : TopologicalSpace.Opens E :=
  ⟨({0}:Set E)ᶜ,isOpen_compl_singleton⟩

theorem actual_viterbo_unit_direction_contMDiff :
    ContMDiff IH IV ∞
      (fun x : actualViterboPunctured E=>actualViterboUnitDirection x.val x.property) := by
  let F : E→E := fun x=>‖x‖⁻¹•x
  have hF (x : E) (hx : x≠0) : ContDiffAt ℝ ∞ F x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hN : ContMDiff IH IH ∞ (fun x : actualViterboPunctured E=>F x.val) := by
    intro x
    exact contMDiffAt_subtype_iff.mpr (hF x.val x.property).contMDiffAt
  have hN' : ∀x : actualViterboPunctured E,F x.val∈S :=
    fun x=>(actualViterboUnitDirection x.val x.property).property
  exact hN.codRestrict_sphere (n:=n) hN'

theorem actual_viterbo_gauge_contDiffOn_punctured (r : S→ℝ) (hr : ∀ p,0<r p)
    (hR : ContMDiff IV IR ∞ r) :
    ContDiffOn ℝ ∞ (actualViterboSphereGauge r) ({0}:Set E)ᶜ := by
  classical
  let U := actualViterboPunctured E
  let F : U→S := fun x=>actualViterboUnitDirection x.val x.property
  let R₀ : E→ℝ := fun x=>if hx : x≠0 then r (actualViterboUnitDirection x hx) else 1
  have hF : ContMDiff IH IV ∞ F := actual_viterbo_unit_direction_contMDiff
  have hrF : ContMDiff IH IR ∞ (r∘F) := hR.comp hF
  have he : (fun x : U=>R₀ x.val)=r∘F := by
    funext x
    change (if hx : x.val≠0 then r (actualViterboUnitDirection x.val hx) else 1)=r (F x)
    rw [dif_pos (show x.val≠0 from x.property)]
  have hn : ContMDiff IH IR ∞ (fun x : U=>R₀ x.val) := he.symm ▸ hrF
  intro x hx
  have hx0 : x≠0 := hx
  have hAt : ContMDiffAt IH IR ∞ R₀ x :=
    contMDiffAt_subtype_iff.mp (hn (⟨x,hx⟩:U))
  have hnr : R₀ x≠0 := by
    change (if he : x≠0 then r (actualViterboUnitDirection x he) else 1)≠0
    exact (dif_pos hx0).symm ▸ (hr (actualViterboUnitDirection x hx0)).ne'
  have hd : ContDiffAt ℝ ∞ (fun y : E=>(‖y‖/R₀ y)^2) x :=
    ((contDiffAt_norm ℝ hx0).div hAt.contDiffAt hnr).pow 2
  have hlocal : actualViterboSphereGauge r=ᶠ[𝓝 x] (fun y : E=>(‖y‖/R₀ y)^2) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hy0 : y≠0 := hy
    rw [actualViterboSphereGauge,dif_pos hy0]
    change (‖y‖/r (actualViterboUnitDirection y hy0))^2=
      (‖y‖/(if hh : y≠0 then r (actualViterboUnitDirection y hh) else 1))^2
    rw [dif_pos hy0]
  exact (hd.congr_of_eventuallyEq hlocal).contDiffWithinAt

#print axioms actual_viterbo_gauge_homogeneity
#print axioms actual_viterbo_gauge_one_level_eq_graph
#print axioms actual_viterbo_gauge_contDiffOn_punctured
end CannasHarness.Smooth.Ch11ViterboActualSphereGauge
