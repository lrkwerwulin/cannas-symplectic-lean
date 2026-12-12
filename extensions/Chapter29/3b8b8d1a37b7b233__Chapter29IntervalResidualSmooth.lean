import CannasHarness.Chapter29IntervalResidualAction

/-! Native joint smoothness of the actual descended residual circle
action and its original interval moment coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Filter
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction

abbrev CircleModel := EuclideanSpace ℝ (Fin 1)
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact

theorem chartCharacter_contMDiff (i : Fin 2) :
    ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ∞ (chartCharacter i) := by
  fin_cases i
  · change ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun u : Circle ↦ (u : ℂ))
    exact contMDiff_coe_sphere
  · change ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun u : Circle ↦ ((u⁻¹ : Circle) : ℂ))
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun u : Circle ↦ (u : ℂ)) := contMDiff_coe_sphere
    exact hc.comp (contMDiff_inv (𝓡 1) ∞)

theorem contDiff_chartMoment {a b : ℝ} (hab : a < b) (i : Fin 2) :
    ContDiff ℝ ∞ (chartMoment a b i) := by
  have hs := (contDiff_scale hab).pow 2
  have hm : ContDiff ℝ ∞ (fun w : ℂ ↦ Real.pi*(scale a b w)^2) := contDiff_const.mul hs
  fin_cases i
  · exact contDiff_const.add hm
  · exact contDiff_const.sub hm

section Native
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

/-- Actual joint native C-infinity smoothness, including the circle's
independently installed standard analytic sphere/Lie-group atlas. -/
theorem residualAction_contMDiff :
    ContMDiff (𝓘(ℝ,CircleModel).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
      (fun p : Circle × OrbitQuotient a b ↦ residualAction p.1 p.2) := by
  intro p
  let i := selectedIndex hab p.2
  have hi : p.2 ∈ (orbitChart hab i).source := by
    rw [← preferredChart p.2]
    exact mem_chart_source ℂ p.2
  have he : orbitChart hab i ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  have hsnd : ContMDiff (𝓘(ℝ,CircleModel).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
      (Prod.snd : Circle × OrbitQuotient a b → OrbitQuotient a b) := contMDiff_snd
  have hfst : ContMDiff (𝓘(ℝ,CircleModel).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,CircleModel) ∞
      (Prod.fst : Circle × OrbitQuotient a b → Circle) := contMDiff_fst
  have hcoord := (contMDiffAt_of_mem_maximalAtlas he hi).comp p hsnd.contMDiffAt
  have hchar := (chartCharacter_contMDiff i).contMDiffAt.comp p hfst.contMDiffAt
  have hmul : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
      (fun z : ℂ × ℂ ↦ z.1*z.2) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1*z.2) := contDiff_fst.mul contDiff_snd
    exact hm.contMDiff
  have hinv : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (orbitChart hab i).symm := by
    intro w
    exact contMDiffAt_symm_of_mem_maximalAtlas he (by simp)
  have hs := hinv.contMDiffAt.comp p (hmul.contMDiffAt.comp p (hchar.prodMk hcoord))
  apply hs.congr_of_eventuallyEq
  have hopen : IsOpen {r : Circle × OrbitQuotient a b | r.2 ∈ (orbitChart hab i).source} :=
    (orbitChart hab i).open_source.preimage continuous_snd
  filter_upwards [hopen.mem_nhds hi] with r hr
  exact residualAction_local hab i r.1 r.2 hr

/-- A genuine native SmoothAction of the original residual circle. -/
def residualSmoothAction : SmoothAction CircleModel Circle ℂ (OrbitQuotient a b) where
  action := residualAction
  one := residualAction_one
  mul := residualAction_mul
  smooth := residualAction_contMDiff

/-- The actual original dual-lattice moment coordinate is globally native
C-infinity on the genuine quotient atlas. -/
theorem residualMoment_contMDiff :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (residualMoment a b) := by
  intro q
  let i := selectedIndex hab q
  have hi : q ∈ (orbitChart hab i).source := by
    rw [← preferredChart q]
    exact mem_chart_source ℂ q
  have he : orbitChart hab i ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  have hc := contMDiffAt_of_mem_maximalAtlas he hi
  have hm := (contDiff_chartMoment hab i).contMDiff.contMDiffAt.comp q hc
  apply hm.congr_of_eventuallyEq
  filter_upwards [(orbitChart hab i).open_source.mem_nhds hi] with r hr
  exact residualMoment_local hab i r hr

end Native
end CannasHarness.Chapter29IntervalResidualSmooth
