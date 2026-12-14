import CannasHarness.Chapter23ActualOrbitCosetSmooth

/-! The actual smooth inclusion has injective native derivative and the
actual group-to-coset projection is a submersion in the differential
sense. The latter is checked using genuine group representatives
through each specified point, including nontrivial stabilizers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Manifold ChartedSpace
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch23ActualOrbit
open Ch22HW17.ConstantRank Ch22OrbitStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (p : M)
local notation "a" => chartAt D (1:G)
local notation "R" => rangeAt (orbitCoord ψ p) (chartAt D (1:G) 1)
local notation "K" => kernelAt (orbitCoord ψ p) (chartAt D (1:G) 1)
local notation "Q" => G ⧸ ψ.stabilizer p
local notation "O" => ψ.orbit p
variable (H : LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1:G) 1))
variable (B : ActualOrbitPatch ψ p H)
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,R)

omit [CompactSpace G] [T2Space M] in
theorem actualOrbit_inclusion_derivative_injective :
    letI := actualOrbitChartedSpace ψ p H B
    ∀ o : O, Function.Injective (mfderiv IR IM (Subtype.val : O → M) o) := by
  letI := actualOrbitChartedSpace ψ p H B
  letI := actualOrbitIsManifold ψ p H B
  intro o
  obtain ⟨g,hg⟩ := translatedCharts_cover ψ p H B o
  let c := translatedOrbitChart ψ p H B g
  let f : M → R := fun z => orbitReadout ψ p H (ψ.action g⁻¹ z)
  let incl : O → M := Subtype.val
  have hc : c ∈ IsManifold.maximalAtlas IR ∞ O := IsManifold.subset_maximalAtlas ⟨g,rfl⟩
  have hmd : c.MDifferentiable IR IR :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
  have hf : ContMDiffAt IM IR ∞ f (incl o) :=
    ((orbitReadout_smooth ψ p H B).contMDiffAt
      (B.openW.mem_nhds ((translatedChart_source ψ p H B g o).mp hg))).comp _
        (actionSlice_smooth ψ g⁻¹ _)
  have hincl := (actualOrbit_inclusion_smooth ψ p H B o).mdifferentiableAt (by simp)
  have hd : mfderiv IR IR c o = (mfderiv IM IR f (incl o)).comp (mfderiv IR IM incl o) :=
    mfderiv_comp o (hf.mdifferentiableAt (by simp)) hincl
  have hi := hmd.mfderiv_injective hg
  rw [hd] at hi
  exact Function.Injective.of_comp hi

variable [LieGroup 𝓘(ℝ,D) ∞ G]

omit [CompactSpace G] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem originalGroupParam_smooth :
    ContMDiffOn 𝓘(ℝ,K × R) IG ∞ (groupParam ψ p H) (H.U ×ˢ H.V) := by
  have ha : ContMDiffOn IG IG ∞ (a).symm (a).target := contMDiffOn_chart_symm
  exact ha.comp ((H.sourceLinear.toContinuousLinearMap.contDiff.comp_contDiffOn
    H.inverseSmooth).contMDiffOn) fun w hw => (H.originalDomain hw).1

omit [CompactSpace G] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem originalGroupParam_base :
    groupParam ψ p H ((H.sourceLinear.symm (a 1)).1,(H.targetLinear (orbitCoord ψ p (a 1))).1) = 1 := by
  unfold groupParam
  have hform := H.chartFormula (H.sourceLinear.symm (a 1))
  rw [H.sourceLinear.apply_symm_apply] at hform
  rw [← hform,H.chart.left_inv H.baseInSource,H.sourceLinear.apply_symm_apply,
    (a).left_inv (mem_chart_source D _)]

theorem actualCosetProjection_derivative_surjective :
    letI := actualCosetChartedSpace ψ p H B
    ∀ g : G, Function.Surjective (mfderiv IG IR (QuotientGroup.mk : G → Q) g) := by
  letI := actualCosetChartedSpace ψ p H B
  letI := actualCosetIsManifold ψ p H B
  intro g
  let π : G → Q := QuotientGroup.mk
  let c := actualCosetChart ψ p H B g
  let k : K := (H.sourceLinear.symm (a 1)).1
  let r₀ : R := (H.targetLinear (orbitCoord ψ p (a 1))).1
  let s : R → G := fun r => g * groupParam ψ p H (k,r)
  have hs : ContMDiffOn IR IG ∞ s H.V := by
    have hpair : ContMDiff IR (𝓘(ℝ,K × R)) ∞ (fun r : R => (k,r)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact contMDiffOn_const.mul ((originalGroupParam_smooth ψ p H).comp hpair.contMDiffOn
      (fun _ hr => ⟨H.baseVert,hr⟩))
  have hsg : s r₀ = g := by
    change g * groupParam ψ p H (k,r₀) = g
    rw [originalGroupParam_base,mul_one]
  have hf : ∀ r ∈ H.V, c (π (s r)) = r := by
    intro r hr
    let w : K × R := (k,r)
    have hm := (groupParam_orbit ψ p H w ⟨H.baseVert,hr⟩).2
    change translatedOrbitChart ψ p H B g (compactOrbitHomeomorph ψ p (π (s r))) = r
    rw [translatedChart_apply,compactOrbitHomeomorph_apply_mk]
    show orbitReadout ψ p H (ψ.action g⁻¹ (ψ.action (g * groupParam ψ p H w) p)) = r
    rw [← ψ.mul,← mul_assoc,inv_mul_cancel,one_mul]
    unfold orbitReadout
    rw [hm,graphCoords_readout]
  have hg : π g ∈ c.source := by
    change compactOrbitHomeomorph ψ p (π g) ∈ (translatedOrbitChart ψ p H B g).source
    rw [translatedChart_source,compactOrbitHomeomorph_apply_mk,← ψ.mul,inv_mul_cancel,ψ.one]
    exact B.center
  have hmdS := ((hs.contMDiffAt (H.openV.mem_nhds H.baseHorz)).mdifferentiableAt (by simp))
  have hmdP := ((actualCosetProjection_smooth ψ p H B g).mdifferentiableAt (by simp))
  have hc : c ∈ IsManifold.maximalAtlas IR ∞ Q := IsManifold.subset_maximalAtlas ⟨g,rfl⟩
  have hcd : c.MDifferentiable IR IR :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩
  have hh : (c ∘ π) ∘ s =ᶠ[𝓝 r₀] (id : R → R) := by
    filter_upwards [H.openV.mem_nhds H.baseHorz] with r hr
    exact hf r hr
  have hd : (mfderiv IR IR ((c ∘ π) ∘ s) r₀ : R →L[ℝ] R) =
      (mfderiv IR IR (id : R → R) r₀ : R →L[ℝ] R) := hh.mfderiv_eq
  have he := mfderiv_comp (I := IR) (I' := IG) (I'' := IR) r₀
    (hsg.symm ▸ (hcd.mdifferentiableAt hg).comp g hmdP) hmdS
  let der : G → D →L[ℝ] R := fun x => mfderiv IG IR (c ∘ π) x
  change (mfderiv IR IR ((c ∘ π) ∘ s) r₀ : R →L[ℝ] R) =
    (der (s r₀)).comp (mfderiv IR IG s r₀) at he
  rw [hd,mfderiv_id,hsg] at he
  have hpc : der g = (mfderiv IR IR c (π g)).comp (mfderiv IG IR π g) :=
    mfderiv_comp g (hcd.mdifferentiableAt hg) hmdP
  rw [hpc] at he
  intro v
  refine ⟨mfderiv IR IG s r₀ (mfderiv IR IR c (π g) v),?_⟩
  apply hcd.mfderiv_injective hg
  exact (DFunLike.congr_fun he (mfderiv IR IR c (π g) v)).symm

#print axioms actualOrbit_inclusion_derivative_injective
#print axioms originalGroupParam_smooth
#print axioms originalGroupParam_base
#print axioms actualCosetProjection_derivative_surjective
end CannasHarness.Smooth.Ch23ActualOrbit
