import CannasHarness.CodexAIGCChapter25NativeHopfSphereHomeomorph
import Mathlib.Geometry.Manifold.Diffeomorph

/-! In both directions smoothness concerns the genuine compatible
Hopf affine CP¹ atlas and the pinned stereographic sphere atlas. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

open Set Metric Topology IsManifold
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
attribute [local instance] hopfComplexInv hopfComplexMul

local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)
local notation "I₂" => 𝓡 2
local notation "I₃" => 𝓡 3
local notation "I𝕔" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance dimHopfDiffeoS2 : Fact (Module.finrank ℝ HopfS2Ambient = 2+1) := ⟨by simp⟩
local instance dimHopfDiffeoS3 : Fact (Module.finrank ℝ (ReebSphereAmbient 1) = 3+1) := ⟨by simp⟩

/-- Smoothness of the descended map in the exact already verified
affine atlas, by the explicit smooth sphere section in each chart. -/
theorem projectiveToHopfSphere_contMDiff :
    ContMDiff Iₕ I₂ ∞ projectiveToHopfSphere := by
  intro q
  obtain ⟨i,hi⟩ := hopfAffineDomains_cover 1 q
  let e := hopfProjectivePartialChart 1 i
  have hmax : e ∈ maximalAtlas Iₕ ∞ CP₁ := by
    apply subset_maximalAtlas
    exact ⟨i,rfl⟩
  have hs : ContMDiffOn Iₕ I₂ ∞ projectiveToHopfSphere e.source := by
    apply (contMDiffOn_iff_source_of_mem_maximalAtlas hmax
      (subset_rfl : e.source ⊆ e.source)).mpr
    have hh : ContMDiff Iₕ I₂ ∞ (fun z ↦ hopfSphereQuadratic (hopfAffineSection 1 i z)) :=
      hopfSphereQuadratic_contMDiff.comp (hopfAffineSection_contMDiff 1 i)
    have he : projectiveToHopfSphere ∘ (e.extend Iₕ).symm =
        (fun z ↦ hopfSphereQuadratic (hopfAffineSection 1 i z)) := by
      funext z
      change projectiveToHopfSphere (hopfFromAffine 1 i z) = _
      rw [← hopfAffineSection_projects,projectiveToHopfSphere_proj]
    rw [he]
    exact hh.contMDiffOn
  exact (hs q hi).contMDiffAt ((hopfAffineDomain_open 1 i).mem_nhds hi)

theorem hopfS2_coordinate_contMDiff (i : Fin 3) :
    ContMDiff I₂ Iᵣ ∞ (fun u : HopfS2 ↦ u.val i) := by
  have h : ContMDiff I₂ 𝓘(ℝ,HopfS2Ambient) ∞ ((↑) : HopfS2 → HopfS2Ambient) :=
    contMDiff_coe_sphere
  exact (EuclideanSpace.proj i).contDiff.contMDiff.comp h

theorem hopfNorthRatio_contMDiffOn :
    ContMDiffOn I₂ I𝕔 ∞ hopfNorthRatio {u : HopfS2 | 1+u.val 2 ≠ 0} := by
  have hx := hopfS2_coordinate_contMDiff 0
  have hy := hopfS2_coordinate_contMDiff 1
  have hu : ContMDiff I₂ I𝕔 ∞ (fun u : HopfS2 ↦ (⟨u.val 0,u.val 1⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp (hx.prodMk_space hy)
  have hz : ContMDiff I₂ Iᵣ ∞ (fun u : HopfS2 ↦ 1 + u.val 2) :=
    contMDiff_const.add (hopfS2_coordinate_contMDiff 2)
  have hd : ContMDiff I₂ I𝕔 ∞ (fun u : HopfS2 ↦ (↑(1+u.val 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hz
  exact hu.contMDiffOn.div₀ hd.contMDiffOn (fun _ h ↦ Complex.ofReal_ne_zero.mpr h)

theorem hopfSouthRatio_contMDiffOn :
    ContMDiffOn I₂ I𝕔 ∞ hopfSouthRatio {u : HopfS2 | 1-u.val 2 ≠ 0} := by
  have hx := hopfS2_coordinate_contMDiff 0
  have hy := (hopfS2_coordinate_contMDiff 1).neg
  have hu : ContMDiff I₂ I𝕔 ∞ (fun u : HopfS2 ↦ (⟨u.val 0,-u.val 1⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp (hx.prodMk_space hy)
  have hz : ContMDiff I₂ Iᵣ ∞ (fun u : HopfS2 ↦ 1 - u.val 2) :=
    contMDiff_const.sub (hopfS2_coordinate_contMDiff 2)
  have hd : ContMDiff I₂ I𝕔 ∞ (fun u : HopfS2 ↦ (↑(1-u.val 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hz
  exact hu.contMDiffOn.div₀ hd.contMDiffOn (fun _ h ↦ Complex.ofReal_ne_zero.mpr h)

theorem projectiveOneSphereHomeomorph_symm_north (u : HopfS2) (hu : 1+u.val 2 ≠ 0) :
    projectiveOneSphereHomeomorph.symm u = hopfFromAffine 1 0 (fun _ ↦ hopfNorthRatio u) := by
  let q := projectiveOneSphereHomeomorph.symm u
  have hq : projectiveToHopfSphere q = u := projectiveOneSphereHomeomorph.apply_symm_apply u
  have hN : q ∈ hopfAffineDomain 1 0 := (hopfNorthDomain_iff_height q).2 (hq ▸ hu)
  have ha := hopfNorthAffine_fromSphere q hN
  rw [hq] at ha
  exact (hopfFromAffine_affineCoordinates 1 0 q hN).symm.trans (congrArg (hopfFromAffine 1 0) ha)

theorem projectiveOneSphereHomeomorph_symm_south (u : HopfS2) (hu : 1-u.val 2 ≠ 0) :
    projectiveOneSphereHomeomorph.symm u = hopfFromAffine 1 1 (fun _ ↦ hopfSouthRatio u) := by
  let q := projectiveOneSphereHomeomorph.symm u
  have hq : projectiveToHopfSphere q = u := projectiveOneSphereHomeomorph.apply_symm_apply u
  have hS : q ∈ hopfAffineDomain 1 1 := (hopfSouthDomain_iff_height q).2 (hq ▸ hu)
  have ha := hopfSouthAffine_fromSphere q hS
  rw [hq] at ha
  exact (hopfFromAffine_affineCoordinates 1 1 q hS).symm.trans (congrArg (hopfFromAffine 1 1) ha)

private theorem inverse_coordinate_contMDiffOn (i : Fin 2) :
    ContMDiffOn I₂ Iₕ ∞
      (hopfAffineCoordinates 1 i ∘ projectiveOneSphereHomeomorph.symm)
      (projectiveOneSphereHomeomorph.symm ⁻¹' hopfAffineDomain 1 i) := by
  fin_cases i
  · have h : ContMDiffOn I₂ Iₕ ∞ (fun u : HopfS2 ↦ fun _ : Fin 1 ↦ hopfNorthRatio u)
        {u : HopfS2 | 1+u.val 2 ≠ 0} :=
      contMDiffOn_pi_space.2 (fun _ ↦ hopfNorthRatio_contMDiffOn)
    have hSub : (projectiveOneSphereHomeomorph.symm ⁻¹' hopfAffineDomain 1 0) ⊆
        {u : HopfS2 | 1+u.val 2 ≠ 0} := by
      intro u hu
      have hq : projectiveToHopfSphere (projectiveOneSphereHomeomorph.symm u) = u :=
        projectiveOneSphereHomeomorph.apply_symm_apply u
      have he := (hopfNorthDomain_iff_height _).1 hu
      rwa [hq] at he
    apply (h.mono hSub).congr
    intro u hu
    change hopfAffineCoordinates 1 0 (projectiveOneSphereHomeomorph.symm u) = _
    rw [projectiveOneSphereHomeomorph_symm_north u (hSub hu),hopfAffineCoordinates_fromAffine]
  · have h : ContMDiffOn I₂ Iₕ ∞ (fun u : HopfS2 ↦ fun _ : Fin 1 ↦ hopfSouthRatio u)
        {u : HopfS2 | 1-u.val 2 ≠ 0} :=
      contMDiffOn_pi_space.2 (fun _ ↦ hopfSouthRatio_contMDiffOn)
    have hSub : (projectiveOneSphereHomeomorph.symm ⁻¹' hopfAffineDomain 1 1) ⊆
        {u : HopfS2 | 1-u.val 2 ≠ 0} := by
      intro u hu
      have hq : projectiveToHopfSphere (projectiveOneSphereHomeomorph.symm u) = u :=
        projectiveOneSphereHomeomorph.apply_symm_apply u
      have he := (hopfSouthDomain_iff_height _).1 hu
      rwa [hq] at he
    apply (h.mono hSub).congr
    intro u hu
    change hopfAffineCoordinates 1 1 (projectiveOneSphereHomeomorph.symm u) = _
    rw [projectiveOneSphereHomeomorph_symm_south u (hSub hu),hopfAffineCoordinates_fromAffine]

/-- The exact inverse has the two ordinary stereographic coordinate
formulas on the genuine complements of the two poles. -/
theorem projectiveOneSphereHomeomorph_symm_contMDiff :
    ContMDiff I₂ Iₕ ∞ projectiveOneSphereHomeomorph.symm := by
  rw [contMDiff_iff_target]
  refine ⟨projectiveOneSphereHomeomorph.symm.continuous,?_⟩
  intro q
  rw [extChartAt_coe,extChartAt_source]
  simp only [modelWithCornersSelf_coe,Function.id_comp]
  exact inverse_coordinate_contMDiffOn (Classical.choose (hopfAffineDomains_cover 1 q))

/-- Both directions are smooth for these specific real manifold
atlases, not just a topological comparison. -/
theorem projectiveOneSphereHomeomorph_smooth_both :
    ContMDiff Iₕ I₂ ∞ projectiveOneSphereHomeomorph ∧
      ContMDiff I₂ Iₕ ∞ projectiveOneSphereHomeomorph.symm :=
  ⟨projectiveToHopfSphere_contMDiff,projectiveOneSphereHomeomorph_symm_contMDiff⟩

/-- The actual pinned Mathlib diffeomorphism on the real manifold
structures just verified. -/
def projectiveOneSphereDiffeomorph : Diffeomorph Iₕ I₂ CP₁ HopfS2 ∞ where
  toEquiv := projectiveOneSphereHomeomorph.toEquiv
  contMDiff_toFun := projectiveOneSphereHomeomorph_smooth_both.1
  contMDiff_invFun := projectiveOneSphereHomeomorph_smooth_both.2

/-- Composing the original bundle map with the explicit
diffeomorphism gives the actual quadratic S³ → S² map. -/
theorem projectiveOneSphereDiffeomorph_proj (p : S₃) :
    projectiveOneSphereDiffeomorph (hopfProjectivization 1 p) = hopfSphereQuadratic p :=
  projectiveOneSphereHomeomorph_proj p

end CannasHarness.Smooth.Ch25Hopf
