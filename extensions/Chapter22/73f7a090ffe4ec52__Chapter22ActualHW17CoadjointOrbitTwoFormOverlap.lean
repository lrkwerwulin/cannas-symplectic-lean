import CannasHarness.Chapter22ActualHW17CoadjointOrbitChartTwoForm

/-! Transformation of the genuine KKS coordinate forms on an actual
overlap. The common source is the single intrinsic native tensor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology CannasHarness.Smooth.Ch22HW17.NativeGroup
open Function Filter Set ChartedSpace IsManifold
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" η "]" => NativeCoadjointOrbit (G := G) I η
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)
local notation "J[" η "]" => 𝓘(ℝ,R[η])

/-- Exact two-form pullback between any two actual overlapping translated
charts of the original coadjoint orbit. -/
theorem nativeOrbitChartKksTwoForm_overlap (ξ : D) (g h : G) {r : R[ξ]}
    (hr : r ∈ ((nativeTranslatedOrbitChart I ξ g).symm.trans
      (nativeTranslatedOrbitChart I ξ h)).source) (u v : R[ξ]) :
    let τ : R[ξ] → R[ξ] := (nativeTranslatedOrbitChart I ξ h) ∘ (nativeTranslatedOrbitChart I ξ g).symm
    nativeOrbitChartKksTwoForm I ξ g r ![u,v] =
      nativeOrbitChartKksTwoForm I ξ h (τ r) ![fderiv ℝ τ r u,fderiv ℝ τ r v] := by
  let A := nativeTranslatedOrbitChart I ξ g
  let B := nativeTranslatedOrbitChart I ξ h
  let τ : R[ξ] → R[ξ] := B ∘ A.symm
  let q := A.symm r
  let U := nativeOrbitChartTangentPullback I ξ g r
  let V := nativeOrbitChartTangentPullback I ξ h (τ r)
  have hA : A ∈ maximalAtlas J[ξ] ∞ Q[ξ] := subset_maximalAtlas ⟨g,rfl⟩
  have hB : B ∈ maximalAtlas J[ξ] ∞ Q[ξ] := subset_maximalAtlas ⟨h,rfl⟩
  have hrA : r ∈ A.target := hr.1
  have hrB : q ∈ B.source := hr.2
  have hτr : τ r ∈ B.target := B.map_source hrB
  have hAs : MDifferentiableAt J[ξ] J[ξ] A.symm r :=
    (contMDiffAt_symm_of_mem_maximalAtlas hA hrA).mdifferentiableAt (by simp)
  have hBf : MDifferentiableAt J[ξ] J[ξ] B q :=
    (contMDiffAt_of_mem_maximalAtlas hB hrB).mdifferentiableAt (by simp)
  have hBs : MDifferentiableAt J[ξ] J[ξ] B.symm (τ r) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hB hτr).mdifferentiableAt (by simp)
  have hτ : MDifferentiableAt J[ξ] J[ξ] τ r := hBf.comp r hAs
  have he : B.symm ∘ τ =ᶠ[𝓝 r] (A.symm : R[ξ] → Q[ξ]) := by
    filter_upwards [((A.symm.trans B).open_source.mem_nhds hr)] with t ht
    exact B.left_inv ht.2
  have hm := mfderiv_comp r hBs hτ
  rw [he.mfderiv_eq,mfderiv_eq_fderiv] at hm
  have hUV : U = V.comp (fderiv ℝ τ r) := hm
  have hu : U u = V (fderiv ℝ τ r u) := congrArg (fun L : R[ξ] →L[ℝ] R[ξ] => L u) hUV
  have hv : U v = V (fderiv ℝ τ r v) := congrArg (fun L : R[ξ] →L[ℝ] R[ξ] => L v) hUV
  have hq : B.symm (τ r) = q := B.left_inv hrB
  change nativeOrbitChartKksTwoForm I ξ g r ![u,v] =
    nativeOrbitChartKksTwoForm I ξ h (τ r) ![fderiv ℝ τ r u,fderiv ℝ τ r v]
  rw [nativeOrbitChartKksTwoForm_literal,nativeOrbitChartKksTwoForm_literal]
  change actualNativeOrbitPointKksForm I ξ q (U u) (U v) =
    actualNativeOrbitPointKksForm I ξ (B.symm (τ r)) (V (fderiv ℝ τ r u)) (V (fderiv ℝ τ r v))
  rw [hq,hu,hv]

#print axioms nativeOrbitChartKksTwoForm_overlap
end CannasHarness.Smooth.Ch22HW17.NativeGroup
