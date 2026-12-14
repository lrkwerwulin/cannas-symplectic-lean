import CannasHarness.HW03ActualNativeCotangentEulerStretch

/-! Cannas HW3(3): independent genuine scalar-ray continuity on the
original native cotangent total space, including zero, and true
smoothness of its own zero section. No fibre homogeneity of a
diffeomorphism is assumed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "P" => Phase E
local notation "D" => Fiber E

/-- All real scalars on a single genuine cotangent fiber vary
continuously in the original total-space topology; the full
coordinate ray stays in the same genuine cotangent chart. -/
theorem nativeCotangent_explicit_scalar_ray_continuous (z : CR) :
    Continuous (fun r : ℝ =>
      let p : D := z.snd
      (⟨z.proj,r • p⟩ : CR)) := by
  let a : M := z.proj
  let K := cotExtChart (E := E) a
  let p : D := z.snd
  let Q : ℝ → CR := fun r => ⟨z.proj,r • p⟩
  let y : P := K z
  let q : ℝ → P := fun r => (y.1,r • y.2)
  have hz : z.proj ∈ (chartAt E a).source := mem_chart_source E z.proj
  have he (r : ℝ) : K (Q r) = q r := by
    have hr : (Q r).proj ∈ (chartAt E a).source := hz
    have h₀ := (cotExt_apply a z).trans (cotChart_explicit a z hz)
    have h₁ := (cotExt_apply a (Q r)).trans (cotChart_explicit a (Q r) hr)
    change cotExtChart a (Q r) = ((cotExtChart a z).1,r • (cotExtChart a z).2)
    rw [h₀,h₁]
    let b : E →L[ℝ] E := mfderiv IE IE (chartAt E a).symm (chartAt E a z.proj)
    change (chartAt E a z.proj,(r • p).comp b) =
      (chartAt E a z.proj,r • p.comp b)
    refine Prod.ext rfl ?_
    ext u
    rfl
  have hs (r : ℝ) : Q r ∈ K.source := nativeEulerStretch_chart_source a (z := Q r) hz
  have ht (r : ℝ) : q r ∈ K.target := by
    rw [← he r]
    exact K.map_source (hs r)
  have hK : ContinuousOn K.symm K.target :=
    (contMDiffOn_extChartAt_symm (I := IC) (n := ∞) (zeroCot (E := E) a)).continuousOn
  have hq₂ : Continuous (fun r : ℝ => r • y.2) := continuous_id.smul continuous_const
  have hq : Continuous q := continuous_const.prodMk hq₂
  have hIdent : Q = K.symm ∘ q := by
    funext r
    exact (K.left_inv (hs r)).symm.trans (congrArg K.symm (he r))
  change Continuous Q
  rw [hIdent]
  exact hK.comp_continuous hq ht

/-- This is the actual zero cotangent section of the existing
native total space, with its original chart-induced vector bundle. -/
theorem nativeCotangent_zero_section_smooth :
    ContMDiff IE IC ∞ (zeroCot (E := E) (M := M)) :=
  Bundle.contMDiff_zeroSection ℝ (fun x : M => CotFiber (E := E) x)

#print axioms nativeCotangent_explicit_scalar_ray_continuous
#print axioms nativeCotangent_zero_section_smooth
end CannasHarness.Smooth.HW03ActualCotangentEuler
