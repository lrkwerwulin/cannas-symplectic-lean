import CannasHarness.CodexAIGCChapter29NativeHirzebruchGlobalDiskRead

/-! Actual differentials of the two smooth local inverse maps
between the installed manifold and each original reduction disk. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "K[" c "]" => NativeRegularDiskChart.modelSpace c
local notation "I[" c "]" => 𝓘(ℝ,K[c])

def hirzReductionReadDiff (n : ℕ) (c : HirzReducedChart n) (q : HirzQuotient n) :
    HirzPivotParams →L[ℝ] K[c] :=
  mfderiv Iₚ I[c] (hirzReductionDiskRead n c) q

def hirzReductionExtDiff (n : ℕ) (c : HirzReducedChart n) (u : K[c]) :
    K[c] →L[ℝ] HirzPivotParams :=
  mfderiv I[c] Iₚ (hirzReductionDiskExtension n c) u

theorem hirzReductionDerivative_right (n : ℕ) (c : HirzReducedChart n) (q : HirzQuotient n)
    (hq : q ∈ hirzReducedChartTarget n c) :
    (hirzReductionExtDiff n c (hirzReductionDiskRead n c q)).comp (hirzReductionReadDiff n c q) =
      ContinuousLinearMap.id ℝ HirzPivotParams := by
  let f := hirzReductionDiskRead n c
  let g := hirzReductionDiskExtension n c
  have hf : MDifferentiableAt Iₚ I[c] f q :=
    ((hirzReductionDiskRead_contMDiffOn n c q hq).contMDiffAt
      ((hirzReducedChartTarget_open n c).mem_nhds hq)).mdifferentiableAt (by simp)
  have hq' : f q ∈ c.model.disk := hirzReductionDiskRead_mem n c q hq
  have hg : MDifferentiableAt I[c] Iₚ g (f q) :=
    ((hirzReductionDiskExtension_contMDiffOn n c _ hq').contMDiffAt
      (c.model.disk_open.mem_nhds hq')).mdifferentiableAt (by simp)
  have he : g ∘ f =ᶠ[𝓝 q] id := by
    filter_upwards [(hirzReducedChartTarget_open n c).mem_nhds hq] with x hx
    exact hirzReductionExtension_read n c x hx
  have hm := he.mfderiv_eq (I := Iₚ) (I' := Iₚ)
  rw [mfderiv_comp q hg hf,mfderiv_id] at hm
  exact hm

theorem hirzReductionDerivative_left (n : ℕ) (c : HirzReducedChart n) (u : K[c])
    (hu : u ∈ c.model.disk) :
    (hirzReductionReadDiff n c (hirzReductionDiskExtension n c u)).comp (hirzReductionExtDiff n c u) =
      ContinuousLinearMap.id ℝ K[c] := by
  let f := hirzReductionDiskExtension n c
  let g := hirzReductionDiskRead n c
  have hf : MDifferentiableAt I[c] Iₚ f u :=
    ((hirzReductionDiskExtension_contMDiffOn n c _ hu).contMDiffAt
      (c.model.disk_open.mem_nhds hu)).mdifferentiableAt (by simp)
  have hu' : f u ∈ hirzReducedChartTarget n c := hirzReductionDiskExtension_mem n c u hu
  have hg : MDifferentiableAt Iₚ I[c] g (f u) :=
    ((hirzReductionDiskRead_contMDiffOn n c _ hu').contMDiffAt
      ((hirzReducedChartTarget_open n c).mem_nhds hu')).mdifferentiableAt (by simp)
  have he : g ∘ f =ᶠ[𝓝 u] id := by
    filter_upwards [c.model.disk_open.mem_nhds hu] with x hx
    exact hirzReductionRead_extension n c x hx
  have hm := he.mfderiv_eq (I := I[c]) (I' := I[c])
  rw [mfderiv_comp u hg hf,mfderiv_id] at hm
  exact hm

end CannasHarness.Delzant.Ch29Hirzebruch
