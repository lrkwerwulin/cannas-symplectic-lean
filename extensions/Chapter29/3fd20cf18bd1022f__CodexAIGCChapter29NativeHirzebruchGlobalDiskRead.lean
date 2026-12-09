import CannasHarness.CodexAIGCChapter29NativeHirzebruchGlobalProjection

/-! Exact alignment of the installed manifold with the original
native reduction disks, in both smooth directions and on the
original quotient classes. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology TopologicalSpace
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "K[" c "]" => NativeRegularDiskChart.modelSpace c

def hirzReductionDiskRead (n : ℕ) (c : HirzReducedChart n) (q : HirzQuotient n) : K[c] := by
  classical
  exact if h : q ∈ hirzReducedChartTarget n c then
    ((hirzReducedDiskHomeomorph n c).symm ⟨q,h⟩).val else 0

theorem hirzReductionDiskRead_eq (n : ℕ) (c : HirzReducedChart n) (q : HirzQuotient n)
    (h : q ∈ hirzReducedChartTarget n c) :
    hirzReductionDiskRead n c q = ((hirzReducedDiskHomeomorph n c).symm ⟨q,h⟩).val := by
  simp only [hirzReductionDiskRead,dif_pos h]

theorem hirzReductionDiskRead_mem (n : ℕ) (c : HirzReducedChart n) (q : HirzQuotient n)
    (h : q ∈ hirzReducedChartTarget n c) :
    hirzReductionDiskRead n c q ∈ c.model.disk := by
  rw [hirzReductionDiskRead_eq n c q h]
  exact ((hirzReducedDiskHomeomorph n c).symm ⟨q,h⟩).property

theorem hirzReductionDiskRead_contMDiffOn (n : ℕ) (c : HirzReducedChart n) :
    ContMDiffOn Iₚ 𝓘(ℝ,K[c]) ∞ (hirzReductionDiskRead n c) (hirzReducedChartTarget n c) := by
  intro q hq
  obtain ⟨⟨i,j⟩,hj⟩ := hirzPivotCharts_cover n q
  let e := hirzPivotChart n i j
  let u := e q
  have hU : hirzPivotClass n i j u = q := by
    have h := e.left_inv hj
    change (hirzPivotChart n i j).symm u = _ at h
    rw [hirzPivotChart_symm] at h
    exact h
  have hu : u ∈ hirzPivotDiskOverlap n c i j := by
    change hirzPivotClass n i j u ∈ hirzReducedChartTarget n c
    rwa [hU]
  have hR : (fun v : hirzPivotDiskOverlap n c i j ↦ hirzReductionDiskRead n c
      (hirzPivotClass n i j v.val)) = hirzPivotDiskRead n c i j := by
    funext v
    change hirzReductionDiskRead n c (hirzPivotClass n i j v.val) =
      ((hirzReducedDiskHomeomorph n c).symm ⟨hirzPivotClass n i j v.val,v.property⟩).val
    exact hirzReductionDiskRead_eq n c _ v.property
  have hsub := hirzPivotDiskRead_contMDiff n c i j
  rw [← hR] at hsub
  have hf := (contMDiffAt_subtype_iff (U := hirzPivotDiskOverlap n c i j)
    (f := hirzReductionDiskRead n c ∘ hirzPivotClass n i j) (x := ⟨u,hu⟩)).mp (hsub ⟨u,hu⟩)
  have he : ContMDiffAt Iₚ Iₚ ∞ e q :=
    (hirzPivotChart_contMDiffOn n i j _ hj).contMDiffAt (e.open_source.mem_nhds hj)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hf.comp q he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hj] with w hw
  change hirzReductionDiskRead n c w = hirzReductionDiskRead n c (hirzPivotClass n i j (e w))
  have hh := e.left_inv hw
  change (hirzPivotChart n i j).symm (e w) = _ at hh
  rw [hirzPivotChart_symm] at hh
  rw [hh]

def hirzReductionDiskExtension (n : ℕ) (c : HirzReducedChart n) (u : K[c]) : HirzQuotient n := by
  classical
  exact if h : u ∈ c.model.disk then hirzReductionDiskClass n c ⟨u,h⟩
    else hirzReductionDiskClass n c ⟨0,c.model.zero_in⟩

theorem hirzReductionDiskExtension_eq (n : ℕ) (c : HirzReducedChart n)
    (u : K[c]) (h : u ∈ c.model.disk) :
    hirzReductionDiskExtension n c u = hirzReductionDiskClass n c ⟨u,h⟩ := by
  simp only [hirzReductionDiskExtension,dif_pos h]

theorem hirzReductionDiskExtension_mem (n : ℕ) (c : HirzReducedChart n)
    (u : K[c]) (h : u ∈ c.model.disk) :
    hirzReductionDiskExtension n c u ∈ hirzReducedChartTarget n c := by
  rw [hirzReductionDiskExtension_eq n c u h,← hirzReducedDiskHomeomorph_exact n c ⟨u,h⟩]
  exact (hirzReducedDiskHomeomorph n c ⟨u,h⟩).property

theorem hirzReductionDiskExtension_contMDiffOn (n : ℕ) (c : HirzReducedChart n) :
    ContMDiffOn 𝓘(ℝ,K[c]) Iₚ ∞ (hirzReductionDiskExtension n c) c.model.disk := by
  have he : (fun u : hirzNativeDiskOpen n c ↦ hirzReductionDiskExtension n c u.val) =
      hirzReductionDiskClass n c := funext (fun u ↦ hirzReductionDiskExtension_eq n c u.val u.property)
  have h := hirzReductionDiskClass_contMDiff n c
  rw [← he] at h
  intro u hu
  exact ((contMDiffAt_subtype_iff (U := hirzNativeDiskOpen n c) (x := ⟨u,hu⟩)).mp
    (h ⟨u,hu⟩)).contMDiffWithinAt

theorem hirzReductionRead_extension (n : ℕ) (c : HirzReducedChart n) (u : K[c])
    (hu : u ∈ c.model.disk) :
    hirzReductionDiskRead n c (hirzReductionDiskExtension n c u) = u := by
  have h := hirzReductionDiskExtension_mem n c u hu
  rw [hirzReductionDiskRead_eq n c _ h]
  have he : (⟨hirzReductionDiskExtension n c u,h⟩ : hirzReducedChartTarget n c) =
      hirzReducedDiskHomeomorph n c ⟨u,hu⟩ := Subtype.ext
        ((hirzReductionDiskExtension_eq n c u hu).trans
          (hirzReducedDiskHomeomorph_exact n c ⟨u,hu⟩).symm)
  rw [he,Homeomorph.symm_apply_apply]

theorem hirzReductionExtension_read (n : ℕ) (c : HirzReducedChart n) (q : HirzQuotient n)
    (hq : q ∈ hirzReducedChartTarget n c) :
    hirzReductionDiskExtension n c (hirzReductionDiskRead n c q) = q := by
  let u : hirzNativeDiskOpen n c := (hirzReducedDiskHomeomorph n c).symm ⟨q,hq⟩
  have he : hirzReductionDiskRead n c q = u.val := hirzReductionDiskRead_eq n c q hq
  rw [he]
  have h := hirzReductionDiskExtension_eq n c u.val u.property
  exact h.trans ((hirzReducedDiskHomeomorph_exact n c u).symm.trans
    (congrArg Subtype.val ((hirzReducedDiskHomeomorph n c).apply_symm_apply _)))

end CannasHarness.Delzant.Ch29Hirzebruch
