import CannasHarness.CodexAIGCChapter29NativeHirzebruchGlobalDiskDifferentials

/-! The actual intrinsic alternating 2-tensor on the installed
quotient tangent spaces. Independence uses the checked native
regular ambient-pullback family on true same-orbit transitions. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "K[" c "]" => NativeRegularDiskChart.modelSpace c
local notation "I[" c "]" => 𝓘(ℝ,K[c])

def hirzReductionDiskTransitionDomain (n : ℕ) (c d : HirzReducedChart n) : Set K[c] :=
  c.model.disk ∩ (hirzReductionDiskExtension n c) ⁻¹' hirzReducedChartTarget n d

theorem hirzReductionDiskTransitionDomain_open (n : ℕ) (c d : HirzReducedChart n) :
    IsOpen (hirzReductionDiskTransitionDomain n c d) :=
  (hirzReductionDiskExtension_contMDiffOn n c).continuousOn.isOpen_inter_preimage
    c.model.disk_open (hirzReducedChartTarget_open n d)

def hirzReductionDiskTransitionMap (n : ℕ) (c d : HirzReducedChart n) : K[c] → K[d] :=
  hirzReductionDiskRead n d ∘ hirzReductionDiskExtension n c

theorem hirzReductionDiskTransition_contDiffOn (n : ℕ) (c d : HirzReducedChart n) :
    ContDiffOn ℝ ∞ (hirzReductionDiskTransitionMap n c d) (hirzReductionDiskTransitionDomain n c d) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (hirzReductionDiskRead_contMDiffOn n d).comp
    ((hirzReductionDiskExtension_contMDiffOn n c).mono inter_subset_left)
    (fun _ hu ↦ hu.2)

theorem hirzReductionDiskTransition_disk (n : ℕ) (c d : HirzReducedChart n) :
    MapsTo (hirzReductionDiskTransitionMap n c d) (hirzReductionDiskTransitionDomain n c d)
      d.model.disk :=
  fun _ hu ↦ hirzReductionDiskRead_mem n d _ hu.2

theorem hirzReductionDiskTransition_orbit (n : ℕ) (c d : HirzReducedChart n)
    (u : K[c]) (hu : u ∈ hirzReductionDiskTransitionDomain n c d) :
    ∃ g : HirzTorus, (hirzNativeAction n).action g (c.model.param u) =
      d.model.param (hirzReductionDiskTransitionMap n c d u) := by
  let v := hirzReductionDiskTransitionMap n c d u
  let q := hirzReductionDiskExtension n c u
  let a := hirzReductionDiskLevel n c ⟨u,hu.1⟩
  let b := hirzReductionDiskLevel n d ⟨v,hirzReductionDiskTransition_disk n c d hu⟩
  have hc : q = hirzClass n a := hirzReductionDiskExtension_eq n c u hu.1
  have hd : hirzReductionDiskExtension n d v = hirzClass n b :=
    hirzReductionDiskExtension_eq n d v (hirzReductionDiskTransition_disk n c d hu)
  have h := hirzReductionExtension_read n d q hu.2
  have hrel : hirzOrbitRel n b a := Quotient.exact (hd.symm.trans (h.trans hc))
  exact (hirzOrbitRel_iff n b a).mp hrel

theorem hirzReductionDiskTransition_deriv (n : ℕ) (c d : HirzReducedChart n)
    (u : K[c]) (hu : u ∈ hirzReductionDiskTransitionDomain n c d) :
    mfderiv I[c] I[d] (hirzReductionDiskTransitionMap n c d) u =
      (hirzReductionReadDiff n d (hirzReductionDiskExtension n c u)).comp
        (hirzReductionExtDiff n c u) := by
  have hf := ((hirzReductionDiskExtension_contMDiffOn n c u hu.1).contMDiffAt
    (c.model.disk_open.mem_nhds hu.1)).mdifferentiableAt (by simp)
  have hg := ((hirzReductionDiskRead_contMDiffOn n d _ hu.2).contMDiffAt
    ((hirzReducedChartTarget_open n d).mem_nhds hu.2)).mdifferentiableAt (by simp)
  exact mfderiv_comp u hg hf

def hirzReducedCoefficients (n : ℕ) (c : HirzReducedChart n) :
    K[c] → K[c] [⋀^Fin 2]→L[ℝ] ℝ :=
  c.extendTwoCoefficients ((hirzNativeReducedFamily n).coefficients c)

theorem hirzReducedCoefficients_compatible (n : ℕ) (c d : HirzReducedChart n)
    (u : K[c]) (hu : u ∈ hirzReductionDiskTransitionDomain n c d) :
    (hirzReducedCoefficients n d (hirzReductionDiskTransitionMap n c d u)).compContinuousLinearMap
      ((hirzReductionReadDiff n d (hirzReductionDiskExtension n c u)).comp
        (hirzReductionExtDiff n c u)) = hirzReducedCoefficients n c u := by
  have h := (hirzNativeReducedFamily n).compatible c d (hirzReductionDiskTransitionMap n c d)
    (hirzReductionDiskTransitionDomain n c d) (hirzReductionDiskTransitionDomain_open n c d)
    inter_subset_left (hirzReductionDiskTransition_contDiffOn n c d)
    (hirzReductionDiskTransition_disk n c d) (hirzReductionDiskTransition_orbit n c d) u hu
  change (hirzReducedCoefficients n d (hirzReductionDiskTransitionMap n c d u)).compContinuousLinearMap
    (mfderiv I[c] I[d] (hirzReductionDiskTransitionMap n c d) u) = _ at h
  rw [hirzReductionDiskTransition_deriv n c d u hu] at h
  exact h

def hirzLocalIntrinsicForm (n : ℕ) (c : HirzReducedChart n) (q : HirzQuotient n) :
    TangentSpace Iₚ q [⋀^Fin 2]→L[ℝ] ℝ :=
  (hirzReducedCoefficients n c (hirzReductionDiskRead n c q)).compContinuousLinearMap
    (hirzReductionReadDiff n c q)

/-- The actual intrinsic tensors from any two overlapping
reduction disks agree, not just their evaluation on a family of
chosen classes. -/
theorem hirzLocalIntrinsicForm_agree (n : ℕ) (c d : HirzReducedChart n)
    (q : HirzQuotient n) (hc : q ∈ hirzReducedChartTarget n c)
    (hd : q ∈ hirzReducedChartTarget n d) :
    hirzLocalIntrinsicForm n c q = hirzLocalIntrinsicForm n d q := by
  let u := hirzReductionDiskRead n c q
  have hExt : hirzReductionDiskExtension n c u = q := hirzReductionExtension_read n c q hc
  have hu : u ∈ hirzReductionDiskTransitionDomain n c d := by
    refine ⟨hirzReductionDiskRead_mem n c q hc,?_⟩
    change hirzReductionDiskExtension n c u ∈ hirzReducedChartTarget n d
    rwa [hExt]
  let D := hirzReductionReadDiff n c q
  let F := hirzReductionExtDiff n c u
  let L := hirzReductionReadDiff n d q
  let A := hirzReducedCoefficients n c u
  let B := hirzReducedCoefficients n d (hirzReductionDiskRead n d q)
  have h := hirzReducedCoefficients_compatible n c d u hu
  change (hirzReducedCoefficients n d (hirzReductionDiskRead n d (hirzReductionDiskExtension n c u))).compContinuousLinearMap
    ((hirzReductionReadDiff n d (hirzReductionDiskExtension n c u)).comp F) = A at h
  rw [hExt] at h
  have h' : B.compContinuousLinearMap (L.comp F) = A := h
  have hInv : F.comp D = ContinuousLinearMap.id ℝ HirzPivotParams :=
    hirzReductionDerivative_right n c q hc
  change A.compContinuousLinearMap D = B.compContinuousLinearMap L
  calc
    _ = (B.compContinuousLinearMap (L.comp F)).compContinuousLinearMap D :=
      congrArg (fun v : K[c] [⋀^Fin 2]→L[ℝ] ℝ ↦ v.compContinuousLinearMap D) h'.symm
    _ = B.compContinuousLinearMap (L.comp (F.comp D)) := by ext w; rfl
    _ = _ := by rw [hInv]; ext w; rfl

theorem hirzReductionCover_point (n : ℕ) (q : HirzQuotient n) :
    ∃ c : HirzReducedChart n, q ∈ hirzReducedChartTarget n c := by
  have h : q ∈ ⋃ c : HirzReducedChart n, hirzReducedChartTarget n c := by
    rw [hirzReducedChartTargets_cover]
    exact mem_univ _
  exact mem_iUnion.mp h

/-- The genuine field of alternating tensors on the tangent
spaces of the globally installed smooth Hirzebruch quotient. -/
def hirzIntrinsicReducedForm (n : ℕ) : Form HirzPivotParams (HirzQuotient n) 2 :=
  fun q ↦ hirzLocalIntrinsicForm n (Classical.choose (hirzReductionCover_point n q)) q

theorem hirzIntrinsicReducedForm_eq_local (n : ℕ) (c : HirzReducedChart n)
    (q : HirzQuotient n) (hq : q ∈ hirzReducedChartTarget n c) :
    hirzIntrinsicReducedForm n q = hirzLocalIntrinsicForm n c q :=
  hirzLocalIntrinsicForm_agree n _ c q (Classical.choose_spec (hirzReductionCover_point n q)) hq

/-- Exact pullback to every true reduction disk: this is the
previously verified reduced coefficient object itself. -/
theorem hirzIntrinsicReducedForm_pullback_disk (n : ℕ) (c : HirzReducedChart n)
    (u : K[c]) (hu : u ∈ c.model.disk) :
    Form.pullback (E := K[c]) (hirzReductionDiskExtension n c) (hirzIntrinsicReducedForm n) u =
      hirzReducedCoefficients n c u := by
  let q := hirzReductionDiskExtension n c u
  let D := hirzReductionReadDiff n c q
  let F := hirzReductionExtDiff n c u
  change (hirzIntrinsicReducedForm n q).compContinuousLinearMap F = _
  rw [hirzIntrinsicReducedForm_eq_local n c q (hirzReductionDiskExtension_mem n c u hu)]
  change ((hirzReducedCoefficients n c (hirzReductionDiskRead n c q)).compContinuousLinearMap D).compContinuousLinearMap F = _
  rw [hirzReductionRead_extension n c u hu]
  have h : D.comp F = ContinuousLinearMap.id ℝ K[c] := hirzReductionDerivative_left n c u hu
  calc
    _ = (hirzReducedCoefficients n c u).compContinuousLinearMap (D.comp F) := by ext w; rfl
    _ = _ := by rw [h]; ext w; rfl

end CannasHarness.Delzant.Ch29Hirzebruch
