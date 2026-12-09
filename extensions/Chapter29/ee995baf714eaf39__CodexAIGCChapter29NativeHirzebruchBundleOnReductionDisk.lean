import CannasHarness.CodexAIGCChapter29NativeHirzebruchSmoothBundleReading
import CannasHarness.CodexAIGCChapter29NativeHirzebruchFreeDisks

/-! The explicit CP¹-bundle coordinates are smooth when read in
each actual regular reduction disk chart of the literal orbit
quotient. These are the known topological trivializations. -/

set_option autoImplicit false
set_option maxHeartbeats 775000
noncomputable section

open scoped Manifold ContDiff Topology
open Set TopologicalSpace Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf
open CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
local notation "CP₁" => HopfProjective 1
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)

def hirzNativeDiskOpen (n : ℕ) (c : HirzReducedChart n) : Opens c.modelSpace :=
  ⟨c.model.disk,c.model.disk_open⟩

def hirzReductionDiskLevel (n : ℕ) (c : HirzReducedChart n) (u : hirzNativeDiskOpen n c) :
    HirzLevel n :=
  (hirzLevelNativeHomeomorph n).symm (c.model.toLevel c.base.property u)

theorem hirzReductionDiskParam_contMDiff (n : ℕ) (c : HirzReducedChart n) :
    ContMDiff 𝓘(ℝ,c.modelSpace) 𝓘(ℝ,HirzAmbient) ∞
      (fun u : hirzNativeDiskOpen n c ↦ (hirzReductionDiskLevel n c u).val) := by
  intro u
  have h := (c.model.smooth_param u.val u.property).contMDiffAt
    (c.model.disk_open.mem_nhds u.property)
  exact (contMDiffAt_subtype_iff (U := hirzNativeDiskOpen n c) (x := u)).mpr h

def hirzReductionDiskClass (n : ℕ) (c : HirzReducedChart n) (u : hirzNativeDiskOpen n c) :
    HirzQuotient n :=
  hirzClass n (hirzReductionDiskLevel n c u)

theorem hirzReductionDiskClass_continuous (n : ℕ) (c : HirzReducedChart n) :
    Continuous (hirzReductionDiskClass n c) := by
  have h : Continuous (hirzReductionDiskLevel n c) :=
    (hirzReductionDiskParam_contMDiff n c).continuous.subtype_mk _
  exact (continuous_quot_mk : Continuous (hirzClass n)).comp h

theorem hirzReducedDiskHomeomorph_exact (n : ℕ) (c : HirzReducedChart n)
    (u : hirzNativeDiskOpen n c) :
    (hirzReducedDiskHomeomorph n c u).val = hirzReductionDiskClass n c u := by
  have h : (hirzChartModelQuotientHomeomorph n c).symm u = c.model.modelClass u := rfl
  change (hirzReducedChartHomeomorph n c ((hirzChartModelQuotientHomeomorph n c).symm u)).val = _
  rw [h]
  exact hirzReducedChartHomeomorph_class n c u

def hirzBundleDiskOverlap (n : ℕ) (c : HirzReducedChart n) (i : Fin 2) :
    Opens (hirzNativeDiskOpen n c) :=
  ⟨(hirzReductionDiskClass n c) ⁻¹' hirzBundleOpen n i,
    (hirzBundleOpen_isOpen n i).preimage (hirzReductionDiskClass_continuous n c)⟩

def hirzBundleDiskRaw (n : ℕ) (c : HirzReducedChart n) (i : Fin 2)
    (u : hirzBundleDiskOverlap n c i) : hirzRawOpen n i :=
  ⟨hirzReductionDiskLevel n c u.val,u.property⟩

def hirzBundleReadingOnReductionDisk (n : ℕ) (c : HirzReducedChart n) (i : Fin 2)
    (u : hirzBundleDiskOverlap n c i) : CP₁ × CP₁ :=
  let z : hirzBundleOpen n i := ⟨hirzReductionDiskClass n c u.val,u.property⟩
  ((hirzBundleTrivialization n i z).1.val,(hirzBundleTrivialization n i z).2)

theorem hirzBundleReadingOnReductionDisk_eq_raw (n : ℕ) (c : HirzReducedChart n) (i : Fin 2)
    (u : hirzBundleDiskOverlap n c i) :
    hirzBundleReadingOnReductionDisk n c i u =
      hirzBundleAbsoluteRead n i (hirzBundleDiskRaw n c i u) := by
  let w := hirzBundleDiskRaw n c i u
  change ((hirzBundleForward n i (hirzOpenClass n i w)).1.val,
      (hirzBundleForward n i (hirzOpenClass n i w)).2) = _
  rw [hirzBundleForward_class]
  rfl

/-- The previously verified actual topological bundle chart is
smooth on every genuine overlap with each reduction smooth disk. -/
theorem hirzBundleReadingOnReductionDisk_contMDiff
    (n : ℕ) (c : HirzReducedChart n) (i : Fin 2) :
    ContMDiff 𝓘(ℝ,c.modelSpace) ((Iₕ).prod Iₕ) ∞
      (hirzBundleReadingOnReductionDisk n c i) := by
  have h := hirzBundleAbsoluteRead_contMDiff n i (hirzBundleDiskRaw n c i)
    ((hirzReductionDiskParam_contMDiff n c).comp contMDiff_subtype_val)
  have he := funext (hirzBundleReadingOnReductionDisk_eq_raw n c i)
  rw [he]
  exact h

end CannasHarness.Delzant.Ch29Hirzebruch
