import CannasHarness.CodexAIGCChapter29NativeHirzebruchPivotTransitions
import CannasHarness.CodexAIGCChapter29NativeHirzebruchSmoothClassRead

/-! The genuine affine inverse bundle maps are smooth into each
actual reduction disk on their overlaps. Combined with the
forward read this compares the exact old two chart families. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

open scoped Manifold ContDiff Topology
open Set TopologicalSpace Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice
open CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

def hirzPivotDiskOverlap (n : ℕ) (c : HirzReducedChart n) (i j : Fin 2) :
    Opens HirzPivotParams :=
  hirzFamilyOnDisk n c (hirzPivotLevel n i j)
    ((hirzPivotLevel_contMDiff n i j).continuous.subtype_mk _)

def hirzPivotDiskRead (n : ℕ) (c : HirzReducedChart n) (i j : Fin 2) :
    hirzPivotDiskOverlap n c i j → c.modelSpace :=
  hirzFamilyDiskRead n c (hirzPivotLevel n i j)
    ((hirzPivotLevel_contMDiff n i j).continuous.subtype_mk _)

theorem hirzPivotDiskRead_contMDiff (n : ℕ) (c : HirzReducedChart n) (i j : Fin 2) :
    ContMDiff 𝓘(ℝ,HirzPivotParams) 𝓘(ℝ,c.modelSpace) ∞ (hirzPivotDiskRead n c i j) :=
  hirzFamilyDiskRead_contMDiff n c (hirzPivotLevel n i j) (hirzPivotLevel_contMDiff n i j)

/-- The smooth read is exactly the old inverse bundle chart looked
at in the old reduction disk, on the true overlap. -/
theorem hirzPivotDiskRead_exact (n : ℕ) (c : HirzReducedChart n) (i j : Fin 2)
    (u : hirzPivotDiskOverlap n c i j) :
    let y := hirzBundleBack n i (hirzPivotBase i u.val.1,hopfFromAffine 1 j u.val.2)
    let q : hirzReducedChartTarget n c := ⟨y.val,by
      rw [← hirzPivotLevel_class n i j u.val]
      exact u.property⟩
    hirzPivotDiskRead n c i j u = ((hirzReducedDiskHomeomorph n c).symm q).val := by
  dsimp only
  have he : (⟨hirzClass n (hirzPivotLevel n i j u.val),u.property⟩ : hirzReducedChartTarget n c) =
    ⟨(hirzBundleBack n i (hirzPivotBase i u.val.1,hopfFromAffine 1 j u.val.2)).val,by
      rw [← hirzPivotLevel_class n i j u.val]; exact u.property⟩ :=
    Subtype.ext (hirzPivotLevel_class n i j u.val)
  unfold hirzPivotDiskRead hirzFamilyDiskRead
  rw [he]

end CannasHarness.Delzant.Ch29Hirzebruch
