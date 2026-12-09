import CannasHarness.CodexAIGCChapter29NativeHirzebruchSmoothPivotLift

/-! The actual transitions between the previously verified CP¹
bundle trivializations are smooth in each genuine affine pivot
covering their domain. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

open scoped Manifold ContDiff Topology
open Set TopologicalSpace
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
local notation "CP₁" => HopfProjective 1
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)

def hirzPivotClass (n : ℕ) (i j : Fin 2) (u : HirzPivotParams) : HirzQuotient n :=
  hirzClass n (hirzPivotLevel n i j u)

theorem hirzPivotClass_continuous (n : ℕ) (i j : Fin 2) :
    Continuous (hirzPivotClass n i j) :=
  (continuous_quot_mk : Continuous (hirzClass n)).comp
    ((hirzPivotLevel_contMDiff n i j).continuous.subtype_mk _)

def hirzPivotBundleOverlap (n : ℕ) (i j k : Fin 2) : Opens HirzPivotParams :=
  ⟨(hirzPivotClass n i j) ⁻¹' hirzBundleOpen n k,
    (hirzBundleOpen_isOpen n k).preimage (hirzPivotClass_continuous n i j)⟩

def hirzPivotBundleTransition (n : ℕ) (i j k : Fin 2)
    (u : hirzPivotBundleOverlap n i j k) : CP₁ × CP₁ :=
  let q : hirzBundleOpen n k := ⟨hirzPivotClass n i j u.val,u.property⟩
  ((hirzBundleTrivialization n k q).1.val,(hirzBundleTrivialization n k q).2)

theorem hirzPivotBundleTransition_contMDiff (n : ℕ) (i j k : Fin 2) :
    ContMDiff Iₚ ((Iₕ).prod Iₕ) ∞ (hirzPivotBundleTransition n i j k) := by
  let Q : hirzPivotBundleOverlap n i j k → hirzRawOpen n k :=
    fun u ↦ ⟨hirzPivotLevel n i j u.val,u.property⟩
  have h := hirzBundleAbsoluteRead_contMDiff n k Q
    ((hirzPivotLevel_contMDiff n i j).comp contMDiff_subtype_val)
  have he : hirzPivotBundleTransition n i j k = hirzBundleAbsoluteRead n k ∘ Q := by
    funext u
    change ((hirzBundleForward n k (hirzOpenClass n k (Q u))).1.val,
      (hirzBundleForward n k (hirzOpenClass n k (Q u))).2) = _
    rw [hirzBundleForward_class]
    rfl
  rw [he]
  exact h

/-- The smooth map just proved is exactly the old trivialization
transition read after its old inverse, rather than an alternate map. -/
theorem hirzPivotBundleTransition_exact (n : ℕ) (i j k : Fin 2)
    (u : hirzPivotBundleOverlap n i j k) :
    let y := hirzBundleBack n i (hirzPivotBase i u.val.1,hopfFromAffine 1 j u.val.2)
    let v : hirzBundleOpen n k := ⟨y.val,by
      rw [← hirzPivotLevel_class n i j u.val]
      exact u.property⟩
    hirzPivotBundleTransition n i j k u =
      ((hirzBundleTrivialization n k v).1.val,(hirzBundleTrivialization n k v).2) := by
  dsimp only
  have h : (⟨hirzPivotClass n i j u.val,u.property⟩ : hirzBundleOpen n k) =
      ⟨(hirzBundleBack n i (hirzPivotBase i u.val.1,hopfFromAffine 1 j u.val.2)).val,
        by rw [← hirzPivotLevel_class n i j u.val]; exact u.property⟩ :=
    Subtype.ext (hirzPivotLevel_class n i j u.val)
  unfold hirzPivotBundleTransition
  rw [h]

end CannasHarness.Delzant.Ch29Hirzebruch
