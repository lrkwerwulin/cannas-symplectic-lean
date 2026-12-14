import CannasHarness.Chapter24ActualFirstLevelFormClosed

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelFormRaw
open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal
open Ch24ActualFirstLevelForm Ch24ActualOpenLevel Ch24NativeMomentRestriction
open Ch24NativeNormalResidualDual Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "W" => actualFirstWindowOpen ψ w μ hm
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi

/-- Literal subgroup orbit differential, literal refined input moment
derivative, literal inclusion into the same original manifold. -/
theorem literalNativeFirstLevelRadicalAndForm
    (hψ : ∀ g : G, Form.pullback (ψ.action g) w.form = w.form) :
    letI := A
    let j : L → M := fun x ↦ x.val.val
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    let β : Form K L 2 := Form.pullback j w.form
    β.IsSmooth ∧ β.IsClosed ∧
      (∀ n : N, Form.pullback (a.action n) β = β) ∧
      ∀ p : L,
        let J : K →L[ℝ] E := mfderiv IK 𝓘(ℝ,E) j p
        let B : E →L[ℝ] (C →L[ℝ] ℝ) :=
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C →L[ℝ] ℝ)
            (fun x : M ↦
              let di : C →L[ℝ] D := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)
              (μ x).comp di) (j p)
        let Z : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p) 1
        Injective J ∧ J.toLinearMap.range = B.toLinearMap.ker ∧ Surjective B ∧ Injective Z ∧
          (∀ (X : C) (v : E), B v X = Form.eval₂ w.form (j p) (J (Z X)) v) ∧
          {u : K | ∀ v : K, β p ![u,v] = 0} = range Z := by
  letI := A
  have geo := actual_firstWindowLevel_geometry ψ w μ hm N hi
  have h := actual_firstLevel_form_smooth_closed ψ w μ hm N hi
  refine ⟨h.1,h.2,actual_firstLevel_form_subgroup_invariant ψ w μ hm N hi hψ,?_⟩
  intro p
  exact ⟨(geo.2.2.2.2 p).1,(geo.2.2.2.2 p).2,
    actual_firstWindowLevel_rank ψ w μ hm N hi p,
    actual_firstLevel_generator_injective ψ w μ hm N hi p,
    actual_firstLevel_native_generator_pairing ψ w μ hm N hi p,
    actual_firstLevel_form_radical ψ w μ hm N hi p⟩

variable {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [N.Normal] [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D F)

omit hi in
theorem literalNativeFirstLevelFullGroupPreservesSameForm
    (hψ : ∀ g : G, Form.pullback (ψ.action g) w.form = w.form) :
    letI := actualFirstWindowLevelAtlas ψ w μ hm N e.smoothInclusion
    let a : SmoothAction D G K L := actualFirstLevelFullSmoothAction ψ w μ hm N e
    let β : Form K L 2 := Form.pullback (fun x : L ↦ x.val.val) w.form
    ∀ g : G, Form.pullback (a.action g) β = β :=
  actual_firstLevel_form_full_invariant ψ w μ hm N e hψ

#print axioms literalNativeFirstLevelRadicalAndForm
#print axioms literalNativeFirstLevelFullGroupPreservesSameForm
end CannasHarness.Smooth.Ch24ActualFirstLevelFormRaw

