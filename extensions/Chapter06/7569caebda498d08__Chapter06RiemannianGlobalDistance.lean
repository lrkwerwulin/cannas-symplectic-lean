import CannasHarness.Chapter06RiemannianPiecewisePathAssembly

/-! Global symmetry and triangle inequality of the true intrinsic
piecewise-C¹ extended distance. Empty competitor sets cause no gap. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IE ∞ M] in
abbrev UnitCandidatePath (x y : M) :=
  {γ : ℝ → M // OriginalPiecewiseC1 (E := E) γ 0 1 ∧ γ 0 = x ∧ γ 1 = y}

theorem originalPiecewiseEDist_eq_iInf (G : SmoothRiemannianMetric E M) (x y : M) :
    originalPiecewiseEDist G x y =
      ⨅ γ : UnitCandidatePath (E := E) x y, intrinsicELength G γ.val 0 1 := by
  apply le_antisymm
  · apply le_iInf
    intro γ
    exact sInf_le ⟨γ.val,γ.prop.1,γ.prop.2.1,γ.prop.2.2,rfl⟩
  · apply le_sInf
    rintro _ ⟨γ,hγ,h0,h1,rfl⟩
    exact iInf_le (fun a : UnitCandidatePath (E := E) x y => intrinsicELength G a.val 0 1)
      ⟨γ,hγ,h0,h1⟩

@[simp] theorem originalPiecewiseEDist_self (G : SmoothRiemannianMetric E M) (x : M) :
    originalPiecewiseEDist G x x = 0 := by
  let γ : ℝ → M := fun _ => x
  have hC : ContMDiffOn IR IE 1 γ (Icc (0:ℝ) 1) := contMDiffOn_const
  have hL : intrinsicELength G γ 0 1 = 0 := by
    have hv (t : ℝ) : intrinsicSpeed G γ t = 0 := by
      unfold intrinsicSpeed γ
      simp [mfderiv_const]
    simp only [intrinsicELength,hv,ENNReal.ofReal_zero,lintegral_zero]
  exact bot_unique (sInf_le ⟨γ,OriginalPiecewiseC1.segment zero_le_one hC,rfl,rfl,hL.symm⟩)

theorem originalPiecewiseEDist_reverse_le (G : SmoothRiemannianMetric E M) (x y : M) :
    originalPiecewiseEDist G y x ≤ originalPiecewiseEDist G x y := by
  apply le_sInf
  rintro _ ⟨γ,hγ,h0,h1,rfl⟩
  have hC := piecewiseC1_reverseUnitPath hγ
  let η := γ ∘ affineTime (-1) 1
  have he0 : η 0 = y := by simpa only [η,Function.comp_apply,affineTime, mul_zero,zero_add] using h1
  have he1 : η 1 = x := by simpa [η,affineTime] using h0
  have hL : intrinsicELength G η 0 1 = intrinsicELength G γ 0 1 := intrinsicELength_reverseUnitPath G γ
  exact sInf_le ⟨η,hC,he0,he1,hL.symm⟩

theorem originalPiecewiseEDist_comm (G : SmoothRiemannianMetric E M) (x y : M) :
    originalPiecewiseEDist G x y = originalPiecewiseEDist G y x :=
  le_antisymm (originalPiecewiseEDist_reverse_le G y x) (originalPiecewiseEDist_reverse_le G x y)

/-- The true extended distance satisfies the global triangle inequality.
Concatenated competitors are actual continuous piecewise-C¹ curves,
and the proof also covers disconnected components. -/
theorem originalPiecewiseEDist_triangle (G : SmoothRiemannianMetric E M) (x y z : M) :
    originalPiecewiseEDist G x z ≤ originalPiecewiseEDist G x y + originalPiecewiseEDist G y z := by
  rw [originalPiecewiseEDist_eq_iInf G x y,originalPiecewiseEDist_eq_iInf G y z,ENNReal.iInf_add]
  apply le_iInf
  intro γ
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro η
  let φ := pasteUnitPaths γ.val η.val
  have hm : γ.val 1 = η.val 0 := γ.prop.2.2.trans η.prop.2.1.symm
  have hφ : OriginalPiecewiseC1 (E := E) φ 0 1 := piecewiseC1_pasteUnitPaths γ.prop.1 η.prop.1 hm
  have h0 : φ 0 = x := by
    have h := pasteUnitPaths_eq_left γ.val η.val (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num)
    change φ 0 = γ.val (affineTime 2 0 0) at h
    rw [show affineTime 2 0 0 = 0 by norm_num [affineTime]] at h
    exact h.trans γ.prop.2.1
  have h1 : φ 1 = z := by
    have h := pasteUnitPaths_eq_right γ.val η.val hm (show (1:ℝ) ∈ Icc (1/2:ℝ) 1 by norm_num)
    change φ 1 = η.val (affineTime 2 (-1) 1) at h
    rw [show affineTime 2 (-1) 1 = 1 by norm_num [affineTime]] at h
    exact h.trans η.prop.2.2
  have hL := intrinsicELength_pasteUnitPaths G hm
  exact sInf_le ⟨φ,hφ,h0,h1,hL.symm⟩

#print axioms originalPiecewiseEDist_self
#print axioms originalPiecewiseEDist_comm
#print axioms originalPiecewiseEDist_triangle
end CannasHarness.Smooth.Ch06RiemannianCoordinates
