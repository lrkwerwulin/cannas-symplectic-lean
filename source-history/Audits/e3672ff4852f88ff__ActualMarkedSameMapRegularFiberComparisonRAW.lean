import CannasHarness.Chapter30MarkedActualSameMapRegularFiberForm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Manifold Topology

section ActualRestriction
variable {G D E N₀ N₁ : Type} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [CompleteSpace N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  [FiniteDimensional ℝ (D →L[ℝ] ℝ)]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)

-- Invoke the exact original retained comparison: the signed forms
-- agree in the actually constructed common level coordinates.
example
    (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
    {A : E → X ≃L[ℝ] Y} {U : Set E} {S₀ : Set X} {S₁ : Set Y} {x : E}
    {B₀ : X → Two} {B₁ : Y → Two'} {μ₀ : X → Dual} {μ₁ : Y → Dual}
    {d e : OpenPartialHomeomorph X Y}
    (H : MarkedActualConstructedMomentRestriction ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ μ₀ μ₁ d e)
    {p : X} (hp : p ∈ e.source) (hμ₀ : ContDiffOn ℝ ∞ μ₀ S₀)
    (hμ₁ : DifferentiableAt ℝ μ₁ (e p)) (hR : Surjective (fderiv ℝ μ₀ p)) :
    let K := (fderiv ℝ μ₀ p).ker
    ∃ (a : OpenPartialHomeomorph X (Dual × K)) (b : OpenPartialHomeomorph Y (Dual × K)),
      MarkedActualCommonRegularMomentChart e p μ₀ μ₁ a b ∧
      ∀ t : Dual, let γ₀ : K → X := fun u => a.symm (t,u)
        let γ₁ : K → Y := fun u => b.symm (t,u)
        EqOn (fun u => (B₁ (γ₁ u)).compContinuousLinearMap (fderiv ℝ γ₁ u))
          (fun u => (B₀ (γ₀ u)).compContinuousLinearMap (fderiv ℝ γ₀ u))
          (markedNativeMomentSlice a t) := by
  obtain ⟨a,b,C⟩ := exists_actual_marked_common_regular_moment_charts ρ η₀ η₁ H hp hμ₀ hμ₁ hR
  exact ⟨a,b,C,actual_matched_moment_level_slice_signed_pullback ρ η₀ η₁ H C⟩

end ActualRestriction

namespace LiteralRankTwo
private abbrev Z := ℝ × ℝ
private abbrev X := Z × Z
private abbrev Dual := Z →L[ℝ] ℝ

private def dual : Z →L[ℝ] Dual :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem dual_apply (w v : Z) : dual w v = w.1*v.1+w.2*v.2 := rfl

private theorem dual_surj : Surjective dual := by
  intro l
  refine ⟨(l (1,0),l (0,1)),?_⟩
  apply ContinuousLinearMap.ext
  intro z
  rw [dual_apply]
  have h : z = z.1 • ((1:ℝ),0) + z.2 • ((0:ℝ),1) := by
    apply Prod.ext <;> simp [smul_eq_mul]
  conv_rhs => rw [h,map_add,map_smul,map_smul]
  change l (1,0)*z.1+l (0,1)*z.2 = z.1*l (1,0)+z.2*l (0,1)
  ring

private def μ₀ : X →L[ℝ] Dual := dual.comp (ContinuousLinearMap.snd ℝ Z Z)
private def μ₁ : X →L[ℝ] Dual := -μ₀
private def L : X ≃L[ℝ] X :=
  (ContinuousLinearEquiv.refl ℝ Z).prodCongr (ContinuousLinearEquiv.neg ℝ)
private def e : OpenPartialHomeomorph X X := L.toHomeomorph.toOpenPartialHomeomorph
private abbrev K := (fderiv ℝ μ₀ (0:X)).ker

private theorem e_val (p : X) : e p = (p.1,-p.2) := rfl

private theorem e_moment (p : X) : μ₁ (e p) = μ₀ p := by
  change -dual (-p.2) = dual p.2
  rw [map_neg,neg_neg]

private theorem hμ₀R : Surjective (fderiv ℝ μ₀ (0:X)) := by
  rw [μ₀.hasFDerivAt.fderiv]
  intro l
  obtain ⟨w,hw⟩ := dual_surj l
  exact ⟨(0,w),hw⟩

private theorem hμ₁R : Surjective (fderiv ℝ μ₁ (e (0:X))) := by
  rw [μ₁.hasFDerivAt.fderiv]
  intro l
  obtain ⟨w,hw⟩ := dual_surj (-l)
  refine ⟨(0,w),?_⟩
  change -dual w = l
  rw [hw,neg_neg]

private theorem actual_charts :
    ∃ (a b : OpenPartialHomeomorph X (Dual × K)),
      MarkedActualCommonRegularMomentChart e 0 μ₀ μ₁ a b := by
  have hC : ContDiffOn ℝ ∞ e e.source := (L : X →L[ℝ] X).contDiff.contDiffOn
  have hI : ContDiffOn ℝ ∞ e.symm e.target := (L.symm : X →L[ℝ] X).contDiff.contDiffOn
  exact exists_actual_common_regular_moment_charts_from_maps e μ₀ μ₁ hC hI
    (fun p _ => e_moment p) (mem_univ _) μ₀.contDiff.contDiffOn hμ₀R hμ₁R

private theorem exists_literal_nonzero_nearby_slice
    (a : OpenPartialHomeomorph X (Dual × K)) (h0 : (0,0) ∈ a.target) :
    ∃ t : Dual, t ≠ 0 ∧ Nonempty (markedNativeMomentSlice a t) := by
  let q : Dual := dual (1,0)
  have hq : q ≠ 0 := by
    intro h
    have hh := congrArg (fun l : Dual => l (1,0)) h
    norm_num [q,dual_apply] at hh
  let γ : ℝ → Dual × K := fun s => (s • q,0)
  have hC : Continuous γ := (continuous_id.smul continuous_const).prodMk continuous_const
  have hOpen : IsOpen (γ ⁻¹' a.target) := a.open_target.preimage hC
  have h0' : (0:ℝ) ∈ γ ⁻¹' a.target := by
    change γ 0 ∈ a.target
    simpa [γ] using h0
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hOpen 0 h0'
  have hHalf : r/2 ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact ⟨(r/2) • q,smul_ne_zero (ne_of_gt (half_pos hr)) hq,⟨⟨0,hball hHalf⟩⟩⟩

-- Actual derivative onto a 2-coordinate dual. Take a *nonzero*
-- moment offset in the actual shared chart and get the native level
-- diffeomorphism with exactly the genuine change of normal sign.
example :
    ∃ (a b : OpenPartialHomeomorph X (Dual × K))
      (C : MarkedActualCommonRegularMomentChart e 0 μ₀ μ₁ a b) (t : Dual),
      t ≠ 0 ∧
      let L₀ := markedLiteralMomentLevel a.source μ₀ (μ₀ (0:X)+t)
      let L₁ := markedLiteralMomentLevel b.source μ₁ (μ₀ (0:X)+t)
      ∃ (n₀ : Nonempty L₀) (n₁ : Nonempty L₁),
        letI := n₀
        letI := n₁
        letI := markedLiteralMomentLevelChartedSpace a μ₀ (μ₀ (0:X)) t C.sourceMomentCoordinate
        letI := markedLiteralMomentLevelChartedSpace b μ₁ (μ₀ (0:X)) t C.targetMomentCoordinate
        ∃ ψ : Diffeomorph 𝓘(ℝ,K) 𝓘(ℝ,K) L₀ L₁ ∞,
          (∀ z : L₀, ((ψ z : L₁) : X) = ((z:X).1,-(z:X).2)) ∧
          (∀ w : L₁, ((ψ.symm w : L₀) : X) = e.symm w) := by
  obtain ⟨a,b,C⟩ := actual_charts
  have h0 : (0,0) ∈ a.target := C.sourceCenter ▸ a.map_source C.sourceContains
  obtain ⟨t,ht,hs⟩ := exists_literal_nonzero_nearby_slice a h0
  obtain ⟨n₀,n₁,_,_,_,_,ψ,hf,hi⟩ := exists_actual_marked_native_same_map_regular_fiber_diffeomorph C t hs
  exact ⟨a,b,C,t,ht,n₀,n₁,ψ,fun z => (hf z).trans (e_val z),hi⟩

-- The two independent moment components really are independent
-- literal coordinates, not a scalar test with a redundant second slot.
example :
    (μ₀ ((0,0),(2,3))) (1,0) = 2 ∧
      (μ₀ ((0,0),(2,3))) (0,1) = 3 ∧ Surjective (fderiv ℝ μ₀ (0:X)) := by
  exact ⟨by change dual (2,3) (1,0) = _; norm_num [dual_apply],
    by change dual (2,3) (0,1) = _; norm_num [dual_apply],hμ₀R⟩

#print axioms actual_charts
#print axioms exists_literal_nonzero_nearby_slice
end LiteralRankTwo

#print axioms actual_marked_moment_kernel_comparison_of_retained_comparison
#print axioms exists_actual_common_regular_moment_charts_from_maps
#print axioms exists_actual_marked_common_regular_moment_charts
#print axioms marked_literal_moment_level_coordinate_isOpenEmbedding
#print axioms marked_literal_native_level_inclusion_smooth
#print axioms exists_actual_marked_native_same_map_regular_fiber_diffeomorph
#print axioms actual_matched_moment_level_slice_signed_pullback
end Cannas.ActualCoisotropicAffine
