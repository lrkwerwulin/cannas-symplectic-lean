import CannasHarness.Chapter11HoferNativeCRActualReflectedLimitEquation

/-! Compatible local limits of the same actual sequence. The first window
is restricted to a further strict subsequence selected on the second.
The two germs agree as native functions and actual first jets, so they
give one C¹ map on their open union, with common uniform closed-window
limits. No new Ascoli theorem or global exhaustion is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W

theorem native_hofer_CR_actual_uniform_subsequence
    {X Y : Type*} [PseudoMetricSpace Y] {S : Set X} {f : ℕ→X→Y} {g : X→Y}
    (h : TendstoUniformlyOn f g atTop S) {τ : ℕ→ℕ} (hτ : StrictMono τ) :
    TendstoUniformlyOn (fun k=>f (τ k)) g atTop S := by
  exact Metric.tendstoUniformlyOn_iff.mpr (fun ε hε=>
    hτ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε))

theorem NativeHoferCRFixedWindowC1Limit.further_strict_subsequence
    {p : P} {r : ℝ} {K : Set W} {N : NNReal}
    {f : ℕ→P→W} {φ : ℕ→ℕ} {g : P→W} {D : P→L}
    (h : NativeHoferCRFixedWindowC1Limit p r K N f φ g D) {τ : ℕ→ℕ} (hτ : StrictMono τ) :
    NativeHoferCRFixedWindowC1Limit p r K N f (φ∘τ) g D :=
  ⟨h.strict_subsequence.comp hτ,h.values_continuous,h.derivatives_continuous,h.values_in_range,
    h.derivatives_bounded,native_hofer_CR_actual_uniform_subsequence h.values_uniform hτ,
    native_hofer_CR_actual_uniform_subsequence h.derivatives_uniform hτ,h.has_derivative,h.c1⟩

structure NativeHoferCRTwoWindowC1Limit
    (p q : P) (r s : ℝ) (K : Set W) (N : NNReal)
    (f : ℕ→P→W) (φ : ℕ→ℕ) (g : P→W) (D : P→L) : Prop where
  first : NativeHoferCRFixedWindowC1Limit p r K N f φ g D
  second : NativeHoferCRFixedWindowC1Limit q s K N f φ g D
  one_value_limit : TendstoUniformlyOn (fun k=>f (φ k)) g atTop (closedBall p r∪closedBall q s)
  one_derivative_limit : TendstoUniformlyOn (fun k=>fderiv ℝ (f (φ k))) D atTop
    (closedBall p r∪closedBall q s)
  actual_union_derivative : ∀ z∈ball p r∪ball q s,HasFDerivAt g (D z) z
  actual_union_c1 : ContDiffOn ℝ 1 g (ball p r∪ball q s)

private theorem native_hofer_CR_rebase_limit_to_left
    {p : P} {r : ℝ} {K : Set W} {N : NNReal}
    {f : ℕ→P→W} {φ : ℕ→ℕ} {g G : P→W} {D D' : P→L}
    (h : NativeHoferCRFixedWindowC1Limit p r K N f φ g D)
    (hG : EqOn g G (closedBall p r)) (hD : EqOn D D' (closedBall p r)) :
    NativeHoferCRFixedWindowC1Limit p r K N f φ G D' := by
  refine ⟨h.strict_subsequence,h.values_continuous.congr (fun _ hz=>(hG hz).symm),
    h.derivatives_continuous.congr (fun _ hz=>(hD hz).symm),fun z hz=>hG hz ▸ h.values_in_range hz,
    fun z hz=>hD hz ▸ h.derivatives_bounded z hz,h.values_uniform.congr_right hG,
    h.derivatives_uniform.congr_right hD,?_,h.c1.congr (fun _ hz=>(hG (ball_subset_closedBall hz)).symm)⟩
  intro z hz
  rw [←hD (ball_subset_closedBall hz)]
  have hZ : ∀ᶠ y in 𝓝 z,y∈ball p r := isOpen_ball.mem_nhds hz
  have hh : G =ᶠ[𝓝 z] g := hZ.mono (fun _ hy=>(hG (ball_subset_closedBall hy)).symm)
  exact (h.has_derivative z hz).congr_of_eventuallyEq hh

private theorem native_hofer_CR_true_uniform_union
    {X Y : Type*} [PseudoMetricSpace Y] {S T : Set X} {f : ℕ→X→Y} {g : X→Y}
    (hS : TendstoUniformlyOn f g atTop S) (hT : TendstoUniformlyOn f g atTop T) :
    TendstoUniformlyOn f g atTop (S∪T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hS ε hε,Metric.tendstoUniformlyOn_iff.mp hT ε hε]
    with n hn₁ hn₂ z hz
  exact hz.elim (hn₁ z) (hn₂ z)

theorem native_hofer_CR_one_strict_subsequence_compatible_two_windows
    (p q : P) (r s : ℝ) (K : Set W) (N : NNReal) (f : ℕ→P→W)
    (h₁ : ∃ (φ : ℕ→ℕ) (g : P→W) (D : P→L),NativeHoferCRFixedWindowC1Limit p r K N f φ g D)
    (h₂ : ∀ φ : ℕ→ℕ,StrictMono φ→
      ∃ (ψ : ℕ→ℕ) (g : P→W) (D : P→L),
        NativeHoferCRFixedWindowC1Limit q s K N (f∘φ) ψ g D) :
    ∃ (σ : ℕ→ℕ) (g : P→W) (D : P→L),NativeHoferCRTwoWindowC1Limit p q r s K N f σ g D := by
  classical
  obtain ⟨φ,g₁,D₁,hA⟩ := h₁
  obtain ⟨ψ,g₂,D₂,hB⟩ := h₂ φ hA.strict_subsequence
  let σ := φ∘ψ
  have hL : NativeHoferCRFixedWindowC1Limit p r K N f σ g₁ D₁ :=
    hA.further_strict_subsequence hB.strict_subsequence
  have hR : NativeHoferCRFixedWindowC1Limit q s K N f σ g₂ D₂ :=
    ⟨hL.strict_subsequence,hB.values_continuous,hB.derivatives_continuous,hB.values_in_range,
      hB.derivatives_bounded,hB.values_uniform,hB.derivatives_uniform,hB.has_derivative,hB.c1⟩
  let g : P→W := fun z=>if z∈closedBall p r then g₁ z else g₂ z
  let D : P→L := fun z=>if z∈closedBall p r then D₁ z else D₂ z
  have hG₁ : EqOn g₁ g (closedBall p r) := fun _ hz=>(if_pos hz).symm
  have hD₁ : EqOn D₁ D (closedBall p r) := fun _ hz=>(if_pos hz).symm
  have hG₂ : EqOn g₂ g (closedBall q s) := by
    intro z hz
    by_cases h : z∈closedBall p r
    · change g₂ z=(if z∈closedBall p r then g₁ z else g₂ z)
      rw [if_pos h]
      exact tendsto_nhds_unique (hR.values_uniform.tendsto_at hz) (hL.values_uniform.tendsto_at h)
    · exact (if_neg h).symm
  have hD₂ : EqOn D₂ D (closedBall q s) := by
    intro z hz
    by_cases h : z∈closedBall p r
    · change D₂ z=(if z∈closedBall p r then D₁ z else D₂ z)
      rw [if_pos h]
      exact tendsto_nhds_unique (hR.derivatives_uniform.tendsto_at hz) (hL.derivatives_uniform.tendsto_at h)
    · exact (if_neg h).symm
  have hLeft := native_hofer_CR_rebase_limit_to_left hL hG₁ hD₁
  have hRight := native_hofer_CR_rebase_limit_to_left hR hG₂ hD₂
  refine ⟨σ,g,D,⟨hLeft,hRight,native_hofer_CR_true_uniform_union hLeft.values_uniform hRight.values_uniform,
    native_hofer_CR_true_uniform_union hLeft.derivatives_uniform hRight.derivatives_uniform,?_,?_⟩⟩
  · intro z hz
    rcases hz with hl|hr
    · exact hLeft.has_derivative z hl
    · exact hRight.has_derivative z hr
  · intro z hz
    rcases hz with hl|hr
    · exact ((hLeft.c1 z hl).contDiffAt (isOpen_ball.mem_nhds hl)).contDiffWithinAt
    · exact ((hRight.c1 z hr).contDiffAt (isOpen_ball.mem_nhds hr)).contDiffWithinAt

#print axioms native_hofer_CR_actual_uniform_subsequence
#print axioms NativeHoferCRFixedWindowC1Limit.further_strict_subsequence
#print axioms native_hofer_CR_one_strict_subsequence_compatible_two_windows
end CannasHarness.Smooth.Ch11HoferNativeBoundary
