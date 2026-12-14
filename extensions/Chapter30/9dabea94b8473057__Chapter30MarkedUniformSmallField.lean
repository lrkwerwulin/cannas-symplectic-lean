import CannasHarness.Chapter30MarkedActualRelativeMoserPencil
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual spatial derivative of the relative field on a single
closed ball through a compact range of times. The relative zero
joint derivative at its marked center gives an arbitrarily small
spatial Lipschitz constant, not an assumed vector-size bound. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 720000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

section SpatialEstimate
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Clock" => (X × ℝ)

theorem markedClockSlice_hasFDerivAt {F : Clock → X} {p : X} {t : ℝ}
    {D : Clock →L[ℝ] X} (h : HasFDerivAt F D (p,t)) :
    HasFDerivAt (fun q => F (q,t)) (D.comp (ContinuousLinearMap.inl ℝ X ℝ)) p := by
  have hI : HasFDerivAt (fun q : X => (q,t)) (ContinuousLinearMap.inl ℝ X ℝ) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
  exact HasFDerivAt.comp (E := X) (F := Clock) (G := X) p h hI

end SpatialEstimate

section SpatialEstimate
variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "X" => (E × N)
local notation "Clock" => (X × ℝ)

/-- An actual joint first-derivative estimate, and the resulting
spatial mean-value bound on one genuine closed ball, uniform on the
whole originally specified compact range of times. -/
theorem exists_marked_clock_uniform_small_spatial_field
    {F : Clock → X} {D : Set Clock} {K : Set ℝ} {p₀ : X}
    (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) (hK : IsCompact K)
    (hp₀ : ∀ t ∈ K, (p₀,t) ∈ D)
    (hJet : ∀ t ∈ K, HasFDerivAt F (0 : Clock →L[ℝ] X) (p₀,t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, Metric.closedBall p₀ r ×ˢ K ⊆ D ∧
      (∀ q ∈ Metric.closedBall p₀ r, ∀ t ∈ K, ‖fderiv ℝ F (q,t)‖ < ε) ∧
      ∀ t ∈ K, ∀ q ∈ Metric.closedBall p₀ r, ∀ w ∈ Metric.closedBall p₀ r,
        ‖F (q,t) - F (w,t)‖ ≤ ε * ‖q-w‖ := by
  let J := fderiv ℝ F
  let N : Clock → ℝ := fun z => ‖J z‖
  have hJ : ContDiffOn ℝ ∞ J D := (contDiffOn_infty_iff_fderiv_of_isOpen hD).1 hF |>.2
  have hJc := (continuous_norm (E := Clock →L[ℝ] X)).comp_continuousOn hJ.continuousOn
  have hN : ContinuousOn N D := hJc
  let D' := D ∩ N ⁻¹' Iio ε
  have hD' : IsOpen D' := hN.isOpen_inter_preimage hD isOpen_Iio
  let U := markedCompactClockCore D' K
  have hU : IsOpen U := markedCompactClockCore_isOpen hD' hK
  have hp : p₀ ∈ U := by
    intro t ht
    refine ⟨hp₀ t ht,?_⟩
    change ‖fderiv ℝ F (p₀,t)‖ < ε
    rw [(hJet t ht).fderiv,norm_zero]
    exact hε
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.1 hU p₀ hp
  have hr' : 0 < r/2 := by linarith
  have hB : Metric.closedBall p₀ (r/2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hBall
  have hQ (q : X) (hq : q ∈ Metric.closedBall p₀ (r/2)) (t : ℝ) (ht : t ∈ K) :
      (q,t) ∈ D' := (hB hq) t ht
  refine ⟨r/2,hr',fun z hz => (hQ z.1 hz.1 z.2 hz.2).1,
    fun q hq t ht => (hQ q hq t ht).2,?_⟩
  intro t ht q hq w hw
  have hF' (x : X) (hx : x ∈ Metric.closedBall p₀ (r/2)) :
      HasFDerivAt (fun y => F (y,t)) ((J (x,t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x := by
    have h : (x,t) ∈ D := (hQ x hx t ht).1
    exact markedClockSlice_hasFDerivAt
      (((hF (x,t) h).contDiffAt (hD.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  have hbound (x : X) (hx : x ∈ Metric.closedBall p₀ (r/2)) :
      ‖fderiv ℝ (fun y => F (y,t)) x‖ ≤ ε := by
    have hh : ‖J (x,t)‖ < ε := (hQ x hx t ht).2
    rw [(hF' x hx).fderiv]
    calc
      _ ≤ ‖J (x,t)‖ * ‖ContinuousLinearMap.inl ℝ X ℝ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖J (x,t)‖ * 1 :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ X ℝ) (norm_nonneg _)
      _ = ‖J (x,t)‖ := mul_one _
      _ ≤ ε := hh.le
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x hx => (hF' x hx).differentiableAt)
    hbound (convex_closedBall p₀ (r/2)) hw hq

end SpatialEstimate

section ActualField
variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "K" => (Icc (-1:ℝ) 2)

/-- The actual solved relative field is uniformly flat to first
order at the marked x over the entire already-verified time buffer. -/
theorem exists_actual_marked_buffered_spatial_lipschitz
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) {ε : ℝ} (hε : 0 < ε) :
    let p₀ : X := (x,0)
    let F := markedRelativeMoserVector B δ α
    ∃ r > 0, Metric.closedBall p₀ r ×ˢ K ⊆ markedPencilLocus B δ (markedRadialCore O) ∧
      (∀ q ∈ Metric.closedBall p₀ r, ∀ t ∈ K, ‖fderiv ℝ F (q,t)‖ < ε) ∧
      (∀ t ∈ K, ∀ q ∈ Metric.closedBall p₀ r, ∀ w ∈ Metric.closedBall p₀ r,
        ‖F (q,t) - F (w,t)‖ ≤ ε * ‖q-w‖) ∧
      ∀ q ∈ Metric.closedBall p₀ r, ∀ t ∈ K, ‖F (q,t)‖ ≤ ε * ‖q-p₀‖ := by
  let p₀ : X := (x,0)
  let F := markedRelativeMoserVector B δ α
  have hMark := (h.commonMark x).2 hx
  have hC (t : ℝ) (ht : t ∈ K) :
      (p₀,t) ∈ markedPencilLocus B δ (markedRadialCore O) := h.commonClock ⟨hMark,ht⟩
  obtain ⟨r,hr,hs,hJ,hlip⟩ :=
    exists_marked_clock_uniform_small_spatial_field h.jointOpen h.fieldSmooth isCompact_Icc
      hC (fun t _ => (h.markJet x t hx).2) hε
  refine ⟨r,hr,hs,hJ,hlip,?_⟩
  intro q hq t ht
  have hz : F (p₀,t) = 0 := (h.markJet x t hx).1
  have hv := hlip t ht q hq p₀ (Metric.mem_closedBall_self hr.le)
  change ‖F (q,t) - F (p₀,t)‖ ≤ _ at hv
  rwa [hz,sub_zero] at hv

end ActualField
end Cannas.ActualCoisotropicAffine
