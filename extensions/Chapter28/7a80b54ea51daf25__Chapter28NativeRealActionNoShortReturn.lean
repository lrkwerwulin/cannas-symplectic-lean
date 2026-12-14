import CannasHarness.Chapter28NativeShortReturnBounds
import CannasHarness.Chapter28NativeRealActionCoordinates

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeRealActionNoShortReturn
open CannasHarness.Chapter28NativeShortReturnBounds
open CannasHarness.Chapter28NativeRealActionCoordinates

section PeriodParameter
variable {M : Type*}

/-- An actual nondegenerate interval of fixed real times gives every
real time by the additive group law, not by an assumed faithful clock. -/
theorem nativeRealAction_fixed_every_time_of_fixed_segment (φ : ℝ × M → M)
    (h₀ : ∀ q : M, φ (0,q) = q) (hadd : ∀ s t : ℝ, ∀ q : M, φ (s+t,q) = φ (s,φ (t,q)))
    (q : M) {h : ℝ} (hh : 0 < h) (hFixed : ∀ t ∈ Icc 0 h, φ (t,q) = q) :
    ∀ t : ℝ, φ (t,q) = q := by
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (|t|/h)
  have hnp : (0:ℝ) < (n:ℝ) := (div_nonneg (abs_nonneg t) hh.le).trans_lt hn
  let u : ℝ := |t|/(n:ℝ)
  have hu : u ∈ Icc 0 h := by
    refine ⟨div_nonneg (abs_nonneg t) hnp.le,?_⟩
    exact (div_le_iff₀ hnp).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ hh).mp hn.le)
  have hU : φ (u,q) = q := hFixed u hu
  have hTimes (m : ℕ) : φ ((m:ℝ)*u,q) = q := by
    induction m with
    | zero => simpa only [Nat.cast_zero,zero_mul] using h₀ q
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,hadd,hU,ih]
  have hN : (n:ℝ)*u = |t| := by
    change (n:ℝ)*(|t|/(n:ℝ)) = |t|
    rw [mul_comm, div_mul_cancel₀ _ hnp.ne']
  have hAbs : φ (|t|,q) = q := hN ▸ hTimes n
  rcases le_or_gt 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using hAbs
  · have hMinus : φ (-t,q) = q := by simpa only [abs_of_neg ht] using hAbs
    calc
      φ (t,q) = φ (t,φ (-t,q)) := congrArg (fun v : M ↦ φ (t,v)) hMinus.symm
      _ = φ (t+ -t,q) := (hadd t (-t) q).symm
      _ = q := by rw [add_neg_cancel,h₀]
end PeriodParameter

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

/-- The actual group law differentiated at the true shifted time.
This is a spatial derivative of the chosen ordinary local chart map;
no global-coordinate derivative of the native action is assumed. -/
theorem nativeRealActionCoords_time_jet (φ : ℝ × M → M)
    (hφ : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ φ)
    (h₀ : ∀ q : M, φ (0,q) = q) (hadd : ∀ s t : ℝ, ∀ q : M, φ (s+t,q) = φ (s,φ (t,q)))
    (p : M) (y : E) (s : ℝ)
    (h0D : (0,y) ∈ nativeRealActionChartDomain φ p)
    (hsD : (s,y) ∈ nativeRealActionChartDomain φ p) :
    HasDerivAt (fun t : ℝ ↦ nativeRealActionCoords φ p (t,y))
      (nativeRealActionSpatialJet φ p (s,y) (deriv (fun t : ℝ ↦ nativeRealActionCoords φ p (t,y)) 0)) s := by
  let b := chartAt E p
  let F : ℝ × E → E := nativeRealActionCoords φ p
  let g : ℝ → E := fun t ↦ F (t,y)
  let A : E → E := fun z ↦ F (s,z)
  let K := nativeRealActionSpatialJet φ p (s,y)
  let q := b.symm y
  have hq : q ∈ b.source := b.map_target h0D.1
  have hdiff (r : ℝ) (hr : (r,y) ∈ nativeRealActionChartDomain φ p) : DifferentiableAt ℝ g r := by
    have hF : DifferentiableAt ℝ F (r,y) :=
      (nativeRealActionCoords_contDiffAt φ hφ p (r,y) hr).differentiableAt (by simp)
    have hL : DifferentiableAt ℝ (fun v : ℝ ↦ (v,y)) r :=
      (hasFDerivAt_prodMk_left (𝕜:=ℝ) r y).differentiableAt
    have hc : DifferentiableAt ℝ (F ∘ (fun v : ℝ ↦ (v,y))) r := hF.comp r hL
    exact hc
  have hDer : HasFDerivAt A K y :=
    ((nativeRealActionCoords_contDiffAt φ hφ p (s,y) hsD).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) s y)
  have hg0 : g 0 = y := nativeRealActionCoords_zero φ h₀ p y h0D.1
  have hC : HasDerivAt (A ∘ g) (K (deriv g 0)) 0 :=
    hDer.comp_hasDerivAt_of_eq (0:ℝ) (hdiff 0 h0D).hasDerivAt hg0.symm
  have hCont : Continuous (fun t : ℝ ↦ φ (t,q)) :=
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hE : (fun t : ℝ ↦ g (s+t)) =ᶠ[𝓝 (0:ℝ)] A ∘ g := by
    have hb : b.source ∈ 𝓝 (φ (0,q)) := by rw [h₀]; exact b.open_source.mem_nhds hq
    filter_upwards [hCont.continuousAt.preimage_mem_nhds hb] with t ht
    change b (φ (s+t,q)) = b (φ (s,b.symm (b (φ (t,q)))))
    rw [hadd,b.left_inv ht]
  have hSh : HasDerivAt (fun t : ℝ ↦ s+t) 1 0 := by
    exact (hasDerivAt_const_add_iff s).mpr (hasDerivAt_id' (0:ℝ))
  have hT : HasDerivAt (fun t : ℝ ↦ g (s+t)) (deriv g s) 0 := by
    simpa only [Function.comp_def,ContinuousLinearMap.toSpanSingleton_apply_one] using
      (hdiff s hsD).hasDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hSh (by simp)
  have he : deriv g s = K (deriv g 0) := hT.unique (hC.congr_of_eventuallyEq hE)
  change HasDerivAt g (K (deriv g 0)) s
  rw [← he]
  exact (hdiff s hsD).hasDerivAt

/-- Uniform on a true open neighborhood of any native point, every
sufficiently short positive real return of the very same action is
stationary for ALL times. Also give the actual half-speed error in
the literal chosen native chart. No compactness or global flow model
is required, only the original jointly smooth real action and laws. -/
theorem exists_nativeRealAction_true_no_short_return (φ : ℝ × M → M)
    (hφ : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ φ)
    (h₀ : ∀ q : M, φ (0,q) = q) (hadd : ∀ s t : ℝ, ∀ q : M, φ (s+t,q) = φ (s,φ (t,q)))
    (p : M) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt E p).source ∧
      ∀ q ∈ U, ∀ h : ℝ, 0 < h → h < ε →
        (φ (h,q) = q ↔ ∀ t : ℝ, φ (t,q) = q) ∧
        (let b := chartAt E p
         let g : ℝ → E := fun t ↦ b (φ (t,q))
         ‖g h - g 0 - h • deriv g 0‖ ≤ (1/2:ℝ) * ‖deriv g 0‖ * h) := by
  let b := chartAt E p
  obtain ⟨ε,hε,hBox⟩ := exists_nativeRealActionCoords_uniform_half_box φ hφ h₀ p
  let U := b.source ∩ b ⁻¹' Metric.ball (b p) ε
  refine ⟨ε,hε,U,b.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨mem_chart_source E p,Metric.mem_ball_self hε⟩,inter_subset_left,?_⟩
  intro q hq h hh hhε
  let y := b q
  let g : ℝ → E := fun t ↦ nativeRealActionCoords φ p (t,y)
  let D (t : ℝ) : E →L[ℝ] E := nativeRealActionSpatialJet φ p (t,y)
  have hG : g = (fun t : ℝ ↦ b (φ (t,q))) := by
    funext t
    change b (φ (t,b.symm (b q))) = b (φ (t,q))
    rw [b.left_inv hq.1]
  have hControl (t : ℝ) (ht : t ∈ Icc 0 h) :
      (t,y) ∈ nativeRealActionChartDomain φ p ∧ ‖D t - ContinuousLinearMap.id ℝ E‖ ≤ (1/2:ℝ) :=
    hBox t y (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hhε) hq.2
  have hD (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt g (D t (deriv g 0)) t :=
    nativeRealActionCoords_time_jet φ hφ h₀ hadd p y t
      (hControl 0 (left_mem_Icc.mpr hh.le)).1 (hControl t ht).1
  have hNorm (t : ℝ) (ht : t ∈ Icc 0 h) := (hControl t ht).2
  have hQ := shortCurve_displacement_linear_error g (deriv g 0) D hh.le hD hNorm
  have hPhysical := (congrArg (fun k : ℝ → E ↦
    ‖k h - k 0 - h • deriv k 0‖ ≤ (1/2:ℝ) * ‖deriv k 0‖ * h) hG).mp hQ
  refine ⟨⟨?_,fun ha ↦ ha h⟩,hPhysical⟩
  intro hRet
  have hRetG : g h = g 0 := by
    calc
      g h = b (φ (h,q)) := congrFun hG h
      _ = b (φ (0,q)) := by rw [hRet,h₀]
      _ = g 0 := (congrFun hG 0).symm
  have hV : deriv g 0 = 0 := shortCurve_initial_speed_eq_zero_of_return g (deriv g 0) D hh hD hNorm hRetG
  have hC := shortCurve_constant_on_zero_speed g D (h:=h) (hV ▸ hD)
  apply nativeRealAction_fixed_every_time_of_fixed_segment φ h₀ hadd q hh
  intro t ht
  have hCq : b (φ (t,q)) = b q := by
    calc
      b (φ (t,q)) = g t := (congrFun hG t).symm
      _ = g 0 := hC t ht
      _ = b (φ (0,q)) := congrFun hG 0
      _ = b q := congrArg b (h₀ q)
  have hQt : φ (t,q) ∈ b.source := by
    have hu := (hControl t ht).1.2
    change φ (t,b.symm (b q)) ∈ b.source at hu
    rwa [b.left_inv hq.1] at hu
  exact b.injOn hQt hq.1 hCq

#print axioms nativeRealAction_fixed_every_time_of_fixed_segment
#print axioms nativeRealActionCoords_time_jet
#print axioms exists_nativeRealAction_true_no_short_return
end CannasHarness.Chapter28NativeRealActionNoShortReturn
