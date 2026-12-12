import CannasHarness.Chapter10ActualContactReebFlow
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! Generic native local time-dependent motion with the true time
parameter on a small initial ball. Compactifying the auxiliary
spacetime field leaves the complete original centre segment and
an actual buffered neighborhood unmodified. No global time-
dependent flow or fixed-center evolution is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 29000000
noncomputable section
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualProtectedLocalSuspension
open Ch10ActualContactReebFlow Chapter07ActualCompactSpatialCutoff
open Ch30ActualCircleCoupling Ch27NativeCompactFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,E×ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IU" => ModelWithCorners.prod IP IR

omit [NormedSpace ℝ E] in
theorem model_time_segment_buffer {U : Set (E×ℝ)} (hU : IsOpen U)
    (hK : ({0}:Set E)×ˢtimeInterval⊆U) :
    ∃ r>(0:ℝ),ball (0:E) r×ˢIoo (-r) (1+r)⊆U := by
  obtain ⟨X,J,hX,hJ,hX₀,hJT,hXJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hU hK
  have hX0 : (0:E)∈X := hX₀ (mem_singleton _)
  have h0 : (0:ℝ)∈J := hJT (by norm_num [timeInterval])
  have h1 : (1:ℝ)∈J := hJT (by norm_num [timeInterval])
  obtain ⟨rX,hrX,hBX⟩ := Metric.isOpen_iff.mp hX 0 hX0
  obtain ⟨r₀,hr₀,hB₀⟩ := Metric.isOpen_iff.mp hJ 0 h0
  obtain ⟨r₁,hr₁,hB₁⟩ := Metric.isOpen_iff.mp hJ 1 h1
  let r := min rX (min r₀ r₁)
  have hr : 0<r := lt_min hrX (lt_min hr₀ hr₁)
  have hrX' : r≤rX := min_le_left _ _
  have hr₀' : r≤r₀ := (min_le_right rX (min r₀ r₁)).trans (min_le_left _ _)
  have hr₁' : r≤r₁ := (min_le_right rX (min r₀ r₁)).trans (min_le_right _ _)
  refine ⟨r,hr,?_⟩
  intro q hq
  apply hXJ
  refine ⟨hBX (ball_subset_ball hrX' hq.1),?_⟩
  by_cases hq₀ : q.2<0
  · apply hB₀
    change dist q.2 0<r₀
    rw [Real.dist_eq,sub_zero,abs_of_neg hq₀]
    linarith [hq.2.1]
  by_cases hq₁ : 1<q.2
  · apply hB₁
    change dist q.2 1<r₁
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hq₁)]
    linarith [hq.2.2]
  exact hJT ⟨le_of_not_gt hq₀,le_of_not_gt hq₁⟩

variable [FiniteDimensional ℝ E]

/-- Reuse true compact support around the full protected spacetime
centre segment. Real time is the model's last factor. -/
theorem exists_actual_model_protected_suspension
    (X : E×ℝ→E) {W : Set (E×ℝ)} (hW : IsOpen W)
    (hX : ContDiffOn ℝ ∞ X W)
    (hK : ({0}:Set E)×ˢtimeInterval⊆W) :
    ∃ (Y : SmoothVectorField (E×ℝ) (E×ℝ)) (U : Set (E×ℝ)),
      IsOpen U ∧ ({0}:Set E)×ˢtimeInterval⊆U ∧ U⊆W ∧
      IsCompact (closure {q | Y.atPoint q≠0}) ∧
      ∀q∈U,(show E×ℝ from Y.atPoint q)=(X q,1) := by
  let K : Set (E×ℝ) := ({0}:Set E)×ˢtimeInterval
  let B : ℝ×(E×ℝ)→E×ℝ := fun z=>(X z.2,1)
  have hK' : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hB : ContDiffOn ℝ ∞ B (univ×ˢW) :=
    (hX.comp contDiff_snd.contDiffOn (fun _ h=>h.2)).prodMk contDiffOn_const
  obtain ⟨U,C,L,hU,hKU,hC,_,hL,hEq,h0⟩ :=
    exists_actual_relative_family_compact_spatial_support hK' hW hK B hB
  let Z : E×ℝ→E×ℝ := fun q=>L (0,q)
  have hZ : ContDiff ℝ ∞ Z := contDiffOn_univ.mp
    (hL.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _=>⟨mem_univ _,mem_univ _⟩))
  let Y := actual_model_smooth_vector_field Z hZ
  have hC' : IsCompact (closure {q | Y.atPoint q≠0}) := by
    apply hC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hC.isClosed
    intro q hq
    by_contra! hNot
    exact hq (h0 0 q hNot)
  exact ⟨Y,U∩W,hU.inter hW,subset_inter hKU hK,inter_subset_right,hC',
    fun _ hq=>hEq ⟨mem_univ _,hq.1⟩⟩

structure ActualProtectedModelMotion (X : E×ℝ→E) (W : Set (E×ℝ)) where
  field : SmoothVectorField (E×ℝ) (E×ℝ)
  flow : ActualNativeCompleteFlow field
  flow_smooth : ContMDiff IU IP ∞ flow.eval
  radius : ℝ
  pos : 0<radius
  active : Set (E×ℝ)
  active_open : IsOpen active
  active_inside : active⊆W
  active_velocity : ∀q∈active,(show E×ℝ from field.atPoint q)=(X q,1)
  stays : ∀x∈ball (0:E) radius,∀ t∈Ioo (-radius) (1+radius),flow.eval ((x,0),t)∈active
  center : ∀t∈Ioo (-radius) (1+radius),flow.eval ((0,0),t)=((0:E),t)
  clock : ∀x∈ball (0:E) radius,∀t∈Ioo (-radius) (1+radius),(flow.eval ((x,0),t)).2=t

/-- Actual local time evolution, uniformly protected for the whole
original interval and a real buffer; seed and endpoint clocks remain
the actual original parameter, with exact stationary spatial center. -/
theorem exists_actual_protected_model_motion
    (X : E×ℝ→E) {W : Set (E×ℝ)} (hW : IsOpen W)
    (hX : ContDiffOn ℝ ∞ X W) (hK : ({0}:Set E)×ˢtimeInterval⊆W)
    (hFix : ∀t : ℝ,(0,t)∈W→X (0,t)=0) :
    Nonempty (ActualProtectedModelMotion X W) := by
  obtain ⟨V,U,hU,hKU,hUW,hComp,hV⟩ := exists_actual_model_protected_suspension X hW hX hK
  obtain ⟨Φ,hΦ⟩ := actual_native_smooth_compactly_supported_complete_flow V hComp
  obtain ⟨d,hd,hB⟩ := model_time_segment_buffer hU hKU
  let J := Ioo (-d) (1+d)
  have h0 : (0:ℝ)∈J := ⟨neg_lt_zero.mpr hd,by linarith⟩
  let Z : ℝ→E×ℝ := fun s=>(0,s)
  have hZ : IsMIntegralCurveOn (I:=IP) Z V.atPoint J := by
    intro t ht
    have hU₀ : Z t∈U := hB ⟨mem_ball_self hd,ht⟩
    have hY : (show E×ℝ from V.atPoint (Z t))=(0,1) := by
      rw [hV (Z t) hU₀,hFix _ (hUW hU₀)]
    have hEq : ((1:ℝ→L[ℝ]ℝ).smulRight (V.atPoint (Z t)) : ℝ→L[ℝ](E×ℝ))=
        ContinuousLinearMap.inr ℝ E ℝ := by
      apply ContinuousLinearMap.ext
      intro s
      change s • (show E×ℝ from V.atPoint (Z t))=(0,s)
      rw [hY]
      ext <;> simp [smul_eq_mul]
    have hD : HasFDerivAt Z (ContinuousLinearMap.inr ℝ E ℝ) t :=
      hasFDerivAt_prodMk_right (0:E) t
    exact hEq.symm ▸ hD.hasMFDerivAt.hasMFDerivWithinAt
  have startEq : Φ.eval ((0,0),0)=Z 0 := Φ.zero (0,0)
  have hCen (t : ℝ) (ht : t∈J) : Φ.eval ((0,0),t)=Z t :=
    actual_native_flow_eq_on_interval V (fun s=>Φ.eval ((0,0),s)) Z (-d) (1+d) 0 h0
      ((Φ.derivative (0,0)).isMIntegralCurveOn J) hZ startEq ht
  let G : E×ℝ→E×ℝ := fun q=>Φ.eval ((q.1,0),q.2)
  have hG : Continuous G := Φ.joint.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hg : ({0}:Set E)×ˢtimeInterval⊆G ⁻¹' U := by
    rintro ⟨x,t⟩ ht
    have hEq : x=0 := ht.1
    have hJ : t∈J := ⟨by linarith [ht.2.1],by linarith [ht.2.2]⟩
    change Φ.eval ((x,0),t)∈U
    rw [hEq,hCen t hJ]
    exact hB ⟨mem_ball_self hd,hJ⟩
  obtain ⟨r,hr,hR⟩ := model_time_segment_buffer (hU.preimage hG) hg
  let ε := min r d
  have hε : 0<ε := lt_min hr hd
  let I := Ioo (-ε) (1+ε)
  have hεr : ε≤r := min_le_left _ _
  have hεd : ε≤d := min_le_right _ _
  have hJ : I⊆J := Ioo_subset_Ioo (neg_le_neg hεd) (add_le_add_right hεd 1)
  have hR' : I⊆Ioo (-r) (1+r) := Ioo_subset_Ioo (neg_le_neg hεr) (add_le_add_right hεr 1)
  have hStay (x : E) (hx : x∈ball 0 ε) (t : ℝ) (ht : t∈I) :
      Φ.eval ((x,0),t)∈U := by
    change (x,t)∈G ⁻¹' U
    exact hR ⟨ball_subset_ball hεr hx,hR' ht⟩
  refine ⟨⟨V,Φ,hΦ,ε,hε,U,hU,hUW,hV,hStay,fun _ ht=>hCen _ (hJ ht),?_⟩⟩
  intro x hx t ht
  let g : ℝ→ℝ := fun s=>(Φ.eval ((x,0),s)).2-s
  have hgD (s : ℝ) (hs : s∈I) : HasDerivAt g 0 s := by
    let q := Φ.eval ((x,0),s)
    have hY := hV q (hStay x hx s hs)
    let l := ContinuousLinearMap.snd ℝ E ℝ
    have h := (l.hasFDerivAt (x:=q)).comp s ((Φ.derivative (x,0) s).hasFDerivAt)
    have hh : HasDerivAt (fun v=>(Φ.eval ((x,0),v)).2) (1:ℝ) s := by
      have hd := h.hasDerivAt
      change HasDerivAt (fun v=>(Φ.eval ((x,0),v)).2)
        ((1:ℝ)*(show E×ℝ from V.atPoint q).2) s at hd
      rw [hY,one_mul] at hd
      exact hd
    have hDiff := hh.sub (hasDerivAt_id s)
    change HasDerivAt g ((1:ℝ)-1) s at hDiff
    rwa [sub_self] at hDiff
  have hI0 : (0:ℝ)∈I := ⟨neg_lt_zero.mpr hε,by linarith⟩
  have hConst : g t=g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero
    (convex_Ioo (-ε) (1+ε)).isPreconnected
    (fun s hs=>(hgD s hs).differentiableAt.differentiableWithinAt)
    (fun s hs=>(hgD s hs).deriv) ht hI0
  have hg0 : g 0=0 := by dsimp [g]; rw [Φ.zero]; norm_num
  have hg1 : g t=0 := hConst.trans hg0
  exact sub_eq_zero.mp hg1

#print axioms model_time_segment_buffer
#print axioms exists_actual_model_protected_suspension
#print axioms exists_actual_protected_model_motion
end CannasHarness.Smooth.Ch10ActualProtectedLocalSuspension

