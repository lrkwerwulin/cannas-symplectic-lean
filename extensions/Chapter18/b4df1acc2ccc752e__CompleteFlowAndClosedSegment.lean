import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! Cannas Lemma 18.11, print p.110: chart-constructed unit-time
segments are initially known only with derivatives within the
closed interval, whereas the genuinely selected complete curves
have ordinary derivatives. Glue in the complete curve on the left
to obtain a true neighborhood at 0, and then use the existing
boundaryless manifold uniqueness and Hausdorff continuity. The
terminal endpoint is also included. Signed rescaling is native. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch18CompleteFlowSegment

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private def speed (Y : (x : M) → TangentSpace IE x) (x : M) : ℝ →L[ℝ] E :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (show E from Y x)

/-- Time rescaling of the actual global chosen curve, even for a
negative or zero elapsed time. -/
theorem integralCurve_comp_timeMul
    (Y : (x : M) → TangentSpace IE x) (γ : ℝ → M)
    (hγ : IsMIntegralCurve (I := IE) γ Y) (a : ℝ) :
    IsMIntegralCurve (I := IE) (fun t : ℝ => γ (a*t)) (fun x => a • Y x) := by
  intro t
  have ht : HasFDerivAt (fun s : ℝ => a*s)
      (a • ContinuousLinearMap.id ℝ ℝ) t := by
    let l : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
    have he : (l : ℝ → ℝ) = fun s => a*s := by funext s; rfl
    rw [← he]
    exact l.hasFDerivAt
  have h := (hγ (a*t)).comp t ht.hasMFDerivAt
  have hD : (speed Y (γ (a*t))).comp (a • ContinuousLinearMap.id ℝ ℝ) =
      speed (fun x => a • Y x) (γ (a*t)) := by
    apply ContinuousLinearMap.ext
    intro r
    change (a*r) • (show E from Y (γ (a*t))) =
      r • (a • (show E from Y (γ (a*t))))
    rw [smul_smul,mul_comm]
  exact (congrArg (fun A : ℝ →L[ℝ] E =>
    HasMFDerivAt IR IE (fun t : ℝ => γ (a*t)) t A) hD).mp h

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- An actual closed unit segment agreeing with a complete curve at
the left endpoint agrees at every time including the right endpoint. -/
theorem closedSegment_eq_completeCurve
    (Y : (x : M) → TangentSpace IE x)
    (hY : ContMDiff IE 𝓘(ℝ,E).tangent 1 (fun x => (⟨x,Y x⟩ : TangentBundle IE M)))
    (β γ : ℝ → M)
    (hβ : IsMIntegralCurveOn (I := IE) β Y (Icc (0 : ℝ) 1))
    (hγ : IsMIntegralCurve (I := IE) γ Y)
    (hinit : β 0 = γ 0) :
    EqOn β γ (Icc (0 : ℝ) 1) := by
  let δ : ℝ → M := fun t => if t < 0 then γ t else β t
  have hpos : EqOn δ β (Ici (0 : ℝ)) := by
    intro t ht
    exact if_neg (not_lt.mpr ht)
  have hneg : EqOn δ γ (Iic (0 : ℝ)) := by
    intro t ht
    rcases lt_or_eq_of_le (Set.mem_Iic.mp ht) with h|h
    · exact if_pos h
    · subst t
      exact (hpos (Set.mem_Ici.mpr (le_refl (0 : ℝ)))).trans hinit
  have hδ₀ : δ 0 = γ 0 := hneg (Set.mem_Iic.mpr (le_refl (0 : ℝ)))
  have hδβ : δ 0 = β 0 := hpos (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
  let D₀ : TangentSpace IR (0 : ℝ) →L[ℝ] TangentSpace IE (δ 0) := by
    change ℝ →L[ℝ] E
    exact speed Y (δ 0)
  have hL : HasMFDerivWithinAt IR IE δ (Iic (0 : ℝ)) (0 : ℝ) D₀ := by
    have h := (hγ 0).hasMFDerivWithinAt (s := Iic (0 : ℝ))
    exact (h.congr_mono (fun t ht => hneg ht) hδ₀ subset_rfl).congr_mfderiv
      (congrArg (speed Y) hδ₀.symm)
  have hR : HasMFDerivWithinAt IR IE δ (Icc (0 : ℝ) 1) (0 : ℝ) D₀ := by
    have h := hβ 0 ⟨le_rfl,zero_le_one⟩
    exact (h.congr_mono (fun t ht => hpos ht.1) hδβ subset_rfl).congr_mfderiv
      (congrArg (speed Y) hδβ.symm)
  have hU : Iic (0 : ℝ) ∪ Icc 0 1 = Iic 1 := by
    ext t
    constructor
    · rintro (h|h)
      · exact Set.mem_Iic.mpr ((Set.mem_Iic.mp h).trans zero_le_one)
      · exact h.2
    · intro h
      by_cases ht : t ≤ 0
      · exact Or.inl (Set.mem_Iic.mpr ht)
      · exact Or.inr ⟨(le_of_not_ge ht),Set.mem_Iic.mp h⟩
  have hzero : HasMFDerivAt IR IE δ (0 : ℝ) D₀ := by
    have H := hL.union hR
    rw [hU] at H
    exact H.hasMFDerivAt (Iic_mem_nhds zero_lt_one)
  have hδ : IsMIntegralCurveOn (I := IE) δ Y (Ioo (-1 : ℝ) 1) := by
    intro t ht
    rcases lt_trichotomy t 0 with hneg'|rfl|hpos'
    · have hE : δ =ᶠ[𝓝 t] γ := by
        filter_upwards [Iio_mem_nhds hneg'] with s hs
        exact hneg (Set.mem_Iic.mpr (Set.mem_Iio.mp hs).le)
      exact ((hγ t).congr_of_eventuallyEq hE).hasMFDerivWithinAt.congr_mfderiv
        (congrArg (speed Y) hE.self_of_nhds.symm)
    · exact hzero.hasMFDerivWithinAt
    · have hb := hβ t ⟨hpos'.le,ht.2.le⟩
      have hE : δ =ᶠ[𝓝 t] β := by
        filter_upwards [Ioi_mem_nhds hpos'] with s hs
        exact hpos (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le)
      have h := hb.hasMFDerivAt (Icc_mem_nhds hpos' ht.2)
      exact (h.congr_of_eventuallyEq hE).hasMFDerivWithinAt.congr_mfderiv
        (congrArg (speed Y) hE.self_of_nhds.symm)
  have hAgree := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 from ⟨neg_lt_zero.mpr zero_lt_one,zero_lt_one⟩)
    hY hδ (hγ.isMIntegralCurveOn _) hδ₀
  have hOpen : EqOn β γ (Ioo (0 : ℝ) 1) := by
    intro t ht
    exact (hpos (Set.mem_Ici.mpr ht.1.le)).symm.trans (hAgree ⟨(neg_lt_zero.mpr zero_lt_one).trans ht.1,ht.2⟩)
  exact hOpen.of_subset_closure hβ.continuousOn hγ.continuous.continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])

end CannasHarness.Smooth.Ch18CompleteFlowSegment
