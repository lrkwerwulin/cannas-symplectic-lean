import CannasHarness.Chapter07CompactBackgroundUniformization
import CannasHarness.Chapter07ActualCompleteClock
import CannasHarness.Chapter06TimeSectionSuspension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07NoncompactTimeIntegration
open Ch07CompactBackgroundUniformization Ch07ActualCompleteClock Ch06TimeSectionSuspension
open Ch06SuspendedFlowReadout Ch06GrayTimeCutoff
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => ModelWithCorners.prod IR IE
local notation "IP" => 𝓘(ℝ,ℝ×E)
local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (ℝ×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The actual zero-clock perturbation plus the genuine spatially
constant clock is native smooth; the clock itself need NOT have
compact spatial support. -/
theorem fullSuspension_smooth (W : ℝ→(x : M)→TangentSpace IE x)
    (hZ : ContMDiff IP (IP).tangent ∞
      (fun z : ℝ×M=>(⟨z,(0,show E from W z.1 z.2)⟩ : TangentBundle IP (ℝ×M)))) :
    ContMDiff IP (IP).tangent ∞
      (fun z : ℝ×M=>(⟨z,suspended clockCutoff W z⟩ : TangentBundle IP (ℝ×M))) := by
  have ha : ContMDiff IS IR ∞ (fun z : ℝ×M=>clockCutoff z.1) :=
    clock_smooth.contMDiff.comp contMDiff_fst
  have h0 : ContMDiff IS (IE).tangent ∞
      (fun z : ℝ×M=>(⟨z.2,0⟩ : TangentBundle IE M)) :=
    (contMDiff_zeroSection ℝ (TangentSpace IE)).comp contMDiff_snd
  have hB := suspended_smooth (fun z : ℝ×M=>clockCutoff z.1)
    (fun _ x=>(0 : TangentSpace IE x)) ha h0
  have h := hB.add_section hZ
  change ContMDiff IP (IP).tangent ∞
    (fun z : ℝ×M=>(⟨z,(clockCutoff z.1,(0 : E))+(0,show E from W z.1 z.2)⟩ :
      TangentBundle IP (ℝ×M))) at h
  have heq :
      (fun z : ℝ×M=>(⟨z,(clockCutoff z.1,(0 : E))+(0,show E from W z.1 z.2)⟩ :
        TangentBundle IP (ℝ×M)))=
      (fun z : ℝ×M=>(⟨z,suspended clockCutoff W z⟩ : TangentBundle IP (ℝ×M))) := by
    funext z
    apply congrArg (fun v : ℝ×E=>(⟨z,v⟩ : TangentBundle IP (ℝ×M)))
    apply Prod.ext
    · exact add_zero _
    · exact zero_add _
  rw [heq] at h
  exact h

/-- ACTUAL global integrating isotopy for a genuine compact-spatial
and compact-time native field on a possibly NONCOMPACT M. The
complete scalar clock, full native local germs, common local time,
complete suspended flow and projected inverse maps are internally
constructed. Every all-time spatial zero is fixed for all real times. -/
theorem exists_spatially_compact_time_isotopy
    (W : ℝ→(x : M)→TangentSpace IE x)
    (hZ : ContMDiff IP (IP).tangent ∞
      (fun z : ℝ×M=>(⟨z,(0,show E from W z.1 z.2)⟩ : TangentBundle IP (ℝ×M))))
    (K : Set M) (hK : IsCompact K)
    (hSpace : ∀ x∉K,∀ t : ℝ,W t x=0)
    (hTime : ∀ t∉Icc (-2 : ℝ) 3,∀ x : M,W t x=0) :
    ∃ ρ : Isotopy E M,
      (∀ t∈Ioo (-1 : ℝ) 2,∀ x : M,
        mfderiv IR IE (fun s : ℝ=>ρ.atTime s x) t (1 : ℝ)=W t (ρ.atTime t x)) ∧
      ∀ x : M,(∀ t : ℝ,W t x=0) → ∀ t : ℝ,ρ.atTime t x=x := by
  obtain ⟨C,hC,_⟩ := exists_actual_complete_clock
  have hY := fullSuspension_smooth W hZ
  let V : SmoothVectorField (ℝ×E) (ℝ×M) := ⟨suspended clockCutoff W,hY⟩
  let L : Set (ℝ×M) := Icc (-2 : ℝ) 3×ˢK
  have hL : IsCompact L := isCompact_Icc.prod hK
  let B : ℝ×(ℝ×M)→ℝ×M := fun q=>(C.atTime q.1 q.2.1,q.2.2)
  have hB : ContMDiff ((IR).prod IP) IP ∞ B := clock_background_smooth C
  have hB0 (z : ℝ×M) : B (0,z)=z := Prod.ext (C.starts z.1) rfl
  have hBCurve (z : ℝ×M) (hz : z∉L) :
      IsMIntegralCurve (I := IP) (fun s=>B (s,z)) V.atPoint := by
    by_cases hx : z.2∈K
    · have hu : z.1∉Icc (-2 : ℝ) 3 := fun ht=>hz ⟨ht,hx⟩
      have hv : V.atPoint z=0 := by
        change (clockCutoff z.1,show E from W z.1 z.2)=((0 : ℝ),(0 : E))
        exact Prod.ext (clock_zero hu) (hTime z.1 hu z.2)
      have hEq : (fun s : ℝ=>B (s,z))=(fun _ : ℝ=>z) := by
        funext s
        exact Prod.ext (clock_flow_stationary C hC z.1 hu s) rfl
      rw [hEq]
      exact isMIntegralCurve_const (I := IP) hv
    · exact clock_product_curve C hC W z.2 (fun t=>hSpace z.2 hx t) z.1
  obtain ⟨Φ,hΦ,hGrp⟩ := global_native_flow_of_compactBackground V L hL B hB hB0 hBCurve
  have hFirst (s u : ℝ) (x : M) : (Φ.atTime s (u,x)).1=C.atTime s u := by
    have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (clock_native_smooth.of_le (by simp))
      (fst_curve clockCutoff W (hΦ (u,x))) (hC u) (by
        rw [Φ.starts,C.starts])
    exact congrFun h s
  have hClock (t u : ℝ) (x y : M) : (Φ.atTime t (u,x)).1=(Φ.atTime t (u,y)).1 :=
    (hFirst t u x).trans (hFirst t u y).symm
  obtain ⟨ρ,hρ⟩ := project_isotopy Φ hGrp hClock
  refine ⟨ρ,?_,?_⟩
  · intro t ht x
    have hEq : (fun s : ℝ=>ρ.atTime s x)=(fun s : ℝ=>(Φ.atTime s (0,x)).2) :=
      funext (fun s=>hρ s x)
    rw [hEq]
    have hv := snd_curve_velocity clockCutoff W (hΦ (0,x)) t
    rw [hFirst t 0 x,clock_flow_from_zero_real C hC t ht] at hv
    exact hv.trans (congrArg (W t) (hρ t x).symm)
  · intro x hx t
    have hBg := clock_product_curve C hC W x hx 0
    have hEq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hY.of_le (by simp)) (hΦ (0,x)) hBg (by rw [Φ.starts,C.starts])
    rw [hρ t x]
    exact congrArg Prod.snd (congrFun hEq t)

#print axioms fullSuspension_smooth
#print axioms exists_spatially_compact_time_isotopy
end CannasHarness.Smooth.Ch07NoncompactTimeIntegration
