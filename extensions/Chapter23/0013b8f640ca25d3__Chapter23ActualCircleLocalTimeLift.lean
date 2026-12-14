import CannasHarness.Chapter23ActualCircleLocalReducedSmooth
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Cannas §23.2 original transition of local sections. Construct
the actual real time from the first chart on a genuine local
overlap, and use the literal circle quotient for uniqueness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000
noncomputable section
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleLocalTimeLift
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleSameCoordinateCharts
  Ch23CircleLocalReducedSmooth

/-- Multiplicative notation on the actual additive circle ℝ/Pℤ.
This is a type tag, not an assumed abstract orbit equivalence. -/
abbrev RealCircle (P : ℝ) := Multiplicative (AddCircle P)

def realTimeClass (P t : ℝ) : RealCircle P :=
  Multiplicative.ofAdd (t : AddCircle P)

/-- Two real times giving the same point under an actual free circle
action differ by exactly an integer multiple of the real period. -/
theorem actual_free_time_classes_iff {X : Type} (P : ℝ) [MulAction (RealCircle P) X]
    (x : X) (hf : ∀ g : RealCircle P, g • x = x → g = 1) (t r : ℝ) :
    realTimeClass P t • x = realTimeClass P r • x ↔ ∃ n : ℤ, t-r = n • P := by
  let A := realTimeClass P t
  let B := realTimeClass P r
  constructor
  · intro h
    have hh : (B⁻¹ * A) • x = x := by rw [mul_smul,h,inv_smul_smul]
    have hab : A = B := by
      calc
        A = B * (B⁻¹ * A) := by simp
        _ = B := by rw [hf _ hh,mul_one]
    have he : (t : AddCircle P) = (r : AddCircle P) := congrArg Multiplicative.toAdd hab
    have hz : ((t-r : ℝ) : AddCircle P) = 0 := by rw [AddCircle.coe_sub,he,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff P).mp hz
    exact ⟨n,hn.symm⟩
  · rintro ⟨n,hn⟩
    have hz : ((t-r : ℝ) : AddCircle P) = 0 :=
      (AddCircle.coe_eq_zero_iff P).mpr ⟨n,hn.symm⟩
    have he : (t : AddCircle P) = (r : AddCircle P) :=
      sub_eq_zero.mp ((AddCircle.coe_sub P t r).symm.trans hz)
    exact congrArg (fun z : AddCircle P ↦ (Multiplicative.ofAdd z : RealCircle P) • x) he

variable (P : ℝ) (μ : Amb → ℝ) [MulAction (RealCircle P) (ZeroFiber μ)]
  (flow : ℝ × Amb → Amb) (s₁ : Eta → Amb) (u₁ p₁ : Amb) (hp₁ : μ p₁ = 0)
  (h₁ : AdaptedLocalResult flow s₁ μ u₁ p₁)

local notation "π₀" => (q (G := RealCircle P) μ)
local notation "Z₁" => (levelSection μ flow s₁ u₁ p₁ hp₁ h₁)
local notation "σ₁" => (ambientSection μ flow s₁ u₁ p₁ h₁)
private def mkPoint (μ : Amb → ℝ) (p : Amb) (hp : μ p = 0) : ZeroFiber μ := ⟨p,hp⟩

local notation "point₁" => (mkPoint μ p₁ hp₁)

private theorem actual_parameter_pair_tendsto :
    Tendsto (paramsAtZero μ flow s₁ u₁ p₁ h₁) (𝓝 point₁) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ZeroFiber μ ↦ h₁.c x.val) point₁ :=
    (show ContinuousAt h₁.c ((point₁).val) from h₁.smooth_here.continuousAt).comp
      continuousAt_subtype_val
  have ht : ContinuousAt (paramsAtZero μ flow s₁ u₁ p₁ h₁) point₁ :=
    hc.fst.prodMk hc.snd.snd
  have he : paramsAtZero μ flow s₁ u₁ p₁ h₁ point₁ = 0 := by
    change ((h₁.c p₁).1,(h₁.c p₁).2.2) = 0
    rw [h₁.center]
    rfl
  exact he ▸ ht

private theorem first_section_is_original_zero_slice
    (hs : s₁ 0 = p₁) (hsc : ContinuousAt s₁ 0)
    (hId : (fun x : Amb ↦ flow (0,x)) =ᶠ[𝓝 p₁] id) :
    σ₁ =ᶠ[𝓝 (0 : Eta)] s₁ := by
  have hz : ContinuousAt (fun y : Eta ↦ ((0 : ℝ),y)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hz' : Tendsto (fun y : Eta ↦ ((0 : ℝ),y)) (𝓝 0) (𝓝 (0 : ℝ × Eta)) := hz
  have hs' : Tendsto s₁ (𝓝 0) (𝓝 p₁) := hs ▸ hsc
  exact (h₁.genuine_zero_inverse.comp_tendsto hz').trans (hId.comp_tendsto hs')

/-- A true representative neighborhood in the original zero level.
There the original ambient θ coordinate, not an arbitrary choice
of a real logarithm, transports the actual first quotient section
to the given original level point. -/
theorem exists_actual_time_neighborhood
    (κ₁ : OpenPartialHomeomorph (ActualQuotient (G := RealCircle P) μ) Eta)
    (s₀ : Eta → ZeroFiber μ)
    (hs : s₁ 0 = p₁) (hsc : ContinuousAt s₁ 0)
    (hId : (fun x : Amb ↦ flow (0,x)) =ᶠ[𝓝 p₁] id)
    (hκs : ∀ᶠ y : Eta in 𝓝 0, π₀ (s₀ y) ∈ κ₁.source ∧ κ₁ (π₀ (s₀ y)) = y)
    (hAct : (fun z : ℝ × Eta ↦ ((realTimeClass P z.1 • s₀ z.2 : ZeroFiber μ)).val)
      =ᶠ[𝓝 0] fun z ↦ flow (z.1,s₁ z.2))
    :
    ∃ V : Set (ZeroFiber μ), IsOpen V ∧ point₁ ∈ V ∧ ∀ x ∈ V,
      π₀ x ∈ κ₁.source ∧ x = realTimeClass P (h₁.c x.val).1 • Z₁ (κ₁ (π₀ x)) := by
  let f := paramsAtZero μ flow s₁ u₁ p₁ h₁
  have hf : Tendsto f (𝓝 point₁) (𝓝 0) := actual_parameter_pair_tendsto μ flow s₁ u₁ p₁ hp₁ h₁
  have hf₂ : Tendsto (Prod.snd ∘ f) (𝓝 point₁) (𝓝 0) :=
    (show Tendsto (Prod.snd : ℝ × Eta → Eta) (𝓝 0) (𝓝 0) from continuousAt_snd).comp hf
  have hr := actual_zero_point_recovers_sweep μ flow s₁ u₁ p₁ hp₁ h₁
  have hη := actual_eta_is_original_quotient_coordinate μ flow s₁ u₁ p₁ hp₁ h₁ (realTimeClass P) s₀ κ₁ hκs hAct
  have hSeg := first_section_is_original_zero_slice μ flow s₁ u₁ p₁ h₁ hs hsc hId
  have hS₀ : s₀ =ᶠ[𝓝 (0 : Eta)] Z₁ := by
    have hz : Tendsto (fun y : Eta ↦ ((0 : ℝ),y)) (𝓝 0) (𝓝 (0 : ℝ × Eta)) :=
      continuousAt_const.prodMk continuousAt_id
    have ht : Tendsto s₁ (𝓝 0) (𝓝 p₁) := hs ▸ hsc
    have hZ := (levelSection_actual_ambient μ flow s₁ u₁ p₁ hp₁ h₁).trans hSeg
    have hΓ : realTimeClass P 0 = 1 := rfl
    filter_upwards [hAct.comp_tendsto hz,hId.comp_tendsto ht,hZ] with y ha hi hz'
    apply Subtype.ext
    change ((realTimeClass P 0 • s₀ y : ZeroFiber μ)).val = flow (0,s₁ y) at ha
    rw [hΓ,one_smul] at ha
    exact ha.trans (hi.trans hz'.symm)
  have hF := hAct.comp_tendsto hf
  have hS := hS₀.comp_tendsto hf₂
  have hnear : ∀ᶠ x : ZeroFiber μ in 𝓝 point₁,
      π₀ x ∈ κ₁.source ∧ x = realTimeClass P (h₁.c x.val).1 • Z₁ (κ₁ (π₀ x)) := by
    filter_upwards [hr,hη,hF,hS] with x hx hq hPhi hsec
    refine ⟨hq.1, ?_⟩
    have hy : (f x).2 = κ₁ (π₀ x) := hq.2
    rw [← hy]
    apply Subtype.ext
    change x.val = ((realTimeClass P (f x).1 • Z₁ (f x).2 : ZeroFiber μ)).val
    change ((realTimeClass P (f x).1 • s₀ (f x).2 : ZeroFiber μ)).val =
      flow ((f x).1,s₁ (f x).2) at hPhi
    change s₀ (f x).2 = Z₁ (f x).2 at hsec
    rw [← hsec,hPhi]
    exact hx.symm
  obtain ⟨V,hV,hOpen,hP⟩ := mem_nhds_iff.mp hnear
  exact ⟨V,hOpen,hP,hV⟩

variable (s₂ : Eta → Amb) (u₂ p₂ : Amb) (hp₂ : μ p₂ = 0)
  (h₂ : AdaptedLocalResult flow s₂ μ u₂ p₂)
  (κ₁ κ₂ : OpenPartialHomeomorph (ActualQuotient (G := RealCircle P) μ) Eta)

local notation "Z₂" => (levelSection μ flow s₂ u₂ p₂ hp₂ h₂)
local notation "σ₂" => (ambientSection μ flow s₂ u₂ p₂ h₂)
local notation "point₂" => (mkPoint μ p₂ hp₂)
local notation "T" => (κ₁.symm.trans κ₂)
local notation "y₀" => (κ₁ (π₀ point₂))

/-- The genuine candidate time, read from the original first chart
on the actual second section at the actual quotient transition. -/
def localOverlapTime (y : Eta) : ℝ := (h₁.c (σ₂ (T y))).1

private theorem level_two_continuous_at_center : ContinuousAt Z₂ 0 := by
  apply (Topology.IsInducing.subtypeVal.continuousAt_iff).2
  have he := levelSection_actual_ambient μ flow s₂ u₂ p₂ hp₂ h₂
  exact (ambientSection_smooth μ flow s₂ u₂ p₂ h₂).continuousAt.congr_of_eventuallyEq he

/-- The original nearby change of section has a genuine local
smooth lift. Its value is the first actual θ coordinate, and every
other time giving the same original point differs by an integer
period when this actual action is free. The second representative
must lie in the actual first neighborhood; no global lift is used. -/
theorem actual_local_overlap_time_lift
    (V : Set (ZeroFiber μ)) (hV : IsOpen V) (hP : point₂ ∈ V)
    (hLocal : ∀ x ∈ V, π₀ x ∈ κ₁.source ∧
      x = realTimeClass P (h₁.c x.val).1 • Z₁ (κ₁ (π₀ x)))
    (hRight₂ : ∀ᶠ η : Eta in 𝓝 0, π₀ (Z₂ η) ∈ κ₂.source ∧ κ₂ (π₀ (Z₂ η)) = η)
    (hFirst : ContDiffAt ℝ ∞ h₁.c p₂)
    (hT : ContDiffAt ℝ ∞ T y₀)
    (hFree : ∀ y : Eta, ∀ g : RealCircle P, g • Z₁ y = Z₁ y → g = 1) :
    ContDiffAt ℝ ∞ (localOverlapTime P μ flow s₁ u₁ p₁ h₁ s₂ u₂ p₂ h₂ κ₁ κ₂) y₀ ∧
    ∃ U : Set Eta, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ (T).source ∧ ∀ y ∈ U,
      let τ := localOverlapTime P μ flow s₁ u₁ p₁ h₁ s₂ u₂ p₂ h₂ κ₁ κ₂ y
      Z₂ (T y) = realTimeClass P τ • Z₁ y ∧
      ∀ r : ℝ, Z₂ (T y) = realTimeClass P r • Z₁ y ↔ ∃ n : ℤ, r-τ = n • P := by
  have hq1 : π₀ point₂ ∈ κ₁.source := (hLocal _ hP).1
  have hx₂center : Z₂ 0 = point₂ := levelSection_center μ flow s₂ u₂ p₂ hp₂ h₂
  have hq2 : π₀ point₂ ∈ κ₂.source ∧ κ₂ (π₀ point₂) = 0 := by
    have he := hRight₂.self_of_nhds
    rwa [hx₂center] at he
  have hT0 : T y₀ = 0 := by
    change κ₂ (κ₁.symm (κ₁ (π₀ point₂))) = 0
    rw [κ₁.left_inv hq1,hq2.2]
  have hSource : y₀ ∈ (T).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨κ₁.map_source hq1, ?_⟩
    change κ₁.symm (κ₁ (π₀ point₂)) ∈ κ₂.source
    rw [κ₁.left_inv hq1]
    exact hq2.1
  let X := (Z₂ : Eta → ZeroFiber μ) ∘ (T : Eta → Eta)
  have hAt : X y₀ = point₂ := by change Z₂ (T y₀) = _; rw [hT0,hx₂center]
  have hCt : ContinuousAt X y₀ := by
    have hZ : ContinuousAt Z₂ (T y₀) := by
      rw [hT0]
      exact level_two_continuous_at_center μ flow s₂ u₂ p₂ hp₂ h₂
    exact hZ.comp hT.continuousAt
  have hNeedV : ∀ᶠ y in 𝓝 y₀, X y ∈ V := hCt.preimage_mem_nhds (hV.mem_nhds (hAt.symm ▸ hP))
  have hTend : Tendsto (T : Eta → Eta) (𝓝 y₀) (𝓝 0) := hT0 ▸ hT.continuousAt
  have hSecTwo : ContDiffAt ℝ ∞ σ₂ (T y₀) := by
    rw [hT0]
    exact ambientSection_smooth μ flow s₂ u₂ p₂ h₂
  have hsv : (σ₂ ∘ (T : Eta → Eta)) y₀ = p₂ := by
    change σ₂ (T y₀) = p₂
    rw [hT0,ambientSection_center μ flow s₂ u₂ p₂ h₂]
  have hActualTime : ContDiffAt ℝ ∞
      (localOverlapTime P μ flow s₁ u₁ p₁ h₁ s₂ u₂ p₂ h₂ κ₁ κ₂) y₀ := by
    have hF : ContDiffAt ℝ ∞ h₁.c ((σ₂ ∘ (T : Eta → Eta)) y₀) := hsv.symm ▸ hFirst
    exact (hF.comp y₀ (hSecTwo.comp y₀ hT)).fst
  have hR := hTend.eventually hRight₂
  have hVal := (levelSection_actual_ambient μ flow s₂ u₂ p₂ hp₂ h₂).comp_tendsto hTend
  have hNear : ∀ᶠ y in 𝓝 y₀, y ∈ (T).source ∧
      let τ := localOverlapTime P μ flow s₁ u₁ p₁ h₁ s₂ u₂ p₂ h₂ κ₁ κ₂ y
      Z₂ (T y) = realTimeClass P τ • Z₁ y ∧
      ∀ r : ℝ, Z₂ (T y) = realTimeClass P r • Z₁ y ↔ ∃ n : ℤ, r-τ = n • P := by
    filter_upwards [(T).open_source.mem_nhds hSource,hNeedV,hR,hVal] with y hy hxy hqy hv
    have h1 : y ∈ κ₁.target := (show y ∈ κ₁.symm.source ∩ κ₁.symm ⁻¹' κ₂.source from hy).1
    have h2 : κ₁.symm y ∈ κ₂.source :=
      (show y ∈ κ₁.symm.source ∩ κ₁.symm ⁻¹' κ₂.source from hy).2
    have heq : π₀ (X y) = κ₁.symm y := by
      have he : κ₂ (π₀ (X y)) = κ₂ (κ₁.symm y) := hqy.2
      exact (κ₂.left_inv hqy.1).symm.trans
        ((congrArg (κ₂.symm : Eta → ActualQuotient (G := RealCircle P) μ) he).trans (κ₂.left_inv h2))
    have hq : κ₁ (π₀ (X y)) = y := by rw [heq,κ₁.right_inv h1]
    have hloc := (hLocal (X y) hxy).2
    change (X y).val = σ₂ (T y) at hv
    rw [hq,hv] at hloc
    refine ⟨hy,hloc,fun r ↦ ?_⟩
    change (X y = realTimeClass P r • Z₁ y) ↔ ∃ n : ℤ,
      r - (h₁.c (σ₂ (T y))).1 = n • P
    have hPeriod := actual_free_time_classes_iff P (Z₁ y) (hFree y) r (h₁.c (σ₂ (T y))).1
    exact ⟨fun hEq ↦ hPeriod.mp (hEq.symm.trans hloc),
      fun hEq ↦ hloc.trans (hPeriod.mpr hEq).symm⟩
  obtain ⟨U,hU,hOpen,hyU⟩ := mem_nhds_iff.mp hNear
  exact ⟨hActualTime,U,hOpen,hyU,fun y hy ↦ (hU hy).1,fun y hy ↦ (hU hy).2⟩

#print axioms actual_free_time_classes_iff
#print axioms exists_actual_time_neighborhood
#print axioms actual_local_overlap_time_lift
end CannasHarness.Ch23CircleLocalTimeLift
