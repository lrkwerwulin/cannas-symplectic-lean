import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! The exact topological collar supplied by an actual locally defined
moment-normal translation flow (Cannas Lemma 30.6, p.193/PDF 201 b005).
No collar is assumed; the inverse explicitly flows backward by the
actual moment value. This isolates the ambient ODE construction. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
noncomputable section
open Set
namespace NativeDHTranslationFlowCollar

variable {M : Type*} [TopologicalSpace M]

abbrev ZeroLevel (μ : M → ℝ) : Set M := {x | μ x = 0}
abbrev Strip (μ : M → ℝ) (a : ℝ) : Set M := {x | |μ x| < a}
abbrev TimeBand (ρ : ℝ) : Set ℝ := Ioo (-(ρ/2)) (ρ/2)

/-- Domain on which the entire translated moment segment stays in range. -/
def FlowDomain (μ : M → ℝ) (ρ : ℝ) : Set (ℝ × M) := {q | |μ q.2| + |q.1| < ρ}

/-- Actual local flow laws, preserving the exact normalization dμ(V)=1
after integration, only inside the required open time-space tube. -/
structure NormalizedLocalFlow (μ : M → ℝ) (ρ : ℝ) where
  flow : ℝ × M → M
  cont : ContinuousOn flow (FlowDomain μ ρ)
  at_zero : ∀ x, (0,x) ∈ FlowDomain μ ρ → flow (0,x) = x
  trans : ∀ (s t : ℝ) (x : M),
    (t,x) ∈ FlowDomain μ ρ → (s, flow (t,x)) ∈ FlowDomain μ ρ →
    (s+t,x) ∈ FlowDomain μ ρ → flow (s,flow (t,x)) = flow (s+t,x)
  moment : ∀ (t : ℝ) (x : M), (t,x) ∈ FlowDomain μ ρ → μ (flow (t,x)) = μ x+t

private theorem timeBand_iff {ρ t : ℝ} : t ∈ TimeBand ρ ↔ |t| < ρ/2 := abs_lt.symm

variable {μ : M → ℝ} {ρ : ℝ} (A : NormalizedLocalFlow μ ρ) (hρ : 0 < ρ)

omit [TopologicalSpace M] in
include hρ in
private theorem flow_from_zero_valid (p : ZeroLevel μ × TimeBand ρ) :
    ((p.2 : ℝ),(p.1 : M)) ∈ FlowDomain μ ρ := by
  have ht := timeBand_iff.mp p.2.property
  have hp : μ (p.1 : M) = 0 := p.1.property
  show |μ (p.1 : M)| + |(p.2 : ℝ)| < ρ
  rw [hp,abs_zero,zero_add]
  linarith

omit [TopologicalSpace M] in
private theorem flow_from_strip_valid (p : Strip μ (ρ/2)) :
    (-μ (p : M),(p : M)) ∈ FlowDomain μ ρ := by
  have hp : |μ (p : M)| < ρ/2 := p.property
  show |μ (p : M)| + |-μ (p : M)| < ρ
  rw [abs_neg]
  linarith

/-- Forwards: follow the true normalized trajectory from zero for the
given (signed) time. -/
def flowCollarForward (p : ZeroLevel μ × TimeBand ρ) : Strip μ (ρ/2) :=
  ⟨A.flow (p.2,p.1),by
    have hm := A.moment (p.2 : ℝ) (p.1 : M) (flow_from_zero_valid hρ p)
    have h0 : μ (p.1 : M) = 0 := p.1.property
    rw [h0,zero_add] at hm
    show |μ (A.flow (p.2,p.1))| < ρ/2
    rw [hm]
    exact timeBand_iff.mp p.2.property⟩

/-- Backwards: follow the same trajectory for minus the moment value,
and keep the original real value as the product coordinate. -/
def flowCollarBackward (p : Strip μ (ρ/2)) : ZeroLevel μ × TimeBand ρ :=
  (⟨A.flow (-μ p,p),by
      show μ (A.flow (-μ p,p)) = 0
      rw [A.moment _ _ (flow_from_strip_valid p),add_neg_cancel]⟩,
    ⟨μ p,timeBand_iff.mpr p.property⟩)

theorem flowCollar_readout (p : ZeroLevel μ × TimeBand ρ) :
    μ (flowCollarForward A hρ p : M) = (p.2 : ℝ) := by
  have hm := A.moment (p.2 : ℝ) (p.1 : M) (flow_from_zero_valid hρ p)
  change μ (A.flow ((p.2 : ℝ),(p.1 : M))) = (p.2 : ℝ)
  simpa only [show μ (p.1 : M) = 0 from p.1.property,zero_add] using hm

private theorem backward_forward (p : ZeroLevel μ × TimeBand ρ) :
    flowCollarBackward A (flowCollarForward A hρ p) = p := by
  let t : ℝ := p.2
  let x : M := p.1
  let y := flowCollarForward A hρ p
  have hy : μ (y : M) = t := flowCollar_readout A hρ p
  have hF : (t,x) ∈ FlowDomain μ ρ := flow_from_zero_valid hρ p
  have hB : (-t,A.flow (t,x)) ∈ FlowDomain μ ρ := by
    exact (congrArg Neg.neg hy) ▸ flow_from_strip_valid y
  have h0 : (0,x) ∈ FlowDomain μ ρ := by
    simpa only [FlowDomain,mem_setOf_eq,show μ x = 0 from p.1.property,abs_zero,add_zero] using hρ
  have h : A.flow (-t,A.flow (t,x)) = x := by
    calc
      _ = A.flow (-t+t,x) := A.trans (-t) t x hF hB ((neg_add_cancel t).symm ▸ h0)
      _ = x := by rw [neg_add_cancel,A.at_zero x h0]
  apply Prod.ext
  · apply Subtype.ext
    show A.flow (-μ (y : M),A.flow (t,x)) = x
    simpa only [hy] using h
  · exact Subtype.ext hy

private theorem forward_backward (p : Strip μ (ρ/2)) :
    flowCollarForward A hρ (flowCollarBackward A p) = p := by
  let x : M := p
  let t : ℝ := μ x
  let z := flowCollarBackward A p
  have hF : (-t,x) ∈ FlowDomain μ ρ := flow_from_strip_valid p
  have hB : (t,A.flow (-t,x)) ∈ FlowDomain μ ρ := flow_from_zero_valid hρ z
  have h0 : (0,x) ∈ FlowDomain μ ρ := by
    have hx : |t| < ρ/2 := p.property
    show |t| + |(0 : ℝ)| < ρ
    rw [abs_zero,add_zero]
    linarith
  apply Subtype.ext
  change A.flow (t,A.flow (-t,x)) = x
  calc
    _ = A.flow (t + -t,x) := A.trans t (-t) x hF hB ((add_neg_cancel t).symm ▸ h0)
    _ = x := by rw [add_neg_cancel,A.at_zero x h0]

/-- The exact saturated product collar and its explicit inverse from
a genuine normalized local flow. No extra properness is needed once
the provided flow already covers the entire indicated moment tube. -/
def flowCollarHomeomorph (hμ : Continuous μ) :
    (ZeroLevel μ × TimeBand ρ) ≃ₜ Strip μ (ρ/2) where
  toFun := flowCollarForward A hρ
  invFun := flowCollarBackward A
  left_inv := backward_forward A hρ
  right_inv := forward_backward A hρ
  continuous_toFun := by
    have hpair : Continuous (fun p : ZeroLevel μ × TimeBand ρ ↦ ((p.2 : ℝ),(p.1 : M))) :=
      (continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
    exact (A.cont.comp_continuous hpair (flow_from_zero_valid hρ)).subtype_mk _
  continuous_invFun := by
    have hm : Continuous (fun p : Strip μ (ρ/2) ↦ μ (p : M)) := hμ.comp continuous_subtype_val
    have hf := A.cont.comp_continuous (hm.neg.prodMk continuous_subtype_val) flow_from_strip_valid
    exact (hf.subtype_mk _).prodMk (hm.subtype_mk _)

include hρ in
theorem flowCollar_fixes_zero (x : ZeroLevel μ) (hμ : Continuous μ) :
    ((flowCollarHomeomorph A hρ hμ (x,⟨0,timeBand_iff.mpr (by
      rw [abs_zero]
      linarith)⟩)) : M) = x := by
  change A.flow (0,(x : M)) = x
  have hm : μ (x : M) = 0 := x.property
  apply A.at_zero
  show |μ (x : M)| + |(0 : ℝ)| < ρ
  simpa only [hm,abs_zero,zero_add] using hρ

end NativeDHTranslationFlowCollar
