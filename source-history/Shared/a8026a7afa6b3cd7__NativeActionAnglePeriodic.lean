import CannasHarness.NativeActionAngleSmooth
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Instances.ZMultiples

noncomputable section
open Set Topology Filter
open scoped ContDiff NNReal

namespace CannasHarness.NativeDelzant

/-- The real argument chosen on the actual period-one circle minus its cut. -/
def phaseWindow (c : ℝ) : OpenPartialHomeomorph ℝ (AddCircle (1 : ℝ)) :=
  AddCircle.openPartialHomeomorphCoe 1 c

def angleWindow {n : ℕ} (c : Fin n → ℝ) :
    OpenPartialHomeomorph (Fin n → ℝ) (NativeTorus n) :=
  OpenPartialHomeomorph.pi (fun i => phaseWindow (c i))

theorem angleWindow_apply {n : ℕ} (c a : Fin n → ℝ) (i : Fin n) :
    angleWindow c a i = (a i : AddCircle (1 : ℝ)) := rfl

theorem angleWindow_source {n : ℕ} (c a : Fin n → ℝ) :
    a ∈ (angleWindow c).source ↔ ∀ i, c i < a i ∧ a i < c i + 1 := by
  change (∀ i, i ∈ (univ : Set (Fin n)) → a i ∈ Ioo (c i) (c i + 1)) ↔ _
  simp

theorem angleWindow_center_source {n : ℕ} (a : Fin n → ℝ) :
    a ∈ (angleWindow (fun i => a i - 1 / 2)).source := by
  rw [angleWindow_source]
  intro i
  constructor <;> linarith

theorem angleWindow_targets_cover {n : ℕ} (q : NativeTorus n) :
    ∃ c : Fin n → ℝ, q ∈ (angleWindow c).target := by
  let a : Fin n → ℝ := fun i => (AddCircle.equivIco (1 : ℝ) 0 (q i)).val
  let c : Fin n → ℝ := fun i => a i - 1 / 2
  have h := (angleWindow c).map_source (angleWindow_center_source a)
  have e : angleWindow c a = q := funext fun i => AddCircle.coe_equivIco
  exact ⟨c, e ▸ h⟩

/-- Compare two genuine argument choices on an overlap. The integer shift
is constant on some neighborhood of the input, not just pointwise integer. -/
theorem phaseWindow_transition_eventually_translate (c d a : ℝ)
    (ha : a ∈ (phaseWindow c).source)
    (hb : phaseWindow c a ∈ (phaseWindow d).target) :
    ∃ k : ℤ, (fun t : ℝ => (phaseWindow d).symm (phaseWindow c t))
      =ᶠ[𝓝 a] (fun t : ℝ => t + (k : ℝ)) := by
  let y := (phaseWindow d).symm (phaseWindow c a)
  have hy : y ∈ (phaseWindow d).source := (phaseWindow d).map_target hb
  have he : (y : AddCircle (1 : ℝ)) = (a : AddCircle (1 : ℝ)) :=
    (phaseWindow d).right_inv hb
  have hz : ((y - a : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, he, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  have hk' : y = a + (k : ℝ) := by
    rw [zsmul_eq_mul, mul_one] at hk
    linarith
  refine ⟨k, ?_⟩
  have hc : ∀ᶠ t : ℝ in 𝓝 a, t ∈ (phaseWindow c).source :=
    (phaseWindow c).open_source.mem_nhds ha
  have hs : ∀ᶠ t : ℝ in 𝓝 a, t + (k : ℝ) ∈ (phaseWindow d).source := by
    have h := (phaseWindow d).open_source.mem_nhds (hk' ▸ hy)
    exact (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds h
  have hk0 : (((k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨k, by simp [zsmul_eq_mul]⟩
  filter_upwards [hs, hc] with t ht _
  have hquo : phaseWindow d (t + (k : ℝ)) = phaseWindow c t := by
    change ((t + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, hk0, add_zero]
  rw [← hquo, (phaseWindow d).left_inv ht]

theorem phaseWindow_transition_contDiffAt (c d a : ℝ)
    (ha : a ∈ (phaseWindow c).source)
    (hb : phaseWindow c a ∈ (phaseWindow d).target) :
    ContDiffAt ℝ ∞ (fun t : ℝ => (phaseWindow d).symm (phaseWindow c t)) a := by
  obtain ⟨k, hk⟩ := phaseWindow_transition_eventually_translate c d a ha hb
  exact (contDiffAt_id.add contDiffAt_const : ContDiffAt ℝ ∞
    (fun t : ℝ => t + (k : ℝ)) a).congr_of_eventuallyEq hk

/-- All finite torus argument-window transitions use the genuine quotient
and are smooth on their real-coordinate overlap. -/
theorem angleWindow_transition_contDiffAt {n : ℕ} (c d a : Fin n → ℝ)
    (ha : a ∈ (angleWindow c).source)
    (hb : angleWindow c a ∈ (angleWindow d).target) :
    ContDiffAt ℝ ∞ (fun t : Fin n → ℝ => (angleWindow d).symm (angleWindow c t)) a := by
  apply contDiffAt_pi.mpr
  intro i
  have h₁ : a i ∈ (phaseWindow (c i)).source := ha i (mem_univ i)
  have h₂ : phaseWindow (c i) (a i) ∈ (phaseWindow (d i)).target := hb i (mem_univ i)
  exact (phaseWindow_transition_contDiffAt (c i) (d i) (a i) h₁ h₂).comp a
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.contDiffAt

theorem momentAngleWindow_transition_contDiffAt {n : ℕ} (c d : Fin n → ℝ)
    (x : RealAngleLift n) (ha : x.2 ∈ (angleWindow c).source)
    (hb : angleWindow c x.2 ∈ (angleWindow d).target) :
    ContDiffAt ℝ ∞ (fun y : RealAngleLift n =>
      (y.1, (angleWindow d).symm (angleWindow c y.2))) x :=
  contDiffAt_fst.prodMk ((angleWindow_transition_contDiffAt c d x.2 ha hb).comp x contDiffAt_snd)

/-- The computed real lift represents the already accepted standard free
orbit product, with no change of angular or moment normalization. -/
theorem actionAngleLift_eq_periodicUnchart {n : ℕ} (x : RealAngleLift n)
    (hx : x ∈ positiveLift n) (c : Fin n → ℝ) :
    actionAngleLift x =
      (((standardFreeProduct n).symm
        (⟨fun i => ⟨x.1 i, (hx i).le⟩, fun i => hx i⟩, angleWindow c x.2)) : Fin n → ℂ) := rfl

end CannasHarness.NativeDelzant
