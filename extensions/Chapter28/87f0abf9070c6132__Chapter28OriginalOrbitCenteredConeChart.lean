import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28OriginalOrbitCenteredConeChart

section ActualOrbitReadout
variable {G M E : Type*} [Group G] [MulAction G M]
variable (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x)

local notation "Q" => MulAction.orbitRel.Quotient G M

/-- The actual moment readout on the given action's orbit quotient.
Only the original action and the original invariant moment enter. -/
def originalOrbitMomentReadout : Q → E :=
  Quotient.lift μ fun x y h => by
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp h
    exact (congrArg μ hg).symm.trans (hInv g y)

@[simp] theorem originalOrbitMomentReadout_mk (x : M) :
    originalOrbitMomentReadout μ hInv (Quotient.mk'' x) = μ x :=
  rfl

theorem originalOrbitMomentReadout_range : range (originalOrbitMomentReadout μ hInv) = range μ := by
  ext y
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨Quotient.mk'' x,rfl⟩

theorem originalOrbitMomentReadout_continuous [TopologicalSpace M] [TopologicalSpace E]
    (hμ : Continuous μ) : Continuous (originalOrbitMomentReadout μ hInv) :=
  hμ.quotient_lift _
end ActualOrbitReadout

section CenteredChart
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual pointed local chart whose value is the *same* readout
minus its center, and whose image is the indicated truncated cone.
No assertion that the cone is already the whole moment germ is made. -/
structure OriginalOrbitCenteredConeChart (f : X → E) (x : X) where
  source : Set X
  source_open : IsOpen source
  center_mem : x ∈ source
  cone : Set E
  cone_smul : ∀ ⦃d : E⦄, d ∈ cone → ∀ ⦃t : ℝ⦄, 0 < t → t • d ∈ cone
  radius : ℝ
  radius_pos : 0 < radius
  chart : ↥source ≃ₜ ↥(cone ∩ Metric.ball (0 : E) radius)
  readout : ∀ y : source, (chart y).val = f y.val - f x

namespace OriginalOrbitCenteredConeChart
variable {f : X → E} {x : X} (w : OriginalOrbitCenteredConeChart f x)

theorem zero_mem_cone : (0 : E) ∈ w.cone := by
  have h := (w.chart ⟨x,w.center_mem⟩).property.1
  change (w.chart ⟨x,w.center_mem⟩).val ∈ w.cone at h
  rwa [w.readout,sub_self] at h

theorem injOn_readout : InjOn f w.source := by
  intro a ha b hb h
  have he : w.chart ⟨a,ha⟩ = w.chart ⟨b,hb⟩ := by
    apply Subtype.ext
    rw [w.readout,w.readout]
    exact congrArg (fun t : E => t - f x) h
  exact congrArg Subtype.val (w.chart.injective he)

theorem mem_image_iff_cone_of_mem_ball (d : E) (hd : d ∈ Metric.ball 0 w.radius) :
    f x + d ∈ f '' w.source ↔ d ∈ w.cone := by
  constructor
  · rintro ⟨y,hy,hey⟩
    have h := (w.chart ⟨y,hy⟩).property.1
    change (w.chart ⟨y,hy⟩).val ∈ w.cone at h
    rwa [w.readout,hey,add_sub_cancel_left] at h
  · intro h
    let u : ↥(w.cone ∩ Metric.ball (0 : E) w.radius) := ⟨d,h,hd⟩
    let y := w.chart.symm u
    have he : (w.chart y).val = d := congrArg Subtype.val (w.chart.apply_symm_apply u)
    refine ⟨y.val,y.property,?_⟩
    have hy : f y.val - f x = d := (w.readout y).symm.trans he
    exact (sub_eq_iff_eq_add.mp hy).trans (add_comm _ _)

/-- Restricting a true homeomorphic chart to any genuine open
neighborhood of its center does not change its small cone image.
This rules out using a remote sheet not tending to this orbit. -/
theorem exists_image_germ_in_open (N : Set X) (hN : IsOpen N) (hx : x ∈ N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Metric.ball 0 ε,
      f x + d ∈ f '' (w.source ∩ N) ↔ d ∈ w.cone := by
  let S := (Subtype.val : w.source → X) ⁻¹' N
  have hS : IsOpen S := hN.preimage continuous_subtype_val
  have hI : IsOpen (w.chart '' S) := w.chart.isOpenMap _ hS
  obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp hI
  let u : ↥(w.cone ∩ Metric.ball (0 : E) w.radius) := ⟨0,w.zero_mem_cone,Metric.mem_ball_self w.radius_pos⟩
  have hu : u = w.chart ⟨x,w.center_mem⟩ := by
    apply Subtype.ext
    change (0 : E) = (w.chart ⟨x,w.center_mem⟩).val
    rw [w.readout,sub_self]
  have h0 : (0 : E) ∈ V := by
    change u ∈ (Subtype.val : ↥(w.cone ∩ Metric.ball (0 : E) w.radius) → E) ⁻¹' V
    rw [hEq,hu]
    exact ⟨⟨x,w.center_mem⟩,hx,rfl⟩
  have hOpen : IsOpen (V ∩ Metric.ball 0 w.radius) := hV.inter Metric.isOpen_ball
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hOpen 0 ⟨h0,Metric.mem_ball_self w.radius_pos⟩
  refine ⟨ε,hε,fun d hd => ?_⟩
  have hdr := (hBall hd).2
  constructor
  · intro h
    exact (w.mem_image_iff_cone_of_mem_ball d hdr).mp (image_mono inter_subset_left h)
  · intro hdC
    let v : ↥(w.cone ∩ Metric.ball (0 : E) w.radius) := ⟨d,hdC,hdr⟩
    have hv : v ∈ w.chart '' S := by
      rw [← hEq]
      exact (hBall hd).1
    obtain ⟨y,hy,he⟩ := hv
    have hread : f y.val - f x = d := (w.readout y).symm.trans (congrArg Subtype.val he)
    exact ⟨y.val,⟨y.property,hy⟩,(sub_eq_iff_eq_add.mp hread).trans (add_comm _ _)⟩

#print axioms originalOrbitMomentReadout_mk
#print axioms originalOrbitMomentReadout_range
#print axioms originalOrbitMomentReadout_continuous
#print axioms zero_mem_cone
#print axioms injOn_readout
#print axioms mem_image_iff_cone_of_mem_ball
#print axioms exists_image_germ_in_open
end OriginalOrbitCenteredConeChart
end CenteredChart
end CannasHarness.Chapter28OriginalOrbitCenteredConeChart
