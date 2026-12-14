import CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
import CannasHarness.Chapter28NativeClockLocalProduct
import Mathlib.Topology.Instances.AddCircle.Real

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold

namespace CannasHarness.Chapter28CompactClockPhaseLocalProductTopology.CompactClockSaturatedProduct

variable {G W N : Type*} [AddCommGroup G] [TopologicalSpace G]
  [PseudoMetricSpace W] [Zero W] [TopologicalSpace N] [AddAction G N]
  {r : N} {σ : W → N} {ε : ℝ}

/-- The same ball as the source of the verified full phase homeomorphism,
now regarded as an open submanifold of the transverse real normed space. -/
abbrev diskOpen (B : CompactClockSaturatedProduct (G:=G) r σ ε) :
    TopologicalSpace.Opens W := ⟨Metric.ball (0:W) B.radius,Metric.isOpen_ball⟩

/-- The exact open saturated range of that same original action map. -/
abbrev imageOpen (B : CompactClockSaturatedProduct (G:=G) r σ ε) :
    TopologicalSpace.Opens N :=
  ⟨range (compactClockLocalPhaseProduct (G:=G) σ B.radius),B.open_image⟩

end CannasHarness.Chapter28CompactClockPhaseLocalProductTopology.CompactClockSaturatedProduct

namespace CannasHarness.Chapter28NativeClockSaturatedInverseReadout

open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
  {τ : ℝ} [AddAction (AddCircle τ) N] {Γ : ℝ × N → N} {r : N} {Y : E}

/-- Taking out the actual full-product phase sends an arbitrary point of
the open saturation to its actual slice point in the short box. -/
theorem nativeClockSaturatedInverse_center
    (A : NativeClockLocalProduct Γ r Y)
    (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
      (nativeClockTransverseSlice r A.functional) A.radius)
    (hRead : ∀ v ∈ A.chart.source, A.chart v =
      (v.1 : AddCircle τ) +ᵥ nativeClockTransverseSlice r A.functional v.2)
    (y : B.imageOpen) :
    let x := B.homeomorph.symm y
    let u := (-x.1) +ᵥ (y : N)
    u ∈ A.chart.target ∧ A.chart.symm u = (0,x.2.1) := by
  let x := B.homeomorph.symm y
  let σ := nativeClockTransverseSlice r A.functional
  let u := (-x.1) +ᵥ (y : N)
  have hY : (y : N) = x.1 +ᵥ σ x.2.1 :=
    (congrArg Subtype.val (B.homeomorph.apply_symm_apply y)).symm.trans (B.homeomorph_apply x)
  have hu : u = σ x.2.1 := by
    calc
      u = (-x.1) +ᵥ (x.1 +ᵥ σ x.2.1) := congrArg (fun k : N => (-x.1) +ᵥ k) hY
      _ = σ x.2.1 := by rw [←add_vadd,neg_add_cancel,zero_vadd]
  have hw : x.2.1 ∈ Metric.ball (0:A.functional.ker) A.radius :=
    Metric.ball_subset_ball B.radius_lt.le x.2.2
  have h0 : ((0:ℝ),x.2.1) ∈ A.chart.source :=
    A.source_eq.symm ▸ ⟨Metric.mem_ball_self A.radius_pos,hw⟩
  have hRead0 : A.chart (0,x.2.1) = σ x.2.1 :=
    (hRead _ h0).trans (by rw [AddCircle.coe_zero,zero_vadd])
  have hEq : A.chart (0,x.2.1) = u := hRead0.trans hu.symm
  change u ∈ A.chart.target ∧ A.chart.symm u = (0,x.2.1)
  exact ⟨hEq ▸ A.chart.map_source h0,
    (congrArg A.chart.symm hEq.symm).trans (A.chart.left_inv h0)⟩

/-- On its exact translated short window where the transverse readout
lies in the smaller disk, the true inverse returns the old phase plus
the short time class, and the literal transverse readout. -/
theorem nativeClockSaturatedInverse_translated
    (A : NativeClockLocalProduct Γ r Y)
    (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
      (nativeClockTransverseSlice r A.functional) A.radius)
    (hRead : ∀ v ∈ A.chart.source, A.chart v =
      (v.1 : AddCircle τ) +ᵥ nativeClockTransverseSlice r A.functional v.2)
    (a : AddCircle τ) (y : B.imageOpen)
    (hT : (-a) +ᵥ (y:N) ∈ A.chart.target)
    (hw : (A.chart.symm ((-a) +ᵥ (y:N))).2 ∈ Metric.ball (0:A.functional.ker) B.radius) :
    let d := A.chart.symm ((-a) +ᵥ (y:N))
    B.homeomorph.symm y = (a + (d.1 : AddCircle τ),⟨d.2,hw⟩) := by
  let σ := nativeClockTransverseSlice r A.functional
  let u := (-a) +ᵥ (y:N)
  let d := A.chart.symm u
  let x : AddCircle τ × B.diskOpen := (a + (d.1 : AddCircle τ),⟨d.2,hw⟩)
  have hds : d ∈ A.chart.source := A.chart.map_target hT
  have hdu : A.chart d = u := A.chart.right_inv hT
  change B.homeomorph.symm y = x
  apply B.homeomorph.injective
  apply Subtype.ext
  calc
    (B.homeomorph (B.homeomorph.symm y) : N) = (y:N) :=
      congrArg Subtype.val (B.homeomorph.apply_symm_apply y)
    _ = a +ᵥ u := by
      change (y:N) = a +ᵥ ((-a) +ᵥ (y:N))
      rw [←add_vadd,add_neg_cancel,zero_vadd]
    _ = a +ᵥ A.chart d := congrArg (fun z : N => a +ᵥ z) hdu.symm
    _ = a +ᵥ ((d.1 : AddCircle τ) +ᵥ σ d.2) := congrArg (fun z : N => a +ᵥ z) (hRead d hds)
    _ = (a + (d.1 : AddCircle τ)) +ᵥ σ d.2 := (add_vadd _ _ _).symm
    _ = (B.homeomorph x : N) := (B.homeomorph_apply x).symm

#print axioms nativeClockSaturatedInverse_center
#print axioms nativeClockSaturatedInverse_translated
end CannasHarness.Chapter28NativeClockSaturatedInverseReadout
