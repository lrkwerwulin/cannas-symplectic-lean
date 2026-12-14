import CannasHarness.Chapter23ActualShortCircleOrbitInducedSmooth
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Cannas §23.2 p.151 b010: the original shortened real circle and the
same ambient-horizontal orbit subtype carry a stock diffeomorphism with
exactly the previously verified homeomorphism as underlying map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable (P : ℝ) [AddAction (AddCircle P) M] [ContinuousVAdd (AddCircle P) M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

/-- Smoothness of exactly the original short-circle orbit homeomorphism,
read in the actual preferred ambient-horizontal chart at each image. -/
theorem actualShortOrbitInducedHomeo_contMDiff (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] :
    letI := actualShortOrbitChartedSpace P hP x
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    ContMDiff IR IR ∞ (actualShortOrbitHomeo P hP x) := by
  letI := actualShortOrbitChartedSpace P hP x
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  intro q
  let H := actualShortOrbitHomeo P hP x
  let t : ℝ := Quotient.out q
  let W := shortCircleOrbitTimeChart P hP x t
  let d := actualShortOrbitInducedWindow P hP hA x t
  let F := d.chart
  have htH : actualShortOrbitCenterTime P hP x (H q) = t :=
    congrArg (fun z : AddCircle (shortenedOrbitPeriod P x) => (Quotient.out z : ℝ))
      (H.symm_apply_apply q)
  have hF : chartAt ℝ (H q) = F := by
    change (actualShortOrbitInducedWindow P hP hA x
      (actualShortOrbitCenterTime P hP x (H q))).chart = F
    rw [htH]
  have hW : chartAt ℝ q = W.symm := rfl
  have hWt : t ∈ W.source := shortCircleOrbitTimeChart_center_mem P hP x t
  have hWq : W t = q := QuotientAddGroup.out_eq' q
  have hq : W.symm q = t := by rw [← hWq,W.left_inv hWt]
  have ht : t ∈ d.timeWindow := by
    rw [d.time_eq]
    exact ⟨hWt,d.center_mem⟩
  have hTo : IsOpen d.timeWindow := by
    rw [d.time_eq]
    exact W.isOpen_inter_preimage (F.open_source.preimage H.continuous)
  have hs : ContDiffAt ℝ ∞ (F ∘ H ∘ W) t :=
    (d.forwards_smooth t ht).contDiffAt (hTo.mem_nhds ht)
  apply contMDiffAt_iff.mpr
  refine ⟨H.continuous.continuousAt,?_⟩
  change ContDiffWithinAt ℝ ∞ ((chartAt ℝ (H q)) ∘ H ∘ (chartAt ℝ q).symm)
    (range IR) (chartAt ℝ q q)
  rw [hF,hW,OpenPartialHomeomorph.symm_symm,hq]
  exact hs.contDiffWithinAt

/-- The same inverse is also smooth, using the horizontal slice's true
inverse at the same preferred center and the actual short-circle chart. -/
theorem actualShortOrbitInducedHomeo_symm_contMDiff (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] :
    letI := actualShortOrbitChartedSpace P hP x
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    ContMDiff IR IR ∞ (actualShortOrbitHomeo P hP x).symm := by
  letI := actualShortOrbitChartedSpace P hP x
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  intro p
  let H := actualShortOrbitHomeo P hP x
  let t := actualShortOrbitCenterTime P hP x p
  let W := shortCircleOrbitTimeChart P hP x t
  let d := actualShortOrbitInducedWindow P hP hA x t
  let F := d.chart
  have hW : chartAt ℝ (H.symm p) = W.symm := rfl
  have hF : chartAt ℝ p = F := rfl
  have hp : p ∈ F.source := mem_chart_source ℝ p
  have hFp : F p ∈ F.target := F.map_source hp
  have hs : ContDiffAt ℝ ∞ (W.symm ∘ H.symm ∘ F.symm) (F p) :=
    (d.backwards_smooth _ hFp).contDiffAt (F.open_target.mem_nhds hFp)
  apply contMDiffAt_iff.mpr
  refine ⟨H.symm.continuous.continuousAt,?_⟩
  change ContDiffWithinAt ℝ ∞ ((chartAt ℝ (H.symm p)) ∘ H.symm ∘ (chartAt ℝ p).symm)
    (range IR) (chartAt ℝ p p)
  rw [hW,hF]
  exact hs.contDiffWithinAt

/-- Stock diffeomorphism between the actual shortened real circle and
exactly the original orbit subtype with the ambient-horizontal smooth atlas. -/
def actualShortOrbitInducedDiffeomorph (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] :
    letI := actualShortOrbitChartedSpace P hP x
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    AddCircle (shortenedOrbitPeriod P x) ≃ₘ⟮IR,IR⟯ actualPointOrbit P x := by
  letI := actualShortOrbitChartedSpace P hP x
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  exact ⟨(actualShortOrbitHomeo P hP x).toEquiv,actualShortOrbitInducedHomeo_contMDiff P hP hA x,
    actualShortOrbitInducedHomeo_symm_contMDiff P hP hA x⟩

theorem actualShortOrbitInducedDiffeomorph_toHomeomorph (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] :
    letI := actualShortOrbitChartedSpace P hP x
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    (actualShortOrbitInducedDiffeomorph P hP hA x).toHomeomorph = actualShortOrbitHomeo P hP x := by
  letI := actualShortOrbitChartedSpace P hP x
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  ext q
  rfl

#print axioms actualShortOrbitInducedHomeo_contMDiff
#print axioms actualShortOrbitInducedHomeo_symm_contMDiff
#print axioms actualShortOrbitInducedDiffeomorph
#print axioms actualShortOrbitInducedDiffeomorph_toHomeomorph

end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
