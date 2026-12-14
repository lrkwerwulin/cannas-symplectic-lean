import CannasHarness.Chapter23ActualShortCircleOrbitSubtypeChart

/-! Cannas §23.2 p.151 b010: the actual horizontal slices now cover the
literal finite-stabilizer orbit, with centers chosen by real representatives
of the same shortened circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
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

/-- Keep the horizontal chart and its exact open overlap with the same old
short-circle interval chart. All fields are supplied by the previous actual
local theorem. -/
structure ShortOrbitInducedWindow (hP : 0 < P) (x : M) [Finite (pointStabilizer P x)] (t : ℝ) where
  chart : OpenPartialHomeomorph (actualPointOrbit P x) ℝ
  timeWindow : Set ℝ
  center_mem : actualShortOrbitHomeo P hP x (shortCircleOrbitTimeChart P hP x t t) ∈ chart.source
  center_zero : chart (actualShortOrbitHomeo P hP x (shortCircleOrbitTimeChart P hP x t t)) = 0
  horizontal : ∃ (L : E →L[ℝ] ℝ) (Q : OpenPartialHomeomorph M (ℝ × L.ker)),
    chart.source = (Subtype.val : actualPointOrbit P x → M) ⁻¹' Q.source ∧
    (∀ p : actualPointOrbit P x, chart p = (Q (p : M)).1) ∧
    (∀ b ∈ chart.target, (chart.symm b : M) = Q.symm (b, 0))
  time_eq : timeWindow = (shortCircleOrbitTimeChart P hP x t).source ∩
    (actualShortOrbitHomeo P hP x ∘ shortCircleOrbitTimeChart P hP x t) ⁻¹' chart.source
  backwards_in : MapsTo ((actualShortOrbitHomeo P hP x).symm ∘ chart.symm) chart.target
    (shortCircleOrbitTimeChart P hP x t).target
  forwards_smooth : ContDiffOn ℝ ∞
    (chart ∘ actualShortOrbitHomeo P hP x ∘ shortCircleOrbitTimeChart P hP x t) timeWindow
  backwards_smooth : ContDiffOn ℝ ∞
    ((shortCircleOrbitTimeChart P hP x t).symm ∘ (actualShortOrbitHomeo P hP x).symm ∘ chart.symm)
    chart.target

variable (hP : 0 < P)
variable (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
variable (x : M) [Finite (pointStabilizer P x)]

/-- Choose the actual local horizontal chart at each real time, without
transporting the short-circle atlas as a definition. -/
def actualShortOrbitInducedWindow (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (t : ℝ) : ShortOrbitInducedWindow (E:=E) P hP x t :=
  Classical.choice (by
    obtain ⟨G,V,hVo,F,hFs,hFt,hFc,hF0,hF,hFi,hT,hB,_,_,hSc,hSi⟩ :=
      actual_shortOrbit_horizontal_subtypeChart (E:=E) P hP hA x t
    let c := shortCircleOrbitInRealChart P hP x t
    let Q := ((chartAt E (c t)).trans G.straightenChart).restrOpen V hVo
    have hfI (b : ℝ) (hb : b ∈ F.target) : (F.symm b : M) = Q.symm (b,0) :=
      hFi b (by rwa [← hFt])
    let W := shortCircleOrbitTimeChart P hP x t
    let H := actualShortOrbitHomeo P hP x
    have hBw : MapsTo (H.symm ∘ F.symm) F.target W.target := by
      rw [hFt]
      exact hB
    have hSiw : ContDiffOn ℝ ∞ (W.symm ∘ H.symm ∘ F.symm) F.target := by
      rw [hFt]
      exact hSi
    exact ⟨⟨F,G.timeWindow,hFc,hF0,⟨G.readout,Q,hFs,hF,hfI⟩,hT,hBw,hSc,hSiw⟩⟩)

/-- The center is a representative of the actual inverse homeomorphism
applied to the given orbit point; no choice from a new topological model. -/
def actualShortOrbitCenterTime (p : actualPointOrbit P x) : ℝ :=
  Quotient.out ((actualShortOrbitHomeo P hP x).symm p)

theorem actualShortOrbit_center_time (p : actualPointOrbit P x) :
    actualShortOrbitHomeo P hP x
      (shortCircleOrbitTimeChart P hP x (actualShortOrbitCenterTime P hP x p)
        (actualShortOrbitCenterTime P hP x p)) = p := by
  let H := actualShortOrbitHomeo P hP x
  let u := actualShortOrbitCenterTime P hP x p
  have hu : (u : AddCircle (shortenedOrbitPeriod P x)) = H.symm p :=
    QuotientAddGroup.out_eq' _
  change H (u : AddCircle (shortenedOrbitPeriod P x)) = p
  rw [hu,H.apply_symm_apply]

theorem actualShortOrbit_center_time_parent_action (p : actualPointOrbit P x) :
    ((actualShortOrbitCenterTime P hP x p : ℝ) : AddCircle P) +ᵥ x = (p : M) := by
  let u := actualShortOrbitCenterTime P hP x p
  have h := congrArg Subtype.val (actualShortOrbit_center_time P hP x p)
  change (actualShortOrbitHomeo P hP x (u : AddCircle (shortenedOrbitPeriod P x)) : M) = (p : M) at h
  rw [actualShortOrbitHomeo_apply_mk] at h
  exact h

/-- Stock charted space on the actual orbit subtype. The atlas is the range
of the actual ambient-slice charts, and the preferred one is chosen at a
literal representative of the given point. -/
@[reducible]
def actualShortOrbitInducedChartedSpace (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] : ChartedSpace ℝ (actualPointOrbit P x) where
  atlas := Set.range (fun t : ℝ => (actualShortOrbitInducedWindow (E:=E) P hP hA x t).chart)
  chartAt p := (actualShortOrbitInducedWindow (E:=E) P hP hA x (actualShortOrbitCenterTime P hP x p)).chart
  mem_chart_source p := by
    have h := (actualShortOrbitInducedWindow (E:=E) P hP hA x (actualShortOrbitCenterTime P hP x p)).center_mem
    rwa [actualShortOrbit_center_time P hP x p] at h
  chart_mem_atlas p := ⟨actualShortOrbitCenterTime P hP x p,rfl⟩

theorem actualShortOrbitInduced_chartAt_zero (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (p : actualPointOrbit P x) :
    letI := actualShortOrbitInducedChartedSpace (E:=E) P hP hA x
    chartAt ℝ p p = 0 := by
  have h := (actualShortOrbitInducedWindow (E:=E) P hP hA x (actualShortOrbitCenterTime P hP x p)).center_zero
  rwa [actualShortOrbit_center_time P hP x p] at h

theorem actualShortOrbitInduced_open_cover (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] :
    (⋃ t : ℝ, (actualShortOrbitInducedWindow (E:=E) P hP hA x t).chart.source) = univ := by
  apply eq_univ_of_forall
  intro p
  refine mem_iUnion.2 ⟨actualShortOrbitCenterTime P hP x p,?_⟩
  have h := (actualShortOrbitInducedWindow (E:=E) P hP hA x (actualShortOrbitCenterTime P hP x p)).center_mem
  rwa [actualShortOrbit_center_time P hP x p] at h

theorem actualShortOrbitInduced_chartAt_horizontal (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (p : actualPointOrbit P x) :
    letI := actualShortOrbitInducedChartedSpace (E:=E) P hP hA x
    ∃ (L : E →L[ℝ] ℝ) (Q : OpenPartialHomeomorph M (ℝ × L.ker)),
      (chartAt ℝ p).source = (Subtype.val : actualPointOrbit P x → M) ⁻¹' Q.source ∧
      (∀ y : actualPointOrbit P x, chartAt ℝ p y = (Q (y : M)).1) ∧
      (∀ b ∈ (chartAt ℝ p).target, ((chartAt ℝ p).symm b : M) = Q.symm (b,0)) :=
  (actualShortOrbitInducedWindow (E:=E) P hP hA x (actualShortOrbitCenterTime P hP x p)).horizontal

#print axioms actualShortOrbit_center_time_parent_action
#print axioms actualShortOrbitInducedChartedSpace
#print axioms actualShortOrbitInduced_chartAt_zero
#print axioms actualShortOrbitInduced_open_cover
#print axioms actualShortOrbitInduced_chartAt_horizontal

end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
