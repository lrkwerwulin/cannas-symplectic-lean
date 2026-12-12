import CannasHarness.Chapter05AnnulusGraphTopology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Actual graph-intersection property of finite-area closed-annulus maps.
This supplies a necessary intersection property toward Theorem 5.4. It does
not supply either fixed point; a separate Poincaré–Birkhoff proof remains. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
namespace CannasHarness.Ch05ActualAnnulusIntersection
open Ch05FiniteAreaBarrier Ch05AnnulusGraphTopology

variable {C : Type*} [TopologicalSpace C] [PreconnectedSpace C] [Nonempty C]
  [MeasurableSpace (ClosedBand C)] [OpensMeasurableSpace (ClosedBand C)]

/-- A genuine continuous graph lying strictly between the two actual boundary
components meets its image under every finite-area-preserving homeomorphism
preserving each boundary component. No twist or generating-function assumption
is used or inserted. -/
theorem actual_graph_intersects_image
    (μ : Measure (ClosedBand C)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (e : ClosedBand C ≃ₜ ClosedBand C) (he : MeasurePreserving e μ μ)
    (hbottom : ∀ p, (e p).2 = (-1 : ℝ) ↔ (p.2 : ℝ) = -1)
    (htop : ∀ p, (e p).2 = (1 : ℝ) ↔ (p.2 : ℝ) = 1)
    (f : C → ℝ) (hf : Continuous f) (hb : ∀ c, f c ∈ Ioo (-1) 1) :
    ∃ c d, e (graphPoint f hb c) = graphPoint f hb d := by
  let c : C := Classical.choice inferInstance
  have hneg := lower_preconnected hf hb
  have hpos := upper_preconnected hf hb
  have hzero := graph_preconnected hf hb
  have hlower : ∃ p, graphHeight f p < 0 ∧ graphHeight f (e.symm p) < 0 := by
    let p : ClosedBand C := (c, ⟨-1, by norm_num, by norm_num⟩)
    refine ⟨p, ?_, ?_⟩
    · dsimp [graphHeight, p]
      linarith [(hb c).1]
    · have hem : ((e.symm p).2 : ℝ) = -1 :=
        (hbottom (e.symm p)).mp (by simp [p])
      dsimp [graphHeight]
      rw [hem]
      linarith [(hb (e.symm p).1).1]
  have hupper : ∃ p, 0 < graphHeight f p ∧ 0 < graphHeight f (e.symm p) := by
    let p : ClosedBand C := (c, ⟨1, by norm_num, by norm_num⟩)
    refine ⟨p, ?_, ?_⟩
    · dsimp [graphHeight, p]
      linarith [(hb c).2]
    · have hem : ((e.symm p).2 : ℝ) = 1 :=
        (htop (e.symm p)).mp (by simp [p])
      dsimp [graphHeight]
      rw [hem]
      linarith [(hb (e.symm p).1).2]
  have hex : ∃ p, graphHeight f p = 0 :=
    ⟨graphPoint f hb c, by simp [graphPoint, graphHeight]⟩
  obtain ⟨p, hp, hep⟩ := exists_zero_mapped_to_zero μ e he (graphHeight f)
    (continuous_graphHeight hf) hneg hpos hzero hlower hupper hex
    (fun _ hp0 => graph_mem_closure_lower hb hp0)
    (fun _ hp0 => graph_mem_closure_upper hb hp0)
  have point_eq (q : ClosedBand C) (hq : graphHeight f q = 0) :
      graphPoint f hb q.1 = q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp [graphPoint]
      dsimp [graphHeight] at hq
      linarith
  refine ⟨p.1, (e p).1, ?_⟩
  rw [point_eq p hp, point_eq (e p) hep]

/-- Native version on the book's actual closed annulus ℝ/ℤ × [-1,1]. -/
theorem closed_annulus_continuous_graph_intersection
    (μ : Measure ClosedAnnulus) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (he : MeasurePreserving e μ μ)
    (hbottom : ∀ p, ((e p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1)
    (htop : ∀ p, ((e p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1)
    (f : AddCircle (1 : ℝ) → ℝ) (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) :
    ∃ c d, e (graphPoint f hb c) = graphPoint f hb d :=
  actual_graph_intersects_image μ e he hbottom htop f hf hb

/-- Every actual horizontal core circle meets its image. This is not a
fixed-point claim: the two circle coordinates may be different. -/
theorem closed_annulus_horizontal_intersection
    (μ : Measure ClosedAnnulus) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (he : MeasurePreserving e μ μ)
    (hbottom : ∀ p, ((e p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1)
    (htop : ∀ p, ((e p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1)
    (r : ℝ) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    ∃ c d : AddCircle (1 : ℝ),
      e (c, ⟨r, hr.1.le, hr.2.le⟩) = (d, ⟨r, hr.1.le, hr.2.le⟩) := by
  exact closed_annulus_continuous_graph_intersection μ e he hbottom htop
    (fun _ => r) continuous_const (fun _ => hr)

#print axioms actual_graph_intersects_image
#print axioms closed_annulus_continuous_graph_intersection
#print axioms closed_annulus_horizontal_intersection
end CannasHarness.Ch05ActualAnnulusIntersection
