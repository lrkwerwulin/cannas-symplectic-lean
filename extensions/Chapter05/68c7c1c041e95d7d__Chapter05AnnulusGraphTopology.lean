import CannasHarness.Chapter05FiniteAreaBarrier
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.AddCircle.Defs

/-! Actual graphs in the closed annulus, including both boundary components.
No Jordan separation or arbitrary essential-curve theorem is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
namespace CannasHarness.Ch05AnnulusGraphTopology

abbrev ClosedBand (C : Type*) := C × Icc (-1 : ℝ) 1
abbrev ClosedAnnulus := ClosedBand (AddCircle (1 : ℝ))

variable {C : Type*} [TopologicalSpace C]

def graphHeight (f : C → ℝ) (p : ClosedBand C) : ℝ := (p.2 : ℝ) - f p.1

theorem continuous_graphHeight {f : C → ℝ} (hf : Continuous f) :
    Continuous (graphHeight f) :=
  (continuous_subtype_val.comp continuous_snd).sub (hf.comp continuous_fst)

def graphPoint (f : C → ℝ) (hb : ∀ c, f c ∈ Ioo (-1) 1) (c : C) : ClosedBand C :=
  (c, ⟨f c, le_of_lt (hb c).1, le_of_lt (hb c).2⟩)

theorem continuous_graphPoint {f : C → ℝ} (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) : Continuous (graphPoint f hb) :=
  continuous_id.prodMk (hf.subtype_mk _)

private def lowerParam (f : C → ℝ) (hb : ∀ c, f c ∈ Ioo (-1) 1)
    (p : C × Ico (0 : ℝ) 1) : ClosedBand C :=
  (p.1, ⟨-1 + (p.2 : ℝ) * (f p.1 + 1), by
    have ht := p.2.property
    have hc := hb p.1
    constructor <;> nlinarith [ht.1, ht.2, hc.1, hc.2]⟩)

private theorem continuous_lowerParam {f : C → ℝ} (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) : Continuous (lowerParam f hb) := by
  refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
  exact continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul
    ((hf.comp continuous_fst).add continuous_const))

omit [TopologicalSpace C] in
private theorem range_lowerParam {f : C → ℝ} (hb : ∀ c, f c ∈ Ioo (-1) 1) :
    range (lowerParam f hb) = {p | graphHeight f p < 0} := by
  ext p
  constructor
  · rintro ⟨⟨c, t⟩, rfl⟩
    dsimp [lowerParam, graphHeight]
    have ht := t.property
    have hc := hb c
    nlinarith [ht.1, ht.2, hc.1, hc.2]
  · intro hp
    have hc := hb p.1
    have hden : 0 < f p.1 + 1 := by linarith [hc.1]
    have ht : (p.2 + 1) / (f p.1 + 1) ∈ Ico (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by have := p.2.property.1; linarith) hden.le
      · apply (div_lt_one hden).mpr
        change (p.2 : ℝ) + 1 < f p.1 + 1
        dsimp [graphHeight] at hp
        linarith
    refine ⟨(p.1, ⟨_, ht⟩), ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp [lowerParam]
      field_simp
      ring

/-- The genuine lower graph region includes the lower boundary, is an actual
continuous image of C × [0,1), and is connected if C is connected. -/
theorem lower_preconnected [PreconnectedSpace C] {f : C → ℝ} (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) : IsPreconnected {p | graphHeight f p < 0} := by
  letI : PreconnectedSpace (Ico (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  have h := isPreconnected_univ.image (lowerParam f hb) (continuous_lowerParam hf hb).continuousOn
  simpa only [image_univ, range_lowerParam hb] using h

private def reflect (p : ClosedBand C) : ClosedBand C :=
  (p.1, ⟨-(p.2 : ℝ), by have h := p.2.property; constructor <;> linarith [h.1, h.2]⟩)

private theorem continuous_reflect : Continuous (reflect : ClosedBand C → ClosedBand C) :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)

theorem upper_preconnected [PreconnectedSpace C] {f : C → ℝ} (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) : IsPreconnected {p | 0 < graphHeight f p} := by
  have hb' : ∀ c, -f c ∈ Ioo (-1 : ℝ) 1 := by
    intro c; have hc := hb c; constructor <;> linarith [hc.1, hc.2]
  have hl := (lower_preconnected hf.neg hb').image reflect continuous_reflect.continuousOn
  convert hl using 1
  ext p
  constructor
  · intro hp
    refine ⟨reflect p, ?_, ?_⟩
    · dsimp [reflect, graphHeight]; dsimp [graphHeight] at hp; linarith
    · apply Prod.ext
      · rfl
      · apply Subtype.ext; simp [reflect]
  · rintro ⟨q, hq, rfl⟩
    dsimp [reflect, graphHeight] at *
    linarith

theorem graph_preconnected [PreconnectedSpace C] {f : C → ℝ} (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) : IsPreconnected {p | graphHeight f p = 0} := by
  have h := isPreconnected_univ.image (graphPoint f hb) (continuous_graphPoint hf hb).continuousOn
  convert h using 1
  rw [image_univ]
  ext p
  constructor
  · intro hp
    refine ⟨p.1, ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp [graphPoint]
      dsimp [graphHeight] at hp
      linarith
  · rintro ⟨c, rfl⟩
    simp [graphPoint, graphHeight]

private def lowerApproach (f : C → ℝ) (c : C) (t : ℝ) : ClosedBand C :=
  (c, projIcc (-1) 1 (by norm_num) (-1 + t * (f c + 1)))

private theorem continuous_lowerApproach (f : C → ℝ) (c : C) :
    Continuous (lowerApproach f c) := by
  exact continuous_const.prodMk (continuous_projIcc.comp
    (continuous_const.add (continuous_id.mul continuous_const)))

theorem graph_mem_closure_lower {f : C → ℝ} (hb : ∀ c, f c ∈ Ioo (-1) 1)
    {p : ClosedBand C} (hp : graphHeight f p = 0) :
    p ∈ closure {q | graphHeight f q < 0} := by
  have hc := hb p.1
  have ht : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩
  have h := map_mem_closure (continuous_lowerApproach f p.1) ht (t := {q | graphHeight f q < 0})
  have hlim : lowerApproach f p.1 1 = p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp only [lowerApproach, one_mul, coe_projIcc]
      have hcancel : -1 + (f p.1 + 1) = f p.1 := by ring
      rw [hcancel]
      rw [min_eq_right hc.2.le, max_eq_right hc.1.le]
      dsimp [graphHeight] at hp
      linarith
  rw [← hlim]
  apply h
  intro t ht
  have hval : -1 + t * (f p.1 + 1) ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [ht.1, ht.2, hc.1, hc.2]
  dsimp [lowerApproach, graphHeight]
  rw [coe_projIcc, min_eq_right hval.2, max_eq_right hval.1]
  nlinarith [ht.1, ht.2, hc.1, hc.2]

/-- Every graph point is also approached from the actual upper side. -/
theorem graph_mem_closure_upper {f : C → ℝ} (hb : ∀ c, f c ∈ Ioo (-1) 1)
    {p : ClosedBand C} (hp : graphHeight f p = 0) :
    p ∈ closure {q | 0 < graphHeight f q} := by
  have hb' : ∀ c, -f c ∈ Ioo (-1 : ℝ) 1 := by
    intro c; have hc := hb c; constructor <;> linarith [hc.1, hc.2]
  have hp' : graphHeight (fun c => -f c) (reflect p) = 0 := by
    dsimp [graphHeight, reflect] at *; linarith
  have hc := graph_mem_closure_lower hb' hp'
  have h := map_mem_closure continuous_reflect hc
    (t := {q | 0 < graphHeight f q})
  have he : reflect (reflect p) = p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; simp [reflect]
  rw [← he]
  apply h
  intro q hq
  dsimp [reflect, graphHeight] at *
  linarith

#print axioms lower_preconnected
#print axioms upper_preconnected
#print axioms graph_preconnected
#print axioms graph_mem_closure_lower
#print axioms graph_mem_closure_upper
end CannasHarness.Ch05AnnulusGraphTopology
