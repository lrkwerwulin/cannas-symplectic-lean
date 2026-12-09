import CannasHarness.CodexAIGCChapter30CircleRefinement

/-! Fixed-cover principal circle gauge independence, conditional on
continuous real gauge logarithms on a common refinement. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology

namespace CannasHarness.Smooth.Ch30Chern
variable {D E F P B ι κ ν : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Circle]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace B] [ChartedSpace F B]
  {σ : SmoothAction D Circle E P} {π : P → B}
  {C : ι → PrincipalChart (F := F) σ π} {C' : κ → PrincipalChart (F := F) σ π}
  {V : ν → Set B}
  (r : CechRefinement (chartPatches C) V) (s : CechRefinement (chartPatches C') V)

/-- Coordinates of the actual section change, not arbitrary scalar logs. -/
structure RealGaugeLifts where
  coeff : ν → B → ℝ
  continuous : ∀ i, ContinuousOn (coeff i) (V i)
  lift : ∀ i x, x ∈ V i →
    Circle.exp (2*Real.pi*coeff i x) = transition (C (r.index i)) (C' (s.index i)) x

private theorem gauge_transition_eq
    (h : IsPrincipalBundle (F := F) σ π) (i j : ν) (x : B)
    (hi : x ∈ V i) (hj : x ∈ V j) :
    transition (C' (s.index i)) (C' (s.index j)) x *
      transition (C (r.index i)) (C' (s.index i)) x =
    transition (C (r.index j)) (C' (s.index j)) x *
      transition (C (r.index i)) (C (r.index j)) x := by
  have ri := r.subset i hi
  have rj := r.subset j hj
  have si := s.subset i hi
  have sj := s.subset j hj
  have eq : σ.action (transition (C' (s.index i)) (C' (s.index j)) x *
      transition (C (r.index i)) (C' (s.index i)) x) ((C (r.index i)).section x) =
      σ.action (transition (C (r.index j)) (C' (s.index j)) x *
        transition (C (r.index i)) (C (r.index j)) x) ((C (r.index i)).section x) := by
    rw [σ.mul, transition_action h _ _ ri si, transition_action h _ _ si sj,
      σ.mul, transition_action h _ _ ri rj, transition_action h _ _ rj sj]
  have hs : (C (r.index i)).section x ∈ (C (r.index i)).chart.source :=
    (C (r.index i)).chart.map_target ((C (r.index i)).section_target ri)
  have he := congrArg (fun p : P => ((C (r.index i)).chart p).2) eq
  rw [(C (r.index i)).action _ hs, (C (r.index i)).action _ hs] at he
  exact mul_right_cancel he

def gaugePairReal (f : RealTransitionLifts C) (f' : RealTransitionLifts C')
    (g : RealGaugeLifts r s) (i j : ν) (x : B) : ℝ :=
  f'.coeff (s.index i) (s.index j) x - f.coeff (r.index i) (r.index j) x
    - (g.coeff j x - g.coeff i x)

theorem gaugePairReal_integer
    (h : IsPrincipalBundle (F := F) σ π)
    (f : RealTransitionLifts C) (f' : RealTransitionLifts C')
    (g : RealGaugeLifts r s) (i j : ν) (x : B) (hi : x ∈ V i) (hj : x ∈ V j) :
    ∃ n : ℤ, gaugePairReal r s f f' g i j x = (n : ℝ) := by
  have he : Circle.exp (2*Real.pi*(f'.coeff (s.index i) (s.index j) x + g.coeff i x)) =
      Circle.exp (2*Real.pi*(g.coeff j x + f.coeff (r.index i) (r.index j) x)) := by
    simp only [mul_add, Circle.exp_add, f'.lift _ _ _ (s.subset i hi) (s.subset j hj),
      f.lift _ _ _ (r.subset i hi) (r.subset j hj), g.lift i x hi, g.lift j x hj]
    exact gauge_transition_eq r s h i j x hi hj
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp he
  refine ⟨n, ?_⟩
  have hp : (2 : ℝ)*Real.pi ≠ 0 := by positivity
  apply (mul_left_cancel₀ hp)
  unfold gaugePairReal
  linear_combination hn

open Classical in
def gaugeChangeOne (h : IsPrincipalBundle (F := F) σ π)
    (f : RealTransitionLifts C) (f' : RealTransitionLifts C')
    (g : RealGaugeLifts r s) : IntegerCechOne V where
  coeff i j x := if hx : x ∈ V i ∩ V j then
    (gaugePairReal_integer r s h f f' g i j x hx.1 hx.2).choose else 0
  continuous i j := by
    apply (Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuousOn_iff).mpr
    have hf := (f.continuous (r.index i) (r.index j)).mono
      (fun _ (hx : _ ∈ V i ∩ V j) => ⟨r.subset i hx.1, r.subset j hx.2⟩)
    have hf' := (f'.continuous (s.index i) (s.index j)).mono
      (fun _ (hx : _ ∈ V i ∩ V j) => ⟨s.subset i hx.1, s.subset j hx.2⟩)
    have hg₁ := (g.continuous i).mono (inter_subset_left (s := V i) (t := V j))
    have hg₂ := (g.continuous j).mono (inter_subset_right (s := V i) (t := V j))
    refine ((hf'.sub hf).sub (hg₂.sub hg₁)).congr ?_
    intro x hx
    simp only [Function.comp_apply, dif_pos hx]
    exact (gaugePairReal_integer r s h f f' g i j x hx.1 hx.2).choose_spec.symm

theorem gaugeChangeOne_cast (h : IsPrincipalBundle (F := F) σ π)
    (f : RealTransitionLifts C) (f' : RealTransitionLifts C')
    (g : RealGaugeLifts r s) (i j : ν) (x : B) (hx : x ∈ V i ∩ V j) :
    ((gaugeChangeOne r s h f f' g).coeff i j x : ℝ) = gaugePairReal r s f f' g i j x := by
  dsimp only [gaugeChangeOne]
  rw [dif_pos hx]
  exact (gaugePairReal_integer r s h f f' g i j x hx.1 hx.2).choose_spec.symm

theorem principalIntegerCechCocycle_gauge_related (h : IsPrincipalBundle (F := F) σ π)
    (f : RealTransitionLifts C) (f' : RealTransitionLifts C')
    (g : RealGaugeLifts r s) :
    FixedCoverCechRelation (s.two (principalIntegerCechCocycle h f'))
      (r.two (principalIntegerCechCocycle h f)) := by
  refine ⟨gaugeChangeOne r s h f f' g, ?_⟩
  intro i j k x hx
  change integerDefect h f' (s.index i) (s.index j) (s.index k) x -
    integerDefect h f (r.index i) (r.index j) (r.index k) x =
    (gaugeChangeOne r s h f f' g).d i j k x
  have he : (integerDefect h f' (s.index i) (s.index j) (s.index k) x : ℝ) -
      (integerDefect h f (r.index i) (r.index j) (r.index k) x : ℝ) =
      ((gaugeChangeOne r s h f f' g).coeff j k x : ℝ) -
      ((gaugeChangeOne r s h f f' g).coeff i k x : ℝ) +
      ((gaugeChangeOne r s h f f' g).coeff i j x : ℝ) := by
    rw [integerDefect_cast h f' _ _ _ x (s.triple_subset i j k hx),
      integerDefect_cast h f _ _ _ x (r.triple_subset i j k hx),
      gaugeChangeOne_cast r s h f f' g j k x ⟨hx.1.2,hx.2⟩,
      gaugeChangeOne_cast r s h f f' g i k x ⟨hx.1.1,hx.2⟩,
      gaugeChangeOne_cast r s h f f' g i j x hx.1]
    simp only [realDefect, gaugePairReal]
    ring
  unfold IntegerCechOne.d
  exact_mod_cast he

/-- Gauge invariance on a common refinement of genuine principal charts. -/
theorem principalFixedCoverClass_gauge_eq (h : IsPrincipalBundle (F := F) σ π)
    (f : RealTransitionLifts C) (f' : RealTransitionLifts C')
    (g : RealGaugeLifts r s) :
    s.classes (principalFixedCoverClass h f') = r.classes (principalFixedCoverClass h f) :=
  Quotient.sound (principalIntegerCechCocycle_gauge_related r s h f f' g)

#print axioms RealGaugeLifts
#print axioms gaugePairReal_integer
#print axioms gaugeChangeOne_cast
#print axioms principalIntegerCechCocycle_gauge_related
#print axioms principalFixedCoverClass_gauge_eq

end CannasHarness.Smooth.Ch30Chern
