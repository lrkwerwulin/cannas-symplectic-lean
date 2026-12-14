import CannasHarness.Chapter24ActualWeightedThirdBall

/-! Cannas da Silva §24.5. The literal third ball quotient embeds
openly into both original ball quotients, commuting with the genuine
quotient maps and actual original weighted projective charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 310000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedThirdBall

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedChosenPivotOverlap

variable {n : ℕ} {w : Fin n → ℕ} {i j : Fin n}
  {v : Transverse i} {u : Transverse j} {r s : ℝ} {x : Transverse i} {y : Transverse j}
  {m : ActualWeightedChosenPivotOverlap w i j v u r s x y}

private def imageFactor {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (p : A → C) (c : B → C) (hc : IsOpenEmbedding c) (h : range p ⊆ range c) : A → B :=
  fun a => ((hc.isEmbedding.homeomorphOfSubsetRange h).symm ⟨p a,⟨a,rfl⟩⟩).val

private theorem imageFactor_commutes {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (p : A → C) (c : B → C) (hc : IsOpenEmbedding c) (h : range p ⊆ range c) (a : A) :
    c (imageFactor p c hc h a) = p a := by
  let e : (c ⁻¹' range p) ≃ₜ range p := hc.isEmbedding.homeomorphOfSubsetRange h
  let q : range p := ⟨p a,⟨a,rfl⟩⟩
  change c (e.symm q).val = p a
  exact congrArg (fun z : range p => z.val) (e.apply_symm_apply q)

private theorem imageFactor_openEmbedding {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (p : A → C) (c : B → C) (hp : IsOpenEmbedding p) (hc : IsOpenEmbedding c)
    (h : range p ⊆ range c) : IsOpenEmbedding (imageFactor p c hc h) := by
  apply IsOpenEmbedding.of_comp _ hc
  have heq : c ∘ imageFactor p c hc h = p := funext (imageFactor_commutes p c hc h)
  rw [heq]
  exact hp

def ActualWeightedThirdBall.projective (d : ActualWeightedThirdBall m) (hi : 0 < w i) :
    ActualWeightedStabilizerBallQuotient w i hi x d.radius → ComplexProjectiveQuotient w :=
  actualWeightedStabilizerBallChart w i hi x d.radius d.separates

theorem ActualWeightedThirdBall.projective_openEmbedding (d : ActualWeightedThirdBall m) (hi : 0 < w i) :
    IsOpenEmbedding (d.projective hi) :=
  actualWeightedStabilizerBallChart_openEmbedding w i hi x d.radius d.separates

private theorem ActualWeightedThirdBall.projective_leftClass (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hC : ActualWeightedResidualBallSeparates w i v r) (a : d.model) :
    actualWeightedStabilizerBallChart w i hi v r hC
      (actualWeightedStabilizerBallMk w i hi v r (d.leftLift a)) =
      d.projective hi (actualWeightedStabilizerBallMk w i hi x d.radius a) := rfl

private theorem ActualWeightedThirdBall.projective_rightClass (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hj : 0 < w j) (hD : ActualWeightedResidualBallSeparates w j u s) (a : d.model) :
    actualWeightedStabilizerBallChart w j hj u s hD
      (actualWeightedStabilizerBallMk w j hj u s (d.rightLift a)) =
      d.projective hi (actualWeightedStabilizerBallMk w i hi x d.radius a) :=
  (m.same_projective a.val (d.in_source a.property)).symm

theorem ActualWeightedThirdBall.projective_range_left (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hC : ActualWeightedResidualBallSeparates w i v r) :
    range (d.projective hi) ⊆ range (actualWeightedStabilizerBallChart w i hi v r hC) := by
  rintro _ ⟨q,rfl⟩
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨actualWeightedStabilizerBallMk w i hi v r (d.leftLift a),d.projective_leftClass hi hC a⟩

theorem ActualWeightedThirdBall.projective_range_right (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hj : 0 < w j) (hD : ActualWeightedResidualBallSeparates w j u s) :
    range (d.projective hi) ⊆ range (actualWeightedStabilizerBallChart w j hj u s hD) := by
  rintro _ ⟨q,rfl⟩
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨actualWeightedStabilizerBallMk w j hj u s (d.rightLift a),d.projective_rightClass hi hj hD a⟩

def ActualWeightedThirdBall.leftQuotient (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hC : ActualWeightedResidualBallSeparates w i v r) :
    ActualWeightedStabilizerBallQuotient w i hi x d.radius →
      ActualWeightedStabilizerBallQuotient w i hi v r :=
  imageFactor (d.projective hi) (actualWeightedStabilizerBallChart w i hi v r hC)
    (actualWeightedStabilizerBallChart_openEmbedding w i hi v r hC) (d.projective_range_left hi hC)

def ActualWeightedThirdBall.rightQuotient (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hj : 0 < w j) (hD : ActualWeightedResidualBallSeparates w j u s) :
    ActualWeightedStabilizerBallQuotient w i hi x d.radius →
      ActualWeightedStabilizerBallQuotient w j hj u s :=
  imageFactor (d.projective hi) (actualWeightedStabilizerBallChart w j hj u s hD)
    (actualWeightedStabilizerBallChart_openEmbedding w j hj u s hD) (d.projective_range_right hi hj hD)

theorem ActualWeightedThirdBall.leftQuotient_openEmbedding (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hC : ActualWeightedResidualBallSeparates w i v r) :
    IsOpenEmbedding (d.leftQuotient hi hC) :=
  imageFactor_openEmbedding _ _ (d.projective_openEmbedding hi) _ _

theorem ActualWeightedThirdBall.rightQuotient_openEmbedding (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hj : 0 < w j) (hD : ActualWeightedResidualBallSeparates w j u s) :
    IsOpenEmbedding (d.rightQuotient hi hj hD) :=
  imageFactor_openEmbedding _ _ (d.projective_openEmbedding hi) _ _

theorem ActualWeightedThirdBall.leftQuotient_commutes (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hC : ActualWeightedResidualBallSeparates w i v r)
    (q : ActualWeightedStabilizerBallQuotient w i hi x d.radius) :
    actualWeightedStabilizerBallChart w i hi v r hC (d.leftQuotient hi hC q) = d.projective hi q :=
  imageFactor_commutes _ _ _ _ q

theorem ActualWeightedThirdBall.rightQuotient_commutes (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hj : 0 < w j) (hD : ActualWeightedResidualBallSeparates w j u s)
    (q : ActualWeightedStabilizerBallQuotient w i hi x d.radius) :
    actualWeightedStabilizerBallChart w j hj u s hD (d.rightQuotient hi hj hD q) = d.projective hi q :=
  imageFactor_commutes _ _ _ _ q

theorem ActualWeightedThirdBall.leftQuotient_mk (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hC : ActualWeightedResidualBallSeparates w i v r) (a : d.model) :
    d.leftQuotient hi hC (actualWeightedStabilizerBallMk w i hi x d.radius a) =
      actualWeightedStabilizerBallMk w i hi v r (d.leftLift a) := by
  apply (actualWeightedStabilizerBallChart_openEmbedding w i hi v r hC).injective
  exact (d.leftQuotient_commutes hi hC _).trans (d.projective_leftClass hi hC a).symm

theorem ActualWeightedThirdBall.rightQuotient_mk (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hj : 0 < w j) (hD : ActualWeightedResidualBallSeparates w j u s) (a : d.model) :
    d.rightQuotient hi hj hD (actualWeightedStabilizerBallMk w i hi x d.radius a) =
      actualWeightedStabilizerBallMk w j hj u s (d.rightLift a) := by
  apply (actualWeightedStabilizerBallChart_openEmbedding w j hj u s hD).injective
  exact (d.rightQuotient_commutes hi hj hD _).trans (d.projective_rightClass hi hj hD a).symm

theorem ActualWeightedThirdBall.commonImage (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hj : 0 < w j)
    (hC : ActualWeightedResidualBallSeparates w i v r) (hD : ActualWeightedResidualBallSeparates w j u s) :
    IsOpen (range (d.projective hi)) ∧
      complexQuotientMk w (sliceVector i x) ∈ range (d.projective hi) ∧
      range (d.projective hi) ⊆ range (actualWeightedStabilizerBallChart w i hi v r hC) ∩
        range (actualWeightedStabilizerBallChart w j hj u s hD) := by
  refine ⟨(d.projective_openEmbedding hi).isOpen_range,?_,
    fun _ h => ⟨d.projective_range_left hi hC h,d.projective_range_right hi hj hD h⟩⟩
  let a : d.model := ⟨x,Metric.mem_ball_self d.positive⟩
  exact ⟨actualWeightedStabilizerBallMk w i hi x d.radius a,rfl⟩

#print axioms ActualWeightedThirdBall.projective_openEmbedding
#print axioms ActualWeightedThirdBall.projective_range_left
#print axioms ActualWeightedThirdBall.projective_range_right
#print axioms ActualWeightedThirdBall.leftQuotient_openEmbedding
#print axioms ActualWeightedThirdBall.rightQuotient_openEmbedding
#print axioms ActualWeightedThirdBall.leftQuotient_commutes
#print axioms ActualWeightedThirdBall.rightQuotient_commutes
#print axioms ActualWeightedThirdBall.leftQuotient_mk
#print axioms ActualWeightedThirdBall.rightQuotient_mk
#print axioms ActualWeightedThirdBall.commonImage

end CannasHarness.Chapter24ActualWeightedThirdBall
