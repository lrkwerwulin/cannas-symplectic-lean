import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! HW23 #2(c), p.206 b001, genuine topological Borel complement:
for the actual trivial free circle bundle, identify the literal diagonal
orbit quotient, its projection and a fiberwise contraction induced from
the given contractible free-space model. No de Rham comparison is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open Set Function
open scoped Topology

namespace CannasHarness.Smooth.HW23ActualTrivialBorel

variable (G B E : Type*) [AddGroup G] [AddAction G E]

/-- Actual diagonal action for the trivial principal bundle `B × G`:
fix the base, translate the circle coordinate, act by the given action
on the universal-space coordinate. -/
@[reducible]
def trivialDiagonalAction : AddAction G (B × G × E) where
  vadd a z := (z.1, a + z.2.1, a +ᵥ z.2.2)
  zero_vadd z := by
    rcases z with ⟨b,g,e⟩
    change (b,(0 : G) + g,(0 : G) +ᵥ e) = (b,g,e)
    rw [zero_add,zero_vadd]
  add_vadd a b z := by
    rcases z with ⟨x,g,e⟩
    change (x,(a + b) + g,(a + b) +ᵥ e) = (x,a + (b + g),a +ᵥ (b +ᵥ e))
    rw [add_assoc,add_vadd]

/-- Literal orbit relation of that actual diagonal action. -/
def trivialBorelRel : Setoid (B × G × E) :=
  letI := trivialDiagonalAction G B E
  AddAction.orbitRel G (B × G × E)

abbrev TrivialBorel := Quotient (trivialBorelRel G B E)

/-- The real representative map, not an assumed fiber-bundle coordinate. -/
def trivialBorelRepresentative (z : B × G × E) : B × E :=
  (z.1, -z.2.1 +ᵥ z.2.2)

theorem trivialBorelRepresentative_respects (a b : B × G × E)
    (hab : (trivialBorelRel G B E) a b) :
    trivialBorelRepresentative G B E a = trivialBorelRepresentative G B E b := by
  change ∃ g : G, (b.1,g + b.2.1,g +ᵥ b.2.2) = a at hab
  obtain ⟨g,rfl⟩ := hab
  change (b.1, -(g + b.2.1) +ᵥ (g +ᵥ b.2.2)) = (b.1, -b.2.1 +ᵥ b.2.2)
  rw [← add_vadd,neg_add_rev,add_assoc,neg_add_cancel,add_zero]

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [TopologicalSpace B]
  [TopologicalSpace E] [ContinuousVAdd G E]

/-- The actual orbit quotient is homeomorphic to `B × E` by the displayed
representative formula. The inverse uses the actual group identity
representative and the quotient topology, not an inverse supplied as data. -/
def actualTrivialBorelHomeo : TrivialBorel G B E ≃ₜ B × E where
  toFun := Quotient.lift (trivialBorelRepresentative G B E) (trivialBorelRepresentative_respects G B E)
  invFun z := Quotient.mk (trivialBorelRel G B E) (z.1,0,z.2)
  left_inv q := Quotient.inductionOn q (fun z => by
    apply Quotient.sound
    change ∃ g : G, (z.1,g + z.2.1,g +ᵥ z.2.2) = (z.1,0, -z.2.1 +ᵥ z.2.2)
    exact ⟨-z.2.1,by simp⟩)
  right_inv z := by
    rcases z with ⟨b,e⟩
    change (b, -(0 : G) +ᵥ e) = (b,e)
    simp
  continuous_toFun := by
    have hc : Continuous (trivialBorelRepresentative G B E) :=
      continuous_fst.prodMk (continuous_snd.fst.neg.vadd continuous_snd.snd)
    exact hc.quotient_lift _
  continuous_invFun :=
    continuous_quotient_mk'.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

theorem actualTrivialBorelHomeo_mk (b : B) (g : G) (e : E) :
    actualTrivialBorelHomeo G B E (Quotient.mk (trivialBorelRel G B E) (b,g,e)) =
      (b,-g +ᵥ e) :=
  rfl

theorem actualTrivialBorelHomeo_symm_pair (b : B) (e : E) :
    (actualTrivialBorelHomeo G B E).symm (b,e) =
      Quotient.mk (trivialBorelRel G B E) (b,0,e) :=
  rfl

/-- The literal Borel projection on the base, independently pinned on all
representatives to `[(b,g,e)] ↦ b`. -/
def actualTrivialBorelProjection (q : TrivialBorel G B E) : B :=
  (actualTrivialBorelHomeo G B E q).1

theorem actualTrivialBorelProjection_mk (b : B) (g : G) (e : E) :
    actualTrivialBorelProjection G B E (Quotient.mk (trivialBorelRel G B E) (b,g,e)) = b :=
  rfl

theorem actualTrivialBorelProjection_continuous :
    Continuous (actualTrivialBorelProjection G B E) :=
  continuous_fst.comp (actualTrivialBorelHomeo G B E).continuous

local notation "I" => Set.Icc (0 : ℝ) 1

/-- A given actual contraction of `E` produces a continuous homotopy from
the identity on the genuine Borel quotient to section-after-projection.
The base projection stays literally fixed for every homotopy time. -/
theorem actualTrivialBorel_fiberwise_contraction (e₀ : E) (C : I × E → E)
    (hC : Continuous C)
    (h₀ : ∀ e : E, C (⟨0,by simp⟩,e) = e)
    (h₁ : ∀ e : E, C (⟨1,by simp⟩,e) = e₀) :
    let π := actualTrivialBorelProjection G B E
    ∃ (s : B → TrivialBorel G B E) (K : I × TrivialBorel G B E → TrivialBorel G B E),
      Continuous s ∧ Continuous K ∧
      (∀ b, s b = Quotient.mk (trivialBorelRel G B E) (b,0,e₀)) ∧
      (∀ b, π (s b) = b) ∧
      (∀ q, K (⟨0,by simp⟩,q) = q) ∧
      (∀ q, K (⟨1,by simp⟩,q) = s (π q)) ∧
      (∀ t q, π (K (t,q)) = π q) ∧
      ((∀ t, C (t,e₀) = e₀) → ∀ t b, K (t,s b) = s b) := by
  let H := actualTrivialBorelHomeo G B E
  let π := actualTrivialBorelProjection G B E
  let s : B → TrivialBorel G B E := fun b => H.symm (b,e₀)
  let K : I × TrivialBorel G B E → TrivialBorel G B E :=
    fun z => H.symm (π z.2, C (z.1,(H z.2).2))
  have hP : Continuous π := actualTrivialBorelProjection_continuous G B E
  have hs : Continuous s := H.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hK : Continuous K := H.symm.continuous.comp ((hP.comp continuous_snd).prodMk
    (hC.comp (continuous_fst.prodMk (continuous_snd.comp (H.continuous.comp continuous_snd)))))
  refine ⟨s,K,hs,hK,fun b => actualTrivialBorelHomeo_symm_pair G B E b e₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    change (H (H.symm (b,e₀))).1 = b
    rw [H.apply_symm_apply]
  · intro q
    change H.symm (π q,C (⟨0,by simp⟩,(H q).2)) = q
    rw [h₀]
    exact H.symm_apply_apply q
  · intro q
    change H.symm (π q,C (⟨1,by simp⟩,(H q).2)) = H.symm (π q,e₀)
    rw [h₁]
  · intro t q
    change (H (H.symm (π q,C (t,(H q).2)))).1 = π q
    rw [H.apply_symm_apply]
  · intro hfix t b
    change H.symm ((H (H.symm (b,e₀))).1,C (t,(H (H.symm (b,e₀))).2)) = H.symm (b,e₀)
    rw [H.apply_symm_apply,hfix]

#print axioms trivialBorelRepresentative_respects
#print axioms actualTrivialBorelHomeo
#print axioms actualTrivialBorelProjection_continuous
#print axioms actualTrivialBorel_fiberwise_contraction

end CannasHarness.Smooth.HW23ActualTrivialBorel
