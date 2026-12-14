import CannasHarness.Chapter17ActualKodairaThurstonCoverEndpointCriterion
import Mathlib.Topology.Path

/-! Path concatenation in the actual orbit quotient multiplies the unique
deck displacements of the anchored covering lifts, in traversal order. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

noncomputable section
open Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

def ktBasedLift {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) : C(I,Phase) :=
  ktActualPathLift p p.continuous x (hx.trans p.source.symm)

theorem ktBasedLift_zero {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) : ktBasedLift x hx p 0 = x :=
  ktActualPathLift_zero p p.continuous x _

theorem ktBasedLift_projection {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) (r : I) : ktProjection (ktBasedLift x hx p r) = p r :=
  ktActualPathLift_projection p p.continuous x _ r

theorem ktBasedLift_endpoint_exists {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) : ∃ γ : PrintedGamma, γ • x = ktBasedLift x hx p 1 :=
  (ktProjection_eq_iff_exists_smul x (ktBasedLift x hx p 1)).1
    (hx.trans ((ktBasedLift_projection x hx p 1).trans p.target).symm)

/-- The label is read from the endpoint of the true lift, not from an
assumed homomorphism on putative loop classes. -/
def ktBasedLoopLabel {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) : PrintedGamma :=
  Classical.choose (ktBasedLift_endpoint_exists x hx p)

theorem ktBasedLoopLabel_smul {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) : ktBasedLoopLabel x hx p • x = ktBasedLift x hx p 1 :=
  Classical.choose_spec (ktBasedLift_endpoint_exists x hx p)

theorem ktBasedLoopLabel_eq_iff {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) (γ : PrintedGamma) :
    ktBasedLoopLabel x hx p = γ ↔ ktBasedLift x hx p 1 = γ • x := by
  constructor
  · intro h
    rw [← h]
    exact (ktBasedLoopLabel_smul x hx p).symm
  · intro h
    exact IsCancelSMul.right_cancel (ktBasedLoopLabel x hx p) γ x
      ((ktBasedLoopLabel_smul x hx p).trans h)

def ktBasedNativeLift {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) : Path x (ktBasedLoopLabel x hx p • x) :=
  ⟨ktBasedLift x hx p, ktBasedLift_zero x hx p, (ktBasedLoopLabel_smul x hx p).symm⟩

theorem ktBasedLoopLabel_of_nativeLift {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p : Path q q) (γ : PrintedGamma)
    (F : Path x (γ • x)) (hF : ∀ r : I, ktProjection (F r) = p r) :
    ktBasedLoopLabel x hx p = γ := by
  have hE : (F : I → Phase) = ktBasedLift x hx p :=
    ktCoverPathLifts_eq p F (ktBasedLift x hx p) F.continuous (ktBasedLift x hx p).continuous
      hF (ktBasedLift_projection x hx p) (F.source.trans (ktBasedLift_zero x hx p).symm)
  exact (ktBasedLoopLabel_eq_iff x hx p γ).2 ((congrFun hE 1).symm.trans F.target)

@[simp] theorem ktBasedLoopLabel_refl {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) : ktBasedLoopLabel x hx (Path.refl q) = 1 := by
  refine ktBasedLoopLabel_of_nativeLift x hx (Path.refl q) 1
    ((Path.refl x).cast rfl (one_smul PrintedGamma x)) ?_
  intro r
  exact hx

/-- The second actual path lift must start at the endpoint of the first.
Its deck translate is the lift, and its own endpoint is the correctly
ordered product. This witnesses genuine native Path.trans downstairs. -/
theorem ktBasedLoopLabel_trans {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p r : Path q q) :
    ktBasedLoopLabel x hx (p.trans r) = ktBasedLoopLabel x hx p * ktBasedLoopLabel x hx r := by
  let γ := ktBasedLoopLabel x hx p
  let η := ktBasedLoopLabel x hx r
  let P := ktBasedNativeLift x hx p
  let Q := ktBasedNativeLift x hx r
  let Q' : Path (γ • x) ((γ * η) • x) :=
    (Q.map (continuous_const_smul γ)).cast rfl (mul_smul γ η x)
  refine ktBasedLoopLabel_of_nativeLift x hx (p.trans r) (γ * η) (P.trans Q') ?_
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact ktBasedLift_projection x hx p _
  · exact (ktProjection_smul γ _).trans (ktBasedLift_projection x hx r _)

/-- Reverse the actual lift and translate it back to the original anchor. -/
theorem ktBasedLoopLabel_symm {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (p : Path q q) : ktBasedLoopLabel x hx p.symm = (ktBasedLoopLabel x hx p)⁻¹ := by
  let γ := ktBasedLoopLabel x hx p
  let P := ktBasedNativeLift x hx p
  let F : Path x (γ⁻¹ • x) := (P.symm.map (continuous_const_smul γ⁻¹)).cast
    (inv_smul_smul γ x).symm rfl
  refine ktBasedLoopLabel_of_nativeLift x hx p.symm γ⁻¹ F ?_
  intro t
  exact (ktProjection_smul γ⁻¹ _).trans (ktBasedLift_projection x hx p (unitInterval.symm t))

theorem ktBasedLoopLabel_changeAnchor {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q)
    (δ : PrintedGamma) (hδ : ktProjection (δ • x) = q) (p : Path q q) :
    ktBasedLoopLabel (δ • x) hδ p = δ * ktBasedLoopLabel x hx p * δ⁻¹ := by
  let γ := ktBasedLoopLabel x hx p
  let P := ktBasedNativeLift x hx p
  have ht : (δ * γ * δ⁻¹) • (δ • x) = δ • (γ • x) := by
    rw [mul_smul,inv_smul_smul,mul_smul]
  let F : Path (δ • x) ((δ * γ * δ⁻¹) • (δ • x)) :=
    (P.map (continuous_const_smul δ)).cast rfl ht
  refine ktBasedLoopLabel_of_nativeLift (δ • x) hδ p (δ * γ * δ⁻¹) F ?_
  intro t
  exact (ktProjection_smul δ _).trans (ktBasedLift_projection x hx p t)

#print axioms ktBasedLoopLabel_eq_iff
#print axioms ktBasedLoopLabel_of_nativeLift
#print axioms ktBasedLoopLabel_refl
#print axioms ktBasedLoopLabel_trans
#print axioms ktBasedLoopLabel_symm
#print axioms ktBasedLoopLabel_changeAnchor

end CannasHarness.Ch17ActualKodairaThurston
