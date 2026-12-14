import CannasHarness.Chapter17ActualKodairaThurstonBasedLoopQuotient
import Mathlib.Algebra.Group.Equiv.Basic

/-! The fundamental loop group, defined as genuine based loops modulo
literal fixed-edge squares, is the original printed deck group.
The separately bundled Mathlib fundamental-group comparison is not needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

noncomputable section
open Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktBasedLoopLabel_surjective {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) :
    Surjective (ktBasedLoopLabel x hx) := by
  cases hx
  intro γ
  obtain ⟨p,P,hP⟩ := ktEveryGamma_is_actual_based_path_endpoint x γ
  exact ⟨p,ktBasedLoopLabel_of_nativeLift x rfl p γ P hP⟩

/-- The endpoint kernel is exactly the true based nullhomotopy relation. -/
theorem ktBasedLoopLabel_eq_one_iff_null {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p : Path q q) :
    ktBasedLoopLabel x hx p = 1 ↔ KTFixedEndpointHomotopy p (Path.refl q) q q := by
  have h := ktBasedHomotopy_iff_label x hx p (Path.refl q)
  rw [ktBasedLoopLabel_refl] at h
  exact h.symm

theorem ktActualLoopLabel_surjective {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) :
    Surjective (ktActualLoopLabel x hx) := by
  intro γ
  obtain ⟨p,hp⟩ := ktBasedLoopLabel_surjective x hx γ
  exact ⟨ktActualLoopClass p,hp⟩

/-- At every basepoint admitting the indicated lift, the actual path-class
group is isomorphic to the true printed group. Multiplication of path
classes traverses the first representative before the second. -/
def ktActualFundamentalLoopGroupEquiv {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) : KTActualBasedLoopGroup q ≃* PrintedGamma where
  toEquiv := Equiv.ofBijective (ktActualLoopLabel x hx)
    ⟨ktActualLoopLabel_injective x hx,ktActualLoopLabel_surjective x hx⟩
  map_mul' := ktActualLoopLabel_mul_aux x hx

theorem ktActualFundamentalLoopGroupEquiv_class {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p : Path q q) :
    ktActualFundamentalLoopGroupEquiv x hx (ktActualLoopClass p) = ktBasedLoopLabel x hx p := rfl

theorem ktActualFundamentalLoopGroup_at_every_point (q : ActualKTQuotient) :
    Nonempty (KTActualBasedLoopGroup q ≃* PrintedGamma) := by
  obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
  exact ⟨ktActualFundamentalLoopGroupEquiv x hx⟩

theorem ktActualFundamentalLoopGroupEquiv_changeAnchor {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (δ : PrintedGamma) (hδ : ktProjection (δ • x) = q)
    (a : KTActualBasedLoopGroup q) :
    ktActualFundamentalLoopGroupEquiv (δ • x) hδ a =
      δ * ktActualFundamentalLoopGroupEquiv x hx a * δ⁻¹ := by
  induction a using Quotient.inductionOn with
  | _ p => exact ktBasedLoopLabel_changeAnchor x hx δ hδ p

/-- For the reverse traversal ordering, taking the inverse of the
anchored endpoint label gives multiplicative order. This is only an
ordering identity on native paths, not a library group comparison. -/
theorem ktBasedLoopInverseLabel_reverseOrder {q : ActualKTQuotient} (x : Phase)
    (hx : ktProjection x = q) (p r : Path q q) :
    (ktBasedLoopLabel x hx (r.trans p))⁻¹ =
      (ktBasedLoopLabel x hx p)⁻¹ * (ktBasedLoopLabel x hx r)⁻¹ := by
  rw [ktBasedLoopLabel_trans,mul_inv_rev]

#print axioms ktBasedLoopLabel_surjective
#print axioms ktBasedLoopLabel_eq_one_iff_null
#print axioms ktActualLoopLabel_surjective
#print axioms ktActualFundamentalLoopGroupEquiv
#print axioms ktActualFundamentalLoopGroup_at_every_point
#print axioms ktActualFundamentalLoopGroupEquiv_changeAnchor
#print axioms ktBasedLoopInverseLabel_reverseOrder

end CannasHarness.Ch17ActualKodairaThurston
