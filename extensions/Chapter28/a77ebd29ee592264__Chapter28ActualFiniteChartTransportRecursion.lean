import Mathlib.Algebra.Group.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
namespace CannasHarness.Chapter28ActualFiniteChartTransportRecursion
variable {I G : Type} [CommGroup G]

/-- Literal finite path transport: switch from the initial marking to
the first piece, integrate each piece's own transport, and switch in
the given order at the actual intermediate endpoints. -/
def actualFiniteChartTransport
    (g : ℕ→I→I→G) (T : ℕ→I→G) (start : I) (L : ℕ→I) : ℕ→G
  | 0 => g 0 start (L 0)
  | k+1 => g (k+1) (L k) (L (k+1))*T k (L k)*actualFiniteChartTransport g T start L k

/-- Actual comparison under every rechoice of chart labels for a
fixed finite subdivision. The old and new endpoint coordinates
differ by the exact true transition at that endpoint. -/
theorem actualFiniteChartTransport_compare
    (g : ℕ→I→I→G) (T : ℕ→I→G) (start : I) (A B : ℕ→I) (m : ℕ)
    (hInit : g 0 start (A 0)*g 0 (A 0) (B 0)=g 0 start (B 0))
    (hSwitch : ∀ k<m,T k (B k)*g k (A k) (B k)=g (k+1) (A k) (B k)*T k (A k))
    (hG0 : ∀ k<m,g (k+1) (A k) (B k)*g (k+1) (B k) (B (k+1))=g (k+1) (A k) (B (k+1)))
    (hG1 : ∀ k<m,g (k+1) (A k) (A (k+1))*g (k+1) (A (k+1)) (B (k+1))=
      g (k+1) (A k) (B (k+1))) :
    actualFiniteChartTransport g T start B m=
      g m (A m) (B m)*actualFiniteChartTransport g T start A m := by
  have C : ∀ l≤m,actualFiniteChartTransport g T start B l=
      g l (A l) (B l)*actualFiniteChartTransport g T start A l := by
    intro l hl
    induction l with
    | zero =>
      change g 0 start (B 0)=g 0 (A 0) (B 0)*g 0 start (A 0)
      rw [mul_comm,hInit]
    | succ k ih =>
      have hk : k<m := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hl
      have hk' : k≤m := Nat.le_of_lt hk
      rw [actualFiniteChartTransport,ih hk',actualFiniteChartTransport]
      calc
        _ = (g (k+1) (B k) (B (k+1))*(T k (B k)*g k (A k) (B k))) *
            actualFiniteChartTransport g T start A k := by ac_rfl
        _ = (g (k+1) (B k) (B (k+1))*(g (k+1) (A k) (B k)*T k (A k))) *
            actualFiniteChartTransport g T start A k := by rw [hSwitch k hk]
        _ = ((g (k+1) (A k) (B k)*g (k+1) (B k) (B (k+1)))*T k (A k)) *
            actualFiniteChartTransport g T start A k := by ac_rfl
        _ = (g (k+1) (A k) (B (k+1))*T k (A k)) *
            actualFiniteChartTransport g T start A k := by rw [hG0 k hk]
        _ = ((g (k+1) (A k) (A (k+1))*g (k+1) (A (k+1)) (B (k+1)))*T k (A k)) *
            actualFiniteChartTransport g T start A k := by rw [hG1 k hk]
        _ = _ := by ac_rfl
  exact C m (Nat.le_refl m)

/-- In the same endpoint chart there is no residual transition. This
is exact independence, not just agreement up to an integer period. -/
theorem actualFiniteChartTransport_same_end_chart
    (g : ℕ→I→I→G) (T : ℕ→I→G) (start : I) (A B : ℕ→I) (m : ℕ)
    (hEnd : A m=B m) (hDiag : g m (A m) (A m)=1)
    (hInit : g 0 start (A 0)*g 0 (A 0) (B 0)=g 0 start (B 0))
    (hSwitch : ∀ k<m,T k (B k)*g k (A k) (B k)=g (k+1) (A k) (B k)*T k (A k))
    (hG0 : ∀ k<m,g (k+1) (A k) (B k)*g (k+1) (B k) (B (k+1))=g (k+1) (A k) (B (k+1)))
    (hG1 : ∀ k<m,g (k+1) (A k) (A (k+1))*g (k+1) (A (k+1)) (B (k+1))=
      g (k+1) (A k) (B (k+1))) :
    actualFiniteChartTransport g T start B m=actualFiniteChartTransport g T start A m := by
  rw [actualFiniteChartTransport_compare g T start A B m hInit hSwitch hG0 hG1,←hEnd,hDiag,one_mul]

end CannasHarness.Chapter28ActualFiniteChartTransportRecursion
