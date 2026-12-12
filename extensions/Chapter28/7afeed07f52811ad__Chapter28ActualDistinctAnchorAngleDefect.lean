import CannasHarness.Chapter28ActualCornerPeriodDifference

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualDistinctAnchorAngleDefect
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualCornerPeriodDifference

variable {I J:Type}
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "P" => ((J→Circle)×(I→Circle))
local notation "ep" => (actualStockCornerPairPeriodExp (I:=I) (J:=J))

/-- The actual pair of period-one tori has precisely the
pointwise signed integer lattice as its kernel. -/
theorem actualStockCornerPairPeriodExp_eq_one_iff
    (v:Uᵃ) : ep v=1 ↔ ∀i:I⊕J,v i∈range (Int.cast:ℤ→ℝ) := by
  constructor
  · intro h i
    have h₀ : ep (0:Uᵃ)=1 := Prod.ext actualStockPeriodExp_zero actualStockPeriodExp_zero
    have h' := actualStockCornerPairPeriodExp_eq_integerDifference v 0 (h.trans h₀.symm) i
    simpa only [sub_zero] using h'
  · intro h
    apply Prod.ext
    · funext j
      obtain ⟨n,hn⟩ := h (Sum.inr j)
      change Circle.exp (2*Real.pi*v (Sum.inr j))=1
      rw [←hn]
      exact Circle.exp_two_pi_mul_int n
    · funext i
      obtain ⟨n,hn⟩ := h (Sum.inl i)
      change Circle.exp (2*Real.pi*v (Sum.inl i))=1
      rw [←hn]
      exact Circle.exp_two_pi_mul_int n

variable {Z:Type} [TopologicalSpace Z]

/-- Three independently centered angles with their literal
constant phases. The angle defect is constant on the genuine
preconnected domain, and its exponential is the *ratio of the
anchor phases*, not necessarily the identity. -/
theorem actualStockDistinctAnchorAngleDefect_constant
    (D:Set Z) (hD:IsPreconnected D) (q:Z) (hq:q∈D)
    (a b w:Z→Uᵃ) (ha:ContinuousOn a D) (hb:ContinuousOn b D) (hw:ContinuousOn w D)
    (C₀₁ C₁₂ C₀₂:P)
    (hComp:∀u∈D,C₀₂*ep (w u)=(C₁₂*C₀₁)*ep (b u+a u)) :
    let k := w q-(b q+a q)
    ep k=(C₁₂*C₀₁)/C₀₂ ∧ EqOn (fun u↦w u-(b u+a u)) (fun _↦k) D := by
  let err : Z→Uᵃ := fun u↦w u-(b u+a u)
  have he (u:Z) (hu:u∈D) : ep (err u)=(C₁₂*C₀₁)/C₀₂ := by
    apply mul_right_cancel (b:=ep (b u+a u))
    have heAdd : ep (err u)*ep (b u+a u)=ep (w u) := by
      rw [←actualStockCornerPairPeriodExp_add]
      change ep (w u-(b u+a u)+(b u+a u))=ep (w u)
      rw [sub_add_cancel]
    rw [heAdd]
    apply mul_left_cancel (a:=C₀₂)
    calc
      C₀₂*ep (w u)=(C₁₂*C₀₁)*ep (b u+a u) := hComp u hu
      _=C₀₂*(((C₁₂*C₀₁)/C₀₂)*ep (b u+a u)) := by
        rw [←mul_assoc,mul_comm C₀₂ ((C₁₂*C₀₁)/C₀₂),div_mul_cancel]
  have hC := actualStockCornerPeriodDifference_constant D hD err (fun _↦err q)
    (hw.sub (hb.add ha)) continuousOn_const (fun u hu↦(he u hu).trans (he q hq).symm) q hq
  refine ⟨he q hq,?_⟩
  intro u hu
  exact sub_eq_zero.mp (by simpa only [sub_self] using hC u hu)

/-- In the genuinely distinct-anchor case integrality is equivalent
to the three individual anchor phases accidentally satisfying the
product. It is not part of the affine-defect hypotheses. -/
theorem actualStockAnchorPhaseRatio_integral_iff
    (k:Uᵃ) (C₀₁ C₁₂ C₀₂:P) (h:ep k=(C₁₂*C₀₁)/C₀₂) :
    (∀i:I⊕J,k i∈range (Int.cast:ℤ→ℝ)) ↔ C₀₂=C₁₂*C₀₁ := by
  rw [←actualStockCornerPairPeriodExp_eq_one_iff,h,div_eq_one]
  exact eq_comm

#print axioms actualStockCornerPairPeriodExp_eq_one_iff
#print axioms actualStockDistinctAnchorAngleDefect_constant
#print axioms actualStockAnchorPhaseRatio_integral_iff
end CannasHarness.Chapter28ActualDistinctAnchorAngleDefect
