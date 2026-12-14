import CannasHarness.Chapter30ActualNativeJointAffinePencil
import CannasHarness.Chapter30ActualLiteralLiouvilleSupport

/-! Exact coordinate determinant test for the true native
nondegeneracy of the raw two-form, before it has been packaged
as a symplectic form. All coordinate changes are genuine jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section
open Set Function Filter Topology Manifold Module Matrix
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30ActualJointPencil
open Ch30NativeChern Ch30ActualBasicBand Ch30ActualTopWedge Ch30LiteralLiouville

section Determinant
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι]
local notation "A₂" => E [⋀^Fin 2]→L[ℝ]ℝ

def actualClockTwoMatrix (b : Basis ι ℝ E) (a : A₂) : Matrix ι ι ℝ :=
  fun i j => a ![b i,b j]

theorem actual_clock_two_matrix_det_ne_zero_iff (b : Basis ι ℝ E) (a : A₂) :
    (actualClockTwoMatrix b a).det≠0 ↔
      ∀ x : E, (∀ y : E, a ![x,y]=0)→x=0 := by
  constructor
  · intro h u hu
    let M := actualClockTwoMatrix b a
    let x := b.equivFun u
    let B := actualAlternatingTwoBilin a.toAlternatingMap
    have hRad (i : ι) : B (b i) u=0 := by
      change a ![b i,u]=0
      rw [actual_alternating_two_slots_swap,hu,neg_zero]
    have hMul : M *ᵥ x=0 := by
      funext i
      change (∑ j,a ![b i,b j]*x j)=0
      calc
        _ = B (b i) (∑ j,x j • b j) := by
          simp only [map_sum,map_smul,smul_eq_mul]
          apply Finset.sum_congr rfl
          intro j _
          exact mul_comm _ _
        _ = B (b i) u := by rw [show ∑ j,x j • b j=u from b.sum_equivFun u]
        _ = 0 := hRad i
    have hx : x=0 := Matrix.eq_zero_of_mulVec_eq_zero h hMul
    exact b.equivFun.injective (hx.trans (map_zero b.equivFun).symm)
  · intro h
    exact (actual_nondegenerate_alternating_two_form_coordinate_det_pos b a h).ne'
end Determinant

section Chart
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def actualNativeTwoAtNondegenerate (A : Form E M 2) (x : M) : Prop :=
  ∀ u : E, (∀ v : E, A x ![u,v]=0) → u=0

theorem actual_native_two_at_nondegenerate_iff_chart
    (A : Form E M 2) (p : M) (y : E) (hy : y∈(chartAt E p).target) :
    actualNativeTwoAtNondegenerate A ((chartAt E p).symm y) ↔
      ∀ u : E, (∀ v : E, Form.inChart A p y ![u,v]=0) → u=0 := by
  let x := (chartAt E p).symm y
  let B : E→L[ℝ]E := mfderiv IE IE (chartAt E p).symm y
  have hBij : Bijective B := actual_original_inverse_chart_derivative_bijective p y hy
  have hAct (u v : E) : Form.inChart A p y ![u,v] = A x ![B u,B v] := by
    change A x (B ∘ (![u,v] : Fin 2→E))=_
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · intro H u h
    apply hBij.injective
    rw [map_zero]
    apply H (B u)
    intro z
    obtain ⟨v,rfl⟩ := hBij.surjective z
    exact (hAct u v).symm.trans (h v)
  · intro H u h
    obtain ⟨q,hq⟩ := hBij.surjective u
    have h0 : q=0 := H q (fun v => by rw [hAct,hq,h])
    rw [←hq,h0,map_zero]
end Chart

#print axioms actual_clock_two_matrix_det_ne_zero_iff
#print axioms actual_native_two_at_nondegenerate_iff_chart
end CannasHarness.Smooth.Ch30ActualJointPencil
