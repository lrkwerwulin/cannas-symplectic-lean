import CannasHarness.CodexAIGCChapter29NativeHirzebruchIntrinsicSymplectic
import CannasHarness.CodexAIGCChapter29NativeHirzebruchNormalize

/-! The genuine residual coordinate torus on the exact quotient.
The first phase rotates v₀, the second rotates u₀. These commute
with the two reducing circles, and their quotient action is
effective, proved at a point with all four coordinates nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

def hirzResidualScale (g : HirzTorus) (z : HirzAmbient) : HirzAmbient :=
  (![ (g.2:ℂ)*z.1 0,z.1 1],![ (g.1:ℂ)*z.2 0,z.2 1])

theorem hirzResidualScale_one (z : HirzAmbient) : hirzResidualScale 1 z = z := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [hirzResidualScale]

theorem hirzResidualScale_mul (a b : HirzTorus) (z : HirzAmbient) :
    hirzResidualScale (a*b) z = hirzResidualScale a (hirzResidualScale b z) := by
  apply Prod.ext
  · funext i
    fin_cases i
    · change (((a.2*b.2 : Circle):ℂ))*z.1 0 = (a.2:ℂ)*((b.2:ℂ)*z.1 0)
      rw [Circle.coe_mul,mul_assoc]
    · rfl
  · funext i
    fin_cases i
    · change (((a.1*b.1 : Circle):ℂ))*z.2 0 = (a.1:ℂ)*((b.1:ℂ)*z.2 0)
      rw [Circle.coe_mul,mul_assoc]
    · rfl

theorem hirzResidualScale_commutes (n : ℕ) (g h : HirzTorus) (z : HirzAmbient) :
    hirzResidualScale g (hirzScale n h z) = hirzScale n h (hirzResidualScale g z) := by
  apply Prod.ext
  · funext i
    fin_cases i
    · exact mul_left_comm (g.2:ℂ) (((h.1*h.2^n : Circle):ℂ)) (z.1 0)
    · rfl
  · funext i
    fin_cases i
    · exact mul_left_comm (g.1:ℂ) (h.2:ℂ) (z.2 0)
    · rfl

private theorem hirzResidual_normSq (a : Circle) (z : ℂ) :
    Complex.normSq ((a:ℂ)*z) = Complex.normSq z := by
  rw [Complex.normSq_mul,Circle.normSq_coe,one_mul]

theorem hirzResidualScale_preserves_constraint (n : ℕ) (g : HirzTorus) (z : HirzAmbient) :
    hirzConstraint n (hirzResidualScale g z) = hirzConstraint n z := by
  change ((Complex.normSq ((g.2:ℂ)*z.1 0)+Complex.normSq (z.1 1))-1,
    Complex.normSq ((g.1:ℂ)*z.2 0)+Complex.normSq (z.2 1)+
      (n:ℝ)*Complex.normSq ((g.2:ℂ)*z.1 0)-((n:ℝ)+1)) = _
  rw [hirzResidual_normSq,hirzResidual_normSq]
  rfl

def hirzResidualLevel (n : ℕ) (g : HirzTorus) (z : HirzLevel n) : HirzLevel n :=
  ⟨hirzResidualScale g z.val,(hirzResidualScale_preserves_constraint n g z.val).trans z.property⟩

theorem hirzResidualLevel_sameOrbit (n : ℕ) (g : HirzTorus) (z w : HirzLevel n)
    (h : hirzOrbitRel n z w) : hirzOrbitRel n (hirzResidualLevel n g z) (hirzResidualLevel n g w) := by
  obtain ⟨a,ha⟩ := (hirzOrbitRel_iff n z w).1 h
  apply (hirzOrbitRel_iff n _ _).2
  refine ⟨a,?_⟩
  change hirzScale n a (hirzResidualScale g w.val) = hirzResidualScale g z.val
  rw [← hirzResidualScale_commutes,ha]

/-- The literal descended action on the already installed
Hirzebruch smooth quotient. -/
def hirzResidualAction (n : ℕ) (g : HirzTorus) : HirzQuotient n → HirzQuotient n :=
  Quotient.lift (fun z ↦ hirzClass n (hirzResidualLevel n g z))
    (fun z w h ↦ Quotient.sound (hirzResidualLevel_sameOrbit n g z w h))

theorem hirzResidualAction_class (n : ℕ) (g : HirzTorus) (z : HirzLevel n) :
    hirzResidualAction n g (hirzClass n z) = hirzClass n (hirzResidualLevel n g z) := rfl

theorem hirzResidualAction_one (n : ℕ) (q : HirzQuotient n) :
    hirzResidualAction n 1 q = q := by
  induction q using Quotient.inductionOn with
  | _ z =>
    exact congrArg (hirzClass n) (Subtype.ext (hirzResidualScale_one z.val))

theorem hirzResidualAction_mul (n : ℕ) (g h : HirzTorus) (q : HirzQuotient n) :
    hirzResidualAction n (g*h) q = hirzResidualAction n g (hirzResidualAction n h q) := by
  induction q using Quotient.inductionOn with
  | _ z =>
    exact congrArg (hirzClass n) (Subtype.ext (hirzResidualScale_mul g h z.val))

@[reducible] def hirzResidualMulAction (n : ℕ) : MulAction HirzTorus (HirzQuotient n) where
  smul := hirzResidualAction n
  one_smul := hirzResidualAction_one n
  mul_smul := hirzResidualAction_mul n

private def hirzBalancedPair : HirzUnitPair := by
  let a := Real.sqrt (1/2:ℝ)
  refine ⟨![(a:ℂ),(a:ℂ)],?_⟩
  have h : Complex.normSq ((a:ℂ)) = 1/2 := by
    rw [Complex.normSq_ofReal,← pow_two]
    exact Real.sq_sqrt (by norm_num)
  change Complex.normSq ((a:ℂ)) + Complex.normSq ((a:ℂ)) = 1
  rw [h]
  norm_num

private theorem hirzBalancedPair_ne_zero (i : Fin 2) : hirzBalancedPair.val i ≠ 0 := by
  have h : (↑(Real.sqrt (1/2:ℝ)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  fin_cases i <;> exact h

def hirzResidualWitness (n : ℕ) : HirzLevel n :=
  hirzLevelFromUnit n (hirzBalancedPair,hirzBalancedPair)

theorem hirzResidualWitness_coords (n : ℕ) (i : Fin 2) :
    (hirzResidualWitness n).val.1 i ≠ 0 ∧ (hirzResidualWitness n).val.2 i ≠ 0 := by
  refine ⟨hirzBalancedPair_ne_zero i,?_⟩
  change ((hirzRadius n hirzBalancedPair:ℝ):ℂ)*hirzBalancedPair.val i ≠ 0
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hirzRadius_pos n hirzBalancedPair).ne')
    (hirzBalancedPair_ne_zero i)

private theorem hirzPhase_eq_one {g : Circle} {z : ℂ} (hz : z ≠ 0) (h : (g:ℂ)*z = z) :
    g = 1 :=
  Circle.ext (mul_right_cancel₀ hz (h.trans (one_mul z).symm))

/-- The explicit interior orbit has trivial actual residual
stabilizer, including n=0; effectiveness follows immediately. -/
theorem hirzResidual_stabilizer_witness (n : ℕ) (g : HirzTorus)
    (h : hirzResidualAction n g (hirzClass n (hirzResidualWitness n)) =
      hirzClass n (hirzResidualWitness n)) : g = 1 := by
  let z := hirzResidualWitness n
  have hr : hirzOrbitRel n (hirzResidualLevel n g z) z := Quotient.exact h
  obtain ⟨a,ha⟩ := (hirzOrbitRel_iff n _ _).1 hr
  have h₁ : (a.1:ℂ)*z.val.1 1 = z.val.1 1 :=
    congrArg (fun p : HirzAmbient ↦ p.1 1) ha
  have h₂ : (a.2:ℂ)*z.val.2 1 = z.val.2 1 :=
    congrArg (fun p : HirzAmbient ↦ p.2 1) ha
  have ha₁ : a.1 = 1 := hirzPhase_eq_one (hirzResidualWitness_coords n 1).1 h₁
  have ha₂ : a.2 = 1 := hirzPhase_eq_one (hirzResidualWitness_coords n 1).2 h₂
  have ha' : a = 1 := Prod.ext ha₁ ha₂
  rw [ha',hirzScale_one] at ha
  have hf : (g.2:ℂ)*z.val.1 0 = z.val.1 0 :=
    (congrArg (fun p : HirzAmbient ↦ p.1 0) ha).symm
  have hb : (g.1:ℂ)*z.val.2 0 = z.val.2 0 :=
    (congrArg (fun p : HirzAmbient ↦ p.2 0) ha).symm
  exact Prod.ext (hirzPhase_eq_one (hirzResidualWitness_coords n 0).2 hb)
    (hirzPhase_eq_one (hirzResidualWitness_coords n 0).1 hf)

theorem hirzResidual_effective (n : ℕ) (g : HirzTorus)
    (h : ∀ q, hirzResidualAction n g q = q) : g = 1 :=
  hirzResidual_stabilizer_witness n g (h _)

end CannasHarness.Delzant.Ch29Hirzebruch
