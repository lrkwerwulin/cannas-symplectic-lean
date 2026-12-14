import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.GroupTheory.OrderOfElement

/-! Cannas §24.5, weighted projective example, on actual finite-dimensional
weighted complex coordinates. Use the literal radian circle and identify
the exact stabilizer from the gcd of the weights on the nonzero support. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
open scoped BigOperators

namespace CannasHarness.Chapter24WeightedSupportCircle

local notation "P" => (2 * Real.pi)
abbrev Radian := AddCircle (2 * Real.pi)
abbrev RadianGroup := Multiplicative Radian

private instance positive_radian_period : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def realPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem realPhase_eq_one_iff (t : ℝ) : realPhase t = 1 ↔ (t : Radian) = 0 := by
  rw [realPhase,Complex.exp_eq_one_iff,AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have he := congrArg Complex.im hk
    simpa [Complex.mul_I_im,← mul_assoc,zsmul_eq_mul,Complex.mul_re] using he.symm
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    rw [← hk,zsmul_eq_mul]
    push_cast
    ring

private theorem realPhase_eq_of_angle_eq {t s : ℝ} (h : (t : Radian) = s) :
    realPhase t = realPhase s := by
  change Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((s : ℂ) * Complex.I)
  rw [Complex.exp_eq_exp_iff_exp_sub_eq_one,← sub_mul,← Complex.ofReal_sub]
  apply (realPhase_eq_one_iff (t-s)).2
  rw [AddCircle.coe_sub,h,sub_self]

/-- The genuine phase uses any representative of the actual radian
quotient. The formula on every real representative is proved. -/
def circlePhase (g : Radian) : ℂ := realPhase (Quotient.out g)

theorem circlePhase_cast (t : ℝ) :
    circlePhase (t : Radian) = Complex.exp ((t : ℂ) * Complex.I) :=
  realPhase_eq_of_angle_eq (QuotientAddGroup.out_eq' (t : Radian))

private theorem circlePhase_add (a b : Radian) :
    circlePhase (a+b) = circlePhase a * circlePhase b := by
  refine QuotientAddGroup.induction_on a (fun t ↦ ?_)
  refine QuotientAddGroup.induction_on b (fun s ↦ ?_)
  change circlePhase ((t : Radian)+(s : Radian)) = circlePhase (t : Radian) * circlePhase (s : Radian)
  rw [← AddCircle.coe_add,circlePhase_cast,circlePhase_cast,circlePhase_cast,
    Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem circlePhase_unit_norm (g : Radian) : ‖circlePhase g‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem circlePhase_eq_one (g : Radian) : circlePhase g = 1 ↔ g = 0 := by
  exact (realPhase_eq_one_iff (Quotient.out g)).trans (by rw [QuotientAddGroup.out_eq' g])

variable {n : ℕ}

/-- The author's actual action on every complex coordinate with its
own natural weight. The multiplicative notation is only a type tag
on the actual additive radian circle. -/
@[reducible] def weightedAction (w : Fin n → ℕ) : MulAction RadianGroup (Fin n → ℂ) where
  smul g z i := circlePhase (w i • Multiplicative.toAdd g) * z i
  one_smul z := by
    funext i
    change circlePhase (w i • (0 : Radian)) * z i = z i
    rw [smul_zero,(circlePhase_eq_one 0).2 rfl,one_mul]
  mul_smul g h z := by
    funext i
    change circlePhase (w i • (Multiplicative.toAdd g + Multiplicative.toAdd h)) * z i =
      circlePhase (w i • Multiplicative.toAdd g) * (circlePhase (w i • Multiplicative.toAdd h) * z i)
    rw [nsmul_add,circlePhase_add,mul_assoc]

theorem weightedAction_actual_radians (w : Fin n → ℕ) (t : ℝ) (z : Fin n → ℂ) (i : Fin n) :
    letI := weightedAction w
    ((Multiplicative.ofAdd (t : Radian) : RadianGroup) • z) i =
      Complex.exp ((((w i : ℝ)*t : ℝ) : ℂ) * Complex.I) * z i := by
  letI := weightedAction w
  change circlePhase (w i • (t : Radian)) * z i = _
  rw [← AddCircle.coe_nsmul,circlePhase_cast,nsmul_eq_mul]

/-- The signed moment expression in the book's positive-weight convention. -/
def momentValue (w : Fin n → ℕ) (z : Fin n → ℂ) : ℝ :=
  - (1/2 : ℝ) * ∑ i, (w i : ℝ) * ‖z i‖ ^ 2

theorem momentValue_original_action_invariant (w : Fin n → ℕ) (g : RadianGroup) (z : Fin n → ℂ) :
    letI := weightedAction w
    momentValue w (g • z) = momentValue w z := by
  letI := weightedAction w
  apply congrArg (fun r : ℝ ↦ - (1/2 : ℝ) * r)
  apply Finset.sum_congr rfl
  intro i _
  change (w i : ℝ) * ‖circlePhase (w i • Multiplicative.toAdd g) * z i‖ ^ 2 =
    (w i : ℝ) * ‖z i‖ ^ 2
  rw [norm_mul,circlePhase_unit_norm,one_mul]

def activeCoordinates (z : Fin n → ℂ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ z i ≠ 0

private theorem mem_active (z : Fin n → ℂ) (i : Fin n) : i ∈ activeCoordinates z ↔ z i ≠ 0 := by
  classical
  simp only [activeCoordinates,Finset.mem_filter,Finset.mem_univ,true_and]

def activeWeightGcd (w : Fin n → ℕ) (z : Fin n → ℂ) : ℕ := (activeCoordinates z).gcd w

private theorem stabilizer_actual_iff_all (w : Fin n → ℕ) (g : RadianGroup) (z : Fin n → ℂ) :
    letI := weightedAction w
    g • z = z ↔ ∀ i ∈ activeCoordinates z, w i • Multiplicative.toAdd g = 0 := by
  letI := weightedAction w
  constructor
  · intro h i hi
    have hz := (mem_active z i).1 hi
    have he : circlePhase (w i • Multiplicative.toAdd g) * z i = 1 * z i :=
      (congrFun h i).trans (one_mul _).symm
    exact (circlePhase_eq_one _).1 (mul_right_cancel₀ hz he)
  · intro h
    funext i
    change circlePhase (w i • Multiplicative.toAdd g) * z i = z i
    by_cases hz : z i = 0
    · rw [hz,mul_zero]
    · rw [(circlePhase_eq_one _).2 (h i ((mem_active z i).2 hz)),one_mul]

/-- In all finite dimensions the stabilizer is exactly the torsion
subgroup of the actual circle cut out by the gcd of the active weights. -/
theorem actual_stabilizer_active_weight_gcd (w : Fin n → ℕ) (g : RadianGroup) (z : Fin n → ℂ) :
    letI := weightedAction w
    g • z = z ↔ activeWeightGcd w z • Multiplicative.toAdd g = 0 := by
  letI := weightedAction w
  rw [stabilizer_actual_iff_all]
  simp only [← addOrderOf_dvd_iff_nsmul_eq_zero,activeWeightGcd,Finset.dvd_gcd_iff]

theorem actual_active_weight_pos_on_negative_level (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (z : Fin n → ℂ) (hz : momentValue w z < 0) :
    0 < activeWeightGcd w z := by
  apply Nat.pos_of_ne_zero
  rw [activeWeightGcd,Finset.gcd_ne_zero_iff]
  by_contra hn
  have h0 : z = 0 := by
    funext i
    by_contra hi
    exact hn ⟨i,(mem_active z i).2 hi,(hw i).ne'⟩
  rw [h0] at hz
  simp [momentValue] at hz

/-- Positive support gcd gives an exact finite list of the actual
stabilizer elements, at the genuine equally spaced radian angles. -/
theorem actual_stabilizer_angles_on_negative_level (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (z : Fin n → ℂ) (hz : momentValue w z < 0) (g : RadianGroup) :
    letI := weightedAction w
    g • z = z ↔ ∃ j < activeWeightGcd w z,
      (((j : ℝ) / (activeWeightGcd w z : ℝ) * (2*Real.pi) : ℝ) : Radian) =
        Multiplicative.toAdd g := by
  letI := weightedAction w
  rw [actual_stabilizer_active_weight_gcd]
  exact AddCircle.nsmul_eq_zero_iff (p := P) (actual_active_weight_pos_on_negative_level w hw z hz)

private def angleFraction (d : ℕ) (m : Fin d) : ℝ := (m.val : ℝ) / (d : ℝ) * P

private theorem angleFraction_mem (d : ℕ) (hd : 0 < d) (m : Fin d) :
    angleFraction d m ∈ Ico (0 : ℝ) (0 + P) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmR : (m.val : ℝ) < (d : ℝ) := by exact_mod_cast m.isLt
  have hlt : (m.val : ℝ) / (d : ℝ) < 1 := (div_lt_one hdR).2 hmR
  exact ⟨mul_nonneg (div_nonneg (by positivity) hdR.le) Real.two_pi_pos.le,
    by simpa [angleFraction] using mul_lt_mul_of_pos_right hlt Real.two_pi_pos⟩

/-- The finite list has no repeats, so its length is the exact size
of the stabilizer of the genuine orbit representative. -/
theorem actual_stabilizer_equiv_finite_gcd (w : Fin n → ℕ)
    (hw : ∀ i, 0 < w i) (z : Fin n → ℂ) (hz : momentValue w z < 0) :
    letI := weightedAction w
    Nonempty (Fin (activeWeightGcd w z) ≃ {g : RadianGroup // g • z = z}) := by
  letI := weightedAction w
  let d := activeWeightGcd w z
  have hd : 0 < d := actual_active_weight_pos_on_negative_level w hw z hz
  let f : Fin d → {g : RadianGroup // g • z = z} := fun m ↦
    ⟨Multiplicative.ofAdd (angleFraction d m : Radian),
      (actual_stabilizer_angles_on_negative_level w hw z hz _).2 ⟨m.val,m.isLt,rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro m k h
    have hc : (angleFraction d m : Radian) = (angleFraction d k : Radian) :=
      congrArg (fun g : {g : RadianGroup // g • z = z} ↦ Multiplicative.toAdd g.val) h
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := P) (a := (0 : ℝ))
      (angleFraction_mem d hd m) (angleFraction_mem d hd k)).1 hc
    have ht : (m.val : ℝ) / (d : ℝ) = (k.val : ℝ) / (d : ℝ) :=
      mul_right_cancel₀ Real.two_pi_pos.ne' he
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have heq : (m.val : ℝ) = (k.val : ℝ) := by
      calc
        (m.val : ℝ) = (m.val : ℝ) / (d : ℝ) * (d : ℝ) := (div_mul_cancel₀ _ hdR).symm
        _ = (k.val : ℝ) / (d : ℝ) * (d : ℝ) := congrArg (fun t : ℝ ↦ t * (d : ℝ)) ht
        _ = (k.val : ℝ) := div_mul_cancel₀ _ hdR
    apply Fin.ext
    exact_mod_cast heq
  · intro g
    obtain ⟨j,hj,he⟩ := (actual_stabilizer_angles_on_negative_level w hw z hz g.val).1 g.property
    exact ⟨⟨j,hj⟩,Subtype.ext (congrArg Multiplicative.ofAdd he)⟩

#print axioms weightedAction_actual_radians
#print axioms momentValue_original_action_invariant
#print axioms actual_stabilizer_active_weight_gcd
#print axioms actual_stabilizer_angles_on_negative_level
#print axioms actual_stabilizer_equiv_finite_gcd
end CannasHarness.Chapter24WeightedSupportCircle
