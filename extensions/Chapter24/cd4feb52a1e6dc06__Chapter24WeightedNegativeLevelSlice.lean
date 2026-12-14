import CannasHarness.Chapter24EffectiveWeightedProjectivization
import Mathlib.Analysis.Real.Sqrt

/-! The positive-pivot slice in the actual negative weighted circle level (Cannas §24.5).
The omitted pivot is a positive square root over the explicit open transverse ellipsoid.
All residual motions below are motions of the original real-radian action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

noncomputable section
open Set Topology
open scoped BigOperators

namespace CannasHarness.Chapter24WeightedNegativeLevelSlice
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization

variable {n : ℕ}

abbrev Remaining (i : Fin n) := {j : Fin n // j ≠ i} → ℂ

def forgetPivot (i : Fin n) (z : Fin n → ℂ) : Remaining i := fun j ↦ z j.val

def putPivot (i : Fin n) (a : ℂ) (v : Remaining i) : Fin n → ℂ :=
  fun j ↦ if h : j = i then a else v ⟨j,h⟩

@[simp] theorem putPivot_here (i : Fin n) (a : ℂ) (v : Remaining i) : putPivot i a v i = a := by
  simp [putPivot]

@[simp] theorem putPivot_other (i j : Fin n) (hj : j ≠ i) (a : ℂ) (v : Remaining i) :
    putPivot i a v j = v ⟨j,hj⟩ := by
  simp [putPivot,hj]

def transverseEnergy (w : Fin n → ℕ) (i : Fin n) (v : Remaining i) : ℝ :=
  ∑ j : {j : Fin n // j ≠ i}, (w j.val : ℝ) * ‖v j‖ ^ 2

theorem transverseEnergy_continuous (w : Fin n → ℕ) (i : Fin n) :
    Continuous (transverseEnergy w i) := by
  unfold transverseEnergy
  exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul ((continuous_apply j).norm.pow 2))

theorem sum_with_pivot (w : Fin n → ℕ) (i : Fin n) (z : Fin n → ℂ) :
    (∑ j, (w j : ℝ) * ‖z j‖ ^ 2) =
      transverseEnergy w i (forgetPivot i z) + (w i : ℝ) * ‖z i‖ ^ 2 := by
  change _ = (∑ j : {j : Fin n // j ≠ i}, (w j.val : ℝ) * ‖z j.val‖ ^ 2) + _
  have hS := Finset.sum_subtype (p := fun j : Fin n ↦ j ≠ i) (F := inferInstance)
    (Finset.univ.erase i)
    (fun _ ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _)))
    (fun j ↦ (w j : ℝ) * ‖z j‖^2)
  rw [← hS]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

def openEllipsoid (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) : Set (Remaining i) :=
  {v | transverseEnergy w i v < -2*ξ}

theorem openEllipsoid_isOpen (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) :
    IsOpen (openEllipsoid w i ξ) :=
  isOpen_lt (transverseEnergy_continuous w i) continuous_const

abbrev PivotSlice (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) :=
  {z : WeightedLevel w ξ // ∃ r : ℝ, 0 < r ∧ z.val i = (r : ℂ)}

def pivotRadius (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (v : Remaining i) : ℝ :=
  Real.sqrt ((-2*ξ - transverseEnergy w i v) / (w i : ℝ))

theorem pivotRadius_pos (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (v : openEllipsoid w i ξ) : 0 < pivotRadius w i ξ v.val := by
  have hiR : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hi
  exact Real.sqrt_pos.2 (div_pos (sub_pos.2 v.property) hiR)

theorem pivotRadius_energy (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (v : openEllipsoid w i ξ) :
    (w i : ℝ) * (pivotRadius w i ξ v.val)^2 = -2*ξ - transverseEnergy w i v.val := by
  have hiR : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hi
  rw [pivotRadius, Real.sq_sqrt (div_nonneg (sub_nonneg.2 v.property.le) hiR.le)]
  rw [mul_comm, div_mul_cancel₀ _ hiR.ne']

theorem pivotRadius_continuous (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) :
    Continuous (pivotRadius w i ξ) :=
  Real.continuous_sqrt.comp ((continuous_const.sub (transverseEnergy_continuous w i)).div_const _)

def fillPivot (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (v : openEllipsoid w i ξ) : PivotSlice w i ξ := by
  let r := pivotRadius w i ξ v.val
  let z := putPivot i (r : ℂ) v.val
  have hr := pivotRadius_pos w i ξ hi v
  have hz : forgetPivot i z = v.val := by
    funext j
    exact putPivot_other i j.val j.property (r : ℂ) v.val
  have hp : z i = (r : ℂ) := putPivot_here i (r : ℂ) v.val
  refine ⟨⟨z,?_⟩,r,hr,hp⟩
  rw [momentValue,sum_with_pivot,hz,hp,Complex.norm_real,Real.norm_of_nonneg hr.le,
    show (w i : ℝ)*r^2 = -2*ξ-transverseEnergy w i v.val from pivotRadius_energy w i ξ hi v]
  ring

def erasePivot (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (x : PivotSlice w i ξ) : openEllipsoid w i ξ :=
  ⟨forgetPivot i x.val.val,by
    obtain ⟨r,hr,hp⟩ := x.property
    have hm := x.val.property
    rw [momentValue,sum_with_pivot,hp,Complex.norm_real,Real.norm_of_nonneg hr.le] at hm
    have hiR : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hi
    have hk : 0 < (w i : ℝ)*r^2 := mul_pos hiR (pow_pos hr 2)
    change transverseEnergy w i (forgetPivot i x.val.val) < -2*ξ
    linarith⟩

theorem fillPivot_coordinates (w : Fin n → ℕ) (i j : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (v : openEllipsoid w i ξ) :
    (fillPivot w i ξ hi v).val.val j =
      putPivot i ((pivotRadius w i ξ v.val : ℝ) : ℂ) v.val j := rfl

private theorem erase_fill (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (v : openEllipsoid w i ξ) : erasePivot w i ξ hi (fillPivot w i ξ hi v) = v := by
  apply Subtype.ext
  funext j
  exact putPivot_other i j.val j.property _ (v.val)

private theorem fill_erase (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (x : PivotSlice w i ξ) : fillPivot w i ξ hi (erasePivot w i ξ hi x) = x := by
  obtain ⟨r,hr,hp⟩ := x.property
  have hm := x.val.property
  rw [momentValue,sum_with_pivot,hp,Complex.norm_real,Real.norm_of_nonneg hr.le] at hm
  have hE : -2*ξ - transverseEnergy w i (forgetPivot i x.val.val) = (w i : ℝ)*r^2 := by linarith
  have hiR : (0 : ℝ) ≠ (w i : ℝ) := Ne.symm (by exact_mod_cast hi.ne')
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change putPivot i ((pivotRadius w i ξ (forgetPivot i x.val.val) : ℝ) : ℂ)
    (forgetPivot i x.val.val) j = x.val.val j
  by_cases hj : j = i
  · subst j
    rw [putPivot_here,hp,pivotRadius,hE,mul_comm,mul_div_cancel_right₀ _ hiR.symm,Real.sqrt_sq hr.le]
  · exact putPivot_other i j hj _ _

/-- The explicit open ellipsoid is the actual positive-pivot slice of the same moment level. -/
def openEllipsoidHomeomorphSlice (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) :
    openEllipsoid w i ξ ≃ₜ PivotSlice w i ξ := by
  let f := fillPivot w i ξ hi
  let g := erasePivot w i ξ hi
  refine ⟨⟨f,g,erase_fill w i ξ hi,fill_erase w i ξ hi⟩,?_ ,?_⟩
  · change Continuous f
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      have h : (fun v : openEllipsoid w i ξ ↦ (f v).val.val i) =
          (fun v ↦ ((pivotRadius w i ξ v.val : ℝ) : ℂ)) :=
        funext fun v ↦ putPivot_here i _ v.val
      have hc : Continuous (fun v : openEllipsoid w i ξ ↦ ((pivotRadius w i ξ v.val : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((pivotRadius_continuous w i ξ).comp continuous_subtype_val)
      exact h.symm ▸ hc
    · have h : (fun v : openEllipsoid w i ξ ↦ (f v).val.val j) =
          (fun v ↦ v.val ⟨j,hj⟩) := funext fun v ↦ putPivot_other i j hj _ _
      have hc : Continuous (fun v : openEllipsoid w i ξ ↦ v.val ⟨j,hj⟩) :=
        (continuous_apply (⟨j,hj⟩ : {j : Fin n // j ≠ i})).comp continuous_subtype_val
      exact h.symm ▸ hc
  · change Continuous g
    apply Continuous.subtype_mk
    exact continuous_pi fun j ↦ (continuous_apply j.val).comp
      (continuous_subtype_val.comp continuous_subtype_val)

theorem norm_circlePhase (t : Radian) : ‖circlePhase t‖ = 1 := by
  refine QuotientAddGroup.induction_on t fun r ↦ ?_
  rw [circlePhase_cast]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem circlePhase_one_iff (t : Radian) : circlePhase t = 1 ↔ t = 0 := by
  refine QuotientAddGroup.induction_on t fun r ↦ ?_
  rw [circlePhase_cast,Complex.exp_eq_one_iff,AddCircle.coe_eq_zero_iff]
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

def pivotPower (k : ℕ) : RadianGroup →* RadianGroup where
  toFun := radianPower k
  map_one' := by
    change Multiplicative.ofAdd (k • (0 : Radian)) = 1
    simp
  map_mul' := radianPower_preserves_product k

abbrev RealResidual (w : Fin n → ℕ) (i : Fin n) := (pivotPower (w i)).ker

theorem mem_realResidual_iff_angles (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) (g : RadianGroup) :
    g ∈ RealResidual w i ↔ ∃ m < w i,
      (((m : ℝ)/(w i : ℝ)*(2*Real.pi) : ℝ) : Radian) = Multiplicative.toAdd g := by
  rw [MonoidHom.mem_ker]
  change Multiplicative.ofAdd (w i • Multiplicative.toAdd g) = Multiplicative.ofAdd (0 : Radian) ↔ _
  rw [Multiplicative.ofAdd.injective.eq_iff]
  exact AddCircle.nsmul_eq_zero_iff (p := (2*Real.pi)) hi

def transverseRotate (w : Fin n → ℕ) (i : Fin n) (g : RadianGroup)
    (v : Remaining i) : Remaining i :=
  fun j ↦ circlePhase (w j.val • Multiplicative.toAdd g) * v j

theorem transverseRotate_energy (w : Fin n → ℕ) (i : Fin n) (g : RadianGroup) (v : Remaining i) :
    transverseEnergy w i (transverseRotate w i g v) = transverseEnergy w i v := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [transverseRotate,norm_mul,norm_circlePhase,one_mul]

def rotateEllipsoid (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (g : RadianGroup)
    (v : openEllipsoid w i ξ) : openEllipsoid w i ξ :=
  ⟨transverseRotate w i g v.val,by
    have h := v.property
    change transverseEnergy w i (transverseRotate w i g v.val) < -2*ξ
    rwa [transverseRotate_energy]⟩

theorem pivotSlice_equivariant (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (g : RealResidual w i) (v : openEllipsoid w i ξ) :
    weightedSMul w g.val (fillPivot w i ξ hi v).val.val =
      (fillPivot w i ξ hi (rotateEllipsoid w i ξ g.val v)).val.val := by
  have hphase : circlePhase (w i • Multiplicative.toAdd g.val) = 1 := by
    apply (circlePhase_one_iff _).2
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp g.property)
  funext j
  change circlePhase (w j • Multiplicative.toAdd g.val) *
    putPivot i ((pivotRadius w i ξ v.val : ℝ) : ℂ) v.val j =
    putPivot i ((pivotRadius w i ξ (transverseRotate w i g.val v.val) : ℝ) : ℂ)
      (transverseRotate w i g.val v.val) j
  by_cases hj : j = i
  · subst j
    simp only [putPivot_here,hphase,one_mul,pivotRadius,transverseRotate_energy]
  · simp only [putPivot_other i j hj,transverseRotate]

/-- There are no extra identifications between true positive-pivot representatives:
every real circle rotation relating them lies in the actual residual subgroup. -/
theorem weighted_positivePivot_orbit_iff (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i)
    (v u : openEllipsoid w i ξ) :
    (∃ g : RadianGroup, weightedSMul w g (fillPivot w i ξ hi v).val.val =
      (fillPivot w i ξ hi u).val.val) ↔
    ∃ g : RealResidual w i, rotateEllipsoid w i ξ g.val v = u := by
  constructor
  · rintro ⟨g,hg⟩
    have hp := congrFun hg i
    change circlePhase (w i • Multiplicative.toAdd g) *
      putPivot i ((pivotRadius w i ξ v.val : ℝ) : ℂ) v.val i =
      putPivot i ((pivotRadius w i ξ u.val : ℝ) : ℂ) u.val i at hp
    simp only [putPivot_here] at hp
    have hnorm := congrArg norm hp
    rw [norm_mul,norm_circlePhase,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (pivotRadius_pos w i ξ hi v).le,
      Real.norm_of_nonneg (pivotRadius_pos w i ξ hi u).le] at hnorm
    rw [← hnorm] at hp
    have hr : (↑(pivotRadius w i ξ v.val) : ℂ) ≠ 0 := by
      exact_mod_cast (pivotRadius_pos w i ξ hi v).ne'
    have hphase := mul_right_cancel₀ hr (hp.trans (one_mul _).symm)
    have hgker : g ∈ RealResidual w i := by
      apply MonoidHom.mem_ker.mpr
      exact congrArg Multiplicative.ofAdd ((circlePhase_one_iff _).1 hphase)
    let k : RealResidual w i := ⟨g,hgker⟩
    refine ⟨k,?_⟩
    apply (openEllipsoidHomeomorphSlice w i ξ hi).injective
    apply Subtype.ext
    apply Subtype.ext
    exact (pivotSlice_equivariant w i ξ hi k v).symm.trans hg
  · rintro ⟨g,hg⟩
    exact ⟨g.val,(pivotSlice_equivariant w i ξ hi g v).trans (congrArg
      (fun y ↦ (fillPivot w i ξ hi y).val.val) hg)⟩

/-- Every actual real orbit of the negative level with nonzero pivot meets the
positive-pivot slice. The chosen angle is only algebraic; it is not a global lift. -/
theorem every_nonzeroPivot_real_orbit_meets_slice (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ)
    (hi : 0 < w i) (z : WeightedLevel w ξ) (hz : z.val i ≠ 0) :
    ∃ (g : RadianGroup) (v : openEllipsoid w i ξ),
      weightedSMul w g z.val = (fillPivot w i ξ hi v).val.val := by
  let a := z.val i
  let t := -(Complex.arg a)/(w i : ℝ)
  let g : RadianGroup := Multiplicative.ofAdd (t : Radian)
  letI := circleLevelAction w ξ
  let y : WeightedLevel w ξ := g • z
  have hiR : (w i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  have ht : (w i : ℝ)*t = -Complex.arg a := by
    exact (mul_comm _ _).trans (div_mul_cancel₀ _ hiR)
  have hformula : y.val i = Complex.exp ((-(Complex.arg a) : ℝ) * Complex.I) * a := by
    letI := weightedAction w
    change ((Multiplicative.ofAdd (t : Radian) : RadianGroup) • z.val) i = _
    rw [weightedAction_actual_radians w t z.val i,ht]
  let c := Complex.exp ((Complex.arg a : ℂ)*Complex.I)
  have ha : (‖a‖ : ℂ)*c = a := Complex.norm_mul_exp_arg_mul_I a
  have hp : y.val i = (‖a‖ : ℂ) := by
    rw [hformula,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    change c⁻¹*a = (‖a‖ : ℂ)
    calc
      c⁻¹*a = c⁻¹*((‖a‖ : ℂ)*c) := congrArg (fun x : ℂ ↦ c⁻¹*x) ha.symm
      _ = ((‖a‖ : ℂ)*c)*c⁻¹ := mul_comm _ _
      _ = (‖a‖ : ℂ) := by rw [mul_assoc,mul_inv_cancel₀ (Complex.exp_ne_zero _),mul_one]
  let s : PivotSlice w i ξ := ⟨y,‖a‖,norm_pos_iff.mpr hz,hp⟩
  exact ⟨g,erasePivot w i ξ hi s,(congrArg (fun x : PivotSlice w i ξ ↦ x.val.val)
    (fill_erase w i ξ hi s)).symm⟩

#print axioms openEllipsoid_isOpen
#print axioms openEllipsoidHomeomorphSlice
#print axioms mem_realResidual_iff_angles
#print axioms pivotSlice_equivariant
#print axioms weighted_positivePivot_orbit_iff
#print axioms every_nonzeroPivot_real_orbit_meets_slice
end CannasHarness.Chapter24WeightedNegativeLevelSlice
