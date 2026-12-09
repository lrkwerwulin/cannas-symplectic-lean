import CannasHarness.CodexAIGCChapter24WeightedCircleNorthDisk
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Cannas §24.5 (PDF 158, printed p.150): the free open chart of the actual
weighted quotient is the positive second-coordinate gauge disk. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch24WeightedCircle

abbrev SouthDisk (k : ℕ) (ξ : ℝ) :=
  {w : ℂ // (k : ℝ) * Complex.normSq w < -2 * ξ}

abbrev SouthInvariant (k : ℕ) (ξ : ℝ) :=
  {v : weightedInvariantRange k ξ // 0 < v.val.1}

private def southHeight (k : ℕ) (ξ : ℝ) (w : ℂ) :=
  -2 * ξ - (k : ℝ) * Complex.normSq w

private theorem southHeight_pos (k : ℕ) (ξ : ℝ) (w : SouthDisk k ξ) :
    0 < southHeight k ξ w.val :=
  sub_pos.mpr w.property

/-- The representative with first coordinate w and strictly positive real
second coordinate. -/
def positiveSouthSlice (k : ℕ) (ξ : ℝ) (w : SouthDisk k ξ) : NegativeLevel k ξ := by
  refine ⟨(w.val, (Real.sqrt (southHeight k ξ w.val) : ℂ)), ?_⟩
  unfold moment
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (southHeight_pos k ξ w).le]
  unfold southHeight
  ring

theorem positiveSouthSlice_snd (k : ℕ) (ξ : ℝ) (w : SouthDisk k ξ) :
    (positiveSouthSlice k ξ w).val.2 = (Real.sqrt (southHeight k ξ w.val) : ℂ) ∧
    0 < Real.sqrt (southHeight k ξ w.val) :=
  ⟨rfl, Real.sqrt_pos.mpr (southHeight_pos k ξ w)⟩

private def southFormula (k : ℕ) (ξ : ℝ) (w : ℂ) : ℝ × ℂ :=
  (southHeight k ξ w, w * (Real.sqrt (southHeight k ξ w) : ℂ)^k)

private theorem southFormula_continuous (k : ℕ) (ξ : ℝ) :
    Continuous (southFormula k ξ) := by
  have h : Continuous (southHeight k ξ) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_normSq)
  exact h.prodMk (continuous_id.mul ((Complex.continuous_ofReal.comp h.sqrt).pow _))

private def southMap (k : ℕ) (ξ : ℝ) (w : SouthDisk k ξ) : SouthInvariant k ξ :=
  ⟨⟨southFormula k ξ w.val, by
    refine ⟨positiveSouthSlice k ξ w, ?_⟩
    change (Complex.normSq (Real.sqrt (southHeight k ξ w.val) : ℂ),
      w.val * (starRingEnd ℂ (Real.sqrt (southHeight k ξ w.val) : ℂ))^k)
      = southFormula k ξ w.val
    rw [Complex.conj_ofReal, Complex.normSq_ofReal, ← pow_two,
      Real.sq_sqrt (southHeight_pos k ξ w).le]
    rfl⟩, southHeight_pos k ξ w⟩

private def southInvValue (k : ℕ) (v : ℝ × ℂ) : ℂ :=
  v.2 / (Real.sqrt v.1 : ℂ)^k

private theorem southInvValue_normSq (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ)
    (v : SouthInvariant k ξ) :
    Complex.normSq (southInvValue k v.val.val) = (-2 * ξ - v.val.val.1) / k := by
  have hv := (weightedInvariantRange_equation k hk ξ v.val.property).2.2
  have hsn : (v.val.val.1 ^ k) ≠ 0 := pow_ne_zero _ v.property.ne'
  unfold southInvValue
  rw [map_div₀, map_pow, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt v.property.le, hv, mul_div_cancel_right₀ _ hsn]

private def southInv (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (v : SouthInvariant k ξ) :
    SouthDisk k ξ := by
  refine ⟨southInvValue k v.val.val, ?_⟩
  have h0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [southInvValue_normSq k hk ξ v, mul_comm (k : ℝ), div_mul_cancel₀ _ h0.ne']
  linarith [v.property]

private theorem southRoot_ne_zero {h : ℝ} (hh : 0 < h) (k : ℕ) :
    (Real.sqrt h : ℂ)^k ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.mpr hh).ne')

private def southDiskHomeomorphInv (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) :
    SouthDisk k ξ ≃ₜ SouthInvariant k ξ where
  toFun := southMap k ξ
  invFun := southInv k hk ξ
  left_inv w := by
    apply Subtype.ext
    exact mul_div_cancel_right₀ _ (southRoot_ne_zero (southHeight_pos k ξ w) k)
  right_inv v := by
    have h0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hheight : southHeight k ξ (southInv k hk ξ v).val = v.val.val.1 := by
      change -2 * ξ - (k : ℝ) * Complex.normSq (southInvValue k v.val.val) = v.val.val.1
      rw [southInvValue_normSq k hk ξ v, mul_comm (k : ℝ), div_mul_cancel₀ _ h0.ne']
      ring
    apply Subtype.ext
    apply Subtype.ext
    change (southHeight k ξ (southInv k hk ξ v).val,
      southInvValue k v.val.val * (Real.sqrt (southHeight k ξ (southInv k hk ξ v).val) : ℂ)^k)
        = v.val.val
    rw [hheight, southInvValue, div_mul_cancel₀ _ (southRoot_ne_zero v.property k)]
  continuous_toFun :=
    ((southFormula_continuous k ξ).comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  continuous_invFun := by
    have hc : Continuous (fun v : SouthInvariant k ξ => v.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_snd.comp hc).div
      ((Complex.continuous_ofReal.comp (continuous_fst.comp hc).sqrt).pow _)
      (fun v => southRoot_ne_zero v.property k)).subtype_mk _

/-- The actual open south subset of the weighted orbit quotient. -/
def weightedSouthOpen (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    Set (MulAction.orbitRel.Quotient Circle (NegativeLevel k ξ)) := by
  letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
  exact {q | 0 < ((negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ q).val).1}

theorem weightedSouthOpen_isOpen (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    IsOpen (weightedSouthOpen k hk ξ hξ) :=
  isOpen_lt continuous_const (continuous_fst.comp (continuous_subtype_val.comp
    (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ).continuous))

theorem weightedSouthOpen_mk_iff (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (z : NegativeLevel k ξ) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    Quotient.mk (MulAction.orbitRel Circle (NegativeLevel k ξ)) z ∈ weightedSouthOpen k hk ξ hξ
      ↔ z.val.2 ≠ 0 :=
  Complex.normSq_pos

/-- Disk homeomorphism for the actual quotient on z₂≠0, with no residual
identification. Its forward map is the orbit of the positive-real gauge. -/
def southDiskHomeomorphOrbitOpen (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    SouthDisk k ξ ≃ₜ weightedSouthOpen k hk ξ hξ :=
  (southDiskHomeomorphInv k hk ξ).trans
    (((negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ).subtype
      (p := weightedSouthOpen k hk ξ hξ)
      (q := fun v => 0 < v.val.1) (fun _ => Iff.rfl)).symm)

theorem southDiskHomeomorphOrbitOpen_apply (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (w : SouthDisk k ξ) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    (southDiskHomeomorphOrbitOpen k hk ξ hξ w).val =
      Quotient.mk (MulAction.orbitRel Circle (NegativeLevel k ξ)) (positiveSouthSlice k ξ w) := by
  apply (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ).injective
  change (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ)
        ((negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ).symm (southMap k ξ w).val) = _
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change southFormula k ξ w.val = weightedOrbitInvariant k (positiveSouthSlice k ξ w).val
  simp only [southFormula, weightedOrbitInvariant, positiveSouthSlice, Complex.normSq_ofReal,
    Complex.conj_ofReal]
  rw [← pow_two, Real.sq_sqrt (southHeight_pos k ξ w).le]

theorem negativeLevel_stabilizer_south (k : ℕ) (ξ : ℝ)
    (z : NegativeLevel k ξ) (hz : z.val.2 ≠ 0) (g : Circle) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    g ∈ MulAction.stabilizer Circle z ↔ g = 1 := by
  letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
  constructor
  · intro hg
    have he := congrArg (fun u : NegativeLevel k ξ => u.val.2) (MulAction.mem_stabilizer_iff.mp hg)
    change (g : ℂ) * z.val.2 = z.val.2 at he
    exact Circle.coe_eq_one.mp (mul_right_cancel₀ hz (he.trans (one_mul _).symm))
  · rintro rfl
    exact MulAction.mem_stabilizer_iff.mpr (one_smul _ _)

/-- The two literal open quotient charts cover the negative reduction. -/
theorem weightedNorthOpen_union_weightedSouthOpen (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0) :
    weightedNorthOpen k hk ξ hξ ∪ weightedSouthOpen k hk ξ hξ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  have ha := weightedInvariantRange_equation k hk ξ
    (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ q).property
  change (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ q).val.1 < -2 * ξ ∨
    0 < (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ q).val.1
  by_cases h : 0 < (negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ q).val.1
  · exact Or.inr h
  · exact Or.inl (by linarith)

/-- Lift of the overlap map from the punctured north gauge disk to the
south gauge disk, with the north root group still acting on the source. -/
def northToSouthFormula (k : ℕ) (ξ : ℝ) (w : ℂ) : ℂ :=
  ((sliceRadius k ξ w : ℂ) * (starRingEnd ℂ w)^k) /
    (Real.sqrt (Complex.normSq w) : ℂ)^k

theorem northToSouthFormula_contDiffOn (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) :
    ContDiffOn ℝ ⊤ (northToSouthFormula k ξ)
      {w : ℂ | Complex.normSq w < -2 * ξ ∧ w ≠ 0} := by
  have hns : ContDiff ℝ ⊤ (fun w : ℂ => Complex.normSq w) := by
    simp_rw [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  intro w hw
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr : ContDiffAt ℝ ⊤ (sliceRadius k ξ) w := by
    unfold sliceRadius
    exact (((contDiff_const.sub hns).div_const _).contDiffAt.sqrt
      (div_pos (sub_pos.mpr hw.1) hkR).ne')
  have hn := (Complex.normSq_pos.mpr hw.2).ne'
  have hs : ContDiffAt ℝ ⊤ (fun z : ℂ => (Real.sqrt (Complex.normSq z))⁻¹) w :=
    (hns.contDiffAt.sqrt hn).inv (Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hw.2)).ne'
  have hrc : ContDiffAt ℝ ⊤ (fun z : ℂ => (sliceRadius k ξ z : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hr
  have hsc : ContDiffAt ℝ ⊤ (fun z : ℂ => ((Real.sqrt (Complex.normSq z))⁻¹ : ℝ)) w := hs
  have hsc' : ContDiffAt ℝ ⊤ (fun z : ℂ => (((Real.sqrt (Complex.normSq z))⁻¹ : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w hsc
  have hconj : ContDiffAt ℝ ⊤ (fun z : ℂ => starRingEnd ℂ z) w :=
    Complex.conjCLE.contDiff.contDiffAt
  have hcalc := ((hrc.mul (hconj.pow k)).mul (hsc'.pow k)).contDiffWithinAt
    (s := {w : ℂ | Complex.normSq w < -2 * ξ ∧ w ≠ 0})
  change ContDiffWithinAt ℝ ⊤ (fun z : ℂ =>
    ((sliceRadius k ξ z : ℂ) * (starRingEnd ℂ z)^k) /
      (Real.sqrt (Complex.normSq z) : ℂ)^k) _ _
  simpa only [div_eq_mul_inv, Complex.ofReal_inv, inv_pow] using hcalc

theorem northToSouthFormula_eq_overlap (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (w : SliceDisk ξ) (hw : w.val ≠ 0) :
    let q := rootDiskHomeomorphOrbitOpen k hk ξ hξ
      (Quotient.mk (MulAction.orbitRel (circleRoots k) (SliceDisk ξ)) w)
    ∃ hq : q.val ∈ weightedSouthOpen k hk ξ hξ,
      ((southDiskHomeomorphOrbitOpen k hk ξ hξ).symm ⟨q.val, hq⟩).val =
        northToSouthFormula k ξ w.val := by
  let q := rootDiskHomeomorphOrbitOpen k hk ξ hξ
    (Quotient.mk (MulAction.orbitRel (circleRoots k) (SliceDisk ξ)) w)
  let e := negativeLevelOrbitHomeomorphInvariantRange k hk ξ hξ
  have hqn : e q.val = (northMap k hk ξ w).val := by
    change e (e.symm (rootDiskHomeomorphNorth k hk ξ hξ
      (Quotient.mk (MulAction.orbitRel (circleRoots k) (SliceDisk ξ)) w)).val) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hq : q.val ∈ weightedSouthOpen k hk ξ hξ := by
    change 0 < (e q.val).val.1
    rw [hqn]
    exact Complex.normSq_pos.mpr hw
  refine ⟨hq, ?_⟩
  change southInvValue k (e q.val).val = _
  rw [hqn]
  rfl

#print axioms northToSouthFormula_contDiffOn
#print axioms northToSouthFormula_eq_overlap
#print axioms positiveSouthSlice_snd
#print axioms weightedSouthOpen_isOpen
#print axioms weightedSouthOpen_mk_iff
#print axioms southDiskHomeomorphOrbitOpen
#print axioms southDiskHomeomorphOrbitOpen_apply
#print axioms negativeLevel_stabilizer_south
#print axioms weightedNorthOpen_union_weightedSouthOpen
end CannasHarness.Smooth.Ch24WeightedCircle
