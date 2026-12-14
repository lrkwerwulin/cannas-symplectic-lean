import CannasHarness.Chapter24WeightedNegativeLevelSlice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Cannas §25.1: the classical Hopf projection from the actual diagonal
circle's unit level in ℂ² to the round unit two-sphere. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace CannasHarness.Chapter25ActualHopfRoundProjection
open Set Topology
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24WeightedNegativeLevelSlice

def unitWeights : Fin 2 → ℕ := fun _ => 1
def unitLevel : ℝ := -(1/2)
abbrev HopfS3 := WeightedLevel unitWeights unitLevel
abbrev RoundSpace := EuclideanSpace ℝ (Fin 3)
abbrev HopfS2 := Metric.sphere (0 : RoundSpace) 1
abbrev HopfQuotient := CircleReducedQuotient unitWeights unitLevel

theorem hopfSphere_unit (z : HopfS3) :
    Complex.normSq (z.val 0) + Complex.normSq (z.val 1) = 1 := by
  have h := z.property
  simp [momentValue,unitWeights,unitLevel,Fin.sum_univ_two] at h
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  linarith

/-- The literal original sphere of unit vectors in ℂ² is the original
unit-weight moment level with ξ=−1/2. -/
theorem original_unitSphere_eq :
    {z : Fin 2 → ℂ | momentValue unitWeights z = unitLevel} =
    {z : Fin 2 → ℂ | Complex.normSq (z 0) + Complex.normSq (z 1) = 1} := by
  ext z
  constructor
  · intro h; exact hopfSphere_unit ⟨z,h⟩
  · intro h
    change momentValue unitWeights z = unitLevel
    change Complex.normSq (z 0) + Complex.normSq (z 1) = 1 at h
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
    simp [momentValue,unitWeights,unitLevel,Fin.sum_univ_two]
    linarith

def spherePair (x y : ℂ) (h : Complex.normSq x + Complex.normSq y = 1) : HopfS3 := by
  refine ⟨![x,y],?_⟩
  change ![x,y] ∈ {z : Fin 2 → ℂ | momentValue unitWeights z = unitLevel}
  rw [original_unitSphere_eq]
  exact h

def hopfC (z : HopfS3) : ℂ := 2 * (z.val 0 * star (z.val 1))
def hopfHeight (z : HopfS3) : ℝ := Complex.normSq (z.val 0) - Complex.normSq (z.val 1)

theorem hopf_bilinear_sphere (z : HopfS3) :
    Complex.normSq (hopfC z) + hopfHeight z ^ 2 = 1 := by
  unfold hopfC hopfHeight
  have hu := hopfSphere_unit z
  simp only [Complex.normSq_mul,Complex.star_def,Complex.normSq_conj,Complex.normSq_ofNat]
  nlinarith [congrArg (fun x : ℝ => x^2) hu]

def roundCoord (c : ℂ) (t : ℝ) : RoundSpace :=
  WithLp.toLp 2 ![c.re,c.im,t]

@[simp] theorem roundCoord_zero (c : ℂ) (t : ℝ) : roundCoord c t 0 = c.re := rfl
@[simp] theorem roundCoord_one (c : ℂ) (t : ℝ) : roundCoord c t 1 = c.im := rfl
@[simp] theorem roundCoord_two (c : ℂ) (t : ℝ) : roundCoord c t 2 = t := rfl

theorem roundCoord_norm (c : ℂ) (t : ℝ) :
    ‖roundCoord c t‖^2 = Complex.normSq c+t^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp only [roundCoord_zero,roundCoord_one,roundCoord_two,Complex.normSq_apply]
  ring

def actualHopfRound (z : HopfS3) : HopfS2 := by
  refine ⟨roundCoord (hopfC z) (hopfHeight z),?_⟩
  rw [Metric.mem_sphere,dist_zero_right]
  have hz : ‖roundCoord (hopfC z) (hopfHeight z)‖^2 = 1 := by
    rw [roundCoord_norm,hopf_bilinear_sphere]
  nlinarith [norm_nonneg (roundCoord (hopfC z) (hopfHeight z))]

private theorem roundCoord_depairs (v : RoundSpace) :
    roundCoord (⟨v 0,v 1⟩ : ℂ) (v 2) = v := by
  ext i
  fin_cases i <;> rfl

private theorem hopfFibre_iff_pair (z w : HopfS3) :
    actualHopfRound z = actualHopfRound w ↔ hopfC z = hopfC w ∧ hopfHeight z = hopfHeight w := by
  constructor
  · intro h
    have hu := congrArg Subtype.val h
    change roundCoord (hopfC z) (hopfHeight z) = roundCoord (hopfC w) (hopfHeight w) at hu
    exact ⟨Complex.ext (congrArg (fun a : RoundSpace => a 0) hu)
      (congrArg (fun a : RoundSpace => a 1) hu),congrArg (fun a : RoundSpace => a 2) hu⟩
  · rintro ⟨hc,ht⟩
    apply Subtype.ext
    change roundCoord (hopfC z) (hopfHeight z) = roundCoord (hopfC w) (hopfHeight w)
    rw [hc,ht]

def rotate (g : RadianGroup) (z : HopfS3) : HopfS3 :=
  letI := circleLevelAction unitWeights unitLevel
  g • z

theorem rotate_coordinate (g : RadianGroup) (z : HopfS3) (i : Fin 2) :
    (rotate g z).val i = circlePhase (Multiplicative.toAdd g) * z.val i := by
  change circlePhase (unitWeights i • Multiplicative.toAdd g) * z.val i = _
  rw [unitWeights,one_nsmul]

private theorem phase_unit_tensor (t : Radian) :
    circlePhase t * star (circlePhase t) = 1 := by
  have hs : Complex.normSq (circlePhase t) = 1 := by
    rw [Complex.normSq_eq_norm_sq,norm_circlePhase,one_pow]
  simp only [Complex.star_def,Complex.mul_conj,hs,Complex.ofReal_one]

theorem actualHopfRound_rotation (g : RadianGroup) (z : HopfS3) :
    actualHopfRound (rotate g z) = actualHopfRound z := by
  apply (hopfFibre_iff_pair _ _).2
  have hs : Complex.normSq (circlePhase (Multiplicative.toAdd g)) = 1 := by
    rw [Complex.normSq_eq_norm_sq,norm_circlePhase,one_pow]
  constructor
  · unfold hopfC
    rw [rotate_coordinate,rotate_coordinate,star_mul]
    let u := circlePhase (Multiplicative.toAdd g)
    change 2 * (u * z.val 0 * (star (z.val 1) * star u)) = _
    rw [show 2*(u*z.val 0*(star (z.val 1)*star u)) =
      (u*star u)*(2*(z.val 0*star (z.val 1))) by ring,
      phase_unit_tensor (Multiplicative.toAdd g),one_mul]
  · simp only [hopfHeight,rotate_coordinate,Complex.normSq_mul,hs,one_mul]

private theorem circlePhase_surj_units (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ g : RadianGroup, circlePhase (Multiplicative.toAdd g) = u := by
  refine ⟨Multiplicative.ofAdd ((u.arg : ℝ) : Radian),?_⟩
  change circlePhase ((u.arg : ℝ) : Radian) = u
  rw [circlePhase_cast]
  simpa only [hu,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u

private theorem equal_coordinate_norms (z w : HopfS3)
    (hh : hopfHeight z = hopfHeight w) : ∀ i : Fin 2, ‖z.val i‖ = ‖w.val i‖ := by
  have hz := hopfSphere_unit z
  have hw := hopfSphere_unit w
  unfold hopfHeight at hh
  intro i
  have he : Complex.normSq (z.val i) = Complex.normSq (w.val i) := by
    fin_cases i
    · change Complex.normSq (z.val 0) = Complex.normSq (w.val 0)
      linarith
    · change Complex.normSq (z.val 1) = Complex.normSq (w.val 1)
      linarith
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at he
  exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) he.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) he.ge)

/-- The fibers of the literal round projection are exactly the original
diagonal phase orbits. No local angle or representative is supplied. -/
theorem actualHopfRound_fibers (z w : HopfS3) :
    actualHopfRound z = actualHopfRound w ↔ ∃ g : RadianGroup, rotate g w = z := by
  constructor
  · intro h
    have ⟨hc,hh⟩ := (hopfFibre_iff_pair z w).1 h
    have hnorm := equal_coordinate_norms z w hh
    change 2 * (z.val 0 * star (z.val 1)) = 2*(w.val 0 * star (w.val 1)) at hc
    have hcross := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hc
    by_cases hw : w.val 0 = 0
    · have hz : z.val 0 = 0 := by
        apply norm_eq_zero.mp
        rw [hnorm 0,hw,norm_zero]
      have hw₁ : w.val 1 ≠ 0 := by
        intro h0
        have he := hopfSphere_unit w
        simp [hw,h0] at he
      let u := z.val 1 / w.val 1
      have hu : ‖u‖ = 1 := by
        rw [norm_div,hnorm 1,div_self (norm_ne_zero_iff.mpr hw₁)]
      obtain ⟨g,hg⟩ := circlePhase_surj_units u hu
      refine ⟨g,Subtype.ext ?_⟩
      funext i
      rw [rotate_coordinate,hg]
      fin_cases i
      · change u * w.val 0 = z.val 0
        rw [hw,hz,mul_zero]
      · exact div_mul_cancel₀ _ hw₁
    · let u := z.val 0 / w.val 0
      have hu : ‖u‖ = 1 := by rw [norm_div,hnorm 0,div_self (norm_ne_zero_iff.mpr hw)]
      have hu0 : u * w.val 0 = z.val 0 := div_mul_cancel₀ _ hw
      obtain ⟨g,hg⟩ := circlePhase_surj_units u hu
      have hUnit : u * star u = 1 := by rw [← hg,phase_unit_tensor]
      have h1 : u * star (z.val 1) = star (w.val 1) := by
        apply mul_left_cancel₀ hw
        calc
          w.val 0 * (u * star (z.val 1)) = (u*w.val 0) * star (z.val 1) := by ring
          _ = _ := by rw [hu0,hcross]
      have h2 : star (z.val 1) = star u * star (w.val 1) := by
        calc
          star (z.val 1) = (u * star u) * star (z.val 1) := by rw [hUnit,one_mul]
          _ = star u * (u * star (z.val 1)) := by ring
          _ = _ := by rw [h1]
      have hu1 : u * w.val 1 = z.val 1 := by
        have he : z.val 1 = w.val 1 * u := by
          simpa only [star_mul,star_star] using congrArg star h2
        rw [he,mul_comm]
      refine ⟨g,Subtype.ext ?_⟩
      funext i
      rw [rotate_coordinate,hg]
      fin_cases i
      · exact hu0
      · exact hu1
  · rintro ⟨g,rfl⟩
    exact actualHopfRound_rotation g w

/-- Every round point has an explicit normalized lift. The missing pivot
at the south pole is handled by the actual vector (0,1). -/
theorem actual_hopf_coordinates_surj (c : ℂ) (t : ℝ)
    (hS : Complex.normSq c + t^2 = 1) :
    ∃ z : HopfS3, hopfC z = c ∧ hopfHeight z = t := by
  by_cases ht : t = -1
  · have hc : c = 0 := Complex.normSq_eq_zero.mp (by nlinarith [hS,ht])
    refine ⟨spherePair 0 1 (by simp),?_⟩
    simp [hopfC,hopfHeight,spherePair,hc,ht]
  · have hsq : t^2 ≤ (1:ℝ)^2 := by nlinarith [Complex.normSq_nonneg c]
    have hab : |t| ≤ 1 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by
      simpa only [sq_abs] using hsq)
    have hlt : -1 < t := lt_of_le_of_ne (abs_le.mp hab).1 (Ne.symm ht)
    let r := Real.sqrt ((1+t)/2)
    have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
    let z : ℂ := (r : ℂ)
    have hz0 : z ≠ 0 := by
      change ((r : ℝ) : ℂ) ≠ 0
      exact_mod_cast hr.ne'
    have hz : Complex.normSq z = (1+t)/2 := by
      change Complex.normSq ((r : ℝ) : ℂ) = (1+t)/2
      rw [Complex.normSq_ofReal,← pow_two]
      exact Real.sq_sqrt (by linarith)
    let w : ℂ := star (c/(2*z))
    have hd : (2:ℝ)*2*((1+t)/2) ≠ 0 :=
      (mul_pos (by norm_num) (div_pos (by linarith) (by norm_num))).ne'
    have hw : Complex.normSq w = (1-t)/2 := by
      change Complex.normSq (star (c/(2*z))) = (1-t)/2
      rw [Complex.star_def,Complex.normSq_conj,Complex.normSq_div,Complex.normSq_mul,
        Complex.normSq_ofNat,hz,div_eq_iff hd]
      nlinarith [hS]
    let v := spherePair z w (by rw [hz,hw]; ring)
    refine ⟨v,?_⟩
    constructor
    · change 2 * (z * star w) = c
      change 2 * (z * star (star (c/(2*z)))) = c
      rw [star_star]
      field_simp [hz0]
    · change Complex.normSq z - Complex.normSq w = t
      rw [hz,hw]
      ring

theorem actualHopfRound_surjective : Function.Surjective actualHopfRound := by
  intro y
  let c : ℂ := ⟨y.val 0,y.val 1⟩
  let t := y.val 2
  have hy := y.property
  rw [Metric.mem_sphere,dist_zero_right] at hy
  have he : roundCoord c t = y.val := roundCoord_depairs _
  have ha : Complex.normSq c + t^2 = 1 := by rw [← roundCoord_norm,he,hy,one_pow]
  obtain ⟨z,hc,ht⟩ := actual_hopf_coordinates_surj c t ha
  refine ⟨z,Subtype.ext ?_⟩
  change roundCoord (hopfC z) (hopfHeight z) = y.val
  rw [hc,ht,he]

private theorem continuous_coord (i : Fin 2) : Continuous fun z : HopfS3 => z.val i :=
  (continuous_apply i).comp continuous_subtype_val

theorem actualHopfRound_continuous : Continuous actualHopfRound := by
  have hc : Continuous hopfC :=
    continuous_const.mul ((continuous_coord 0).mul (continuous_star.comp (continuous_coord 1)))
  have ht : Continuous hopfHeight :=
    (Complex.continuous_normSq.comp (continuous_coord 0)).sub
      (Complex.continuous_normSq.comp (continuous_coord 1))
  apply Continuous.subtype_mk
  have hv : Continuous (fun z : HopfS3 => ![(hopfC z).re,(hopfC z).im,hopfHeight z]) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Complex.continuous_re.comp hc
    · exact Complex.continuous_im.comp hc
    · exact ht
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hv

theorem actualHopfS3_compact : CompactSpace HopfS3 := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {z : Fin 2 → ℂ | momentValue unitWeights z = unitLevel}
  rw [original_unitSphere_eq]
  refine Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_eq ?_ continuous_const, ?_⟩
  · exact (Complex.continuous_normSq.comp (continuous_apply (0 : Fin 2))).add
      (Complex.continuous_normSq.comp (continuous_apply (1 : Fin 2)))
  · apply (Metric.isBounded_closedBall : Bornology.IsBounded
      (Metric.closedBall (0 : Fin 2 → ℂ) 1)).subset
    intro f hf
    change Complex.normSq (f 0) + Complex.normSq (f 1) = 1 at hf
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
    fin_cases j
    · change ‖f 0‖^2 ≤ (1 : ℝ)^2
      rw [← Complex.normSq_eq_norm_sq]
      nlinarith [Complex.normSq_nonneg (f 1)]
    · change ‖f 1‖^2 ≤ (1 : ℝ)^2
      rw [← Complex.normSq_eq_norm_sq]
      nlinarith [Complex.normSq_nonneg (f 0)]

def originalHopfQuotientProjection (q : HopfQuotient) : HopfS2 := by
  letI := circleLevelAction unitWeights unitLevel
  refine Quotient.lift actualHopfRound (fun z w h => ?_) q
  change ∃ g : RadianGroup, rotate g w = z at h
  exact (actualHopfRound_fibers z w).2 h

theorem originalHopfQuotientProjection_mk (z : HopfS3) :
    originalHopfQuotientProjection (circleQuotientMk unitWeights unitLevel z) =
      actualHopfRound z := rfl

theorem originalHopfQuotientProjection_bijective :
    Function.Bijective originalHopfQuotientProjection := by
  letI := circleLevelAction unitWeights unitLevel
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q fun z w h => ?_
    apply Quotient.sound
    change ∃ g : RadianGroup, rotate g w = z
    exact (actualHopfRound_fibers z w).1 h
  · intro y
    obtain ⟨z,hz⟩ := actualHopfRound_surjective y
    exact ⟨circleQuotientMk unitWeights unitLevel z,hz⟩

theorem originalHopfQuotientProjection_continuous : Continuous originalHopfQuotientProjection := by
  letI := circleLevelAction unitWeights unitLevel
  have h : IsQuotientMap (circleQuotientMk unitWeights unitLevel) := isQuotientMap_quot_mk
  exact h.continuous_iff.2 actualHopfRound_continuous

/-- The actual orbit quotient is the round two-sphere, with its original
quotient topology, via the classical literal Hopf projection. -/
def actualHopfRoundQuotientHomeomorph : HopfQuotient ≃ₜ HopfS2 := by
  letI := circleLevelAction unitWeights unitLevel
  letI := actualHopfS3_compact
  haveI : CompactSpace HopfQuotient :=
    isCompact_univ_iff.mp (by
      have h : IsQuotientMap (circleQuotientMk unitWeights unitLevel) := isQuotientMap_quot_mk
      rw [← h.surjective.range_eq,← image_univ]
      exact isCompact_univ.image h.continuous)
  let e := Equiv.ofBijective originalHopfQuotientProjection originalHopfQuotientProjection_bijective
  exact (show Continuous e from originalHopfQuotientProjection_continuous).homeoOfEquivCompactToT2

theorem actualHopfRoundQuotientHomeomorph_mk (z : HopfS3) :
    actualHopfRoundQuotientHomeomorph (circleQuotientMk unitWeights unitLevel z) =
      actualHopfRound z := rfl

#print axioms hopfSphere_unit
#print axioms original_unitSphere_eq
#print axioms hopf_bilinear_sphere
#print axioms actualHopfRound_rotation
#print axioms actualHopfRound_fibers
#print axioms actual_hopf_coordinates_surj
#print axioms actualHopfRound_surjective
#print axioms actualHopfRound_continuous
#print axioms actualHopfS3_compact
#print axioms originalHopfQuotientProjection_bijective
#print axioms actualHopfRoundQuotientHomeomorph
#print axioms actualHopfRoundQuotientHomeomorph_mk
end CannasHarness.Chapter25ActualHopfRoundProjection
