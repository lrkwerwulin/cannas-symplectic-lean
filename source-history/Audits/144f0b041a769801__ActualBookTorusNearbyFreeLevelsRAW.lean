import CannasHarness.Chapter30ActualOriginalTorusNearbyFreeLevels

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup circlePhase circlePhase_cast)
open CannasHarness.Chapter24WeightedNegativeLevelSlice (norm_circlePhase)

namespace LiteralRankTwo
private abbrev Disk := ↥(Metric.closedBall (0:ℂ) 1)
private abbrev X := Disk × Disk
private abbrev G := BookRadianTorus Bool
private abbrev χ := bookRadianComplexCharacter

private theorem rotate_mem (g : RadianGroup) (z : Disk) :
    χ g*z.val ∈ Metric.closedBall (0:ℂ) 1 := by
  have hz := z.property
  rw [Metric.mem_closedBall,dist_zero_right] at hz ⊢
  rw [norm_mul,actual_book_radian_complexCharacter_value,norm_circlePhase,one_mul]
  exact hz

private def rotate (g : RadianGroup) (z : Disk) : Disk :=
  ⟨χ g*z.val,rotate_mem g z⟩

@[implicit_reducible]
private def actualAction : MulAction G X where
  smul g z := (rotate (g false) z.1,rotate (g true) z.2)
  one_smul z := by
    apply Prod.ext
    · apply Subtype.ext
      change χ 1*z.1.val = z.1.val
      rw [map_one,one_mul]
    · apply Subtype.ext
      change χ 1*z.2.val = z.2.val
      rw [map_one,one_mul]
  mul_smul g h z := by
    apply Prod.ext
    · apply Subtype.ext
      change χ (g false*h false)*z.1.val = χ (g false)*(χ (h false)*z.1.val)
      rw [map_mul,mul_assoc]
    · apply Subtype.ext
      change χ (g true*h true)*z.2.val = χ (g true)*(χ (h true)*z.2.val)
      rw [map_mul,mul_assoc]

local instance : MulAction G X := actualAction

local instance : ContinuousSMul G X where
  continuous_smul := by
    have hC (b : Bool) : Continuous (fun p : G × X => χ (p.1 b)) :=
      actual_book_radian_complexCharacter_continuous.comp ((continuous_apply b).comp continuous_fst)
    have h₀ : Continuous (fun p : G × X => p.2.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have h₁ : Continuous (fun p : G × X => p.2.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact (((hC false).mul h₀).subtype_mk
      (fun p => rotate_mem (p.1 false) p.2.1)).prodMk
      (((hC true).mul h₁).subtype_mk (fun p => rotate_mem (p.1 true) p.2.2))

private def μ (x : X) : ℝ × ℝ := (1/4-‖x.1.val‖^2,1/4-‖x.2.val‖^2)

private theorem μ_proper : IsProperMap μ := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  have h₀ : Continuous (fun p : X => p.1.val) := continuous_subtype_val.comp continuous_fst
  have h₁ : Continuous (fun p : X => p.2.val) := continuous_subtype_val.comp continuous_snd
  have h : Continuous μ :=
    (continuous_const.sub (h₀.norm.pow 2)).prodMk (continuous_const.sub (h₁.norm.pow 2))
  exact h.isProperMap

private theorem zero_free (x : X) (hx : μ x = 0) (g : G) (hg : g • x = x) : g = 1 := by
  have hx₀ : x.1.val ≠ 0 := by
    intro h
    have ha := congrArg Prod.fst hx
    change (1/4:ℝ)-‖x.1.val‖^2 = 0 at ha
    rw [h,norm_zero] at ha
    norm_num at ha
  have hx₁ : x.2.val ≠ 0 := by
    intro h
    have ha := congrArg Prod.snd hx
    change (1/4:ℝ)-‖x.2.val‖^2 = 0 at ha
    rw [h,norm_zero] at ha
    norm_num at ha
  apply funext
  intro i
  cases i
  · have h := congrArg (fun z : X => z.1.val) hg
    change χ (g false)*x.1.val = x.1.val at h
    have hE : χ (g false) = 1 := mul_right_cancel₀ hx₀ (h.trans (one_mul _).symm)
    exact actual_book_radian_complexCharacter_injective (hE.trans χ.map_one.symm)
  · have h := congrArg (fun z : X => z.2.val) hg
    change χ (g true)*x.2.val = x.2.val at h
    have hE : χ (g true) = 1 := mul_right_cancel₀ hx₁ (h.trans (one_mul _).symm)
    exact actual_book_radian_complexCharacter_injective (hE.trans χ.map_one.symm)

private def halfDisk : Disk :=
  ⟨((1/2:ℝ):ℂ), by rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]; norm_num⟩

private def zeroDisk : Disk := ⟨0,by simp⟩

private theorem half_norm : ‖halfDisk.val‖ = (1/2:ℝ) := by
  change ‖((1/2:ℝ):ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_eq_abs]
  norm_num

/-- Genuine original rank two, actual proper map, and a nonempty
literal zero fibre. The conclusion is for every nearby entire fibre. -/
theorem audit_actual_rank_two_proper_reference_fibre :
    μ (halfDisk,halfDisk) = 0 ∧
      ∃ ε > 0, ∀ t ∈ Metric.ball (0 : ℝ × ℝ) ε, ∀ x : X, μ x = t →
        ∀ g : G, g • x = x → g = 1 := by
  refine ⟨?_,actual_book_proper_original_torus_zero_nearby_fibres_free μ μ_proper zero_free⟩
  change ((1/4:ℝ)-‖halfDisk.val‖^2,1/4-‖halfDisk.val‖^2) = (0,0)
  rw [half_norm]
  norm_num

private def phasePi : RadianGroup := Multiplicative.ofAdd (Real.pi : Radian)

private theorem phasePi_value : χ phasePi = -1 := by
  rw [actual_book_radian_complexCharacter_value]
  change circlePhase (Real.pi : Radian) = -1
  rw [circlePhase_cast,Complex.exp_pi_mul_I]

/-- The same original action is not globally free. The genuine
nontrivial phase π detects the indicated real fixed point. -/
theorem audit_actual_rank_two_nonfree_other_fibre :
    ∃ x : X, μ x = (1/4,0) ∧ ∃ g : G, g ≠ 1 ∧ g • x = x := by
  let x : X := (zeroDisk,halfDisk)
  let g : G := fun i => if i then 1 else phasePi
  have hP : phasePi ≠ 1 := by
    intro h
    have hx := congrArg χ h
    rw [phasePi_value,map_one] at hx
    norm_num at hx
  refine ⟨x,?_,g,?_,?_⟩
  · change ((1/4:ℝ)-‖(0:ℂ)‖^2,1/4-‖halfDisk.val‖^2) = (1/4,0)
    rw [half_norm]
    norm_num
  · intro h
    exact hP (congrFun h false)
  · apply Prod.ext
    · apply Subtype.ext
      change χ phasePi*0 = (0:ℂ)
      rw [mul_zero]
    · apply Subtype.ext
      change χ 1*halfDisk.val = halfDisk.val
      rw [map_one,one_mul]

end LiteralRankTwo
#print axioms actual_unit_phase_pow_visibly_nonidentity
#print axioms actual_book_visible_phases_isClosed
#print axioms actual_book_stabilizer_has_visible_phase_iff
#print axioms actual_book_nonfree_locus_isClosed
#print axioms actual_book_free_values_isOpen_of_proper
#print axioms actual_book_proper_marked_nearby_fibres_free
#print axioms actual_book_radian_complexCharacter_continuous
#print axioms actual_book_radian_complexCharacter_injective
#print axioms actual_book_radian_torus_compact
#print axioms actual_book_proper_original_torus_nearby_fibres_free
#print axioms actual_book_proper_original_torus_zero_nearby_fibres_free
#print axioms LiteralRankTwo.audit_actual_rank_two_proper_reference_fibre
#print axioms LiteralRankTwo.audit_actual_rank_two_nonfree_other_fibre

end Cannas.ActualBookNearbyFree
