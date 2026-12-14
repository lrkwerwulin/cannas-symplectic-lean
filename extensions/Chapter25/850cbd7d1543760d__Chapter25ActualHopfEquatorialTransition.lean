import CannasHarness.Chapter25ActualHopfCapTrivializations

/-! The actual two-cap transition of the original round Hopf projection and
its signed equatorial angle. The stated orientation is south-to-north fiber
coordinates, with the equator parametrized as (cos θ,sin θ,0). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace CannasHarness.Chapter25ActualHopfEquatorialTransition
open Set Topology
open Chapter25ActualHopfRoundProjection Chapter25ActualHopfCapTrivializations

def overlap : Set HopfS2 := cap 0 ∩ cap 1
abbrev HopfOverlap := overlap

def northBase (b : HopfOverlap) : cap 0 := ⟨b.val,b.property.1⟩
def southBase (b : HopfOverlap) : cap 1 := ⟨b.val,b.property.2⟩

def southSectionInNorth (b : HopfOverlap) : CapTotal 0 :=
  ⟨actualCapSection 1 (southBase b),by
    rw [actualCapSection_projection]
    exact b.property.1⟩

/-- Transition phase is read by the actual northern bundle chart on the
actual southern section, not chosen as an independent function. -/
def transition (b : HopfOverlap) : UnitPhase :=
  (actualCapTrivialization 0 (southSectionInNorth b)).2

theorem transition_continuous : Continuous transition := by
  have hB : Continuous southBase := continuous_subtype_val.subtype_mk _
  have hN : Continuous southSectionInNorth :=
    ((actualCapSection_continuous 1).comp hB).subtype_mk _
  exact continuous_snd.comp ((actualCapTrivialization 0).continuous.comp hN)

private theorem south_first (b : HopfOverlap) :
    (actualCapSection 1 (southBase b)).val 0 =
      baseComplex b.val / (2 * (capRadius 1 b.val : ℂ)) := by
  change capVector 1 b.val 0 = _
  simp [capVector,capOff,capNumerator]

theorem overlap_cross_coordinate_ne_zero (b : HopfOverlap) : baseComplex b.val ≠ 0 := by
  intro hz
  have h := (actualCapTotal_pivot_iff 0 (actualCapSection 1 (southBase b))).1
    (southSectionInNorth b).property
  rw [south_first,hz,zero_div] at h
  exact h rfl

/-- The true southern-to-northern transition on the whole overlap is the
unit phase of the original complex Hopf coordinate. -/
theorem actual_overlap_transition_phase (b : HopfOverlap) :
    (transition b).val = baseComplex b.val / (‖baseComplex b.val‖ : ℂ) := by
  change (actualCapTrivialization 0 (southSectionInNorth b)).2.val = _
  rw [actualCapTrivialization_phase]
  change (actualCapSection 1 (southBase b)).val 0 /
      (‖(actualCapSection 1 (southBase b)).val 0‖ : ℂ) = _
  have hr : 0 ≤ capRadius 1 b.val := (capRadius_pos 1 (southBase b)).le
  rw [south_first,norm_div,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg hr]
  push_cast
  exact div_div_div_cancel_right₀
    (mul_ne_zero (by norm_num) (by exact_mod_cast (capRadius_pos 1 (southBase b)).ne')) _ _

theorem actual_south_section_is_transition_times_north (b : HopfOverlap) :
    actualCapSection 1 (southBase b) =
      unitPhaseScale (transition b) (actualCapSection 0 (northBase b)) := by
  let x := southSectionInNorth b
  let e := actualCapTrivialization 0
  have he : (e x).1 = northBase b := by
    apply Subtype.ext
    exact actualCapSection_projection 1 (southBase b)
  have h := congrArg (fun z : CapTotal 0 => z.val) (e.symm_apply_apply x)
  change unitPhaseScale (transition b) (actualCapSection 0 (e x).1) =
    actualCapSection 1 (southBase b) at h
  rw [he] at h
  exact h.symm

/-- The identical physical point obtained from the southern chart, viewed
in the domain of the northern chart on a base point in their overlap. -/
def southernProductInNorth (b : HopfOverlap) (u : UnitPhase) : CapTotal 0 :=
  ⟨unitPhaseScale u (actualCapSection 1 (southBase b)),by
    rw [original_scale_hopf_fiber,actualCapSection_projection]
    exact b.property.1⟩

theorem southernProductInNorth_original (b : HopfOverlap) (u : UnitPhase) :
    (southernProductInNorth b u).val =
      ((actualCapTrivialization 1).symm (southBase b,u)).val := rfl

/-- The actual change of principal coordinates fixes the literal base and
multiplies the southern phase by the verified transition phase. -/
theorem actual_south_to_north_product (b : HopfOverlap) (u : UnitPhase) :
    (actualCapTrivialization 0 (southernProductInNorth b u)).1 = northBase b ∧
    (actualCapTrivialization 0 (southernProductInNorth b u)).2.val =
      (transition b).val * u.val := by
  constructor
  · apply Subtype.ext
    change actualHopfRound (unitPhaseScale u (actualCapSection 1 (southBase b))) = b.val
    rw [original_scale_hopf_fiber,actualCapSection_projection]
    rfl
  · rw [actualCapTrivialization_phase]
    let z := (actualCapSection 1 (southBase b)).val 0
    change u.val*z/(‖u.val*z‖ : ℂ) = (z/(‖z‖ : ℂ))*u.val
    rw [norm_mul,u.property,one_mul,mul_div_assoc,mul_comm u.val]

theorem actual_north_to_south_inverse_phase (b : HopfOverlap) (u : UnitPhase) :
    star (transition b).val * (actualCapTrivialization 0 (southernProductInNorth b u)).2.val =
      u.val := by
  rw [(actual_south_to_north_product b u).2,← mul_assoc]
  have h : Complex.normSq (transition b).val = 1 := by
    rw [Complex.normSq_eq_norm_sq,(transition b).property,one_pow]
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,h,Complex.ofReal_one,one_mul]

def anglePhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem anglePhase_unit (t : ℝ) : ‖anglePhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

def equatorialPoint (t : ℝ) : HopfS2 := by
  refine ⟨roundCoord (anglePhase t) 0,?_⟩
  rw [Metric.mem_sphere,dist_zero_right]
  have h : ‖roundCoord (anglePhase t) 0‖^2 = 1 := by
    rw [roundCoord_norm,Complex.normSq_eq_norm_sq,anglePhase_unit]
    norm_num
  nlinarith [norm_nonneg (roundCoord (anglePhase t) 0)]

def equatorialOverlap (t : ℝ) : HopfOverlap := by
  refine ⟨equatorialPoint t,?_⟩
  change 0 < 1 + capSign 0 * 0 ∧ 0 < 1 + capSign 1 * 0
  constructor <;> norm_num

theorem equatorialOverlap_continuous : Continuous equatorialOverlap := by
  have h : Continuous anglePhase :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hv : Continuous (fun t : ℝ => ![(anglePhase t).re,(anglePhase t).im,(0 : ℝ)]) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Complex.continuous_re.comp h
    · exact Complex.continuous_im.comp h
    · exact continuous_const
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hv).subtype_mk _).subtype_mk _

theorem equatorialOverlap_periodic : Function.Periodic equatorialOverlap (2*Real.pi) := by
  intro t
  apply Subtype.ext
  apply Subtype.ext
  change roundCoord (anglePhase (t+2*Real.pi)) 0 = roundCoord (anglePhase t) 0
  have h : anglePhase (t+2*Real.pi) = anglePhase t := by
    unfold anglePhase
    push_cast
    exact Complex.exp_mul_I_periodic (t : ℂ)
  exact congrArg (fun c : ℂ => roundCoord c 0) h

theorem actual_equatorial_transition (t : ℝ) :
    (transition (equatorialOverlap t)).val = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [actual_overlap_transition_phase]
  have h : baseComplex (equatorialOverlap t).val = anglePhase t :=
    Complex.ext rfl rfl
  rw [h,anglePhase_unit,Complex.ofReal_one,div_one]
  rfl

private theorem deck_integer_inducing (p : ℝ) (hp : 0 < p) :
    IsInducing (fun n : ℤ => (n : ℝ)*p) :=
  (Homeomorph.mulRight₀ p hp.ne').isInducing.comp Int.isClosedEmbedding_coe_real.isInducing

/-- The real clock θ itself is a lift of the true overlap transition on the
literal equator. Every continuous real phase lift differs from it by one
fixed integer multiple of 2π, not merely an arbitrary pointwise integer. -/
theorem actual_equatorial_lifts (F : ℝ → ℝ) (hF : Continuous F)
    (h : ∀ t, Complex.exp ((F t : ℂ)*Complex.I) = (transition (equatorialOverlap t)).val) :
    ∃ n : ℤ, ∀ t : ℝ, F t = t+(n : ℝ)*(2*Real.pi) := by
  classical
  have hdeck (t : ℝ) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = F t - t := by
    have he := h t
    rw [actual_equatorial_transition,Complex.exp_eq_exp_iff_exp_sub_eq_one,← sub_mul,
      ← Complex.ofReal_sub,Complex.exp_eq_one_iff] at he
    obtain ⟨n,hn⟩ := he
    refine ⟨n,?_⟩
    have hi := congrArg Complex.im hn
    simpa [Complex.mul_I_im,← mul_assoc,Complex.mul_re] using hi.symm
  let n := fun t : ℝ => Classical.choose (hdeck t)
  have hn (t : ℝ) : (n t : ℝ)*(2*Real.pi) = F t - t := Classical.choose_spec (hdeck t)
  have hnC : Continuous n := by
    apply (deck_integer_inducing (2*Real.pi) Real.two_pi_pos).continuous_iff.mpr
    have he : (fun j : ℤ => (j : ℝ)*(2*Real.pi)) ∘ n = (fun t : ℝ => F t - t) := funext hn
    rw [he]
    exact hF.sub continuous_id
  refine ⟨n 0,fun t => ?_⟩
  have hd := hn t
  rw [TotallyDisconnectedSpace.eq_of_continuous n hnC t 0] at hd
  linarith only [hd]

/-- Signed winding +1 for the verified south-to-north transition around the
actual equator. This is the fixed 2π increment of every continuous lift. -/
theorem actual_equatorial_winding_one (F : ℝ → ℝ) (hF : Continuous F)
    (h : ∀ t, Complex.exp ((F t : ℂ)*Complex.I) = (transition (equatorialOverlap t)).val)
    (t : ℝ) : F (t+2*Real.pi)-F t = 2*Real.pi := by
  obtain ⟨n,hn⟩ := actual_equatorial_lifts F hF h
  rw [hn (t+2*Real.pi),hn t]
  ring

#print axioms transition_continuous
#print axioms overlap_cross_coordinate_ne_zero
#print axioms actual_overlap_transition_phase
#print axioms actual_south_section_is_transition_times_north
#print axioms southernProductInNorth_original
#print axioms actual_south_to_north_product
#print axioms actual_north_to_south_inverse_phase
#print axioms equatorialOverlap_continuous
#print axioms equatorialOverlap_periodic
#print axioms actual_equatorial_transition
#print axioms actual_equatorial_lifts
#print axioms actual_equatorial_winding_one
end CannasHarness.Chapter25ActualHopfEquatorialTransition
