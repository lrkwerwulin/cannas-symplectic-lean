import CannasHarness.Chapter25ActualHopfEquatorialTransition
import CannasHarness.Chapter29LiteralBookPhysicalPhaseDiskLift

/-! The original round Hopf projection has no continuous global section.
Only the generic disk-lifting theorem is reused from the period-one model;
the sphere, cap coordinates, and winding are the literal Chapter 25 ones. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNoContinuousSection
open Set Function Topology
open Chapter25ActualHopfRoundProjection Chapter25ActualHopfCapTrivializations
  Chapter25ActualHopfEquatorialTransition
open Chapter29LiteralBookCylinderSphere Chapter29LiteralBookPhaseDiskRadialMesh
  Chapter29LiteralBookPhysicalPhaseDiskLift Chapter29LiteralBookSpherePeriodRotation
  Chapter29LiteralBookSpherePhaseClock

abbrev Disk := BookClosedComplexDisk

/-- Reuse the generic literal closed-disk lift, changing the period-one
real phase to the actual Chapter 25 radian phase by multiplying by 2π. -/
theorem actual_disk_phase_has_radian_lift (f : Disk → UnitPhase) (hf : Continuous f) :
    ∃ L : Disk → ℝ, Continuous L ∧
      ∀ x, Complex.exp ((L x : ℂ)*Complex.I) = (f x).val := by
  let g : Disk → BookUnitPhase := fun x => bookPhasePoint (f x).val (f x).property
  have hg : Continuous g := (continuous_subtype_val.comp hf).subtype_mk _
  obtain ⟨l,hl,he⟩ := bookPhysicalPhaseDisk_has_continuous_realLift g hg
  refine ⟨fun x => (2*Real.pi)*l x,continuous_const.mul hl,?_⟩
  intro x
  have hc := congrArg (Subtype.val : BookUnitPhase → ℂ) (he x)
  change P (l x) = (f x).val at hc
  rw [phaseClock_apply] at hc
  rw [← hc]
  unfold bookSpherePeriodRate
  congr 1
  push_cast
  ring

private theorem sign_sq (i : Fin 2) : capSign i ^ 2 = 1 := by
  by_cases hi : i = 0 <;> simp [capSign,hi]

private theorem disk_norm_le (x : Disk) : ‖x.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using x.property

private theorem disk_height_radicand (x : Disk) : 0 ≤ 1-‖x.val‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg x.val) (disk_norm_le x) 2
  nlinarith

def hemisphereHeight (i : Fin 2) (x : Disk) : ℝ :=
  capSign i * Real.sqrt (1-‖x.val‖^2)

/-- The actual two closed hemispheres, parametrized by their horizontal
complex disk, are inside the corresponding original open caps. -/
def hemisphereDisk (i : Fin 2) (x : Disk) : HopfS2 := by
  refine ⟨roundCoord x.val (hemisphereHeight i x),?_⟩
  rw [Metric.mem_sphere,dist_zero_right]
  have h : ‖roundCoord x.val (hemisphereHeight i x)‖^2 = 1 := by
    rw [roundCoord_norm,Complex.normSq_eq_norm_sq,hemisphereHeight,mul_pow,sign_sq,one_mul,
      Real.sq_sqrt (disk_height_radicand x)]
    ring
  nlinarith [norm_nonneg (roundCoord x.val (hemisphereHeight i x))]

def hemisphereDiskInCap (i : Fin 2) (x : Disk) : cap i := by
  refine ⟨hemisphereDisk i x,?_⟩
  change 0 < 1 + capSign i * (capSign i * Real.sqrt (1-‖x.val‖^2))
  rw [← mul_assoc,← pow_two,sign_sq,one_mul]
  exact add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)

private theorem hemisphereHeight_continuous (i : Fin 2) : Continuous (hemisphereHeight i) :=
  continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_subtype_val : Continuous (Subtype.val : Disk → ℂ)).norm.pow 2)))

theorem hemisphereDiskInCap_continuous (i : Fin 2) : Continuous (hemisphereDiskInCap i) := by
  have hv : Continuous (fun x : Disk => ![x.val.re,x.val.im,hemisphereHeight i x]) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact hemisphereHeight_continuous i
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hv).subtype_mk _).subtype_mk _

def equatorDiskPoint (t : ℝ) : Disk := by
  refine ⟨anglePhase t,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,anglePhase_unit]

theorem equatorDiskPoint_continuous : Continuous equatorDiskPoint :=
  (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)).subtype_mk _

theorem equatorDiskPoint_periodic : Function.Periodic equatorDiskPoint (2*Real.pi) := by
  intro t
  apply Subtype.ext
  change anglePhase (t+2*Real.pi) = anglePhase t
  unfold anglePhase
  push_cast
  exact Complex.exp_mul_I_periodic (t : ℂ)

theorem hemisphereDisk_on_equator (i : Fin 2) (t : ℝ) :
    (hemisphereDiskInCap i (equatorDiskPoint t)).val = (equatorialOverlap t).val := by
  apply Subtype.ext
  change roundCoord (anglePhase t)
    (capSign i*Real.sqrt (1-‖anglePhase t‖^2)) = roundCoord (anglePhase t) 0
  rw [anglePhase_unit,one_pow,sub_self,Real.sqrt_zero,mul_zero]

/-- Actual normalized phase of a hypothetical section in the verified cap
coordinates, with unchanged physical point and base. -/
def sectionPhase (σ : HopfS2 → HopfS3) (hσ : RightInverse σ actualHopfRound)
    (i : Fin 2) (p : cap i) : UnitPhase :=
  (actualCapTrivialization i (⟨σ p.val,by rw [hσ p.val]; exact p.property⟩ : CapTotal i)).2

theorem sectionPhase_continuous (σ : HopfS2 → HopfS3) (hσ : RightInverse σ actualHopfRound)
    (hc : Continuous σ) (i : Fin 2) : Continuous (sectionPhase σ hσ i) := by
  have h : Continuous (fun p : cap i =>
    (⟨σ p.val,by rw [hσ p.val]; exact p.property⟩ : CapTotal i)) :=
    (hc.comp continuous_subtype_val).subtype_mk _
  exact continuous_snd.comp ((actualCapTrivialization i).continuous.comp h)

theorem sectionPhase_transition (σ : HopfS2 → HopfS3)
    (hσ : RightInverse σ actualHopfRound) (b : HopfOverlap) :
    (sectionPhase σ hσ 0 (northBase b)).val =
      (transition b).val * (sectionPhase σ hσ 1 (southBase b)).val := by
  let z₁ : CapTotal 1 := ⟨σ b.val,by rw [hσ b.val]; exact b.property.2⟩
  let z₀ : CapTotal 0 := ⟨σ b.val,by rw [hσ b.val]; exact b.property.1⟩
  let e := actualCapTrivialization 1
  let u := (e z₁).2
  have hb : (e z₁).1 = southBase b := Subtype.ext (hσ b.val)
  have he : e z₁ = (southBase b,u) := Prod.ext hb rfl
  have hA := e.symm_apply_apply z₁
  rw [he] at hA
  have hB : southernProductInNorth b u = z₀ := by
    apply Subtype.ext
    rw [southernProductInNorth_original,hA]
  have h := (actual_south_to_north_product b u).2
  rw [hB] at h
  exact h

/-- The phases of a hypothetical section over the actual two closed discs
would produce one periodic real lift of the verified equatorial transition. -/
theorem original_hopf_section_gives_periodic_lift (σ : HopfS2 → HopfS3)
    (hc : Continuous σ) (hσ : RightInverse σ actualHopfRound) :
    ∃ F : ℝ → ℝ, Continuous F ∧ Function.Periodic F (2*Real.pi) ∧
      ∀ t, Complex.exp ((F t : ℂ)*Complex.I) = (transition (equatorialOverlap t)).val := by
  let f (i : Fin 2) : Disk → UnitPhase := sectionPhase σ hσ i ∘ hemisphereDiskInCap i
  have hfc (i : Fin 2) : Continuous (f i) :=
    (sectionPhase_continuous σ hσ hc i).comp (hemisphereDiskInCap_continuous i)
  obtain ⟨L₀,hL₀,hp₀⟩ := actual_disk_phase_has_radian_lift (f 0) (hfc 0)
  obtain ⟨L₁,hL₁,hp₁⟩ := actual_disk_phase_has_radian_lift (f 1) (hfc 1)
  let F (t : ℝ) := L₀ (equatorDiskPoint t)-L₁ (equatorDiskPoint t)
  have hF : Continuous F :=
    (hL₀.comp equatorDiskPoint_continuous).sub (hL₁.comp equatorDiskPoint_continuous)
  refine ⟨F,hF,?_ ,?_⟩
  · intro t
    change L₀ (equatorDiskPoint (t+2*Real.pi))-L₁ (equatorDiskPoint (t+2*Real.pi)) =
      L₀ (equatorDiskPoint t)-L₁ (equatorDiskPoint t)
    rw [equatorDiskPoint_periodic]
  · intro t
    let b := equatorialOverlap t
    have hn : hemisphereDiskInCap 0 (equatorDiskPoint t) = northBase b :=
      Subtype.ext (hemisphereDisk_on_equator 0 t)
    have hs : hemisphereDiskInCap 1 (equatorDiskPoint t) = southBase b :=
      Subtype.ext (hemisphereDisk_on_equator 1 t)
    have hN := hp₀ (equatorDiskPoint t)
    have hS := hp₁ (equatorDiskPoint t)
    change Complex.exp ((L₀ (equatorDiskPoint t) : ℂ)*Complex.I) =
      (sectionPhase σ hσ 0 (hemisphereDiskInCap 0 (equatorDiskPoint t))).val at hN
    change Complex.exp ((L₁ (equatorDiskPoint t) : ℂ)*Complex.I) =
      (sectionPhase σ hσ 1 (hemisphereDiskInCap 1 (equatorDiskPoint t))).val at hS
    rw [hn] at hN
    rw [hs] at hS
    change Complex.exp (((L₀ (equatorDiskPoint t)-L₁ (equatorDiskPoint t) : ℝ) : ℂ)*Complex.I) =
      (transition b).val
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,hN,hS,sectionPhase_transition σ hσ b]
    have hv : (sectionPhase σ hσ 1 (southBase b)).val ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [(sectionPhase σ hσ 1 (southBase b)).property]
      exact one_ne_zero
    exact mul_div_cancel_right₀ _ hv

/-- The literal continuous Hopf projection of the complex unit sphere onto
the round two-sphere has no global continuous right inverse. -/
theorem original_hopf_no_continuous_section :
    ¬ ∃ σ : HopfS2 → HopfS3, Continuous σ ∧ RightInverse σ actualHopfRound := by
  rintro ⟨σ,hc,hσ⟩
  obtain ⟨F,hF,hper,hproj⟩ := original_hopf_section_gives_periodic_lift σ hc hσ
  have hw := actual_equatorial_winding_one F hF hproj 0
  rw [hper 0,sub_self] at hw
  exact Real.two_pi_pos.ne' hw.symm

#print axioms actual_disk_phase_has_radian_lift
#print axioms hemisphereDiskInCap_continuous
#print axioms hemisphereDisk_on_equator
#print axioms equatorDiskPoint_periodic
#print axioms sectionPhase_continuous
#print axioms sectionPhase_transition
#print axioms original_hopf_section_gives_periodic_lift
#print axioms original_hopf_no_continuous_section
end CannasHarness.Chapter25ActualHopfNoContinuousSection
