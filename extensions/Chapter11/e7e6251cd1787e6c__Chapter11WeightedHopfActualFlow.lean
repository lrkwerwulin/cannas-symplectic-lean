import CannasHarness.Chapter11WeightedHopfActualContact
import CannasHarness.Chapter11ActualCoordinateHopfOrbits
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual complete weighted rotation on the same S³, with exact
return lattice rather than a hypothetical or supplied flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
namespace CannasHarness.Smooth.Ch11WeightedHopf
open Ch11OriginalHopfPositive Ch11ActualHopfMeridian
open scoped ContDiff
open Set Metric

def weightedRead (second : Bool) : Ambient →L[ℝ] ℂ :=
  let off : Fin 4 := if second then 2 else 0
  (weightedCoord off).smulRight (1 : ℂ) +
    (weightedCoord (off+1)).smulRight Complex.I

theorem weighted_read_literal (second : Bool) (p : Ambient) :
    weightedRead second p =
      if second then ⟨p 2,p 3⟩ else ⟨p 0,p 1⟩ := by
  cases second <;> apply Complex.ext
  · change ((p 0 : ℝ) • (1:ℂ) + (p 1 : ℝ) • Complex.I).re = p 0
    simp [Complex.real_smul,Complex.mul_re]
  · change ((p 0 : ℝ) • (1:ℂ) + (p 1 : ℝ) • Complex.I).im = p 1
    simp [Complex.real_smul,Complex.mul_im]
  · change ((p 2 : ℝ) • (1:ℂ) + (p 3 : ℝ) • Complex.I).re = p 2
    simp [Complex.real_smul,Complex.mul_re]
  · change ((p 2 : ℝ) • (1:ℂ) + (p 3 : ℝ) • Complex.I).im = p 3
    simp [Complex.real_smul,Complex.mul_im]

def weightedPack (z w : ℂ) : Ambient :=
  actualCoordinateHopfPlane false z + actualCoordinateHopfPlane true w

theorem weighted_read_pack (z w : ℂ) (c : Bool) :
    weightedRead c (weightedPack z w) = if c then w else z := by
  rw [weighted_read_literal]
  cases c <;> apply Complex.ext
  · change z.re+0=z.re
    simp
  · change z.im+0=z.im
    simp
  · change 0+w.re=w.re
    simp
  · change 0+w.im=w.im
    simp

theorem weighted_pack_reads (p : Ambient) :
    weightedPack (weightedRead false p) (weightedRead true p) = p := by
  rw [weighted_read_literal false,weighted_read_literal true]
  apply PiLp.ext
  intro i
  fin_cases i
  · change p 0+0=p 0
    simp
  · change p 1+0=p 1
    simp
  · change 0+p 2=p 2
    simp
  · change 0+p 3=p 3
    simp

theorem weighted_reads_separate {p q : Ambient}
    (h₁ : weightedRead false p=weightedRead false q)
    (h₂ : weightedRead true p=weightedRead true q) : p=q := by
  rw [← weighted_pack_reads p,← weighted_pack_reads q,h₁,h₂]

theorem weighted_pack_norm_sq (z w : ℂ) :
    ‖weightedPack z w‖^2 = ‖z‖^2+‖w‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four,
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  change (z.re+0)^2+(z.im+0)^2+(0+w.re)^2+(0+w.im)^2 = _
  ring

def weightedPhase (a t : ℝ) : ℂ := actualCoordinateHopfPhase (a*t)

theorem weighted_phase_literal (a t : ℝ) :
    weightedPhase a t = Complex.exp ((t:ℂ)*((2*a:ℝ):ℂ)*Complex.I) := by
  rw [weightedPhase,actual_coordinate_hopf_phase_literal]
  push_cast
  congr 1
  ring

theorem weighted_phase_zero (a : ℝ) : weightedPhase a 0 = 1 := by
  rw [weighted_phase_literal,Complex.ofReal_zero,zero_mul,zero_mul,Complex.exp_zero]

theorem weighted_phase_add (a t s : ℝ) : weightedPhase a (t+s) = weightedPhase a t * weightedPhase a s := by
  simp only [weighted_phase_literal,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem weighted_phase_unit (a t : ℝ) : ‖weightedPhase a t‖ = 1 :=
  actual_coordinate_hopf_phase_unit (a*t)

def weightedClock (a : ℝ) : ℂ := ((2*a:ℝ):ℂ)*Complex.I

theorem weighted_phase_hasDerivAt (a t : ℝ) :
    HasDerivAt (weightedPhase a) (weightedPhase a t * weightedClock a) t := by
  have he : weightedPhase a = fun y : ℝ => Complex.exp ((y:ℂ)*weightedClock a) := by
    funext y
    rw [weighted_phase_literal,weightedClock,mul_assoc]
  rw [he]
  have h : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hM := h.mul_const (weightedClock a)
  rw [one_mul] at hM
  exact hM.cexp

theorem weighted_read_reeb (a b : ℝ) (c : Bool) (p : Ambient) :
    weightedRead c (weightedReebAmbient a b p) =
      weightedClock (if c then b else a) * weightedRead c p := by
  rw [weighted_read_literal,weighted_read_literal]
  cases c <;> apply Complex.ext
  · change -2*a*p 1 = (weightedClock a * (⟨p 0,p 1⟩:ℂ)).re
    simp [weightedClock,Complex.mul_re,Complex.mul_im]
  · change 2*a*p 0 = (weightedClock a * (⟨p 0,p 1⟩:ℂ)).im
    simp [weightedClock,Complex.mul_im,Complex.mul_re]
  · change -2*b*p 3 = (weightedClock b * (⟨p 2,p 3⟩:ℂ)).re
    simp [weightedClock,Complex.mul_re,Complex.mul_im]
  · change 2*b*p 2 = (weightedClock b * (⟨p 2,p 3⟩:ℂ)).im
    simp [weightedClock,Complex.mul_im,Complex.mul_re]

def weightedFlowAmbient (a b t : ℝ) (p : Ambient) : Ambient :=
  weightedPack (weightedPhase a t * weightedRead false p)
    (weightedPhase b t * weightedRead true p)

theorem weighted_read_flow_ambient (a b t : ℝ) (c : Bool) (p : Ambient) :
    weightedRead c (weightedFlowAmbient a b t p) =
      weightedPhase (if c then b else a) t * weightedRead c p := by
  unfold weightedFlowAmbient
  rw [weighted_read_pack]
  cases c <;> rfl

theorem weighted_flow_norm (a b t : ℝ) (p : Ambient) :
    ‖weightedFlowAmbient a b t p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [weightedFlowAmbient,weighted_pack_norm_sq,norm_mul,norm_mul,
    weighted_phase_unit,weighted_phase_unit,one_mul,one_mul]
  rw [← weighted_pack_norm_sq,weighted_pack_reads]

def weightedFlow (a b t : ℝ) (p : ActualUnitSphere) : ActualUnitSphere :=
  ⟨weightedFlowAmbient a b t p.1, by
    rw [mem_sphere,dist_zero_right,weighted_flow_norm,actual_unit_sphere_norm]⟩

theorem weighted_flow_zero (a b : ℝ) (p : ActualUnitSphere) : weightedFlow a b 0 p=p := by
  apply Subtype.ext
  change weightedFlowAmbient a b 0 p.1=p.1
  rw [weightedFlowAmbient,weighted_phase_zero,weighted_phase_zero,one_mul,one_mul,weighted_pack_reads]

theorem weighted_flow_add (a b t s : ℝ) (p : ActualUnitSphere) :
    weightedFlow a b (t+s) p=weightedFlow a b t (weightedFlow a b s p) := by
  apply Subtype.ext
  apply weighted_reads_separate <;>
    change weightedRead _ (weightedFlowAmbient a b (t+s) p.1) =
      weightedRead _ (weightedFlowAmbient a b t (weightedFlowAmbient a b s p.1)) <;>
    simp only [weighted_read_flow_ambient,weighted_phase_add,mul_assoc]

theorem weighted_flow_has_actual_reeb_speed (a b : ℝ) (p : ActualUnitSphere) (t : ℝ) :
    HasDerivAt (fun s => (weightedFlow a b s p).1)
      (weightedReebField a b (weightedFlow a b t p)) t := by
  have h (c : Bool) := (weighted_phase_hasDerivAt (if c then b else a) t).mul_const
    (weightedRead c p.1)
  have hA := (actualCoordinateHopfPlane false).hasFDerivAt.comp_hasDerivAt t (h false)
  have hB := (actualCoordinateHopfPlane true).hasFDerivAt.comp_hasDerivAt t (h true)
  refine (hA.add hB).congr_deriv ?_
  change weightedPack ((weightedPhase a t * weightedClock a) * weightedRead false p.1)
    ((weightedPhase b t * weightedClock b) * weightedRead true p.1) =
    weightedReebAmbient a b (weightedFlowAmbient a b t p.1)
  apply weighted_reads_separate <;>
    rw [weighted_read_pack,weighted_read_reeb,weighted_read_flow_ambient] <;> dsimp <;> ring

theorem weighted_phase_return_iff (a t : ℝ) :
    weightedPhase a t=1 ↔ ∃ n : ℤ, a*t=(n:ℝ)*Real.pi := by
  rw [weighted_phase_literal,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,h⟩
    have hI := congrArg Complex.im h
    norm_num [Complex.mul_re,Complex.mul_im] at hI
    exact ⟨n,by nlinarith only [hI]⟩
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    apply Complex.ext
    · simp [Complex.mul_re,Complex.mul_im]
    · norm_num [Complex.mul_re,Complex.mul_im]
      nlinarith only [h]

theorem weighted_flow_return_iff (a b t : ℝ) (p : ActualUnitSphere) :
    weightedFlow a b t p=p ↔
      (weightedRead false p.1=0 ∨ ∃ n : ℤ, a*t=(n:ℝ)*Real.pi) ∧
      (weightedRead true p.1=0 ∨ ∃ n : ℤ, b*t=(n:ℝ)*Real.pi) := by
  have e (w z : ℂ) : w*z=z ↔ z=0 ∨ w=1 := by
    constructor
    · intro h
      by_cases hz : z=0
      · exact Or.inl hz
      · right
        exact mul_right_cancel₀ hz (by rw [h,one_mul])
    · rintro (rfl|rfl) <;> simp
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    change weightedFlowAmbient a b t p.1=p.1 at h'
    have hAt (c : Bool) := congrArg (weightedRead c) h'
    simp only [weighted_read_flow_ambient] at hAt
    exact ⟨(e _ _).1 (hAt false) |>.imp_right (weighted_phase_return_iff a t).1,
      (e _ _).1 (hAt true) |>.imp_right (weighted_phase_return_iff b t).1⟩
  · rintro ⟨hA,hB⟩
    apply Subtype.ext
    change weightedFlowAmbient a b t p.1=p.1
    apply weighted_reads_separate
    · rw [weighted_read_flow_ambient]
      exact (e _ _).2 (hA.imp_right (weighted_phase_return_iff a t).2)
    · rw [weighted_read_flow_ambient]
      exact (e _ _).2 (hB.imp_right (weighted_phase_return_iff b t).2)

def weightedNonresonant (a b : ℝ) : Prop :=
  ∀ m n : ℤ, n≠0 → a*(n:ℝ) ≠ b*(m:ℝ)

def weightedClosedOrbit (a b : ℝ) (p : ActualUnitSphere) : Prop :=
  ∃ T : ℝ, 0<T ∧ weightedFlow a b T p = p

theorem weighted_closed_orbit_iff_coordinate_axis {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hnr : weightedNonresonant a b) (p : ActualUnitSphere) :
    weightedClosedOrbit a b p ↔ weightedRead false p.1=0 ∨ weightedRead true p.1=0 := by
  constructor
  · rintro ⟨T,hT,hret⟩
    by_contra! h
    obtain ⟨hm,hn⟩ := (weighted_flow_return_iff a b T p).1 hret
    obtain ⟨m,hm⟩ := hm.resolve_left h.1
    obtain ⟨n,hn⟩ := hn.resolve_left h.2
    have hNZ : n ≠ 0 := by
      intro he
      rw [he,Int.cast_zero,zero_mul] at hn
      exact (mul_pos hb hT).ne' hn
    apply hnr m n hNZ
    have he : (a*(n:ℝ)-b*(m:ℝ))*Real.pi=0 := by
      calc
        _=a*((n:ℝ)*Real.pi)-b*((m:ℝ)*Real.pi) := by ring
        _=0 := by rw [← hm,← hn]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right Real.pi_ne_zero)
  · rintro (h|h)
    · refine ⟨Real.pi/b,div_pos Real.pi_pos hb,(weighted_flow_return_iff a b _ p).2 ⟨Or.inl h,Or.inr ⟨1,?_⟩⟩⟩
      rw [Int.cast_one,one_mul]
      field_simp
    · refine ⟨Real.pi/a,div_pos Real.pi_pos ha,(weighted_flow_return_iff a b _ p).2 ⟨Or.inr ⟨1,?_⟩,Or.inl h⟩⟩
      rw [Int.cast_one,one_mul]
      field_simp

theorem weighted_phase_is_smooth (a : ℝ) : ContDiff ℝ ∞ (weightedPhase a) := by
  have he : weightedPhase a = fun y : ℝ => Complex.exp ((y:ℂ)*weightedClock a) := by
    funext y
    rw [weighted_phase_literal,weightedClock,mul_assoc]
  rw [he]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem weighted_flow_joint_smooth_in_ambient (a b : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Ambient => weightedFlowAmbient a b z.1 z.2) := by
  have h (c : Bool) (r : ℝ) : ContDiff ℝ ∞
      (fun z : ℝ × Ambient => weightedPhase r z.1 * weightedRead c z.2) :=
    ((weighted_phase_is_smooth r).comp contDiff_fst).mul
      ((weightedRead c).contDiff.comp contDiff_snd)
  exact ((actualCoordinateHopfPlane false).contDiff.comp (h false a)).add
    ((actualCoordinateHopfPlane true).contDiff.comp (h true b))

theorem weighted_phase_multiply_opposite (a t : ℝ) :
    weightedPhase a t * weightedPhase (-a) t=1 := by
  rw [weighted_phase_literal,weighted_phase_literal,← Complex.exp_add]
  rw [show (t:ℂ)*((2*a:ℝ):ℂ)*Complex.I+(t:ℂ)*((2*(-a):ℝ):ℂ)*Complex.I=0 by
    push_cast
    ring]
  exact Complex.exp_zero

theorem weighted_every_actual_reeb_curve_is_the_formula (a b : ℝ)
    (γ : ℝ → ActualUnitSphere)
    (hγ : ∀ t : ℝ, HasDerivAt (fun s => (γ s).1) (weightedReebField a b (γ t)) t)
    (t : ℝ) : γ t=weightedFlow a b t (γ 0) := by
  apply Subtype.ext
  have hRead (c : Bool) : weightedRead c (γ t).1 =
      weightedRead c (weightedFlowAmbient a b t (γ 0).1) := by
    let u := if c then b else a
    let g := fun y : ℝ => weightedPhase (-u) y * weightedRead c (γ y).1
    have hd (y : ℝ) : HasDerivAt g 0 y := by
      have hz := (weightedRead c).hasFDerivAt.comp_hasDerivAt y (hγ y)
      change HasDerivAt (fun s => weightedRead c (γ s).1)
        (weightedRead c (weightedReebAmbient a b (γ y).1)) y at hz
      rw [weighted_read_reeb] at hz
      have hc : weightedClock (-u)= -weightedClock u := by
        unfold weightedClock
        push_cast
        ring
      have h := (weighted_phase_hasDerivAt (-u) y).mul hz
      rw [hc] at h
      refine h.congr_deriv ?_
      change weightedPhase (-u) y * (-weightedClock u) * weightedRead c (γ y).1 +
        weightedPhase (-u) y * (weightedClock u * weightedRead c (γ y).1) = 0
      ring
    have hh := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
      (fun y => (hd y).deriv) t 0
    change weightedPhase (-u) t * weightedRead c (γ t).1 =
      weightedPhase (-u) 0 * weightedRead c (γ 0).1 at hh
    rw [weighted_phase_zero,one_mul] at hh
    rw [weighted_read_flow_ambient,← hh,← mul_assoc,weighted_phase_multiply_opposite,one_mul]
  exact weighted_reads_separate (hRead false) (hRead true)

#print axioms weighted_read_literal
#print axioms weighted_pack_reads
#print axioms weighted_flow_norm
#print axioms weighted_flow_zero
#print axioms weighted_flow_add
#print axioms weighted_flow_joint_smooth_in_ambient
#print axioms weighted_every_actual_reeb_curve_is_the_formula
#print axioms weighted_flow_has_actual_reeb_speed
#print axioms weighted_phase_return_iff
#print axioms weighted_flow_return_iff
#print axioms weighted_closed_orbit_iff_coordinate_axis

end CannasHarness.Smooth.Ch11WeightedHopf
