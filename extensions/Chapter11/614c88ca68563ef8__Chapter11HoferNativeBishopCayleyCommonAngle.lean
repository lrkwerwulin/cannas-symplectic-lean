import CannasHarness.Chapter11HoferNativeBishopOriginalCircleContactMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The actual original Cayley seam is the fixed original positive polar
circle composed with a strictly increasing one-turn angular parameter.
The pole corresponds to the two omitted endpoints of a true open
angular interval, not a branch or a zero-velocity point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option synthInstance.maxHeartbeats 920000
noncomputable section
open Set Filter Function MeasureTheory Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

def nativeHoferCayleyAngleOffset (q : ℂ) : ℝ :=
  Complex.arg q / nativeHoferTurn

def nativeHoferCayleyAngle (r ρ : ℝ) (q : ℂ) (t : ℝ) : ℝ :=
  nativeHoferCayleyAngleOffset q + (Real.arctan (nativeCayleyScale r ρ*t)+Real.pi/2)/Real.pi

def nativeHoferCayleyAngleVelocity (r ρ t : ℝ) : ℝ :=
  ((1+(nativeCayleyScale r ρ*t)^2)⁻¹*nativeCayleyScale r ρ)/Real.pi

private theorem native_half_angle_Cayley_complex (y : ℝ) :
    (1+(y:ℂ)*Complex.I)/(1-(y:ℂ)*Complex.I)=
      Complex.exp ((2*Real.arctan y:ℝ)*Complex.I) := by
  let θ := Real.arctan y
  have hcos : Real.cos θ≠0 := (Real.cos_arctan_pos y).ne'
  have hs : Real.sin θ=y*Real.cos θ := by
    apply (div_eq_iff hcos).mp
    rw [←Real.tan_eq_sin_div_cos]
    exact Real.tan_arctan y
  have hp : Complex.exp ((θ:ℂ)*Complex.I)=(Real.cos θ:ℂ)*(1+(y:ℂ)*Complex.I) := by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,hs,Complex.ofReal_mul]
    ring
  have hm : Complex.exp ((-(θ:ℂ))*Complex.I)=(Real.cos θ:ℂ)*(1-(y:ℂ)*Complex.I) := by
    rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_cos,←Complex.ofReal_sin,
      hs,Complex.ofReal_mul]
    ring
  symm
  calc
    Complex.exp ((2*Real.arctan y:ℝ)*Complex.I)=
        Complex.exp ((θ:ℂ)*Complex.I)/Complex.exp ((-(θ:ℂ))*Complex.I) := by
      rw [←Complex.exp_sub]
      congr 1
      change ((2*θ:ℝ):ℂ)*Complex.I=(θ:ℂ)*Complex.I-(-(θ:ℂ))*Complex.I
      push_cast
      ring
    _=_ := by rw [hp,hm,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hcos)]

private theorem native_circle_is_true_complex_phase (r t : ℝ) :
    nativeHoferCircle r t=CE ((r:ℂ)*Complex.exp ((nativeHoferTurn*t-Real.pi:ℝ)*Complex.I)) := by
  let θ := nativeHoferTurn*t-Real.pi
  change polarCoord.symm (r,θ)=CE ((r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))
  have hExp : Complex.exp ((θ:ℂ)*Complex.I)=
      (Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I := by
    rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  rw [hExp]
  change (r*Real.cos θ,r*Real.sin θ)=_
  rw [Complex.equivRealProdCLM_apply]
  apply Prod.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add]

theorem native_hofer_Cayley_seam_is_actual_common_angle
    (r ρ : ℝ) (q : ℂ) (hq : ‖q‖=1) :
    nativeHoferOriginalCayleySeamArc r ρ q=
      nativeHoferCircle r ∘ nativeHoferCayleyAngle r ρ q := by
  funext t
  let k := nativeCayleyScale r ρ
  let y := k*t
  have hθ : nativeHoferTurn*nativeHoferCayleyAngle r ρ q t-Real.pi =
      Complex.arg q+2*Real.arctan y := by
    change nativeHoferTurn*(Complex.arg q/nativeHoferTurn+(Real.arctan y+Real.pi/2)/Real.pi)
      -Real.pi=_
    unfold nativeHoferTurn
    field_simp [Real.pi_ne_zero]
    ring
  have hq' : Complex.exp ((Complex.arg q:ℂ)*Complex.I)=q := by
    simpa only [hq,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I q
  have hz : Complex.equivRealProdCLM.symm ((0,t):P)=(t:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  change CE (nativeCayleyWorld r ρ q (Complex.equivRealProdCLM.symm ((0,t):P))) =
    nativeHoferCircle r (nativeHoferCayleyAngle r ρ q t)
  rw [native_circle_is_true_complex_phase,hθ,hz,nativeCayleyWorld,nativeUnitCayley,nativeCayleyDenom]
  apply congrArg CE
  have hy : ((nativeCayleyScale r ρ:ℝ):ℂ)*((t:ℂ)*Complex.I)=((y:ℝ):ℂ)*Complex.I := by
    dsimp only [y,k]
    push_cast
    ring
  rw [hy,native_half_angle_Cayley_complex]
  have hexp : Complex.exp ((Complex.arg q+2*Real.arctan y:ℝ)*Complex.I) =
      q*Complex.exp ((2*Real.arctan y:ℝ)*Complex.I) := by
    calc
      _=Complex.exp ((Complex.arg q:ℂ)*Complex.I+((2*Real.arctan y:ℝ):ℂ)*Complex.I) := by
        rw [Complex.ofReal_add,add_mul]
      _=_ := by rw [Complex.exp_add,hq']
  rw [hexp]
  ring

theorem native_hofer_Cayley_angle_velocity_range
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) :
    let φ := nativeHoferCayleyAngle r ρ q
    let c := nativeHoferCayleyAngleOffset q
    (-1≤c ∧ c≤1) ∧ StrictMono φ ∧
    (∀ t,0<nativeHoferCayleyAngleVelocity r ρ t ∧
      HasDerivAt φ (nativeHoferCayleyAngleVelocity r ρ t) t) ∧
    φ '' (univ : Set ℝ)=Ioo c (c+1) := by
  let k := nativeCayleyScale r ρ
  let φ := nativeHoferCayleyAngle r ρ q
  let c := nativeHoferCayleyAngleOffset q
  have hk : 0<k := native_cayley_scale_pos hr hρ
  have hT := native_hofer_turn_pos
  have hc : -1≤c ∧ c≤1 := by
    change -1≤Complex.arg q/nativeHoferTurn ∧ Complex.arg q/nativeHoferTurn≤1
    rw [le_div_iff₀ hT,div_le_iff₀ hT]
    unfold nativeHoferTurn
    constructor <;> linarith [Complex.arg_le_pi q,Complex.neg_pi_lt_arg q,Real.pi_pos]
  refine ⟨hc,?_,?_,?_⟩
  · intro s t hst
    have hA := Real.arctan_strictMono (mul_lt_mul_of_pos_left hst hk)
    have hB := div_lt_div_of_pos_right (add_lt_add_left hA (Real.pi/2)) Real.pi_pos
    change c+(Real.arctan (k*s)+Real.pi/2)/Real.pi<
      c+(Real.arctan (k*t)+Real.pi/2)/Real.pi
    linarith
  · intro t
    have hh : HasDerivAt (fun x : ℝ=>k*x) k t := hasDerivAt_const_mul k
    have hd := (Real.hasDerivAt_arctan' (k*t)).comp t hh
    have hs := ((hd.add_const (Real.pi/2)).div_const Real.pi).const_add c
    change HasDerivAt φ (nativeHoferCayleyAngleVelocity r ρ t) t at hs
    exact ⟨by dsimp [nativeHoferCayleyAngleVelocity]; positivity,hs⟩
  · ext s
    constructor
    · rintro ⟨t,_,rfl⟩
      change c<c+(Real.arctan (k*t)+Real.pi/2)/Real.pi ∧
        c+(Real.arctan (k*t)+Real.pi/2)/Real.pi<c+1
      have h₁ : 0<(Real.arctan (k*t)+Real.pi/2)/Real.pi :=
        div_pos (by linarith [Real.neg_pi_div_two_lt_arctan (k*t)]) Real.pi_pos
      have h₂ : (Real.arctan (k*t)+Real.pi/2)/Real.pi<1 :=
        (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two (k*t)])
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨hs,ht⟩
      let a := (s-c)*Real.pi-Real.pi/2
      have hL : -(Real.pi/2)<a := by dsimp [a]; nlinarith [mul_pos (sub_pos.mpr hs) Real.pi_pos]
      have hR : a<Real.pi/2 := by
        dsimp [a]
        nlinarith [mul_pos (sub_pos.mpr ht) Real.pi_pos]
      let t := Real.tan a/k
      have ht' : k*t=Real.tan a := by dsimp [t]; rw [mul_div_cancel₀ _ hk.ne']
      refine ⟨t,mem_univ t,?_⟩
      change c+(Real.arctan (k*t)+Real.pi/2)/Real.pi=s
      rw [ht',Real.arctan_tan hL hR]
      dsimp [a]
      field_simp [Real.pi_ne_zero]
      ring

theorem native_hofer_fixed_circle_one_period (r : ℝ) :
    Function.Periodic (nativeHoferCircle r) 1 ∧
      Function.Periodic (nativeHoferCircleVelocity r) 1 := by
  have hC : Function.Periodic (nativeHoferCircle r) 1 := by
    intro t
    unfold nativeHoferCircle
    have he : nativeHoferTurn*(t+1)-Real.pi=
        (nativeHoferTurn*t-Real.pi)+2*Real.pi := by unfold nativeHoferTurn; ring
    rw [he]
    change (r*Real.cos ((nativeHoferTurn*t-Real.pi)+2*Real.pi),
      r*Real.sin ((nativeHoferTurn*t-Real.pi)+2*Real.pi))=_
    rw [Real.cos_add_two_pi,Real.sin_add_two_pi]
    rfl
  exact ⟨hC,fun t=>by rw [nativeHoferCircleVelocity,nativeHoferCircleVelocity,hC t]⟩

#print axioms native_hofer_Cayley_seam_is_actual_common_angle
#print axioms native_hofer_Cayley_angle_velocity_range
#print axioms native_hofer_fixed_circle_one_period
end CannasHarness.Smooth.Ch11HoferNativeBubble

