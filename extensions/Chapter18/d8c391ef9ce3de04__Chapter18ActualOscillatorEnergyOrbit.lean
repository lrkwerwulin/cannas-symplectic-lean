import CannasHarness.Chapter18ActualOscillatorFlow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Cannas da Silva §18.4 b005 and b009–b012, the explicit positive
regular-energy ellipse of the actual harmonic oscillator. The true
phase locus is one time orbit, with a literal oriented polar model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

noncomputable section
open Set Function Complex
open scoped ContDiff
namespace CannasHarness.Chapter18ActualOscillatorEnergyOrbit

open Chapter18ActualOscillatorFlow

def energyRadius (m E : ℝ) : ℝ := Real.sqrt (2*m*E)
abbrev EnergyLevel (m k E : ℝ) := {x : Phase // energy m k x = E}
abbrev RoundPhase (m E : ℝ) := ↥(Metric.sphere (0:ℂ) (energyRadius m E))

theorem energyRadius_pos {m E : ℝ} (hm : 0 < m) (hE : 0 < E) :
    0 < energyRadius m E := Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) hm) hE)

theorem encoded_norm_sq_on_level {m k E : ℝ} (hm : 0 < m) (hk : 0 < k)
    (x : EnergyLevel m k E) :
    Complex.normSq (encode (springScale m k) x.val) = 2*m*E := by
  have hx := x.property
  rw [energy_encoded hm hk,div_eq_iff (by positivity : 2*m ≠ 0)] at hx
  simpa [mul_comm E] using hx

theorem encoded_norm_on_level {m k E : ℝ} (hm : 0 < m) (hk : 0 < k) (x : EnergyLevel m k E) :
    ‖encode (springScale m k) x.val‖ = energyRadius m E := by
  rw [Complex.norm_def,encoded_norm_sq_on_level hm hk x]
  rfl

private theorem encode_faithful {b : ℝ} (hb : b ≠ 0) : Injective (encode b) := by
  intro x y h
  have hh := congrArg (decode b) h
  rwa [decode_encode hb,decode_encode hb] at hh

/-- The actual positive-energy level is regular: the native derivative
of the original energy is surjective at every point of that level. -/
theorem positive_energy_level_regular {m k E : ℝ} (hm : 0 < m) (hE : 0 < E)
    (x : EnergyLevel m k E) : Surjective (fderiv ℝ (energy m k) x.val) := by
  rw [(energy_hasFDerivAt hm x.val).fderiv]
  have hh : energyDerivative m k x.val x.val = 2*E := by
    change (k*x.val.1)*x.val.1+(x.val.2/m)*x.val.2 = 2*E
    calc
      _ = 2*energy m k x.val := by
        unfold energy
        field_simp [hm.ne']
        ring
      _ = _ := congrArg (fun e : ℝ ↦ 2*e) x.property
  intro y
  refine ⟨(y/(2*E)) • x.val,?_⟩
  rw [map_smul,hh,smul_eq_mul]
  exact div_mul_cancel₀ _ (by positivity)

theorem exists_radian_of_norm_one (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, Complex.exp ((θ:ℂ)*Complex.I) = u := by
  have h : u ∈ Metric.sphere (0:ℂ) 1 := by
    rwa [Metric.mem_sphere,dist_zero_right]
  rw [← Complex.range_exp_mul_I] at h
  exact h

/-- Any two points on the same original positive energy level are
connected by a single actual oscillator time, not just connected in
an abstract lattice quotient. -/
theorem positive_energy_single_time_orbit {m k E : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hE : 0 < E) (x y : EnergyLevel m k E) :
    ∃ t : ℝ, flow m k t x.val = y.val := by
  let u := encode (springScale m k) x.val
  let v := encode (springScale m k) y.val
  have hnu : ‖u‖ = energyRadius m E := encoded_norm_on_level hm hk x
  have hnv : ‖v‖ = energyRadius m E := encoded_norm_on_level hm hk y
  have hu : u ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hnu]
    exact (energyRadius_pos hm hE).ne'
  have hratio : ‖v/u‖ = 1 := by
    rw [norm_div,hnv,hnu,div_self (energyRadius_pos hm hE).ne']
  obtain ⟨θ,hθ⟩ := exists_radian_of_norm_one (v/u) hratio
  refine ⟨θ/frequency m k,?_⟩
  apply encode_faithful (springScale_pos hm hk).ne'
  rw [flow_encoded hm hk,angularPhase_exact]
  have hh : frequency m k*(θ/frequency m k) = θ := by
    field_simp [(frequency_pos hm hk).ne']
  change Complex.exp (((frequency m k*(θ/frequency m k):ℝ):ℂ)*Complex.I)*u = v
  rw [hh,hθ]
  exact div_mul_cancel₀ v hu

private def encodeCLM (b : ℝ) : Phase →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((b • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem encodeCLM_exact (b : ℝ) (x : Phase) : encodeCLM b x = encode b x := rfl

private def energyToCircle {m k E : ℝ} (hm : 0 < m) (hk : 0 < k)
    (x : EnergyLevel m k E) : RoundPhase m E :=
  ⟨encode (springScale m k) x.val,by
    rw [Metric.mem_sphere,dist_zero_right]
    exact encoded_norm_on_level hm hk x⟩

private def circleToEnergy {m k E : ℝ} (hm : 0 < m) (hk : 0 < k) (hE : 0 < E)
    (z : RoundPhase m E) : EnergyLevel m k E :=
  ⟨decode (springScale m k) z.val,by
    rw [energy_encoded hm hk,encode_decode (springScale_pos hm hk).ne',Complex.normSq_eq_norm_sq]
    have h : ‖z.val‖ = energyRadius m E := by
      have hz := z.property
      rwa [Metric.mem_sphere,dist_zero_right] at hz
    rw [h,energyRadius,Real.sq_sqrt (by positivity : 0 ≤ 2*m*E)]
    exact mul_div_cancel_left₀ E (by positivity : 2*m ≠ 0)⟩

/-- The actual inherited level topology is exactly the round sphere
topology after the given original oriented rescaling. -/
def actualPositiveEnergyCircle {m k E : ℝ} (hm : 0 < m) (hk : 0 < k) (hE : 0 < E) :
    EnergyLevel m k E ≃ₜ RoundPhase m E where
  toFun := energyToCircle hm hk
  invFun := circleToEnergy hm hk hE
  left_inv x := Subtype.ext (decode_encode (springScale_pos hm hk).ne' x.val)
  right_inv z := Subtype.ext (encode_decode (springScale_pos hm hk).ne' z.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (encodeCLM (springScale m k)).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (decode (springScale m k)).continuous.comp continuous_subtype_val

/-- All positive-radius phases in the actual angle/radius coordinates.
The sign of the imaginary momentum is kept in the original readout. -/
def polarPhase (m k : ℝ) (a : Phase) : Phase :=
  decode (springScale m k) ((a.2:ℂ)*Complex.exp ((a.1:ℂ)*Complex.I))

theorem polarPhase_energy {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (a : Phase) :
    energy m k (polarPhase m k a) = a.2^2/(2*m) := by
  rw [energy_encoded hm hk,polarPhase,encode_decode (springScale_pos hm hk).ne',
    Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I,one_pow,mul_one,pow_two]

theorem positive_energy_has_literal_angle {m k E : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hE : 0 < E) (x : EnergyLevel m k E) :
    ∃ θ : ℝ, polarPhase m k (θ,energyRadius m E) = x.val := by
  let u := encode (springScale m k) x.val
  let r := energyRadius m E
  have hr : 0 < r := energyRadius_pos hm hE
  have hn : ‖u‖ = r := encoded_norm_on_level hm hk x
  have hv : ‖u/(r:ℂ)‖ = 1 := by
    rw [norm_div,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_self hr.ne']
  obtain ⟨θ,hθ⟩ := exists_radian_of_norm_one (u/(r:ℂ)) hv
  refine ⟨θ,?_⟩
  apply encode_faithful (springScale_pos hm hk).ne'
  rw [polarPhase,encode_decode (springScale_pos hm hk).ne']
  change (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I) = u
  rw [hθ,mul_comm]
  exact div_mul_cancel₀ u (by exact_mod_cast hr.ne')

theorem polarPhase_actual_angle_translation {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (t : ℝ) (a : Phase) :
    flow m k t (polarPhase m k a) = polarPhase m k (a.1+frequency m k*t,a.2) := by
  simp only [flow,polarPhase,encode_decode (springScale_pos hm hk).ne',angularPhase_exact]
  congr 1
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

#print axioms encoded_norm_on_level
#print axioms positive_energy_level_regular
#print axioms positive_energy_single_time_orbit
#print axioms actualPositiveEnergyCircle
#print axioms polarPhase_energy
#print axioms positive_energy_has_literal_angle
#print axioms polarPhase_actual_angle_translation
end CannasHarness.Chapter18ActualOscillatorEnergyOrbit
