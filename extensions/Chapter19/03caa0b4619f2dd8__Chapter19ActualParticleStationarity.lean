import CannasHarness.Chapter19ActualMassWeightedNewton
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The true closed-interval mass-weighted action has vanishing derivative
against every smooth fixed-endpoint family iff the original Newton system.
Stationarity, not an unrestricted minimum. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace CannasHarness.Ch19ActualFamily

def actualParticleAction {n : ℕ} (m : Fin n → ℝ) (V : Config n → ℝ)
    (q : ℝ → Config n) (a b : ℝ) : ℝ :=
  closedTimeAction (particleMechanicalLagrangian m V) q a b

private theorem mass_residual_continuousOn {n : ℕ} (m : Fin n → ℝ) {V : Config n → ℝ}
    {q : ℝ → Config n} {a b : ℝ} (hab : a < b) (hV : ContDiff ℝ ∞ V)
    (hq : ContDiffOn ℝ ∞ q (window a b)) :
    ContDiffOn ℝ ∞ (particleNewtonResidual m V q a b) (window a b) := by
  have hv : ContDiffOn ℝ ∞ (derivWithin q (window a b)) (window a b) :=
    hq.derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hx : ContDiffOn ℝ ∞ (derivWithin (derivWithin q (window a b)) (window a b))
      (window a b) := hv.derivWithin (uniqueDiffOn_Icc hab) (by simp)
  exact ((massMomentum m).contDiff.comp_contDiffOn hx).add
    ((hV.fderiv_right (m := ∞) (by simp)).comp_contDiffOn hq)

theorem actual_particle_nonaffine_variational_identity {n : ℕ} (m : Fin n → ℝ)
    (V : Config n → ℝ) (G : ℝ × ℝ → Config n) (r a b : ℝ)
    (hr : 0 < r) (hab : a < b) (hV : ContDiff ℝ ∞ V)
    (hG : ContDiffOn ℝ ∞ G (rectangle r a b)) (hfix : FixedEnds G r a b) :
    let q := fun t => G (0,t)
    let c := fun t => parameterField G r a b (0,t)
    HasDerivAt (fun e => actualParticleAction m V (fun t => G (e,t)) a b)
      (-(∫ t in a..b, particleNewtonResidual m V q a b t (c t))) 0 := by
  let q := fun t : ℝ => G (0,t)
  let c := fun t : ℝ => parameterField G r a b (0,t)
  let w := window a b
  let v := derivWithin q w
  let c' := derivWithin c w
  let M := fun t => massMomentum m (v t)
  let M' := fun t => massMomentum m (derivWithin v w t)
  let P := fun t => fderiv ℝ V (q t)
  let A := fun t => M t (c' t)
  let B := fun t => M' t (c t)
  let C := fun t => P t (c t)
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hq : ContDiffOn ℝ ∞ q w := family_slice_smooth hG h0
  have hc : ContDiffOn ℝ ∞ c w ∧ c a = 0 ∧ c b = 0 :=
    fixed_family_actual_endpoint_field G r a b hr hab hG hfix
  have hu : UniqueDiffOn ℝ w := uniqueDiffOn_Icc hab
  have hv : ContDiffOn ℝ ∞ v w := hq.derivWithin hu (by simp)
  have hM : ContinuousOn M w := (massMomentum m).continuous.comp_continuousOn hv.continuousOn
  have hM' : ContinuousOn M' w :=
    (massMomentum m).continuous.comp_continuousOn (hv.continuousOn_derivWithin hu (by simp))
  have hA : ContinuousOn A w := hM.clm_apply (hc.1.continuousOn_derivWithin hu (by simp))
  have hB : ContinuousOn B w := hM'.clm_apply hc.1.continuousOn
  have hC : ContinuousOn C w :=
    ((hV.continuous_fderiv (by simp)).comp_continuousOn hq.continuousOn).clm_apply hc.1.continuousOn
  have hprod (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => M s (c s)) (B t + A t) t := by
    have ht' := Ioo_subset_Icc_self ht
    have hn := Icc_mem_nhds ht.1 ht.2
    have hdM : HasDerivWithinAt M (M' t) w t :=
      (massMomentum m).hasFDerivAt.comp_hasDerivWithinAt t
        ((hv.differentiableOn (by simp) t ht').hasDerivWithinAt)
    have hdc : HasDerivWithinAt c (c' t) w t :=
      (hc.1.differentiableOn (by simp) t ht').hasDerivWithinAt
    exact (hdM.clm_apply hdc).hasDerivAt hn
  have hzero : (∫ t in a..b, B t + A t) = 0 := by
    simpa only [hc.2.1, hc.2.2, map_zero, sub_self] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
        (hM.clm_apply hc.1.continuousOn) hprod
        ((hB.add hA).intervalIntegrable_of_Icc (μ := volume) hab.le))
  have iA := hA.intervalIntegrable_of_Icc (μ := volume) hab.le
  have iB := hB.intervalIntegrable_of_Icc (μ := volume) hab.le
  have iC := hC.intervalIntegrable_of_Icc (μ := volume) hab.le
  rw [intervalIntegral.integral_add iB iA] at hzero
  have hCalc : (∫ t in a..b, fderiv ℝ (particleMechanicalLagrangian m V) (q t, v t) (c t, c' t)) =
      -(∫ t in a..b, particleNewtonResidual m V q a b t (c t)) := by
    have h1 : (fun t => fderiv ℝ (particleMechanicalLagrangian m V) (q t, v t) (c t, c' t)) =
        fun t => A t - C t := by
      funext t
      exact particleMechanicalLagrangian_fderiv m hV (q t) (v t) (c t) (c' t)
    have h2 : (fun t => particleNewtonResidual m V q a b t (c t)) = fun t => B t + C t := rfl
    rw [h1, h2, intervalIntegral.integral_sub iA iC, intervalIntegral.integral_add iB iC]
    linarith
  change HasDerivAt (fun e => actualParticleAction m V (fun t => G (e,t)) a b)
    (-(∫ t in a..b, particleNewtonResidual m V q a b t (c t))) 0
  rw [← hCalc]
  exact actual_nonaffine_family_firstVariation (particleMechanicalLagrangian m V) G r a b
    hr hab (particleMechanicalLagrangian_smooth m hV) hG

def ActualParticleStationary {n : ℕ} (m : Fin n → ℝ) (V : Config n → ℝ)
    (q : ℝ → Config n) (a b : ℝ) : Prop :=
  ∀ (r : ℝ) (G : ℝ × ℝ → Config n), 0 < r →
    ContDiffOn ℝ ∞ G (rectangle r a b) →
    EqOn (fun t => G (0,t)) q (window a b) →
    FixedEnds G r a b →
    HasDerivAt (fun e => actualParticleAction m V (fun t => G (e,t)) a b) 0 0

private theorem actual_particle_residual_congr {n : ℕ} (m : Fin n → ℝ) (V : Config n → ℝ)
    {q₁ q₂ : ℝ → Config n} {a b : ℝ} (h : EqOn q₁ q₂ (window a b)) :
    EqOn (particleNewtonResidual m V q₁ a b) (particleNewtonResidual m V q₂ a b) (window a b) := by
  have hd : EqOn (derivWithin q₁ (window a b)) (derivWithin q₂ (window a b)) (window a b) :=
    fun t ht => derivWithin_congr h (h ht)
  intro t ht
  simp only [particleNewtonResidual, h ht, derivWithin_congr hd (hd ht)]

private theorem affine_initial_parameter_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q c : ℝ → E} {a b t : ℝ} (hab : a < b) (ht : t ∈ window a b)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => q z.2 + z.1 • c z.2) (rectangle 1 a b)) :
    parameterField (fun z : ℝ × ℝ => q z.2 + z.1 • c z.2) 1 a b (0,t) = c t := by
  let G := fun z : ℝ × ℝ => q z.2 + z.1 • c z.2
  have h0 : (0 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hd := (family_hasDerivWithinAt_parameter_phase (G := G)
    (by norm_num : (0 : ℝ) < 1) hab hG h0 ht).hasFDerivWithinAt.fst.hasDerivWithinAt
  have hfst (x y : E) : (ContinuousLinearMap.fst ℝ E E) (x,y) = x := rfl
  have hd' : HasDerivWithinAt (fun e : ℝ => q t + e • c t)
      (parameterField G 1 a b (0,t)) (Icc (-1) 1) 0 := by
    simpa only [G, familyPhase, ContinuousLinearMap.comp_apply,
      hfst, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hd
  have hc := (((hasDerivAt_id (0 : ℝ)).smul_const (c t)).const_add (q t)).hasDerivWithinAt
    (s := Icc (-1) 1)
  have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 0 h0
  simpa only [one_smul, id_eq] using (hd'.derivWithin hu).symm.trans (hc.derivWithin hu)

theorem actualParticleStationary_iff_Newton {n : ℕ} (m : Fin n → ℝ) {V : Config n → ℝ}
    {q : ℝ → Config n} {a b : ℝ} (hab : a < b) (hV : ContDiff ℝ ∞ V)
    (hq : ContDiffOn ℝ ∞ q (window a b)) :
    ActualParticleStationary m V q a b ↔
      ∀ t ∈ window a b, actualParticleNewton m V q a b t := by
  constructor
  · intro hs
    let R := particleNewtonResidual m V q a b
    have hR := mass_residual_continuousOn m hab hV hq
    have hr0 (u : Config n) : EqOn (fun s => R s u) 0 (Ioo a b) := by
      intro t ht
      let weight := fun s : ℝ => (s-a)*(b-s)
      let c := fun s => (weight s * R s u) • u
      let G := fun z : ℝ × ℝ => q z.2 + z.1 • c z.2
      have hw : ContDiff ℝ ∞ weight :=
        (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
      have hRu : ContDiffOn ℝ ∞ (fun s => R s u) (window a b) :=
        hR.clm_apply contDiffOn_const
      have hc : ContDiffOn ℝ ∞ c (window a b) :=
        (hw.contDiffOn.mul hRu).smul contDiffOn_const
      have hmap : MapsTo Prod.snd (rectangle 1 a b) (window a b) := fun _ hz => hz.2
      have hG : ContDiffOn ℝ ∞ G (rectangle 1 a b) :=
        (hq.comp contDiffOn_snd hmap).add (contDiffOn_fst.smul (hc.comp contDiffOn_snd hmap))
      have hb : (fun t => G (0,t)) = q := by funext s; simp [G]
      have hfix : FixedEnds G 1 a b := by
        intro e _
        simp [G, c, weight]
      have hD0 := hs 1 G (by norm_num) hG (fun t _ => congrFun hb t) hfix
      have hD := actual_particle_nonaffine_variational_identity m V G 1 a b
        (by norm_num) hab hV hG hfix
      rw [hb] at hD
      have hz := neg_eq_zero.mp (hD.unique hD0)
      have hZ : (∫ s in a..b, weight s * (R s u)^2) = 0 := by
        rw [← hz]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab.le]
        intro s hst
        have hpar : parameterField G 1 a b (0,s) = c s :=
          affine_initial_parameter_field hab hst hG
        change weight s * (R s u)^2 = R s (parameterField G 1 a b (0,s))
        rw [hpar]
        simp only [c, map_smul, smul_eq_mul]
        ring
      change R t u = 0
      by_contra ht'
      have hpos : 0 < ∫ s in a..b, weight s * (R s u)^2 :=
        intervalIntegral.integral_pos hab
        (hw.continuous.continuousOn.mul (hRu.continuousOn.pow 2))
        (fun s hm => mul_nonneg (mul_nonneg (sub_nonneg.mpr hm.1.le)
          (sub_nonneg.mpr hm.2)) (sq_nonneg _))
        ⟨t, Ioo_subset_Icc_self ht, mul_pos (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
          (sq_pos_of_ne_zero ht')⟩
      rw [hZ] at hpos
      exact (lt_irrefl 0) hpos
    intro t ht
    apply (particle_newton_iff_actual_residual m hab hV hq ht).2
    ext u
    exact (hr0 u).of_subset_closure (hR.continuousOn.clm_apply continuousOn_const)
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne]) ht
  · intro h r G hr hG hb hfix
    have h := fun t ht => (particle_newton_iff_actual_residual m hab hV hq ht).1 (h t ht)
    have hc := actual_particle_residual_congr m V hb
    have hD := actual_particle_nonaffine_variational_identity m V G r a b hr hab hV hG hfix
    have hz : (∫ t in a..b, particleNewtonResidual m V (fun t => G (0,t)) a b t
        (parameterField G r a b (0,t))) = 0 := by
      calc
        _ = ∫ t in a..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hab.le]
          intro t ht
          simp only [hc ht, h t ht, zero_apply]
        _ = 0 := intervalIntegral.integral_zero
    dsimp only at hD
    rw [hz, neg_zero] at hD
    exact hD

#print axioms actual_particle_nonaffine_variational_identity
#print axioms actualParticleStationary_iff_Newton

end CannasHarness.Ch19ActualFamily
