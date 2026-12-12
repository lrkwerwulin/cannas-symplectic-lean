import CannasHarness.Chapter29IntervalResidualFullMomentMap

/-!
# Cannas29.4: actual residual-circle moment fibers, interval specialization

All points are the actual original diagonal-circle quotient. The actual
residual action is effective, every nonempty actual moment fiber is one
orbit, and stabilizers are trivial in the open interval and the whole
circle at each endpoint. No orbit/fiber or effectiveness hypothesis is
supplied. This is only the exact original n=1,d=2 bounded interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Smooth
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalLiteralLevelReduction
open CannasHarness.Chapter29IntervalProjectionRegularity
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap

theorem exists_circle_mul_of_norm_eq (z w : ℂ) (h : ‖z‖ = ‖w‖) :
    ∃ u : Circle, (u : ℂ)*z = w := by
  by_cases hz : z = 0
  · have hw : w = 0 := norm_eq_zero.mp (by simpa [hz] using h.symm)
    exact ⟨1,by simp [hz,hw]⟩
  · let u : Circle := ⟨w/z,mem_sphere_zero_iff_norm.mpr (by
      simp [← h,norm_ne_zero_iff.mpr hz])⟩
    exact ⟨u,div_mul_cancel₀ w hz⟩

theorem levelMoment_eq_coordinate_norms {a b : ℝ} (p r : Level a b)
    (hm : levelMoment a b p = levelMoment a b r) :
    ‖p.val 0‖ = ‖r.val 0‖ ∧ ‖p.val 1‖ = ‖r.val 1‖ := by
  have h0prod : Real.pi*‖p.val 0‖^2 = Real.pi*‖r.val 0‖^2 := by
    dsimp [levelMoment] at hm
    linarith
  have h0sq : ‖p.val 0‖^2 = ‖r.val 0‖^2 := (mul_left_cancel₀ Real.pi_ne_zero) h0prod
  have hp := level_energy p
  have hr := level_energy r
  dsimp [energy] at hp hr
  have h1sq : ‖p.val 1‖^2 = ‖r.val 1‖^2 := by linarith
  constructor <;> nlinarith [norm_nonneg (p.val 0),norm_nonneg (r.val 0),
    norm_nonneg (p.val 1),norm_nonneg (r.val 1)]

/-- Equal original dual-lattice moments give one ACTUAL residual orbit,
including zero-coordinate endpoint representatives. -/
theorem same_levelMoment_exists_residual {a b : ℝ} (p r : Level a b)
    (hm : levelMoment a b p = levelMoment a b r) :
    ∃ u : Circle, residualAction u (originalProjection a b p) = originalProjection a b r := by
  obtain ⟨h0,h1⟩ := levelMoment_eq_coordinate_norms p r hm
  obtain ⟨t,ht⟩ := exists_circle_mul_of_norm_eq (p.val 0) (r.val 0) h0
  obtain ⟨v,hv⟩ := exists_circle_mul_of_norm_eq (p.val 1) (r.val 1) h1
  refine ⟨t⁻¹*v,Quotient.sound ?_⟩
  change CircleRelated (residualLevel (t⁻¹*v) p) r
  refine ⟨t,?_⟩
  funext i
  fin_cases i
  · exact ht
  · change (t : ℂ)*(((t⁻¹*v : Circle) : ℂ)*p.val 1) = r.val 1
    rw [Circle.coe_mul,Circle.coe_inv]
    calc
      (t : ℂ)*((t : ℂ)⁻¹*(v : ℂ)*p.val 1) = (v : ℂ)*p.val 1 := by
        field_simp [Circle.coe_ne_zero t]
      _ = r.val 1 := hv

theorem moment_eq_iff_same_orbit {a b : ℝ} (q r : OrbitQuotient a b) :
    residualMoment a b q = residualMoment a b r ↔ ∃ u : Circle, residualAction u q = r := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := originalProjection_surjective a b q
    obtain ⟨s,rfl⟩ := originalProjection_surjective a b r
    exact same_levelMoment_exists_residual p s h
  · rintro ⟨u,rfl⟩
    exact (residualMoment_action u q).symm

def residualOrbit {a b : ℝ} (q : OrbitQuotient a b) : Set (OrbitQuotient a b) :=
  Set.range (fun u : Circle ↦ residualAction u q)

/-- Every actual nonempty moment fiber is EXACTLY the residual orbit. -/
theorem moment_fiber_eq_orbit {a b : ℝ} (q : OrbitQuotient a b) :
    residualMoment a b ⁻¹' {residualMoment a b q} = residualOrbit q := by
  ext r
  change residualMoment a b r = residualMoment a b q ↔ ∃ u : Circle, residualAction u q = r
  rw [eq_comm]
  exact moment_eq_iff_same_orbit q r

theorem each_interval_fiber_single_orbit {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Icc a b) :
    ∃ q : OrbitQuotient a b, residualMoment a b q = x ∧
      residualMoment a b ⁻¹' {x} = residualOrbit q := by
  obtain ⟨q,hq⟩ := (residualMoment_range hab).symm ▸ hx
  exact ⟨q,hq,hq ▸ moment_fiber_eq_orbit q⟩

def lowerPole {a b : ℝ} (hab : a < b) : OrbitQuotient a b := (orbitChart hab 1).symm 0

def upperPole {a b : ℝ} (hab : a < b) : OrbitQuotient a b := (orbitChart hab 0).symm 0

@[simp] theorem moment_lowerPole {a b : ℝ} (hab : a < b) : residualMoment a b (lowerPole hab) = a := by
  rw [lowerPole,residualMoment_chart,chartMoment_denominator hab]
  simp [denominator]

@[simp] theorem moment_upperPole {a b : ℝ} (hab : a < b) : residualMoment a b (upperPole hab) = b := by
  rw [upperPole,residualMoment_chart,chartMoment_denominator hab]
  simp [denominator]

@[simp] theorem residualAction_lowerPole {a b : ℝ} (hab : a < b) (u : Circle) :
    residualAction u (lowerPole hab) = lowerPole hab := by
  rw [lowerPole,residualAction_chart]
  simp

@[simp] theorem residualAction_upperPole {a b : ℝ} (hab : a < b) (u : Circle) :
    residualAction u (upperPole hab) = upperPole hab := by
  rw [upperPole,residualAction_chart]
  simp

theorem moment_eq_lower_iff {a b : ℝ} (hab : a < b) (q : OrbitQuotient a b) :
    residualMoment a b q = a ↔ q = lowerPole hab := by
  constructor
  · intro hq
    obtain ⟨u,hu⟩ := (moment_eq_iff_same_orbit (lowerPole hab) q).mp ((moment_lowerPole hab).trans hq.symm)
    rw [residualAction_lowerPole] at hu
    exact hu.symm
  · rintro rfl
    exact moment_lowerPole hab

theorem moment_eq_upper_iff {a b : ℝ} (hab : a < b) (q : OrbitQuotient a b) :
    residualMoment a b q = b ↔ q = upperPole hab := by
  constructor
  · intro hq
    obtain ⟨u,hu⟩ := (moment_eq_iff_same_orbit (upperPole hab) q).mp ((moment_upperPole hab).trans hq.symm)
    rw [residualAction_upperPole] at hu
    exact hu.symm
  · rintro rfl
    exact moment_upperPole hab

theorem level_interior_coordinates_ne_zero {a b : ℝ} (p : Level a b)
    (hp : levelMoment a b p ∈ Ioo a b) : p.val 0 ≠ 0 ∧ p.val 1 ≠ 0 := by
  constructor
  · intro h0
    have h := hp.1
    simp [levelMoment,h0] at h
  · intro h1
    have h := levelMoment_ambient a b p 1
    have hm : levelMoment a b p = b := by
      simpa [intervalAmbientMoment,supportConstants,outwardNormal,h1] using h.symm
    exact (ne_of_lt hp.2) hm

theorem interior_stabilizer_iff {a b : ℝ} (q : OrbitQuotient a b)
    (hq : residualMoment a b q ∈ Ioo a b) (u : Circle) : residualAction u q = q ↔ u = 1 := by
  constructor
  · intro hu
    obtain ⟨p,rfl⟩ := originalProjection_surjective a b q
    obtain ⟨h0,h1⟩ := level_interior_coordinates_ne_zero p hq
    obtain ⟨t,ht⟩ := (Quotient.exact hu : CircleRelated (residualLevel u p) p)
    have ht0 : (t : ℂ)*p.val 0 = p.val 0 := congrFun ht 0
    have htcoe : (t : ℂ) = 1 := (mul_right_cancel₀ h0) (ht0.trans (one_mul (p.val 0)).symm)
    have htone : t = 1 := Subtype.ext htcoe
    subst t
    have hu1 := congrFun ht 1
    change (1 : ℂ)*((u : ℂ)*p.val 1) = p.val 1 at hu1
    simp only [one_mul] at hu1
    exact Subtype.ext ((mul_right_cancel₀ h1) (hu1.trans (one_mul (p.val 1)).symm))
  · rintro rfl
    exact residualAction_one q

/-- Faithful/effective actual circle action, not free at its two poles. -/
theorem residualAction_faithful {a b : ℝ} (hab : a < b) :
    Function.Injective (fun u : Circle ↦ (residualAction u : OrbitQuotient a b → OrbitQuotient a b)) := by
  have hm : (a+b)/2 ∈ Icc a b := by constructor <;> linarith
  obtain ⟨q,hq,_⟩ := each_interval_fiber_single_orbit hab ((a+b)/2) hm
  have hqi : residualMoment a b q ∈ Ioo a b := by rw [hq];constructor <;> linarith
  intro u v huv
  have hsame := congrFun huv q
  change residualAction u q = residualAction v q at hsame
  have hfix : residualAction (v⁻¹*u) q = q := by
    rw [residualAction_mul,hsame,← residualAction_mul,inv_mul_cancel,residualAction_one]
  have hunit := (interior_stabilizer_iff q hqi (v⁻¹*u)).mp hfix
  have hh := congrArg (fun t : Circle ↦ v*t) hunit
  simpa [mul_assoc] using hh

/-- Complete point-stabilizer test: only the two endpoint poles can be
fixed by a nonidentity actual residual circle element. -/
theorem residualAction_fixed_iff {a b : ℝ} (hab : a < b) (q : OrbitQuotient a b) (u : Circle) :
    residualAction u q = q ↔ u = 1 ∨ residualMoment a b q = a ∨ residualMoment a b q = b := by
  constructor
  · intro hu
    by_cases hend : residualMoment a b q = a ∨ residualMoment a b q = b
    · exact Or.inr hend
    have hm : residualMoment a b q ∈ Icc a b := by
      obtain ⟨p,rfl⟩ := originalProjection_surjective a b q
      exact levelMoment_mem_Icc a b p
    have hInt : residualMoment a b q ∈ Ioo a b := by
      constructor
      · rcases lt_or_eq_of_le hm.1 with h | h
        · exact h
        · exact False.elim (hend (Or.inl h.symm))
      · rcases lt_or_eq_of_le hm.2 with h | h
        · exact h
        · exact False.elim (hend (Or.inr h))
    exact Or.inl ((interior_stabilizer_iff q hInt u).mp hu)
  · rintro (rfl | ha | hb)
    · exact residualAction_one q
    · rw [(moment_eq_lower_iff hab q).mp ha]
      exact residualAction_lowerPole hab u
    · rw [(moment_eq_upper_iff hab q).mp hb]
      exact residualAction_upperPole hab u

section Native
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

/-- Native stabilizer subgroup is trivial at EVERY interior moment. -/
theorem residualStabilizer_interior (q : OrbitQuotient a b)
    (hq : residualMoment a b q ∈ Ioo a b) :
    (residualSmoothAction (a := a) (b := b)).stabilizer q = ⊥ := by
  ext u
  change residualAction u q = q ↔ u ∈ (⊥ : Subgroup Circle)
  simp only [Subgroup.mem_bot]
  exact interior_stabilizer_iff q hq u

/-- Native stabilizer subgroup is the WHOLE circle at EITHER endpoint. -/
theorem residualStabilizer_endpoint (q : OrbitQuotient a b)
    (hq : residualMoment a b q = a ∨ residualMoment a b q = b) :
    (residualSmoothAction (a := a) (b := b)).stabilizer q = ⊤ := by
  ext u
  change residualAction u q = q ↔ True
  constructor
  · intro _
    trivial
  · intro _
    exact (residualAction_fixed_iff hab q u).mpr (Or.inr hq)

theorem residualStabilizer_classification (q : OrbitQuotient a b) :
    (residualSmoothAction (a := a) (b := b)).stabilizer q =
      if residualMoment a b q = a ∨ residualMoment a b q = b then ⊤ else ⊥ := by
  by_cases hq : residualMoment a b q = a ∨ residualMoment a b q = b
  · rw [if_pos hq]
    exact residualStabilizer_endpoint q hq
  · rw [if_neg hq]
    ext u
    change residualAction u q = q ↔ u ∈ (⊥ : Subgroup Circle)
    simp only [Subgroup.mem_bot]
    simpa only [hq,or_false] using residualAction_fixed_iff hab q u

/-- Genuine native FaithfulSMul for the underlying actual SmoothAction. -/
theorem residualFaithfulSMul :
    letI : MulAction Circle (OrbitQuotient a b) := (residualSmoothAction (a := a) (b := b)).toMulAction
    FaithfulSMul Circle (OrbitQuotient a b) := by
  letI : MulAction Circle (OrbitQuotient a b) := (residualSmoothAction (a := a) (b := b)).toMulAction
  constructor
  intro u v h
  apply residualAction_faithful hab
  funext q
  exact h q

/-- Native SmoothAction.orbit version of Cannas29.4, for the precise
original bounded-interval construction and ALL points x in [a,b]. -/
theorem native_each_interval_fiber_single_orbit (x : ℝ) (hx : x ∈ Icc a b) :
    ∃ q : OrbitQuotient a b, residualMoment a b q = x ∧
      residualMoment a b ⁻¹' {x} = (residualSmoothAction (a := a) (b := b)).orbit q :=
  each_interval_fiber_single_orbit hab x hx

end Native

theorem actualInterval_fibers_single_orbit {a b : ℝ} (hab : a < b) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    letI : Fact (a < b) := ⟨hab⟩
    ∀ x : ℝ, x ∈ Icc a b → ∃ q : OrbitQuotient a b, residualMoment a b q = x ∧
      residualMoment a b ⁻¹' {x} = (residualSmoothAction (a := a) (b := b)).orbit q := by
  letI : Fact (a < b) := ⟨hab⟩
  exact native_each_interval_fiber_single_orbit

theorem actualInterval_stabilizers {a b : ℝ} (hab : a < b) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    letI : Fact (a < b) := ⟨hab⟩
    ∀ q : OrbitQuotient a b, (residualSmoothAction (a := a) (b := b)).stabilizer q =
      if residualMoment a b q = a ∨ residualMoment a b q = b then ⊤ else ⊥ := by
  letI : Fact (a < b) := ⟨hab⟩
  exact residualStabilizer_classification

end CannasHarness.Chapter29IntervalMomentFibers
