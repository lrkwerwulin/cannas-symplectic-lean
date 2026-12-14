import CannasHarness.Chapter11WeightedHopfActualFlow
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Analysis.Real.Sqrt

/-! A fixed irrational ratio in the actual weighted model, proved
by natural-number descent rather than assumed or imported from a
missing irrationality library. The source comparison concerns the
printed questions, not the assertion of a new textbook theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
namespace CannasHarness.Smooth.Ch11WeightedHopf
open Ch11OriginalHopfPositive Ch11ActualHopfMeridian
open Set

theorem weighted_no_natural_square_double_positive_square (n m : ℕ)
    (hn : n ≠ 0) : m^2 ≠ 2*n^2 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    intro h
    have hmEven : Even (m^2) := ⟨n^2,by omega⟩
    obtain ⟨k,hk⟩ := (Nat.even_pow.mp hmEven).1
    have hKn : n^2=2*k^2 := by
      rw [hk,← two_mul,mul_pow] at h
      norm_num at h
      omega
    have hnEven : Even (n^2) := ⟨k^2,by omega⟩
    obtain ⟨l,hl⟩ := (Nat.even_pow.mp hnEven).1
    have hKl : k^2=2*l^2 := by
      rw [hl,← two_mul,mul_pow] at hKn
      norm_num at hKn
      omega
    exact ih l (by omega) k (by omega) hKl

theorem weighted_sqrt_two_integer_nonresonance (m n : ℤ) (hn : n≠0) :
    Real.sqrt 2*(n:ℝ) ≠ (m:ℝ) := by
  intro h
  have hq : (m:ℝ)^2=2*(n:ℝ)^2 := by
    rw [← h,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hz : m^2=2*n^2 := by exact_mod_cast hq
  have hn' : n.natAbs≠0 := by simpa using hn
  apply weighted_no_natural_square_double_positive_square n.natAbs m.natAbs hn'
  simpa only [Int.natAbs_pow,Int.natAbs_mul,show Int.natAbs (2:ℤ)=2 from rfl] using congrArg Int.natAbs hz

theorem weighted_sqrt_two_nonresonant : weightedNonresonant (Real.sqrt 2) 1 := by
  intro m n hn
  rw [one_mul]
  exact weighted_sqrt_two_integer_nonresonance m n hn

theorem weighted_sqrt_two_closed_orbits_exact_points (p : ActualUnitSphere) :
    weightedClosedOrbit (Real.sqrt 2) 1 p ↔
      (p.1 0=0 ∧ p.1 1=0) ∨ (p.1 2=0 ∧ p.1 3=0) := by
  rw [weighted_closed_orbit_iff_coordinate_axis
      (Real.sqrt_pos.2 (by norm_num)) zero_lt_one weighted_sqrt_two_nonresonant,
    weighted_read_literal false,weighted_read_literal true]
  change ((⟨p.1 0,p.1 1⟩:ℂ)=0 ∨ (⟨p.1 2,p.1 3⟩:ℂ)=0) ↔ _
  rw [Complex.ext_iff,Complex.ext_iff]
  rfl

def weightedOrbitImage (a b : ℝ) (p : ActualUnitSphere) : Set ActualUnitSphere :=
  range (fun t : ℝ => weightedFlow a b t p)

theorem weighted_true_axis_orbit_image (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (c : Bool) (p : ActualUnitSphere) (hz : weightedRead (!c) p.1=0) :
    weightedOrbitImage a b p = {q : ActualUnitSphere | weightedRead (!c) q.1=0} := by
  let a' := if c then b else a
  have ha' : a'≠0 := by
    cases c
    · exact ha.ne'
    · exact hb.ne'
  have hnorm (x : ActualUnitSphere) (h : weightedRead (!c) x.1=0) :
      ‖weightedRead c x.1‖=1 := by
    have hSum := weighted_pack_norm_sq (weightedRead false x.1) (weightedRead true x.1)
    rw [weighted_pack_reads,actual_unit_sphere_norm,one_pow] at hSum
    have hSq : ‖weightedRead c x.1‖^2=1 := by
      cases c
      · change weightedRead true x.1=0 at h
        rw [h,norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] at hSum
        exact hSum.symm
      · change weightedRead false x.1=0 at h
        rw [h,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add] at hSum
        exact hSum.symm
    apply (sq_eq_sq₀ (norm_nonneg _) (zero_le_one' ℝ)).1
    rw [hSq,one_pow]
  ext q
  constructor
  · rintro ⟨t,rfl⟩
    change weightedRead (!c) (weightedFlowAmbient a b t p.1)=0
    rw [weighted_read_flow_ambient,hz,mul_zero]
  · intro hq
    have hq' : weightedRead (!c) q.1=0 := hq
    let u := weightedRead c q.1 / weightedRead c p.1
    have hU : ‖u‖=1 := by rw [show u=_ from rfl,norm_div,hnorm q hq',hnorm p hz,div_one]
    obtain ⟨t,ht⟩ := actual_coordinate_phase_covers_every_unit u hU
    let T := t/a'
    have hφ : weightedPhase a' T=u := by
      change actualCoordinateHopfPhase (a'*(t/a'))=u
      rw [show a'*(t/a')=t by field_simp]
      exact ht
    have hP : weightedRead c p.1≠0 := by
      intro h
      have hU := hnorm p hz
      rw [h,norm_zero] at hU
      exact zero_ne_one hU
    have e1 : weightedRead c (weightedFlowAmbient a b T p.1)=weightedRead c q.1 := by
      rw [weighted_read_flow_ambient]
      change weightedPhase a' T * weightedRead c p.1=weightedRead c q.1
      rw [hφ]
      exact div_mul_cancel₀ _ hP
    have e2 : weightedRead (!c) (weightedFlowAmbient a b T p.1)=weightedRead (!c) q.1 := by
      rw [weighted_read_flow_ambient,hz,mul_zero,hq']
    refine ⟨T,Subtype.ext ?_⟩
    change weightedFlowAmbient a b T p.1=q.1
    cases c
    · exact weighted_reads_separate e1 e2
    · exact weighted_reads_separate e2 e1

def weightedFirstAxis : Set ActualUnitSphere := {p | weightedRead true p.1=0}
def weightedSecondAxis : Set ActualUnitSphere := {p | weightedRead false p.1=0}

theorem weighted_coordinate_axes_are_nonempty_disjoint :
    weightedFirstAxis.Nonempty ∧ weightedSecondAxis.Nonempty ∧
      Disjoint weightedFirstAxis weightedSecondAxis := by
  refine ⟨⟨actualCoordinateHopfCurve false 0,?_⟩,⟨actualCoordinateHopfCurve true 0,?_⟩,?_⟩
  · rw [show actualCoordinateHopfCurve false 0 ∈ weightedFirstAxis ↔
      weightedRead true (actualCoordinateHopfCurve false 0).1 = 0 from Iff.rfl,
      weighted_read_literal]
    rfl
  · rw [show actualCoordinateHopfCurve true 0 ∈ weightedSecondAxis ↔
      weightedRead false (actualCoordinateHopfCurve true 0).1 = 0 from Iff.rfl,
      weighted_read_literal]
    rfl
  · refine Set.disjoint_left.2 ?_
    intro p hp hq
    have ht : weightedRead true p.1=0 := hp
    have hf : weightedRead false p.1=0 := hq
    have h := weighted_pack_norm_sq (weightedRead false p.1) (weightedRead true p.1)
    rw [weighted_pack_reads,actual_unit_sphere_norm,ht,hf] at h
    norm_num at h

theorem weighted_exactly_two_closed_orbit_images {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hnr : weightedNonresonant a b) :
    {S : Set ActualUnitSphere | ∃ p : ActualUnitSphere,
      weightedClosedOrbit a b p ∧ weightedOrbitImage a b p=S}
      = {weightedFirstAxis,weightedSecondAxis} := by
  have h := weighted_coordinate_axes_are_nonempty_disjoint
  ext S
  constructor
  · rintro ⟨p,hp,rfl⟩
    change weightedOrbitImage a b p=weightedFirstAxis ∨ weightedOrbitImage a b p=weightedSecondAxis
    obtain hP|hP := (weighted_closed_orbit_iff_coordinate_axis ha hb
      hnr p).1 hp
    · right
      exact weighted_true_axis_orbit_image _ _ ha hb true p hP
    · left
      exact weighted_true_axis_orbit_image _ _ ha hb false p hP
  · intro hS
    change S=weightedFirstAxis ∨ S=weightedSecondAxis at hS
    obtain rfl|rfl := hS
    · obtain ⟨p,hp⟩ := h.1
      exact ⟨p,(weighted_closed_orbit_iff_coordinate_axis ha hb
        hnr p).2 (Or.inr hp),
        weighted_true_axis_orbit_image _ _ ha hb false p hp⟩
    · obtain ⟨p,hp⟩ := h.2.1
      exact ⟨p,(weighted_closed_orbit_iff_coordinate_axis ha hb
        hnr p).2 (Or.inl hp),
        weighted_true_axis_orbit_image _ _ ha hb true p hp⟩


theorem weighted_sqrt_two_exactly_two_closed_orbit_images :
    {S : Set ActualUnitSphere | ∃ p : ActualUnitSphere,
      weightedClosedOrbit (Real.sqrt 2) 1 p ∧ weightedOrbitImage (Real.sqrt 2) 1 p=S}
      = {weightedFirstAxis,weightedSecondAxis} :=
  weighted_exactly_two_closed_orbit_images (Real.sqrt_pos.2 (by norm_num)) zero_lt_one
    weighted_sqrt_two_nonresonant

theorem weighted_b_one_uniform_hopf_difference (a : ℝ) (p : ActualUnitSphere) :
    ‖weightedReebField a 1 p-originalHopfField p‖ ≤ 2*|a-1| := by
  have hB : (p.1 0)^2+(p.1 1)^2≤1 := by
    linarith only [weighted_sphere_sum_squares p,sq_nonneg (p.1 2),sq_nonneg (p.1 3)]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))).1
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four,mul_pow,sq_abs]
  change (-2*a*p.1 1-2*(-p.1 1))^2 + (2*a*p.1 0-2*p.1 0)^2 +
    (-2*1*p.1 3-2*(-p.1 3))^2+(2*1*p.1 2-2*p.1 2)^2 ≤ 2^2*(a-1)^2
  calc
    _ = 4*(a-1)^2*((p.1 0)^2+(p.1 1)^2) := by ring
    _ ≤ 4*(a-1)^2*1 := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

theorem weighted_arbitrarily_close_to_hopf_with_two_closed_orbit_images
    (ε : ℝ) (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ (∀ p : ActualUnitSphere,
      ‖weightedReebField a 1 p-originalHopfField p‖<ε) ∧
      {S : Set ActualUnitSphere | ∃ p : ActualUnitSphere, weightedClosedOrbit a 1 p ∧
        weightedOrbitImage a 1 p=S}={weightedFirstAxis,weightedSecondAxis} := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*Real.sqrt (2:ℝ)/ε)
  let D : ℝ := (N:ℝ)+1
  let a := 1+Real.sqrt 2/D
  have hD : 0<D := by dsimp [D]; positivity
  have hQ : 0 < Real.sqrt (2:ℝ)/D := div_pos (Real.sqrt_pos.2 (by norm_num)) hD
  have ha : 0<a := by dsimp [a]; linarith only [hQ]
  have hSmall : 2*(Real.sqrt 2/D)<ε := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hD).2
    have h : 2*Real.sqrt 2 < (N:ℝ)*ε := (div_lt_iff₀ hε).1 hN
    dsimp [D]
    nlinarith only [h,hε]
  have hNonres : weightedNonresonant a 1 := by
    intro m n hn h
    rw [one_mul] at h
    apply weighted_sqrt_two_integer_nonresonance ((m-n)*((N:ℤ)+1)) n hn
    calc
      _ = (a*(n:ℝ)-(n:ℝ))*D := by
        dsimp [a]
        field_simp
        ring
      _ = _ := by rw [h]; push_cast; rfl
  refine ⟨a,ha,fun p => (weighted_b_one_uniform_hopf_difference a p).trans_lt ?_,?_⟩
  · have e : a-1=Real.sqrt 2/D := by dsimp [a]; ring
    rw [e,abs_of_pos hQ]
    exact hSmall
  · exact weighted_exactly_two_closed_orbit_images ha zero_lt_one hNonres

#print axioms weighted_sqrt_two_integer_nonresonance
#print axioms weighted_sqrt_two_closed_orbits_exact_points
#print axioms weighted_true_axis_orbit_image
#print axioms weighted_coordinate_axes_are_nonempty_disjoint
#print axioms weighted_sqrt_two_exactly_two_closed_orbit_images
#print axioms weighted_arbitrarily_close_to_hopf_with_two_closed_orbit_images
end CannasHarness.Smooth.Ch11WeightedHopf
